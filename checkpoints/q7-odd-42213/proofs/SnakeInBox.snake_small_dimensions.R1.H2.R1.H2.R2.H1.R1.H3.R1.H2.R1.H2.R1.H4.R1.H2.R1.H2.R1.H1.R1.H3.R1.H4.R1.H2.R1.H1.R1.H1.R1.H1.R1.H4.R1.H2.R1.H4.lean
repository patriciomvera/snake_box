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
private def s2695335 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1925327) (lf 1925227)) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1794259) (lf 141303419314353)) (node (node (lf 10256777031044682629126) (lf 11275624488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638307680295) (lf 15101305037) (lf 2056315)) (node (node (lf 52229017165847) (lf 136351656640566) (lf 52229017165847) (lf 52229017165847)) (lf 105015911309471) (lf 130307497435301) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447522) (lf 14832738501) (lf 68726792429613)) (node (node (lf 1187857) (lf 9663963152) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 6376054855) (lf 679987)) (node (node (lf 118209782145159) (lf 15435874339) (lf 118209782145159) (lf 118209782145159)) (lf 2039977) (lf 6376087583) (lf 14020088513050675216444)) (node (node (lf 2214846493) (lf 16643981379) (lf 2214846493) (lf 2214846493)) (lf 565315) (lf 131407277777095) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3539303) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 16040730831) (lf 1957999)) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (lf 91882494582086001678942224) (lf 8120967241) (lf 1728691)) (node (node (lf 120407194837147) (lf 117659019165736) (lf 120407194837147) (lf 120407194837147)) (lf 4094074909) (lf 53332690051105) (lf 210014908956734)) (node (node (lf 15100813457) (lf 14362173526) (lf 15100813457) (lf 15100813457)) (lf 1026932878448541828) (lf 62129454243913) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 62128917192777) (lf 62129856946281)) (node (node (lf 10537312389) (lf 10940039198) (lf 10537312389) (lf 10537312389)) (lf 12550840499) (lf 9224371956933029675162) (lf 2007269)) (node (node (lf 51131384569877) (lf 126455917625396) (lf 51131384569877) (lf 51131384569877)) (lf 1135011022429913260) (lf 1153045214430625952) (lf 3318163)) (node (node (lf 55528088969221) (lf 136354743648356) (lf 55528088969221) (lf 55528088969221)) (lf 5436416071) (lf 108807751488355205487591464) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1679437) (lf 1007723)) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 14698569875) (lf 8892402629997261095088)) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (lf 1396149973036613654) (lf 123709890863261) (lf 1007707)) (node (node (lf 86441664369572614550798350) (lf 14362001475) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 105015844126878) (lf 9003056068993060733092) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 14832738445) (lf 139104396091621)) (node (node (lf 7674566190327676371080) (lf 9664225296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 12617996332616565440534) (lf 2007267)) (node (node (lf 1237141) (lf 1925283) (lf 1237141) (lf 1237141)) (lf 12819341499) (lf 105784551419033653416149022) (lf 141304224653533)) (node (node (lf 6509830173) (lf 14362001480) (lf 6509830173) (lf 6509830173)) (lf 1614019) (lf 9076870068535266394310) (lf 3457321))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 13893165199) (lf 7584211023)) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (lf 132503030833321) (lf 1794139) (lf 8121131109)) (node (node (lf 837756402579759250) (lf 11275165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107741) (lf 12986944728738600452128) (lf 141304224686305)) (node (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (lf 56630687948871) (lf 57731273269289) (lf 3408183))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 123709085573265) (lf 13577312605488510992464)) (node (node (lf 1482901) (lf 10603749406) (lf 1482901) (lf 1482901)) (lf 12550824083) (lf 68725987057741) (lf 16712130775)) (node (node (lf 103914386186389) (lf 136351522422836) (lf 103914386186389) (lf 103914386186389)) (lf 516155) (lf 15504023779) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 131956831289446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 44535120437257) (lf 128108608659625) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 6241755205) (lf 2056427)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 134155184259268) (lf 1007733)) (node (node (lf 14429642887) (lf 589859) (lf 14429642887) (lf 14429642887)) (lf 1499317) (lf 16980353181) (lf 16980598971)) (node (node (lf 122608365592731) (lf 15301640259) (lf 122608365592731) (lf 122608365592731)) (lf 4094042145) (lf 61029942616103) (lf 3293473))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929636) (lf 5436465223) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 125353990062096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 999917328870719638) (lf 2023651)) (node (node (lf 1319049) (lf 16644333688) (lf 1319049) (lf 1319049)) (lf 16845856923) (lf 123710025162911) (lf 9445872513900345131196)) (node (node (lf 88521357631633) (lf 876616) (lf 88521357631633) (lf 88521357631633)) (lf 1613893) (lf 9076870068535266164902) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 8781650092566125265038) (lf 110620845065368920025317422)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 1080961229026328744) (lf 14967087323) (lf 7852564533)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570745373) (lf 141302345490641) (lf 141304157569248)) (node (node (lf 1368227) (lf 15772418144) (lf 1368227) (lf 1368227)) (lf 118211393151111) (lf 66527500738633) (lf 3522871))) (node (node (node (lf 9731907717) (lf 3408249) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 132505178579089) (lf 13577312604388730732592)) (node (node (lf 12147925125) (lf 123155906297886) (lf 12147925125) (lf 12147925125)) (lf 11363716799950764785700) (lf 12839366271999406604316) (lf 16577650871)) (node (node (lf 121506572181645) (lf 12214403126) (lf 121506572181645) (lf 121506572181645)) (lf 4228243487) (lf 59930430971941) (lf 3522823)) (node (node (lf 125905424130181) (lf 16108052592) (lf 125905424130181) (lf 125905424130181)) (lf 99135754491495030974873608) (lf 136905372803301) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3342681) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 100344827939109294114897932) (lf 62129722662957)) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 1098999269451923604) (lf 1007699)) (node (node (lf 118209782145171) (lf 15033172003) (lf 118209782145171) (lf 118209782145171)) (lf 2039991) (lf 6510338135) (lf 68727732019293)) (node (node (lf 8191210140627843104918) (lf 1925187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 13208364209916567142438) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (lf 11879653543) (lf 7449862223) (lf 130307497500845)) (node (node (lf 5570207763) (lf 136349106503696) (lf 5570207763) (lf 5570207763)) (lf 3288670225) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 50029859676187) (lf 100066832859176) (lf 50029859676187) (lf 50029859676187)) (lf 4094124061) (lf 1008928926708973774) (lf 9445872510601273245884)) (node (node (lf 123705863954577) (lf 16912449608) (lf 123705863954577) (lf 123705863954577)) (lf 15369609413) (lf 66527500755045) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 53331750395977) (lf 131407143362735)) (node (node (lf 12147925139) (lf 131951865233436) (lf 12147925139) (lf 12147925139)) (lf 3557187603) (lf 16846151899) (lf 16712114357)) (node (node (lf 51129237069845) (lf 12080185396) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971885) (lf 1013431976714698912) (lf 3227907)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 963883583311200390) (lf 66528037642281) (lf 3408193))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 1728595) (lf 141303419363537)) (node (node (lf 30238650327047) (lf 131951999451166) (lf 30238650327047) (lf 30238650327047)) (lf 12685058213) (lf 123709890977949) (lf 17249018101)) (node (node (lf 8117414155484147122316) (lf 126456051843126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228341791) (lf 107598678058756990325784612) (lf 3457297)) (node (node (lf 8412526040113757855906) (lf 16913358972) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1679555) (lf 1080992019110461608) (lf 3244363))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 30239321546759) (lf 1794243) (lf 893035)) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 1728659) (lf 132506789224625)) (node (node (lf 10671546515) (lf 12080021539) (lf 10671546515) (lf 10671546515)) (lf 1396149973036711974) (lf 16980386013) (lf 1024123)) (node (node (lf 52229017165839) (lf 138550679928886) (lf 52229017165839) (lf 52229017165839)) (lf 105015642808479) (lf 9003074085041039229124) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 82209907429036952849055752) (lf 92368640737296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452263) (lf 6376054807) (lf 13651140117477859147826)) (node (node (lf 7896026205551422750854) (lf 15436374118) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136351657132200) (lf 6376054863) (lf 14020088513050138345532)) (node (node (lf 2214846481) (lf 16644595832) (lf 2214846481) (lf 2214846481)) (lf 581699) (lf 128108608413863) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 14027448463) (lf 7584211047)) (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 189122443133000) (lf 9224480056518695862450)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 8389107765) (lf 6510338081) (lf 210014103650366)) (node (node (lf 1008894837821505680) (lf 15772336214) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1630279) (lf 62129454243881) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 1286293) (lf 92369580261406) (lf 1286293) (lf 1286293)) (lf 12148170899) (lf 1810525) (lf 16443547829)) (node (node (lf 85837127663780156267462668) (lf 12080472116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1135011022429847708) (lf 1859683) (lf 3326211)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453641) (lf 108807751488355205353373736) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (lf 56628540137479) (lf 5436448837) (lf 1941739)) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 14832787653) (lf 9445818464107209818288)) (node (node (lf 12282224791) (lf 1597475) (lf 12282224791) (lf 12282224791)) (lf 11437260579116744491030) (lf 139103322218653) (lf 1007675)) (node (node (lf 86441664369572614550765582) (lf 14362894422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 105015575691422) (lf 9003074083391570215076) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 57727112241189) (lf 15906480269) (lf 132507057823949)) (node (node (lf 7674638247921714299016) (lf 9664266256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 118211661586583) (lf 2007251)) (node (node (lf 1319063) (lf 16107044899) (lf 1319063) (lf 1319063)) (lf 12685107355) (lf 123710025195735) (lf 141304224522429)) (node (node (lf 6509830161) (lf 15033172040) (lf 6509830161) (lf 6509830161)) (lf 1630403) (lf 9076870068535266394278) (lf 3522857))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 16040845519) (lf 7584210991)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 6376104027) (lf 8121131061)) (node (node (lf 981871590655615122) (lf 15771959336) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 123710025212113) (lf 141303956250849)) (node (node (lf 417827) (lf 125359358771296) (lf 417827) (lf 417827)) (lf 56630151012359) (lf 66528037642341) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 3539315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12685025453) (lf 132505178595473) (lf 13577312605488510992432)) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 53332555702301) (lf 16712130743)) (node (node (lf 121508719730843) (lf 138550545711156) (lf 121508719730843) (lf 121508719730843)) (lf 4228309039) (lf 8634112179769926238370) (lf 3514795)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 4899512329) (lf 136905372803303) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 7315497029) (lf 1941613)) (node (node (lf 113809185431687) (lf 3408255) (lf 113809185431687) (lf 113809185431687)) (lf 7449468943) (lf 120960373522580) (lf 958563)) (node (node (lf 14429905047) (lf 1335368) (lf 14429905047) (lf 14429905047)) (lf 16711606453) (lf 9298167940976811278492) (lf 16846119099)) (node (node (lf 122606218043535) (lf 15302418532) (lf 122606218043535) (lf 122606218043535)) (lf 1441185969645944864) (lf 13208364209916567371846) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 6376005711) (lf 132507057627309)) (node (node (lf 1204243) (lf 126453501706256) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 1108007568553951382) (lf 2023635)) (node (node (lf 87970997764232) (lf 16912449571) (lf 87970997764232) (lf 87970997764232)) (lf 9224227824150620029082) (lf 123710025097375) (lf 9445872513900345000124)) (node (node (lf 123705863954589) (lf 1925192) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 9076870067985174806694) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 1712209) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 16846135515) (lf 16980582645)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 123710025113761) (lf 3162371)) (node (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (lf 127007486173319) (lf 66527500738601) (lf 3359035))) (node (node (node (lf 11342520453) (lf 3424633) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 132506252353681) (lf 132507192107241)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 11363716799950764785684) (lf 105181121531399715726917660) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 117659958689846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 516143) (lf 59930162274341) (lf 3178761)) (node (node (lf 125906229502117) (lf 16643981419) (lf 125906229502117) (lf 125906229502117)) (lf 876635) (lf 132506789388457) (lf 3539273)))) (node (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 14027432133) (lf 68727060930637)) (node (node (lf 783713206245908614) (lf 3539327) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879702671) (lf 134155184144532) (lf 1007667)) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (lf 1482921) (lf 6510338127) (lf 68727329366109)) (node (node (lf 8191210140627843072142) (lf 1925315) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 175926021586976) (lf 13208364209366475784230) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (lf 11879653541) (lf 7449731087) (lf 8855504637150434525356)) (node (node (lf 5570224147) (lf 138548129792016) (lf 5570224147) (lf 5570224147)) (lf 7583703081) (lf 6510272585) (lf 2056371)) (node (node (lf 10404369013426366930962) (lf 11274838056) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8389107771) (lf 1008928926708908190) (lf 8255299679)) (node (node (lf 10805813393) (lf 123159664394326) (lf 10805813393) (lf 10805813393)) (lf 13758931077) (lf 57731273498697) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 62127843418185) (lf 1080995317913600174)) (node (node (lf 1220755) (lf 136349911810076) (lf 1220755) (lf 1220755)) (lf 3959873587) (lf 14967070875) (lf 16980549861)) (node (node (lf 51129505521685) (lf 117659824472116) (lf 51129505521685) (lf 51129505521685)) (lf 139100905971869) (lf 1153045214564941984) (lf 3252619)) (node (node (lf 55528357437477) (lf 15301697636) (lf 55528357437477) (lf 55528357437477)) (lf 1035941177349128326) (lf 62129453998121) (lf 3440961))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 6107586579) (lf 141303419347177)) (node (node (lf 47830836371463) (lf 136350046027806) (lf 47830836371463) (lf 47830836371463)) (lf 12685058197) (lf 16980353243) (lf 16712114409)) (node (node (lf 8117414157133615890572) (lf 12214689846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228309039) (lf 107598678076773038304034852) (lf 3178773)) (node (node (lf 8412490009117514285188) (lf 136355548954736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794253) (lf 1117020816129425576) (lf 3260747))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 1925339) (lf 909419)) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (lf 3288719375) (lf 14698602707) (lf 9445818464107210014928)) (node (node (lf 12282159251) (lf 12080930868) (lf 12282159251) (lf 12282159251)) (lf 1396149973036711958) (lf 15101304989) (lf 8389615707)) (node (node (lf 86440483642843358226989070) (lf 589891) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 105015844192430) (lf 9003074085041039229092) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 13758931085) (lf 110016824881924623630434348)) (node (node (lf 114908697059465) (lf 98965710602256) (lf 114908697059465) (lf 114908697059465)) (lf 12819226767) (lf 5839052823) (lf 2023669)) (node (node (lf 10805764245) (lf 1925155) (lf 10805764245) (lf 10805764245)) (lf 4228358203) (lf 6376054815) (lf 14020088509751603462204)) (node (node (lf 6509830175) (lf 16912449603) (lf 6509830175) (lf 6509830175)) (lf 680003) (lf 127008828350631) (lf 3408169))) (node (node (node (lf 1543626759) (lf 3260777) (lf 1543626759) (lf 1543626759)) (lf 10994736881380318609442) (lf 14966972615) (lf 62129856897103)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 189124053745736) (lf 2007157)) (node (node (lf 102815008776339) (lf 125355600674856) (lf 102815008776339) (lf 102815008776339)) (lf 4094009373) (lf 6510321697) (lf 141304224751857)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 56630687899719) (lf 66527500755017) (lf 3522869))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 62127843385361) (lf 62129856913457)) (node (node (lf 12147925125) (lf 98966650126366) (lf 12147925125) (lf 12147925125)) (lf 12550856883) (lf 68725987057755) (lf 2007221)) (node (node (lf 85837127663781805736230924) (lf 15772057652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 6913040483) (lf 3350935)) (node (node (lf 55528894275589) (lf 15435915366) (lf 55528894275589) (lf 55528894275589)) (lf 4899528713) (lf 132506789404901) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 6241787981) (lf 1958123)) (node (node (lf 17043571204103) (lf 3539325) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 14161584277) (lf 9445818464106941382832)) (node (node (lf 14429708439) (lf 1335363) (lf 14429708439) (lf 14429708439)) (lf 12819292327) (lf 16980353229) (lf 8255135803)) (node (node (lf 122608365609119) (lf 15033172035) (lf 122608365609119) (lf 122608365609119)) (lf 4228358193) (lf 9003074085041038983332) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 7674638256168252850316) (lf 117657408552976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 122609976533143) (lf 2007219)) (node (node (lf 1237129) (lf 16107462768) (lf 1237129) (lf 1237129)) (lf 12819325083) (lf 123710025195679) (lf 139104127525053)) (node (node (lf 10625756950164884652048) (lf 15301640264) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1728707) (lf 8781695141208057757862) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 14966972559) (lf 7449927759)) (node (node (lf 7748434236364146507923) (lf 10469572636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 6241869907) (lf 8389566565)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810925) (lf 141302345490653) (lf 141304157634800)) (node (node (lf 811043) (lf 126458870415456) (lf 811043) (lf 811043)) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3473719))) (node (node (node (lf 9731907719) (lf 3252619) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 132506252353741) (lf 111225344864161882050265136)) (node (node (lf 10537312389) (lf 10603790366) (lf 10537312389) (lf 10537312389)) (lf 1482805) (lf 68725987057693) (lf 16577781975)) (node (node (lf 103914654638229) (lf 12214362166) (lf 103914654638229) (lf 103914654638229)) (lf 4228309023) (lf 1876069) (lf 3547567)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 7047094345) (lf 132506789404841) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 7315628109) (lf 68727060930661)) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (lf 91277957943850287122137102) (lf 134155184259220) (lf 958515)) (node (node (lf 100615985488019) (lf 14362001443) (lf 100615985488019) (lf 100615985488019)) (lf 1499305) (lf 1826911) (lf 1135045110511911098)) (node (node (lf 7010483411371519295630) (lf 15435874371) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 175926021685296) (lf 13208364209916567371814) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 7449747535) (lf 139104127590605)) (node (node (lf 1543675923) (lf 15771762704) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 1108003719927611542) (lf 2023603)) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 122610245099679) (lf 9445872513899808129212)) (node (node (lf 10805829777) (lf 16107044936) (lf 10805829777) (lf 10805829777)) (lf 55530236715013) (lf 1908841) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 1243008891726479364) (lf 126454307012636) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 3691421747) (lf 14832853147) (lf 16712114405)) (node (node (lf 18143888236565) (lf 12080144436) (lf 18143888236565) (lf 18143888236565)) (lf 139100906021045) (lf 141302345474257) (lf 3187075)) (node (node (lf 1859747) (lf 136354475212896) (lf 1859747) (lf 1859747)) (lf 127008023044231) (lf 57731139051561) (lf 3522875))) (node (node (node (lf 11342585993) (lf 3449251) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 1080987069898670284) (lf 141303419363565)) (node (node (lf 30238650327059) (lf 126454441230366) (lf 30238650327059) (lf 30238650327059)) (lf 11363716796102272647188) (lf 15101305051) (lf 206716307144808)) (node (node (lf 8117288054694580748428) (lf 123157516910646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 516127) (lf 107598678076773038304280644) (lf 3293449)) (node (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 12175328519692063703106) (lf 136904835899561) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 14832771277) (lf 68727060930605)) (node (node (lf 927837190414786694) (lf 85771570872336) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 1761367) (lf 811091)) (node (node (lf 118208171532423) (lf 15301640227) (lf 118208171532423) (lf 118208171532423)) (lf 16711590057) (lf 6510338079) (lf 14020088513050675347548)) (node (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 175925887369248) (lf 128108608643271) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637815465) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 8120967255) (lf 1859795)) (node (node (lf 87421711769747) (lf 13087604776) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860085) (lf 1004422578034032798) (lf 210014909087838)) (node (node (lf 15100813469) (lf 125358687682646) (lf 15100813469) (lf 15100813469)) (lf 125907840311429) (lf 57731273498665) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 62128917192781) (lf 1076488969238724782)) (node (node (lf 10537312403) (lf 138548935098396) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 14698569883) (lf 2072821)) (node (node (lf 33537319477261) (lf 123157382692916) (lf 33537319477261) (lf 33537319477261)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3260675)) (node (node (lf 29139809902597) (lf 15772450916) (lf 29139809902597) (lf 29139809902597)) (lf 1035945575395639430) (lf 66527500509225) (lf 3473729))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 12470404365078690807826) (lf 132507057856689)) (node (node (lf 47832447049751) (lf 138549069316126) (lf 47832447049751) (lf 47832447049751)) (lf 9002857884217955877012) (lf 14832853149) (lf 17249018089)) (node (node (lf 1302559) (lf 15772074038) (lf 1302559) (lf 1302559)) (lf 4228309023) (lf 130307766132933) (lf 3227927)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 1695939) (lf 1117024664621465768) (lf 3293515))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 1053962173398220994) (lf 876643)) (node (node (lf 774704907479523460) (lf 3441021) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449485359) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 14429642899) (lf 12214255651) (lf 14429642899) (lf 14429642899)) (lf 1396146124410372118) (lf 139103322218701) (lf 8389615675)) (node (node (lf 86441664369572614550798358) (lf 1597512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015844192414) (lf 8707908163813707907236) (lf 3293467))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 15906611405) (lf 110016824868412175078228012)) (node (node (lf 6493974569610265067656) (lf 100065222246416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 52232641372183) (lf 2056437)) (node (node (lf 10134659209) (lf 1335403) (lf 10134659209) (lf 10134659209)) (lf 94905178124558541550665754) (lf 6375989279) (lf 141304224768221)) (node (node (lf 2214830097) (lf 16913031292) (lf 2214830097) (lf 2214830097)) (lf 811075) (lf 131407143297191) (lf 3424553))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (lf 1433773) (lf 16040714439) (lf 62129856897071)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 189124053827656) (lf 8389599349)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 8389107757) (lf 6510223393) (lf 141304224751841)) (node (node (lf 303139) (lf 136353804124246) (lf 303139) (lf 303139)) (lf 56629748359175) (lf 66527500754985) (lf 3359031))) (node (node (node (lf 40134925950983) (lf 3359091) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 132506252353743) (lf 62129722695729)) (node (node (lf 1220741) (lf 100066161770526) (lf 1220741) (lf 1220741)) (lf 12282388627) (lf 68725718605853) (lf 16712130791)) (node (node (lf 88521223397525) (lf 131953475846196) (lf 88521223397525) (lf 88521223397525)) (lf 4228341815) (lf 106993846205060452603936802) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 15772467302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5436416069) (lf 136904835916005) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 7315529805) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 3359103) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243471) (lf 14832672917) (lf 9445818463007429755056)) (node (node (lf 12282159239) (lf 1597603) (lf 12282159239) (lf 12282159239)) (lf 9076653868811560468630) (lf 14832738461) (lf 16980599003)) (node (node (lf 122606218076303) (lf 15033983072) (lf 122606218076303) (lf 122606218076303)) (lf 4228259873) (lf 1892455) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 1695823) (lf 139104396091597)) (node (node (lf 7674638256168252850312) (lf 123154966773776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 1108007568553951430) (lf 2056439)) (node (node (lf 1319061) (lf 16643981347) (lf 1319061) (lf 1319061)) (lf 12550824091) (lf 123710025162959) (lf 9445872513900345131228)) (node (node (lf 10805829789) (lf 15435874376) (lf 10805829789) (lf 10805829789)) (lf 1859779) (lf 9076843046387410583718) (lf 3195179))) (node (node (node (lf 79187223900077411688054791) (lf 3162479) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433763) (lf 16040714383) (lf 7449927727)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 6376087579) (lf 8389566517)) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810909) (lf 123710025212065) (lf 141304157634784)) (node (node (lf 1351843) (lf 15033262176) (lf 1351843) (lf 1351843)) (lf 127008023109831) (lf 62129454227497) (lf 3506487))) (node (node (node (lf 11342520455) (lf 3375481) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 123709085556881) (lf 13577312605488242360368)) (node (node (lf 12147990677) (lf 117658348077086) (lf 12147990677) (lf 12147990677)) (lf 11363464594523139899412) (lf 68725718491165) (lf 16577781943)) (node (node (lf 121508719763613) (lf 13087719478) (lf 121508719763613) (lf 121508719763613)) (lf 516151) (lf 59930162520101) (lf 3383707)) (node (node (lf 125906229469349) (lf 16107044971) (lf 125906229469349) (lf 125906229469349)) (lf 5436416009) (lf 136904835915945) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 7315496973) (lf 62129722662989)) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 134154513055892) (lf 1007715)) (node (node (lf 118208171532435) (lf 14362632278) (lf 118208171532435) (lf 118208171532435)) (lf 16711606441) (lf 6510338139) (lf 2072701)) (node (node (lf 8191075032088930599054) (lf 15436636262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 175926021685280) (lf 13208337187768711561254) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 7449731143) (lf 139104127590573)) (node (node (lf 1812111379) (lf 131951059927056) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 1108007568553853078) (lf 2056419)) (node (node (lf 32437673631771) (lf 98967321215016) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 122609976598687) (lf 9335178535360133824700)) (node (node (lf 15100813471) (lf 16643981384) (lf 15100813471) (lf 15100813471)) (lf 11953832472922519257092) (lf 62129454243941) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 10537312403) (lf 15771861020) (lf 10537312403) (lf 10537312403)) (lf 3959857203) (lf 14967070931) (lf 2040053)) (node (node (lf 51129505521691) (lf 13087703092) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021021) (lf 1153045214564942032) (lf 3195139)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 1035945575865442498) (lf 66528037642313) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992653) (lf 1080978823360118928) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 15771877406) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764670996) (lf 139103322218715) (lf 17249018103)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341815) (lf 107598678076773038304280612) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1695949) (lf 136905372803241) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 15906513101) (lf 68726792429645)) (node (node (lf 927837191354310790) (lf 86871082516496) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 5839151127) (lf 811059)) (node (node (lf 118209782210711) (lf 15302156388) (lf 118209782210711) (lf 118209782210711)) (lf 2039989) (lf 6376087639) (lf 14020088513050675347516)) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 135805726957799) (lf 3227943))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 10469269532) (lf 10403094675) (lf 10403094675)) (lf 7583703057) (lf 8120885321) (lf 1859763)) (node (node (lf 102815008792731) (lf 11274879016) (lf 102815008792731) (lf 102815008792731)) (lf 4094074925) (lf 1843297) (lf 210014909087806)) (node (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 15369543813) (lf 66528037642343) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 53331750395921) (lf 1974385)) (node (node (lf 12147925139) (lf 10603487262) (lf 12147925139) (lf 12147925139)) (lf 12282405043) (lf 16846119067) (lf 16980549813)) (node (node (lf 51131384602653) (lf 125356405981236) (lf 51131384602653) (lf 51131384602653)) (lf 851282596235411612) (lf 1153045214564843680) (lf 3293443)) (node (node (lf 55528894308389) (lf 131956697071716) (lf 55528894308389) (lf 55528894308389)) (lf 40136939708425) (lf 108807751488355205487820872) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 1761491) (lf 141303419347121)) (node (node (lf 47832446984199) (lf 11274616867) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 139103053766813) (lf 1153058410315284712)) (node (node (lf 52229017165851) (lf 131953610063926) (lf 52229017165851) (lf 52229017165851)) (lf 4228243487) (lf 128108474179749) (lf 3277079)) (node (node (lf 30239724216359) (lf 138555109113976) (lf 30239724216359) (lf 30239724216359)) (lf 1794255) (lf 1117024664621449384) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28060d0836d072d 0xd0439b851111b5 0x1c0c3a04a03866a 0x5ca503c37d140b) (w 0x1d02504c27104e6 0x17c22846998d32 0xa740a885330336 0x20c214ec2510532)) (q (w 0x10940444831910a 0x1ce435387349417 0x1ce644888048e6b 0x20162cb869f060d) (w 0x281a506c8910f8d 0x22144414a0f8a3a 0x1632412c8251423 0xc0a2c3c5870d52))) (q (q (w 0x79c122837b03fe 0x1d543ad87930f62 0x163600287530eb2 0xf02509c6430e7d) (w 0x124424a86290072 0x120436e870f0e5e 0x59c05f8148942b 0x5ec195815082cf)) (q (w 0x1a6c1824a1782ea 0x22543e78a198e82 0x201c40587690ed6 0x22e415c894e8ed3) (w 0x101a50dc06d00de 0x6250ec5330a5a 0x124424a803901ba 0x126c3558492943f)))) (q (q (q (w 0x126e35c84948927 0xc12510c6dd0e5e 0x289607e8a2385aa 0x2204513c891111d) (w 0x28ae39087411453 0x62516c7030a4a 0x12da517c1030212 0x2172258c4b10d66)) (q (w 0xb940a744b79422 0x223c3a14a3185ce 0x18a44af4a338ede 0x164a51ac96712d6) (w 0x22143c44a378aca 0x223c448886e8f13 0x28ee07484949473 0x28ce1c98a330fad))) (q (q (w 0x1fda51ec8850fb1 0x22444114a3f90fe 0x219c3514a41911e 0x1b4c37f48678ede) (w 0x291636b86fe9487 0x291e18d831f129d 0x1d02524c1b70265 0x292e3eb876f111e)) (q (w 0x19ba3dfc8750f7d 0x1a4c37a4a4d8b7e 0x294650687ba949f 0x1eea529c6290b05) (w 0x20a44134a558ede 0x295e51e87bc904f 0x296644c88270a91 0x1cf252dc7d90731))))) (q (q (q (q (w 0x7417a4a5d8e06 0x298629884b294bf 0x25a2531c7030e7d 0x291e52389370642) (w 0x28ea532c7d90739 0x277412c4a3b8dca 0x7ae0e781eb03de 0x1c0c533c36f0e81)) (q (w 0x29ae44887d694d3 0x223c3b787d70735 0x1f5a537c73f14db 0xe6c1818a71941a) (w 0x236c19088c294e7 0x29de07488c494eb 0xa2e147828b0605 0x65a147c36f0735))) (q (q (w 0x1f1c1814a79835e 0x29f616a82f494f7 0xbba53fc2d505dd 0x24da177c2f70d2a) (w 0x224442d42f781d2 0x25aa541c8391503 0x25a236cc6d90da6 0x18a439a4a8581d2)) (q (w 0x1d863b08780950f 0x1ff23b5c76b0f15 0x9141fa87b31042 0x1e2e19a87328f03) (w 0x1ed612287650f69 0x2a263de888510e1 0x15e2545c47f0929 0x1b7c3994a8d8d3e)))) (q (q (q (w 0x29045034a8f86b6 0x6bc0994a918a92 0x1df6436877c9527 0x1d0a53bc0e314ed) (w 0x1b7424a4a958c86 0x143c2034a978a22 0xc544a94a9989fa 0xc4449c4a9b926e)) (q (w 0x1ef254dca9b0636 0x268c00c4a9d910a 0xc544bd49a39262 0xc844c04a9f9292) (w 0x18bc39a4aa1862a 0x24fc19089b69547 0x29ae535888e954b 0xe72553ca6d0e85))) (q (q (w 0x6bc4784aa994ae 0x184c39a4aab837a 0x2abe43a8872955b 0x2ace37a8ab18fb6) (w 0x6f40994ab58736 0x2ae61a088cc956f 0x20e255dc5310961 0x1c243a04abd9122)) (q (w 0x2b0634d8740957f 0x155a561c70f09c1 0x1ecc1224ac58a0e 0x250c19089d48f67) (w 0x2a06540888e958f 0x1cfa564c4d50ab5 0x111c32e4acb9502 0x2b3e2118684959b)))))) (q (q (q (q (q (w 0x2b462688421080d 0x284a569c6ad0e5d 0x41c00c4ad594da 0x23ac00c4ad78222) (w 0x44408388e191c2 0x28bc47748eb821a 0x28be47589171316 0x221a56cca71072d)) (q (w 0x2a6450f4adb8f7e 0x2a6643a8886943f 0xbba56ecadb0e41 0x2aa60ef82bb1552) (w 0x1f6456fc36f072d 0xb5417987bd0ece 0x2b8e276872095c3 0x2b9607380db0031))) (q (q (w 0x27141b782bb14e5 0x1c0c3904a738e8a 0x2ba642e867095cf 0x1d9c23082bb0c2a) (w 0xbc434487bd138a 0x270c38b83430c7e 0x77c2ea86d10ada 0x2bc096819a95d7)) (q (w 0x6ac0d288ad11de 0x1c0c38f4aed833e 0x75c2c2861315df 0x1d9c3de888305e2) (w 0x2bac56f89bd0fb2 0x29cc4e486cf0686 0x91c14f829715da 0x25cc10f895b05aa)))) (q (q (q (w 0xc8418c831f1282 0x10f422286d70dfe 0x26a41ec83f70892 0x1840fe81d10756) (w 0x29ce1df8496852f 0x287c1dd84d30a25 0xbac3618497092a 0x4a40838a1f95ae)) (q (w 0x125c568849495af 0x28a438f4ad195ca 0x2bae506888095cb 0x4a408384ab143d) (w 0x287e17f853f0756 0x2b4623f8ad10965 0x2bb63b7888f141d 0x22041cb85450e41))) (q (q (w 0xc0c3e388910fae 0x1b3c1a1870306de 0xc7c50f8ad08a8b 0x94c12886f90756) (w 0x1c84575830295e3 0x87a575c70306de 0x1840e882ff15e2 0xc7c4a94af1844e)) (q (w 0x94456b4af38632 0xc644be821f15a2 0x89c29f847f03a2 0x2bc457982ed0df2) (w 0x1b0a56bc0610756 0x41c24a82eb0e4e 0x2bc623f8ad10252 0xc7c10f825104a6))))) (q (q (q (q (w 0x1be411381d10632 0x2b5e03083ab15ae 0xc0a515c7031455 0x1dbc3e38af586de) (w 0x2be617887bb15ef 0x2b5a57dc7d7072d 0x169c2d28297079e 0xc0a56bc6e70b46)) (q (w 0xb5457ec36f15b2 0x2b445788a1e95ff 0x24e410f894b04a2 0x1b5c18c831f0642) (w 0xf3c03081d10756 0x168c2d385a5052e 0x220a14bcad70dce 0x28f61cb8a1f947a))) (q (q (w 0x168c37382971489 0x1ef444287a4852f 0xaec2e782f10462 0x21d43ed4ad183be) (w 0x136c29c4ad78f4e 0x14e60cd8195088a 0x1c9e36187270929 0x1f44254876d1019)) (q (w 0x1c9c183847915e3 0x3cc094810305d6 0x6942a188ed0a72 0x7f40e8853f0786) (w 0x14e625d849d0b4a 0xa3e1478af70fad 0xa3a29cc1fd0a72 0x14fc3a88539033e)))) (q (q (q (w 0xa84128831f03fa 0xc8410f829f12e2 0x12ec37f806103a2 0x1b9c36b8319052e) (w 0xa3e15d865f0b46 0xb543a285451371 0x14e414789b48a73 0x2a944b881fd05aa)) (q (w 0x1b5c37986ff0632 0xa5c25d85a30dce 0xa5c25d831f12b2 0xa5e38986c2851f) (w 0xbc229cc1a915f9 0x1b3c1a784ed15ba 0x14e61a085388b4b 0x1c9e1fa8a3f10a1))) (q (q (w 0x21d44034aa58ca2 0x6941ba839a900f 0x225443a87ca95bb 0x2c063a083030f97) (w 0x143d8886d0eb1 0x162413a863c9607 0xd6412c4b058b06 0x1e9e43a87a6960f)) (q (w 0x1c821aac355160d 0x2c12583c7671106 0xb541784b09877e 0x2c3634b85769617) (w 0xc0a3b7c76f14f5 0xb541814a7b8d3e 0xd5c1ae8258961f 0x2c460ef857886af))))))) (q (q (q (q (q (q (w 0x66c0cb832d0709 0x1d8e3b287629627 0x202a3b2c2e30199 0x77c118480b9052) (w 0x1c0c38e4b158b9e 0x2c661b78b0e962f 0x2c0258dc70f0d85 0x17542bc4b1d86fa)) (q (w 0x22043904b1f83be 0x25dc30a897e9643 0x2c9651e87209647 0xbcc593ca57072d) (w 0x10f431984069653 0x2cae1d5868d0d0e 0x9be346826f0d09 0x1c7a31fc6850c7e))) (q (q (w 0x1b3c1ce8b2d943e 0x187438f4b2f8686 0x2cce331871e9663 0x1d663ad87590009) (w 0x6623adc6d50b05 0x3cc1844b35827e 0x2ce6209871c966f 0x1eaa59dc2df12c9)) (q (w 0x1db43e847ab8eda 0x1f1259ec3030fa3 0x2c0c12247c58eda 0x1ec63d882449607) (w 0x277a59fc6970ae9 0x1fe41fa4b418baa 0x1c9650f87248ff3 0xbf2430c86310c1)))) (q (q (q (w 0x5042704b438d76 0x2c5615d8b14968b 0x1f84338876d10c9 0x32606482ea8edb) (w 0x16125a3c07d02f5 0x1d4c0024b498c6e 0x218c3d447538eaa 0x1d9c4418ae68eab)) (q (w 0x2b7c5a5c7d90f53 0x2d3e2718494969b 0x13ec2034b51819e 0x11fc24b84950842) (w 0x2d4e36983ab07b2 0x2c925aac3bf0b11 0x1c0c57e836f0d2a 0x2d6636a858496af))) (q (q (w 0x2d6e0ef85d50465 0x12ca56ccad9161d 0x5da5aec0f30a2a 0x1fc0564b5f827a) (w 0x2d8e34d872096c3 0x1ef44418b6585e6 0x21f43c147678ece 0x1ef616580ac8f07)) (q (w 0x332441c3bf0925 0x2da606e8b67827a 0x2d92391c7030e45 0x1f0e367888b0f86) (w 0x1e8a5b2c0710151 0x2db63e38b6b9122 0x5da5b7c5110929 0xc844a84b718282))))) (q (q (q (q (w 0x2dd61b68b0e96e7 0x1c72593cb2705e1 0x11fc2594b778c2a 0xcc419786c296f3) (w 0x18741a6871e8663 0xfd451f881e96f7 0x28fe03e8b64903f 0x65a5bec32b06c1)) (q (w 0xae41ce4b7f827a 0x2e0e52882f29703 0x2e161cd8a710611 0x15625c3c3b10925) (w 0x14142228b89887a 0x2e3623f84969717 0x1f1e3e38891105d 0x1d025c7c19f072d))) (q (q (w 0x2e4e2928b9186ea 0xbd45cac69f0aed 0x2e66150809e972f 0x1cf2565cacb0cd5) (w 0x4e43c04b9b8c86 0x2a043374137826e 0x2a0643a88948273 0x1b9c2f385690b5d)) (q (w 0x2e7e29784ae973b 0x12425d0c1191345 0x111c32d4ba38772 0x2e9e139817a974b) (w 0x2ea6326864f0f01 0x217a5d5c69d0b2d 0x217e41e866b10ea 0xddc1bd851f0f01)))) (q (q (q (w 0x1cf4219840f0c3a 0x2254337866b0e7e 0x20f4448887510b6 0x1c0c10285991072) (w 0x217c2ca4bad8c86 0x217e2b286430c2a 0x12a25d7c525140d 0x1f34404830b0d42)) (q (w 0x1a8632185928617 0x164a5d8c6430cd5 0x14941854bb38d2e 0x20ca185c37d01fa) (w 0xf8c337483390ea 0x223e52a888e87c7 0x20f252ac6130e61 0x14542af4a819502))) (q (q (w 0x259450e88e4976b 0x218c41f4a1d92ae 0x2ede233855e907f 0x157a5dcc5310abd) (w 0x156a5ddc4670a5e 0x20e25dec52b09f2 0x185438f483996d6 0x20d6431883496d7)) (q (w 0x1cca439ca9910e5 0x4fc1994a998a06 0x2efe1d885788667 0x26ba5e0c13f02ed) (w 0x1cc25e1c5dd0b8e 0x1cc44fc4bc58c52 0x2f263218594978f 0x66a5e5c0570b5d)))))) (q (q (q (q (q (w 0x3a424b4bcd8a2a 0x1c7425b8670979f 0x2f4637685b2896f 0x2f4e372847f179d) (w 0x125eac42b0115 0x8144f547638ec6 0x2f6629584b097af 0x11945edc703096d)) (q (w 0x179437685ae97bb 0x2540cd4bdf8ad2 0x28b61ba8a2c97c3 0x28ca5f1c4530abd) (w 0x15942ca4a338c86 0x24003812297cb 0x226440584a88247 0x14941ba8a329017))) (q (q (w 0xaec15c88b697cf 0x1f863f187e097d3 0x2c25f5c4650ce1 0xcc0bd4bed88e6) (w 0xf142b2859697df 0x2fce380873697e3 0x27f25fac2b91171 0x1b0a5fbc8bb057a)) (q (w 0x2a043a140c38186 0x20f643a883c97f3 0x156a43ac5030929 0x15a42d44bfb8a2a) (w 0x2ffe017849697fb 0x1c9630a87250731 0x28123c7c7e30f1d 0x1c0c5c94ae595ca)))) (q (q (q (w 0x260c1a488c69803 0x27b41a488d49807 0x26e41a488cc980b 0x30041ba8a6c980f) (w 0x17742ec89b494db 0x23f407e89829813 0xcc13981fa9817 0x282e01a8a0a981b)) (q (w 0x303202cc0591731 0x7441104b99839e 0xbae0e982ea8443 0x197238ac6110e29) (w 0xeac1eb465d8c1a 0xf6e1d583da87af 0xf622b5c3af0ad5 0xea41e043d98756))) (q (q (w 0x87e0e8821e8783 0x88a112c1d10449 0xeac1ee422383a2 0x196e306865a87bb) (w 0x18f231dc60b0c75 0x73c0fd463d8c16 0x7de0e781f683f7 0x2b320fcc1cf03f1)) (q (w 0x1ba45224acd8c1a 0x32619780c8981b 0x189a5d2c60d1749 0x180c31246278c06) (w 0x188e30186228c4b 0x842106c1c90419 0x72410742118392 0x11f61d2847c841f))))) (q (q (q (q (w 0xeda1e6c3a30799 0x181432843b78742 0x159e30385668ca3 0x7a20f3c1c703cd) (w 0x1b2c53e41e9838e 0x2d2636d8b4894fb 0x2d5251fc1bb147d 0x1b945e74b558dc2)) (q (w 0x2fc62dd8bf0979f 0x2caa58fc6d1163d 0x16dc42f4b2b849a 0x28562018a1490bf) (w 0x2c22501c6dd1405 0x1b343924b098dc2 0x2ea63028ba88e4b 0x2eb214dc29b0539))) (q (q (w 0x71c2c6429d8b86 0x1d7e3af80048b1b 0x123abc7570009 0x1dc402740058eba) (w 0x1d763d68244809f 0xa52122c7af0489 0x1f4c19342958f6e 0xc9e3ea83268ee3)) (q (w 0xfd23d6c7f507e9 0x1fec1fa47af8fee 0x1f4e3fe83f48f6f 0x10621fac7ff07e9) (w 0x200c23e44199002 0x159e416856688fb 0x1a8a3eac8690d45 0x22443c646a390d6)))) (q (q (q (w 0x1dc644887708f1b 0x1de23eac8850fa9 0x218c14a477990c6 0x10664148418852b) (w 0xc9a027c7e3009d 0x21f43cd43278fc6 0x1f8e43e884e8f37 0x1eb23aec87d0eb9)) (q (w 0x21fc3ca47ad90fa 0x1d5e43f87568f2b 0x1eba122c87f0489 0x21b43cb47af90fe) (w 0x1e7e436879e8f2f 0x204a3f3c86d0fcd 0x215442247f590da 0x1642a80048fef))) (q (q (w 0x1dd23dbc8550f6d 0x20843c347759042 0x1e4641087908f0f 0x1fb23f4c8210fd1) (w 0x208440b47ed9042 0x1d7e410875e8ff7 0x623e9c8210fa5 0xff400c47fd9336)) (q (w 0xeb61d6801887fb 0x621d4c3a90031 0xe7c00c47ff9216 0xeae1d58018873f) (w 0x621d7c3af0031 0x100c00c43f987f2 0x200649e80188807 0x62401c9930031)))))))) (q (q (q (q (q (q (q (w 0x269c00c4813930e 0x20864cf8018902f 0x62414c98b0031 0x265c00c482d92de) (w 0x213e4c78018908b 0x6242ac9570031 0x5c20340199196 0x218e4878406802f)) (q (w 0x101a006c00d080d 0x24a443140138026 0x1ff649487fc880f 0x3222b5c1d50ad5) (w 0x7143ff40c983a6 0xe7e486839e838b 0x159a1d7c1d5075d 0x24044004567839a))) (q (q (w 0x200648f88028fff 0x205a401c9131025 0x24b44104813926a 0x208648b8828902f) (w 0x2112414c9091059 0x246c427482d9246 0x213e4828854908b 0x285200cc8c10031)) (q (w 0x1b44568485587f6 0xa6e007829a90c7 0xe72434c1df172d 0x29c41c9486b9566) (w 0x15ea436c36d144a 0x2a34178487d83be 0xdd455a487f83be 0xd041a188dc910b)))) (q (q (q (w 0x17742e989ac9123 0xb6416b8b029197 0xbbc17981dd1217 0x2a74418887e921f) (w 0x5c4d149298da2 0x24f64fa800d0026 0x255e08781050751 0x25be08781051345)) (q (w 0x1f144198b9505e1 0x185438f888d110e 0x261e36781df0b9e 0x262e1b680fd0609) (w 0xc124c7c6cd16d5 0xdf45d7889b0fa2 0x1cca4c9c0fd05aa 0x1ae44cbc63b04f2))) (q (q (w 0x1254249899b8846 0x267e2818a210dba 0xbca4d3c37d1449 0x285616a86f51512) (w 0x21aa544cab1072d 0x2a2437a4ad18682 0x1ffa5b5c3751513 0x2faa5cac0db01ce)) (q (w 0x25825cbc2bf0c2a 0x25825d6c959078a 0x2ad25f5c9670c86 0x2acc5004ab5857e) (w 0x25dc2e5897e9567 0x23cc2e888ec981f 0x172c2eb89ac9823 0x25dc2e889709827))))) (q (q (q (q (w 0xd0c1a488c4982b 0x265e4cb872e982f 0x306636386c913c5 0xea260dc4670aad) (w 0x124c51d8c1d8906 0x23b41b68970983f 0x1b24365895e9843 0x25642e8895e9847)) (q (w 0x278c2e889b8984b 0x21b61a0886c984f 0xdb416a8b831449 0x30a610a85aa9707) (w 0x1a5c3e088350aed 0x1b442e7898705e2 0x1cd2615c61503be 0xec424c4c2d8a22))) (q (q (w 0x261c34d8c2a985f 0x8c2615c335130f 0x190439f4c3195ae 0x190c10285949867) (w 0x145c55f4c358aca 0x115c22e83f4957f 0x30de1028be488af 0x19aa61cc2bb0739)) (q (w 0x8c261dc6030c0a 0x33261ec1c9038e 0x189a61fc487022e 0xc12620c7d31096) (w 0x173c4f04c4385ba 0x19411b4c458bb2 0x31263888732988f 0x22a625c0910751)))) (q (q (q (w 0x14543a04c4d884a 0x165a627c4b30e02 0x14743a14c51840a 0x3cc50c4c5386fa) (w 0x315625784b50a2a 0x144462bc0ef0929 0x14d449e4c598dbe 0x31762598c5b8a6e)) (q (w 0xc0a62fc5650d41 0xde43a04c618d36 0x7342bb891c98c7 0x289c50c4c65838e) (w 0x20ac41187d11433 0x15d2415c5491047 0xe9c4c889a50c2a 0x1c7c4fb4c678742))) (q (q (w 0x263a4fbc6030c12 0xd41e04c698e06 0x5ec24c8c6b884a 0x315a636c6e501de) (w 0x12c2637c47f0dca 0x1bb42574c718a6e 0x31d6287893c98e7 0x31de08b811d1345)) (q (w 0x1cfa5d0c1211741 0x12d263cc283050e 0x211c3124c7b823e 0x31e263ec6030f5a) (w 0x31fe141828118c2 0x1fae1db87630fd5 0x8ca640c69f0b2d 0x165a641c1c9038e)))))) (q (q (q (q (q (w 0xa045f24c85809a 0x20d443b4c87850e 0x32160258c849913 0x15d2645c40b076d) (w 0x4ec0c44c8d8aca 0xbf435d8732991f 0x1824302873c9923 0x325638587409927)) (q (w 0x1b7c6484c9786d2 0x211c3cd82109923 0x326e1b483969933 0x15be38c856f10cd) (w 0xea238ccb3f0e3d 0xa146474b3f8076 0x323e0118232850b 0x3400b80131001))) (q (q (w 0x327e10e830e993b 0x12c259fc1cf167d 0x47c1874ca181e6 0xf0c28a84b09947) (w 0xdc61b8839a994b 0x144a653c70b0e7d 0x2ba654c4970842 0x212c3114cab8126)) (q (w 0x21643284cad8fa6 0x326e19d8c9a995f 0x32c615782b50f65 0x5c00680131041) (w 0x2b5c11a4cb39386 0x12ca65bc39b196b 0xe5a5d0c6f11742 0x292c1cb4cb98fc2)))) (q (q (q (w 0xc3c0fe82329977 0x32fe64b8780997b 0x1cda660c7db072d 0x316c2584cc38e22) (w 0x283450c4cc598ee 0x331e1cd87d71433 0x8d25ebc5b317ad 0x10dc2cb4cc99072)) (q (w 0x8142b285bd186e 0x3cc1e184b0886f 0x125c21083c09997 0x2406f8ccd892a) (w 0x28f651e8ae6999f 0x1cc2668c51d11f9 0x334e12c83550c62 0x108466ac00d0781))) (q (q (w 0x210266bc495092e 0xd245924cd98fa2 0x2cb41cb4b2589da 0x146c28b87d2965b) (w 0x1dbe3b787a299b7 0x1e8a66ecad70725 0x33242cb4af795ee 0x337e2de8565040a)) (q (w 0x16ba5a0c5db1681 0xc1225cc4b90d7a 0x2862670c7d7141a 0x101a671c36d0a3a) (w 0xebc1d581d31636 0x28661b78a1899cb 0x16bc2d482a3043d 0x339e307856a8547))))) (q (q (q (q (w 0x2a9a663c36f198d 0x2e12674c3750a3a 0xaec6634ceb840a 0x33b606f8496998f) (w 0x2b52677c205196d 0xcd452a4ad58e06 0x33c624383ac94ab 0x2b2679c08102f5)) (q (w 0xbf267ac2c5012a 0xbf267bcb990d82 0x2904502448f891e 0x33e6220865a9483) (w 0x15d2158c2b106e1 0xdc636683b30c3e 0xc0a67dc4230781 0x164a67ec36b0412))) (q (q (w 0x2b2218c4350862 0x24f267fc0af0052 0x82c2cb4d018836 0xd0c38f43cb8796) (w 0x168422383da9a07 0x341607f820e8b43 0x2b405780290115 0x342622f85489a0f)) (q (w 0x6640cb82a50139 0x34363ea88929a17 0xe1e1c382510715 0xc421481710115) (w 0xc605480af04da 0x2b2a0b8c6d7092d 0x1cba136c6150e06 0x140c249438b8e92)))) (q (q (q (w 0x343e314872e9597 0xf6a688c32b029d 0x4345304d1380ae 0x2f2e02a8bca94c3) (w 0x228a68ac02d16a9 0x20942a44d1788c6 0x346608984b2904b 0x2c1e3818b071125)) (q (w 0x28ae276834f1455 0x12cc68dc44507b5 0x1ba42438d1d896a 0x348650289509a3f) (w 0x348e49f85c5128d 0x349631681f30b09 0x2f6a693c5d71299 0xa3c2d54d298c2a))) (q (q (w 0x15a42c2428f8b52 0x179c2b4875a9a57 0x34be23f84b49a5b 0x3c607880df0ffd) (w 0x1b9c2f38569051d 0x1242699c9471a63 0x140c39a4d3588fe 0x34e6540873e9a6f)) (q (w 0xc0a69dc1211a5d 0x21ba69ec1c90396 0x15a43614d3f941a 0x12526a1c6d51a83) (w 0xdbc1824d458dae 0x35261a189869a8f 0x12526a5c7030fa9 0x1b5c6a6c4910072))))))) (q (q (q (q (q (q (w 0x35463b484a89a9f 0x2fc1cf4d538a4a 0x1b5c6a784951aab 0x26126abc4d509ba) (w 0x4bc2ad4d598976 0x2cce599873e9ab7 0x1f644498881072a 0xb541a187d510ce)) (q (w 0xdbc38183a7074a 0x3004292880a9abb 0x202e1d283a301fa 0x1d1c6afc1b70ab5) (w 0x35560738d549ac3 0x352c4384d63892a 0x359626089849a97 0x359e25986a50929))) (q (q (w 0xd0456fc1a915bd 0x1bd464485749ad3 0xe8436485cb1913 0x13746b14d6b874e) (w 0x3cc2594d6389aa 0xdb44c583051312 0x269436e8d629adb 0x35ae30a8d6a9adf)) (q (w 0x1c0c1b7886715f5 0xe9c1d28559033e 0x35b257dc34305aa 0x298443d88e90fa2) (w 0x12fc2e889890dea 0x1b1c3708991130a 0x137416a86a51342 0x355c6b7896d09b6)))) (q (q (q (w 0x35bc37289549adf 0x35944c64d639ac6 0x355c4d08d631adf 0x358e2e985789aaf) (w 0x75c0fa893b1322 0x53c19782fd0636 0xcbe1d383a1073e 0x2c826b8c3bf19a9)) (q (w 0xe9416a834310ce 0x352c37a4b21874e 0x26444c285d11a97 0x1b7437082d5134a) (w 0x28ec24a89550d8a 0xe9c1d2847f1aaa 0x2e262978b889ae7 0x52a6bac085142d))) (q (q (w 0x354a6bbc1bd036e 0x354e07e83a50746 0x26246bcc4bf1309 0x35ce4b68d731af7) (w 0x35f600b800d073d 0x266420e8d7f88ce 0x2b4123808a9b03 0x31400b80971626)) (q (w 0x34441974d838012 0x281415685151b06 0x1f845138833072a 0x221c47488a90dca) (w 0x69c4aa888d1102 0x2c84390819f0342 0x1b1c3818349147a 0x140428289a51192))))) (q (q (q (q (w 0xdbc27189990a06 0x355c6b78d731b02 0x1ea4438432f92da 0x26142eb87a98dea) (w 0x14144d288c90692 0x35bc6b984e30a06 0x2692197c32f133a 0xcba688c6c70a06)) (q (w 0x35bc6b98d111aaa 0x35ce221819a865f 0x11a42af4d818abe 0x3616260898c9b07) (w 0x358a6c3c6ed0969 0x1b2c1d383a103be 0x362643886f49ac7 0x358e6b18d8b9062))) (q (q (w 0x9d40fb4d8d9322 0x364609e88c89b1f 0x364e1d383a318a1 0x1cda6bfc46d1afd) (w 0xe7a6cac6dd0a22 0x23a26cbc0bf01da 0x1b7443a4d919b22 0x14cc20f8d709b33)) (q (w 0x365c2ad85611596 0xcac0a8814f0366 0x353c35c87330e5e 0x1b4c4cc87470a06) (w 0x35644c44d71873e 0x1b4c2888a8b1b37 0xc8449d4d9d81ce 0x1f644188b1f1b3f)))) (q (q (q (w 0xbf44aa8341072e 0xefc59f8991130a 0xe7c07383a70742 0x368e23f8d9a9b43) (w 0xcac1b78da102e2 0x3674464814f0352 0x1b4c6b8898d01ce 0xe845884d71873e)) (q (w 0x1c044334b11874e 0x4ca6cec3a7074a 0xa6070817b0052 0x26846ab8d7112d9) (w 0xc7c0644d71865e 0x32619789a11ae2 0xbd46b8c7c5106d 0x12cc22284b49b43))) (q (q (w 0x369e281898c9b4b 0x32c4cc8da5002d 0x2a2a6d4c6e9018a 0x36a428686d3017e) (w 0x6940d48d909b53 0x12546ac8da69b23 0x262436980bf0196 0x1b4c43a4da79b52)) (q (w 0x12d4222853a9b53 0x36b62868a8a9b57 0x36be36985111515 0x1bfa6d8cd591319) (w 0x1e9411b4db38dce 0x36b63698dac9b6b 0x26846ab8da70191 0x108424b40c9865e)))))) (q (q (q (q (q (w 0x11fc6548a8a9b4f 0x369c24a4db78dae 0x32a665484949b4f 0x366a6dcc7031641) (w 0x35564c68d551b6e 0xbc26dbc6cf1b71 0xd0c0ef8b1f1ae2 0xc7c49d895505aa)) (q (w 0x26444c286cd0642 0xe846d18497077e 0x3244d2896d074e 0x365c19789a10dae) (w 0x22345734da3873e 0x36f616680b09b77 0x26840648da31aa9 0x368e4c68d57065e))) (q (q (w 0x36441b683431479 0x1b5c24a84e30d9e 0xc7c4aa4d918196 0x4f44748d911b7f) (w 0x25b46aa8d971b46 0x269419789a11aae 0x364a6aac98d0192 0xb544aa4d918b92)) (q (w 0x33841cb4d978faa 0x370615c839a9b47 0x2bec6bfc9991afd 0x3574590899d09c6) (w 0x1c0c18f89550d9e 0x370e2e089849643 0x14543818d0d14d1 0x1b3c16a83a7074a)))) (q (q (q (w 0xc7c4aa8b211b8b 0x371e54085929643 0xe9c1d186431426 0x26945908d549b93) (w 0x355c19789a10192 0x1b3463340c992da 0x371c5cd432f9322 0x1c0c1d383a30c86)) (q (w 0x20fc44b8a689643 0x1b9c2f586fe9aab 0x372e28288c89aaf 0x2f8a6e6c5e71b65) (w 0x138c2ac4be3833e 0x19c438e819f08a6 0x1f8442e88890736 0x319c41b8831106a))) (q (q (w 0x26944c886cd0c2a 0x319e28084929113 0x2c4658881df1b41 0x3686257805f0965) (w 0x26726e7c5e71329 0xcc467385f11642 0x4c6d380e3029e 0x136c1ea83d1132a)) (q (w 0x11fc6d084b50a2a 0x26644d281110dae 0x16d437480c9001e 0xee42b5833099cf) (w 0x14340718491029e 0xf541e880131b5a 0x1b4c0078111096a 0x1ba423f8da109b6))))) (q (q (q (q (w 0x15ae4cc80c919ce 0x474673c3d10961 0x141c0a580131ba3 0xe6a6e9c00f0a16) (w 0x36826eac36d034a 0x37226ebc6e908fe 0x36444c24dd98b86 0x25526aac5151aaa)) (q (w 0x355449d8dc5063a 0x2fe42c9431d9bae 0x1d144ce864306de 0x1ba41d383a30dfe) (w 0x370c4ce4d558da6 0x1b4c37486ff0e8a 0x35564b685151aaa 0x26926e1c36f1b91))) (q (q (w 0x25b46eb831d1aaa 0x196a18ec56b0192 0x16bc2d4821b0896 0x1ba43a586fe9aab) (w 0x377608884b49bb7 0x377e1ea86e90d7a 0x12c43558ddb1aa9 0xf542d7805d096a)) (q (w 0x1ba46974d558dd2 0x378e31485849bc3 0x377c2d7805d1bc1 0x15ac18e899507aa) (w 0x12d218ec6e90192 0x1184574456b80ba 0x24ec4c288310576 0xe842da85ef0aea)))) (q (q (q (w 0x2ba63668615074e 0x357231cc63903ed 0x26746df8d5d8d9e 0x377e3a3874b134a) (w 0x26326accd59131a 0x92c0a7850b0976 0x1cc426a84270c76 0x367417883350e66)) (q (w 0x2c7c41b882f0f8a 0x24ec4c886d103be 0x1b4c37f85ef0bce 0xb5437383a70742) (w 0x37846ae89a49bc3 0x378632f831f12aa 0x37844ce85eb1489 0x3c4b68d59130a))) (q (q (w 0x1b9c18e89890192 0x1c0c2e08dc29ab3 0x1d1c3a589a5133a 0xbe617c85849b87) (w 0x34da6f0c3210bf1 0x4c0a786350656 0x3584071853309b6 0x1f4418380fd11d2)) (q (w 0x24ec1028d931082 0x3c4cc8de10bea 0xc7c4aa82d51b86 0x26742e0898d0a06) (w 0x136c6b04de1932a 0xcac0b4814f0292 0x378437f86af0e66 0x26543698dc3001e))))))))) (q (q (q (q (q (q (q (q (w 0x1bfa0a4c98d0a06 0x288456586b30afa 0x5246d4899f1ac3 0x140c36989951b86) (w 0x18bc1e04149931a 0x28845658de18c52 0x2c446cf4de58a06 0x25544c885bb0da2)) (q (w 0x53a588cde5019e 0x2c44543832b02d2 0x140c0a488551bca 0x26346e18007001e) (w 0x265418f895505aa 0x10fc23680128293 0x2c462ad856109b6 0x3c6bb81090335))) (q (q (w 0x53c2998099065a 0x140428280130296 0x2634007899909aa 0x26742e08b209bcb) (w 0x6dc2ad8b110a2a 0x202c4744b219332 0x5244d28de51642 0x26244ca898d1b86)) (q (w 0x21043e88af48293 0x166c590c69b1017 0xe9c1d186431bb2 0x26122cdc36f040a) (w 0x32418e8d590292 0xc746cd414992da 0x146453441498292 0xb5436782f2863b)))) (q (q (q (w 0x366e1a082f29ab3 0x376636e80e316dd 0xd3c1794de588fe 0x5246b289a09bcf) (w 0x137426a84949acb 0x37ae6bc89a09bd3 0x1b6c6874ded8292 0x37be35c87329a1f)) (q (w 0x52e26d85310295 0x37c635786b91b41 0x52a588c7491621 0x29326f9c00f1bca) (w 0x190c15f85931506 0x114c237899d1152 0x374c00985591622 0xe9c4cc83a31aee))) (q (q (w 0x26542e283d1001e 0x444258898507aa 0x284c34886f4949b 0xd0450a4b1186de) (w 0x23246e9c0cf0d96 0x28ec6ec8de912aa 0x137426a8da10d4a 0x26144ca85c5149a)) (q (w 0x4446f984b107aa 0x26840648ded1312 0x35944c6896d0292 0x28ec6cb8870949b) (w 0x1c0c4c285c50dea 0xe946d086ed132a 0x262a6cbc6c7074e 0x23a44648a0114e2))))) (q (q (q (q (w 0x26226f6c1b7037a 0x26844d28d971bd6 0x137626a84db09ba 0x365e08884bf1311) (w 0x12526f5c2d505e5 0x52c35280e30a0a 0x37ce23f84b1096a 0x26740a5846d0ab1)) (q (w 0x17146e480e30a02 0xf444ca81330026 0xdbc6f983d500ae 0x266425f89890e06) (w 0x26146cb800f1aee 0x26344b680c909ba 0x268452689a51aca 0x136c56440c98292))) (q (q (w 0x52e23f8d7a8293 0x4c6bf44dd9476 0x2b2623f8a3a949b 0x1bd26b2c4bf1312) (w 0x35fe55e8d7790de 0x36417184870199 0x120c24a4d97820e 0x35f60098d7c9b93)) (q (w 0x293623389991499 0x35ea6bec9991af9 0x37ce27a8d7d1776 0x12ba6bfcd111afd) (w 0x11fc3768d7d079e 0x261425f898909ea 0x153c6bf8d93132a 0x153e4c8893b0ba6)))) (q (q (q (w 0x284439083491b95 0x1bd44d288710e06 0x138c2a78df30e92 0x264449d85d31a22) (w 0x23241a487a88a9f 0x153c2838509134a 0x138c4b6893b0ba6 0xc6c4c884dd1a22)) (q (w 0x339e0888ce68a9f 0xefc1cf8d118a5e 0x14045e98d971afa 0x35fe25f898909ea) (w 0x32426e854f130a 0x153e13d863c89bb 0x35926c9c5031ac9 0x3246b589911afe))) (q (q (w 0x26744c28d93134a 0x1b6c5e244dd89ba 0x14ac2978d7c978b 0x35fe1b783949acb) (w 0x14422180a51a15 0x352a052c1970266 0x31ca6a5c3a7074a 0x26241e7847f0a5e)) (q (w 0x26142e284bf132a 0x352c28084f51afa 0x1b2c16a8503134a 0x1a946a6839e98e7) (w 0x12c42578111020e 0x261425f898908fe 0x35b26a5c43f087a 0x171450689950dda)))))) (q (q (q (q (q (w 0xd045008ab30fae 0x6f40db88c911d2 0x262423f852f0ab2 0x352c36582d5097e) (w 0x352e4aa898518e6 0x2bc607e8af1134d 0xe943818d0d140d 0x367439b4d0d874e)) (q (w 0x1bd450a886f066a 0x17446b6c6cb05aa 0x108c1dc89911b27 0x21d44c28491019e) (w 0x35f468689a50dba 0x11fc298852b11d2 0xb5428a8d791312 0x352c4aa8c730d96))) (q (q (w 0x1cba686c96d09ba 0x106c20f84910d72 0x12045614d9d8dba 0x372e6ce8ac39afa) (w 0xbcc1a780e31191 0x125443380cf0f76 0x120427086a70e02 0x37ce36583a7074a)) (q (w 0x26442e883431429 0x124406783b9130a 0x2bea6fac6cb092a 0x1b2c6b5899d08da) (w 0x1b840a58df495f7 0x37cc6be8afb1322 0xb546398d4b1a1a 0x3244b684dd12aa)))) (q (q (q (w 0x35b42da85828297 0x124c24880cf0d7a 0x2bee36e83b90c6a 0x261406784231b25) (w 0x262423f88750922 0x31cc57d89911af2 0x52c4d28ac30dba 0x31cc0648d4b1a1a)) (q (w 0x52e4b684dd12aa 0x13762808ddf0aad 0x2672561c1b70a79 0x1d1c3a589a51aba) (w 0x14f40978dac95f7 0x15840db8dc5134a 0x140418f895515f6 0x26841fd83f709ba))) (q (q (w 0x2cc226ec96d0296 0x36444ca4b31868e 0x2642639c5eb130a 0x14142b04d0d9b9e) (w 0xb546a34d4b837a 0x317e2db8c5e9ad7 0x35b60a583211341 0x35e615f84650cdd)) (q (w 0x23a26c9cb1f1b7d 0xe8c2968dc595e2 0x37126e7c515074a 0xe8c6e78d7d0a66) (w 0x35944c48515074a 0x36dc4d24dc59b7e 0x25b44aa84e30a06 0x13746e28557063e))))) (q (q (q (q (w 0x13764b6814b1342 0x13826dbc2790c79 0x377c26e4dc589ea 0x13760a589a112da) (w 0x156a6e7c4851b41 0xb5457d83431bda 0x13d42408a3b12aa 0x26844b68dcf1312)) (q (w 0x36c1cf4afb8296 0x12046a684951b9f 0x265257dcafb09ea 0x8d46c881fd0b66) (w 0x1fcc3f787ab157a 0x176c15e806907e2 0x10f44ce89851152 0x35f452684690882))) (q (q (w 0x25b41d083a315f6 0xcba57dc4dd08a6 0x36440fe8995173a 0x1eac4188abd046a) (w 0xfc43f987f10fde 0x22a42ed82bd00d2 0x11a421e899d130a 0xe841d18d7d149a)) (q (w 0x37126efc71708a6 0x32457d86b70d7a 0x52c4d084dd1bbe 0x1acc6e24afb92da) (w 0x2bea6e2c0c90d5e 0x25b46ef8dc50dae 0x2bee26e814b1342 0x2e742d986b7132d)))) (q (q (q (w 0x8d46c881fd132a 0x1fcc3f787ab157a 0x22a415e806907e2 0x110421e899d130a) (w 0xe8c6be8a4d08d2 0x1d1c36984530742 0x1fcc1ff8dca8fe7 0x25b437f85b50a06)) (q (w 0x1d1c36984dd0192 0x52c4d08afb134a 0x3644541866c8fe7 0x22a42ed82bd0c86) (w 0x2934234899d130a 0x1cbc27086131afa 0x1b4c22980c912da 0x3260a589a10e8e))) (q (q (w 0xaf46c880691991 0x26744c288a90bb6 0x13dc6be8a4d08d2 0x1b9c4ca82050192) (w 0x26943f986af0d66 0x52c4d0896d15f6 0xdf46a940c989ba 0x26246be852d11d2)) (q (w 0x25b40648d65087e 0x35b449d40c989ba 0x10746ce40c98192 0xaf419789a4857b) (w 0x2af46c889951a5a 0xfc43f887ef1062 0x35b449d85db00d2 0x26844b683a10746))))))) (q (q (q (q (q (q (w 0x107c20d84530296 0x22a4236899d130a 0xcbe26e80c908de 0x34b44c885cd1111) (w 0x1c0c15f8dc3132a 0x1d1c2a889a506de 0x26144ce88a9065e 0x106c236841f08de)) (q (w 0x26844b684dd0192 0x2c7c68640c98296 0xc7c49d89551b22 0x25b41d383a10642) (w 0x52e4c2883f106a 0x2322197c59b12d9 0x2ba41a089a51bb2 0xbc425d898908fe))) (q (q (w 0x179c4c881df0da2 0x255416a832f132a 0x52c3e0896d063e 0x367c064898d130a) (w 0xcbe25d89888297 0x26521f8c0c91b61 0x52c37f86e70b36 0x52e190893b12da)) (q (w 0x52a26ec2bb0cdd 0xd0c178414b8dae 0x19b60738dce8aa3 0x31541e783d516a6) (w 0xe5c3eb8a0d144e 0x379446483410352 0x1ba4064898d1332 0xdbc1f8898908fe)))) (q (q (q (w 0x166c6cf47ef92da 0x1d444b687ef132a 0x36fc0a5865f0192 0x20ec4188d928297) (w 0xe9c4c2896d18e6 0x17c44c885f71276 0xe861d0814b133a 0x1b5c2cdc0e31515)) (q (w 0x138c27688c90fdf 0xc7c4aa86cf1b72 0x2694064898d12da 0xcbc0a5899d0e8a) (w 0x52e4c280c9131a 0x52c1f88c0d1311 0x30cc698414b8742 0xe8632b8686865f))) (q (q (w 0xe5a1f8c2270bf5 0x3246b747f18352 0x29ca064c14b1342 0xf6c257414b81ce) (w 0x222636e8a8a8fe7 0xc3a474c0e91515 0x7f411a496d86ca 0x68c4424995861e)) (q (w 0x269624284b2933b 0x2936378811316f1 0x1b8424885011b09 0x363c2c14a7388fe) (w 0x2ba635586bd0b12 0x12cc26884451af9 0x11fc5398491096a 0x261406481130de2))))) (q (q (q (q (w 0x32418c89a10dc2 0x32418c89a11af6 0x294e36d8a5294e7 0xc3a57dc749150d) (w 0x174c6b14b538de2 0x25544d0893b0d96 0x3241888319062a 0x3326268853a98e7)) (q (w 0x26465398c731321 0x1242539c34116d5 0x2b42639c5030dba 0x3632464c8c90572) (w 0x34362598d650772 0x17744c486f1090e 0x4b41cf8985097e 0xc5449d8991005e))) (q (q (w 0x32418889550d96 0x6f446488a8873f 0x19b4099819f0382 0x12fc2ee89890226) (w 0x255436583151276 0x26141cf80c90622 0x1bc423f8d0c873f 0x261425f85dd1312)) (q (w 0x24ec365839f021e 0x324188831512aa 0x14ea1cfcd6f1322 0xc644d0466d87f6) (w 0xe4a1cfc0c9073e 0x1e7c10848a98572 0x232613981f68423 0xe5a0a1c1430199)))) (q (q (q (w 0xf5467849918686 0x33c637684b10966 0x343620a84cb07e9 0x9c46a9c03b03ed) (w 0x1cbc35b85850eb6 0x358e3a28629150e 0x164c2cb828d0419 0x6ac0d2889e9acb)) (q (w 0x35be34a83049adb 0x330e12c83571985 0x27a2196c32d029d 0x9626bdc5c50bae) (w 0x1d8c68643298652 0x1c84179871f0046 0x242c1794d0d85e2 0x35f60848a929217))) (q (q (w 0x2b8a6c2c32d032d 0x12c2571c703069e 0x9441b04d8d8226 0x2db461e4d91848e) (w 0x364e49582bb15ea 0xaec2cb88391879 0x17c4490892b078a 0x7340e485b50bce)) (q (w 0x71c0e585509073 0x367625d89108aa3 0x2de26cfc319120d 0x146448a8db18dd2) (w 0x241c1b78b010a2a 0x1c0c0e581c90632 0x1940cf81329b73 0x1d543eb822f0736)))))) (q (q (q (q (q (w 0x2bd41b787cd141a 0xc6447f89070576 0x71c0e581c90642 0x1d1449580cf045f) (w 0x24aa6dccdb91266 0x36e448c874b045e 0x1f5c1ca422f819e 0x36fe18f89029b73)) (q (w 0x36fc2a8c6cf0aa1 0x367448c87471266 0x245418387c9153a 0x724085810d120e) (w 0x331a6cec0f30396 0x2464495851d034a 0x154449987470e8a 0xdb418487c9153a))) (q (q (w 0xc8418c88ff120e 0x3cc6ce88df0392 0x12d2117c22f1b7e 0x12fc4884cc78226) (w 0x2f265e489209b3b 0x36fe1a481a11511 0x1bd26e1c4c11221 0x2daa6e2c75510ee)) (q (w 0x36744974dcb8342 0x373e0d083969b3b 0x377e23981c1015d 0x17646f6c2bb1879) (w 0x37d62ee89109be7 0x140c4744df791fe 0x72457a48e98dbe 0x28346bb4df98396)))) (q (q (q (w 0x37ca6fecdf91bf7 0x7243a4892b15ee 0x72457b4dff8396 0x5c0e24af78396) (w 0x10a4268800d0026 0x2c42af8561089a 0x22840e084731bbe 0x24ac03282ad0572)) (q (w 0x2bdc6f98c83187a 0x23fc6fa8dff124a 0x241c18f831b125e 0x370c48c41c58622) (w 0xc7c49781c50853 0x184c19a8736838b 0x2bde6f688fe924b 0x72c0e487451b25))) (q (q (w 0x2fe65fc85949b27 0x370e1b787cb0e7d 0x37b638185190e79 0x37f26f9c31f1b39) (w 0x24bc0e289330d8e 0x37f61888907063e 0x24bc6fe85c51221 0x24ba6fec921063e)) (q (w 0x2982214c31f0852 0x38063768dff88fe 0x10a46f989151bfa 0x1bd418d8df68853) (w 0xdb469e8a0d10de 0xc44483842911be 0x24cc18f892f0d8e 0x111c1ec41c5838a))))) (q (q (q (q (w 0x154246fc5ab0853 0x37ce0e28903153a 0x247463286151255 0x1b3c2da85f50bee) (w 0x240a2fac1c51206 0x16aa632c1c50aa2 0x2c644814df78d52 0x37cc3e48907038a)) (q (w 0x176437a4dfd8392 0x37f418c8d9c9c07 0x381618389069bfb 0x18ea556c3351559) (w 0x244231dc42b04f6 0x283458c48399072 0xcd406782ef0f76 0x1bac3998495120e))) (q (q (w 0x140c52286af0d66 0x240c0e381c90e8e 0x37f449986dd038a 0x1ccc28888be9c0f) (w 0x1a4417883350682 0xdbc3e48b01153a 0x1bac483851915ea 0x71c0e581c90d5e)) (q (w 0x24cc36e81c51206 0x1bfc70389191bfa 0x38266fe89330dba 0xbd25c3c0cf170d) (w 0x1f245808a9d0d22 0x72c0e48af506de 0x367c0e28903038e 0x24647048519045e)))) (q (q (q (w 0x20e641c8d9f9c0e 0x34f461e838d05e1 0x72c3e887ab0f8a 0x16d40e28903038e) (w 0x23fc6cf8319120e 0xcd457c4d3d8642 0x72c0e486b90e62 0xc8447f8d930dba)) (q (w 0x37f44998319120e 0x34f441b85770c26 0x367c2da81c7039a 0x2be60e289030da2) (w 0xbd43dd8a0d1bf1 0xec457c8171019e 0x72c69e88370af2 0xc6448381cd038e))) (q (q (w 0x240c3688d9f0b6a 0x20e448e4af9838a 0x367419088ff15f2 0x140c6f788749073) (w 0x10fc2b048758dba 0x34f61ba839695f3 0x166a172c2e50665 0x223445f8ae709c6)) (q (w 0x154438187c50b4a 0x24cc48c86cf0686 0x71c0e587450e96 0x240c41c89150dae) (w 0xf7c2cb4333838a 0x1d5441a82330af2 0x7243dd87c1157a 0x240c36881cd038e)))))))) (q (q (q (q (q (q (q (w 0x2dbc45f459b838a 0xbd44998341019e 0x1b442cd855105e2 0x17ac48e89111242) (w 0xccc60685b50be2 0x71448181c70396 0x20e448a847f0dae 0xccc19088fe8667)) (q (w 0x15462ed89108667 0x247455e85e71791 0xd0461e88630f46 0x22fc19088ff0576) (w 0x7340e581c91bb2 0xccc49581c51206 0x16d441c891508fe 0x7346328932839b))) (q (q (w 0x20d42fa8af68b37 0x37cc3d2859b0f82 0x24cc2da83331256 0x376445f41cd839a) (w 0x319417789330682 0x11fc0e28903038e 0x30f22cdc839122a 0x166c3e087550aa2)) (q (w 0xc8411788ff0576 0x20e448a81cd181a 0x38120e6c3331256 0x72c0e480f30226) (w 0x1bd2117c839122a 0x37d449743338d96 0x379445f4551839a 0x704239855e8b37)))) (q (q (q (w 0x17d623f8d988b4b 0x10941e04863819e 0x24663708c6a9223 0x247624a817b0926) (w 0x2a045cd4921866a 0x141437084949257 0xd042cd893295ef 0x72c3dd82f118ca)) (q (w 0x1b2c41c8915038e 0x73449781c51206 0x2bd418a89068b37 0x72c0e4859b141a) (w 0x166c2a888fe8b37 0x22fc0dd88a08aa3 0x8bc09983410572 0xbc40e482310fa2))) (q (q (w 0x33c3d58c8300ca 0x1bd443d87c505ea 0x24bc365859b11fe 0x71448181cb039a) (w 0x159a0e2c551038e 0x10ac2a741c7874e 0x72e36b8a8a8393 0xa3a0e6c5b917c9)) (q (w 0x1b9c6a1422f8dce 0x153e3788d3a851f 0x30d22a8c4fb10a9 0x1b4443e45678b86) (w 0x20e60d0886c8b37 0x333a42ac5cd172d 0x3c68f486d8dca 0xac60d182b090fb))))) (q (q (q (q (w 0xa6a450c6cf15c5 0x3a460f429b87fe 0x23fe3018c40917f 0x33a2481c1a91649) (w 0x16fc5884907834a 0x24be36a8d62922b 0x21a2499c6cb15a1 0x1b7c66948698da2)) (q (w 0x1c6636687189517 0x16c22b7c71b0add 0x30da2d6c5ad0d62 0x120c43645b18b7a) (w 0x21b63658a148e37 0x28aa497c5f1125d 0x174c4ec4a158d9e 0x1b442bc4a2b8b8e))) (q (q (w 0x348a568c56503be 0x18ec0bd4ae39786 0x2d46428b028c77 0xbd41788283064a) (w 0x1f1458783070462 0x81416a87d10f56 0x97c1784b03838a 0x1eac3e28b030462)) (q (w 0x8c2581c20505aa 0x16f464382910ede 0x1d7a148c5b1040a 0xc1c0128c85016a) (w 0x20c450682f50af2 0x1b443d287a3153a 0x159417f80c905aa 0x71410285bd03be)))) (q (q (q (w 0x1f1452f8b028edf 0x297e17f80c905aa 0x841ef8413076d 0x297c41b85790aee) (w 0x1ecc3f4876f0466 0x8142de85970da2 0x77c16a82910aca 0xa460e285b10c0a)) (q (w 0x11ee386847b0d45 0x104c3fc87e7076d 0xedc23d87ea876f 0xf7c20982610522) (w 0x297c41b85790aee 0x10dc17f80c90da2 0x10c11885b10c0a 0x8142de85970466))) (q (q (w 0xbd2021c1c50aca 0x6cc0a843b783ca 0x7ec0bc817b0012 0x13fc54743df9732) (w 0x1d1452144138e1e 0x13fe211873488f7 0x1b4417a8d710af1 0x1c3653d85948d47)) (q (w 0xf02141c2870506 0x1dbe6d3803b0afe 0x32723f3c3c50b25 0xd6439a47e993ba) (w 0x6bc0a747eb8c62 0x26d2521c19b033a 0x297e60989df0ba2 0x26aa53dcb0d131d)))))) (q (q (q (q (q (w 0x2c464dd8b03897e 0x2c9625e84c11351 0x156a2a2c2d50a89 0x142c39b4af995f2) (w 0x11b4284855c96df 0xa04146866e972f 0x307e41888689793 0xdbc16a8ce10729)) (q (w 0xa9413b8328986b 0x66453c817502ee 0xc0c0258100854b 0x1842584329860a) (w 0x15c2584a7980ba 0x28e437a4c3780a6 0x1d0a61eca071473 0x3f418441398272))) (q (q (w 0x147c39e4c4186fa 0x148c3c04c658e12 0xe52641c1c50a3e 0xadc643c88d0fc2) (w 0x11a40064c9d9662 0x1ba423d4ccf88de 0x4de0e2813688f7 0x2ea214ec1c50539)) (q (w 0x7144874ba9838a 0x1d4e0e28752921f 0x1d5a002c1c50009 0x7143b14757838a) (w 0x1d660e287588ec7 0x1eca3afc1c50ebd 0x7143da47b3838a 0x1ec60e287b08f6b)))) (q (q (q (w 0x9123aec1c50eb9 0x71465f4245838a 0x1e060e28780997f 0x242a658c1c51961) (w 0x714686490b838a 0x334e06e87fe838b 0x2352670c4eb0a91 0x10543c04ce99bca)) (q (w 0x11840f185490ce2 0x27ac2f489b713c2 0x1814519864b0c92 0x209c3ee88610b6a) (w 0x1522519c3990fbe 0xecc22c8575082a 0x193432781e30f02 0x17cc4f589b713c2))) (q (q (w 0x209c51989fb0bda 0xe643ec87df1062 0x268a519c5b50c0a 0x2ca2686c0d701c2) (w 0x1d043488ac1034a 0x271a68fc3750a3a 0x152425d84e31112 0x1d445c89b708c6)) (q (w 0x70c2718cc29113 0x117c0ea81330a92 0xb0c31488b90b0a 0x1b6c4fd83f5059a) (w 0x2784321864d047e 0x9740f1820f1466 0x1d8c3d887a104b6 0x7f414687590ebe))))) (q (q (q (q (w 0x2c6407980b501f2 0x27fc4448aa11432 0x181429f817d13ea 0x1a4455f8a050e86) (w 0x14743a0870b0d2e 0x8c0eb8227019e 0x1f7c41387d7141a 0x6941ba8d1f072e)) (q (w 0x1e841074889873e 0xa342c88a338ebe 0x286458c80b501f2 0x25c2661ca0d0a3a) (w 0x330c2608d23862a 0x1d0c1cf88890dea 0x89c28e87410d22 0x1f6c55787d70046))) (q (q (w 0x6941ba8d1f072e 0x62402287629113 0x34c0ac80d1030e 0x61c02281889a77) (w 0x22243df82f09a87 0x147456087410d22 0xdd40d28cc106ea 0x22262228cc88f7f)) (q (w 0x2de424a8cc1896a 0x44c378847f0dba 0x12f466189411272 0x5f44a8894f0dea) (w 0x330e1cf80cf0a7e 0x11fc25988890929 0x222623f84b50de2 0x44c36e89a90de2)))) (q (q (q (w 0x25c4260853f1352 0x8ac58789b90982 0x8ae37a84bd0982 0x14fc37881131111) (w 0x12ec4db48898db6 0x2d407c858c9ac7 0x271c44489811432 0x8ac4ff89e11ac6)) (q (w 0xe7c66181df03b2 0x1d0c3028ac102fa 0x1d043858691140a 0x283406783750a3a) (w 0x8c3ed8aaf0fae 0xe5c3ec8a9d05e2 0x1a4456081a50f7e 0x347c1ba851d0e82))) (q (q (w 0x2c641028b728457 0x34c44f683191306 0x14741ba87430c82 0x278c0ef8b728f7f) (w 0x8323dfca0d0f7e 0x3214106c75f0f42 0x11c1064889816a 0x22240c3818b016e)) (q (w 0x118c670420d8b22 0x2064047813b098a 0x1d8c3bb87850ff2 0x1fdc40a48198eb2) (w 0x3072444c4c50bc6 0x125448b89bd077e 0x152427181cb0926 0x1242cb888907da))))))) (q (q (q (q (q (q (w 0x62c05b8819007e 0x307637980cf030e 0x330e4a0831512e5 0x11fc6d884fb1b55) (w 0x3cc66186e90396 0x1934327820d183a 0x147429f817d0c86 0x83636980cf0c0a)) (q (w 0x11fc3748dab1b61 0x1fec22c84c4983b 0x194442888570f5e 0x3074079818b0526) (w 0x138c27d8549086a 0x14fc0be8cc30396 0x1fe242bc6f30c0a 0x118422e84c50fea))) (q (q (w 0x250418b8972983b 0x30742a484e30396 0x147410688570c92 0x83637980cf0c0a) (w 0x215e1908d331289 0x83425d8321127d 0x1a5c55f8743034a 0xdd428e87410e16)) (q (w 0x2d405b8186841b 0x4ec3c1877a816f 0x764106478381aa 0x1c2c302875d03c6) (w 0x62c14980230e82 0x14741ba8743034a 0x78c0ec8856841b 0xf8402381370b2e)))) (q (q (q (w 0x131440c83ed08b2 0xa4c37986050c82 0x117c04740478876 0x1243ac87770ff2) (w 0x83440780470952 0x10ec3c181590a92 0x338c0c3818b0526 0x8c34b86050d32)) (q (w 0x69405b8abd0e72 0x1d0c55f878d0f7e 0x147450287410e16 0x178c6b2404786ea) (w 0x1ec432881e303b2 0x8d2024c8530c0a 0x1e4c047c1e70bbe 0x17842ba41379086))) (q (q (w 0xa3409b818783be 0x124120864f050e 0x1fe4207845f00d6 0x181421a8c8b08ae) (w 0x12642187e50ee6 0x1fe409bc43b0311 0x1242a484eb02b2 0x1d643af87630f42)) (q (w 0x262c25d84a501f6 0x2afc3a186051582 0x1d0438586970d22 0x69405b877b01aa) (w 0x12601183750a3a 0x56469d813707e9 0x215a09bc60509d6 0xa1c63e8cb70aea))))) (q (q (q (q (w 0x321402586510482 0x1fe43d7875910a2 0xfb422c83e707de 0x4dc2a48435183a) (w 0x203c06a8049098a 0x1a4430286410ef6 0x1d0401186f30d2e 0x2dc3a18a05157e)) (q (w 0x1261ba851d034a 0x193c1438187011d 0x2224642408f8482 0x1ec432881e303b2) (w 0x1fd43ca87f7011e 0x102c2628811102a 0x30743d6840f08b2 0x1e0c0ac8549086a))) (q (q (w 0x12c02080450312 0x1243f1875301f6 0x1a5c3488605008e 0x2dc55e80230de6) (w 0x2afc3c68a0d034a 0x14743a0870b0e86 0x1e9c413839f06ea 0x1f643ed87df1062)) (q (w 0xdd40d283970fae 0x694593822b1a3e 0x14743a086911582 0x1d64429404186ea) (w 0x77c4a040458ca2 0x19743444047937a 0x23e65c889a8093 0x1060d283750082)))) (q (q (q (w 0x2de13a82690d11 0x3ee0f3875f0f31 0x1d643d987850509 0x118409c41378ebe) (w 0x836230866e830f 0x5c00680131089 0xd9c658422b93a2 0x1652134c397073a)) (q (w 0x46425942858d3e 0x13fa149c4870de2 0x77c17a43ed8842 0x108635d8ad28817) (w 0x9e613d827902f5 0x10d60888c370265 0x115e3d6881b09e1 0x116667883db0961))) (q (q (w 0xbc4179802301f5 0x1cf4219866881f7 0x21844378a270c92 0x9441af44ff90ee) (w 0xf542d745df848e 0x19422f0c6ed042e 0x107c2ac45e3850e 0x29c45004739884e)) (q (w 0x22523b9c36d060a 0x81439f82310f4e 0x1dde38186430b86 0x182c30886db0e61) (w 0x1e1626089b28f07 0x8da3cac6ef1851 0x1842d4479983be 0x183c30687a18b56)))))) (q (q (q (q (q (w 0x1f8e5b682348f7f 0x27d43f2c4bf1365 0x205636987308fef 0x284a40cc205161d) (w 0x2abc37a48438e06 0x182c308881490a7 0x215e260822a902b 0x1fca444cdc5046d)) (q (w 0x1fce3748dd708fe 0x1e02569c4e315cd 0x1a7c3f34c1d8c3a 0x30a63e28abd05e6) (w 0x25f4102837d0611 0x3cc086811311ee 0x3216102823498fb 0xbc41bb82670521))) (q (q (w 0x283454e82d51032 0x20c42bb87a3157a 0x16f42b281df0f4a 0x1b0a65cc2311917) (w 0x183c308847f0de2 0x365446b4ce185be 0x75c2c24ce393f2 0x16146a985829a3f)) (q (w 0x183c305824d1a67 0x17c02d8a429a77 0x37fc4e84a43801e 0x354e37689b30982) (w 0x235c6b2c1a11109 0x15844ee85050d92 0x70434086830bca 0x94c12682cf05a2)))) (q (q (q (w 0x23dc11e85b5055a 0x270c4e8847f14c2 0x364e4d984bf0982 0x364c6cec2390b55) (w 0x28e26cfc60f0c1a 0x27e46d5ca050d8e 0x11cc342874906ea 0x14542ee84c113a2)) (q (w 0x354c52689b311ee 0x87c1ec860b0c1a 0x367c4a582cf05a2 0x364c2d587bf0b52) (w 0x1004129860d049a 0x1f944e14d938c1e 0x1f964fa8d930dda 0x183c30685ef1b39))) (q (q (w 0x1a126c9c7e50dce 0x8bc4e8874b08e6 0x364c16782d10bd6 0x94c306824d0fca) (w 0x2c4a3f2c60f0c16 0x53a6c9c05f00b6 0x16c6c9819d0362 0xe14202800f00be)) (q (w 0x1cba0a7c25304ae 0x67630586110dba 0x94c4ee81eb0b09 0x7ae307860b04ae) (w 0x1e56307860d0f29 0x1f445138ac10605 0x235a6c9c87b10de 0x11fc6394d9d96de))))) (q (q (q (q (w 0x1b7423f8d4c9b3f 0x15343984dc58a06 0x281419a89f90e6e 0xab43058611072a) (w 0x33f43c0454d8a2a 0x1c2420782670862 0x19bc653869b0d2e 0x16fc3218a131762)) (q (w 0x279c15689990c02 0x289c55e8a0d0fca 0xd0c4b2440f86de 0xd0c671443193f2) (w 0x182c30883350682 0x277437181ea99c7 0x129e253830883d7 0x99e13182670aed))) (q (q (w 0x25f2637c50518dd 0xab41ca836f062a 0x37ce2e289b29bdf 0x1bd443d87e11bdd) (w 0x1f944f38ce31be6 0x37be18d89650d96 0x37d619b833f0f69 0x27d26fcca570729)) (q (w 0x25f26f7cdef0642 0x34ea6fec36f062e 0x32e2702c6d5063e 0x16f410281df0da2) (w 0x381e18f89649973 0x38144ee8e099972 0xab43f289e71296 0x382e18c897c9c0b)))) (q (q (w 0x2bd2702cdef1c0a 0x21ec3e882051902 0x23da706c86f157a 0x293453085151722) (w 0x38325c8c47f0de2 0x2e444be8c8507ca 0xab44d984bf1386 0x289c43d87ab0e06)) (q (w 0x27e436386f510de 0xb3c23986850e92 0x934168860d0c16 0x252c2e389d104a6) (w 0x27d46f787e513ce 0x3e59c0a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,8117414157133615906949),(24,66800826099900788803485832),(32,53330340913183),(33,59488956659663841706005026728650768388),(34,2271904729128194831414527776571396),(35,8412679160296561352741),(36,596758434119235748101247860910),(39,130868802688602808906743815),(44,113260906135695),(71,210560637960224),(82,67103094448298091678449812),(91,8892402627796626940069),(97,75566940623001154357469331),(100,1491011),(120,815243901531111464),(125,419247151880939454853230208444748456411142),(145,963870386419851397),(155,1753254225954763819422961832527388271059811970501207703556),(156,34156213156235533949059120),(161,66196437058138960729112723),(164,1153045214363123867),(165,134155788238981),(167,71032583153044583131259015),(179,837758051981418645),(184,136903292125332),(195,279807698175895012606894129200),(206,140754468823260),(226,284377893859581743626061815833913518716677039432286214),(227,222108194734179),(228,138554573168781),(229,136903963369620),(230,13208413752811003355174),(243,10773348923201055662084),(244,10773348927599370608644),(245,1058473467928977508),(251,810742502202318980),(252,1026919682631073957),(253,1026915284316102788),(262,111225344864159682557190192),(263,10847144907794660253702),(264,14647174191377277050886),(271,819750800968704134),(272,1035927981531660455),(273,1035923583082487942),(274,1035927981531652230),(277,1008926177124515936),(279,9187550532977523703905),(290,1769972931565568044),(307,107598678058756990325727277),(308,122113314174699270299787296),(310,37783101322570960462135344),(311,9445818464106941382829),(316,8744747577974843482260),(321,886458763716739078921877053478),(322,13208364209916566986790),(325,1396146124410445839),(327,9224493560170953719986),(328,886396201694690895436865437737),(329,122060220588179),(330,128452426897000134244352014),(331,74357940935341590908985522),(333,557135889458790364289495687303),(334,20771479608898944531284343423091736617),(337,609136625549358428175966994566),(338,38884422116383384638206448489983033492),(344,175925014814737),(350,140754468610253),(370,75564874335441879613825181),(373,837769598330101906),(375,1387141674136010772),(379,92368976379944),(380,73753182904656193364926645),(389,15643230826159879274527),(398,1720443783642538039),(403,130870721258093759498174490),(404,767606847874518221259964399634),(406,981889732597473426),(407,115461603292203209733185598),(408,9076897086833086128283),(409,206716307046453),(426,9335106447525834768546),(427,9335106447525364908189),(440,107599010100150317097787465),(451,12819284126),(453,76473782561672966145056988),(463,67),(464,77380144848956864486310063),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(475,93091568209844249846513669),(480,125358017388676),(485,108202698242201285713911815),(486,12027664488512367419398),(491,126458200178887),(492,117661570228358),(493,126457663250566),(494,126458200121478),(495,310374907631947240924395466014091417723028),(497,911158025127196106314228301833),(498,129208186970208),(502,1153060606586691772),(504,1117020816129425449),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(513,986377388634980484),(515,119860593524899),(517,93091568209844249846685716),(519,1022649702295895571256320696375),(521,1153060607526084765),(524,129661279064764051601522700),(528,1153060608667254963),(532,131406002446470),(536,138554237157437),(538,999917325514866823),(539,13208332683068297371689),(555,262472305979671133941301526556),(556,67103316016394208050987140),(573,1139547611097530583),(574,1801489334743490578),(583,73752629344685452112052388),(585,14765555860),(589,138005085651092),(595,93695256293359970259755046),(600,122060220711062),(603,2535603292889062655211326757535792),(604,609136625549340423124380074134),(622,13577312605488242360361),(639,13909394532861196697679),(668,3578916077419572281373),(674,563003283426680870),(678,945882913082669277949625507902),(679,118210789040263),(680,140754468872411),(691,13208377720165559099433),(693,9076766473646993891463),(695,1022576255403432186992226877477),(707,1062977070777794724),(710,3456759802112509794809503356636015011421011972),(717,107598382910851808959569961),(720,131407277514886),(722,1153054010859307153),(726,1071984270166769830),(728,13208364209366676987945),(751,103915929854108),(752,8560329705974398263431),(753,13503521126143398363185),(762,139103322169492),(785,13429734148748914294828),(786,13429788193594314162220),(787,13429788191944442740780),(796,71637304344289428509073540),(797,594282856124500891624589729940),(798,1135039063399170220),(799,5192920853161189796119410466488524),(808,13503521126143398363182),(813,131957436039342),(814,131407076245678),(822,1008928925903593630),(844,210013029818430),(848,13208377720715449483334),(849,257522057164172478927826354196),(876,136905640345652),(902,886458763938104537795170590758),(906,138555311210682),(908,940942028867007175288410374204),(909,15302303891),(913,1711436585126035516),(914,309519165702405850142901403680),(915,13540387581146570522690),(922,1153060608667254972),(924,1067476821644779680),(937,1751936540138848260),(938,3481897),(939,1769950938648330244),(940,1787965337157812228),(941,9187541525778134745284),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(945,1842008532686258180),(946,7748447747163028619411),(947,126035128903311657187844116),(948,1544786353395785750),(949,3514653),(950,11843318661460032880688),(951,9003060562145381228692),(952,124826092160020613624643610),(953,2213857014314522877974),(954,3318025),(955,309519165776057714599822434340),(956,3481873),(958,3252503),(960,262470492037476332793191841836),(961,1153060608600219836),(962,15771574369),(963,3318043),(964,3416349),(965,9445872513900344999997),(966,3383583),(967,3547423),(968,3318049),(970,1058473471284535465),(971,3252517),(972,89464348029142593159110664),(973,3186983),(975,3252519),(976,9076870068535266394247),(979,3449129),(980,4612231017760954220604),(981,3547433),(982,14352044320389790793794),(983,14499618272979467206722),(984,1783483730447679532),(985,1819512527466643500),(986,1842030525603495980),(987,14794766178158820032578),(990,72845455256526777146785932),(991,1108014716520554631),(993,15790975927630359339028),(994,3547445),(995,2924855),(997,3137847),(1000,3547447),(1001,14942340130748496445506),(1002,15385134060406556999730),(1008,3547457),(1009,11474343214599618478088),(1010,15772475569),(1011,108202919607636519910301769),(1012,1026940575633997924),(1013,9445872508950931742893),(1014,3318087),(1015,136903963369629),(1016,1441205211233746973),(1017,1121522765952377038),(1018,3252569),(1019,16644923479),(1020,14610298737421724516418),(1021,3318105),(1022,129202415255684),(1023,756685010740740136),(1024,1026900988382969956),(1025,80273342496840),(1026,886458763716739087168616841238),(1027,3449175),(1029,197366028582950),(1033,1134987379439861884),(1034,1153060609539793084),(1035,1080944183911415920),(1036,11437445230550093045801),(1039,12950091770787864870978),(1040,963850593599782998),(1041,1589822349669490710),(1042,14056855885013754445856),(1043,3514721),(1044,819735405523927094),(1045,240188780772685948737334542358),(1046,1035908187637710950),(1048,3416421),(1049,3449189),(1050,3481957),(1052,3209981195945246973981),(1054,3449191),(1055,3481959),(1057,1720443784716410942),(1058,1008886589873487968),(1063,810728206269186100),(1065,231455318769768),(1066,13577366650332836864017),(1067,8265123243004034752585),(1071,4612194981816907989030),(1072,3481969),(1073,139103322169365),(1075,15237560107816880586802),(1076,881506399244266231986032812052),(1077,4464634540573118038048),(1078,4464580473187998277652),(1081,3121529),(1082,1153060607928795284),(1086,1121522765482082451),(1087,7221300425026880611667086758289449),(1089,125908846542981),(1090,4464634540572312600607),(1092,36574286156368385428193288),(1095,3137845),(1096,138548934582325),(1104,1711436584387518493),(1108,11806195463339110563857),(1119,990891434696556676),(1124,810740302977540228),(1125,125352446599209),(1135,609136625549358436973200851078),(1136,711649014467035166),(1140,139103322169525),(1141,118207634505758),(1151,307042076661112988414421516332),(1153,4612235521360111583261),(1155,60479649480735),(1157,419247152002633912475140212974032112369668),(1159,419247152002633912475140212974033521770502),(1160,125357547167876),(1162,14095005892302026367031),(1164,16443285645),(1166,8117513251718782230676),(1168,8117513236325418041405),(1170,9335178535359059173437),(1172,126034354072493372836585513),(1173,1616859344019447902),(1175,76473745654667421699965096),(1177,4464580469339237646365),(1182,1117012568181407864),(1195,887309742778802308),(1206,9076622340864584368191),(1207,1116993323036344440),(1219,4612194980714644938793),(1221,1396163716932059167),(1223,14020088513050473963580),(1224,1441220604396478496),(1225,562997785868541983),(1226,49186425787276915460773513363131277320),(1227,633901773896676373164203933900),(1229,5192923329948036532075826305982661),(1230,4464634540572312592401),(1231,9445872508401713160340),(1233,1116972980930379896),(1234,1108007568822427798),(1235,1396163716932083743),(1275,1711506404651393084),(1280,1441184869798633501),(1281,76473782579684608089497653),(1282,210015110283326),(1283,1720443783440949279),(1284,6383316631413488566420),(1285,108313439240333),(1286,3383607),(1287,1720443783642275871),(1288,3416445),(1289,1720442135448969278),(1290,4612122919272450531357),(1291,544759509646406076895413289100),(1292,227055459819542),(1293,1116968033195065393),(1294,8302039248048467902494),(1295,3121473),(1296,1153060608667254932),(1297,1396149973036736534),(1298,11437373172956055117855),(1299,3383679),(1300,3137917),(1301,1035953266741813289),(1302,4612208486567536721951),(1303,83021986971678),(1304,981885336094474395),(1305,252559716987521837668862312452),(1306,8744567407048492089396),(1307,13208364209916567396422),(1308,210564597842024),(1309,14765670581),(1310,4612208486565859000352),(1311,936835043887792261),(1312,194072191680574),(1313,67103426665348848495616135),(1314,140754200477928),(1315,8053489704),(1316,1013397337400311944),(1317,176479804309566),(1318,14899929271),(1319,206716307046499),(1320,2548021),(1321,9335137996365948010692),(1322,9445872513900344090685),(1323,2629941),(1324,14130642861308592652320),(1325,1873531533873512480),(1326,210015110414430),(1327,131956697145449),(1328,1108009217821393055),(1329,210015110414398),(1330,228702445502496),(1331,210014908956727),(1332,210015110283319),(1333,3137857),(1334,562997785398607903),(1335,549499631839871008),(1336,2629943),(1337,36574286156371133603242013),(1338,85769960357916),(1339,9999646748),(1340,122060220457095),(1341,63145550647122476797166260155119534116),(1342,11363739315200122454036),(1343,11363464595622852853780),(1344,3137895),(1345,3023207),(1346,136349442048052),(1347,9445872508951536042172),(1348,4464634540573252354080),(1349,5192923331761462141452026243301538),(1350,107598678058756988312379428),(1351,9445872513898734067869),(1352,309514329740872984489537830943),(1353,716158662482231432),(1354,1720437186975481918),(1355,139102315061396),(1356,9445872513900345041084),(1357,3624304680),(1358,3416373),(1359,7181090856),(1360,11342381110),(1361,9445872508950931939516),(1362,2271904730338006202848682145497134),(1363,495447640218402848),(1364,34155880916661280966967316),(1365,88521222914078),(1366,1153060607592603709),(1367,3449209),(1368,3088705),(1369,36574286156374983437443101),(1370,36574286196931569809358865),(1371,1013396237888684168),(1372,85766739304501),(1373,1013428126947205270),(1374,3383655),(1375,210013231210558),(1376,210013029646387),(1377,8302039255747332260001),(1378,9445872500154973159629),(1379,123153356161064),(1380,14765711541),(1381,139103322013844),(1382,131407076188334),(1383,77380144857964063808397509),(1384,107598235332395619655786537),(1385,1711489362825216060),(1386,4612194981814290743328),(1387,2629929),(1388,2287666511357753475104),(1389,3121461),(1390,175928370397215),(1391,1441205211099488285),(1392,4279914871318385000468),(1393,126455112474729),(1394,37783433390988083551780924),(1395,1711436585662906428),(1396,70126147096801536703266948),(1397,37783211921946417083858982),(1398,1860055372090761247),(1399,1711436585663037500),(1400,28412966863746267110350879),(1401,16710549556),(1402,170427993702438),(1403,1031448023820116116),(1404,1153045214430617760),(1405,9335137994716412084412),(1406,270246217567748128),(1407,270246217769074720),(1408,4501428926438655279142),(1409,123153423269975),(1410,5111771407403575510474127448834244),(1411,1724947384545017916),(1412,623994323983129723818510745733),(1413,11363716799950899028004),(1414,107598936367221066481573924),(1415,1396149973036736550),(1416,123159664599136),(1417,67102098387169056237207694),(1418,10920981453922841731110),(1419,1711436585663037532),(1420,170427993727014),(1421,76473634987712128990462130),(1422,4501428922590028939295),(1423,107598124629397786098835497),(1424,197370592026662),(1425,8855464076159572877366),(1426,14362288225),(1427,35061136435334504106983456),(1428,35061136435334504106950676),(1429,633898146676441616215547707565),(1430,37783433390988081404280864),(1431,4612235516959112167456),(1432,14020088513050675388461),(1433,7748821340808228381947603509018673),(1434,67102393593621030745907350),(1435,1396198901773951014),(1436,114852565098911131373248581),(1437,129204898652212),(1438,1950092727203282982),(1439,108312969494662),(1440,1080989261941514281),(1441,9261364506677514371220),(1442,75566055071195379098968221),(1443,66497856775238581375606917),(1444,9335097462319832473764),(1445,1445724207648047164),(1446,4612208486565724741664),(1447,134154512662621),(1448,134154512211989),(1449,7932955736241568268438),(1450,1044961022799282309),(1451,4612100382582146121760),(1452,9187541525778134745252),(1453,89464237222577360865640456),(1454,1108003719926767639),(1455,66497856775239681491239059),(1456,62870636653085369849487502),(1457,14020088509750529458227),(1458,7674566190327676371077),(1459,63475173286816934754680979),(1460,7748434239113395355795),(1461,4464634540573117906975),(1462,2548009),(1463,76473782561670216627486877),(1464,66499000599473590939918484),(1465,138555176222760),(1466,1396146124611698719),(1467,114852565098911132782731356),(1468,135254830145686),(1469,114852565098911132782338093),(1470,1135011022027194523),(1471,67101286662874168734933134),(1472,1441184868859117585),(1473,35062058772539289297477652),(1474,2287643989510319243286),(1475,14764515349),(1476,8302025743298712887456),(1477,1013423728967811229),(1478,134154848600212),(1479,175932665479228),(1480,14094370941936017531002),(1481,210014908899359),(1482,92368977051688),(1483,77380144799411770892746909),(1484,125355601207437),(1485,1720442135448969310),(1486,1121523316177813670),(1487,9076811512392852299974),(1488,74961592138865116760277112),(1489,1099004217925451981),(1490,131957435981998),(1491,66497856833789775383339156),(1492,33551491928950896100589612),(1493,13208337187767704928294),(1494,1035926876180766772),(1495,1720443782971187231),(1496,13577312604388730921008),(1497,13208422760010325221446),(1498,1153045213624926303),(1499,9445818456959444705440),(1500,9445746393866908729503),(1501,9445818456958974943392),(1502,9445746396066401747101),(1503,107601666485341776270606372),(1504,66497856896837421320347796),(1505,126451958226985),(1506,9445872513900143747260),(1507,77380476926381189179605116),(1508,13577312602188096593959),(1509,9076843046387410083975),(1510,7010483411371250794591),(1511,14094467253),(1512,8781690634858913120422),(1513,14430011573),(1514,1067447680156934276),(1515,41211057931422660685249863994376003623),(1516,1013430327111630998),(1517,309520072839564499569741529136),(1518,2535588436701712380475322136920081),(1519,8892371100950437871782),(1520,67102393539577835217404049),(1521,1153045214563803169),(1522,13208364209916567396390),(1523,34155954825238614504636447),(1524,131951059410985),(1525,1080990366486618164),(1526,72846082459336082153635976),(1527,66497856797758229383905413),(1528,13208332683068834390054),(1529,9335151509363249086587),(1530,1116971880478548009),(1531,9298239956233342033961),(1532,33249297426094277888819238),(1533,1153045214430232671),(1534,9076870068535266418886),(1535,1098993767732551813),(1536,210015110225951),(1537,1135007172124975158),(1538,1135033560404377661),(1539,138548934672445),(1540,131949516365865),(1541,9297978755151536250903),(1542,140754200363223),(1543,8855464076159304409142),(1544,1026907584580100126),(1545,125352446664809),(1546,1026920778719633462),(1547,98966516506685),(1548,138553766912117),(1549,9445818456959444811983),(1550,20771479616327491572077834781940203566),(1551,1032535084037082625523725967380),(1552,100066161918015),(1553,125356406153333),(1554,1026919679208005684),(1555,1135032458745421929),(1556,589437683255379707268611763062514964144148),(1557,6973432271944817221673),(1558,1153060608666992797),(1559,1098999269451530309),(1560,11843278096073809510436),(1561,210022760923198),(1562,270246217769156630),(1563,122060220211335),(1564,1441214007192395808),(1565,1657386792460812336),(1566,37783396497497737109364767),(1567,7932901679850289528979),(1568,1396163716931960863),(1569,1396149973036482579),(1570,1117018059497611305),(1571,10921089541962830520356),(1572,9445872510600199241915),(1573,59545574077252983581696132),(1574,887303695062114436),(1575,115461677146725808306569278),(1576,108202698242201285109932073),(1577,1720435537305067551),(1578,945879890841817137430963666999),(1579,1098999269451800733),(1580,139102315258013),(1581,9150589481488032718968),(1582,614092616356500735821922615416),(1583,1612350795918647366),(1584,1396183508611162150),(1585,1720442134173540383),(1586,210014103625815),(1587,123708817047700),(1588,1711436585461653564),(1589,15302434957),(1590,68916889231285583149793437),(1591,123709488013469),(1592,968387732626989206),(1593,139103322128580),(1594,9150580475938179620984),(1595,9150553421901131186296),(1596,210014908588079),(1597,9076766473646994022559),(1598,11438039789819988336681),(1599,1720545485649223727),(1600,13208337187766832357414),(1601,262472003526792244406432153644),(1602,89464348038150891925479432),(1603,209461126332464),(1604,36574286174413574290292804),(1605,89767022214937607485693993),(1606,107598678076773038438522948),(1607,89464347758918367367462917),(1608,77380587498732848476881044),(1609,25636462686),(1610,210013029646395),(1611,25636356155),(1612,13466582570659865747462),(1613,175930249535520),(1614,37783433390990830183350317),(1615,74357461157846294518218887),(1616,122060220710935),(1617,74356870862035935812698271),(1618,118207567093831),(1619,210014103388219),(1620,76171329655755785660235924),(1621,62871780364728737918419079),(1622,2271899778577775274351287710793772),(1623,15053047628335000698926),(1624,1819512527466668073),(1625,981902380337037398),(1626,11843278096073809510408),(1627,31434358922440823179313160),(1628,3800484172986658979881),(1629,549490835746947104),(1630,49186425787276915460773513362661474312),(1631,7748142940296344128765738736795692),(1632,609134207402548785087855706262),(1633,117653515976744),(1634,74961333834901890245099640),(1635,1108003719927611575),(1636,1008928926910234782),(1637,122060219670551),(1638,1099003667498041476),(1639,8634089656273022886021),(1640,1134993975838253151),(1641,6198813155830516449320),(1642,8634103167071704154309),(1643,73753109099659451629682836),(1644,2941239),(1645,14942340134597927993410),(1646,1337603178216423456),(1647,31133566412661804285370376),(1648,1099007516124569781),(1649,15771082805),(1650,42041825443638678169279933591151755396),(1651,122060220784775),(1652,1139537163991171100),(1653,31132127499066211769253910),(1654,1098993770954137747),(1655,257522660298858163390787092488),(1656,8523395679379461947524),(1657,66498484090639526938181777),(1658,72845455265533977341075596),(1659,604183655728356383366185123981),(1660,131957436063918),(1661,130307430326404),(1662,1396172513025081391),(1663,7674638256168252850309),(1664,9150566960191495512184),(1665,14020088513050675347509),(1666,727939573918184966781059522583),(1667,515044718053547161499015979150),(1668,106389051217826614702506001),(1669,549707643026093256057979797638),(1670,1116979029250982008),(1671,9445872513900143747292),(1672,123709488226439),(1673,126457663250569),(1674,1044961022799061125),(1675,6198754580444501057576),(1676,1108007568553951415),(1677,126458804101254),(1678,9076834030390988685446),(1679,9003074085041039228965),(1680,14094447471785480273960),(1681,11341987894),(1682,73753367372096930460377261),(1683,8855193826645483528232),(1684,309520072839546483521964605488),(1685,9003074085041173471396),(1686,1121526065091354820),(1687,135254360244374),(1688,1121527164602982497),(1689,604186074354943536044875022504),(1690,134155184300228),(1691,1153060608667295932),(1692,197370525368382),(1693,9003069581441411481768),(1694,175925887238175),(1695,3088695),(1696,75566940623003906559590578),(1697,86441664369572614550798343),(1698,136903963328660),(1699,170427993702422),(1700,563012082606710825),(1701,140752589553821),(1702,134155184259205),(1703,136903963328645),(1704,28412966863746267580129302),(1705,1058472920454783097),(1706,75264192600716641195188359),(1707,1153058410181042407),(1708,11363757332347545362452),(1709,1153045214564941973),(1710,563012080325025845),(1711,1153045214564941983),(1712,5192923331459341344516256164372628),(1713,136347495702615),(1714,4464634540572312592413),(1715,8191345278856656502932),(1716,1441205210763927581),(1717,170427993726998),(1718,86871083065377),(1719,1396180210076278806),(1720,2924853),(1721,67103094659984316997820566),(1722,4462669916623847844076646281920645),(1723,226507516444776),(1724,13577312605488242302993),(1725,1080990362527146057),(1726,716158662347915399),(1727,175925887426608),(1728,633893310382754741953678794902),(1729,9445746397715132317841),(1730,4503234731599910820776388678795406),(1731,1040449725517054102),(1732,228706539700328),(1733,196270946680936),(1734,122060220711095),(1735,1067452079008948356),(1736,138551150149807),(1737,1697908740726382630),(1738,1139548160517439645),(1739,118209647952019),(1740,139103322128532),(1741,11363716796102272589844),(1742,626473226745202420112413917212),(1743,139103322169540),(1744,1108007568553951367),(1745,2287666511357552099350),(1746,1108003719927685270),(1747,134154513129620),(1748,1139547610023608468),(1749,563016480854884414),(1750,1139547609352478868),(1751,1139547609352085652),(1752,136904097587350),(1753,1153058410180968679),(1754,15348159470078624301064),(1755,1135039063399170237),(1756,226503556562992),(1757,1945623766286172220),(1758,72845455238512378637287560),(1759,37783396497497734961684509),(1760,1441185968370745361),(1761,170982246301751),(1762,139103322169477),(1763,14130701413602044952646),(1764,134155183751315),(1765,4464634540573117898781),(1766,1153058410180960485),(1767,1441185969645805597),(1768,999917328669073543),(1769,5497674726698654277661),(1770,1441205210763886623),(1771,136904097587335),(1772,16980263069),(1773,9187577559523157352663),(1774,1108003719927611527),(1775,8892344050210917433480),(1776,1139543212782297220),(1777,76473561187228334476247204),(1778,16980304029),(1779,93091900318791571029073940),(1780,134155116699796),(1781,11363716799950899027988),(1782,1720443784515035223),(1784,138003609215111),(1785,129200737296487),(1786,1842030525804879918),(1787,9076901597031260020902),(1788,169878707732528),(1789,170982179242088),(1790,136904969625663),(1791,135255031472287),(1792,127008694263967),(1793,1693419988130340905),(1794,136904970141873),(1795,16712032308),(1796,75264302704651600262463529),(1797,16712032310),(1798,13909313462567795351593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695335,get4 s2695335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c2988389061d 0x95c12981190526 0x2cec5a942938de2 0xe6c46b83651266) (w 0x47c156819f0362 0x27d43c283e49677 0x1b2437a43e59c0a 0x38163cb87b09bdf)) (q (w 0x3822640cc810605 0x382c3f289e7055a 0xb442f889dd1296 0x8f41f28253049a) (w 0x53c1ed4e0987ca 0xb3c17f87e50802 0x53e2588253049a 0x1bd434a86911601))) (q (q (w 0x383e28a8e0b9b26 0x252c28a82051b25 0x1a0434182cd0abe 0x68c4e889f1116a) (w 0xe6c56e840f033e 0x21dc3f088611afe 0xf94156887b10de 0x27d41b787e513ce)) (q (w 0x17cc4a5440f9c12 0x2bd448a820513e2 0xe6c3eb8a0d144e 0x11fc62c88d70342) (w 0x1b244fc896513ba 0x1bd434a86c70d96 0xf942da82ad081e 0x27d41b787e513ce)))) (q (q (q (w 0x14540a7440f9c12 0x1bd434a86911602 0x4344fa836f0b6a 0x8f44a582051c12) (w 0x279c1f2840f11ee 0x32946c9414f8fca 0x8140a78e0d0d07 0x23dc11e894b021a)) (q (w 0xf942da836f081e 0x10c20a7c7e513ce 0x12cc35583110e62 0xcd4378860b0c22) (w 0x27e43c185fa881f 0x47c2078515140a 0x289c0a7897d0fca 0x934168868110de))) (q (q (w 0xe5419a83e504a6 0x21ec3f08e09055a 0xc3c356854c8863 0x2b744e88113081e) (w 0xe5421888f70712 0x25f437882ad04ae 0x289c43d87e1029e 0x934168868110de)) (q (w 0x2f1a207c3e504a6 0x182c30883350686 0x12d468981328863 0x10c417980cf0a9b) (w 0x1b0416f89650d96 0x2cec18782d30d5a 0xd941ba88f7023e 0xb3c1688681081e))))) (q (q (q (q (w 0x16d42008253049a 0x38244fa87e507ca 0x1f840a7897d0de2 0xf9411e887b0f8a) (w 0x1b2c670896485a3 0xb4437a42df8d8a 0x25f416f83e50b6a 0x53e70489f5029e)) (q (w 0x1fda168c0e30265 0x53e0a789c31c12 0x364c16fc7d1094d 0x8141b7887b1c1a) (w 0x12fc2a789c287cb 0x88c11080611366 0x8e40a787e504a6 0x1842b5414f829e))) (q (q (w 0x88e03083da8443 0x53e0a78e0913e9 0x8e6307860b16b1 0x1bfc3698d4913f1) (w 0x18340a7868713e2 0x252c18989650c16 0x34ea207c6eb062e 0xc5c20789dd0daa)) (q (w 0x1efc10f43138626 0x2742207c6e70b56 0x206428589e7045e 0xc7c4a5896506be) (w 0x95c306824d0642 0xaec6dc424d8c1e 0xc84126894b141a 0x2054397836f066a)))) (q (q (q (w 0x27c430889f90da6 0x182c306814f0d0e 0x103a126c31312fa 0xd7e30782530c1a) (w 0x1ddc4ee81d70471 0xaec4f3820510be 0xdbc190894b06be 0x53c34389f1049a)) (q (w 0xc4c4be860b0c1a 0xaec65c89dc8473 0x25f44a58d3b12ca 0x1b4c18c8321063e) (w 0x8bc4f3874513e2 0x183411c874713a2 0x8142a2424d8c1e 0x25f44a589650627))) (q (q (w 0x279c18c8321063e 0x27e4307860d045e 0x2d407d435f849a 0xb5440c82f3060a) (w 0x2c64598898f0416 0x1f4438186cf0686 0x224c508889b0f8a 0x381c207c36f1086)) (q (w 0x1b9c4f386eb12fa 0xd7c4e8874b13e2 0x266411c824d13f2 0x25f40fe8b18894f) (w 0x183c30687950b56 0x279c6fe88428ad7 0x289c44687d10ad6 0xd0c381898f1102)))))) (q (q (q (q (q (w 0x27c4253831f12ca 0x27e41af89d10e96 0x252a253c239049a 0x1d2c4f884a7130e) (w 0xc7c4b283430472 0x9344fc835f13a2 0x1b541908d3a8473 0x8e618f823913ba)) (q (w 0x2c9a126c4e51751 0xf1462f435f85aa 0x19ac1c68a12894f 0x284442d8897131e) (w 0x185441d8abd107e 0x1f9a1c6c7030c86 0x1d445a46eb9506 0x5c407185128e63))) (q (q (w 0x185c3c047778922 0x116c33847838c32 0x1efe19a83948f2b 0xbc23f2ca5105e1) (w 0x277440ac1df0da2 0x2a7440c89e70bce 0x217e3eb87d9141a 0x8da541c36f19dd)) (q (w 0x321c4c74ad795ae 0x2d6653583949677 0x16c1ed4bc79086 0x77c36887e498b3) (w 0x17c44f389dd1032 0xdbc190894b0bd6 0x8e437e86fb0862 0x25f418f896505aa)))) (q (q (q (w 0x217c1ca47e58632 0xb543f289f10576 0x252c4b2836f0862 0xc64190831f12fa) (w 0x8e611c86fb0dfa 0xbc20f5c1eb1295 0x193439e443185ae 0x1d74423451b8a36)) (q (w 0x211e3af8cb08fcb 0x120c173811516d1 0x217e1b48ca6822b 0x184436f835b16dd) (w 0x19243374b698c16 0x2da44b244338866 0x80c3ac4b6991ae 0xaec1ca4c878f62))) (q (q (w 0x1c14265871c9973 0x259437286c299c3 0x1c1c19e871e9a27 0xcfc1a28b689a77) (w 0x676281819c96d3 0x1e026dcc3350e69 0x1c0c5cd4dfd84be 0xb4c16a8d129c0f)) (q (w 0x11fc5bc80f3060a 0x1e72689c60f0c22 0x10343384e09848a 0x1c7420686689c23) (w 0x21844388a110c36 0x1bb44f34e1390ee 0x38241074d139a26 0x1eca70ac64b1c13))))) (q (q (q (q (w 0x284a70bc37306d2 0x386e3218e199766 0xe5a3fbc2390fed 0x1d240ce4e1d834e) (w 0x23a44e1419d93e2 0x1c7270fc9f90fee 0xcec641861b1c22 0x1f844cc8601072a)) (q (w 0x2cc443b886110f6 0x1cfc32588711422 0x1bd44378a270e06 0x2cc611c89f50d8e) (w 0x198c38e84e30ab5 0x1c5c32f874d1662 0x1c0c39f88711422 0x1b1c37a886f144e))) (q (q (w 0x2cc628a823913ea 0x1a243fe85e50e35 0x14404e847300e2 0x94c30680e90266) (w 0x2c4c0a7860b0802 0x11204ec1b704a6 0xb740ff82030036 0x42418283090ffa)) (q (w 0x279c04e80f30206 0x21ec3e8899907ca 0x1c0c39f84390a2a 0x23dc0db8b3113e2) (w 0x21bc5138a69175e 0x8e44fa86c70dea 0x387c188897d06de 0x27618d894a808b)))) (q (q (q (w 0x38346894045808a 0x145425883c306de 0x25f402289c314d2 0x1f444378a270622) (w 0x27d436386f510f6 0x100604e8e1f0472 0x1ec432883471939 0x80c3b1875910b2)) (q (w 0x1b1c4cc860118fa 0xc1416e82db0e06 0xc24146823913ea 0x1ff400d836f01e6) (w 0x100404e8111020e 0x29a421c887b0fa2 0xc444be836f0e7e 0x1bd44378a270e06))) (q (q (w 0x8e44fa8e1f0d8e 0x30a022c0451386 0x1944ee81330db6 0xc3c0fe8235162a) (w 0xb9c15d860f0c22 0x22d415f8884813b 0x67c0db81c111ee 0x27d402289650d96)) (q (w 0x1cc409940c38472 0x21b46bf80cf057e 0xdbc18280f30fc2 0x1b2c37a887b0fa2) (w 0x100616a823913ea 0x1bc4149830d0139 0x27618a894b0226 0x3632149cdc50ff9))))))) (q (q (q (q (q (q (w 0xdd447b85311486 0xc36202825706ca 0x2984110838916a5 0x95c12986ab0d5a) (w 0xd046ce81130de2 0xa4c1868395066a 0xc544a582bb013a 0x1eac3f0860b0c22)) (q (w 0x259436586f510f6 0x30c11c89f5008a 0x38543a1409d833a 0xf0c28a8c5f04a7) (w 0x1b6c62a84b313ba 0x235c5b786a50d56 0xcd45b48341066e 0x180430882270802))) (q (q (w 0x21bc5138abd0c16 0xdbc182804b01e6 0x21ec3e88b1905aa 0x8e44fa86cb0dea) (w 0x30e061804512ca 0x252c15d8ce31afd 0x1bd443d87e10186 0x25f411c89f50d96)) (q (w 0x6740228965013a 0x27444fc87f71386 0x30e0178492813b 0x289c3fb8b911385) (w 0x1b2c37a870310de 0x27d44e8804512ca 0x115a0cec09d0472 0xe5c21c84cb02b6)))) (q (q (q (w 0xdbc534886d0e7e 0x2b9c20a819d12fa 0x27438183430e3e 0x21bc3f08a11144e) (w 0x180437a887b10e2 0x1144b286cb1332 0x11611c89f513a2 0x2de204ec0ed1105)) (q (w 0x7f4184419d8dda 0x17742e881ea84af 0x26cc2da823913ea 0x17744d941eb808a) (w 0xa4e022823913ea 0x11411c8df313e9 0x338c0d18d3c861b 0x354c23988f7116a))) (q (q (w 0x175c3eb89f10d12 0x1bb42b589b3141a 0x182c30687f71386 0xc344f389d1029e) (w 0x1142da82931296 0x7ac4b2823913ea 0x53e15c8932808b 0x2e6c0f5c6970b29)) (q (w 0x1e1402242938c86 0xbc2022c23913ea 0x1f141ca8b0f0452 0x1dfa11cc7e10fa2) (w 0x1d7a186c329000a 0x6ac6e044018406 0x1f4c0ed87b2880b 0x1edc40e84f28ad7))))) (q (q (q (q (w 0x1806310871e89e7 0xbba305c36f0e7d 0xbba306c1df0682 0x1802307c33f03c6) (w 0xb6c3d94601868e 0xf2410087808c23 0x84610887b08403 0x8da1e4c01d191d)) (q (w 0x260a00ec01d0046 0xcfc17747318622 0x1c2c631476383b2 0x1e1613082368eff) (w 0x32523fbc64b0e85 0x7642c6437786ee 0x18a2c6c1df05aa 0x71c43347fd8122))) (q (q (w 0x207620a8626838f 0x2292218c33d0861 0x1a6c38e48599bbe 0x22160db88bc8e3b) (w 0xbba45ac0331191 0x219a1a5c1d90696 0x8142cc486785ae 0x25743a489669193)) (q (w 0x1cec32181c691af 0x1cee35b8582838f 0x310a47bc5e50b05 0x56c1cb494b81ee) (w 0x15a447b416182c2 0x966022825891ef 0xd5a4b2c0451611 0x1145824357808a)))) (q (q (q (w 0x18fe022863e92fb 0x321aac04506a9 0x114009400d808a 0x5e02280168027) (w 0x335a4ccc0451515 0x11466a49b3808a 0x27460228cce9387 0x8c2022c0450549)) (q (w 0x213a152c1d7055a 0xaec33849dd801a 0x3400b882893cf 0x27d632184dc93e3) (w 0x20b24fcc0171025 0x290e00680170026 0x5c4eec01313b9 0x3400b87fe9517))) (q (q (w 0x2c262b28576960b 0x42404c8d850335 0x2cc634d82f08133 0x27e6006801313f1) (w 0xbc407d825d0729 0xcdc19f87b296d3 0x2ebe1a488c29723 0x36f2598cb310e41)) (q (w 0x2342621c1c108e6 0x2272442caab110a 0x227a555c1af036a 0x2aae55588bd0376) (w 0x315606b80e11089 0x318e16182c904b1 0xe061c1838104b1 0x3400b80130031)))))) (q (q (q (q (q (w 0x323e138873498fb 0xbc264ac13d0089 0x227264ec33f03c6 0x2c12667c1bd0382) (w 0x4c4f84b058026 0xd5c5e0825893e3 0xa26144820e9783 0x213a66ac6130aed)) (q (w 0x40c64a4cd7817a 0x338e325873e992b 0x284a64ac0151929 0x2a2a689c7e70d2e) (w 0xbc26a9c52d0a66 0x178c1ca4d8584ca 0x2cd412c45e38e7e 0x31e41ca4b358702))) (q (q (w 0x18a436d873a9b3b 0x16ba39dcd0f0be6 0x16aa46fc5ef11be 0x18544b34dbd974a) (w 0x38460f68b489be7 0x385608181091345 0x24f232ac6550b55 0xa7c0cd4e1f89f2)) (q (w 0x11bc49e429f8542 0x11cc2b04e2188d2 0x3896299893c9c47 0x343a713c06f1345) (w 0x190c5d94e298e92 0x18a42f985849767 0xa6614c819a9c57 0x20a2392c2bf0e49)))) (q (q (q (w 0x108c31e4e2d8206 0x155a717c5890b0a 0xfec20f85611586 0x2b0e4cb872f07ee) (w 0x16aa718c7e110c9 0x38d639f8e338c82 0x18963af884b0c49 0x191e32382090b29)) (q (w 0x213a60ec61b1839 0x142400b4e378206 0x38c41cd4e3989f2 0x38f6146873e9c77) (w 0x387a71fc7d11add 0x38e44ee4e1f8a12 0x141c54549dd89f2 0xdcc6ce4e3989ee))) (q (q (w 0x39062508b9a9b3b 0x390e3f087c516d1 0x2f92716c1091c59 0x1f943114be59a72) (w 0x1e463c887b28fcb 0xc3a722c4671279 0x11b42b04e478706 0x392e41d8bf09c93)) (q (w 0x3936082810f1005 0x27a2727c14102e9 0x237a728c5f70bde 0x1db41ca48df8dce) (w 0xbd419f81e69ca7 0x141c49e4e5585e6 0xdd454a4e5789ee 0x396e5d28d309cb3))))) (q (q (q (q (w 0x24b272ec31912f1 0x10a715c1cf1c56 0x7742c64e5f957a 0x112c2278b128b1b) (w 0x17c44ec4e618cb2 0x17c44bf4e638bd6 0x1eac72f4e6592ee 0x77c2bb8837105e)) (q (w 0xa8a72fc2d50aca 0xd2c4874e678852 0xbbc55688689cd3 0x2ab65cc8b4290d3) (w 0x27825a1c0fd11f5 0x17344fd4b998baa 0x1742d745cd93c2 0x378e36d8de29cd7))) (q (q (w 0x75448085d3123e 0x24fa736c5b5039e 0x1c045804e6f9812 0x2af451382929ce3) (w 0x39ce6de85ae8527 0x66c0ca852d1461 0x89c736892c9ceb 0x4c4014e6d8bb2)) (q (w 0x360273bc017001a 0xb9412c4d818a66 0x39e6528881885cb 0x1a12584c5bd1611) (w 0x29ac5604e7b8cae 0xdbc57e83971cfb 0x1ae0d5806a9cff 0x2f1469982710b09)))) (q (q (q (w 0x18a436d86af0d62 0x2ea25e2c5f10e8a 0x3a063a0873d06d2 0x2d6e03281fd16b5) (w 0x66a741ca2714cd 0x42c0994e858702 0x34ae2f28d2a9d0f 0x2c3a744c75f1721)) (q (w 0xdac0ff8b1516da 0x24a43ec839496db 0x18dc1c082e49d17 0x92c1c242e58e6e) (w 0x3a3e1ba88e69d1b 0x3a4640c87cb1529 0x265a2c6c58d05e1 0x6f42b04997883e))) (q (q (w 0x265e4cb872e9d27 0x284a3c5c7010f15 0x8647234e9596b2 0x18dc6478b488433) (w 0x30ec37589e4991f 0x2fea303c6050c0e 0x141c6a946eb837a 0x6dc3a385610abe)) (q (w 0x391e0ec82f09877 0xbba5a3c0e1168d 0x39f45944e979bf2 0x86637782189cfb) (w 0x289c54e8ac105e5 0x3a661ca87d70fb2 0xb541b78df905e5 0x3a761e985ae9d37)))))))) (q (q (q (q (q (q (q (w 0x313274fc06d1345 0x42c7164c4d806a 0x373636a8dcc9c5b 0x2c5a568c5bd15a1) (w 0x1d46214b178d8e 0x38ae0ea8e2a9887 0x380a6f5c6cb1bd5 0x1b441db4e038d8e)) (q (w 0x2ec62df8bb0876f 0xe32642c5c71909 0x1bb425c438d8b6e 0x2dee3678b7a8973) (w 0x340a64ec6d11939 0x1b345bb4d038d9e 0x266007809896ef 0x1e0a60ec6031839))) (q (q (w 0x1b2c61e47838c06 0x1160d78044987b 0x397a141c2090505 0x77c0214e5f8b7a) (w 0x8061d182008087 0x712172c6db05c9 0x1b6c71541c58d9e 0x322e3688c8a8747)) (q (w 0x325204cc3ff0131 0x1b4472f4c9581ae 0xb961ab82e49c57 0x2fea5f3c1a117cd) (w 0x1a7c59e4bfb833e 0x190c54a8bf91136 0x176c2e489e8967b 0x397e2348b0497f3)))) (q (q (q (w 0x3962750c6570d19 0x13dc5614ea38a4a 0x1f2c7514ea58e1e 0x1d540214ea7944a) (w 0xdbc7534ea9957a 0x38962968e249d4f 0x2cd61c08be11669 0xc0c5f0ccd90b2d)) (q (w 0x39f673e83969d57 0x20f46b584a518bd 0x3ab644d88950fa2 0x128c2c98cd91ad5) (w 0x16dc7568a950942 0x3ab61b785650c86 0x2db458a84011721 0x2c56212817a8803))) (q (q (w 0xf7a757c0710265 0x1cd4648871104ea 0x11a42ae43df8826 0x15761b78e908827) (w 0xd6c28583df151d 0x5ec5568b6e87bf 0xd6c28586df0c76 0x2c4a1efc3df0e92)) (q (w 0x38945db42998532 0x3892547c5071cae 0x2a3c2b0855b08da 0x1e0c2ba4a8f836e) (w 0x1f4441f8c80955b 0x1f32404c80d1012 0x7ac509480d90c2 0x32463a28d569903))))) (q (q (q (q (w 0x251a748c8cb127d 0x28ae51589450b72 0x232c74885d11289 0x30246938e6e9d23) (w 0x39b673689009a4f 0x39be27b852d0ab5 0x15a469582711a65 0xd5462482589d63)) (q (w 0x16e44d74c498dbe 0x17144ec4eb38ba2 0x3ea759ceb3135a 0x38da121c243066e) (w 0x3cc6b54e378212 0x26d42df89ae9d6b 0x24dc2ea895e9d6f 0x2a7441888689d73))) (q (q (w 0x794485486983be 0x242e368860f05de 0x291260fca9d183d 0x3ac457d4ebb8e8e) (w 0x156257dc5e50c52 0x14345824eb188d2 0x12ec4ae4ebd89f6 0x3742418a969d7f)) (q (w 0x3b0e01b84929d83 0xbba762c3bf16aa 0x25c0cd422d845a 0x28c40ca4ec78a66) (w 0x18d41dc858a9463 0x143449e4ec98dba 0x10f42d94ecb89f6 0x143463e4cf999f2)))) (q (q (q (w 0x2d52766c51109f6 0x1eca767c56903e2 0x1062768c339068a 0xece30b83b308b6) (w 0x7941db83b51519 0x2a3620d83c08833 0x2d7a769c2d705e5 0x36f45ce4b5f81ba)) (q (w 0x102e368840a9b7b 0x3b5657c82bd1515 0x3b5e19f82b71d35 0x3fc2518c9704a5) (w 0x94e1b78d6b1632 0x34166b58d051631 0x10f423b89d10781 0x1c0471a4ed98836))) (q (q (w 0x288271ac6af0d6e 0x1b7454b84931336 0x1b04187499b8a22 0x4c00b83a89db7) (w 0xefc1dc8edd880e 0x5c1d684989dbf 0x101c009800d1386 0x1d1c6e6899e9dc3)) (q (w 0x26d42e789ac9dc7 0x32447714b419682 0xda46584ee38da6 0x3b7a658c39d072e) (w 0x14345454ee58902 0xbc0544ee789f6 0x3bae1e08ee9806a 0x3fc15d82b31465)))))) (q (q (q (q (q (w 0x1f846b58d7f1632 0x1e7c6824eed8fa2 0x1dec06a479f8f62 0x39d206ac39f0ea6) (w 0x11342ac47538122 0xefc4e88ee116ca 0x120424983bb006a 0x112c2ac477b892a)) (q (w 0xbc7438a169a0b 0xafc4514e87806a 0x2fa44a64eef8576 0x19641ab4ef19dde) (w 0x3b7c5b7821d0b66 0x2f2c02b85ff0afa 0x200c37786dd0022 0x2b2c46681bd0266))) (q (q (w 0x120424186bd0d72 0x2adc4664ef39b32 0x3bce5658ef3005e 0xf4c2d9844f00c5) (w 0x36c07388449deb 0x641a08dea9def 0x2440544ef99052 0x389e0398e269df7)) (q (w 0xd044684efd8266 0xbc40118eec9dff 0x1f1416a86cb1bd6 0x3de3e88d6b01ee) (w 0x101c1d683a918e5 0x11b4009800d002e 0x140c2b08af90aa2 0x33c6174eed8e92)))) (q (q (q (w 0x30be36e88691252 0x2e1e4948b8705dd 0x31ca657c7b5195d 0xaf435c8f018782) (w 0x4bc2f385611586 0x3aec281874701ce 0x1b7464886e71dc6 0x1b402e81329dc7)) (q (w 0x18ec1e98089173a 0x3654422822b04f2 0x37a435c8035084a 0x5ec6ec8ec10926) (w 0x2344071851102ee 0x1b7464883350682 0x3c1601f890e9e07 0x2052783c6db1a55))) (q (q (w 0xb5440a4df99bf2 0x102c06980429e13 0x1f3454e8755107e 0x162a785c2d50f92) (w 0x9ac345448f891e 0xd0446346318c62 0x353c67d84909e1b 0x102a787c6dd0e5e)) (q (w 0x20dc3d587c50792 0x16f40ef8e2b1612 0xf2610282d50da2 0xb541e48a551029) (w 0x29565e286fe906f 0x3c3e35786b31e1d 0x343c39d870f1dbd 0x3c4636e8c908e77))))) (q (q (q (q (w 0x184c24c83b10b35 0x33541c544998d72 0x30bc40a86b90d3e 0x77c41885030dba) (w 0x34dc24c8732985f 0x21a40678c2f066a 0x126641885030dba 0xbba617c6b90921)) (q (w 0x2a7424c4cd59ae2 0xdd445444998da2 0x7040cf88fb1172 0x3bb2454ceed151e) (w 0x8145f84d718382 0xc240fe8bd697e3 0xc444c04bd781fa 0x155c2228bd71e27))) (q (q (w 0x1f5c2338657141a 0x18bc1ba88a9127a 0x1acc35e8481066a 0x28ec43a8a2111f6) (w 0x31244a780e9151e 0x22a628187eb1262 0x7860f083b50af1 0x143411543b58baa)) (q (w 0xe8412c457989f6 0x1adc3888e1118c6 0x3b821d0c5f30c52 0x154436e8a210c5e) (w 0x2f5e28180e9151f 0x140c36e8d4d1e01 0x38461d0873a98c7 0x86c780c3d30b65)))) (q (q (q (w 0x35ec75b421b8cb2 0x24bc35b82f88cb3 0x17c43148d0f150e 0x35ee35c8c62925f) (w 0x238a75bc6b918e5 0xc2a578ce2b15e2 0x23941028bf1107e 0x2bc61e28af1126e)) (q (w 0x2bc449f83c912b1 0x38ae15c883895e3 0x258447a88b311aa 0x6c28a8af1128e) (w 0x119c3098cfb0aae 0x2a3c5108acb08f2 0x7040de812f1b52 0x32442818eed036e))) (q (q (w 0xae452d48b38dba 0x239c453849906ea 0x7040de89391e1a 0x3bb418c819f036e) (w 0x22c471588d294b7 0x7040de897711e6 0x257c7768319036e 0x35ea578c945063e)) (q (w 0x140c36e8997057a 0x3c5e3578eba9e2b 0x3c6628185f11a1e 0x140c36e8d611b51) (w 0x1ccc2be8eb69ac3 0x3ade28186dd1a6e 0x3c5a203c4070759 0x140c36e87331d6e))))))) (q (q (q (q (q (q (w 0x26d42e189ae9d6f 0x17044a34bf997f2 0x3c5e5fc894d127e 0x3c6e42087c5106d) (w 0x20da3f5c7eb1891 0x12f458148379cf2 0x91c1628d069607 0x9a676882689893)) (q (w 0xdac78ec2af0735 0x25c683426984d2 0x2c2411481cc9a0f 0xdcc78e41cd8d92) (w 0xb1616282589613 0x73278ec5dd1355 0x21c44188bb10c86 0x21dc430886f157a))) (q (q (w 0x1b746178732839b 0xa4e1028292985f 0x31b66368cf702f5 0x18ee288863b1b29) (w 0xe72624c0951891 0x21b267bc345056a 0x1d0a78fc15f02b6 0x8c06a4f2186fe)) (q (w 0x1d0c146879e9e47 0x3c961b382448f3f 0x15ea793c31b12b1 0x25c22bdc01f0042) (w 0x234a794c97f0bae 0x17144ac4f2b8ba2 0xf9437a4f2d92c2 0x26b44d789710d92)))) (q (q (q (w 0x28ae51584bf127e 0x25dc47386c916d5 0x113415581fd1cfe 0xcd4339867d0a7a) (w 0x21d45108481070e 0x12740748a3b036e 0x1d243f58515033e 0x81473f42ab8a06)) (q (w 0x19ce25f8958870f 0x140c51080cf10da 0x18a43a48d37066a 0x1fae25f89708cfb) (w 0x2c0c5158ae30cfa 0x140c1c586b91476 0x1b7451586291606 0x18a40978a208cfb))) (q (q (w 0x3cbe25f893e9457 0x1d2445284991161 0x18bc07383c09e63 0xcd469b8875185e) (w 0x3cbc79882b910d6 0x140c61186f510e2 0x3bb40e0819f0e92 0x1d242818eed1456)) (q (w 0x19f41888ae31606 0x34f43c58b928cfb 0x28ae25f89ae8f17 0x8025c9c0e9133d) (w 0x317c2ca8c6510be 0x2af451386190c2e 0x190c37a886f039a 0x26c44d686c90aca))))) (q (q (q (q (w 0x349c25f893f136a 0x1af463941cd8cfa 0x7042ac42018b06 0x2ba60738ae88b2b) (w 0x14cc2968edf0401 0x184c22981b70ab2 0x3a8c5d884dd11da 0x21bc43b8a2710c2)) (q (w 0x190c15d85030dba 0x289c72085928403 0x1a4c3488643157a 0x184c17c87369c83) (w 0x1af4720885b1762 0x1b2c4ac8a3b0d72 0x140c36e82010dea 0x12fc49f89b50576))) (q (q (w 0x19f42fe8d27039a 0x7365158b030de6 0x25fa100c11b061d 0x373a17cc971094e) (w 0x38fc44d467d8682 0x1f5c437878b0dea 0x23b429280fd1432 0x3bb40cf81b706de)) (q (w 0x12fc28186dd0e92 0x128c54a89b49763 0x21bc3e88a271ad6 0x12fc36586f510f6) (w 0x3f450c4dcf86de 0x128454a4e3f8a4a 0x2af451389b518be 0x12fc36486f510de)))) (q (q (q (w 0x2c0c5d889ad06de 0x1b743c54bb1897e 0x3bb40cf87490a06 0x21bc513887b0fc2) (w 0x23b44d686c90dea 0x2c0c77681b7097e 0x2af418a82f88f17 0xbe636486f510de)) (q (w 0xbe4720c4bf1359 0x3acc0e68bb10f16 0x140c7088e2885f3 0xe8e3a4865f0746) (w 0xe8c25f8dcf1a45 0x1e2e0e682f91606 0x19642e283a31355 0x2af45138d129763))) (q (q (w 0x12fc7934d138c86 0x12f45d8878b1b9f 0x90a0e6c1cd05f2 0x734515424385ae) (w 0x272c2e889aa839b 0x24a4492859a85f3 0x366456586b90762 0x166e41885030dba)) (q (w 0x33c071860d1199 0x24fc4d689590b36 0x24961b983948f17 0x21c43e284bf0f15) (w 0x2c0c61186f510f6 0x128c64b879e8f17 0x35ac58c836f193a 0x26b44d8895905aa)))))) (q (q (q (q (q (w 0x89c0e6858f097e 0x21bc3e887c5144e 0x1e2c61186f510f6 0x1e2c25f8d228f3f) (w 0x2f2c099478b8f3e 0x111415582a28f3f 0x33ec2ab800b000e 0x3bb45eb838b08ce)) (q (w 0xc440e686dd0e92 0x1ae435980e91596 0x1e2c2818a3b0d7a 0x149447642ab9606) (w 0x6dc0fe8e7f097e 0xcd42ac85ab033e 0xbf476c8445088e 0xeec01d82a31dc2))) (q (q (w 0x1b0435980e9000e 0x17fc51d84810d7a 0x2ac46bf4bb18de6 0x26d436482bb0dea) (w 0xcd425f893f135a 0x1b745d88cfb0e6e 0x3a45658311039a 0x1e2c2818a3b0d72)) (q (w 0xc443f582ab1606 0x87410042ab8f16 0x2ec635c863a8403 0xaac3c582ed1b9d) (w 0x16a422285568557 0x1acc35e865308ce 0x1d242818d99151e 0x12fc55c8e7c8f17)))) (q (q (q (w 0x1e2c067852506ea 0x67c0de81b71822 0x7346118c251dda 0xaac52f85b51606) (w 0xaae1558e910636 0x1e2e48f85d11225 0xbf2547c0b501a9 0x2f5e39b8ab98b02)) (q (w 0xd5264bc3bf0b15 0x325a6e7c3a90436 0x1944ca41f583ea 0x26566cc81330d82) (w 0x39c3b18f051005 0x42c4ca80cf01b6 0xdcc1ba86ef11da 0xe544b8819f06ca))) (q (q (w 0xe7c2c780f7073a 0xaec3d587e11362 0x21ec3e2893f136a 0x25643658d270dea) (w 0x73428186dd15f6 0x265625f82ab1606 0x2741918e4d1de5 0x26541a088cd01c6)) (q (w 0x1bcc36e8afb12b2 0x2c0c28182ab039a 0x373c5eb4995897e 0x12045658edf077e) (w 0x1acc35c86c10906 0x244c4ca8a3b01d2 0xaac2b486dd097e 0x26565818503039a))))) (q (q (q (q (w 0xeb476f82171d39 0x2b2c35984830902 0x17a476785691b32 0x226c5288252842f) (w 0x1b2c07b8ed71bd6 0x38c46683411a46 0x3c9c4da8217019e 0xe7c25f89b11226)) (q (w 0x2c0c1d182270b1e 0x3de4ca81cd0556 0x27520e6cf1b17e1 0x6a459342179ac6) (w 0x3dc10b42538682 0x25641b788368557 0x26564d789ad127e 0x272c4a181cd12b9))) (q (q (w 0x1abc4ca84bb139a 0x73636e82ab148a 0x25644da85190ab9 0x15764d789ab127e) (w 0x272c4ae8ead13a5 0x1d142ae84bb139a 0x73607b81cd042e 0x25d42aec4bb12e1)) (q (w 0x734155831915f7 0x2f5e25d8942839b 0x2c6264bc4bb12b1 0x348e1028bf119b2) (w 0x2f5c25d89cd1396 0x14647384bd79d7e 0x265410282d506de 0x26bc4d5893f12b2)))) (q (q (q (w 0x17e43a286dd17ae 0xc6457d81cd0bf6 0x24fa0e6c1cd0bf6 0x16ec52d45fb8976) (w 0x3dc4a789451166 0x1a46da49958e92 0x22e40ef84990572 0x296a24cc74913c2)) (q (w 0x12645788a5b9166 0x3bb40e089950b92 0x14f24cac74901ee 0x1ae40db8c6307ee) (w 0x3a9456185570ac2 0x2b0e28186dd1e2a 0x8dc56883e909b9 0x2af43d5883110b6))) (q (q (w 0xaec25388411076 0x253c4fd81df0c86 0x1274561874713c2 0x1bfa1f4cf1701ee) (w 0x26541f4483b9e1e 0x22cc72e43e9839a 0x1d1c7878ebb0bf2 0x3dc1f489eb13b2)) (q (w 0x17e21f4c1cd0a06 0x16f47878ebb14b6 0x26bc4d6893f0e8e 0x140c07b83e9136e) (w 0x22cc57943e9839a 0x1d1c7878ebb0bf2 0x140c1f4896912be 0xaaa0e6c0f7039a))))))))) (q (q (q (q (q (q (q (q (w 0x7321f4c1cd063e 0x2e4c07b83e91152 0x73418f81cd07d2 0x1cfc19a8bf2839b) (w 0x18643e98e17072a 0x319422d84550c26 0x216c44b84dd0cd6 0x210455e883f0fc2)) (q (w 0x27ec15d8643094e 0x27844a789eb1e2e 0x1d244d089f3136e 0xfa428181cd0e8e) (w 0x3c4a0e6c0f70dba 0x3c440e643e986de 0x6ac44e44558556 0x295c40a445b8352))) (q (q (w 0x18660d48341073a 0x2332459c0e31335 0xb542ae49958976 0x325c15d89950c32) (w 0x266e25d89ac932b 0xdbc1af4995932a 0x77c36881a90682 0x277c4b388d912fe)) (q (w 0x22cc18c85fb132a 0xaac18f82ab08aa 0xdbc16a8df886bf 0xc644ae89750682) (w 0x272c45988d1063e 0xd7c4a189d30576 0x2b5a1afc4550556 0x1754745839507d6)))) (q (q (q (w 0x38fc3eb43eb83be 0x67c442839b1167 0xdbc6fc83411e06 0xc644ae897505aa) (w 0xaec4e581cd063e 0xaac4a1845513a6 0x296e1b78938932b 0x2652532c92914c9)) (q (w 0x151c5534ad78976 0x25c4320836f0272 0x2d0437e8319045e 0x1af44da82bb0a32) (w 0xc644b841399bb2 0x233430c82d50a8f 0x25644da82bb0272 0xc7c56b89ad127e))) (q (q (w 0x73422a835f132a 0x127477141398556 0x2b0a155c139039a 0x25a21afc139093a) (w 0x3bb40e088a90932 0x3dc4a789e10baa 0xaac4db813906be 0x38543cf435f81ee)) (q (w 0x23ec45c877b117e 0xf7c46d81a1034e 0x3a449886dd033e 0x140c51d86bd0d66) (w 0xbc5e588be87bf 0x115651d86bd0d66 0xa8c28a8ed90ab1 0x4cc07981091432))))) (q (q (q (q (w 0x38fc47d81b708aa 0x26041ef839b0fae 0x2b2c35986bd0902 0x3a451d831107d2) (w 0x17fc4988503039a 0xd7c3a489fb0576 0x4e407b82ab129e 0x25bc3bd88b887bf)) (q (w 0x35ac11b898100d2 0x1b742cd87c90f4a 0x77c4db85d50a06 0x20e44c043e981e6) (w 0x38544b788db11f6 0x3dc1f480e701c6 0x1bbc3a98c9e87d3 0x26041b288fb1172))) (q (q (w 0x3a6c74b81a1034e 0x268c46d83411552 0x33c06d80e701c6 0x115636881df0576) (w 0x166c09987a5188d 0x26dc2ea83e908aa 0xfa60ef82bb01ee 0x23ec1a0837507d5)) (q (w 0xfa40de81b711b6 0x27ec15d83df12d2 0x27844a7835f0e92 0x73409c82ab136e) (w 0xcdc178413981ee 0x28cc3ce81e5048a 0x3fc64e86d1041e 0x1f14587894b060a)))) (q (q (q (w 0x1bd207fc2d50fa2 0x11fc25741cd90e6 0x1bd42ee89b086bf 0x14546498895155e) (w 0x258c365847f0966 0x44c3788311153e 0xf7e4bd831913e6 0x12ba1f4c65317f9)) (q (w 0x47c5bc43eb8d56 0xf7e1ef89c088ab 0x126647e88910081 0x1a5416d8c1d0e3d) (w 0x15a42d581fd0606 0x14844b0864112be 0x1cfc671898f0a4e 0x259c3818a691426))) (q (q (w 0x25722cdc36d0e96 0x289c508859b141e 0x28043eb87d9141a 0xcbc4b0459b8692) (w 0x28345138303040a 0x1a4434a83970fae 0x24dc1b786cd12be 0x2d3418f8af30642)) (q (w 0x2bcc1a481a909da 0x87c079829e865f 0x16ac0fe80610612 0x19044af85690b52) (w 0x29a439f898f0a2a 0x1f645068a271422 0x2f1c1ca89610fae 0x259c381836f0576)))))) (q (q (q (q (q (w 0xcbc4ae874b036e 0x2bcc1a4859b11ca 0xe7c462896b126e 0xc6437e83210dee) (w 0x7fc643429f863e 0x5643b88b190b37 0x1f5c506839f0e42 0xbc40ee81d91422)) (q (w 0xb5436782f301a2 0xaec1ca87d9153a 0x1c1c2cd8b0e8bff 0x28341cf80d10bfe) (w 0x7740ec82f30fae 0x2a7416a86cf05e2 0x77615d83950fb2 0x161438186131a05))) (q (q (w 0x77446988d50ad2 0x1b3c17889f703ae 0xb546fc86fd0df2 0x20643ec8a11153a) (w 0xaec1ca87d7141a 0xaa45e641dd9122 0x19045d28743054e 0x3cc0fe8b9d0b56)) (q (w 0x15a40db8d6b1632 0x278c4eb88fd13da 0x197c37e86f703ba 0x206451382d51bf2) (w 0xaec1ca87d7141a 0x2a9a0eec29f1122 0x36c42d585150c82 0x35ac58c80f303fa)))) (q (q (q (w 0x27b44e485690342 0x1bf437b89e311ba 0xe543eb8a0d144a 0x149c0e242a79122) (w 0x35ac53480f901ea 0x3522ffc2d50e06 0xe7c3ac87f909ce 0x1b3c4fb85fe81ab)) (q (w 0x284440c81dd054e 0x1f645068a27153a 0xaec1ca8df90fae 0xa7c16a8891073e) (w 0x23443a588d883bb 0x275c3a589fc854f 0x1dc40ec859a8bff 0x56c3eb8b2715fa))) (q (q (w 0x34416a815902c2 0xc9c2c6416181a6 0x55410187d10f8a 0x2b9c5a68aeb111a) (w 0x1b3c16a80d102c2 0x1dc43c041558e06 0x132c21c841502ae 0x29a439f8ae71a06)) (q (w 0xabc15a8a27111a 0xbcc74d87bb0f8a 0x55638181551652 0x1b3c16a874b13de) (w 0x55c4e7815482af 0x77415385ff0d9e 0xa7c16a8891073e 0x1cfc3318d0282ab))))) (q (q (q (q (w 0x1eec3e28a27111a 0x1b3c16a82f31d36 0x15a468f41578e06 0x56c3098945164e) (w 0x1b3c5738d03131e 0x12c51941618e06 0x289c6b58b1919c6 0x58444688810fa2)) (q (w 0x251c0ab80d101a6 0x1d2c4a68703081e 0x5544a888c31286 0x1bf437c8321073e) (w 0x55614f82d51122 0x58629684f50ab1 0x7762498ae90921 0x552153c5331d61))) (q (q (w 0x35cc2ac415586de 0x2fc62542b58a66 0x6640cd849508ee 0x3b7c29684810ab2) (w 0x2fe1df83b9056a 0x184c69982471d19 0x25e450885691a06 0xd941ca8bc70fb2)) (q (w 0x35244bb82bb0e06 0x2fc0ee41999272 0xefc71640bf836e 0x161a05fc1dd017e) (w 0x2a41df80330392 0x3b1c04b812d1c5a 0x1f841ce81a7114e 0x155457389f1111a)))) (q (q (q (w 0x2fc27184f50a02 0x231c4848891036e 0x35244bb82bb0d9e 0x2fe49c898312fe) (w 0x39c06d8d551051 0x25e427181cb0ad2 0x29b45e38a3d12e6 0x2fc47381a106ea)) (q (w 0xaec6a489770332 0x25d4367874b12fe 0x55449c88c71306 0xc6437e86f90642) (w 0x2fe14f8891063e 0x4b6448804111cd 0x18620aac5db0419 0x13b45a641998576))) (q (q (w 0x22f22aac6cf0352 0x4b424c85550082 0x2fc14f88910632 0x1266089830e825b) (w 0x12cc25a853707b5 0xdec1048be48aab 0x16a4030821e8b1b 0x154423b45ff8b56)) (q (w 0x6e42ab83fb07fe 0xf6a37bc4f70ab6 0xcac0b347079b42 0x1c3c2408d9909c2) (w 0x1c3c36e873309ee 0x59e37b84f70ab6 0x1b0a0a7c1a7029d 0xc3a195c1d303aa))))))) (q (q (q (q (q (q (w 0x14ac0b3406180c2 0x16141398d328def 0x271c2e989bc8f3f 0x1bc466347f99282) (w 0x12bc35e85b290e7 0x4c1ed48a98dda 0xea46cf498f887a 0x27be2978d82932b)) (q (w 0x1c721f5c6a507d5 0x135c29d471d8d2a 0xea2512c4b1096a 0x35ba54fc1210232) (w 0xdbc51e839714e2 0x15a42f385a89587 0x14042484ad78dce 0xd347234ae99dbe))) (q (q (w 0x1abc35c8c4e95e3 0x524282832c95f7 0x1b046d341498ab6 0x98c3c0432d8d5a) (w 0xaec3388231081a 0xb9c08c80cc881b 0x1b042574b41890e 0xeac1d684ae9727)) (q (w 0x2f5e28a8daa979b 0x2f963a585eb1819 0x2cee1b787031675 0x1c625f9c6c910a5) (w 0x2fcc44386c91b16 0x2ff62ee880297e7 0x1bd2623c4c11005 0x1f6c5068aaf1ade)))) (q (q (q (w 0x21343134c4b8fae 0xd040204c4f8f6a 0x324e2f38588990f 0x8da64fc3430081) (w 0x331e15c806919ba 0x2f1a66ec3430729 0x106c0244d1f8576 0x3dc4ad404987ee)) (q (w 0x2f2c2f383c09ac7 0x4cc0bd884f084a 0x141407180290926 0x1af43598335182e) (w 0x1d2c6ab4d6f8906 0x16246c7875a9aaf 0x29326b9c5f10daa 0x289c3a18d838a2a))) (q (q (w 0x16ac32086f510de 0x1bbc24c8365075e 0x2f426c5c1d303a2 0x38ba5e8c1d503a2) (w 0x352448f86d50bce 0x7540e782490e2e 0x1b5c6ed4d8f925a 0x213c486840f102e)) (q (w 0x540058011063e 0x2d40118a329b6b 0x8a41408dcf8096 0xe546b58b0b05e6) (w 0x226c3f087d10f8a 0xdbc16a85451866 0xd0c3678703121a 0x38b618c88289c23))))) (q (q (q (q (w 0x38be008800b002a 0x2e945f28e111235 0x74449185af0b56 0x2f96374824f03aa) (w 0x814708c3211201 0x2f946da891b0a8a 0x5418f884f1c5e 0x2c2a5f2c0110016)) (q (w 0x36d60ef836f1cf2 0x17c42fb88010ffe 0x2c00a840f102e 0xd0c367890d0022) (w 0x17bc6c787fe8bef 0x542fb89230bd6 0x24122f7c0110016 0x38bc5f285ef063e))) (q (q (w 0xd046f288c08bdf 0x213c16a836f1bf2 0x24b415d8e2f063e 0x4400583210ffe) (w 0x396c5ce45f7802a 0x13725f2c24f03a2 0x20b43218819101a 0x2c00a846117ca)) (q (w 0x24b42ed836f0022 0x8d41f18598901b 0x1f343aa883f10c2 0x20b432182051032) (w 0x203448d87471b9a 0x176c15d85f7123e 0xc7c427836f125a 0x2c19087ff1c5e)))) (q (q (q (w 0x23021f1c0150022 0x20dc78586b91bb2 0x17c441688011032 0xf8c3a2847b1922) (w 0xc7c42783210ffe 0xdbc2f789350da6 0x2c00a88031c5e 0x33645f843e38022)) (q (w 0xdbc70885ef9032 0xf8c48b8e2f1226 0x2c008831f109e 0x194c1ec45f7802a) (w 0x17ac2d7880d8b56 0x7442fb89230dce 0x4449883e303aa 0x1b9c4068b9c8bef))) (q (q (w 0x7542f881d10022 0x20641058b68901b 0x1f443e28b191296 0xb5438f888d0fc2) (w 0x20b4717836f0e06 0x24d43678343101a 0x17c42c286130c52 0x73c2fb891f0daa)) (q (w 0xf8c48b890d03aa 0x44498831f109e 0x24c22fbc0150016 0x226c640480d8642) (w 0x170c3e687d1107e 0x20343ff82051032 0x213c3218e2f06de 0x540058011063e)))))) (q (q (q (q (q (w 0x203649885f7125a 0x7540e8801111bd 0xaac2f38dbc906f 0x20dc3ff8d8f126a) (w 0x17dc40689230dce 0xf8c48b831f109e 0x93c0ea81d11262 0xaae008800b002a)) (q (w 0x7821f1c6291e0d 0x329c05a859b0d2e 0x35ac53e8c9d1866 0x20a416a836f1632) (w 0x20c451381df1b16 0x21c443787d10f8a 0x5436586f510f6 0x249c48680110016))) (q (q (w 0x75437685ab0c82 0x11fc19541e183a2 0x744376836f1c6a 0x1b2437a886f144e) (w 0x17dc18888288bef 0x39b40f089050dbe 0x2e941f188010ffe 0x1bb42d585af049e)) (q (w 0x7440ea80f71042 0x440058015039e 0x11fc36e832a83c3 0x21bc5138e350bef) (w 0xc54414836f0dea 0x200436481e10f16 0x93c0e78ba507c6 0x1bb42d585af1006)))) (q (q (q (w 0x2c49a80f71042 0x7440ea8011002a 0x20361b7882883c3 0x5441bc3650932) (w 0x1bb4008800b03a6 0x155c48d48c183a2 0x19dc26084d309b2 0xcac69587150cea)) (q (w 0x1e2c2eb86e1102e 0x200c4918255039e 0x1c5c00a80110016 0x1c0c51c873e8657) (w 0x11fc19586778d8e 0x1bb42d586411182 0x248c0f081d503a2 0xcae25f891683c3))) (q (q (w 0x44005880303c2 0x1b9417e41e1802a 0xd0c1a4890514ee 0x1e2e0e781d3066a) (w 0x44005832b1005 0x105422b48c1802a 0x2804507852111bf 0x20a45178ae70e3e)) (q (w 0x12cc3f08a11144e 0x21ec438886f149a 0x36ac37a85150872 0x1b1c3c587030cee) (w 0x11fc24e8927121a 0x24b600880150016 0x289c414811315f5 0x1bd41a0886f10da))))) (q (q (q (q (w 0x2b2406786c9109e 0x3b242868da71002 0x1b742fb8ce50032 0x73c49689351bca) (w 0x54005847f03aa 0x7440e988370022 0x746008800b002a 0x7420eac81f0a51)) (q (w 0x248c3768bd1079e 0x7460f085b51182 0x12d451783750ced 0x19042da800b08fe) (w 0x196a294c49d0b3e 0x12d422581251dda 0x246c23f835f1b32 0x14a449a824f0982))) (q (q (w 0x7842d089230b3e 0x44005880303a2 0x54401832b002a 0x1c8a092c0110016) (w 0x200a0e8c49309c6 0x2c00a81e1897e 0x12d2127c2ab0022 0x1bc40898a4d1a36)) (q (w 0x15cc0e8432b88fe 0xf2c3db41d18762 0x133405c847d000a 0x1594493890d0ade) (w 0x374c00c4005957a 0x16e423f8de51b32 0x4942c7832b1052 0x2e600a80110016)))) (q (q (q (w 0x7445f9800515cd 0x2844585837103ca 0x21bc06787c51062 0x1bd4436887b10e2) (w 0x246c05c89350f16 0xcac41482d50982 0x5400588210b1e 0x16e42b286cb0022)) (q (w 0x244a002c913024a 0x2b4c24a40b98b8a 0x11fc3c58deb019e 0x130448d43718d96) (w 0x379477c80cf1b32 0xcac4148371126a 0x54005847f1006 0x21c43e28a110022))) (q (q (w 0x1b8405c86f510f6 0x163c3658005123e 0x2c00a8821024a 0x14141b140058022) (w 0xbf4623891b0a06 0x241407486e51592 0x73c0e98249000a 0x2c00a882104aa)) (q (w 0x383437a40058022 0x1a0c37a400b8b8e 0x46102836f0016 0x16155824f0009) (w 0x65a00ac64d03a9 0x2e62588d0b0892 0xf6a092c4e316ed 0x38ec10641d3887a)))))))) (q (q (q (q (q (q (w 0x93e32189068493 0x9564388a11162d 0xb543dd8ea90f81 0xd8e28284928557) (w 0x156a1b8c41d0ab5 0x11f629583cb89ea 0x1c0c1b78b331afd 0x1ba425745298d8e)) (q (w 0x15ce0868aba8adf 0x19da2cfc0051329 0x20b42d0c5bf0c86 0x15bc4d184af0dda) (w 0x204c00283ad0756 0x16fc42945f78b3e 0x268c41688950d8e 0x1a0e37486ed140a))) (q (q (w 0x1f446b58bd3109d 0x44c4148a691136 0x145434184b501e6 0xea42cf88130bee) (w 0x167e00283ad0756 0x141d683ab0969 0x19dc6f288128bef 0x268c41685bf0c86)) (q (w 0x28bc2fb86e90dda 0x8ac0d281a918fa 0xfe41fe84030b3e 0x20322cfc49d000a) (w 0x31ec47045f78de2 0xeac1b783751052 0x167c2fb8005075a 0x641a0884e8b3f)))) (q (q (q (w 0x368a3c5cde517a6 0x204a3dbc2d50686 0x200c6cf85d71b56 0x1ffa406c0050752) (w 0x1f5c1cd82bb0642 0x20a4406893d1432 0x3cc08681130a76 0x167c1d683ab096a)) (q (w 0x1420183fd07f2 0x1e2c1cb480d8a2a 0x2a543c5c89b0fc2 0x1bb4341882d1026) (w 0x167c1d48515101a 0x32841824683800a 0x284c43d869b0fa2 0x19dc409878b122a))) (q (q (w 0xeac1d485bf0c86 0x167e34180050b3e 0x20b42cf86e91279 0x2f3437886ed1052) (w 0x100c1fe83f90d06 0x28bc25a459f800a 0xeac2cf85f706ea 0x167e24e8005075a)) (q (w 0xa4a2fbc6e1092d 0x1b9424842938b86 0x1b5c28284908d07 0x95612a86f48f17) (w 0x141d483ad179d 0x207e1388ba6901b 0x32ca41bc2790b16 0x2202429c59f0976))))) (q (q (q (q (w 0x190c390888d1852 0x25f42f3882d0e06 0xd3c36789870fd2 0x6427180cf1026) (w 0x1e2c248817118e6 0xeb41d483af0cbe 0xfe41fe859f1966 0x203442780050806)) (q (w 0xc843ff85db0dae 0x214c115478b9006 0x100c1fc83fd0f16 0x1dda3c5c803000a) (w 0x190c3f347778dae 0x167c25f8cb28fcf 0x1420183f907fa 0x1e2e401878b1346))) (q (q (w 0x26629981b70131 0x3682406c52f1b41 0x68c53648538a56 0x24362ed89fa9183) (w 0x244e219864914b9 0x247e70b87f70f65 0x1ed460e83510e3d 0x41c0a583ae86a3)) (q (w 0x1aa435884b31b42 0x43c410414b8d7a 0x28443914923820a 0x287c61c49278fb2) (w 0x2d8c40a492d8e46 0x2e0240aca9d1422 0x284459849878356 0x68c1ce4995953a)))) (q (q (q (w 0x293c2cb4a0f8572 0x1e8c3aa8abd10ee 0x267e6b0899e9427 0x125a1f4c3cf07d1) (w 0xec761476f8ede 0x29b629a89a4949f 0x2aee3678343164d 0x2b4e15d85db0491)) (q (w 0x5c2598c2bb19b9 0xdc0b84b3388fe 0x3b7a5b1c47f0076 0x33c425a84d1088a) (w 0x12ba5c0c6ed08fe 0x2e9637685a90896 0x2e9e223844b0961 0x325e8ce6b0545))) (q (q (w 0x2e7a5f2c50f09fa 0x359a5cfc6ed079e 0x30a623f852b09ea 0x2da619c5650d45) (w 0x33b2566c247159a 0x14047244c738dca 0x2f4062817298f7 0x31ce2418c7298fb)) (q (w 0x3252650c2bb10d5 0x2df40bd4c95835e 0x69c1ce4b7d82ea 0x77c6194ca78692) (w 0x339629589a49867 0x33b6233874b0aad 0x324e36a85691925 0x1252685c5351dbd)))))) (q (q (q (q (q (w 0x1d1452a4d1b89fa 0x38c1b14a558be2 0x120c06f849486c7 0x10e439f4d678dca) (w 0x12c51380d514d2 0x13bc3eb802301a2 0xe5c55d8b291b46 0x1c0c16a8afd169a)) (q (w 0x2ca61a486cf06de 0x12a2504ca0903ed 0xc2c404883f1756 0x14944a882050b92) (w 0x3702185c3c501fa 0x10ac2c34bab8346 0x24b2626c08b189a 0x41c25a492d982e))) (q (q (w 0xfdc1ff85129b17 0x36f628a84589b1f 0x2a2a6e9c5d712b1 0x3846268843f083a) (w 0x138c2768a770929 0x5ec3bd89109c5f 0x229453b8ccf06c6 0x215419a8349182e)) (q (w 0x225c50888610e3e 0x185436689591126 0xc644a9491192be 0x492667c70314ce) (w 0x333c44989111422 0x145436b895f0e06 0x24461dc8c66824b 0xaec5e3c36f178d)))) (q (q (q (w 0x2a2a633cdcd12c2 0x157c2ad846709ea 0x259c667cc7b1aa6 0x1c5c60b829f18ce) (w 0x319e3798a47036e 0x140c61d8e6f1da9 0x333a61dc1b70e8e 0x2d32667c74b036e)) (q (w 0x2c1c5344e35982e 0x38ee5798b07982e 0x14144888d530ab5 0x2bcc0db8c6701c6) (w 0x352a633cc3b12d6 0x2cec5ed8c1708a6 0x257c2e786150d9a 0x2bcc61d896b18ce))) (q (q (w 0x291c66789670576 0x38140f44bdb8de6 0x7c1318cfd0676 0x8d4118871d0e46) (w 0x21743e887ab1422 0x81415d89e710ca 0x1a7c67e42638b86 0x7a43c9875d0c8e)) (q (w 0x2af411a8231003e 0x219442d87d10f56 0x27d42e182050576 0x170c2b689630676) (w 0x98c30e8bc708a6 0xaec2b6896308a6 0x2cf200fcdcd12c2 0x142428a8a1d06da))))) (q (q (q (q (w 0x170c00f8e930abe 0x254c6e68961040a 0x310200fc1bd0632 0x376c4ad8c010f96) (w 0x81466785f111ca 0xc644a98321126e 0x7a66e689610daa 0x14542ad84e3003d)) (q (w 0x2f1c59e819f182e 0x81415d836f15aa 0xc644a98321126e 0x259c2da8dcd12c2) (w 0x2f9c53b401f8be2 0x3adc4cf88e5066a 0x37344b0895b1876 0x24dc00f82bb12d6))) (q (q (w 0x98e2f889670642 0x157c323c1d30961 0x3a5238ec52f19ce 0x1cbc19a870106de) (w 0x38e454586350e6a 0x10f4258475d92d6 0x2be42ab812b0f27 0x1a454147cb8a5e)) (q (w 0x67c0e088a510bb 0xaec4ac89610e3a 0x1a43f1471d92ce 0x27bc1b688a50612) (w 0x3cc086812b11ca 0x98c37b875d0e3a 0x256400f896b0576 0x8142da85f112ce)))) (q (q (q (w 0xc644a98321126e 0x7e6e689610daa 0x2cf414e82df1135 0x259c2e182bb1086) (w 0x8144b1895503d2 0x37344b08321126e 0xdbc37f86e912b6 0x7c36a831912a6)) (q (w 0x23942928b3c83d3 0x29544b38c3b0b86 0x256c1b781e912d6 0x81400f86ff0dd2) (w 0xc844b08953126e 0x7e36a8dcd0632 0x8142e1828515e9 0x1bcc52341e98c86))) (q (w 0x225441e81e904c7 0xdbc421889b0fa2 0x1d2c4b3874712d6 0x5ea0f4caf3003e) (w 0x226c04087e10f7e 0x14540998a6900ee 0xdbc2cf8cf101ae 0x50b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163),(5,4464634540024033370153),(6,119860593524869),(8,532359556075583607376678674473),(9,119860593524871),(10,18445188631978360631351094354817597470),(11,119860593524883),(12,702641815212294172),(14,10920940892388331790341),(15,9445854487955688030260),(20,8117414157133615906949),(24,66800826099900788803485832),(32,53330340913183),(33,7261835529744121302002566739337220),(34,549711874340248885204465402004),(35,8412679160296561352741),(36,596758434119235746451376439470),(39,130868802688602808906743815),(44,113260906135695),(48,74356280566225577106915463),(53,79792683087193140900184068),(71,210560637960224),(76,1013423726283423879),(78,125908846616709),(82,67103094448298091678449812),(91,8892402627796626940069),(92,549710363109187388973622886534),(95,1157563659410702432),(97,120956212289669),(100,1491011),(106,2535563671855190644012429787316228),(120,815243901531111464),(123,16979533911),(125,419247151880939454853230208444748456411142),(127,589386673847065438610858651662851745628200),(138,100615985537171),(145,963870386419851397),(146,616563056637876645613359996980),(150,1157563659410718876),(155,1753254225954763819422961832527388271059811970501207703556),(156,139103523110999),(161,66196437058138960729112723),(164,77379554490073567854813330),(165,125909316911319),(167,4464580469338767859729),(170,111225344864155832655675433),(171,37783101106373986005458964),(176,1013430326641557663),(179,1153060607929073883),(184,136903292125332),(195,279807698175895012606894129200),(204,34155881083294467783729181),(206,127008492937366),(226,34714098371530974360876913147404806476809793323014),(227,8377635456922900705291778294169650),(228,138554573168781),(229,136903963369620),(230,209465086214248),(232,114853413662641073013882917),(233,126457864577158),(234,2150173131189928875084353894891550),(238,73753035317187854990737576),(240,657599221734514775),(243,10773348923201055662084),(244,9187509996729163112500),(245,13208422760010325221414),(250,9003074083391570092165),(251,810742502202318980),(252,1026919682631073957),(253,1026915284316102788),(256,74357461157846294518292615),(262,111225344864159682557190192),(263,10847144907794660253702),(264,262474118076966323544475885574),(267,136354475212887),(268,8523220018653901873302),(269,9076838540037728886919),(271,819750800968704134),(272,1108003719927357575),(273,126457663250599),(274,1035927981531652230),(277,1008926177124515936),(278,93089501958333012635713545),(279,9187550532977523703905),(284,1072091135157574653666461630505),(289,6247269390239409425124506778877958),(290,1769972931565568044),(292,279807698175895001061283725344),(294,2535576054278599099717986134999084),(295,508963389251649567),(297,35062427716426863030337565),(298,4612231017761222754396),(299,1396207697866973206),(300,102266259734690),(305,16710533160),(307,107598678058756990325727277),(308,122113314174696520581120029),(310,37783101322570960462135344),(311,9445818464106941382829),(316,8744747577974843482260),(321,108210298305266000844955695),(322,1416190522945724564741347151740052288610521556043776319536),(324,10847144917140509089798),(325,1396146124410445839),(327,9224493560170953719986),(328,886396201694690895436865437737),(329,15237519568273140015145),(330,128452426897000134244352014),(331,74357940935341590908985522),(332,67102098400679855119319182),(333,557135889458790364289495687303),(335,1157563659410702388),(337,609136625549358428175966994566),(338,10921269719486788083750),(339,8302025738897511932049),(341,93393320049403090404974596),(344,175925014814737),(346,68010194853064910488985750),(350,140754468610253),(354,8892168410377017901201),(360,87971467542664),(370,5132068668962635871980456785469597),(373,837769598330101906),(375,1387141674136010772),(379,92368976379944),(380,1026943868463816800),(389,5111583205453921663793065930186783),(390,51509329287318229683920250671667920900),(393,4612149942519012433961),(398,1720443783642538039),(403,130870721258093759498174490),(404,767606847874518221259964399634),(405,126458267099270),(406,13758783636),(407,1121465033201975325),(408,9076897086833086128283),(409,206716307046453),(421,11363433064927097757716),(424,37363872916020383205422857533858124810202204454941),(426,1139514621721690274),(427,1139514621251829917),(431,135254830145734),(433,15101100189),(440,9445746397715266904224),(443,210013029621815),(448,860288145685758111),(451,3800452650538180616224),(453,76473782561672966145056988),(454,1616860993286889573),(463,67),(464,633901773933556344464017268898),(465,1139543212245655721),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(473,129661463572743782413180940),(474,107598678045244540498288645),(475,11363649242107861958661),(480,125358017388676),(484,3984960646211910934569),(485,1153045214564933792),(486,12027664488512367419398),(491,126458200178887),(492,117661570228358),(493,126457663250566),(494,126458200121478),(495,7181353014),(497,1139543212379906212),(498,13909313462568936202281),(500,74357830281905344760963279),(501,134705074331846),(502,1153060606586691772),(504,1117020816129425449),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,402913099930017104501879787373371544715268),(513,986377388634980484),(514,1441205211233591313),(515,65894242622850078675615876),(517,11363649242107862130708),(518,2256054939973788870689774367182248334240479095478701858854),(519,4612194981814559236149),(521,77379554490089513927573649),(524,7221300425026880611669835067326469),(528,1153060608667254963),(532,131406002446470),(536,11363757363134139375652),(537,13577312602189103489072),(538,999917325514866823),(539,13208332683068297371689),(554,1108007568553730207),(555,262472305979671133941301526556),(556,67103316016394208050987140),(557,85771571437601),(573,1139547611097530583),(574,1153045214363574432),(583,4949492320208892379590602559733924),(585,14765555860),(588,9076766462650871070886),(589,138005085651092),(595,13208377720165559361609),(600,122060220711062),(603,2535603292889062655211326757535792),(604,70126220933327874010955926),(622,13577312605488242360361),(633,2515281263158786803703400460992540),(639,13909394532861196697679),(653,1720442134777831503),(660,945901049773373143450099613751),(668,3578916077419572281373),(674,563003283426680870),(675,16710697014),(678,609136020496080757305206030484),(679,118210789040263),(680,140754468872411),(682,74357424376962979915284614),(686,100062068400182),(691,13208377720165559099433),(693,17614319690372888063741565640026431525),(695,1121518367436062918),(697,123709488152735),(700,1139533865859792992),(701,107598678076773038303551493),(707,1062977070777794724),(710,36876296250373398803701807),(714,1013431976714698897),(717,2150098843603716459575852614696964),(719,968354193227153521),(720,563016481458937918),(722,1153054010859307153),(726,1071984270166769830),(728,13208364209366676987945),(742,9150666049822886010953),(751,103915929854108),(752,8560329705974398263431),(753,7748786737422262079492633850789948),(759,255046176679795871702692831273),(762,139103322169492),(763,125908175847572),(765,92365487005736),(767,609138438975003871658447847592),(768,14020088513050675290157),(771,69517404073944176476626992),(773,210014909087799),(774,11363649242107258052628),(775,1387164214124453908),(776,14905446623357811671084),(780,30528955852337957577236509),(785,13429734148748914294828),(786,2515296122367639844610651296153604),(787,13429788191944442740780),(792,77380587593335930254500013),(796,71637304344289428509073540),(797,626473226597592412882832957588),(798,1135039063399170220),(799,633901471333153050184327495884),(803,8486502191235196960902),(808,13503521126143398363182),(810,74357830281905344559308966),(812,131956831363177),(813,131957436039342),(814,131407076245678),(822,1008928925903593630),(825,98964167385140),(827,563016481257619518),(830,1441185969176043549),(833,120960373522613),(844,210013029818430),(848,13208377720715449483334),(849,257522057164172478927826354196),(876,136905640345652),(885,1153045214430208095),(891,1153060607929049303),(899,74357424408490929508958407),(902,886458763938104537795170590758),(906,138555311210682),(908,940942028867007175288410374204),(909,15302303891),(913,1711436585126035516),(914,309519165702405850142901272593),(915,13540387581146570522690),(920,138550612820022),(922,1153060608667254972),(924,1067476821644779680),(925,77380587593330983257620649),(937,37388391492415612455351320516559511687),(938,3481897),(939,1769950938648330244),(940,1787965337157812228),(941,9187541525778134745284),(943,1823994134176776196),(944,3318039),(945,1387137825308483604),(946,7748447747163028619411),(947,126035128903311657187844116),(948,1544786353395785750),(949,3514653),(950,11843318661460032880688),(951,1099006416277250196),(952,124826092160020613624643610),(953,2213857014314522877974),(954,3318025),(955,76171514123196522756145348),(956,3481873),(957,73752777022205437840334981),(958,3252503),(959,210013029621791),(960,262470492037476332793191841836),(961,279807395833728110513388732462),(962,89464532510089730620424200),(963,3318043),(964,3416349),(965,80273342496881),(966,3383583),(967,3547423),(968,1301598570319036460),(969,999917328803684502),(970,111225344855152481960271920),(971,3252517),(972,89464348029142593159110664),(973,3186983),(975,604186074354943536044874989709),(976,9076870068535266394247),(979,3449129),(980,4612231017760954220604),(981,3547433),(982,14352044320389790793794),(983,14499618272979467206722),(984,1783483730447679532),(985,1819512527466643500),(986,1842030525603495980),(987,4611965271844411670550),(990,72845455256526777146785932),(993,15790975927630359339028),(994,3547445),(995,2924855),(997,1153045214430683343),(1000,3547447),(1001,14942340130748496445506),(1002,15385134060406556999730),(1008,3547457),(1010,277331515939669825596911108140),(1011,108203030288100962167611465),(1012,1026940575633997924),(1013,100063679012918),(1014,3318087),(1015,136903963369629),(1016,1441205211233746973),(1017,1121522765952377038),(1018,3252569),(1019,1720437186371239983),(1020,9150611998933997396054),(1021,3318105),(1022,59847953106111429574983815),(1023,756685010740740136),(1024,1026900988382969956),(1025,80273342496840),(1026,886458763716739087168616841238),(1027,3449175),(1028,103669226418631032005124134),(1029,197366028582950),(1030,9076811512392852299911),(1033,1134987379439861884),(1034,1032479775975969645672121409577),(1035,1080944183911415920),(1036,11437445230550093045801),(1038,13429788191944442880044),(1039,8117346605888185802900),(1040,963850593599782998),(1041,1589822349669490710),(1042,14056855885013754445856),(1043,3514721),(1044,819735405523927094),(1045,240188780772685948737334542358),(1046,1035908187637710950),(1048,3416421),(1049,3449189),(1050,3481957),(1051,4949474988141426546028659145416852),(1052,3209981195945246973981),(1053,77380587629368027419279580),(1054,3449191),(1055,3481959),(1057,1720443784716410942),(1058,1008886589873487968),(1059,262463237744567271133242507268),(1063,810728206269186100),(1065,9076811514592211124359),(1066,13577366650332836864017),(1067,8265123243004034752585),(1068,596755107654527193536763691024),(1070,257522660704686533012397228049),(1071,25636487227),(1072,3481969),(1073,139103322169365),(1075,124826092403235885767155765),(1076,8458398706495535807934369781587988),(1077,4464634540573118038048),(1078,4464580473187998277652),(1081,118211594469559),(1082,1153060607928795284),(1086,1121522765482082451),(1087,7221300425026880611667086758289449),(1089,125908846542981),(1090,88517128732700),(1092,36574286156368385428193288),(1095,3137845),(1096,138548934582325),(1104,1711436584387518493),(1108,8781690632659889864870),(1113,176477455179807),(1114,98967322140813),(1119,990891434696556676),(1120,562997785398599697),(1124,108202919607636518030991401),(1125,125352446599209),(1131,9482765963555997745204),(1135,269902968640626434001976442908),(1136,711649014467035166),(1140,139103322169525),(1141,118207634505758),(1147,9003096605238333579460),(1151,307042076661112988414421516332),(1153,4612235521360111583261),(1155,60479649480735),(1157,6247244631740855176926266120110086),(1158,9150665990448251215913),(1159,419247152002633912475140212974033521770502),(1160,125909182554260),(1161,115465993139847419222679600),(1162,14095005892302026367031),(1164,16443285645),(1166,8117513251718782230676),(1167,122115601602514899060604972),(1168,8117513236325418041405),(1169,963870935705747542),(1170,175925887369263),(1171,1445724207111176252),(1172,126034354072493372836585513),(1173,1616859344019447902),(1174,445705566861896854066581282848),(1175,633901773859782885566607753384),(1177,4464580469339237646365),(1182,1117012568181407864),(1189,1396163717401862163),(1195,887309742778802308),(1202,76171182117838041390874757),(1206,9076622340864584368191),(1207,1116993323036344440),(1214,623995533130310267332200071364),(1219,1441205211099373585),(1221,1396163716932059167),(1223,1035947775090065607),(1224,1441220604396478496),(1225,562997785868541983),(1226,126035128903311657187844132),(1227,633901773896676373164203933905),(1228,633901773896662832675353378978),(1229,125351037247575),(1230,4464634540572312592401),(1231,9445872513350320791700),(1233,1116972980930379896),(1234,1108007568822427798),(1235,1396163716932083743),(1241,9003038048546163638420),(1249,1026940575633998021),(1256,1013429776952729733),(1262,68010231742057156204273716),(1267,13577312604388730732585),(1271,9445746393866841620625),(1272,981897982156128310),(1274,13577312602189640368169),(1275,1711506404651393084),(1276,1135026966690889852),(1280,1441184869798633501),(1281,76473782579684608089497653),(1282,210015110283326),(1283,1720443783440949279),(1284,445709195115306919975552450692),(1285,108313439240333),(1286,3383607),(1287,1441184868859109393),(1288,3416445),(1289,10957910972519902920742),(1290,4612122919272450531357),(1291,544759509646406076895413289100),(1292,227055459819542),(1293,1116968033195065393),(1295,3121473),(1296,1153060608667254932),(1297,1396149973036736534),(1298,74357203016031898994720918),(1299,3383679),(1300,3137917),(1301,126451958202455),(1302,4612208486567536721951),(1303,83021986971678),(1304,4422035766125953499335997233741966),(1305,252559716987521837668862312452),(1306,8744567407048492089396),(1307,13208364209916567396422),(1308,210564597842024),(1309,14765670581),(1310,4612208486565859000352),(1311,936835043887792261),(1312,194072191680574),(1313,1035947774888738918),(1314,140754200477928),(1315,8053489704),(1316,1013397337400311944),(1317,176479804309566),(1318,14899929271),(1319,14765301893),(1320,2548021),(1321,9335137996365948010692),(1322,76473745668184818255823016),(1323,2629941),(1324,14130642861308592652320),(1325,100066832932904),(1326,210015110414430),(1327,131956697145449),(1328,1108009217821393055),(1329,210015110414398),(1330,257522056057331805708100116512),(1331,210014908956727),(1332,210015110283319),(1333,3137857),(1334,1108005919286091926),(1335,549499631839871008),(1336,2629943),(1337,36574286156371133603242013),(1338,85769960357916),(1339,9999646748),(1340,122060220457095),(1341,63145550647122476797166260155119534116),(1342,11363739315200122454036),(1343,11363464595622852853780),(1344,3137895),(1345,31435871586983913246162952),(1346,136349442048052),(1347,9445872508951536042172),(1348,4464634540573252354080),(1349,981897982156111924),(1350,125358352932996),(1351,126113435359428612),(1352,309514329740872984489537830943),(1353,716158662482231432),(1354,1720437186975481918),(1355,139102315061396),(1356,9445872513900345041084),(1357,3624304680),(1358,3416373),(1359,7932987261437885997188),(1360,11342381110),(1361,9445872508950931939516),(1362,2271904730338006202848682145497134),(1363,495447640218402848),(1364,34155880916661280966967316),(1365,88512699531280),(1366,3969690555134157295794631275832247299990831150),(1367,3449209),(1368,3088705),(1369,36574286156374983437443101),(1370,36574286196931569809358865),(1371,1013396237888684168),(1372,604186376475573839181181763732),(1373,4611965270744698748960),(1374,3383655),(1375,210013231210558),(1376,210013029646387),(1377,4612100382582146072598),(1378,9445872500154973159629),(1379,123153356161064),(1380,14765711541),(1381,139103322013844),(1382,72846340956973885868581029),(1383,77380144857964063808397509),(1384,13134545706772720951337),(1385,34156213124698790477242400),(1387,1121527164602982598),(1388,2287666511357753475104),(1389,3121461),(1390,175928370397215),(1391,1441205211099488285),(1392,4279914871318385000468),(1393,126455112474729),(1394,37783433390988083551780924),(1395,1711436585662906428),(1396,73752924618707915652055245),(1397,37783211921946417083858982),(1398,1860055372090761247),(1399,1711436585663037500),(1400,93091900318791571029205033),(1401,16710549556),(1402,170427993702438),(1403,1031448023820116116),(1404,1153045214430617760),(1405,1720513060794449982),(1406,270246217567748128),(1407,270246217769074720),(1408,4501428926438655279142),(1409,15033376855),(1410,981897982156013608),(1411,54407417829823041646592055),(1412,175925014896672),(1413,11363716799950899028004),(1414,107598936367221066481573924),(1415,1396149973036736550),(1416,123159664599136),(1417,67102098387169056237207694),(1418,66498484131187316948705428),(1419,1711436585998581852),(1420,170427993727014),(1421,76473634987712128990462130),(1422,4501428922590028939295),(1423,107598124629397786098835497),(1424,197370592026662),(1425,8855464076159572877366),(1426,14362288225),(1427,35061136435334504106983456),(1428,4612163430228015972381),(1429,633898146676441616215547707565),(1430,37783433390988081404280864),(1431,4612235516959112167456),(1432,11806479219254102499369),(1433,136903627669652),(1434,4503148070054836992469201363058833),(1435,1396198901773951014),(1436,114852565098911131373248581),(1437,4612194980714644955184),(1438,34155991790803048599052326),(1439,108312969494662),(1440,968374535534575763),(1441,9150296695277598728215),(1442,75566055071195379098968221),(1443,8117414157133615865989),(1444,9335097462319832473764),(1445,1445724207648047164),(1446,4612208486565724741664),(1447,134154512662621),(1448,134154512211989),(1449,7932955736241568268438),(1450,1044961022799282309),(1451,4612100382582146121760),(1452,210560637960240),(1453,89466672481051857104838697),(1454,1108003719926767639),(1455,8117414157133750182035),(1456,62870636653085369849487502),(1457,136903627415685),(1458,7674566190327676371077),(1459,63475173286816934754680979),(1460,3568538478916780642101172875009921033351348230),(1461,4464634540573117906975),(1462,4169419054460850004009),(1463,76473782561670216627486877),(1464,66499000599473590939918484),(1465,138555176222760),(1466,1396146124611698719),(1467,14020088513050473963612),(1468,135254830145686),(1469,14020088513050473570349),(1470,623988277361513036796581281932),(1471,67101286662874168734933134),(1472,571997517307447887335921991812),(1473,35062058772539289297477652),(1474,2287643989510319243286),(1475,8458527442281703817503829112725540),(1476,8302025743298712887456),(1477,1013423728967811229),(1478,134154848600212),(1479,175932665479228),(1480,1819512527668027438),(1481,1108007568553853107),(1482,92368977051688),(1483,77380144799411770892746909),(1484,9150611947252722769961),(1485,1720442135448969310),(1486,1121523316177813670),(1487,1040455223410835663),(1488,74961592138865116760277112),(1489,1099004217925451981),(1490,70126220951342273326080198),(1491,131406069620886),(1492,33551491928950896100589612),(1493,1441185968370737169),(1494,1035926876180766772),(1495,756690507694317608),(1496,626470203840244957347201654932),(1497,13208422761659592663110),(1498,1153045213624926303),(1499,9445818456959444705440),(1500,9445746393866908729503),(1501,9445818456958974943392),(1502,9445746396066401747101),(1503,107601666485341776270606372),(1504,5131994375935777747448446611333268),(1505,126451958226985),(1506,76473745681695617137934504),(1507,4612194981814156582960),(1508,13577312602188096593959),(1509,9076843046387410083975),(1510,74357129229031411410845828),(1511,14094467253),(1512,609136625549358428175966994583),(1513,14430011573),(1514,1067447680156934276),(1515,1004371444501381182),(1516,1013430327111630998),(1517,77380439947293857413824564),(1518,2535588436701712380475322136920081),(1519,8892371100950437871782),(1520,11474343244840013709350),(1521,1153045214563803169),(1522,121509860581509),(1524,131951059410985),(1525,1080990366486618164),(1526,72846082459336082153635976),(1527,66497856797758229383905413),(1528,108202661339699891323461673),(1529,37783396461468940560269372),(1530,1116971880478548009),(1531,9298239956233342033961),(1532,131956831232041),(1533,1153045214429700129),(1534,5387052824449145184297),(1535,1098993767732551813),(1536,210015110225951),(1537,1135007172124975158),(1538,1135033560404377661),(1539,138548934672445),(1540,131949516365865),(1541,9297978755151536250903),(1542,140754200363223),(1543,8855464076159304409142),(1544,1026907584580100126),(1545,125352446664809),(1546,1026920778719633462),(1547,98966516506685),(1548,138553766912117),(1549,9445818456959444811983),(1550,309519165997544756919495245870),(1551,126034501659974902867107860),(1552,100066161918015),(1553,125356406153333),(1554,1026919679208005684),(1555,1135032458745421929),(1556,1013430327111237780),(1557,6973432271944817221673),(1558,1153060608666992797),(1559,1153060607593316540),(1560,11843278096073809510436),(1561,257522661737762750684671057940),(1562,270246217769156630),(1563,122060220211335),(1564,1441214007192395808),(1566,37783396443449041405517855),(1567,7932901679850289528979),(1569,1085491216597000332),(1570,1117018059497611305),(1571,657599221734514785),(1572,596749970605233053198351302801),(1573,11843354688055209811990),(1574,70126146921143557438939268),(1575,307042076882518952194490089516),(1576,108202698242201285109932073),(1577,1720435537305067551),(1578,1008892638194090080),(1579,1098999269451800733),(1580,126457663250575),(1581,9150589481488032718968),(1582,614092616356500735821922615416),(1583,1612350795918647366),(1584,1396183508611162150),(1585,1139536065151516876),(1586,210014103625815),(1588,1711436585461653564),(1589,15302434957),(1590,4949472510446778586668704984178836),(1591,123709488013469),(1592,968387732626989206),(1593,13154820243),(1594,9150580475938179620984),(1595,9150553421901131186296),(1596,210014908588079),(1597,1153054010859167904),(1598,6936696433976968110220),(1599,1720545485649223727),(1600,945894393044345653132953894950),(1601,262472003526792244406432153644),(1602,89464975227449398050234376),(1603,53329870970909),(1604,36574286174413574290292804),(1605,10957829906074121445417),(1606,107598678076773038438522948),(1607,77380587552798587014054061),(1608,1139547611298930919),(1609,1121523316177797284),(1610,999920074226901139),(1611,98962556772404),(1612,13466582570659865747462),(1613,175930249535520),(1614,1387164214124494893),(1615,68725986730015),(1616,36574286196931569675214880),(1617,74356870862035935812698271),(1618,118207567093831),(1619,1441220603456757777),(1620,76171329655755785660235924),(1621,62871780364728737918419079),(1622,2271899778577775274351287710793772),(1623,277332120402588641210264829996),(1624,14906410421716219404320),(1625,981902380337037398),(1626,11843278096073809510408),(1627,31434358922440823179313160),(1628,1441214007326769193),(1629,549490835746947104),(1630,49186425787276915460773513362661474312),(1631,7748142940296344128765738736795692),(1632,609134207402548785087855706262),(1633,117653515976744),(1634,74961333834901890245099640),(1635,257513593355233567821487407121),(1636,1008928926910234782),(1637,122060219670551),(1638,1099003667498041476),(1639,9187564039924692017204),(1640,1134993975838253151),(1641,6198813155830516449320),(1642,1607818055877165076),(1643,6641507992001781465140),(1644,2941239),(1645,14942340134597927993410),(1646,1441220604396478512),(1647,31133566412661804285370376),(1648,14020088509751603486811),(1649,1720442135448633391),(1650,1108009218089869462),(1651,122060220784775),(1652,1139537163991171100),(1653,31132127499066211769253910),(1654,9187564039927511089359),(1655,257522660298858163390787092488),(1656,8523395679379461947524),(1657,66498484090639526938181777),(1658,72845455265533977341075596),(1659,1441176622521909277),(1660,609139043400997663483308130470),(1661,130307430326404),(1662,1396172513025081391),(1663,7674638256168252850309),(1664,9150566960191495512184),(1665,1711436586065690677),(1666,8818557098109563429024),(1667,4219253766397522424581977686638737),(1668,106389051217826614702506001),(1669,8449613206687204286623),(1670,1116979029250982008),(1671,9445872513900143747292),(1672,123709488226439),(1673,124825760307802112581509182),(1674,1044961022799061125),(1675,6198754580444501057576),(1676,1108007568553951415),(1677,1098998719695790228),(1678,9076834030390988685446),(1679,4612194981814290841641),(1680,14094447471785480273960),(1681,31133566489232894025179177),(1682,73753367372096930460377261),(1683,131952670613609),(1684,309520072839546483521964605488),(1685,9003096605238333579428),(1686,1121526065091354820),(1687,135254360244374),(1688,1121527164602982497),(1689,604186074354943536044875022504),(1690,134155184300228),(1691,1153060608667295932),(1692,197370525368382),(1693,14020088509751603191861),(1694,175925887238175),(1695,3088695),(1696,75566940623003906559590578),(1697,86441664369572614550798343),(1698,136903963328660),(1699,170427993702422),(1700,563012082606710825),(1702,134155184259205),(1703,136903963328645),(1704,28412966863746267580129302),(1706,75264192600716641195188359),(1707,1121530463808970977),(1708,11363757332347545362452),(1709,1153045214564941973),(1710,563012080325025845),(1711,1153045214564941983),(1712,9445872513349582594196),(1713,1139528365549494324),(1714,4464634540572312592413),(1715,14765432979),(1716,1441205210763927581),(1717,170427993726998),(1718,86871083065377),(1719,41376907162560745236953246907423498292),(1720,139104395993233),(1721,616566985794377865346520776836),(1722,4462669916623847844076646281920645),(1723,226507516444776),(1724,13577312605488242302993),(1725,1139548709736685772),(1726,716158662347915399),(1727,175925887426608),(1728,77379554422519023688474774),(1729,14429904991),(1730,93091568245876895357747245),(1731,1040449725517054102),(1732,228706539700328),(1733,1108003719927611539),(1734,122060220711095),(1735,1135030266232430748),(1736,138551150149807),(1737,1697908740726382630),(1738,1139548160517439645),(1739,118209647952019),(1740,139103322128532),(1741,11363716796102272589844),(1742,1720550987703746607),(1743,139103322169540),(1744,1108007568553951367),(1745,2287666511357552099350),(1746,1108003719927685270),(1747,134154513129620),(1748,1139547610023608468),(1749,563016480854884414),(1750,1139547609352478868),(1751,1139547609352085652),(1752,136904097587350),(1753,1153058410180968679),(1754,35062649252999981638787113),(1755,1135039063399170237),(1756,1153060608667254845),(1757,1945623766286172220),(1758,64987363592510298475495519),(1759,37783396497497734961684509),(1760,1441185968370745361),(1761,170982246301751),(1762,139103322169477),(1763,14130701413602044952646),(1764,134155183751315),(1765,4464634540573117898781),(1766,140754200355045),(1767,252559716987521837670137520149),(1768,999917328669073543),(1769,810714460964331572),(1770,1441205210763886623),(1771,136904097587335),(1772,16980263069),(1773,9187577559523157352663),(1774,1108003719927611527),(1775,8892344050210917433480),(1776,1139543212782297220),(1777,9335137996365948010660),(1778,16980304029),(1779,93091900318791571029073940),(1780,134155116699796),(1781,11363739317949035880468),(1782,1720443784515035223),(1783,206716307046501),(1784,138003609215111),(1785,8855247872040303894580),(1786,1842030525804879918),(1787,9076901597031260020902),(1788,30527664611779644701933609),(1789,170982179242088),(1790,2150158270771006118243477641109550),(1791,135255031472287),(1792,127008694263967),(1793,1693422187489140777),(1795,1720443784716410974),(1796,262474118076930293647676858374),(1797,4464580491880165728294),(1798,13909313462567795351593),(1799,8227792849608137695270),(1800,1004424226965717044),(1801,933444573054567718107344601165),(1802,1116980128896811128),(1803,222108462866476),(1804,945894393044345653132953960510),(1805,115465624150917801633693758),(1806,1441185969645789201),(1807,9150598491985956544632),(1808,9150598490336890331256),(1809,9445818456959310102673),(1810,9150598493085333971064),(1811,1116985626119446648),(1812,9335178533710396661980),(1813,26296165957179614920155153),(1814,1121476580557750326),(1815,9002956932617996050484),(1816,3023169),(1817,9076843046387410321519),(1818,54407417829823041512071200),(1819,810735354235617332),(1820,9335065932723052249140),(1821,616548546981949199941410455604),(1822,1720442132025958439),(1823,227054990057503),(1824,125352446558295),(1825,589388335341408687189638689899076500209670),(1826,74962293160180313788874872),(1828,9445818456959310471328),(1829,15348154995619142377510),(1831,66499000473372251483439244),(1832,1121524411662205030),(1833,34156139369251541321482288),(1834,6247705149970195509013553187291140),(1835,9335169517714511872120),(1836,1720437186975481887),(1838,136904633532470),(1839,68010121075103512023670824),(1840,72241841050081336164081814),(1841,1121528814003601508),(1842,9187527987483609169974),(1843,4990064567963310287404147288637574),(1844,419247152002633912475140212972383449022470),(1847,9445872500154771439775),(1849,74357793388417197140197542),(1850,4564012633351515192303627992744078),(1851,119860593524808),(1853,77380144848956864553672879),(1854,35062317035966269265018900),(1855,423371354012958752),(1856,945823066051981443245023969324),(1857,227057339187255),(1858,549700692145365843807275499662),(1859,4462669914206844764081977826623621),(1860,262463237855265752722788368388),(1863,100066161844278),(1864,125355600846953),(1868,35062317035966269265149972),(1871,9150242665829321703544),(1872,77380144830929271837294767),(1873,1720437186975424543),(1875,4169428079252425056287),(1877,257522661627091298389806432294),(1879,720658413684662405),(1881,126459139006569),(1882,170434436194357),(1883,9445872513349582594236),(1884,8412526037910505988148),(1885,1139547611433074913),(1886,1139532215585407016),(1888,16979828883),(1890,1044961022799741061),(1891,68009715161141307633746065),(1893,1139547059999326328),(1894,139103053660188),(1895,1044962122512277637),(1896,1819512527667970077),(1897,11363716799951167463444),(1901,9076748448252361490582),(1902,981897982156251268),(1903,125908712800453),(1906,125908243038405),(1907,1139532215585505332),(1908,7674732831760427630725),(1909,68916446482411162749247630),(1910,139104395993248),(1911,92368641335345),(1912,131952670801969),(1914,609136323133350497794323972231),(1915,123155302629472),(1917,62870046294216368882516103),(1918,74959636536262336344899704),(1919,1008892084880908341),(1920,74357719596934552620417159),(1924,11363649245956488470569),(1925,93997782959210404992327709),(1926,819740898182479925),(1928,139104932995303),(1930,9445872508401713160401),(1931,131956831748201),(1932,9445872513350387933409),(1934,1008872844031688745),(1935,36573843384974869593858077),(1936,1720435537103675423),(1937,166648580784930822),(1938,14499618258134516482092),(1940,1080963974248079414),(1941,8412417925680925843484),(1942,1035926878462746676),(1943,92367097618472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2141de883716f9 0x142414280e1053b 0x25ac4828ce51516 0x6f449b82bb0ad2) (w 0xfec2848d74850b 0x16146db817a85bf 0x25f427c8b3f006a 0x4a42cf82df1516)) (q (w 0xf3c142810d020e 0x1d2c4b38d550546 0xc642b483210dce 0x6f457986d50bce) (w 0x1d1c0f48961053e 0x91c2ff4285803e 0xf642c284470c7a 0x2f4402f897d167e))) (q (q (w 0xa722cfc0090ad2 0xa762b4859f0a12 0x108c0e48db718f9 0x3145048c930b0a) (w 0x4a402f829d109e 0xc84373874b17a2 0x1b542f383190ad2 0x7a44b0829f037a)) (q (w 0x316142801f0e8e 0x2f2c1518b8b07b1 0x15a419086e705a2 0xa7c0de85e70632) (w 0x7c3a381e912c2 0x256200fc0c5050a 0x1c427188a517ba 0xa607081330052)))) (q (q (q (w 0x2ddc53484cb0819 0x28443aa88611136 0xc243e487cd0fa2 0x2cec19d86150e06) (w 0xaec13686490c96 0x115a062c5cf06de 0x15d45bb84cd0822 0x1f244188a110faa)) (q (w 0x16ac16e8563060a 0x3cc06281fd0b36 0xd1c32086490052 0x1b3430a83350676) (w 0x6f459d826d0e06 0xaec2e7896b02a6 0x24dc3a3829f06de 0xc846d9895312ce))) (q (q (w 0x258c4aa83191aae 0x6c00f895f0a7e 0x4ca014c6d70dce 0xaa404f41e981c2) (w 0x377c346844d050b 0x229423985a500e2 0xa7600382ad0572 0xf2154cd390b61)) (q (w 0x109c2158561025e 0x9bc34281f90846 0x68c42e403d8c7e 0x7e623988a512b2) (w 0xf421381310ac1 0xa740fc863f0d0a 0xc8438b8ccf11ca 0xdbc15486410b7a))))) (q (q (q (q (w 0x1c0c3798a4715e6 0x7c4af802912c2 0xdbc1548beb0e96 0x257c3798a4715e6) (w 0x1c0c0148961003e 0x1acc2818d4c8053 0x25ac36c87470dfe 0x4e44ad40298052)) (q (w 0x25ac00f83211b8a 0xf3c66f8960807b 0x12c415c80690786 0x14bc0e0812b114a) (w 0x259c5f48d288263 0x157c5dd89ef08a6 0x1b342da852f0262 0x291c00f895f007a))) (q (q (w 0xa437e8af30de6 0x2f6c46088e48263 0x256c01e80290dfa 0xc20fcc4e30262) (w 0x2744099855f089a 0x7e2018c3ff00e2 0x291c01888a50572 0x2f6c09881230de6)) (q (w 0xc6427180290dfa 0x355c5f889608063 0x1c943eb8967157a 0x229460b82b90726) (w 0xc40cf81c1037a 0x291c4af813112b6 0x23941b686fb0de6 0x138c01486fd17b6)))) (q (q (q (w 0xc6579803d003e 0x355c11a820512c1 0x1c943ed89670f4e 0x305c15c80690726) (w 0x67c0e081bd114a 0x1bcc52385b512be 0x2f6c472836d0df6 0xf400f80290dfa)) (q (w 0x33bc4b0412395e6 0x21547188baa8263 0x68c09885eb12ce 0x25642da82b900d2) (w 0xb7c4ee413186da 0x28f20fcc00901c2 0x7e44628c170342 0x23941b680310246))) (q (q (w 0xa457986fd17b6 0x7c4af803d0d9a 0x329a018c95909c6 0xdd451e4123924e) (w 0x281c5148b7683f3 0x21423b426f8e06 0x2be419a8b4702f6 0x1bf415d8b3b0ac2)) (q (w 0xa400f895f15e6 0x6f432f8031007a 0x2cec579408581c2 0xf44af82bb0692) (w 0x21604288c5003e 0x291a14ec6e906bd 0x3542042c6f3010a 0x256c1b780fd175a)))))) (q (q (q (q (q (w 0xc6423c847f12a6 0x333c47280311a9e 0xa404289670bd6 0x36344ad42d18a2a) (w 0x4c415c89531182 0x33b42d283db114a 0x1c00f895f05a2 0xa42f58031007a)) (q (w 0x333c4728321126e 0xa604289670e96 0x25640348cdf15e5 0x257c2f58961175a) (w 0xc61908937003e 0x14144b586cd1c75 0x145400f895f0a06 0x7c092403d89c6))) (q (q (w 0x4960e08e22810b 0x2eaa098c2b91181 0x14541be8a6914d6 0x333c4728321126e) (w 0x259c3a58125114a 0x216579803d010a 0x256c35980310dfd 0x3bb409781cb092a)) (q (w 0xf409288a50572 0x1b644b58747148e 0x2a2a018c6f3010a 0x2be44cb82bd0e1e) (w 0x7c4cf812f0ac2 0x1b644b58747007a 0x267a018c031010a 0x394a01ec5031ab6)))) (q (q (q (w 0x114c4728c1706da 0x156c2ab81b7037a 0x24b40d088e4810b 0x138c2828bdb118a) (w 0xf44b58615010a 0x1bcc52385cf0576 0x259c018801f12be 0x213a01ec31912a6)) (q (w 0x4e44b54085820e 0x333c472801f1182 0xc42d288a50572 0xb4601e8321126e) (w 0x1e8c2588a0d166d 0x1a466f82350786 0x25842da8959040a 0x25ac36c8c9108f6))) (q (q (w 0x17ac6fb8d568727 0x32dc54181fd12c2 0x24dc15c8eb900d2 0x289c39f864112b2) (w 0xae4381839b0fae 0x256c3748393126e 0x68c15c836d05a2 0x24dc47288a515e6)) (q (w 0xf41908ccf0b4a 0xf6018801f12be 0x317a042c1110109 0x33c41e18961071a) (w 0xb4648280850962 0x1bcc523856715e5 0xe345d68a368727 0x256c4b08beb0b6e))))) (q (q (q (q (w 0x259c3a3896b05a2 0x257c01480310e96 0x24721c6c03d003e 0x54c1c68a771ade) (w 0xcd429f80bf037a 0x1d1c4b58af31676 0x291c15d801f12be 0xf43a589670de6)) (q (w 0x1d1c29f80bf0a0a 0x1af45a7440d807a 0x7f429285ab04de 0x4a471b80c511ca) (w 0x9b4320840d01e6 0x1be42e782bb06de 0x1b9c5238af30dfa 0x25ac168895b071a))) (q (q (w 0xf43a5874712ce 0x7c4af80290062 0x7e379896312aa 0xa627d84fd053d) (w 0x25740428c9712b5 0x12ec4ad4031803e 0x2572062c3cf007b 0x2292136c959007a)) (q (w 0x28645b287d7080a 0x1454708844d06da 0x9b408684af11ca 0xd45458959018a) (w 0x353c0b88da70052 0x24dc079801f12ba 0x1b5c37f80310642 0xa6373812b15e6)))) (q (q (q (w 0x11fc5e88429045d 0x257418c80290d7a 0x1c19086e7003e 0x2ccc01e40298062) (w 0xc600f895d12b2 0x9ba062c01f04d9 0x26cc27d896b0a3a 0x254c271895f079e)) (q (w 0x23140d4882a82e3 0x9bc1be896b1bb2 0x23940b884af0a2a 0x314089810d12a6) (w 0x3cc27180310916 0x179c4af86d70dce 0x25642f5896708c2 0xa600f895d0052))) (q (q (w 0x256401481cb0079 0xaa2014c01f12ba 0x190c1c9836f1642 0x2bcc3798a47040a) (w 0xf608688e48063 0x1f441028c610551 0x2cf20b8c5b11082 0x9b62e1836f040a)) (q (w 0x36c20c3c2bb030d 0xf628a851d007a 0x33c408e81171799 0xc242b28be084df) (w 0x1724102895f07c2 0x208c4b083bf0a92 0xdd40148b3309c6 0x23940738d4f12a6))))))) (q (q (q (q (q (q (w 0x3cc08680850226 0x6a4190893712b2 0x256c01e847f118a 0x2fac0c3429f992e) (w 0xfec1e08a5512ce 0x1b64472853b06ea 0x25842e4896b0a7e 0x61e4ac8321126e)) (q (w 0xfb45798335070d 0xc44b342a98e8a 0x2a2c76f895f0552 0xf544b081870a6a) (w 0x12446a680db109e 0x12d46d28ee70396 0x11fc01e829f1b62 0x6a419089370db2))) (q (q (w 0x325c4ad86e912d6 0x20f43864031918a 0x3794018403d8fa2 0xc64b58c9712b6) (w 0x2eec71c8e491515 0x11b454541878dee 0x74c2af429f88ce 0x1ba4297880d0ade)) (q (w 0xc400f895c8553 0x2e5c4ee855a8063 0xb4629881b31776 0x153a1c3c6f108a9) (w 0x47c4a9438d87aa 0x103616d859a8727 0x1cfc44d803d1129 0x1b0c26f8714807b)))) (q (q (q (w 0x19cc4ad43318662 0x10ae26089588853 0x10a4168845592ba 0x329c462899d11ca) (w 0x1b1c37a887b0fc2 0x289c18e42d1855a 0x1b845748a8a8917 0x12cc26c86c2899b)) (q (w 0x1b0a060c0bd0182 0x125c2698b81018e 0x1b8423f80c1092a 0xfa2063c5690dda) (w 0x18ac47b43e98dda 0xfa454584979dbe 0x1784767884f018e 0x175c2b4893712ce))) (q (q (w 0x24144ac8f2d0bba 0x134e61286e10b6a 0x335a26fcdd312cd 0x339442984951a9a) (w 0x11fc5cf84cd09ea 0x31a2b3c6ed0dc2 0x21425a456f8012 0x167e376884f07aa)) (q (w 0x29da2b3c56708a9 0x2c5c27184950692 0x184c370847f0e3e 0x15b451a87030d8e) (w 0x1b1c26981cd0cbe 0x16c632f856d146a 0x11cc2dbc4c112b9 0x284c1198069114a))))) (q (q (q (q (w 0x34cc10281d7159a 0x52c1e189530b0a 0x1b8426984b1149a 0x16c449b856712c2) (w 0x17864ac83bf010a 0x17842ffc52b08a9 0x263c25845e19dbe 0x161469980b7087e)) (q (w 0x16c46d28ba70d62 0x11fc2f083ff010a 0xee41df85670dc2 0x161411d8688816f) (w 0x1b1c12a45b18dc2 0x138c2d88613146a 0x10f442780db092a 0x15b42698ba719ce))) (q (q (w 0x2dc23f865f0dc2 0xefc04284b10296 0x19fc16888a48b63 0x28d42c0823f059a) (w 0x16da168c65f0ada 0xd2470e45e18746 0x30a46ef8a77114a 0x16c11d86870e9e)) (q (w 0x19dc32086f300de 0x25ac6d585150962 0x1f842c2845909a6 0x1bd428a887b0296) (w 0x17844b586c71b56 0x134c4828a9b06de 0x21411389590dc2 0x18f676f80b7077e)))) (q (q (q (w 0xb42339c52b0b6d 0x19cc22c8a7900de 0x134c4828edf0c7a 0x2dc1df808512b2) (w 0xb4629785b6816f 0x2de4ac80b70b62 0xf02142c44f0509 0x125420d85b18dc2)) (q (w 0x3714042463d8926 0x358c26084b112ba 0x19ce708843d12b2 0x3b9a346c6f11a31) (w 0xa7c26f46738ce6 0x12f44ae44df89ea 0x137e269895b09be 0x2a2a361c6ed06bd))) (q (q (w 0x257423f84f5173e 0x256425f84c112b6 0x305c55946d9883a 0x147454846f98d8e) (w 0xdf45f586768df7 0x29342b9895311ca 0x10f44ac84bf12b6 0x384427a8a8b053e)) (q (w 0x137c339896b083a 0xa7e215895d0db2 0x257414f801f12d1 0xdd4520854889bf) (w 0x4344d246738a3a 0x325c26f46d98dd2 0x1c5621e829c8e1b 0x19cc561839311c9)))))) (q (q (q (q (q (w 0x231460b80f30352 0xc427184fd1b62 0x107438a8a8b08a6 0x25a426f870d12b6) (w 0x1fca1c9ce11053e 0x386226fc3ff0a56 0x19ce3218abd144e 0x1bd448a86931b8d)) (q (w 0xf0c1b7867310de 0x21434684b112a6 0x16fc240852b0c86 0xe4c6a684751ac6) (w 0x197c24083fb07fe 0x2d1c60b447592d2 0x16c424a470d866a 0x1b1c3d4471d8926))) (q (q (w 0x1d766508a9a8e4b 0x1ea61a484ed0e49 0x35923dfca391529 0x1a2c46285b5055a) (w 0x38a414f850b0d0a 0x1d043a187010c82 0x18a4018896906ea 0x6dc0c3429f92d6)) (q (w 0x25ac01889691ac6 0x208e1e185928fc7 0x2daa336c3f70cd9 0x17941f448379b72) (w 0x214e0368efa87d3 0xc442ec42b12d1 0x18bc41b48c18e2e 0x61c4728a8b033e)))) (q (q (q (w 0x235c3f18e390dee 0x25642e888c112ba 0x25a46118d6312be 0x61e32f87170062) (w 0x156a3f1c2770115 0x361a41bc55f0726 0x1be446248c187aa 0x12544b58505120b)) (q (w 0x249e42780db1b32 0x1c92496c0e717fd 0x4f44b584e3182e 0x3344728d99092a) (w 0x24b4427892701b6 0x11fc25986a50d6a 0x249e526895309a6 0x23944b583631209))) (q (q (w 0x2140868dc5005e 0x134c5268953124e 0x30e07380c2924f 0x36aa4adc37d1b55) (w 0x36644b5897d86ea 0x1404061884f01b6 0x14ac2988a8b11ca 0x11fc49385150a5e)) (q (w 0x308c008492789a6 0x14bc4b084cd12a6 0x23045ec89370a9e 0x4440378057186e) (w 0x46269847f124e 0x49c0178b3310b9 0x2bb443744cd810a 0x10ac008895c90bb))))) (q (q (q (q (w 0x369c2688edc924f 0x213c06d81cb1666 0x24b425a8da500ae 0x25a436b86e91b62) (w 0x25a2493c47f124e 0xbc4ae8b330022 0x249c0428127099a 0x229423186fa8023)) (q (w 0x363c2248127947e 0x44c4a9811107b6 0xe4c27180290e2e 0x694018847f1a9e) (w 0x434472801f12ba 0x214073896912b2 0x144c22681268053 0xa425784d10a76))) (q (q (w 0x138c1c981a512b2 0x353c38b8da712ba 0xc436b86e9003e 0x214073847f12d2) (w 0x44c4a9810d11ca 0x1c7c6f9895e8053 0x1f4386809d1886 0x25740e083230a0a)) (q (w 0x21c450886f30982 0x254c48286c70dea 0x614267813a824f 0x1e1c3af808d0316) (w 0xac454483470f66 0x54c09388a50346 0x1a6c16d82dd120a 0x21ec3e8878f060a)))) (q (q (q (w 0x25541b68c4b0dea 0x1b1c4a9801b12c6 0x434472802909a6 0x23607980850226) (w 0x2344b58dc50b6d 0xa64ac8029010a 0x308c24885ff1dbd 0x1b14363896b1dce)) (q (w 0x17cc05b408588fe 0x164c1028beb126e 0x258434984d30b2e 0x16da046cc230ace) (w 0x25ac4ac8c231c52 0x24544b340b78d8e 0x20fc4378897016e 0x254c1e1808d157a))) (q (q (w 0x1c3c0428a4d0962 0x11fc77384911dbe 0x1b1c4b586c50052 0x216611856712c2) (w 0x20fc44b88771229 0xb4425883c30b26 0x2364b0896717d6 0x256405b85030b6d)) (q (w 0x23435786c712d6 0x11fc6d286f112a6 0x308c2b38959010a 0x21601484d30d26) (w 0x367c14f8cfb0715 0x257446b8dc50a06 0x25ac38086dd0856 0x21bc5138a050e82)))))))) (q (q (q (q (q (q (q (w 0x254c1be865f010a 0x14345d18186811b 0x14c422a40b78dba 0x1bd428a808d11ca) (w 0x2162093c4d3010a 0x2a241ca81a7055a 0x1f84481834912ba 0x35f209dc6f510f6)) (q (w 0x16c09d88c514ee 0x4f40db85128277 0x4cc6d384951bd2 0x1ad435280db019a) (w 0x67c0d78e34830b 0x39c6a6813309c6 0x1c0c09d8185109e 0x4ee1b786a50e2e))) (q (q (w 0x6164ac8d990b6d 0x213c67385e1030d 0x25640c280e701b6 0x2c49b813b12d6) (w 0x134c04289530022 0x1bb44b084b10786 0xa423f81270966 0x140c68781868017)) (q (w 0x4ee4ae865f11ae 0x2a620c2c0e3156d 0x2acc4b5833511ae 0x25740c288c5120a) (w 0x2c472808d0a3a 0x49c25986a50d5e 0x4423f89530dea 0x197c04284d30052)))) (q (q (q (w 0x1c3c215813a8017 0x23623f80b71516 0x2de28a84d312f9 0x49e4628a771525) (w 0x4405b88e50f52 0x3694046896b09a6 0x2934014847f0de2 0x305c6e540b78016)) (q (w 0x29840c288e5118a 0x2344b580b712ba 0x11fc00586f11b4a 0x21426980290022) (w 0x305c0d0875c8017 0x440c288c5120a 0x259c04284d30052 0x14746d5408d8016))) (q (q (w 0x134c1ba808d12ba 0x14c40db8836811b 0x239409387a912ba 0xa4008874d011a) (w 0x1c5c00584d30de6 0x106c23a898e811b 0x6dc376855912c2 0x11fc2b98a610a62)) (q (w 0x2de6cf85030dba 0x289c3398ca51cb1 0x23944b083751aee 0x366406d80b70b3e) (w 0x25ac215895d1b8a 0x2140058967011a 0x134c379802908fe 0x49c66484948017))))) (q (q (q (q (w 0x36944ae832f14ee 0x1b5c3748db1003e 0xa400589690062 0xeaa005c47f0022) (w 0xa746eb8db1017a 0x7e0a28c3e8023 0x2d12014c28d0f65 0x13f4727408589fa)) (q (w 0x2de3638aee811b 0x11fc6a780110395 0x2f60df85588023 0x49e5058363010d) (w 0x22a09dc36f0809 0x22e05580af0376 0x61e4188a110e31 0x6f400480e105bd))) (q (q (w 0x39645408c5e8317 0x385c20a87d2853f 0x1cfc38f87210a46 0x289c4468c6514ba) (w 0xb4638187bb0f8a 0x35ac19480b505e9 0xdbc16a87cd0f82 0xbd607b89b885bf)) (q (w 0xa5a197c8391391 0x37c17e42978912 0xe4e3718d2481bf 0x2c6a215c78b102d) (w 0xd6417e4455890a 0x1cda1acc6e303e6 0x1bbc10044758a1a 0x12262928aa68403)))) (q (q (q (w 0x12be45781a311e1 0x26da266cedf0b05 0x134e693894f121a 0x324a266c6e10999) (w 0x15a476f84cd0c72 0xe9c43345138bce 0x21443d78245074a 0x199420a82610ca2)) (q (w 0x27dc21c84cb050e 0xe5437a8ae71a06 0x21c444687410e7e 0x2a743e28a270fb2) (w 0x1c0c36387170f76 0x132c55243a58686 0x1cfc14386630872 0x21ec3f083950e82))) (q (q (w 0x1c5c4fb886f144e 0x2b9c3818d03082a 0x21c450886c70686 0x36c07383fc874f) (w 0x13d42808b048acf 0x165e15c8ca68b27 0x2bd22cfc1b702c1 0x16de34d86911bf6)) (q (w 0xdf437a8d3f0611 0x105439345e18d8e 0x1b1c392871f0bc6 0x1c0c39084cb0e06) (w 0x21c4508887b0fc2 0x1b1c37a886f144e 0x178e33b8dab0872 0xc1a2ffc6e11a81)))))) (q (q (q (q (q (w 0x1c7a144c3050512 0x18e61a3839504c2 0x194627a85011279 0xdbc1a48b4b0729) (w 0x199616a8b1c8cc7 0x85a2bcc5030af1 0x44c49142179606 0xe1e29883868d8b)) (q (w 0x7a36cc5350db1 0x6e4763401f85d2 0x1c663a38d608e1b 0x7d2393c7471d6d) (w 0x1b3c69d41f58dc6 0x126637884988ebb 0x362a3c3c747133d 0x11fc2fb478b890e))) (q (q (w 0x1ea63788ca28bef 0x11d2042c4810109 0x357420744758dba 0xe8600283a0881f) (w 0x313a3d7c6d5125d 0x1b3c57847b38c06 0x20de1e78ba4902f 0x1f9a137c6ed04dd)) (q (w 0x10fc38a47e78b82 0x213e3028cae8e2b 0x2cd2021c2d50085 0x170468948518362) (w 0x126211804890b3 0x30ca433c6cf1329 0x1b8c24748a58b7a 0x10663688418891f)))) (q (q (q (w 0x77208dc11b0ea5 0x1b3440a41dd8dc2 0x48e1a481228ea7 0x3a1a2a6cda50a99) (w 0x3bc63648158072 0x235e6bf8972918b 0x23964b885c512f1 0x22d45be827102f5)) (q (w 0x72413c8b7c84e3 0x22d65058b7c8393 0x114231fcacf0c7d 0x171446a490588ce) (w 0x34215490d919a 0x26e42ee8950922b 0x2dc1328b0a9247 0x21ec3e286c7069a))) (q (q (w 0x2c5a493c8711422 0x1b1c60e835109e2 0x1eb440d83f50e06 0xeb4439882886a3) (w 0x132c39044f18756 0x44442247058e0a 0x140473b47ad820e 0x1d2469b481b89ea)) (q (w 0x1564233874c90e7 0x3746e4492f95f2 0x24de2f88dda81bb 0x166a4a9c1a71b81) (w 0xb6c34d83010c72 0xdc45dc430185ba 0x14bc2ac43718a62 0x135c6ec495588d2))))) (q (q (q (q (w 0x142c57c855b1486 0x26fc07b89eb0e8e 0x1e1c0b6872689af 0x59c52184671e2a) (w 0x1d1c15e84d70aa6 0x59e4df80f713d6 0x30bc39383ed0781 0x59c2b080ed02da)) (q (w 0x3dc4f5850b0e8e 0x39445224167937e 0x1c64359865f0272 0x1d1c0b384950f0e) (w 0x26fc07b89eb0dba 0x292c69e41678a16 0x37940b344d786ea 0xc14180830882cf))) (q (q (w 0xc0617f80c906de 0xc2244c3750911 0x14b41e54031863e 0x37e469689e28797) (w 0x27f45fb826d13da 0x107c236846f0836 0x156c57c851513f2 0x2403b426d85aa)) (q (w 0x159c0cb81330292 0x110c2348d810132 0x9b42a5841d13f2 0x24d40db836f0796) (w 0x2dcc19083191306 0x52618f896b1122 0x10f45fb829d065d 0x27e446e846708d2)))) (q (q (q (w 0x152c20e84f50a0a 0x237423f832e84db 0x106c5fb83630922 0x1dca197c46d08de) (w 0x38c60588dd1122 0x120429584951392 0x1b5c2ad8af913f2 0x260c18f896b05aa)) (q (w 0x272220fc8fd0632 0x23746d888bb1c56 0x6f409581c10aa6 0x23f4136832f083e) (w 0x2dcc18c89830dae 0x157a136c31f12d6 0xfaa197c55b083a 0x19cc3eb441f8e0e))) (q (q (w 0xf0c56b83c08887 0x1904254807d084a 0x1d0c34c817b1176 0xd8c0de85051756) (w 0x22443eb889b01c6 0x1da471f87d1066a 0x25ac15d89a7186a 0x1b5c6ab831f13fa)) (q (w 0xc2c4f6836f16e6 0x2dcc11388fd1816 0x152e1b7851505fe 0xd8a34cc5d50f31) (w 0xcd444880e3162a 0xaec6fc47078a02 0x17bc4f68d5713fa 0x1da616a836f16e6))))))) (q (q (q (q (q (q (w 0x4a405f81490ac1 0x278c1dc891106c6 0xc7c4b587070ed2 0x14cc4fc86d70a02) (w 0x14fc2a581b70a5a 0x27e423389fc8293 0x156c2cc85010c86 0x6dc41f83cb0abe)) (q (w 0xc2c40c88fd0f9a 0x27b410285c9078a 0x2fc3b489e31b9a 0x2dcc113853f1122) (w 0x25ac36b836f0292 0x17bc4f6430b863e 0x11042c285a913c6 0x1bf44fc81c9087a))) (q (q (w 0x1acc35e84810e96 0x9c42ac855b0836 0x38c2828363092a 0xc7c4b5830b037a) (w 0xdbc0a48b73044e 0x190430541498dae 0x10f44fc430b8b56 0x15cc36c83711772)) (q (w 0x5244c1454b836e 0x16664e489b90632 0x4bc2b0454b8a96 0x4ac6d247078396) (w 0x14044fc8b9f0552 0x11fc136870709ea 0x9b62cc86e90a96 0x72c4e481491371)))) (q (q (q (w 0x2fc4c180e30a0a 0x52629f826d0632 0x17da0b8c64302e1 0x27fc60c826d877e) (w 0x2af440242a98292 0x152e43d886f0fa2 0x13860a084f909c1 0x101637a8ab10809)) (q (w 0xa8a27cc4c11371 0xae465b43d987b2 0x1c1e25d89b88b33 0x27fc3b4c4bf1371) (w 0x1c403688128f33 0x4440838812900b 0x31241c2870c926b 0x1d9448889f9028a))) (q (q (w 0x201438d81610906 0x6dc099831108e6 0x12fc70089c8870b 0x1e9c64289ed1372) (w 0x1f6c1b7895292b3 0x1944fe82bb12b2 0x27fc07481b70266 0x1cc418d8951063e)) (q (w 0x257e3b489c892bb 0x27fc4ae88dd18de 0x7cc17e495d863e 0x14cc3a6855e92c3) (w 0x1d940a38edf08d2 0x201438d848318e6 0x6dc099895d1176 0x359a0a3c0e9063e))))) (q (q (q (q (w 0x4cc40283850a0a 0x49a1c2c0e9036e 0x5ec46286c112c2 0xd8c282891d005e) (w 0xe544a9833511ba 0x22ec15c89590fb6 0x4cc1b78065070a 0x3a418d89510e62)) (q (w 0x6dc18f89ff0dca 0x43425f89c8824f 0xc7c4ff89b9024e 0x4343cc89c8824f) (w 0x49e18f8127028e 0x51e24084f51475 0x27fc2808ac912bd 0x5243cc43858292))) (q (q (w 0x1a4c75544f593ae 0x81470686f50d2a 0xc241548dfa8ecb 0xf0c25880f3126a) (w 0x8140a489ff0eca 0x11fc5cf852f13da 0x23f41b684f51392 0xc6c09389511246)) (q (w 0x5244ff80e90e62 0x275c0a3838513f2 0xaa625d89c8824f 0xc7c4ff84f9024d) (w 0xcd40cf886a824f 0x16e42b28c88870b 0xeec24944f58d92 0xb1616582c489f3)))) (q (q (q (w 0x107a165c6d5126d 0x1d446e6441f8d56 0x31600580c48e63 0x1ef23ccc6e11a55) (w 0x14bc6c647bd80fe 0x2c2144805879e 0x1c92005c0c512d2 0x38475740c589c6)) (q (w 0x231606789b28853 0x2f52491c6ad16cd 0x332c184493784f6 0xdbc10285c71c1a) (w 0x2f24acc87b0fa2 0x68c55a40bd8a0a 0x1cc0f4495d86da 0x7a6086826f0646))) (q (q (w 0x271a224c44918b1 0x104459c495f964a 0x8142db803c8823 0x2d420045b786de) (w 0x307c3d38305003a 0x1f5c3ec87db141a 0xb541b785cf0576 0x15ec230806a92c3)) (q (w 0x8c411b89e70406 0xb7c3aa883510c2 0x26244b0839b15ba 0x1dd40ef86d10b9e) (w 0xb546fc8b910ec2 0x2db44e0836f0576 0xc1405a840a8af7 0x2afc44d87d10f8a)))))) (q (q (q (q (q (w 0x1ac0aa86490f06 0x2e443ba83370802 0x2db41b782d51bf2 0xaec1188203046e) (w 0xeda035c1df0b9e 0x400e832914a2 0xb7c3aa886100d6 0x1b442e78989034a)) (q (w 0x37e45c8876103be 0x27041b782bb05aa 0x1e0a035c57b16da 0x1f5c3248a27157e) (w 0x336c035839b154e 0xcdc5c8857b0c2e 0x270416a8b6d1bf2 0x1ae1b782bb1312))) (q (q (w 0x8de2b485e50725 0xc8a16fc7491589 0x2ba194c13300ea 0x2dc214dc4690536) (w 0x1b5c666439389fa 0x1e046718cac876f 0x1006502873f0872 0x10aa2bdc0f71351)) (q (w 0x2ecc5cd45cf9182 0x371406d842a8c2f 0x13e23bac47f1b32 0x44446049618a02) (w 0x103616e840c92c7 0x2b924b3c31f0015 0x25ae36789698e06 0xa52270c52d09c1)))) (q (q (q (w 0xa2c32782090506 0x31fc14a428386f6 0xdec145864f0412 0x48408c842a8517) (w 0x4860e680b68233 0x1e020e6c6cb069e 0x266400542958eba 0x99613282ee8ebb)) (q (w 0x26ea4cac0f7137d 0x3dc4de499781ee 0x936274824c9333 0x231c555808d0999) (w 0x1f8406784ed130e 0x224c16882ef10ce 0x96c0eb88e71136 0x34cc2c28c9f1bda))) (q (q (w 0x1cc433a86530f3e 0x25d411786410686 0x3242f385690daa 0xc8449c8dcd12f6) (w 0x260c00586cf12e6 0x724138858485a3 0x2fc0de850501c6 0x1b54168853f0e96)) (q (w 0xc846e685e70ad2 0xb441768af285a3 0xf545e888c085a3 0x3b7c639851289d3) (w 0x242441480c713e2 0xc8423f84e9106e 0x1e7e37385690bce 0x15a43cf8b6316a9))))) (q (q (q (q (w 0x287c681479f8bce 0x1e7c168486799ba 0x1e7c2ae897285a3 0x3734168874712ea) (w 0x196c1238d3285a3 0x1e7e02f819a8abb 0x25ee5848b911961 0x2cba14bc297002d)) (q (w 0xc64168499f8e06 0x27463a386f685a3 0x340a1dec3bd0019 0x5244eb49dd8d36) (w 0x352409c89829413 0x25dc190893912fe 0x36944f84a1385a2 0x33c08686d91b5a))) (q (q (w 0x6a46438aa911ce 0x11fc3738ebb12ea 0x260c6f28f0d118e 0xb444bb89391a92) (w 0x2aa422a88c493e3 0x25d430c81a905a6 0x23046d2859d0eea 0x231c23f82bb096a)) (q (w 0x35244c18de51e1a 0x25d222ac97712fe 0x4343ba88e70082 0x3c344f884550222) (w 0x260c50989731bca 0x1b9c36b8af31a92 0x24e44bf82d112ee 0x11bc2b044558642)))) (q (q (q (w 0x186628587348b3b 0x11fc66680db09e1 0x115618c8454918b 0xbca4f8c3470f69) (w 0xdd474c49dd93ba 0x28766a488d29427 0x28d60ef8a9d170d 0x1d4e51a84e30ea5)) (q (w 0x25022e7c1190b9d 0x272251bc93f0976 0x284453d4a399a92 0x290630a86cd1062) (w 0x331a52ac31912e9 0x1d2c5224a7786ea 0x17ac3738a5514f3 0x2a0625d8a7b88aa))) (q (q (w 0x36944d980e71189 0x239c08686d91182 0x2a044b9847f193e 0x242453d82d10dce) (w 0xb464b889670dae 0x11541688f111305 0x11565f28d4c85a3 0x231632983cf0b59)) (q (w 0x37a168c31905a1 0x77c35140df85c6 0xb540cc46a385aa 0x1af45e583ac9213) (w 0x2a0603683ac94f7 0x26ca545c1330852 0x1b5c69a4a91973e 0x115622a8ccc9527))))))))) (q (q (q (q (q (q (q (q (w 0x13e60068be509f1 0xe5454cc28101fd 0x7f4513830a9537 0x1c0c5738aeb1102) (w 0xa565bd82948617 0x55a185c4e30615 0x7f425c4aa986de 0x12e66b58b1901e6)) (q (w 0xc22558c1110855 0xbfc0648305081a 0x192c3248aac881b 0x1d0c1bb86970e12) (w 0x289c17f80c914ce 0x2ab63ec88310fae 0x259a55ac36f05a1 0x37344e54ab78686))) (q (q (w 0xaec3a88ab71676 0xb4419089430cbe 0xb5411c4ac58e2e 0xabc6fc86228473) (w 0x1f4c552884b0482 0x1cfc26584150872 0x2b9c38f824194d2 0x1b3c11c888d1136)) (q (w 0x163c18f800b05aa 0x273c55a82ff0192 0x1c0c16883211286 0x4ca425cab7158a) (w 0x2d7c6ec801b14f6 0x3cc47880e30a22 0x2c644d388d10b36 0xd0419b833f1ad6)))) (q (q (q (w 0x1b9c4a5831f0016 0xb444e782ff0192 0x37944684a7b866a 0xc7c0058341156f) (w 0x179c09c4ac59376 0x29ec4d38884959b 0xc7c005834105a2 0x2a2c02f8bd094f7)) (q (w 0x9e401a8089075a 0x1f5c1cd819f02f6 0x36542118a7b141a 0x376424986b90d7a) (w 0x2344071851101ba 0x2b3418f800b0682 0xb444a182ff0dce 0xaec56283350da6))) (q (q (w 0x2264a18f1113a6 0x99c3c087830f29 0x1a5c384864b0c92 0xddc3a087430d22) (w 0x259a133c2ff0192 0x1e5607982799ad6 0xef411586351a59 0x1e541e789a519e2)) (q (w 0x1b9c18f800b0972 0x1d0a1dec5e705a2 0x128c25cc1fd1c66 0xc7c0058c351632) (w 0x179c2b482d10dce 0x145425c8b188c6b 0x26ec18f83bd0016 0x1b9c2b485e70c6a))))) (q (q (q (q (w 0xe543eb8a27141a 0x22478889d30576 0x259a1dec2d11286 0x2a741de89cb1e12) (w 0xb4404483950fb2 0x250c78889d30576 0x14190884b1412 0x4bc3c34089956a)) (q (w 0x140c78a8560877b 0x373478883bd877a 0x90468144b98e8e 0x223444d8ae713ee) (w 0xbfc06487030472 0x906367834305aa 0x213c55284cf0ee1 0x163c12044cf8872))) (q (q (w 0x12e450482d10c6b 0x29e23b8cab50112 0x1b9c3b8894d0bd6 0x33c23b8c3210112) (w 0x1dc44b347959562 0x192410181c48ee3 0x2a74534860b1632 0x226c05a8603141a)) (q (w 0x219c3eb87d9111a 0xaec5988239186a 0xb5438182ff0192 0x80e1a181570d9e) (w 0x161405f81bd04e1 0x1b542b485e71b9a 0x31a430984e3128a 0xd0c3818d030e42)))) (q (q (q (w 0x282418f800b0d9e 0xbc46718dce84e3 0x1f145138d6b1632 0x9c444688810fa2) (w 0x1b3c0ab80cf0406 0xc7c00582d50686 0xbfc064858f0e06 0x12e4504877105a2)) (q (w 0x2261908ab50112 0x353c06d89630751 0x9c623f81cb1526 0x12e63ca810719e1) (w 0x31c23b8c4d104e1 0x1c1c4e44795821a 0x212e0798da48e0f 0x20dc76f80c10751))) (q (q (w 0x2a4c0e58ec509d2 0xb4417f86e708fe 0x179c2b486d50642 0x219e2408d1a8183) (w 0x18540c381d11481 0x1b3c4b341879422 0x214e0da885283a3 0x1d424fbc36f0481)) (q (w 0x1b9c2c28a450cea 0x179c2b486d50a7e 0x1eea520c0891a62 0xb541a182f10916) (w 0x22416881f30016 0xc7c0fb41f383ae 0x1c5c1908a4103e6 0x7cc0038e6683e7)))))) (q (q (q (q (q (w 0x1b9c2b485e71a62 0x22419082d105fe 0x74604481d11336 0x1f1458581d71481) (w 0x1c5c4d4815510ca 0x26f4698864105a2 0x2c36783430112 0x25044e282bb063e)) (q (w 0x27da0aac32103a2 0x1c5c168858f0cbe 0x250418f800b02aa 0x18d20aac32103a2) (w 0x197c19089410e2e 0x74655a896705a2 0x7444e28d4912cd 0x7460aa83211282))) (q (q (w 0x2a0f9c0e31185 0x35242fd448b81d2 0x7440aa80890642 0x340a31ac31f0016) (w 0x2a6a4cdc6cd161a 0x90444d89490fc2 0xbfc064831d0a8a 0xb442c783430e2e)) (q (w 0x7440aa80890642 0x5564b38ab50c6a 0x2c6a4873111e5 0xc8447c88e3063e) (w 0x74604487170a7e 0x80c18ec6151289 0x1d441b7896b1b9a 0x22429f84b90a2a)))) (q (q (q (w 0x1c5c1688321000a 0x287231ac1550686 0x230c01c80371926 0xc8403884290266) (w 0xde04481a9033e 0x4cc017802d1925 0x116c6a480e11162 0x43431a80371146)) (q (w 0x6ac0cf81550642 0xb618f800b0112 0xdbc18f82410015 0x163c0e8802d129a) (w 0xb638b832105a2 0x2c01bc71713ed 0xc844a682d10b1e 0x80c18e8b2c8073))) (q (q (w 0x1d441b787031b9a 0x2c01c83430d9e 0xb44190853f063e 0xb601680890e2e) (w 0xb40448c9f0015 0x16b40798256805b 0xc7c0164039896a 0x5d435f830a805b)) (q (w 0xfe40c780d7187e 0x2046788853015a 0x434582842908e2 0x228c46188c50db2) (w 0x151412081fd11c6 0x1c5c00286e70b1e 0x1b342f5865f02aa 0x6940cf87f105aa))))) (q (q (q (q (w 0xe5415683970356 0xc7c00583430112 0xb44190802d156a 0x102414684ce82eb) (w 0x2c14502873f193a 0x231436c8a27153a 0x252447187d70fb2 0x1514120817503fa)) (q (w 0xb541a187030082 0x3242c7831f0016 0x1c5c168832105fe 0x17ac32f81550112) (w 0x13320bac02d156a 0x34c46e686d90cea 0x251447188c50ad2 0x327c2a2824103fa))) (q (q (w 0xc842c7831f0016 0x554044871705a2 0xb455a85eb0cbe 0x3984479402d82ea) (w 0xc140fe80f3173a 0x289c39f869b0606 0x219442d819f0fa2 0xbfc2ed820d15a6)) (q (w 0xaec483844706de 0x55632082d10112 0x2a9c28c826f1351 0xa8c7308007033e) (w 0x23b42b485e717a2 0xaec4838155135a 0xc8400282ff0dce 0x190404482d106de)))) (q (q (q (w 0x25020aac4470896 0x179c5e884bb0962 0x5544a2893f0ad2 0xb4419082ff0dce) (w 0x556223844b0112 0x2ac04582731691 0x2712045c2ad17d2 0x67c55385190f2a)) (q (w 0x22c48388f91cc2 0x2f441518055000e 0x277c2b485e7173a 0x11040aa89fd129a) (w 0x1904329844f088e 0xb419082ff0dce 0xfdc04482d106de 0x3cc23f8da48117))) (q (q (w 0x147456e87d71432 0x26f41e7879511e6 0x3c444ef82bb0272 0x22c69889e3128a) (w 0xb416883210dce 0x1434138408b8112 0x278c3f48139137a 0x22c01680050642)) (q (w 0x1ca4213877682ab 0x30476f84cd08fe 0x15a400280890a7e 0x1572060cdcd0bce) (w 0x22c06041759e22 0xc7c28940c182aa 0x3041ec80070026 0xc8416882ff0dce))))))) (q (q (q (q (q (q (w 0x5542f385690116 0x1b5418f81748117 0x2692060c5e70ad2 0x1f5c50c80f30ee2) (w 0x1b64479851d15ba 0x22416880050dce 0x3c444ef82bb0116 0xc844a2802d13c6)) (q (w 0x55409c89bc82ab 0x556016832113c6 0x120412882eb051d 0xbfc788870f0cb6) (w 0xc7c38383ff05a2 0x3c0448d31005a 0x5542b485e707b2 0xbfc190808b07fe))) (q (q (w 0x9c2007c6e705a2 0xffc00280c10e52 0xc840448d310116 0x3060aa800f1b9a) (w 0x34b401d80c7167d 0x3043a886750b0a 0x3c2428dcd09d2 0x1b542b485e71a62)) (q (w 0xbfc373808b02aa 0x22429f832105a2 0x10a41db400f800a 0x35ac20580f3019e) (w 0x22ec3e887c50376 0x241c62982b91136 0x27e424286d911fa 0x23742b686410ca6)))) (q (q (q (w 0xb5455a86d104a6 0x49c00581df05a2 0x2241908951001e 0x35c0a1408b805a) (w 0x23046d2881313f2 0x1f1c01c40c1926a 0x11541d883cf163e 0x158c06080e1171a)) (q (w 0x8bc35486bf0d7a 0x26e42b686e70116 0x1b4412988dd0bd6 0x77c16882d5156a) (w 0x254400781270016 0xe601680890642 0x15b436b847f08a9 0x2ad4368825311ba))) (q (q (w 0x3c0ef82d105aa 0xb4044832112a2 0x2374071803907ee 0xb5455a86d104a6) (w 0x2544093800b03be 0xb44190802d001e 0x26e404482a90112 0xb43834039805a)) (q (w 0x2ab456e408b8112 0x4341b788fd19a2 0x2e3422a83b11b4a 0x15b437386d708fe) (w 0xaec36889b90baa 0x27f40cc88dd01c6 0x49c00582d50072 0xc84016800f12a2))))) (q (q (q (q (w 0xb6045808905a2 0xe6c56e81a91179 0xab40558ef08073 0xdbc50c87d70072) (w 0x3cc28a843f089a 0xf3c3ca8da5053a 0xd427d89c3005e 0x9c46d68dd9199a)) (q (w 0x224373847f171a 0x15b41688321000a 0xb478886d3001e 0x15dc22e856a8073) (w 0x1e0c34886970ce2 0x218455f8a6706ee 0x192c3248a271062 0x1f5c3ec87dd0c0a))) (q (q (w 0xbfc064839b154e 0x10aa045c36f0576 0x11fc07380db12c6 0xe60168f110072) (w 0x25044e2806b12cd 0xb478880390272 0x15b416883210112 0x34203400f801e)) (q (w 0xe65d78950805b 0x1ae360848d1571 0x2452044c349119d 0x1672060c0170026) (w 0x27bc06040c7837e 0x31e0df80c7177a 0x3072016c0130059 0xcdc70440d78c92)))) (q (q (q (w 0x13ec28680c081c3 0x382413f8e728287 0xa5a0aac58f03fa 0x370c6b5417585d2) (w 0x22344cd418f8e06 0xbc43e087c5106a 0x2aa20ccc3430d9e 0x361438f41d18686)) (q (w 0x31a2101c6cf069a 0x56c179422f9452 0x1b3c16a8b2915ce 0x141406e42418692) (w 0x9461b787b681bb 0x314c44d87d104f1 0x44c086893911c6 0x1d1c4a689430c86))) (q (q (w 0x3c4a389510e8a 0x2a5c461425781e6 0x10f45824271990e 0x12b437b855f065e) (w 0x95e38b82570256 0x238c12b82711285 0x12ac08680310252 0x210470d40318e2e)) (q (w 0x353c3ff41299136 0x9c676f849084af 0xdf451142798b26 0x2b8c1f48e90851f) (w 0xa8e0768cd2852f 0x1564154c8671cbd 0xd8c28280e30772 0x68c0d088a31186)))))) (q (q (q (q (q (w 0xb463708943033e 0xba62748b950929 0x16d474885690dc2 0x28ec00586cb0dea) (w 0xba2175c6ed08fe 0x2e7c2b486e10b26 0x16d45718e910dda 0x366469042e988fe)) (q (w 0x23042598b950a2a 0x1f44513830501e6 0x2c43d886f05aa 0x238c51d82eb06fa) (w 0x1bb45cf8a610b26 0x230a175c47f05fe 0x2e2447181bd0df2 0x125435283eb14c2))) (q (q (w 0x11fc6cc89511476 0xe4392430b8a5e 0xba418584e30a0a 0x11fc6cc895105fe) (w 0xfac28a8c3c8617 0x28ec24a88e30016 0xc2c1ed85930ae6 0x11fc5ca8d9912a2)) (q (w 0x107a18ec2ff05d2 0x12541be86a517ae 0xbfc174830b0b26 0x684561430b88fe) (w 0xe46d288c301e6 0x351427185930a0a 0x11fc185894f0dd2 0x2ca2185c8e30e2e)))) (q (q (q (w 0x38c461831f8342 0x238c4a4830b05ee 0xede637800a8617 0xd0c077c0ef0015) (w 0x251a1ecc7170072 0x25343a68643001e 0x2c142838e4887d7 0x14bc67644079776)) (q (w 0xb7e23682de884f 0x1b843148edf11ed 0x18041dc8944887b 0x1cf4271824d1526) (w 0x24ec446889b15ce 0xda4381800f128e 0x47c6d885151cfa 0x327c4718ae11272))) (q (q (w 0x369c06786cf0686 0x2d4a126c6d708fe 0x1f1417982d30446 0x145473e8365049a) (w 0x24e408f8d2f1b62 0x1ba41fb800f15c2 0x327c47186cf0686 0x11fc6d380cf12a2)) (q (w 0x6a40f9424d8dae 0x1b5c23f8da7049a 0x1b3c3b341f392ce 0x7ce0f98a36849b) (w 0x2c1429a8c9f11c5 0x2e546d081111b4a 0x250437482f708fe 0xbde4a881f30bf6))))) (q (q (q (q (w 0x43443e8a8b0a99 0x6ac47188c31146 0x24040cf81a50352 0x3aba220c6e9001e) (w 0x9445234447836a 0x36c434680f31272 0x1bea227c47f0de6 0x1ffc49c8a3f1a2e)) (q (w 0x41c088811311c6 0x369438a8537089a 0x113c2688b051952 0x1104374853f12a2) (w 0x138c23f86d703e6 0x7ce49f82f70396 0x2a17bc5371609 0x1b3c5a642e385c6))) (q (q (w 0x1b8424b44418686 0x116e0738960889f 0x1f843e88a110601 0x1b1c37a887b10e2) (w 0xc8a180cd991392 0x293c65c833505fa 0x89c7768503138a 0x1414044445d81ce)) (q (w 0x11744e4892f0e4a 0x1aac360836f1896 0x39c22d8301001a 0x42c51789730036) (w 0x145426483f301e6 0x23bc0db86f30996 0x1c92180c51f0a42 0x2b2c1b189c90112)))) (q (q (q (w 0xfce0738133005e 0x2a2c505827b0e6d 0x37641b1817b0d72 0x140c0db80e3192a) (w 0x32c052427b8dba 0x2642b383fd1b32 0x2960db85030ab2 0x69c07489330015)) (q (w 0x11bc20d88ad1596 0xc041f980a48197 0x132446780cb1966 0x140c2ac89170996) (w 0x271415d85d90a2a 0x148447781b71dda 0xe0c19140a58a3e 0xad413d835b06ae))) (q (q (w 0xd8c20d83011966 0x27142ac85d9014a 0x14542648eed0a06 0x6dc48b86f3044e) (w 0x29628f852111de 0x156420d892f1965 0x23bc0db850506c6 0x26a2065c9c90112)) (q (w 0x221c55786f50bba 0x272436380cb0e0a 0x1bcc29085150992 0x16ca052c0a50a3e) (w 0xbf400540cb843a 0x3ae075800a81d3 0x2a06cc0d90015 0xbec00540e581ca)))))))) (q (q (q (q (q (q (w 0xbee36f800a84f7 0x2a17ec6e50015 0xc6c00543018dc6 0xc46188800a8637) (w 0x2a170c2e10015 0x7bc005435386a6 0xc8e176832283df 0xd820fbc2ed03ed)) (q (w 0xd6c005436185da 0xfce51d800a86b7 0x2a22ecbcf0015 0xd54005448d97a6) (w 0x125e45f800a86ab 0x2a255c71b0015 0x365c00540f181e2 0x133e474800a895b))) (q (q (w 0x2a274c2ed1b21 0xbb42ef45139592 0x15ae1768bc48abb 0x2a247c48f0015) (w 0xbb40ee41f583ea 0x15de1768d7283bb 0x2c1a2cec2ed16f9 0x1a0c00545ad85da)) (q (w 0x179e17688b48bbf 0x7221acc3590015 0xbb437c41c985da 0x51e0a3800a8bd7) (w 0x7a2093c1270015 0xbb419441e985da 0x37e06f800a85db 0x2a11bc2370015)))) (q (q (q (w 0x315c005406b80d6 0xca60e5894e8017 0x7522fdc5c71b55 0x1c0c39f8a050872) (w 0x21bc51389128c6b 0x30232dc87710c2 0x20ea33ac4fd0a1e 0x31e46fe46838da6)) (q (w 0x13fc3358ce1064a 0x21844388a110242 0x289c52e867710ee 0x1b1c37a8e1310de) (w 0xdfc1a843258e06 0x148429381d506f2 0x33e468285b286a3 0x1acc10d821d07a6))) (q (q (w 0x1b2c53944ff8d7a 0x1b7e61c894e8cd7 0xd4e170835301d1 0x177a0a6c4d50299) (w 0x1b3c328847f1dbe 0x9c226ac3fb07ee 0x138c2efc47f0dc2 0xfec1fb84d50e42)) (q (w 0x285476f848c89ab 0xfdc38184d513aa 0x284463489e107f6 0x314226aca051126) (w 0xcec4f846e3957a 0x134420e893c8dcb 0x13b441288a0883b 0x1be61028b568dcf))))) (q (q (q (q (w 0x20e44c086ef0195 0x54c04c83d311f6 0xff42418d988197 0x220a065c0cb0ace) (w 0x28444ee43d381ce 0x2aea2b3c6cf153a 0xdbc16a8b2d0ae2 0x1c1e1a187030d9a)) (q (w 0x314238ac00509e1 0x1d5c40843cd879a 0x36ac27380148e37 0x1c9200ac7250cee) (w 0x561a4801509de 0x3aea398cf0b1631 0x314239ec56b0be2 0x1d4655e83030d3e))) (q (q (w 0x1d5e43d886f0fa2 0xd341188261016d 0x37846cf426183b2 0x3b7a3b3c8731b8a) (w 0x11fc6cf8da519ca 0x3c29881e88ee3 0x1d5e102875683d3 0x15820ecc1d90f09)) (q (w 0x38223bbcbbb1cae 0x1f141218e43067e 0xb541a08da28487 0x5c61b781708f07) (w 0x1d1c3a58a391389 0x1ede18c89728f0b 0x1c8468184150c45 0x1eda311c3430d9e)))) (q (q (q (w 0x27244dd87c78626 0x3c4df87450e96 0x250237fc9410dfe 0xb6406a47c78f8e) (w 0x1d8c40b8207003a 0x281465f838f04c2 0x146c3e9897b0a82 0x1f145088a271b3a)) (q (w 0x105427287e10f56 0x1c9443d887110de 0x271c2e386f50242 0x25044c489c10f8e) (w 0x7638183430d9e 0x744df800f12bd 0x233c30c89c8803b 0x81e19a83410686))) (q (q (w 0x20d4119802115a1 0x3c243e082ab0eaa 0x8141e48613040e 0x11c3c287b70b7a) (w 0x26f400789bf1282 0x271c4b389c70642 0x11e11788428043 0xf434d880b03d5)) (q (w 0x20fc0f5420786de 0x190c0f5c7cd007a 0x170c117c36f1632 0x2504102873d138a) (w 0x2dd2130c00f137e 0x2fea155ca0114e2 0x2bf4580838f89c6 0x1b3c1b7870315d6)))))) (q (q (w 0xb5413089c90686 0xc644b9820512ce 0x9864a0800f137e 0x1396102836f0079) (w 0x1c0c2e186430f6e 0x1d1c3a589c9138a 0x3c4df894104c2 0x271c19089c70042)) (q (w 0x98619089c68043 0x2b6228dc4831999 0xc644e346198686 0x2b4401280428e7b) (w 0x21c2d50816 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,163),(5,1098999269451604020),(6,119860593524869),(7,2040039),(8,1121518367771648162),(9,119860593524871),(10,170161290184098419232895415117967981264925),(11,119860593524883),(12,702641815212294172),(14,7895963137011073335349),(15,968376734893375635),(16,123709420404822),(20,14905469169393964777511),(22,981900731069595794),(24,76473745537557335224016936),(27,4612190477664437837865),(28,1134999475543580712),(30,36876296250373396186456102),(32,53330340913183),(33,7261984144513478249273217291558953),(34,549711874340248885204465402004),(35,4612194981816908103740),(36,72846340956972236466946222),(39,130868802688602808906743815),(44,113260906135695),(48,74356280566225577106915463),(53,73753219784623644351103028),(66,1126021967331451037),(68,963856090553565245),(69,279805884676485126219666628640),(70,8080394567646874599564),(71,210560637960224),(76,1013423726283423879),(78,125908846616709),(82,8301998670016385081385),(91,1711436585998581820),(92,549710363109187388973622886534),(94,1013431975908974737),(95,1157563659410702432),(96,131956026753228),(97,14765072517),(98,995364245246640188),(99,77380107905922524633079953),(100,1491011),(101,189339732022777606495098712229471837904056639071584285),(106,2535563671855190644012429787316228),(107,309519166071417308204323258414),(108,10000425012),(110,134155519369363),(111,1098981674178469940),(112,2150187976193165593699170983927814),(114,10000310324),(116,9002857882567748780084),(117,86321663090740),(119,10537312308),(120,756686660007526440),(123,16979533911),(125,419247151880939454853230208444748456411142),(127,589386673847065438610858651662851745628200),(138,100615985537171),(140,1080982120351064196),(141,4564012633351515192303627992703111),(144,4612231017761222754364),(145,4612172457767900258321),(146,1153054010859290769),(147,16912449588),(148,15938495843624462893118),(150,1157563659410718876),(152,562997784928837649),(155,1753254225954763819422961832527388271059811970501207703556),(156,139103523110999),(157,1441205210763829265),(161,139104328851662),(163,15101288500),(164,138555177050236),(165,125909316911319),(166,995397782834741403),(167,4464580469338767859729),(170,334877730596168020177704891170579147972614),(171,37783101106373986005458964),(176,1013430326641557663),(179,1139537164662710374),(184,508963389520142377),(186,74357940935334443680751763),(194,123705595445384),(195,126035977494082992298827836),(197,1013422626704695429),(199,563010430252261398),(204,37782916828106973113630756),(206,127008492937366),(226,34714098371530974360876913147404806476809793323014),(227,8377635456922900705291778294169650),(228,623994324093756107127457480757),(229,136903963369620),(230,4612231013362907389981),(232,563012079519703060),(233,126457864577158),(234,2150173131189928875084353894891550),(236,89464532510094128935411720),(238,8560320695475333562421),(240,657599221734514775),(243,10773348923201055662084),(244,4685793756447692437855779306053685),(245,93998041227164624691322918),(247,125905424130100),(249,9298280527665604337704),(250,1062975421308510260),(251,774711505958502453),(252,4612208486565724553247),(253,1026915284316102788),(256,8523251546600273862791),(257,114859316620756203868667949),(259,495453140528062502),(262,111225344864159682557190192),(263,10847144907794660253702),(264,262474118076966323544475885574),(267,16644833367),(268,8523220018653901873302),(269,9076838540037728886919),(271,819750800968704134),(272,1108003719927357575),(273,126457663250599),(274,1035927981531652230),(277,1008926177124515936),(278,93089501958333012635713545),(279,4169432591648145448998),(283,1085494519158644788),(284,130870499897164874715144233),(288,114859316620747407909888029),(289,324019664058660849744756598649266803591941090615377926),(290,1769972931565568044),(292,279807698175895001061283725344),(294,15385147558008749203476),(295,508963389251649567),(296,562980193548107798),(297,35062427716426863030337565),(298,4612231017761222754396),(299,75263749784251388851699752),(300,102266259734690),(304,117659086553174),(305,16710533160),(306,11363685274753373151252),(307,34897455412972704797820791905907317638060346630192),(308,122113314174696520581120029),(310,125908510998661),(311,8523395679379462021252),(312,9003042553245839540430),(316,604183958476455245021636263976),(317,12684795956),(321,1052357243690878499665100554287),(322,131402243891334),(324,767611684168060962188527058950),(325,128462463042699176935047215),(327,1396146124611641366),(328,886396201694690895436865437737),(329,15237519568273140015145),(330,4237311749177297981555786200275051154778791982),(331,8892299031258617290857),(332,67102098400679855119319182),(333,4564054720894298257203219592708231),(334,136904097587398),(335,4169428086951623835679),(337,756691059061342248),(338,10921269719486788083750),(339,8302025738897511932049),(340,4949465079482587107704340789469224),(341,2213857015964260098077),(344,175925014814737),(346,68010194853064910488985750),(350,140754468610253),(354,1085469776657268881),(357,1121528813736173783),(360,69219194283963763933847583),(367,1139543211977195725),(368,12550823988),(369,12013690932),(370,5132068668962635871980456785469597),(372,68010010273022085463613480),(373,69823768085944291119521832),(374,74960116151608252793233461),(375,1387141674136010772),(378,68177841807432),(379,67405658192317795200655400),(380,1026943868463816800),(381,16980549684),(382,2007092),(384,16443547700),(389,569520428081484892646987456552),(390,51509329287318229683920250671667920900),(392,1499188),(393,4612149942519012433961),(397,1384500),(398,569520428081484879452579487784),(399,4612163430228015964189),(401,136351657033781),(402,309521583996848027255427629122),(403,130870721258093759498174490),(404,8117535758720997195816),(405,126458267099270),(406,13758783636),(407,1153045214564819104),(408,76171403532808471092543643),(409,206716307046453),(421,11363433064927097757716),(424,4237311749011144477127889428974987133825048607),(425,9002853371271070253108),(426,1139514621251829812),(427,1139514621251829917),(428,9335083923479846879284),(429,139100905775156),(431,135254830145734),(432,1135011022429847605),(433,15101100189),(440,9445746393866707402911),(443,210013029621815),(448,860288145685758111),(450,6973594405930456121392),(451,123709488029855),(453,76473782561672966145056988),(454,127008022913159),(455,1153045206041075745),(457,8080520668986331078804),(463,67),(464,77380587638373577205080233),(465,1139543212245655721),(466,11400650854033223303221),(467,113945870729688861538500661),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(473,129661463572743782413180940),(474,107598678045244540498288645),(475,123709487816756),(478,9445872513350320816353),(480,125358017388676),(484,3984960646211910934569),(485,1153045214363123871),(486,487338517581237759051095552266591724183558),(489,15369732229),(491,126458200178887),(492,756686659403620392),(493,126457663250566),(494,126458200121478),(495,7181353014),(497,1139543212379906212),(498,13909313462568936202281),(500,1085494519158989007),(501,9482761492945477427240),(502,1153060606586691772),(504,1117020816129425449),(505,14765670452),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,4259612494375747470105333765986047986839797804),(513,986377388634980484),(514,36574286156395324872400913),(515,5192923329040788679467099902705704),(517,11363649242107862130708),(518,767554863178799545422083964932),(519,563012082740944949),(520,14020088513050675093573),(521,77379554490089513927573649),(524,881506399096678753204311326725),(526,9150589484786903531640),(527,9076901592632542290126),(528,1153060608667254963),(531,9187564039927376830671),(532,720662262109577349),(533,131951194325124),(536,11363757363134139375652),(537,13577312602189103489072),(538,999917325514866823),(539,13208332683068297371689),(542,9335137995816192131278),(544,563000534647611424),(545,11843318659260942434366),(547,716154814057291909),(548,15436669071),(551,8892371100950639263949),(554,9003038044147848290452),(555,262472305979671133941301526556),(556,67103316016394208050987140),(557,15101173893),(558,14094467124),(570,1139548160517578940),(573,1139547611097530583),(574,1153045214363574432),(580,495443790988050463),(581,1220660),(582,14430011444),(583,584376917884796147473044504628),(585,14765555860),(587,990880987457028148),(588,968378385771675814),(589,138005085651092),(595,13208377720165559361609),(597,15302025268),(598,118207835955252),(599,1008893187614048289),(600,122060220711062),(603,2535603292889062655211326757535792),(604,8855477608954727776388),(614,8707908163813708087502),(615,139103322169396),(617,136355549347945),(618,41210429094990376635755573527460675613),(619,549490835612499999),(622,13577312605488242360361),(623,1121522766153736407),(624,9224385467181551575197),(626,4501501007125658656809),(628,138551150108725),(632,7932829615108083712054),(633,2515281263158786803703400460992540),(634,544994935452770372),(636,981897979001733253),(639,4868350301184745618523000094851207),(649,14765711412),(653,1099003663337283716),(660,945901049773373143450099613751),(668,3578916077419572281373),(674,563003283426680870),(675,16710697014),(677,113945095885355379520225302),(678,74357424376962979982393492),(679,118210789040263),(680,140754468872411),(682,74357424376962979915284614),(686,103915594154037),(691,15385147566804842225684),(693,76473745681695617137836085),(695,8523427206779433664659),(697,123709488152735),(699,616566985794377865345715175477),(700,139103053660256),(701,139102583201864),(707,1062977070777794724),(710,36876296250373398803701807),(713,1013431426019033128),(714,1013431976714698897),(715,1441220602986995729),(716,31434358890913976117501960),(717,2150098843603716459575852614696964),(718,623988277066311086771828523061),(719,123709756670111),(720,563016481458937918),(722,1153054010859307153),(726,47152719173458205197393973),(728,134703866224772),(731,4464607518978239553577),(742,9150666049822886010953),(743,72544072541029185182908548),(751,1031445275578392782),(752,37783396443427599787745302),(753,2535600815799799992403616084770876),(755,5111711973283449530799767854121013),(757,386275075653482073369321136157),(759,255046176679795871702692831273),(762,139103322169492),(763,125908511391892),(765,4612231010613457305641),(767,9224480049372071608498),(768,14020088513050675290157),(771,69517404073944176476626992),(773,210014909087799),(774,11363649242107258052628),(775,1387164214124453908),(776,14905446623357811671084),(779,115465624150917801633890374),(780,4611965271844411719712),(785,940944446718709459339522252844),(786,2515296122367639844610651296153604),(787,13429788191944442740780),(792,77380587593335930254500013),(794,63473172362402495258932434535149191198),(796,114859759342613977125863469),(797,626473226597592412882832957588),(798,990907380769390724),(799,633901471333153050184327495877),(803,8486502191235196960902),(808,1117016417478754424),(810,74357830281905344559308966),(812,131956831363177),(813,13909408043659810168880),(814,131407076245678),(817,4612208486565389139997),(818,4501428922590230265887),(821,4464580469338163896349),(822,123160269267102),(825,15237519568823499931710),(826,131956228079773),(827,563016481257619518),(830,1441185969176043549),(833,9445872513349783945436),(838,122060220809399),(844,89464237222577361335427080),(848,13208377720715449483334),(849,257522057164172480027539349524),(865,127008492937414),(866,100615448461398),(876,136903896260767),(879,96723215910901609593798688),(881,124825428261902436262141993),(882,1842040974185308206),(883,37782510954689810357551133),(885,1153045214430208095),(891,1153060607929049303),(892,37782732306600500635443232),(893,37782510945682611237027871),(895,5050929131561961714746796169412661),(898,14020088509750731038780),(899,4612158951917290430496),(902,8301967182756440096913),(906,968354193227153462),(908,1139547610292166804),(909,1553778156534546436),(910,990907380433846404),(913,1711436585126035516),(914,563016480854868028),(915,1139547610292166844),(920,31133566345106709893398557),(922,1153060608667254972),(924,1067476821644779680),(925,77380587593330983257620649),(926,117660026077270),(936,8377402720568368475406257415856166),(937,126035128849273409461723177),(938,3481897),(939,113945095885355379990126633),(940,1787965337157812228),(941,9187541525778134745284),(942,633901773896662832674883518516),(943,1823994134176776196),(944,3318039),(945,1387137825308483604),(946,36573843430019112808931369),(947,1139543211977138364),(948,138546787590231),(949,3514653),(950,11843318661460032880688),(951,1099006416277250196),(952,9335160512714548895894),(953,2213857014314522877974),(954,1139542662221324422),(955,5192923331156999191128259740041336),(956,3481873),(957,73752777022205437840334981),(958,3252503),(959,210013029621791),(960,262470492037476332793191841836),(961,2287643992258695634966),(963,1139547611030364308),(964,3416349),(965,135254360244371),(966,3383583),(967,3547423),(968,1301598570319036460),(969,999917328803684502),(970,118211393142943),(971,3252517),(972,1085497268072390820),(973,3186983),(975,67102725648525156399825031),(976,9076870068535266394247),(979,3449129),(980,7932955736241568268447),(981,3547433),(982,1008924524165496928),(983,77380587629366377950445736),(984,1783483730447679532),(985,37480722248663321169739820),(986,1842030525603495980),(990,72845455256526777952116878),(991,36574286196931572561330238),(993,15790975927630359339028),(994,3547445),(997,1153045214430683343),(1000,3547447),(1001,14942340130748496445506),(1002,15385134060406556999730),(1008,3547457),(1009,918838238302544004),(1010,277331515939669825596911108140),(1011,13208377720165358035017),(1013,100063679012918),(1014,3318087),(1015,136903963369629),(1017,1121522765952377038),(1018,3252569),(1019,1720437186371239983),(1020,9150611998933997396054),(1021,3318105),(1022,59847953106111429574983815),(1024,1026900988382969956),(1025,80273342496840),(1026,1040455223410811063),(1027,3449175),(1028,103669226418631032005124134),(1030,9076811512392852299911),(1033,1134987379439861884),(1034,544759511011577729990475792517),(1036,11437445230550093045801),(1037,123709890871368),(1038,13429788191944442880044),(1039,8117346605888185802900),(1040,963850593599782998),(1041,13208765033582005379170),(1043,3514721),(1044,819735405523927094),(1045,240188780772685948737334542358),(1046,1035908187637710950),(1048,3416421),(1049,3449189),(1051,8560329705974398599375),(1054,3449191),(1055,3481959),(1058,1008886589873487968),(1059,262463237744567271133242507268),(1061,1108003719927685143),(1063,33854018585804027250196524),(1064,549700692145365843257385468049),(1065,936836143399403655),(1066,13577366650332836864017),(1067,8265123243004034752585),(1068,15237519568272670400574),(1070,1697925785505423391),(1071,25636487227),(1072,3481969),(1073,139103322169365),(1075,134155116716180),(1076,8458398706495535807934369781587988),(1077,4464634540573118038048),(1078,4464580473187998277652),(1082,1153060607928795284),(1086,1121522765482082451),(1087,7221300425026880611667086758289449),(1090,88517128732700),(1092,36574286156368385428193288),(1095,3137845),(1096,138548934582325),(1104,1711436584387518493),(1106,31133566403653505653219348),(1108,8781690632659889864870),(1113,176477455179807),(1120,1040449725516660871),(1122,8892375605649576943782),(1124,108202919607636518030991401),(1125,125352446599209),(1131,11806880077555700301872),(1135,269902968640626434001976442908),(1136,711649014467035166),(1138,1035927977974374454),(1141,118207634505758),(1147,9003096605238333579460),(1151,307042076661112988414421516332),(1153,4612235521360111583261),(1154,72846562295392469364818062),(1155,60479649480735),(1156,34155881083295567496683549),(1157,6247244631740855176926266120110086),(1158,1035913684323213340),(1159,419247152002633912475140212974033521770502),(1160,125909182554260),(1164,16443285645),(1166,8117513251718782230676),(1167,122115601602514899060604972),(1168,8117513236325418041405),(1169,74054454800065657444663443),(1170,175925887369263),(1171,13909408048054568132653),(1172,126034354072493372836585513),(1173,1616859344019447902),(1174,134154512572549),(1175,76171477234214174658781344),(1177,4464580469339237646365),(1179,130302598029444),(1182,1117012568181407864),(1189,1396163717401862163),(1193,1441185968370720785),(1194,8302025743298712567953),(1195,887309742778802308),(1196,113949449821387974007775273),(1197,4612231011163213062175),(1198,36574286196931569339588625),(1199,136353803935830),(1201,127008023134343),(1202,76171182117838041390874757),(1203,2039860),(1204,4612208495364099522620),(1206,9076622340864584368191),(1207,1116993323036344440),(1214,563016480854884383),(1219,1441205211099373585),(1221,1396163716932059167),(1223,1035947775090065607),(1224,1441220604396478496),(1225,562997785868541983),(1226,1139537163924217958),(1227,1139533865389334624),(1228,1139536064412590180),(1230,4464634540572312592401),(1231,563009330606374944),(1233,1116972980930379896),(1235,1396163716932083743),(1241,9003038048546163638420),(1249,1026940575633998021),(1256,1139547610023682263),(1262,940927521757207830731604533268),(1267,13577312604388730732585),(1274,13577312602189640368169),(1281,76473782579684608089497653),(1282,210015110283326),(1283,1720443783440949279),(1284,138555176222816),(1285,108313439240333),(1286,3383607),(1287,1441184868859109393),(1288,3416445),(1289,35062317026955221384028180),(1290,4612122919272450531357),(1291,544759509646406076895413289100),(1292,227055459819542),(1293,1116968033195065393),(1295,3121473),(1296,1153060608667254932),(1297,1396149973036736534),(1298,74357203016031898994720918),(1299,3383679),(1301,126451958202455),(1302,4612208486567536721951),(1304,4422035766125953499335997233741966),(1305,252559716987521837668862312452),(1306,126038633730647414276530217),(1307,117659019255848),(1310,4612208486565859000352),(1311,936835043887792261),(1313,1035947774888738918),(1314,140754200477928),(1315,8053489704),(1316,1013397337400311944),(1317,176479804309566),(1318,14899929271),(1320,2548021),(1321,9335137996365948010692),(1322,136904230830134),(1323,2629941),(1324,14130642861308592652320),(1325,100066832932904),(1327,131956697145449),(1328,1108009217821393055),(1329,210015110414398),(1330,257522056057331805708100116512),(1331,210014908956727),(1332,210015110283319),(1333,3137857),(1334,1108005919286091926),(1335,549499631839871008),(1338,85769960357916),(1339,257513593281361020384681648145),(1340,1121531563320606945),(1342,11363739315200122454036),(1343,11363464595622852853780),(1344,7785255662519145537668),(1345,31435871586983913246162952),(1346,136349442048052),(1347,9445872508951536042172),(1348,4464634540573252354080),(1349,522459663977790119690865098897),(1350,125358352932996),(1351,126113435359428612),(1352,604184563050077046374523355284),(1353,136903963369668),(1354,1720437186975481918),(1356,4828255632155160073100154074422081500387541031),(1358,3416373),(1359,7932987261437885997188),(1360,11342381110),(1361,9445872508950931939516),(1363,495447640218402848),(1365,88512699531280),(1367,3449209),(1369,36574286156374983437443101),(1371,1139533865456238620),(1374,3383655),(1375,210013231210558),(1376,210013029646387),(1377,4612100382582146072598),(1379,123153356161064),(1381,139103322013844),(1384,13134545706772720951337),(1389,3121461),(1391,1441205211099488285),(1392,4279914871318385000468),(1393,126455112474729),(1395,1711436585662906428),(1397,37783211921946417083858982),(1402,170427993702438),(1403,1031448023820116116),(1404,1153045214430617760),(1405,1720513060794449982),(1406,270246217567748128),(1407,270246217769074720),(1408,4501428926438655279142),(1409,15033376855),(1410,981897982156013608),(1412,175925014896672),(1413,11363716799950899028004),(1415,1396149973036736550),(1416,123159664599136),(1417,67102098387169056237207694),(1419,1711436585998581852),(1420,170427993727014),(1425,8855464076159572877366),(1426,14362288225),(1427,35061136435334504106983456),(1428,4612163430228015972381),(1429,633898146676441616215547707565),(1431,4612235516959112167456),(1432,11806479219254102499369),(1437,4612194980714644955184),(1439,108312969494662),(1440,968374535534575763),(1441,9150296695277598728215),(1446,4612208486565724741664),(1448,134154512211989),(1449,7932955736241568268438),(1450,1044961022799282309),(1452,210560637960240),(1453,89466672481051857104838697),(1454,1108003719926767639),(1455,8117414157133750182035),(1456,62870636653085369849487502),(1460,3568538478916780642101172875009921033351348230),(1461,4464634540573117906975),(1463,76473782561670216627486877),(1466,1396146124611698719),(1468,135254830145686),(1471,67101286662874168734933134),(1473,35062058772539289297477652),(1474,2287643989510319243286),(1476,8302025743298712887456),(1478,134154848600212),(1479,175932665479228),(1480,1819512527668027438),(1481,1108007568553853107),(1482,92368977051688),(1484,9150611947252722769961),(1487,1040455223410835663),(1488,74961592138865116760277112),(1491,131406069620886),(1492,33551491928950896100589612),(1493,1441185968370737169),(1496,626470203840244957347201654932),(1498,1153045213624926303),(1499,9445818456959444705440),(1500,9445746393866908729503),(1501,9445818456958974943392),(1503,107601666485341776270606372),(1504,5131994375935777747448446611333268),(1505,126451958226985),(1507,4612194981814156582960),(1508,13577312602188096593959),(1509,9076843046387410083975),(1519,8892371100950437871782),(1521,1153045214563803169),(1524,131951059410985),(1526,72846082459336082153635976),(1527,66497856797758229383905413),(1529,37783396461468940560269372),(1530,1116971880478548009),(1532,131956831232041),(1533,1153045214429700129),(1534,5387052824449145184297),(1536,210015110225951),(1537,1135007172124975158),(1538,1135033560404377661),(1539,138548934672445),(1540,131949516365865),(1542,140754200363223),(1543,8855464076159304409142),(1544,1026907584580100126),(1545,125352446664809),(1546,1026920778719633462),(1548,138553766912117),(1549,9445818456959444811983),(1550,309519165997544756919495245870),(1552,100066161918015),(1555,1135032458745421929),(1557,6973432271944817221673),(1558,1153060608666992797),(1559,1153060607593316540),(1560,11843278096073809510436),(1562,270246217769156630),(1563,122060220211335),(1564,1441214007192395808),(1567,7932901679850289528979),(1570,1117018059497611305),(1571,657599221734514785),(1572,596749970605233053198351302801),(1573,11843354688055209811990),(1574,70126146921143557438939268),(1576,108202698242201285109932073),(1577,1720435537305067551),(1578,1008892638194090080),(1581,9150589481488032718968),(1582,614092616356500735821922615416),(1583,1612350795918647366),(1585,1139536065151516876),(1588,1711436585461653564),(1589,15302434957),(1594,9150580475938179620984),(1595,9150553421901131186296),(1597,1153054010859167904),(1600,945894393044345653132953894950),(1601,262472003526792244406432153644),(1602,89464975227449398050234376),(1603,53329870970909),(1605,10957829906074121445417),(1606,107598678076773038438522948),(1607,77380587552798587014054061),(1612,13466582570659865747462),(1613,175930249535520),(1614,1387164214124494893),(1615,68725986730015),(1618,118207567093831),(1620,76171329655755785660235924),(1621,62871780364728737918419079),(1622,2271899778577775274351287710793772),(1625,981902380337037398),(1626,11843278096073809510408),(1628,1441214007326769193),(1629,549490835746947104),(1630,49186425787276915460773513362661474312),(1632,609134207402548785087855706262),(1633,117653515976744),(1634,74961333834901890245099640),(1635,257513593355233567821487407121),(1636,1008928926910234782),(1638,1099003667498041476),(1642,1607818055877165076),(1644,2941239),(1646,1441220604396478512),(1647,31133566412661804285370376),(1649,1720442135448633391),(1650,1108009218089869462),(1651,122060220784775),(1652,1139537163991171100),(1653,31132127499066211769253910),(1656,8523395679379461947524),(1657,66498484090639526938181777),(1658,72845455265533977341075596),(1659,1441176622521909277),(1661,130307430326404),(1662,1396172513025081391),(1663,7674638256168252850309),(1664,9150566960191495512184),(1665,1711436586065690677),(1667,4219253766397522424581977686638737),(1668,106389051217826614702506001),(1669,8449613206687204286623),(1670,1116979029250982008),(1671,9445872513900143747292),(1672,123709488226439),(1674,1044961022799061125),(1678,9076834030390988685446),(1679,4612194981814290841641),(1681,31133566489232894025179177),(1683,131952670613609),(1685,9003096605238333579428),(1687,135254360244374),(1697,86441664369572614550798343),(1699,170427993702422),(1700,563012082606710825),(1702,134155184259205),(1703,136903963328645),(1708,11363757332347545362452),(1711,1153045214564941983),(1714,4464634540572312592413),(1716,1441205210763927581),(1717,170427993726998),(1718,86871083065377),(1720,139104395993233),(1724,13577312605488242302993),(1725,1139548709736685772),(1726,716158662347915399),(1727,175925887426608),(1728,77379554422519023688474774),(1729,14429904991),(1732,228706539700328),(1734,122060220711095),(1737,1697908740726382630),(1738,1139548160517439645),(1740,139103322128532),(1741,11363716796102272589844),(1742,1720550987703746607),(1743,139103322169540),(1744,1108007568553951367),(1745,2287666511357552099350),(1746,1108003719927685270),(1747,134154513129620),(1748,1139547610023608468),(1749,563016480854884414),(1751,1139547609352085652),(1752,136904097587350),(1754,35062649252999981638787113),(1757,1945623766286172220),(1758,64987363592510298475495519),(1759,37783396497497734961684509),(1762,139103322169477),(1768,999917328669073543),(1770,1441205210763886623),(1772,16980263069),(1773,9187577559523157352663),(1774,1108003719927611527),(1775,8892344050210917433480),(1777,9335137996365948010660),(1778,16980304029),(1779,93091900318791571029073940),(1780,134155116699796),(1781,11363739317949035880468),(1783,206716307046501),(1784,138003609215111),(1786,1842030525804879918),(1789,170982179242088),(1791,135255031472287),(1793,1693422187489140777),(1795,1720443784716410974),(1796,262474118076930293647676858374),(1797,4464580491880165728294),(1799,8227792849608137695270),(1801,933444573054567718107344601165),(1802,1116980128896811128),(1806,1441185969645789201),(1807,9150598491985956544632),(1808,9150598490336890331256),(1810,9150598493085333971064),(1811,1116985626119446648),(1814,1121476580557750326),(1815,9002956932617996050484),(1822,1720442132025958439),(1823,227054990057503),(1824,125352446558295),(1825,589388335341408687189638689899076500209670),(1826,74962293160180313788874872),(1829,15348154995619142377510),(1833,34156139369251541321482288),(1834,6247705149970195509013553187291140),(1835,9335169517714511872120),(1836,1720437186975481887),(1838,136904633532470),(1841,1121528814003601508),(1842,9187527987483609169974),(1844,419247152002633912475140212972383449022470),(1847,9445872500154771439775),(1849,74357793388417197140197542),(1850,4564012633351515192303627992744078),(1851,119860593524808),(1853,77380144848956864553672879),(1854,35062317035966269265018900),(1855,423371354012958752),(1856,945823066051981443245023969324),(1857,227057339187255),(1858,549700692145365843807275499662),(1860,262463237855265752722788368388),(1863,100066161844278),(1864,125355600846953),(1871,9150242665829321703544),(1872,77380144830929271837294767),(1873,1720437186975424543),(1875,4169428079252425056287),(1881,126459139006569),(1882,170434436194357),(1886,1139532215585407016),(1888,16979828883),(1893,1139547059999326328),(1894,139103053660188),(1896,1819512527667970077),(1897,11363716799951167463444),(1901,9076748448252361490582),(1903,125908712800453),(1906,125908243038405),(1908,7674732831760427630725),(1909,68916446482411162749247630),(1910,139104395993248),(1911,92368641335345),(1914,609136323133350497794323972231),(1915,123155302629472),(1918,74959636536262336344899704),(1919,1008892084880908341),(1920,74357719596934552620417159),(1924,11363649245956488470569),(1926,819740898182479925),(1931,131956831748201),(1932,9445872513350387933409),(1934,1008872844031688745),(1935,36573843384974869593858077),(1936,1720435537103675423),(1937,166648580784930822),(1938,14499618258134516482092),(1940,1080963974248079414),(1941,8412417925680925843484),(1943,92367097618472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695335 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f42f8856b0dfd 0x20c43aa883f0086 0x1f243e689c5153a 0x25cc1028b19045e) (w 0x271c00789bf0e7a 0x1cf636e82611282 0x1cf400ec01d1391 0x1cf613080211376)) (q (w 0x1b5437f856b0039 0x170c2de89c5137a 0x3c4df873d0b6a 0x250401089bb138e) (w 0x81457e401d84c2 0x271c00e89668ad7 0x8140f58818803b 0x1bfe592801c83d7))) (q (q (w 0xc2402682dd0201 0x8142e3875715ea 0x1f443d8884f0efa 0x37ba026c36f10f6) (w 0xb7637989bd0ff2 0x275a39ec20515fd 0x1d5e1a188910a0a 0xb23bec503132d)) (q (w 0x182016c4830902 0x39ec1aa405f80be 0x3b7c54640618e56 0x2eec63d8b0486ab) (w 0xa5c2278b048e57 0x49a14bcae31d22 0x1e1636586c7099e 0x133c776819f0cd5)))) (q (q (q (w 0x24e4175830a8f6f 0x25444be85150d1a 0x5f423f88c30f6e 0x148429384568f6f) (w 0x21c4508872112fa 0x24ec4a487030dea 0x187c0a987850a7e 0x1254370894517e6)) (q (w 0x14140de891d066a 0xd8c1d8847f01c6 0x1ede3db8de512a2 0xc7421a83230915) (w 0x298429889390dda 0x238c18ec1b7070e 0x1ede23f86f30f6e 0xc7623f86f30639))) (q (q (w 0xc2c4a88323099d 0xbac17f831d0de6 0x164c31e856085d7 0xe345ca87750e9a) (w 0x2af45138617128e 0xf0c22d86f510de 0x14bc2958d2f0182 0x293437881130a2a)) (q (w 0x11fc37982eb1272 0xbae3db894d0f0a 0x230c45182bf1ac9 0x253417581bd0382) (w 0xc7447187850f6e 0x1bb40898ce485d7 0x2b8c69382e9052e 0x1a9420f429785d6))))) (q (q (q (q (w 0xbae0dc855885d3 0xa5e14b8f2f1281 0x24fa17bc53505ed 0xa5e14b89430982) (w 0x366a18ec50f19e5 0x3af412b441f8d96 0x12d429b811d022e 0x253c374847f053a)) (q (w 0xab40554117852e 0x216c6bc820d1146 0x16ec3218c5f157a 0x1892055c00f128e) (w 0x183c20c857505b2 0x1b443dd882f05e6 0x24e41b2805e823b 0x4745138a670e82))) (q (q (w 0x1cbc19a827b0e02 0x25343a284210e6a 0x25142dd85650156 0x109476f841b0846) (w 0xfc02b80cf0762 0xf6c2048da70922 0x14dc17b89431d7a 0x24ec28a85310a6a)) (q (w 0x1ba423f89470dae 0x11241e1893f0e2e 0xa5c4a7800f022e 0x2ac01884b28157) (w 0x253c374847f022e 0x321c4b34031852e 0xc44718daf1186 0x230a055c297129e)))) (q (q (q (w 0x3c615180f1190e 0x2aa08bca591cb1 0x2ae01888e301e2 0x253c23f8b951b51) (w 0x2ac4a140f1852e 0x37d424540ab81e2 0x138c40e8329109a 0xacc15b85490cd2)) (q (w 0x6941248461072e 0xdd449f87171292 0x226c3f086431e2e 0x2264413889710c2) (w 0x3c4a3894d1cb2 0x1ba40558da10a2a 0x238c14b894f08fe 0x203413c40f18062))) (q (q (w 0x15b4078894313a2 0x253c374847f0dae 0x3772078c0ab052e 0x3c44a2829f0786) (w 0x238c0078947129a 0x2ac6d085150062 0x11fc14b894f0dd2 0x14ec0888da481e3)) (q (w 0x1ba40558da10a7e 0x1d142a8803108fe 0xc60788297129e 0xc44a1812f080d) (w 0x11ec2f88551199a 0x11fc36b80f10e8a 0x2ac0038297129e 0x293418589388063)))))) (q (q (q (q (q (w 0x11fc00784b3021a 0x7cc4a189510dd2 0x2ae14b894f0062 0x1d2c3f08b8f0e55) (w 0x28142fc83d91136 0xdd429582791366 0x1454298852f11c6 0x254423f86d70156)) (q (w 0x3c01881f31286 0x11a055c297129e 0x26cc1ba894507b2 0x14bc29588e304f2) (w 0x11fc00789470a62 0x2ac6ed894d12a2 0x1b5c01881f31286 0x2fa023c297129e))) (q (q (w 0x291402380110a0a 0xc40f989430156 0xa5c4a789010dd2 0x24e42078a468063) (w 0x253c00789470632 0xc644a74047852e 0x1d2c6af40ab852e 0x157a078c297129e)) (q (w 0x3c42c98467036e 0x253c023894d0e96 0x140c6af4047852e 0x253c02381490e8e) (w 0x3f43c14047852e 0xc6449c40f186da 0x98c0de88c301e2 0x253c0188941033e)))) (q (q (q (w 0x47602388e3052e 0xf6401c846f0551 0x1b5c24483971dde 0x300444d87e106ea) (w 0x253c4a880311282 0x129c49f41f3852e 0x20f40f982d1128a 0x25444a68c01112a)) (q (w 0x156c3a3874b07d6 0x3c4a3811d0ab2 0x253c29f80311282 0x47602388e3052e) (w 0x23e6008375011d 0x230c01c81f38342 0x474281850512a2 0xc44a0804711c6))) (q (q (w 0x250c0188a368073 0x1a4c17940398072 0x33c19a87e705aa 0x1e1c393883d12ce) (w 0x2a544a187c5112a 0x145452d84bb0252 0x197c78b81390072 0xc44a0893f078a)) (q (w 0xa5c4a7800f128e 0x1a12023c0ab1272 0x1ebc75e843f0896 0x1d1401c85f10c52) (w 0xa5c4a78047129a 0x11e01889410272 0x1f443ea849f1ad5 0x1c0c502889b1126))))) (q (q (q (q (w 0x1454018894114b6 0x251c2b286cd0072 0x254414b894f001e 0x259c49c82d5008e) (w 0x251414b894f0632 0x1f444a58e428157 0x29a4580889b0416 0x296c367834305aa)) (q (w 0x1c0c18c89671272 0x253c00789471276 0x14540188941052e 0x15b402389510072) (w 0xcdc76940318156 0x11e1b987f68073 0x217a055c25d1615 0x47665687e50872))) (q (q (w 0x4a6290852707e9 0x288a106c00f09bd 0x2a8a124cb0f0096 0x14cc20942578a0e) (w 0x24f40078a4284c7 0xa5e295893c84f3 0x3c9214ec1b71dd9 0xa24511879d06d6)) (q (w 0xe16a8003016a 0x38c48e8eed1761 0x35ea144c1bd0a16 0x140c617873307da) (w 0xa2446d42a38dba 0x233a154c3350682 0xaa425f83410512 0xaa619a82a30e8e)))) (q (q (q (w 0x2dac47742b38636 0xade776829d033e 0x22b407981c105d9 0x271446b82bf1ad6) (w 0xbfc43680cf056e 0x21ec3e887e10de6 0xc6c4de86c90dea 0xacc4de82610ba2)) (q (w 0x6dc75a813284c3 0x120c19088fb1c4e 0x262c17980cf1b32 0x1f5c3ec8a0d153a) (w 0x1dec70a42b785aa 0x318a168c1b705da 0x244057846f005a 0xb4407380db1346))) (q (q (w 0xafc45c8075054e 0x27ec1b78395055a 0xbfc47d81b7053a 0x1b4415b42d98a06) (w 0xc844f0831b05b2 0x219c6358a16856f 0x236c0cf8acb01ba 0x2e0c3b98da3019e)) (q (w 0x278428182d50da2 0xc6c07e836d02fa 0xc8436e82b3056e 0x82130c261097e) (w 0x22b2010c2610272 0xaec15c89c51ae2 0x3bb41c282a28567 0xecc0ea42b78e92))))))) (q (q (q (q (q (q (w 0x233c0d0815f02ba 0xa241cd80a50866 0x235c19a836f04ce 0x218415982b7138a) (w 0x21dc3f08831144e 0x21ec438886f10f2 0x32407b89c105ba 0x2664364853f05fe)) (q (w 0x8413080310bba 0x28840788a848043 0x23ec28180210c52 0x6f446d819f053a) (w 0x85c24e87491dda 0x18a45508138814b 0x140c05287491442 0x85c776812f042e))) (q (q (w 0x57618a8980814b 0x28c3b184170f65 0x1de4729877f008e 0x11940348a27153a) (w 0x1f643ee83750a4a 0x1b7c47d88b90fae 0xaec0cf81b70382 0x3264313415f8062)) (q (w 0x19c45e4807b0c86 0x1d8c11a80a31af2 0x2a743d3877910c2 0x1b7c3ec87db0fba) (w 0xd040d3846500d2 0x1d0203dc0310576 0x23fc34883690a3e 0x192c3248e690f66)))) (q (q (q (w 0xaec1a086710cde 0x1f7443087d7144e 0x28e3ec8a9d0ec6 0x84434883690e81) (w 0x145402386171cd2 0xf841f78559046a 0x2af415d834108a6 0x1f6c3d387d7144e)) (q (w 0x11e3ec8a9d0ec6 0x28c20a841702c9 0x1e2443080470ce2 0x268436f87d90fba) (w 0x57c01882bb13e6 0x65a108c2170682 0x105c7128163026a 0x19c40518409082a))) (q (q (w 0x1f74023878910c2 0x85c4f989a10fb2 0x772023c2bb0682 0x80426d85fd1dbe) (w 0xd9473a81950336 0x2640488047072a 0x22e410881a111f6 0xaec2b6815f00f6)) (q (w 0x574018813909a6 0x236c4d18341007e 0x39c07180db12de 0x2944fd8717019e) (w 0x85c4c085030622 0x1dec5408132808f 0x69c47d88b90216 0xe541ce8375033e))))) (q (q (q (q (w 0xc203dc4831262 0x1ea051c2bb1542 0x23ea03dcd990a06 0xd941ba8edf056a) (w 0x20541ca813912de 0x1ec46d81bd062a 0x120c28184930dba 0x1ee10b8d990902)) (q (w 0x22e44f586431af1 0xeb476f8a8b09fe 0x205409c84d312de 0x2944fd81bd062a) (w 0x140c24989811262 0x11c6cc84810906 0x32c4f5415d842e 0x6842448ea30c82))) (q (q (w 0x3b7c1d6809911f6 0x140c498813907a6 0x236c24084830d7a 0x289c430815d1542) (w 0x124c18887d70fba 0x11c0518d990a06 0x85c05289fb1302 0x25bc5458a0a8197)) (q (w 0xf4c31b81bd02f6 0xd041548a0311b6 0x26044988311066a 0x120c35c85030926) (w 0x127410b80471b32 0x28c065807a8273 0x2944fd8981008e 0x22cc47d40478272)))) (q (q (q (w 0xdbc0cf81b70732 0x26410d8bc080f7 0x38fc42c88fb13d6 0xdbc1ac83950fae) (w 0x244449e807b0d82 0x140c1e983ad0902 0x366435986bd0906 0x11c24e80211262)) (q (w 0x28e10b80a513f6 0x30d419180f31df9 0x120c17f807b0146 0x1ee10b8d99008e) (w 0x1747398ea713d5 0x2a2c049829b11f6 0xc8c5058e2705a2 0x236c0de817b02ee))) (q (q (w 0x18dc2be806b0682 0xbfc4fd83350e6e 0x1ae435984930dba 0xf4c49883ad0d7a) (w 0x244449e84830a06 0x17610b8d990902 0x22e40e08e211955 0x1ec15682bf1436)) (q (w 0x12041d6893d00ba 0x24c46cc89110906 0x841e980a513f6 0x127410b8503008e) (w 0x24dc387873680bb 0x29c2378e210fc6 0x684078407b815e 0x1f5c3488e828127)))))) (q (q (q (q (q (w 0xe5c57084a30147 0x29616a836f1b46 0x3134712846f10a5 0x8f411d82c70532) (w 0x1b4048832300f6 0x385405281a71172 0xd0404988fb036e 0x38c06d88db1346)) (q (w 0xf4c02e80cf150a 0x140c02382ff0042 0x11e24e86dd042e 0x2c3a02ec92b18bd) (w 0xdec5068a271c7a 0x29e02389c6814b 0x3202065c11d1d01 0x3c63218abd144e))) (q (q (w 0xc9a015c02b1719 0x2d44390413985ae 0x57e3638dbe82bb 0xc40b1c0690b31) (w 0x30fa0cac1fd042a 0xdbc1d341dd827a 0x138c1a787208423 0x36c06e849511b6)) (q (w 0x86e37086cf0906 0x70411dcd791171 0x9861888980847b 0xc44d188c90436) (w 0x86e038807500da 0x236c0678de70915 0x8ea133c1850266 0x3cc11e82670436)))) (q (q (q (w 0x1a7c349869d0952 0x201c41e88610fce 0x225c4f087c51422 0x17444d8893112a) (w 0x11c4ff87031c0e 0x27ac32183c50b82 0x17543a9421b938e 0x343c1d0873a8477)) (q (w 0x2a743ec8ade847b 0xa26379801c84cf 0xa6e5b586cb07e5 0x177414d829d11dd) (w 0x2a1c35c83351352 0x1d24281819f1a1e 0xaa601089a88537 0xa6c77642b392e6))) (q (q (w 0x140c159823d0062 0xa6c018423d8e92 0x3bb414489c70746 0xa6e18889728513) (w 0x67c0de866b119d 0xa74776831111de 0x25cc00e89bd0ba2 0xa264d482890042)) (q (w 0x2f0a0f7c1ef0061 0x23b215ac8cb17be 0x217437a42b78982 0x13044b842c78d8e) (w 0xb6679588cc85a3 0x268a16eccd918a1 0x216a17bc1070222 0xdbc10284dd01e2))))) (q (q (q (q (w 0x14fc10b430b8c86 0xdee02389b68653 0xc21c2c00f135d 0x5746ac406f80de) (w 0x5763678a9d1422 0x721ccc4bb0039 0xe8628a8519149a 0x23321d1c2d112e9)) (q (w 0x13044d743b38982 0x4a1f5c9cd07b3 0x2c3a1f6c50d09f6 0xf321fac7d11532) (w 0x8aa1e6c565086e 0x213a203c5370a6a 0x105e30584138872 0x338a20cc69b1582))) (q (q (w 0x8c547441b86e6 0x27aa219c2490843 0x18d221bc5c10bae 0x255c1b1444b944e) (w 0x416082810f0032 0x43e0d481a51179 0x2342232cd6d095d 0x3dc4674481834e)) (q (w 0x95e3a482568913 0x10a224fc0f712e5 0x17cc52944298376 0xea600283a8894f) (w 0x2112257cc471345 0x1bc44b644d38982 0x129c2bb84ae89bf 0x129e1d483af0856)))) (q (q (q (w 0x2004368826705e5 0xb540678341094e 0x21142788b8d0032 0x141d48d9f1bca) (w 0x1cc2253c8130dba 0x20a44008ecd040a 0xc6401885770922 0x3dc49e82790642)) (q (w 0xebc21584a71042 0x100c1fe83ad0752 0x204c36e800507f2 0x141d683a908ba) (w 0x37e17e80de84f3 0x1072253c5371ba1 0x12fc023441d887e 0x101e2988406808f))) (q (q (w 0x1fca257c00f10f9 0x3c72e44ff801e 0x3b607684f88a33 0x113a218c6cf0861) (w 0xbf4005444f87ee 0xa9e0dc82a68017 0x1802131c1b904c5 0x1425c44f98d9a)) (q (w 0x1ae17e806a8973 0x302229ac6030fc9 0x7043bd42b5856a 0x46e0dc811a8aa3) (w 0x38ba0dcc64f0b19 0x180c656457785fa 0x16360a985ea8afb 0x19aa2c9c6cf0b59)))))))) (q (q (q (q (q (q (q (w 0x192c06b45998342 0x159e1a1856681af 0x55a004c0091029 0xb422e41578686) (w 0x16de2e385b68b5b 0x2a2a2ddc7031b39 0x1cb403045c18376 0xc86190803080c3)) (q (w 0xc2164c2c90061 0x17a401845eb8be6 0x17b62f680308bd3 0xc218bc3170061) (w 0xb0c01842cd859a 0x1d603a80308587 0xc2039c0730061 0x84c0184315862a))) (q (q (w 0x85610a80308427 0xc20f6c1ed0061 0xc6c01841f183e2 0xc611f80308637) (w 0x7ea10fc227043d 0x89c0fb41fb844e 0x8fe11382ce83ef 0xc8a03bc22700ed)) (q (w 0x180c2004227844e 0x3d416d8846859f 0xc8e1b683090606 0x36f2200c2db0099) (w 0x23842f0895b01e6 0x10ac2f2832a8bc3 0x21142b985e08be7 0xff41d582790982)))) (q (q (q (w 0x17c44d188030b6a 0x20b42f98829040a 0x178621585eb0bca 0xfe41d5857310ad) (w 0x200c47083fd0806 0xc040f785888be7 0x2c2c18b882883df 0x1c0c38f888d0f8a)) (q (w 0x7bc13c86cf0686 0x16240eb875b0c26 0xebc2f989a30daa 0x259a18bc5e10752) (w 0x162413a831703ee 0x17cc4d186d50eb6 0xc5e2f083a9075e 0x7da2f9c3a90919))) (q (q (w 0x1d6c2c485f984ea 0x17e42c145fd8daa 0x17cc37085f98b12 0x17ce2f083a9075e) (w 0xb2c29d83fd09fd 0x10ac4d183fd0806 0x2c5a18bc31702fa 0x138c0eb8a7d15b6)) (q (w 0x12442c48613019e 0x13c437084cd0bee 0xff420183ad04f2 0x17842f981ef062e) (w 0x620f7c3af0752 0xea424683630b1a 0x200440185d104f2 0xeac2b988e103de))))) (q (q (q (q (w 0x1b842c441ef89e2 0x7bc41043178bd6 0x73c26084bf108a 0xea421583171006) (w 0x163447041cf875e 0xeac13c84f10ae6 0x7bc25f882083df 0x640e788010ba2)) (q (w 0x200c260884506c6 0x134a0e7c0050752 0x8ec1a7801906c6 0x1b1c1d486f510e2) (w 0x17ca00cc1cf04f2 0x73c00c8801000a 0x73c5fe88031042 0xff42d6401983c2))) (q (q (w 0xea400c800507f2 0x6419089a28033 0xa441b38818839f 0x1eec3108a0d157a) (w 0xd0c4008f090792 0xc644b388290bfa 0x20b41d783a904f2 0x73c00c89a3001e)) (q (w 0xeb41d4845c83c3 0x36d471641ef800a 0x2004366800f105a 0xd0c21581e10be2) (w 0x268c0e781ef04f2 0xa3420c40198032 0x13e4182830905b6 0x73e381836f0c16)))) (q (q (q (w 0x1f416681bf17d9 0x78617e80e8837f 0x7be16482c304b1 0xa5a13cc3431ab1) (w 0x3400c42978a5e 0x2b2006c0170026 0x7da00bc0b100a2 0x162c21682730066)) (q (w 0x14609089c88067 0xce236862b0065 0x3072058c9930ed1 0x12fc46642c389ce) (w 0x1494604897c862f 0xc5432f80f71372 0x23b407b80b112e2 0x166c51940b1897e))) (q (q (w 0x12e40e2801b067a 0x288c587824901ea 0x192c3e887c51422 0x149c43d8871124e) (w 0x256c37a86770a2a 0x26c44c2865f0d96 0x16844d782d50e06 0x15bc00c41c586fa)) (q (w 0xa542048e7712ca 0x19943e485211422 0x16a40fe83cf161e 0x192433085ab0f42) (w 0x197c00286410c96 0x26e438189b1130a 0x15a42da86ed06fa 0x55419e80fa852b)))))) (q (q (q (q (q (w 0x2c3c124820301ea 0x1f443e28a111446 0xa54531889b1126 0x302452f85cb0ad2) (w 0x26bc37681c50b6a 0x1b2c16a837d0b42 0x1c0c4d889850cbe 0x199c66e41559372)) (q (w 0xd0c4dc41c5816e 0x298c53581c4852b 0xdd453141c586ea 0xa540e28881144e) (w 0x8542b485ab0c82 0x197c2da8c0914be 0x5544b886f11372 0x11e416b81c6838b))) (q (q (w 0x148425980d70fa6 0x298c6d586490a2a 0x48430d811306ea 0x1bc44d8898518d2) (w 0x21bc51388711422 0x7141a186cb0dea 0x5560aa89711372 0x381c29085271839)) (q (w 0xc941bf8379144e 0x1bd432185a110de 0x1b2c0aa8659135e 0x26e44d889850cbe) (w 0x2d744ad41559352 0x25d44eb837d1446 0x141406388ba838b 0x260c4eb88dd12ba)))) (q (q (q (w 0x16641ba874d074e 0x1b2c37a865f0de6 0x175c2c7839f0982 0xe9a0e3c0b102aa) (w 0x32744f1421586ea 0x1e0400c82e70bfe 0x3394060840908b6 0x1c04384864b0c92)) (q (w 0x1d043a18ac113ae 0x14543bf8375140a 0xe340898a4d1b4a 0xe7c260865f08fe) (w 0x289c43d87c50dda 0x1b2c2eb86f510de 0x2b604f80ac8183 0x71c17f83df0181))) (q (q (w 0xd42060c0b102aa 0x381c709837d07be 0x21c450886430b42 0x1c0c37a886f144e) (w 0xe7c26081c7842a 0x85636585d70dea 0x145434b88230961 0x288c3df873f01e6)) (q (w 0x2af443d87d106fa 0x1b2c37a886f144e 0xf0c30b42958c86 0x293469783258a2a) (w 0xa544c186f10226 0x2af4513821513da 0x175c36586f510de 0x30605880c102aa))))) (q (q (q (q (w 0x3044e481c70de9 0x55426085d7073e 0x612060c0b10d96 0x288c11380f300de) (w 0x22b20aac6f305fe 0xc543628bab0b82 0xd4410815512e6 0xd8c0de8867142e)) (q (w 0x233c6ec8ec101c6 0x16641ba87e10fa2 0x1b7428186f510f6 0x26a459289bb0bae) (w 0x30405880050d96 0x16643df88d48163 0x125406d85cf0cb2 0x369428a85791a9a))) (q (q (w 0x1b7423f8a4d1bca 0x44c378865f0d96 0x379446341c786ea 0x197c0e38f290b32) (w 0x11fc4608774838f 0x3cc6f288d111aa 0xa5443d87d11446 0x197c36585990dea)) (q (w 0x3cc3b8421586ea 0x379446683410ee6 0x297c2eb86ed1356 0xb5432f82150cb2) (w 0x71e06080b1038e 0x13046f28c871199 0x2c605880c1038e 0x3cc089828f12e9)))) (q (q (q (w 0x62060c6cb1bf6 0x3622081c1090206 0x174c36483430ea6 0x85641f8042838f) (w 0x2af418384a518a1 0x124a183c205141a 0x1eea1a8c50f0772 0x159416a8f09060e)) (q (w 0x7c45aa43078b7a 0x124a1b3c5e90ad2 0x332438e437f8b62 0x246c3d684590cda) (w 0x66a1d5cef708fe 0x20621d6c4b10892 0x2eac45742dd85ba 0x234444281bb06ea))) (q (q (w 0xfe607188d0875f 0x15e46ec8eff1469 0x1bd443881c713ae 0x369418a83fd8d92) (w 0x1bc408982f908fe 0xc444e58b031376 0x12542cc83f88807 0x36944d58cc90bba)) (q (w 0xc4423f8a4d0dc2 0xc5447886f10806 0x39a401f8ef68857 0x33c36589cf131a) (w 0x3c7437a445d8682 0x1174266ca9d10e2 0x117618a86cb06e6 0x2b02266c6cb0999))))))) (q (q (q (q (q (q (w 0x1174266841f1b06 0x369c1fc80cf062a 0x29343708311080e 0xfe6201842b08fe) (w 0xc541888f1d0665 0x44c1fc8a2710de 0x258c1d543339622 0x17144e6836707d2)) (q (w 0x26ac588847f0bba 0x138c3ab8ae68757 0x3764508849513ae 0x1bd4468887101c6) (w 0x2c44e983ab0b32 0x1b84588847f0d96 0x15fc24740b191e2 0x11ac35886b50d12))) (q (q (w 0x15e43148da5174e 0xab415d89d713a6 0xe6c457815f066a 0x11fc5d583af072e) (w 0x67c5888513091a 0x27321d5c9ab0bba 0x1d04102851519e2 0x1bd434a869115ea)) (q (w 0x1f6c5068a27155e 0xc6c2ee83ab0fae 0x122c2468133077e 0xdbc48d88f10162) (w 0x26ac588833312ea 0x1a454189cc8757 0x101c4578cf10572 0xefc18d819f036a)))) (q (q (q (w 0x122c24681331b4e 0x11fc19989751236 0xeac4d586e11622 0x22141a08a8887f3) (w 0x2342201c6cb033e 0x33c071842b883e 0x21ec3e284030266 0xfe436582d50dea)) (q (w 0x5f4199897506de 0x113c20343f98756 0x1bb41b3826f14da 0x175c2e289d3139a) (w 0x26ac1d583f90bba 0x19ca137cb111236 0xeae5138a95194a 0x3041fcc3bf0919))) (q (q (w 0x2c4408688f10f5a 0x17141b389cc8183 0x1eb406089ab0bba 0xbe4060cb1104de) (w 0x4cc11380e484df 0x1a7c0ed8bbe81cb 0x35ac6a3840d091a 0x13444e141db86de)) (q (w 0xff424685130776 0x76c07984b31b4a 0x21ec3e886c9139e 0x272c6f788711062) (w 0x38220edc47f0036 0x2a24124833f051a 0xc6c6c9874306ee 0x12cc0998515033e))))) (q (q (q (q (w 0x289c43d87d106de 0xc6a1bbc47f10de 0x76c1bb80f31ad6 0x273c2c786ed1dee) (w 0x37bc43d87d10d92 0x272c199897504de 0x10aa0edc0070182 0x3a221bbc0cf18aa)) (q (w 0x67c2018a8901ea 0xa0c07983770266 0x263416a8d6b0492 0x21dc364836f139e) (w 0x2af443d87c50fa2 0xccc4ba8def10de 0x364a141c0c11396 0xeee10289590a2a))) (q (q (w 0x76c4e682830636 0x37bc1b780070036 0x272c199897504de 0x53439b41db8182) (w 0x3a40fd824b04ea 0x22bc4eb81b505f6 0x54c4a98349066a 0x4cc0cf83af1512)) (q (w 0x1b2425680d905c6 0x1eb457d887b0fc2 0x21bc513836f03b6 0xccc4ba826f1bde) (w 0xc8a06cc0c11396 0x159410283cd076a 0x7f477a8a24829b 0x258c1ea8af50d7a)))) (q (q (q (w 0x5344e684190dda 0xaec45781b511e2 0x254c67b83390fda 0x2a241348b090736) (w 0x273c4c6819f075e 0x1f8424e86c906de 0x21c4418887b0fa2 0x37bc4378a27157a)) (q (w 0x272c199897504de 0xfc0ed87ad0182 0x5342458132829b 0x76c3d680d9108a) (w 0x36619986f3044e 0x332424286a50921 0xf04226822b144a 0x7f425880630cda))) (q (q (w 0x37bc43d87d11632 0x1eb413780c11396 0x18e199897503b6 0x376422a86a50389) (w 0x18c1e8847f01c6 0x1f44478859911a2 0xccc1378def10f6 0x275a031c0c11396)) (q (w 0x9e420f814d956e 0x5f42018133019e 0x21ec3e2836f00c6 0x3044e5826f1bde) (w 0x25d416a81db0f5a 0x16640a640638666 0x4cc0cf84031322 0xdbc16a806306ee)))))) (q (q (q (q (q (w 0x37bc43d87c50fc2 0x272c199897504de 0xc6c0ed87ad0182 0x10442ba406381b2) (w 0xb6c1468c830c3e 0x351c18486390d3e 0x1f843e888311422 0x19dc43d88710946)) (q (w 0x1b241b78def1b56 0x289c0e740c18e06 0x21c443787d11422 0x18c58840d990f6) (w 0x7160ae87c880c7 0x3c4e685c90641 0x73e03189d51356 0x1d546f182a50d0d))) (q (q (w 0x1f342b185f10c52 0x206416e89cb0c82 0xf144b385ef03d6 0x8141b789ab1376) (w 0x27343a2831912ea 0x20c410a41db801e 0x1f243e68c8b153a 0x259c2f888191396)) (q (w 0x25d41b781db08f6 0x76e00789cd0632 0x3c41f787a30469 0xaec1b782050616) (w 0x76c4e98a5501e3 0x3c4e689ab03d7 0x18c4ea89d7039e 0x2b1a10ac063158e)))) (q (q (q (w 0xc644ea422b80c6 0x2752137c06304d3 0x47213ac06312ce 0x1f5c6818639082a) (w 0x2834446889b0e0a 0x36d411c8b0115d6 0xd0c36782d51032 0x1394327864304ea)) (q (w 0x9bc4ba836f040a 0x73c10a87030456 0x3c4e689cf131a 0x1f5a031c06313aa) (w 0x11fc68e411d8756 0x85602b8d2e839f 0x1ba4007847f0aaa 0xae017802a8457))) (q (q (w 0x12ba017c0530429 0xac01788450f5a 0x85603186e90dae 0x1b840588da7080d) (w 0x177418883fd1396 0x29340898da5062a 0x26ac77b847f0de2 0x8544ea822704df)) (q (w 0xf0c70784b084eb 0x1bb44e68765040a 0x12b46f48edf1b4a 0xac42287ad199a) (w 0x177413a82fd091a 0x26ac77b847f00c6 0x2754137897506de 0xd0470e4275842a))))) (q (q (q (q (w 0x4f443d88d10fc2 0x1ad42e280cd0dea 0x101c67884b3139a 0x246c6d38ccd0162) (w 0x9bc4ba836f08fe 0x1b2c03a88af0f5a 0x18c03988450636 0x27544d58ef704ea)) (q (w 0x17446d540b1842a 0x12cc4e589d70a2a 0x2c435286e10dba 0xdbc13a80730f5a) (w 0x18c4d5826f12ea 0x2c610a89d508fe 0x275c5418dd90901 0xad44578dab0572))) (q (q (w 0x154032806f00da 0x14c23f88c1139a 0x8544ea8c370a2a 0x15c2a7897506de) (w 0x15f2029c0b100c6 0x1f5c6818639082a 0x2c04506888d0996 0xb5440c823915d6)) (q (w 0x19344b386cf0686 0xdbc10280f109ca 0x26ac2e48703131a 0x2c444ea800f139a) (w 0x2c444ea8a5500a6 0x2c4413440b180a6 0x76c4e940f180a6 0x26ac2e481ea83b7)))) (q (q (q (w 0x3c4e680b113ae 0x2c60298b1113aa 0x27342de817103b5 0x26ec07b89d5001e) (w 0x275452a80b100a6 0x76e02989bb01ee 0x1e8a060c5d30181 0x8d425084a51432)) (q (w 0x7ae10285bd19be 0x26ac42285ef0955 0xae4457807100da 0x275400789cd03d6) (w 0x3c44ba836f0182 0x2c42b681db13ae 0x18c03289cf131a 0x2b1a031c0531376))) (q (q (w 0x14e03180531622 0x18e24183310199 0x1b61b785290bc5 0x252c67e83f516d1) (w 0xb5411c8249072a 0x1f143e887e106d6 0x9c0128a7c8163 0x9e19e8ed2804b)) (q (w 0xd2419d87910359 0xdcc3278a628183 0x170c102822e81e3 0x17b41098654835b) (w 0x141c27b800c83b7 0x1a415c8c8483d7 0x8562978c1a8427 0x15cc45482a10135))))))))) (q (q (q (q (q (q (q (q (w 0xf3c48285a519ce 0x8fc345409b8a5e 0x7ba117c65d0c62 0x8fe342868b07e2) (w 0x323c134c03b03ed 0x18b4164868e84df 0x1af404380330bd6 0x18ac248842d0916)) (q (w 0x4943708edf1222 0x31ec0de846d08b6 0x21e233800c8067 0x9d623686330d15) (w 0x2eec23e8c7b0019 0xf2c299800c8507 0x7b43168798851b 0x1bc039801883db))) (q (q (w 0x79c3cb8848854b 0x82c2a541e78c46 0x159a15ac3c701f2 0xa12013c0270a6a) (w 0x1642d585af07aa 0x92412f80e080b3 0xdb46ea8281072e 0x24ca070cb75034a)) (q (w 0x2fbc074425f8342 0x43422340eb81d6 0xa1659883108503 0x2aca11cc3430471) (w 0x1b2c47c88d90682 0x37ac19a84748593 0x369c24880cf0846 0x32171c6dd0a1a)))) (q (q (q (w 0xa3c47e42fb89f6 0x1e7c1ed428f9306 0x2244559430b8892 0x1b2c4c188fd11ba) (w 0x79e50881e68647 0x369a198c0e70031 0xcce17e847f0916 0x5361a183410299)) (q (w 0xdae5e1844f1195 0xdde3ac80b51ca9 0xebe47e88a11179 0x1824302860b07bd) (w 0xf3623089f4878f 0xf4616984df1581 0x25c3de85371d09 0x140d8811f08d6))) (q (q (w 0x11245c98b52823f 0x1bc41c1819b0542 0x3c843c0419b8226 0xa1c42741b19752) (w 0xf5618a8980850f 0xee44f086d115c2 0x75c6f143ef98b6 0x2a744f08a7f0bd6)) (q (w 0x2b7c57087d90da2 0x36845d086b11302 0xd0406d801907de 0x321c47d847f0352) (w 0x125424883f5819e 0xff646d847f1a9a 0xf0c56f836f0885 0xd0452684b11302))))) (q (q (q (q (w 0x644b189eb07de 0x11fc0d4834101b6 0x33c64388fb18ee 0x27ec6a684950922) (w 0x11fc36e88db07fa 0x100e21b89b687df 0x11fc06d89630031 0x353424a8403080f)) (q (w 0x11fc1f783fd13f6 0xfbe6f284e30dba 0xd0456f80a315c1 0xfbe19083ee8147) (w 0x6bc24a86a50a99 0xff623f80e3021a 0x6220ccc9f11f6 0x29b407686ad03ba))) (q (q (w 0x4344b184951b4a 0x108e376847f01c6 0x138c64f88fb0832 0xfbc4ff84ed11b6) (w 0x10662f4858487df 0x24f21f7c32107dd 0x4ca215c3e9089e 0x2604089849916b6)) (q (w 0x6941cb836506da 0x108c1fe442d8686 0x6ec21688fb07fb 0x1f643d289871172) (w 0xec44f085d51252 0x125424986ad0dc2 0x11fc1a189b701c6 0x335456841bb91b6)))) (q (q (q (w 0x38c46a442d83be 0x117607188d28887 0x22f223ec5371a15 0x117464f847d01c6) (w 0xec40678443085a 0xd0c0088a930396 0x13b40dd8005001e 0x27ea0ddc3ef09c6)) (q (w 0x17542ed89e10856 0x137432288fe8903 0x2a74430834b0ce2 0x118461c87d90fba) (w 0x17240d483410576 0x1a3439e89808697 0x11fc64388fb08fa 0xec421689e10352))) (q (q (w 0x27fc6f288db0682 0x1244067840713d6 0x1b7423f84951a9a 0x6ec4ff83ef09c6) (w 0x321c23e88f4891f 0xd040d48a6513b2 0x2a4c0e583b10886 0x1415d800f0022)) (q (w 0xfbc2718bf90887 0x1266247800f13d2 0x224c3808a671cb9 0x398c67d88690e5e) (w 0x145406785b50be2 0x2a4c0e58d4f181a 0x1d14369847f0022 0x27b424c8005001e)))))) (q (q (q (q (q (w 0x3c0dd83ef09c6 0x33c0e54499891e 0x172250c48f09c6 0x1fba02ec8a50d36) (w 0xc644bb44a389c6 0x1324275834a894b 0x11f476f88ed117a 0x6b402e824f094a)) (q (w 0xec400885150576 0xf0c6d2839f1526 0x6437481111a5e 0x11fc6a781cb01b6) (w 0x277a02ec00509c6 0x321c21688f908fa 0xec402e88d90682 0x1427180111526))) (q (q (w 0x6ec1f784a10946 0x160a02ec499091e 0x343c35b8de304d2 0x9a6251848e849f) (w 0x234c16a82050a71 0x11ec18c85f11cca 0x4b4606434b8cbe 0x4454985f108fa)) (q (w 0x4b6002834b13c6 0x33c3518f0d0859 0x16f454981cb0762 0x9a409683190aca) (w 0x123c0dd83ef09c6 0x93a02ec05d0932 0x1d1436985f10c52 0x59e0b389cc825b)))) (q (q (q (w 0x6ee36783431425 0xeaa127c1df14ed 0x9a61b78a0d1d6a 0x29520f8c1f10061) (w 0x11bc006434b835a 0x2f1c74743ef88d2 0x9d2237c2bb1a3e 0x1c4412c865d058a)) (q (w 0x95c1c5855d045e 0x109c006862f08da 0x27443a386d3001e 0x6b44634275800a) (w 0x3b7c1de448f91b2 0x1d1c3e589d11526 0x239a13ac275077b 0xdbc1ba84998632))) (q (q (w 0x1454298819f1976 0x3423685570ac2 0x109e213874b041a 0x33c76f842d13bd) (w 0x72c297852b0762 0x72e00280111526 0xc64250cdff11cd 0x72c0d68d1f06ea)) (q (w 0x72e38184270dd2 0x14bc2958edf13b1 0x27a40088a931a92 0x224438184270396) (w 0x14c00782751412 0x138c2518321000a 0x5b4141401180ba 0x5b62fa87670e92))))) (q (q (q (q (w 0x14541e1829f13c1 0x2e842a788fb0ee2 0x11fc37883870232 0x298a08cc9fb1b8a) (w 0x1abc27041cb944e 0x66a13ac48519ca 0x1d3439b83570432 0x1a3435c86ab0d82)) (q (w 0x33720cdc005021a 0x2dbc4ff827914ae 0x65c1b280cf02d2 0xc2c17484351be2) (w 0x7a44c081d30892 0x1ce44fd82bf0336 0x388400688b908da 0x156c2ac8b8904ea))) (q (q (w 0x6f42988573021a 0x5c0564169800a 0x25542ca82970102 0x283c15688b908e6) (w 0x26dc11d87d9072a 0x247427489ff0686 0x125437089e11bca 0x6f41ba847f01c6)) (q (w 0x32ea040c16911f6 0x61403a88b90346 0x14bc29580ed05ee 0x37944ff87030a2a) (w 0x68c12840ad86ea 0x11cc4c080f31172 0x2b42ac8a4d16f2 0x12541a186a50102)))) (q (q (q (w 0x11fc6f280e313fe 0x2b60b488fb037a 0x1ddc2ad846d052d 0x2f2c03b419b8e92) (w 0x17405689d483d3 0x1d32056c01109c6 0x2b406382519bca 0x4402e89d509c6)) (q (w 0x16cc02b8076818f 0x26dc0ca81330ad2 0x198406789e11302 0x2cbc0dd8d4914d2) (w 0x1bb46f289ff0e06 0x19043218a2713d6 0x6f45d58aa70fae 0x62c17b83750a2a))) (q (q (w 0x5a447d81a3052e 0xafc271805d13aa 0x2b44fd80c71172 0x281c27940578022) (w 0x19245138a670e12 0x26041cd8aa70fae 0x68c15f8057062a 0x10241ba80c71172)) (q (w 0x26844f98515052e 0x27540b488fb02a6 0x2b44fd84e300ba 0x9442ad40578022) (w 0x138c02b80ad037a 0x15e008805d13aa 0xb7c37b82150019 0x197411f40ad8e92))))))) (q (q (q (q (q (q (w 0xcc1c584070e22 0x1d2436e85f51b8a 0x66c2a9852b0a5e 0x1405682970c5e) (w 0x2b414b82570aba 0x1b4457089808067 0x3b7c4f589e10232 0x11fc3ba8d9f12c6)) (q (w 0x684295852f0682 0x22e2063c53111f6 0x35e40cf82ad00f6 0x1f5c42d8397072a) (w 0xdbc13484490c86 0x260425889eb0806 0x26dc0888c3712c6 0x11fc3ba8a4d1b8a))) (q (q (w 0x31c4fd83410dba 0x1ee46d803310c6 0x444ea805709c6 0x10ec06a40c780ba) (w 0x289c0c48d430e86 0x34c0ac87d70f1a 0xdd473e867d01a2 0x145429888fb0342)) (q (w 0xd044f9805d13aa 0x31c4ff84ef0d9e 0x356008805711b6 0x69c2ac84731171) (w 0x29344c08b29033e 0x27544f984e301aa 0x236c06389ff00ba 0x135206ac01100ae)))) (q (q (q (w 0x14c414b88fb06ea 0x4464fd83410a2a 0x156c4c0819f1651 0x3543a68111149a) (w 0x27cc27180c713fe 0x444ea805711b6 0x14bc2ef401180ba 0x13f400640578a56)) (q (w 0x30ac4f0405d8a1e 0x3560028258818f 0x1120acc0050eb9 0x1422c4045800a) (w 0x62e00283808313 0x21420cac00505c9 0x1454f41bb800a 0x8fe002856e842b))) (q (q (w 0x1702128c0050589 0x1424b4257800a 0x186002806084b3 0x7ba082c0050209) (w 0x15c0564005800a 0x50c13840ad8a06 0x7be23f8da514da 0x101a138c23f0031)) (q (w 0x50c13ac9b31a9a 0x11fc3768da514da 0x39c136429f821a 0x9a43eb8ade84db) (w 0x27ac1a083151302 0x27ec4db88db086e 0x21841e642bf93aa 0xafc15d839d0fba))))) (q (q (q (q (w 0xd040d489eb086e 0x27544fd89b711b6 0x1b740f7829e857f 0x2ca447d89ff021a) (w 0x1bb40d489f3190e 0xf5415f89d511b6 0x260448489e083df 0x145425c8a4d04da)) (q (w 0xe743ef88270a92 0x118415f81ef0576 0x6a44fd8011136e 0x7be4ea88db0682) (w 0x27fc03dc50300f5 0x27ac0f789fb081e 0x684220429f87aa 0x29843ba88fb13fe))) (q (q (w 0x1bb4008847f12c6 0x7bc14f83151302 0x27fa14fc22711b6 0xcac52681110232) (w 0xa7c46d81ef13d6 0x4443ba89fe8233 0xa7c08c8a4d071a 0x1ec2088c1ef11b6)) (q (w 0xf842a441198fea 0x814332869705ba 0x1f3c413851d0b92 0x9d20f7c37d1032) (w 0x9c213ac47f1d96 0x11fc4b1842b04da 0x75c0a58de284e3 0x6a405182ef0a2a)))) (q (q (q (w 0xd0456f87d9153a 0x344069830c8297 0x17ac0a540d385aa 0x2a74069890b13c2) (w 0x1f641058209141a 0xdbc56f8afd0fae 0x26844f9849d190e 0x6a416a83410222)) (q (w 0x27cc594414b91b6 0x15ac0a542098352 0xb541a0820913fe 0x9e20a5c8db0352) (w 0x82c3e887c501a6 0x2b9c57581a1111a 0xb541a0836f1652 0x127403d89ff0d9e))) (q (q (w 0x236c4d089f30022 0x52e4f5814b13aa 0x23ec23e842d13c1 0x321c06783b107ea) (w 0x1b741f684950922 0x11fc46d83410222 0x6d45184209800e 0x29b41b288b90f52)) (q (w 0x1b9c47d8a1508c6 0x236c0d489b7190e 0x1454697805b0442 0x11fc6d2820913fe) (w 0xcac52686f10226 0x27544f5814b1302 0x8260a583d480b7 0x9c44628a6d04e9)))))) (q (q (q (q (q (w 0x23ec36e81fd021a 0xb54376804115fa 0x6a402d83410222 0x27fa110c8db13aa) (w 0x27540d489f31652 0xf54110c22111b6 0xa7e02d81110bda 0x17944f082671e11)) (q (w 0x236c1a081110442 0x88614f805b13aa 0x34bc536844504e9 0x23ec36e8a4d04e2) (w 0x236c1a081110082 0x44c02d86ed13aa 0x21fa133c2211302 0x15244f0848107ce))) (q (q (w 0x209c1d0827114da 0x222c47d87c51066 0x2b9c020888d110e 0xd044db81110022) (w 0x16c37688db0352 0x8844c08113053e 0x99c4ff86cf13aa 0x27fc18f88fa8083)) (q (w 0x27cc23f807b14c2 0xc544c086ed11b6 0x28f202dc0410412 0x27fc0d083750d9e) (w 0x441c3807b11f6 0x260402088db0682 0x26a0a5c14b00f7 0x1d240198e570ca6)))) (q (q (q (w 0xce0a580410222 0x44432f803700f5 0x27fc0a5858f00b6 0x147408b40338066) (w 0x121c12b4041834a 0x4f405c405b8a9a 0xbb4152806f18b6 0xff418a81330a1e)) (q (w 0x327c47d81af021a 0xcc6f280e313fe 0x434378854c80df 0xc4c47d8981035e) (w 0x38c23f89ff193e 0x1ee4f580331bca 0x1ba02dc6f100b5 0x27fa037c9d500f6))) (q (q (w 0x26e207807b9bca 0x2e607c80f50eb1 0x6c2088cc9f00f5 0x289c4138abf1a12) (w 0x241c3eb87df0c9a 0x14740d282b91756 0x26c4c0411786ea 0x27ac4fd8033062a)) (q (w 0x4cc2538d0c8137 0x6f40b4810d1c3e 0x2dfc152413d8066 0x14c42b9813d0892) (w 0x1bc01981bd021a 0x52e0c28032827b 0x52a0cdc50b0335 0x22e403a81bf05ee))))) (q (q (q (q (w 0x260400884410346 0x6f40cd89ff062a 0x4f40a5c8fb0066 0x2ee204dc06f0136) (w 0x1424285898f0e9a 0xcc0de81690ae6 0x260408986f119ca 0x27ec4f5809b035a)) (q (w 0x2cc403d413d80de 0x23ec1ba83ab0fae 0x6b44c08113027a 0x26dc4f585c90066) (w 0x2fd203dc09b13f6 0xd941138395023e 0x387c297810d075a 0xd0c573888d0fc2))) (q (q (w 0x1b3c04d80810022 0x6f403d819b13fe 0x16a08fc03300de 0x206445c89810226) (w 0x47c47d83751756 0x2b9c44687e10fa2 0x339c1a186cf1a1a 0x66c70f89ff0a5e)) (q (w 0x4404d807b0102 0xcc03781bd13d6 0x1be28e882a80b7 0x4342118da50ce9) (w 0x31a03dc47f0dda 0x26e24a891d0dc2 0x11fc2118da518e9 0x16c01986ed14da)))) (q (q (q (w 0x44447d40c7821a 0x31e01989d5018e 0x1414071847f0135 0x26e0638033037a) (w 0x9e2088c3cf1c3d 0xc143e280f90842 0x1c8c0cc87c9111a 0x18540c382d506da)) (q (w 0xc544f085cd1302 0x23ec1a1809b0dc2 0x11fc03d89ff092a 0x446f2850501c6) (w 0x27ec01989b702a6 0x15ca03dc05b018e 0x16c01981690222 0x2b9c50f8b308137))) (q (q (w 0x52a088c34306ea 0x26e063807b0136 0x241445482a1043d 0x194c1e7852f19ce) (w 0x26c0408e1f100a 0x16c01980c700f6 0x34bc1928db08067 0x23ca02dcabd144e)) (q (w 0x1404006407b870e 0x23d202bc52f00ae 0x1ba040c6cf0222 0xc84019406f86fa) (w 0x6a442587828137 0x376422188d50286 0x31e23f86e9001e 0xd0c381815d0fb1)))))))) (q (q (q (q (q (w 0xdbc06389ed1662 0x6b436b847f001e 0x16a063c00f17f2 0xf34473885b021a) (w 0x1ba400789790082 0x2fe4063831908c2 0xd2c4e64041801e 0xef2020c00f0082)) (q (w 0xdc44c7405b8a06 0x522063c5731772 0x11fc02d8a610102 0x36ea040c6e9001e) (w 0x47e1b783430472 0x202063c1b7018d 0x44019809b035a 0x1b3c08884988103))) (q (q (w 0x11fc02d8a610292 0x4741cd41118dd2 0x4f602b8a4c823b 0x26c02080810221) (w 0x2362020c0110066 0x28343eb8d691bca 0xc4c10289fd15ea 0x20600789e905aa)) (q (w 0x204088c31912fd 0x1b3c08f408193a6 0x4402d8149023f 0x20408880330136) (w 0x10604d80330082 0x3c4d781ad0a8d 0xcc04d8041136a 0x14740d2808a8083)))) (q (q (q (w 0x1ee03d89ca80b7 0x8ba040cda51365 0x1cd4212855d0152 0x18bc15e812f0922) (w 0x38c007874507da 0x28a045c6d71b4e 0x26e4c188dd0352 0x594238807910a5)) (q (w 0x164c46388a70352 0x1f0c3ec876b130e 0xc64448809b049a 0x369c06780e30116) (w 0x369428a84490026 0x36c469781cf0456 0x1ba4007847f0dae 0x1e636c810d0642))) (q (q (w 0x22e16e86971601 0x12cc25a85150786 0x27b204dc20505aa 0x321c46a40a9806e) (w 0xa44469414391ea 0xcfc19b8341107e 0x81440c8afd0f9a 0x231a0a5c2d506de)) (q (w 0x50c0a588e7190e 0x11ec18c85f1021e 0x50e23f800f1bb2 0x7ba0a5c0a912f1) (w 0xc4c47e89b9034a 0x239c64f898282cb 0x50c18c814b02ca 0x1e4190865f001e))))) (q (q (q (w 0x3c3a580c680f3 0x50e03c80530db2 0xa0c095812f0101 0x1ba410682cb0e96) (w 0x26a040c6d708fe 0x3c244e5826d0f5a 0x25d440c87c9153a 0xc642e48375029a)) (q (w 0x2044d589cd11e2 0x50c374800f08fe 0xcc020832100f2 0x389417540118022) (w 0x106353849a8067 0x1e62b486e10831 0xd8204dc76d0739 0x2341c9871304ee))) (q (q (w 0x237c38f4085810a 0x271a0a1c70315ce 0x22a0a5c0110652 0xb541e285c9040a) (w 0x1d7c01487428117 0x344025870b144e 0x32ec3eb81e503c6 0x94c0518e7f0f06)) (w 0xb540d483411ad2 0x14c6d106de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6287809451249984112778050709659667),(2,132503634845736),(4,66498963746530484617977989),(5,120960373202996),(6,14631420108),(7,2040039),(8,14429388853),(9,119860593524871),(10,170161290184098419232895415117967981264925),(11,7674638256168252833927),(12,9798992004),(14,14362280022),(15,968376734893375635),(16,9335079445721493610551),(18,11363739322896838205445),(19,567642165837551512717201293312263805304852),(20,262473817284537612617476644893),(21,134154848116869),(22,14161658060),(23,135254359744647),(24,8560081975006121230376),(25,614086269680406192556596142200),(27,4612190477664437837865),(28,1387172460864380948),(30,36876296250373396186456102),(32,16846127252),(33,7261984144513478249273217291558953),(34,67103500272163014149587092),(35,139104864624713),(36,72846340956972236466946222),(38,34437981677158856682044701371188981195689297256478),(39,130868802688602808906743815),(40,623986461795815583985099784252),(41,1835104),(43,1031448024693031127),(44,609136625549358437523426361487),(45,34155991781797498141876255),(46,14832746653),(47,9076694405056833142919),(48,626470506219318860588716105780),(49,623996137740766977596052373651),(53,8744788131264694026292),(54,520014601475674350428272433239550065082423),(55,29319845686882528951263254),(57,9195003944),(58,9731907624),(59,648593671881523241),(60,1062976521021718568),(61,8412683672143465807902),(64,136905372737751),(66,623988883263214838115229401141),(67,1085491219885859020),(68,963856090553565245),(69,255044061059611546101637095465),(70,8080394567646874599564),(71,562997786203914271),(73,391843407708020765),(76,1013423726283423879),(77,34156139369251541187166240),(78,125908846616709),(82,1860053720004730927),(83,1139547059528859721),(84,76170812642454781450166313),(85,93091568025197764837515309),(86,1139543212245655767),(88,8782570592510031752319999442067503),(91,1711436585998581820),(92,14647012062339440762884),(94,1013431975908974737),(95,1157563659410702432),(96,2535563672761257684329552113025040),(97,14765072517),(98,995364245246640188),(99,9445768917363275260063),(100,1491011),(101,4259608409325809424113534427723648318952554540),(105,51509329287318229683933761471288352774),(106,12483674284),(107,37783101327077308130410554),(108,113945870689156467240919062),(110,134155519369363),(111,103365100068916),(112,6491138628033189263891671728586783),(114,74960116151608251987828777),(116,9002857882567748780084),(117,604181237028121879175312220212),(118,119860593139845),(119,10537312308),(120,210015110357039),(123,16979533911),(125,419247151880939454853230208444748456411142),(127,589386673847065438610858651662851745628200),(129,10671546500),(130,1013410531606822940),(135,86871888371745),(136,136905304703030),(138,100615985537171),(139,17614360272527486788475470617101197329),(140,1553800149451784236),(141,557130448407167381323044233351),(142,532359555780381658449290068000),(143,563000534647611433),(144,4612231017761222754364),(145,4612172457767900258321),(146,1153054010859290769),(147,16912449588),(148,15053020597939398524959),(150,626472924403035518565576253481),(152,562997784928837649),(155,1753254225954763819422961832527388271059811970501207703556),(156,130870721258093759498199066),(157,1441205210763829265),(158,1031448024357462199),(161,63140865388218089612342069223534067740),(163,15101288500),(164,138555177050236),(165,136347495702581),(166,1008924520473927733),(167,4464580469338767859729),(170,767590832227174784947643146293),(171,4612194959273832652820),(172,77380587633869974691758132),(174,1032515744987199169631195947061),(175,4612231011161065381917),(176,1013430326641557663),(177,31434764813860839572635665),(179,1139537160098857056),(182,1139543211977138333),(184,508963389520142377),(186,74357940935334443680751763),(194,123705595445384),(196,8191322755906690662532),(197,105015642783903),(199,563010430252261398),(202,626473226191728011716364329117),(206,127008492937366),(214,508963386433118249),(220,4501473984978004402223),(221,67102135271649454511538321),(226,770072456658698551352581611573),(227,563016480653221929),(228,623994324093756107127457480757),(229,227057540644926),(230,4612231013362907389981),(231,1108011966599970950),(232,563012079519703060),(233,126457864577158),(234,2150173131189928875084353894891550),(236,89464532510094128935411720),(237,9076883578784056729640),(238,7932901679850490855571),(240,846774597487591476),(243,69288544883580419532083462829903224836),(244,609136625549358398486132850729),(245,139103322218702),(246,1085494519158644776),(248,70126146939159054117806120),(249,562997786203906077),(250,1062975421308510260),(251,774709854475821097),(252,4612208486565724553247),(253,1026915284114505769),(256,8523251546600273862791),(257,114859316620756203868667949),(259,495453140528062502),(263,10847144907794660253702),(264,113945870729688861538443317),(265,89464975227459294124646417),(266,968382234062151812),(267,16644833367),(268,8523220018653901873302),(269,614087781022175126995348471881),(273,126457663250599),(274,1035927981531652230),(275,136351656091689),(278,93089501958333012635713545),(283,1085494519158644788),(285,126035128835747217416822825),(286,76473450434696399421382742),(287,1040457422702567571),(288,114859316620747407909888029),(289,324019664058660849744756598649266803591941090615377926),(290,1769972931565568044),(292,1396149973036736519),(295,2109620684732819426875193728163857),(296,132503634845841),(298,4612231017761222754396),(299,7785233146720233341073),(300,120955272724532),(303,4464580469339237638173),(304,136347495350324),(305,9445746396615620681873),(306,11363685274753373151252),(308,124829523484126096805781557),(311,42540427889220429376047691204699529257),(312,9150670555079096590456),(316,1387177408398270484),(317,12684795956),(320,968361340992364677),(322,11806740434632982380585),(323,33854018585804027250221100),(324,1139543211977130070),(325,128462463042699176935047215),(326,9445746398264686805151),(327,93701048998888912575701014),(329,15237519568273140015145),(330,532350791068189452387303727135),(331,9150598493086072537208),(332,67102098400679855119319182),(333,117653515976756),(334,139104395993247),(337,1153060608130425020),(338,9799016488),(339,1013430876330254481),(340,9335079445721493717047),(341,2213857015964260098077),(344,175925014814737),(345,9335079445721494503510),(346,113945095885357028787609607),(347,86869539561502),(350,140754468610253),(353,2535581007851997329148947311476765),(355,4612231011163414388767),(356,594258977182786457935903383605),(358,132503030603816),(359,519972228317351984283084773371408185507884),(360,100063679094838),(364,1026906485068472348),(368,12550823988),(369,762647537982202780117746769973),(374,74960116151608252793233461),(375,1387141674136010772),(378,68177841807432),(379,1117010915222388856),(380,1026943868463816800),(381,139103053660364),(382,2007092),(384,16443547700),(387,31133566489225747199598633),(389,69521425910060841983803551),(392,1499188),(393,4612149942519012433961),(394,1499176),(395,85770027851804),(397,426024),(398,7564011834922329342097),(400,2039848),(401,623976791754497881188537794613),(403,130870721258093759498174490),(404,16643792983),(406,13758783636),(407,1153045214564819104),(408,10000416902),(409,14430085172),(424,125907839983764),(425,9002853371271070253108),(426,981899631557910660),(428,9335083923479846879284),(429,139100905775156),(431,135254830145734),(433,15101100189),(435,127008962027560),(437,8892312540954833526825),(443,4427117198303550143053236998074961426319982596),(445,139104864895063),(447,1103502868676247684),(450,16710942792),(451,123709488029855),(454,127008022913159),(455,1153045206041075745),(457,8080520668986331078804),(460,117655798030409),(463,67),(465,123157517115446),(466,11400650854033223303221),(467,113945870729688861538500661),(468,108311694327940),(471,114857250734057430752600094),(473,85770027933724),(474,107598678045244540498288645),(475,123709487816756),(477,113949191143622678745112617),(480,125358017388676),(483,25636462678),(484,3984960646211910934569),(485,1153045214363123871),(488,115460348697398782632640563),(489,15369732229),(491,126458200178887),(492,126451958202465),(493,126457663250566),(494,126458200121478),(495,7181353014),(497,1139543212379906212),(498,13909313462568936202281),(500,1085494519158989007),(501,126458870571110),(503,123709689569425),(504,1117020816129425449),(505,14765670452),(508,125908510875700),(512,34437981677158856682044701371078282716848530464798),(514,36574286156395324872400913),(517,11363649242107862130708),(518,767554863178799545422083964932),(519,563012082740944949),(520,14020088513050675093573),(521,33854018585813373099032620),(523,7748182559818210247609433146638380),(525,210014909112367),(526,1117015317967151224),(527,11363739314100409442324),(528,166648580919173126),(532,86321730297989),(536,1387177408666705956),(537,767541564736520356420810629141),(538,999917325514866823),(542,9335137995816192131278),(547,716154814057291909),(548,15436669071),(549,68623930846069044266434686893735526430),(551,1085494519159013581),(554,9003038044147848290452),(555,262472305979671133941301526556),(557,15101173893),(558,125354325606428),(562,123155906691105),(567,55011954526605002408427561),(570,1139548160517578940),(574,1031446924644360351),(580,1139528363938881564),(581,1220660),(582,14430011444),(583,72542264494338751034892316),(585,14765555860),(591,1139528365683712054),(592,9076811512390971998238),(594,136904499298358),(595,118211392823431),(597,15302025268),(600,122060220711062),(603,2535603292889062655211326757535792),(604,1080990919061856388),(615,139103322169396),(619,549490835612499999),(626,4501501007125658656809),(628,138551150108725),(634,544994935452770372),(636,1711436586065633325),(649,14765711412),(652,16710942774),(653,1099003663337283716),(666,33853944789819433645621292),(674,563003283426680870),(675,16710697014),(678,74357424376962979982393492),(680,9003024538842631905413),(697,123709488152735),(699,945824647734861876),(701,139102583201864),(707,1062977070777794724),(710,37783396443427600794378269),(713,5755947152634022387765),(715,1441220602986995729),(716,544992733073498141),(718,623988277066311086771828523061),(719,123709756670111),(720,563016481458937918),(728,134703866224772),(731,544996034964021289),(733,1720550987905073199),(742,9150666049822886010953),(753,2535600815799799992403616084770876),(755,5111711973283449530799767854121013),(756,128108608659496),(757,132506789388328),(762,139103322169492),(764,604184865318429929678664278057),(765,4612231010613457305641),(771,69517404073944176476626992),(774,11363649242107258052628),(776,14905446623357811671084),(779,115465624150917801633890374),(780,4611965271844411719712),(796,114859759342613977125863469),(797,626473226597592412882832957588),(799,633901471333153050184327495877),(803,8486502191235196960902),(808,1117016417478754424),(812,131956831363177),(813,13909408043659810168880),(817,4612208486565389139997),(822,123160269267102),(827,563016481257619518),(830,1441185969176043549),(833,9445872513349783945436),(844,89464237222577361335427080),(848,13208377720715449483334),(865,127008492937414),(866,100615448461398),(881,124825428261902436262141993),(882,1842040974185308206),(885,1153045214430208095),(891,1153060607929049303),(892,37782732306600500635443232),(893,37782510945682611237027871),(895,14362091606),(899,4612158951917290430496),(902,8301967182756440096913),(906,968354193227153462),(908,1139547610292166804),(909,1553778156534546436),(910,990907380433846404),(914,563016480854868028),(936,8377402720568368475406257415856166),(937,126035128849273409461723177),(938,3481897),(939,1135028608575184949),(944,3318039),(945,1387137825308483604),(946,36573843430019112808931369),(947,1139543211977138364),(948,138546787590231),(951,1099006416277250196),(952,9335160512714548895894),(953,2213857014314522877974),(958,1139532216121892960),(959,210013029621791),(961,2287643992258695634966),(963,1139547611030364308),(965,135254360244371),(967,3547423),(969,999917328803684502),(970,118211393142943),(971,3252517),(972,1085497268072390820),(973,3186983),(976,9076870068535266394247),(979,3449129),(981,3547433),(984,1783483730447679532),(986,1842030525603495980),(990,72845455256526777952116878),(994,3547445),(1000,3547447),(1001,14942340130748496445506),(1002,15385134060406556999730),(1008,3547457),(1013,100063679012918),(1021,3318105),(1022,59847953106111429574983815),(1028,103669226418631032005124134),(1036,11437445230550093045801),(1037,123709890871368),(1039,8117346605888185802900),(1040,963850593599782998),(1043,3514721),(1048,3416421),(1051,8560329705974398599375),(1054,3449191),(1055,3481959),(1063,33854018585804027250196524),(1065,936836143399403655),(1066,13577366650332836864017),(1072,3481969),(1075,134155116716180),(1077,4464634540573118038048),(1078,4464580473187998277652),(1082,1153060607928795284),(1092,36574286156368385428193288),(1095,3137845),(1096,138548934582325),(1104,1711436584387518493),(1113,176477455179807),(1125,125352446599209),(1138,1035927977974374454),(1141,118207634505758),(1147,9003096605238333579460),(1153,4612235521360111583261),(1154,72846562295392469364818062),(1158,1035913684323213340),(1159,419247152002633912475140212974033521770502),(1160,125909182554260),(1164,16443285645),(1166,8117513251718782230676),(1167,122115601602514899060604972),(1168,8117513236325418041405),(1169,74054454800065657444663443),(1170,175925887369263),(1174,134154512572549),(1175,76171477234214174658781344),(1179,130302598029444),(1182,1117012568181407864),(1196,113949449821387974007775273),(1199,136353803935830),(1201,127008023134343),(1203,2039860),(1204,4612208495364099522620),(1219,1441205211099373585),(1221,1396163716932059167),(1223,1035947775090065607),(1225,562997785868541983),(1226,1139537163924217958),(1228,1139536064412590180),(1230,4464634540572312592401),(1231,563009330606374944),(1233,1116972980930379896),(1235,1396163716932083743),(1262,940927521757207830731604533268),(1267,13577312604388730732585),(1282,210015110283326),(1284,138555176222816),(1286,3383607),(1288,3416445),(1293,1116968033195065393),(1296,1153060608667254932),(1299,3383679),(1301,126451958202455),(1302,4612208486567536721951),(1306,126038633730647414276530217),(1311,936835043887792261),(1316,1013397337400311944),(1317,176479804309566),(1318,14899929271),(1320,2548021),(1327,131956697145449),(1328,1108009217821393055),(1329,210015110414398),(1332,210015110283319),(1334,1108005919286091926),(1335,549499631839871008),(1338,85769960357916),(1340,1121531563320606945),(1342,11363739315200122454036),(1345,31435871586983913246162952),(1346,136349442048052),(1348,4464634540573252354080),(1350,125358352932996),(1352,604184563050077046374523355284),(1358,3416373),(1365,88512699531280),(1374,3383655),(1375,210013231210558),(1377,4612100382582146072598),(1381,139103322013844),(1391,1441205211099488285),(1392,4279914871318385000468),(1395,1711436585662906428),(1397,37783211921946417083858982),(1402,170427993702438),(1403,1031448023820116116),(1404,1153045214430617760),(1405,1720513060794449982),(1406,270246217567748128),(1408,4501428926438655279142),(1409,15033376855),(1412,175925014896672),(1413,11363716799950899028004),(1417,67102098387169056237207694),(1420,170427993727014),(1425,8855464076159572877366),(1426,14362288225),(1427,35061136435334504106983456),(1428,4612163430228015972381),(1429,633898146676441616215547707565),(1431,4612235516959112167456),(1432,11806479219254102499369),(1437,4612194980714644955184),(1439,108312969494662),(1440,968374535534575763),(1441,9150296695277598728215),(1446,4612208486565724741664),(1452,210560637960240),(1455,8117414157133750182035),(1456,62870636653085369849487502),(1460,3568538478916780642101172875009921033351348230),(1461,4464634540573117906975),(1474,2287643989510319243286),(1476,8302025743298712887456),(1480,1819512527668027438),(1484,9150611947252722769961),(1487,1040455223410835663),(1491,131406069620886),(1492,33551491928950896100589612),(1493,1441185968370737169),(1498,1153045213624926303),(1499,9445818456959444705440),(1505,126451958226985),(1509,9076843046387410083975),(1521,1153045214563803169),(1524,131951059410985),(1532,131956831232041),(1533,1153045214429700129),(1534,5387052824449145184297),(1536,210015110225951),(1537,1135007172124975158),(1538,1135033560404377661),(1539,138548934672445),(1540,131949516365865),(1543,8855464076159304409142),(1544,1026907584580100126),(1545,125352446664809),(1546,1026920778719633462),(1548,138553766912117),(1550,309519165997544756919495245870),(1552,100066161918015),(1555,1135032458745421929),(1558,1153060608666992797),(1560,11843278096073809510436),(1562,270246217769156630),(1563,122060220211335),(1564,1441214007192395808),(1570,1117018059497611305),(1572,596749970605233053198351302801),(1573,11843354688055209811990),(1576,108202698242201285109932073),(1577,1720435537305067551),(1581,9150589481488032718968),(1582,614092616356500735821922615416),(1585,1139536065151516876),(1597,1153054010859167904),(1601,262472003526792244406432153644),(1603,53329870970909),(1606,107598678076773038438522948),(1613,175930249535520),(1615,68725986730015),(1620,76171329655755785660235924),(1625,981902380337037398),(1626,11843278096073809510408),(1628,1441214007326769193),(1629,549490835746947104),(1630,49186425787276915460773513362661474312),(1632,609134207402548785087855706262),(1633,117653515976744),(1634,74961333834901890245099640),(1635,257513593355233567821487407121),(1636,1008928926910234782),(1638,1099003667498041476),(1650,1108009218089869462),(1652,1139537163991171100),(1653,31132127499066211769253910),(1658,72845455265533977341075596),(1659,1441176622521909277),(1661,130307430326404),(1663,7674638256168252850309),(1664,9150566960191495512184),(1665,1711436586065690677),(1667,4219253766397522424581977686638737),(1672,123709488226439),(1674,1044961022799061125),(1679,4612194981814290841641),(1681,31133566489232894025179177),(1685,9003096605238333579428),(1687,135254360244374),(1699,170427993702422),(1700,563012082606710825),(1714,4464634540572312592413),(1716,1441205210763927581),(1717,170427993726998),(1726,716158662347915399),(1727,175925887426608),(1728,77379554422519023688474774),(1734,122060220711095),(1738,1139548160517439645),(1740,139103322128532),(1743,139103322169540),(1745,2287666511357552099350),(1746,1108003719927685270),(1747,134154513129620),(1749,563016480854884414),(1762,139103322169477),(1770,1441205210763886623),(1772,16980263069),(1775,8892344050210917433480),(1778,16980304029),(1783,206716307046501),(1793,1693422187489140777),(1797,4464580491880165728294),(1802,1116980128896811128),(1807,9150598491985956544632),(1808,9150598490336890331256),(1810,9150598493085333971064),(1823,227054990057503),(1824,125352446558295),(1826,74962293160180313788874872),(1829,15348154995619142377510),(1844,419247152002633912475140212972383449022470),(1847,9445872500154771439775),(1855,423371354012958752),(1871,9150242665829321703544),(1872,77380144830929271837294767),(1881,126459139006569),(1888,16979828883),(1894,139103053660188),(1896,1819512527667970077),(1901,9076748448252361490582),(1903,125908712800453),(1906,125908243038405),(1908,7674732831760427630725),(1909,68916446482411162749247630),(1910,139104395993248),(1920,74357719596934552620417159),(1924,11363649245956488470569),(1926,819740898182479925),(1932,9445872513350387933409),(1935,36573843384974869593858077),(1937,166648580784930822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695335 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e3818a4b0509 0x244068c0db0661 0x1c60388e9e8123 0x341a0b2c5eb03e1) (w 0x244057416988d6 0x2be08581b50266 0x2be415e8e2108ed 0x2ed20c3c5030ac2)) (q (w 0x56c45c859307de 0x27fc5948157034e 0x27ec4f983cb030e 0x236c04988fb036e) (w 0x27541b78011138e 0x11c3a641578296 0x271c4db8157030f 0x34020abc9810022))) (q (q (w 0x6661e5856115f2 0x2741528e150309 0x6643a680211d82 0x14140de89810022) (w 0x52c4ea815706c6 0x226c53489fe82af 0x269c29287d1008e 0x26044e3815711f6)) (q (w 0x23ea0abc9b70022 0x244176419b9326 0x6dc16680751bbe 0x25c32885588123) (w 0x1d46ef80910326 0x69c45c8473059a 0x6dc14e89ff1652 0x27540ab898113e6)))) (q (q (q (w 0x24c47d41938296 0x260400889c70326 0x23472285588327 0x6f422d80351c4a) (w 0x23607183630a0a 0xa9406e84831245 0x27540468e15030a 0x27fc0cd80e30296)) (q (w 0x64c46d81bd1dda 0x52c4ea8011138e 0x1120abc1571302 0x4405340458282) (w 0x55a0a0c9b7014f 0x64e1138157862a 0x11671280451279 0x23c053c0a713fd))) (q (q (w 0x271c0cf81b711f6 0x23e0a589d50022 0x1bbc10e83651db5 0x86c05180d10922) (w 0x278428a84930dc2 0x1d346a4855b0332 0x64c0ab814113fe 0xd04047814b13aa)) (q (w 0x5064db89fb0022 0x22341b287e10509 0x1d343678ae71b02 0x138c328850313fe) (w 0x52c4ea81930282 0x27ec1a0808f02ae 0x28c053408f936e 0x26dc0ab83750a4a))))) (q (q (q (q (w 0x28e00889c70326 0x28c47d810b011d 0x662047c9fb0326 0x6f44db89c7030e) (w 0x52c4ea83630a0a 0x11c4ff40a78022 0x28c05388fa8283 0x23e4fd808f11b6)) (q (w 0x1fc5b08017013d 0x5ec2ce84e904d6 0x22e40988140802f 0x271c0db81c111f6) (w 0x52c4ea81570022 0x139c27780ca80ff 0x1e9c0788ae703b2 0x1f6c5138a110ea6))) (q (q (w 0x165c4cf87d70fb2 0xd3c38182b9034e 0x268477689ff0d9e 0x197c0a589d513e6) (w 0x27ac03f85c9011e 0x26dc0ab806911b6 0x28d4725409f9172 0x1a040fb858713c2)) (q (w 0x24dc041842503fa 0x1c442987fd015e 0x444e380db01a2 0x26dc0ab85c90326) (w 0x11cc019845b024a 0x20e0a589d5011e 0x120c066814504a1 0xfc40388cf50092)))) (q (q (q (w 0x2444099832d084a 0xcc1eb80830926 0x11cc0ab8011054e 0x3bb44ff834f013e) (w 0x26dc4f5807f011e 0x12646d814b13aa 0x289c228864114c5 0x25c44083dd06ca)) (q (w 0x2b9c04c85330e1a 0x42c02484e30ca2 0x1b3c1a781f311f6 0x444e38eed13fe) (w 0x11cc4db88db00fe 0x27540c9808f013e 0xdcc16740498296 0x7dc218825b0a6a))) (q (q (w 0x13bc1e9879903ae 0x2b9c4f084e309ce 0x289c54e8a110476 0x267c3eb87d90c26) (w 0x22e415c81a70b2e 0x23c32f81571342 0x27fc381834f0d9e 0x444e389b7008e)) (q (w 0x20e08d820080ff 0x4cc19680651979 0x1d041b2808301a2 0x175411d87a51126) (w 0x113c28a89e103be 0x1c0c37780330ab2 0x7cc47d81610216 0x64c0478473069e)))))) (q (q (q (q (q (w 0x26dc0ab804713fe 0x1fc0e08011138e 0x52c4ea88db0092 0x16ec09c884e8067) (w 0x289c531825b026a 0xd940c581970fc2 0x1c3404b888d1102 0x1944573842f0a66)) (q (w 0x23ec085803309c6 0x1c0c03f81c103e6 0x11c4ff86cf069e 0x444e380490b1e) (w 0x64c4db814b13aa 0xce46d808f0cbe 0x1e92023c02d0929 0x1562024c699146a))) (q (q (w 0xee4712804508ce 0x12447d89e10216 0x38c4ff83430262 0x271c776850506c6) (w 0x26dc03481bd0022 0x23c01981570572 0x1160c9814b13aa 0x26dc0ab89eb0b92)) (q (w 0x37412b84948093 0x3bac00486e1020a 0x54c1fb83ff089a 0x38c1b180bd037a) (w 0x454038818480ff 0x1f42d840838216 0x14f400b83fb10ce 0xd8c071807f0106)))) (q (q (q (w 0x6f47768193017a 0x275423980110066 0x22e403ec08f0296 0x1ef40dd40838092) (w 0x23ec0858e25012e 0x138c2848e1f145a 0x22e42398083013f 0xd0c36789c70092)) (q (w 0x440de8eed13fe 0x52c4ea808f0066 0x119c1aa40498326 0x38c0468559010a) (w 0xcc0de8eed06c6 0x23ec0a589d5011e 0x27fc4e388b90262 0xcc00881bd1dda))) (q (q (w 0x52c4ea8157011e 0x1142278b988107 0x38942968049136e 0x27fc4e3813111f6) (w 0xcc00881bd1dda 0x52c4ea8157011e 0x141404140459172 0x52c4ea8033008a)) (q (w 0x11cc04f807d008b 0xd0c36789c7008a 0x440de8eed13fe 0x52c4ea808f0066) (w 0x69c59440338326 0x1260088398808b 0x151c01981ad0641 0x3c02489af136a))))) (q (q (q (q (w 0xa32024c0530066 0x11da03ec5610a02 0x158457c82bd07de 0x23d409780839cde) (w 0x146404985030f0e 0x1d1c008801d001e 0xa4c47340858066 0x26c4f381a110b6)) (q (w 0x3426c872f0c26 0x114c15e8515051a 0x4bc2b0855b15f2 0x1b4c1a085030f0e) (w 0x214047c2bb0e8e 0x3c504832117f2 0x2ca2042c53f0066 0x25e408f81d102b6))) (q (q (w 0x320c30b409b801e 0x187430d8abd144e 0xaec61c8b2f0fae 0x347c1b983690e06) (w 0xfbc03e855e813f 0x2fc03ec1b70796 0x11bc04f81a7114e 0xe7c1a0853f081e)) (q (w 0x181c04d83c50e2e 0xc845fc800f0576 0x124019800f010a 0x23a042c011003a) (w 0x14fc504832117f2 0x103c019800f135e 0x3c04289af12e2 0xcc18c80490066)))) (q (q (q (w 0x4bc04188f8810b 0x25fc28187870126 0x14fc50487470632 0x32d42cb40838066) (w 0x1f445b8be900d2 0xc84102809311f2 0x2fc5fc800f13d2 0x26d4007853f0642)) (q (w 0x21404187170066 0x4440248011003a 0x123a034c033010a 0x29d400788d50632) (w 0xca034c0690066 0x38c3c3407d8642 0x1a401980490292 0x161440f81f68107))) (q (q (w 0x27476f8af90dfa 0x141424a86bd10ce 0x6b44ec40858dae 0x6f41b181c9010a) (w 0x3524282871701c6 0x724042408f801e 0x38c0de8363094a 0x1f46a4808f0a0a)) (q (w 0x12401980830e2e 0x348c4ef408f80d2 0x72418c808512fe 0x1f407181bd06c6) (w 0x14140418717136a 0x3c4f480690092 0x4404789c50066 0xa345db800c8093))))))) (q (q (q (q (q (q (w 0xca034cc7b0796 0xd740964083870a 0xcc3a28511185a 0x26b446680490c52) (w 0x17c453c89aa810b 0x3c8c585408f935a 0x62049c2d505e6 0x3c054409b8a36)) (q (w 0x27e024865f0066 0x3c62051c7170626 0x67c12740a78e96 0x3bb447388a712ee) (w 0x16d414e81250632 0xa8c3418021066a 0x1d2c5048503014e 0x4402980330092))) (q (q (w 0x138c5fd86188153 0x1b3c1b78aeb0116 0x22e102834305aa 0x27a034c1b700d1) (w 0x1d2c034408b8116 0x3c2452889a680d3 0xcc00789d911ea 0x23c1e48011003a)) (q (w 0x21d43598613066a 0x3bb40978d991442 0x282428180a7053a 0xcc02980490e96) (w 0x1acc0e240a780fa 0x124047870315ea 0xd0c16a80330dae 0x1f438b809f040a)))) (q (q (q (w 0x35a404289b8811f 0x1d5441f87d70086 0x1f345068a9d1062 0x1f404188190f92) (w 0xdbc008801d0976 0x4400e84bb0a8e 0x28c2a340438066 0x7401984bb0086)) (q (w 0x1f2021c07d0022 0x1f2041c0430152 0x1c5c00e874b0116 0x4402180530106) (w 0x229a042c0330092 0x28b409884e3024a 0xd0c034808511ce 0x1f400e80830d9e))) (q (q (w 0x10c029874b0632 0x12601980490022 0xc644b88043014e 0x23a034c0490066) (w 0x1f400e809f060e 0x1c5c02480110086 0x1242a380690686 0x130402940118066)) (q (w 0x10e4ca89ec8067 0xc9a024c48911b9 0xb5c3bf837902fe 0x21bc513887b067a) (w 0x1a6c20d40698e06 0x4436582f31cd2 0x4436589dc80fb 0x371410a87708107))))) (q (q (q (q (w 0x21a042c6f11b3e 0x246424a408788da 0x260a045c47f0926 0x994041408f893e) (w 0x1b2c01c4083869a 0x2ac6bf40398022 0x27e19f80110d96 0xb8a051c4bf0021)) (q (w 0x440568c6315f6 0x2c2a053c47f06de 0x35ac12082790866 0xd0c00886cb06de) (w 0x2ae25e80108153 0x9ba057c3e90879 0x18a436d88f703d6 0xfa42b485e507c6))) (q (q (w 0x143417d40bf8e92 0x27b40b388d48197 0x23340b689b481b7 0x21ec3e280828223) (w 0x3232041c8711422 0x9a08dc4110c3e 0x21c400886cb0106 0x26f2013c87b0f8a)) (q (w 0x4f2041c9a90ba2 0x304c008411f99ca 0x14c14489c8825b 0x924158820e825f) (w 0x2c0444d87e10fa2 0x6244558515140a 0xa940398075020e 0x1e6c381837d05aa)))) (q (q (q (w 0xb346ef4135901e 0x22ac0d187068273 0x26b40088a5f0272 0x50409a84c28283) (w 0x206c24a86a900b2 0x29846088b9f0b6a 0x309c18a8c150dda 0x11fc4b180d10bea)) (q (w 0x3ea02cc0110106 0x1f1450882490406 0x281444d88930fa2 0x2cc08381890a2a) (w 0xe7c36582a500e6 0x1ce381801105aa 0x6140cf8b2905b1 0x79a07dc0110266))) (q (q (w 0x35ac61a87c904ba 0xbc401180fb01e6 0xb5436583a504f2 0x1cc4ed87030022) (w 0x309c02c85d10686 0x34460885f506fa 0x11fc4b18b9f14c2 0x20c3768315182a)) (q (w 0x3acc00882f90022 0xc12140598022 0x29404f8b190492 0x223444087e10fa2) (w 0x75c03c8613016e 0xd0c1d282f105e6 0xe7c00886cb06de 0x1ce38182d50ada)))))) (q (q (q (q (q (w 0x27144b9812f1382 0x5d203cc31500b2 0x258c06880191222 0xd9c0f6847f01aa) (w 0x15a40ed83e90dc2 0x14ac02b40a58dda 0x29402bc3670972 0x1e603c805900a6)) (q (w 0x27c124800316d1 0x57417987d90f92 0x1b2c1b78343074a 0x1c0c00882d5073e) (w 0x27942b686e108fe 0xc05689ec8007 0x27344df89e912f2 0xe18a805900f2))) (q (q (w 0xc00885d71351 0x16402b89aa80b3 0xc2eb865f025a 0x197c32c40578022) (w 0xe02b80110006 0xc544b982110de9 0x4bc1cf80110d96 0x128202bc003138a)) (q (w 0xe7c10883a706ea 0x16600883150dda 0x6f428289210125 0xdbc07c80f50cfa) (w 0x260c14788fd0646 0x258c53080d10bea 0x1f443f086ed08fe 0x1b2c37a887b0f8a)))) (q (q (q (w 0x34c20f40798022 0xb543e2839f0b32 0x21ec3e8836f0492 0x24e00886cb0dea) (w 0x1b2c37a805900f1 0x1660018011062a 0x24c06d405780ae 0x284418a89790152)) (q (w 0x21ec43887d10f8a 0x279400186cb0dea 0x14c02b80a58022 0x1c0c30a8d0280af) (w 0x272418a82b2815b 0x1bd44388a11015a 0x26f400880530d96 0x2c8a056c0570006))) (q (q (w 0x1c0c1088d03062a 0x284432f839f0022 0xc5403c40b790e2 0x1b2c05286f5016e) (w 0x4405680570006 0x844661405780a6 0x61203cc39f0022 0x233c07980dd054a)) (q (w 0x272436d80931a8e 0x1bd443d87d100f2 0xb5400180110d96 0x16402b831512e6) (w 0x1faa001c053014a 0x15e0088003062a 0x340c44680b101fd 0x12fc4d689b10ae2))))) (q (q (q (q (w 0xd0c1d286f51616 0xe7c36587030422 0x1da41b780110006 0x15c001801101ee) (w 0x38c448886c80af 0x4202cc011019e 0x12fc4d840798fd6 0x1e43b4801100e6)) (q (w 0x15c00180f7062a 0x12fc4da40578022 0xc02b8a2a814b 0x2c9400840578022) (w 0x14fc18a83a2815b 0x2c62c780570022 0xbca05bc0e100ad 0x4436582f10842))) (q (q (w 0x1454079819c81b7 0x23340d480290f06 0x26e44d689b11bca 0x15c1cf84c1164a) (w 0x2c41b780110b1e 0x15c42a189688053 0x1bd426089ad0e0e 0xd0c1d383a505e2)) (q (w 0x15c1cf86cb0052 0xdbc00882d50b1e 0x32c24a40298162 0x258c41b89b901a2) (w 0x2c944d8847f00e6 0x1b842b485e90982 0x442c780570052 0x283406940298162)))) (q (q (q (w 0x2bf457087d70096 0xd046438d690f06 0xb541cf86cb0352 0xc12025c36f0022) (w 0x16341b682b501b6 0x21ec3e287d105aa 0x4436585c50dea 0x3c7c22b40738686)) (q (w 0x180c20a85230a3e 0x4843928dab1512 0xd0c1cf80110d96 0x40c09940b186de) (w 0x141406e809d054a 0x34e0db86e101c6 0x42404a822502c9 0x24409c82cd0206))) (q (q (w 0x233402288ab00ea 0x17144d888ed01a6 0x264c0588eb30cb2 0x15c00880290de6) (w 0x1da4055805300f2 0x15e18a801101ee 0x105426585410895 0x4843928dab10de)) (q (w 0x17140398a890dea 0x444e0839f0d96 0x330c4d4836f0686 0x1ce02b8029137e) (w 0x3654002867b0061 0x1f54380863b0e66 0x4fc2b6856503ae 0x5dc152837714fa)))))))) (q (q (q (q (q (q (q (w 0x2d7c00080b50176 0x1b2c4778101035e 0x1b7401489bf073e 0x35ac3e2887105aa) (w 0x7f4008836f0492 0x38c43d87d11632 0x15c03989c90a22 0x5541d440018f2e)) (q (w 0x2b44dd83631d82 0x1d8400080b90036 0xcd419b8b910f62 0x35ac124804901b6) (w 0xe7c1b78093013e 0x1f8403989c91382 0x21ec3e8828b0f8a 0x21dc16a886f144e))) (q (q (w 0x26fc4d485c50dea 0x4401486cb00ae 0x418a808e8003 0x1ed2000c01100e6) (w 0x2dac09480690c72 0x1c0c1cf86cb06ea 0x21ec3f083430022 0x7e2002c8711422)) (q (w 0x1ad40ee401b8342 0x6bc099854d054a 0x11fc02c88fd11ba 0x35ac079849d0126) (w 0x1b2c37a887b0fa2 0xc600880290002 0x1f146f280a711b1 0x35ac079886f144e)))) (q (q (q (w 0x2472024c87b0fa2 0x16446e8757037a 0x36c19a814d0092 0x24c6b582690492) (w 0x1f4443782d506de 0x1b2c37a887b0f8a 0x1274001847f0022 0x2a44b840498002)) (q (w 0x284443d87c50fa2 0x289c1e384c110e2 0x127436586f510de 0x233202bc0110002) (w 0x15c26080311bca 0x4008849d0126 0xb2431488d28063 0x26e436e8de50e6e))) (q (q (w 0x1524271841509ea 0x943dc82c108be 0xa2c09b8ba9048a 0x375428e8c5301ea) (w 0x5f40d280b7052a 0x2bec19a83370062 0x92455f80f301b6 0xdbc049809f1ad6)) (q (w 0x1f8443b839f05aa 0x21ec3e2878f0fa2 0xf1c2608879104e 0x1b2c37a886f144e) (w 0x15c0088001093a 0x9600884c112e2 0xa741e186a112fd 0x166434f88e70ae6))))) (q (q (q (q (w 0x33c4638f0d05e6 0x1244c185f51bca 0x21bc55e887b0f8a 0xc00886cb0dea) (w 0x940298001093a 0xdd40028daa8063 0x1b2c1a18721082a 0x284400887031a06)) (q (w 0x54463400590e2 0xc2c61b8365030a 0x6dc2988b8907b6 0x144738573021a) (w 0x3c41a1872109c6 0xf1c01887030152 0x21ec3e287d1073e 0x21bc51388711422))) (q (q (w 0x4401486cb0dea 0x94029849d0006 0x1bdc06340158002 0xc66f289b8804b) (w 0x40148011121a 0x27b2024c0110b8a 0x12c024405799d2 0x12c02b8001093a)) (q (w 0x54000849d0052 0x26e408889aa8093 0x12400185bf0b8a 0x4400a8001093a) (w 0x8c38d84c280af 0x2c9c10580f515c2 0xd0415587730342 0xb541cf86cb00ae)))) (q (q (q (w 0x12400185c506de 0x4400a8001093a 0x23b43a480248047 0x8c4dc86591356) (w 0x4402480030b8a 0x54000849d0052 0x4447280148047 0x36a011c0230052)) (q (w 0x16440c78a63111e 0xdbc16a83430416 0x12742a2804b07b2 0x5400880290002) (w 0x38c57b40258046 0x24344d5804988fe 0xc2e280291d66 0x15e000849d0022))) (q (q (w 0xaac3eb85910395 0xdbc1a180570cfa 0x15e000849d0006 0x16647680d31355) (w 0x243402280911155 0x26c4476810d00b2 0x15c75986591356 0x1bcc01280030b8a)) (q (w 0x44000849d0052 0xa44728023002a 0x42000c0150022 0xc5400040038b32) (w 0x2c241a08e688003 0x41cf86cb078e 0x21ec3e287e10022 0x89a00ac86f144e)))))) (q (q (q (q (q (w 0x8e00880010de6 0x96071837f10cd 0x1c7406780150765 0x14ec6648025021e) (w 0x11fc008849d0cda 0x35f200ac03f000e 0x63402f402581c6 0x34bc526854d065a)) (q (w 0x3694536800d039e 0xa6378811308fe 0x1b8423e8ecd0921 0xbcc20f845d1122) (w 0x9401480cf0816 0x88c01783d1002a 0x1f1400086cb039e 0x3694697886f144e))) (q (q (w 0x1454378811308fe 0x56008887b149a 0xcd45b58987113d 0x21ec3f0842902f2) (w 0x4400086cb0dea 0x22445b583ae804b 0x1b74099819f004a 0x124c24a80c3006a)) (q (w 0x14ec66484db0e3a 0x1bd44388a110cda 0x1c52012c0110d96 0xa617f811501da) (w 0x2aac022c8a11175 0x277a02bc17d036a 0x77c15682bb1656 0x168c2d38233046a)))) (q (q (q (w 0x3540c8830f03fa 0x1bc4000801f1682 0x227202cc1130432 0x16438a8281008a) (w 0x261c02b813300ca 0x1b843a780291122 0x346d3832d0dba 0xe34068802514da)) (q (w 0x1f8417f86f3002a 0x21c4508887b0f56 0x4400086cb0dea 0x11fc6d28d2f149a) (w 0x5601186f10226 0x9600082af1249 0x243a00ac01500a5 0x441cf86cb004a))) (q (q (w 0x1da014c0010ec6 0x22c0618a8d002e 0xd8c6cc802f1b4a 0x423f80490a0a) (w 0x13a00bc1bd0266 0x60c0c08d8d0786 0xe543a082290a2a 0x5a017c37516d6)) (q (w 0x5401186f10226 0x21bc513802e802f 0xf7c3f0802905de 0xbcc34d849d05fe) (w 0x1b2c37a887b0f8a 0x5a014c0110002 0x38c00a8023070e 0x2a400288e6802f))))) (q (q (q (q (w 0x28443e287d10646 0x21bc51383c710e2 0x21ec3f08891004a 0xbe00886cb0dea) (w 0x94001800511b9 0x1bd443d87e11122 0x47a002c0110d96 0x28d403d80258226)) (q (w 0x1447e872509c6 0x14fc448802f0de2 0xf1c4388017002a 0x1b2c37a886f144e) (w 0x16008849d0002 0x367c09e8cfb08e9 0x33940038d110026 0x2bec06881130de2))) (q (q (w 0x17d4089886f144e 0x4436586f506ea 0xe5411680288027 0x17d40678013066a) (w 0x21ec3e287e106ea 0x4400086cb0dea 0x4e00a8023000a 0xa6000814f0021)) (q (w 0x33c306808511e5 0x8c00988bd0bea 0x1bd443d87c5000a 0x5400880010d96) (w 0xe1c0114005802e 0x2332002c015000a 0x12c01b80138062 0x177424e89ab12e2)))) (q (q (q (w 0x400885c70bb2 0x2fc01b89b8802b 0x30245e188cb12e2 0x171c2ec85dd002a) (w 0x5600280010022 0x4e6438c9f0025 0x23b4009811f1355 0x232c2ee81130de2)) (q (w 0x5400280010022 0x29b41b5800c8027 0x2f0c46583e90026 0x4400080051812) (w 0x1600a81130de2 0x23f2009c3cf0f29 0x1400888ef01ee 0x5e00280ac802b))) (q (q (w 0x2712017c0e306a1 0x14a018c005025e 0x1160088005164a 0x77c1c181951331) (w 0x1b2c4ce8889002a 0x8c00280110002 0x22b40328055061e 0x1b1400c8257030a)) (q (w 0x10400486b30d82 0xd8c06e8dd910ce 0x1b7401181bd01c6 0x1415d89c90a06) (w 0x11429f80310002 0x2b2c7728d988093 0x34401f807c8097 0x289c4cc804b019e))))))) (q (q (q (q (q (q (w 0x22b415387c5146a 0x5443d887110de 0x1b2c00186f50052 0x27040088001073e) (w 0x14fc01889c90a06 0x11402488cf0682 0x14cc1c44015800a 0x1564123824b061e)) (q (w 0x61423385e700aa 0x1b04016882104ae 0x125406e86c50d66 0x6f43708911077e) (w 0x14141b180e3000a 0x440e380008063 0xb43a68af8807f 0x1b844888031092a))) (q (q (w 0x38c282803f137a 0x5438b80110de6 0x8c02288cf037a 0x71c4de402d800a) (w 0x33c4888cb28063 0x23bc01382a70b3e 0xc2dd84e309de 0x15b400a834f0e4a)) (q (w 0x21bc513887b0fc2 0x11cc00886cb0dea 0x14c0168029115a 0xc400289c5002e) (w 0x1400a80110002 0x289c01c891e8007 0x139c0ea87d30f8a 0x187443d886f02b6)))) (q (q (q (w 0x97c392865b0c36 0x1b2c02886f510d6 0x144e08011073e 0x54016834f0e2e) (w 0x5c00180010576 0xe4c18e800c8007 0x445818002802b 0xb607b87688053)) (q (w 0x3b7a018c0110006 0x1fa01cc6e110ce 0x22aa01fc50508d2 0xd941ca82b90146) (w 0x1b040c28055061e 0x41400c803f0d66 0x219c1df8edf092a 0x38c1b1850501ba))) (q (q (w 0x1bd443d87e10046 0x4400180010d96 0x1b8401480310686 0x39040088003062e) (w 0x40088003038e 0xbd400140238062 0x326c29a40298022 0x13bc013815b19ee)) (q (w 0x1f840e687250b76 0x1bd44378a2710f6 0xd3c00880010d96 0x8c014834f0ea6) (w 0x436586f510e2 0xda416140278022 0x73439285bb0cb6 0xd3c4378a27073e))))) (q (q (q (q (w 0x1bd443d87e11662 0x415d80110d96 0x12fc0118029004e 0x15ea001c0030022) (w 0x4400185dd000a 0x144d440238002 0x400880030bba 0x171c2ec8036800b)) (q (w 0xc2ee80231372 0x11a013c0010022 0x138c01f80e3005e 0x7cc51688ab119a) (w 0xd0c00286cb0262 0x8c4dc802712e2 0x177400b80530dc2 0x1600880010006))) (q (q (w 0xe400482a703d1 0xd8c282818510ce 0x15a437085b501c6 0x25c40858bc30dde) (w 0x1447681b7004e 0x400880030bba 0x18a004c01700a6 0x2f2c68a801905ce)) (q (w 0x1b8401185b50266 0x42c5e186ef0ad2 0x23b40db802712e2 0x4400185dd000a) (w 0x8e00b80530002 0x3b7c0b086790795 0x3442fc80990f42 0x6dc004802301ce)))) (q (q (q (w 0x15a4377800511da 0x16d43708c091786 0x9c4b8801700a6 0x400880030bba) (w 0x400880031196 0x2562001c31b0003 0x147470540058a2a 0x1d941e1879511da)) (q (w 0x25c44d7836f040a 0x409385130196 0x465e184c10013 0xa00bcc491625) (w 0x144c27d80af0022 0x133c0298001024e 0x62011c001024e 0x1bb44b183cf0f16))) (q (q (w 0x273432185b6804f 0x8c008897513a6 0x32c0138003099e 0x11fc1fc81270a26) (w 0x8e00083110002 0x3752014c00112cd 0x11ac34482ad1862 0x45c0eb876f1172)) (q (w 0xcd41a2833903c2 0x8144f9851d1cfe 0x40d489b70b92 0x2a0c0338100805f) (w 0x1dbc34482ad170a 0xcd476881e10ec2 0x41b785c9040a 0x1a7c37187d68063)))))) (q (q (q (q (q (w 0x9fc0188afd15be 0x268c059801f01aa 0x331425383c303a6 0xe7c0d4802f11f6) (w 0x8144f9847f093a 0xd644f589b70b92 0x26046d28ba70d6a 0x18a401488db05ee)) (q (w 0x3794199848b0602 0x32c013800309c6 0x423f83f90a26 0xaec1b7811c803f) (w 0x6a44c0801f13f6 0x133c4ea8de511b6 0x27ac00189b70b92 0x32c1fc82f7004e))) (q (q (w 0x4014847f0a26 0xa417b8da50de2 0x144c1fc80cb0046 0x7e000812708fe) (w 0x15ec188823d0065 0x400f812701ee 0x41ad8d948047 0xbc1ad806a805f)) (q (w 0x7f4780402f8002 0x190432183030086 0x1a443eb8a6f141a 0xdbc6b2839b0d2a) (w 0x233c04c88ef0342 0x1acc35e804b005e 0xf4c020849304b2 0x2c94029877d07e6)))) (q (q (q (w 0x23c01189c50576 0x15ec18d85dd0622 0x7c093848b01ee 0x259c4db40238002) (w 0xc625d802f8002 0x7201bc1f51c29 0x1c641bd40318062 0x74245803100a6)) (q (w 0x49c00f80230002 0x37c00c401f8002 0x147419a8aab086a 0x36ac39284050a2a) (w 0x240c23f85770916 0x8e00087030d8e 0x23342b4883700b9 0x11fc2da85dd1786))) (q (q (w 0x191a018c0010a26 0x10d44758685033a 0x19043098aab0ede 0x101401185150a3a) (w 0xc46d5867704aa 0x1c0c18086c71206 0x11fc2bb83f90916 0x22e2011c001003e)) (q (w 0x4cc06681ab00e2 0xcd40b7816b0df2 0x1746d286b503c2 0x11fc2bb85130916) (w 0x6a437c40318002 0x10743c940398692 0xc43b785810d0a 0x190401c88db00ba))))) (q (q (q (q (w 0x27ac10285c9007a 0xc044db82f704e2 0x144c1b7848b0e06 0x11fc2bb83f9091a) (w 0xdbc0118001003e 0x256406b89e88047 0x145428b833b0972 0x36ac33b82550e4a)) (q (w 0x3243638c090dea 0x15dc1fc836f05fe 0xc6000801f08fe 0x332201cc64309c9) (w 0x27ac25c802718b6 0x26dc4fd85db0072 0xccc1fc80230062 0x14fc381847f0a26))) (q (q (w 0xc37f8001003e 0x7c38b853f0e9e 0x27341db8c048047 0x1c9437a851512b2) (w 0xdbc38b8bc31b56 0x3b7a018c0010d8e 0x258c00c823f004e 0x41fc848d08fe)) (q (w 0x22e400b88fa807b 0x1be40cf81a70342 0x263c22489fb0692 0x12c42e4803911b6) (w 0xbdc4f583b7028e 0xc44db89d5052e 0xccc1fc84e3007a 0x7c38182ff0a26)))) (q (q (q (w 0x138c00d40178002 0x15640268089119e 0x119c16d81c1017a 0x84c4e28303115a) (w 0x27042d082050c9e 0x36ac28a842f0cee 0x1f8431c87ab0fa2 0x28441b7870310f6)) (q (w 0x177436386f510e2 0x1414497401b803a 0x6c0368089037a 0x14543f08a11144e) (w 0x36ac43d887110de 0x24442ee86f5001a 0x26ec4d486c7028e 0xdbc00b801d1382))) (q (q (w 0xbfc064801f0e2e 0x4011848b0006 0xb4c0eb81e0802f 0x213c0ff8af50462) (w 0x18e419a833b050e 0x1f443d58a110bc6 0x21ec43883e50fc2 0x32433b86f50c0a)) (q (w 0x1b1c1b7870305fe 0x1acc3d0401b8002 0x2745fe83f30047 0x16d418080dd0a0a) (w 0xc60008bc30ad2 0x69c15681691155 0x15642718b4d0cc6 0x7cc47681b70a66))))))))) (q (q (q (q (q (q (q (w 0x8dc01888cd180e 0x6c2ee8bc30ca6 0x10bc38b865f08ce 0x122c4888147001a) (w 0xc6000801f0d8e 0x2f8c19d8c1d0ce1 0x1f84430839b1afe 0x192c43d88770576)) (q (w 0x1bd400d85150a3e 0x1d346048dab0cee 0x32438b86c70062 0x51c006842f05fe) (w 0xca4029848b1222 0xc6000836f003e 0x14547128b430951 0x14141f9855908f2))) (q (q (w 0x22e201ec001037a 0x241437c8097034e 0x2642ac83dd09c6 0x7cc47d81b71c4a) (w 0x190401e88db0692 0xf1410284e51012 0xdbc24e870313d6 0x51c0068467136e)) (q (w 0x8c12c403d8002 0x15a4282809d07e6 0x184c69540238002 0xae4663812303ae) (w 0x41a48301034e 0x2c4c33f8036807f 0x22e404b81691892 0x157c2ac84e3007e)))) (q (q (q (w 0x7cc47d81b71c4a 0x179401188db0692 0xf42b48653046e 0x26dc1b7801f05fe) (w 0x51c00684670062 0xca4029848b1222 0x7d403b403d8002 0x48c07986130266)) (q (w 0x2840d382b91586 0x400f83490916 0x19fc01b8298807f 0xfc45c809702d2) (w 0x2642af855909c6 0x7cc47d81b71c4a 0x8dc01188db0692 0x17244f585690ca6))) (q (q (w 0x7c233803d0b6a 0x24440a3800d05fe 0x26dc19480530916 0x2be2011c0010062) (w 0x22e201bc1bd0a0a 0x157c2718e21007e 0x6dc712809915f2 0x236c1a481f311f6)) (q (w 0xe44f58569006e 0x8c3a689fb0bb6 0x1c0c38b8031136e 0x24440a3800d003e) (w 0x419480530916 0x1d42006c003002e 0x7fc3084017941a 0x29a2011c309060a))))) (q (q (q (q (w 0x1c0c5848c9b082e 0x418889708063 0xfcc60180c4806f 0x9201cc0010e2e) (w 0x11fc1db80390de2 0xdc01985dd003e 0xa6a00fc0010006 0xc4200fc01f0002)) (q (w 0x3400f40258002 0xde60e89e6803f 0x9400f800d0fd5 0x7c0068260803f) (w 0x147426b400d8002 0x44b3800c803f 0x4282800a801b 0x1bd40028daa8017))) (q (q (w 0xeea002c36f0b8e 0x4074403d86de 0x10600080ee807f 0xbf2021c00104f5) (w 0x417040458002 0x1260008a84808f 0x562025c0010919 0x4255404d8002)) (q (w 0x1560008512809f 0x49a02bc001076d 0x426740598002 0x18e000814680bf) (w 0xd4a032c0010915 0x403040678002 0x1a600081e080c3 0xcca035c00101d5)))) (q (q (q (w 0x81400b40018002 0xcec1a38412802f 0x1b62f18dab0cee 0x27fa039c36f0b41) (w 0x138c25b40759412 0x157c2ad80d708a6 0x298c53485150a42 0x18203bc36f0e06)) (q (w 0x1ad40e1803f08d6 0x1c1f881cf01ca 0x3334015804b0076 0x19423f80550196) (w 0x2602003c00d008a 0x114c037807985a2 0xab4675807880df 0x136750804c80f3))) (q (q (w 0x1a2413e865701a9 0x1e4030804d0e52 0x18401f86bb008e 0xfc4271837500de) (w 0x37ba023c00d0b1e 0x239c47d85b9007a 0x1c079804711e6 0x32c666803b006a)) (q (w 0x19402a804b0006 0x163c23f810f008a 0xfac4f54007801a 0xcc70589708077) (w 0xbc0b188b8807b 0x16cc2da81fd007a 0x14543298003106e 0x3694095844d1dd2)))))) (q (q (q (q (q (w 0x11fc013804b0dda 0x32c1e786c3087e 0x2dac4c0403d80aa 0x16d434d86911b46) (w 0xfc19a8061003e 0x194022803d0d7e 0x12c3c58963167e 0x11fc3768da501e6)) (q (w 0x32c1e786c3087e 0x131201ec37500aa 0x2c242fd89f30232 0xd1c19d889b0fc2) (w 0xdd428e801f140a 0x1201fc703034a 0x23cc47388fb0d9a 0xf846284047801a))) (q (q (w 0x278441e86fb0aca 0x17ec2e488951302 0xdd428e803f140a 0xfe0068047034a) (w 0x27ac47a85d3058d 0x3401f89d912f2 0x1c945618980807f 0x16d40b9833508ca)) (q (w 0x19c51f863f02a2 0x3cc095844d087e 0x1e2c1af8b3f006a 0x9c32983cf1b4a) (w 0x1d3c01f86ed12c6 0x1444433805d00b2 0x12c032847f008a 0x3402a84e30006)))) (q (q (q (w 0xf415b88fa804f 0x1e003810f0076 0xd2460384c111b5 0x37ba00fc703003e) (w 0x239c47d85d301b2 0x3cc006801f11e6 0xfc268858f033a 0x43c00380591952)) (q (w 0x15400184e3004e 0x1e23f804500ca 0x1c4fd80331369 0x1152003c0530dfe) (w 0x1144d788cd0026 0x7e006806508fe 0x10140158aab01c9 0x408688cb0782))) (q (q (w 0x1c0c48180030096 0x1140be80591832 0x42013c00d06de 0x15400180cb0026) (w 0xb4401380118e2e 0x22e42238ccc804f 0x16f400b87d70276 0x67425889eb0786)) (q (w 0x40868c5b0006 0xdbc022847f00ca 0x34013898113c2 0x9402980070dfe) (w 0x138c01f8008800f 0x260068c4500aa 0x11fc3768cc10339 0x1c001800900aa))))) (q (q (q (q (w 0x240c039801e8013 0x4402c8c190e06 0x464b8800d06de 0x25c46108c4b1ba9) (w 0x4400480f311da 0x1c00182bb188a 0x3172004c4c1001a 0x1bb402d88fb021a)) (q (w 0xc622817113d6 0x27844c0847f0002 0x257c0038009001a 0x6014802500a6) (w 0x2003c205040d 0x278a000c029042e 0x2600689e11332 0x462fa80430ecd))) (q (q (w 0x3400089bd13be 0x2200bc00d13c6 0x2600b849d0052 0x2436380050005) (w 0x26f44ef808113c2 0x2a42002c00d0002 0x11423f806500c6 0x144ec8017801a)) (q (w 0x1600689bd0002 0x1400fc02512ed 0x148c6d54005801a 0x1941b788cb0036) (w 0x3400480050006 0x2782002c00d003e 0x1600680050052 0x2712004c05f0479)))) (q (q (q (w 0x26004801f80be 0x9e2dc86c90235 0x148409486e50285 0x36ac000853f02be) (w 0x21c450886770c0a 0x5c467402b8dea 0xac200403391aa 0x8140dc802715ea)) (q (w 0x19dc21c8605073e 0x21ec3e8836f1b56 0x21c450884f91062 0x1c0c36485d30dea) (w 0xb4c0344027800a 0xcc57a81d70082 0xcd41a481ff0462 0xc42f1806d0722))) (q (q (w 0x284451384f9004e 0x18143f087d10f56 0x19dc43d887110de 0x1c0c00185d30dea) (w 0xbfc1b7800900b2 0x14364839f0002 0x7c008812e8013 0xe2008c53f00b2)) (q (w 0x25cc02b897308fe 0xc2e98025003f 0x1400080090022 0x16402f80008013) (w 0xd240d086f88023 0x5c46d84e313d6 0x204000805700aa 0x24b466640278002))))))) (q (q (q (q (q (w 0x124022847f0266 0x23ec0db810d001a 0x440008081004e 0xa44fd40118006) (w 0x944c040118022 0x2400e80110052 0x239c600808e8013 0xb40044011893a)) (q (w 0x29a4291801a804f 0x174c37a886f144e 0x1fac00480050d92 0x9c012800900ca) (w 0x194524401b8006 0x1a413981fa804f 0x104022817b00d6 0x22cc4c0402b801a))) (q (q (w 0x22e401283751756 0x140c14e812511f6 0x131a018c0010e92 0x8c34f87fb076a) (w 0x1f4431c898b081a 0x226c3eb8881105e 0x14fc6008e3f01fa 0x1b3438180090002)) (q (w 0x2d62011c36f000a 0xac50d8a05066a 0x156436081850a2a 0x2c70a8a8d0032) (w 0x6dc046850506c6 0x660068001009e 0x138c01385511c29 0x284445c8ae700e2)))) (q (q (q (w 0x281465d8893034e 0x19402287030002 0x25c67f40278692 0xab415c809b1172) (w 0x138c32886630132 0x21c01385150ab2 0x6dc027801911b6 0x194031802311f6)) (q (w 0x1b344f98001008a 0x24001803100b2 0x3400d836f000a 0xa4012801b1302) (w 0x27ec0528008800b 0x1a002c029000a 0x25ca003c0050c86 0x34154400980be))) (q (q (w 0x2402c800100be 0x2a22004c00100b2 0x46d58725071e 0x22427186ea8033) (w 0x6e02882551b56 0x23cc4ec801308ed 0x279c06086150142 0x2f8c2af832f00ee)) (q (w 0xc15d839b033e 0x14543f08a2710c2 0x21bc43b833b068e 0x36ac302864b10f6) (w 0x304c33b86f50032 0x197c29f80731832 0xdbc38b839f000a 0x27aa009c00d0002))))) (q (q (q (q (w 0x17340018007002e 0x1d340008013005e 0x34002865f0e2e 0x1b2430a801a8027) (w 0x4c4de801d0106 0x1c5c3a6800106de 0x34002865f0012 0x260460a801e8027)) (q (w 0x4c00680090002 0x1c4ec4009804a 0x22003c00d12ee 0x1b0400540098052) (w 0xb4004400b8056 0xcec5f180368027 0x1f844308cb90736 0x196c32585150a3e))) (q (q (w 0x19dc6d5887b10ee 0xc2ec8e030576 0x1d34004800106de 0x4c38b80050cbe) (w 0x98c00a40178de6 0x6cc4b88855114e 0x289c43080410022 0x21dc27183351806)) (q (w 0x1bd412a812110de 0x5c4bb8c0f1646 0x1b1c00480010192 0x1c5c002865f0e9a) (w 0x9400686f30026 0x142e180068023 0x444f0800f13b2 0x444f08321001a)))) (q (q (w 0x840174007801a 0x44004849d1302 0x2a004c00d0002 0xd2446d8505037a) (w 0x2403a8b3b066a 0x1c008853f1302 0x1400182bb0002 0x250052)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h59 h63 h64 h76 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695335 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u101 Z1896 101),Z2700⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z2903⟩,⟨⟨(R Z534 u12 12),Z3982,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1352,(R u106 Z2366 106),Z3105⟩,⟨⟨Z731,Z4062,Z731,Z731⟩,Z1591,Z2586,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z984,(R u101 Z1936 101),Z2771⟩,⟨⟨Z353,Z3898,Z353,Z353⟩,(R u85 Z1167 85),(R u44 Z2175 44),(R u57 Z2928 57)⟩,⟨⟨Z558,Z4003,Z558,Z558⟩,(R u92 (R u76 Z1440 76) 92),(R u63 Z2398 63),(R Z3181 u64 64)⟩,⟨⟨(R u32 Z780 32),Z4097,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u37 (R u1 Z1666 1) 37),Z2626,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3792,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z2806⟩,⟨⟨(R u65 Z440 65),Z3942,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1205,(R u44 Z2240 44),(R u121 Z2944 121)⟩,⟨⟨Z648,Z4024,Z648,Z648⟩,(R u32 Z1512 32),Z2439,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z821 76),Z4127,(R u76 Z821 76),(R u76 Z821 76)⟩,(R Z1761 u100 100),Z2653,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z2028,Z2860⟩,⟨⟨(R u76 Z496 76),Z3962,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1268 121),Z2325,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z690,Z4043,Z690,Z690⟩,(R Z1548 u96 96),(R Z2487 u108 108),Z3326⟩,⟨⟨Z899,Z4145,Z899,Z899⟩,(R u44 Z1823 44),Z2672,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z1905,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3877,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z2908⟩,⟨⟨(R u76 Z543 76),Z3986,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1366 u28 28) u59 59),Z2370,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z748,Z4083,Z748,Z748⟩,(R (R Z1603 u96 96) u127 127),Z2591,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u101 Z1940 101),Z2790⟩,⟨⟨Z401,Z3904,Z401,Z401⟩,(R u85 Z1171 85),(R Z2196 u59 59),(R u121 Z2932 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4008,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u85 Z1475 85),Z2404,Z3198⟩,⟨⟨(R u32 Z793 32),(R Z4104 u100 100),(R u32 Z793 32),(R u32 Z793 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2641,Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1061 85),(R u101 Z1997 101),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z449 65),Z3947,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1221,Z2276,(R u57 Z2948 57)⟩,⟨⟨(R Z665 u69 69),Z4028,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1516 32),(R Z2459 u64 64),Z3304⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4131,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1782,Z2657,Z3574⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,(R u85 Z1103 85),Z2046,(R Z2880 u64 64)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3967,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u121 Z1280 121),Z2343,(R u121 Z3028 121)⟩,⟨⟨Z703,Z4047,Z703,Z703⟩,(R u63 (R u32 Z1557 32) 63),(R u121 Z2516 121),Z3333⟩,⟨⟨Z908,Z4150,Z908,Z908⟩,Z1831,Z2677,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u21 Z1144 21),(R (R u106 Z2164 106) u108 108),(R u57 Z2915 57)⟩,⟨⟨(R u76 Z547 76),(R Z3993 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 (R u76 Z1423 76) 92),(R u106 Z2374 106),(R u121 Z3138 121)⟩,⟨⟨Z766,Z4087,Z766,Z766⟩,(R u32 Z1620 32),Z2601,Z3473⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1011 u28 28),(R u37 Z1959 37),Z2794⟩,⟨⟨Z405,Z3910,Z405,Z405⟩,(R u32 Z1190 32),(R Z2218 u108 108),(R u121 Z2936 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4012,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u85 Z1493 85),Z2415,Z3206⟩,⟨⟨Z805,(R Z4108 u100 100),Z805,Z805⟩,Z1712,Z2645,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),Z2009,Z2829⟩,⟨⟨Z465,Z3952,Z465,Z465⟩,(R Z1230 u96 96),(R u101 Z2304 101),(R u57 Z2955 57)⟩,⟨⟨(R Z670 u69 69),Z4032,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1520,Z2469,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4136,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1809,Z2661,Z3579⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3859,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1107 85),Z2053,(R Z2885 u64 64)⟩,⟨⟨(R u106 Z505 106),Z3972,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1310 u28 28),(R Z2351 u42 42),(R u121 Z3041 121)⟩,⟨⟨Z715,(R Z4053 u100 100),Z715,Z715⟩,(R u32 Z1561 32),Z2554,Z3349⟩,⟨⟨Z925,Z4155,Z925,Z925⟩,Z1841,Z2684,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3732,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,Z1931,Z2766⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,(R u85 Z1157 85),(R u106 Z2168 106),(R u57 Z2924 57)⟩,⟨⟨Z554,Z3999,Z554,Z554⟩,(R u92 (R u76 Z1430 76) 92),(R u63 Z2388 63),Z3166⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,(R (R u32 Z1630 32) u64 64),(R Z2619 u59 59),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1020 92),(R u37 Z1972 37),Z2798⟩,⟨⟨(R u1 Z415 1),Z3915,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1199 32),Z2222,(R u121 Z2940 121)⟩,⟨⟨Z622,Z4018,Z622,Z622⟩,(R u32 Z1503 32),(R Z2429 u127 127),Z3210⟩,⟨⟨Z812,(R Z4112 u100 100),Z812,Z812⟩,(R u106 Z1755 106),Z2649,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2022,Z2851⟩,⟨⟨(R u76 Z488 76),Z3957,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1245 57),(R u101 Z2316 101),(R u121 Z2976 121)⟩,⟨⟨Z678,(R Z4038 u100 100),Z678,Z678⟩,Z1544,(R Z2483 u108 108),Z3321⟩,⟨⟨Z894,Z4141,Z894,Z894⟩,(R Z1813 u100 100),Z2665,Z3615⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,(R u85 Z1111 85),Z2064,Z2893⟩,⟨⟨Z529,Z3977,Z529,Z529⟩,(R u92 Z1325 92),Z2359,(R u92 Z3091 92)⟩,⟨⟨Z722,Z4058,Z722,Z722⟩,(R u63 Z1569 63),Z2565,Z3395⟩,⟨⟨Z931,Z4159,Z931,Z931⟩,(R u101 Z1890 101),(R Z2696 u100 100),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,Z944,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z2904⟩,⟨⟨(R u76 Z539 76),Z3983,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2367 106),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z733,Z4063,Z733,Z733⟩,Z1596,Z2588,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,Z985,(R u101 Z1937 101),Z2776⟩,⟨⟨Z379,Z3900,Z379,Z379⟩,(R u85 Z1168 85),(R u44 Z2177 44),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z564,Z4004,Z564,Z564⟩,(R (R u92 Z1442 92) u96 96),(R u63 Z2399 63),(R Z3182 u64 64)⟩,⟨⟨(R u32 Z785 32),Z4098,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2630,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R u101 Z1988 101),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z441 65),Z3943,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R u44 (R (R Z2245 u12 12) u42 42) 44),(R u121 Z2945 121)⟩,⟨⟨Z651,Z4025,Z651,Z651⟩,(R u32 Z1513 32),(R u44 Z2442 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z827 u96 96),Z4128,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1765,Z2654,Z3569⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,(R u21 Z1081 21),Z2029,Z2863⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3963,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u121 Z1271 121),Z2329,(R u121 Z2981 121)⟩,⟨⟨Z696,Z4044,Z696,Z696⟩,(R Z1550 u96 96),Z2488,Z3327⟩,⟨⟨Z901,Z4146,Z901,Z901⟩,Z1825,Z2673,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3878,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u106 Z2148 106),Z2909⟩,⟨⟨(R u76 Z544 76),Z3990,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1367 u59 59),Z2371,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,(R (R Z1604 u96 96) u127 127),Z2592,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,Z993,(R u101 Z1941 101),Z2791⟩,⟨⟨Z402,(R Z3906 u100 100),Z402,Z402⟩,Z1180,Z2211,(R u121 Z2933 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4009,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u85 Z1481 85),Z2409,Z3200⟩,⟨⟨(R u32 Z797 32),(R Z4105 u100 100),(R u32 Z797 32),(R u32 Z797 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2642,Z3515⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,(R u37 Z2278 37),(R u57 Z2950 57)⟩,⟨⟨(R Z666 u69 69),Z4029,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1517,Z2463,Z3307⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4133,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1784,Z2658,Z3575⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3841,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1104 85),Z2047,(R Z2881 u64 64)⟩,⟨⟨Z502,Z3968,Z502,Z502⟩,Z1282,Z2344,(R u121 Z3029 121)⟩,⟨⟨Z707,Z4048,Z707,Z707⟩,(R u32 Z1558 32),Z2537,Z3337⟩,⟨⟨Z920,Z4151,Z920,Z920⟩,(R u44 Z1833 44),Z2678,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u37 Z1911 37),Z2753⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,(R u21 Z1145 21),(R (R u106 Z2165 106) u108 108),(R u57 Z2916 57)⟩,⟨⟨(R u76 Z548 76),(R Z3994 u100 100),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 Z1424 92),Z2379,(R u121 Z3150 121)⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,(R u32 (R Z1627 u28 28) 32),(R Z2615 u59 59),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u28 28),(R u37 Z1960 37),Z2795⟩,⟨⟨Z406,Z3911,Z406,Z406⟩,(R u32 Z1191 32),(R Z2219 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4013,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1496,Z2417,Z3207⟩,⟨⟨Z807,(R Z4109 u100 100),Z807,Z807⟩,Z1724,Z2646,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),Z2011,Z2838⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,Z1235,(R u101 Z2310 101),(R u121 Z2973 121)⟩,⟨⟨Z671,Z4034,Z671,Z671⟩,Z1532,Z2470,Z3317⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4137,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1810,Z2662,Z3589⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3860,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1108 85),Z2057,Z2886⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,(R Z1311 u28 28),Z2353,Z3052⟩,⟨⟨Z718,Z4055,Z718,Z718⟩,(R u63 (R u32 Z1562 32) 63),Z2560,Z3351⟩,⟨⟨Z927,Z4156,Z927,Z927⟩,(R u37 Z1885 37),Z2686,Z3660⟩⟩⟩,⟨⟨⟨⟨Z35,Z3742,Z35,Z35⟩,Z981,(R u101 Z1932 101),Z2767⟩,⟨⟨(R Z347 u69 69),Z3886,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1158 85),(R (R u106 Z2169 106) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,(R u92 (R u76 Z1434 76) 92),(R u63 Z2390 63),Z3175⟩,⟨⟨Z775,Z4094,Z775,Z775⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2620 u59 59),Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1026 92),(R u37 Z1974 37),Z2802⟩,⟨⟨(R u1 Z421 1),Z3916,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1200 32),(R u44 Z2228 44),(R u121 Z2941 121)⟩,⟨⟨(R Z643 u5 5),Z4020,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1504 32),(R Z2432 u127 127),(R u63 Z3225 63)⟩,⟨⟨(R u76 Z814 76),Z4124,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u106 Z1756 106),Z2650,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2023,(R Z2856 u127 127)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3958,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u57 Z1248 57),(R u101 Z2317 101),(R u121 Z2977 121)⟩,⟨⟨Z684,Z4040,Z684,Z684⟩,Z1545,(R Z2484 u108 108),Z3322⟩,⟨⟨Z896,Z4142,Z896,Z896⟩,(R Z1814 u100 100),Z2666,Z3616⟩⟩,⟨⟨⟨Z262,Z3864,Z262,Z262⟩,(R u85 Z1112 85),(R u57 Z2083 57),Z2896⟩,⟨⟨Z530,Z3978,Z530,Z530⟩,(R u92 Z1326 92),(R u106 Z2361 106),(R u92 Z3093 92)⟩,⟨⟨Z723,Z4059,Z723,Z723⟩,(R u63 Z1571 63),Z2567,Z3412⟩,⟨⟨Z932,Z4162,Z932,Z932⟩,(R u101 Z1891 101),(R Z2697 u100 100),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,(R u21 Z1132 21),(R u121 Z2102 121),Z2906⟩,⟨⟨(R u76 Z541 76),Z3984,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2368 106),(R u57 Z3111 57)⟩,⟨⟨Z745,(R Z4079 u100 100),Z745,Z745⟩,(R (R Z1601 u96 96) u127 127),Z2589,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,Z988,(R u101 Z1938 101),Z2777⟩,⟨⟨Z386,Z3901,Z386,Z386⟩,(R u85 Z1169 85),(R u44 Z2179 44),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z592 76),Z4006,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u21 Z1449 21),(R u63 Z2401 63),(R Z3184 u64 64)⟩,⟨⟨(R u32 Z787 32),Z4099,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u37 (R u1 Z1677 1) 37),Z2636,Z3509⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3797,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2812⟩,⟨⟨(R u65 Z443 65),Z3944,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,(R u44 (R (R Z2247 u12 12) u42 42) 44),Z2946⟩,⟨⟨Z656,Z4026,Z656,Z656⟩,(R u32 Z1514 32),(R u44 Z2448 44),Z3301⟩,⟨⟨Z830,Z4129,Z830,Z830⟩,Z1773,Z2655,Z3570⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,(R u21 Z1083 21),Z2030,Z2866⟩,⟨⟨(R u76 Z499 76),Z3964,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1274 121),Z2332,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z697,Z4045,Z697,Z697⟩,Z1553,(R u57 Z2490 57),Z3328⟩,⟨⟨Z903,Z4148,Z903,Z903⟩,(R u44 Z1827 44),Z2674,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z305,Z3879,Z305,Z305⟩,(R u21 Z1142 21),(R u106 Z2152 106),Z2910⟩,⟨⟨(R u76 Z545 76),Z3991,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u92 Z1372 92),(R u106 Z2372 106),(R u57 Z3124 57)⟩,⟨⟨Z760,Z4085,Z760,Z760⟩,(R u32 Z1608 32),Z2593,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,Z1957,Z2792⟩,⟨⟨Z403,Z3908,Z403,Z403⟩,Z1182,Z2214,(R u121 Z2934 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4010,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u85 Z1487 85),Z2412,Z3204⟩,⟨⟨(R Z799 u12 12),(R Z4106 u100 100),(R Z799 u12 12),(R Z799 u12 12)⟩,(R u101 (R u65 Z1703 65) 101),Z2643,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1999 101),(R u63 Z2823 63)⟩,⟨⟨Z455,(R Z3949 u100 100),Z455,Z455⟩,Z1227,(R u37 Z2281 37),(R u57 Z2951 57)⟩,⟨⟨(R Z668 u69 69),Z4030,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1518,Z2464,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4134,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1787,Z2659,Z3577⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3854,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1105 85),Z2051,Z2882⟩,⟨⟨(R u106 Z503 106),(R Z3969 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1288,Z2345,(R u121 Z3039 121)⟩,⟨⟨Z709,Z4051,Z709,Z709⟩,(R u32 Z1559 32),Z2541,Z3339⟩,⟨⟨Z922,Z4152,Z922,Z922⟩,(R u44 Z1835 44),Z2680,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u37 Z1913 37),Z2764⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,Z1154,(R (R u106 Z2166 106) u108 108),(R u57 Z2918 57)⟩,⟨⟨Z550,Z3997,Z550,Z550⟩,(R u92 (R u76 Z1428 76) 92),Z2382,(R Z3155 u127 127)⟩,⟨⟨Z771,Z4089,Z771,Z771⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2616 u59 59),Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1014 u28 28),(R u37 Z1961 37),Z2796⟩,⟨⟨(R u1 Z408 1),Z3913,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),(R Z2220 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,Z1500,Z2421,Z3208⟩,⟨⟨(R u76 Z808 76),(R Z4110 u100 100),(R u76 Z808 76),(R u76 Z808 76)⟩,Z1728,Z2647,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),Z2017,Z2839⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3954,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R u121 Z2974 121)⟩,⟨⟨Z672,Z4036,Z672,Z672⟩,Z1533,Z2475,Z3318⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4138,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1811,Z2663,Z3596⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3861,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1109 85),(R Z2058 u100 100),Z2887⟩,⟨⟨Z524,Z3974,Z524,Z524⟩,(R Z1312 u28 28),(R u106 Z2356 106),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z719,Z4056,Z719,Z719⟩,(R u63 (R u32 Z1563 32) 63),Z2562,Z3357⟩,⟨⟨Z929,Z4157,Z929,Z929⟩,(R u37 (R Z1888 u5 5) 37),Z2688,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R u101 Z1933 101),Z2768⟩,⟨⟨(R Z349 u69 69),Z3896,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z556,Z4001,Z556,Z556⟩,(R u92 Z1435 92),(R u63 Z2392 63),(R Z3179 u64 64)⟩,⟨⟨Z776,Z4095,Z776,Z776⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2623,Z3500⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,(R u92 Z1033 92),(R u101 Z1985 101),Z2803⟩,⟨⟨(R u65 Z434 65),Z3940,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R u44 Z2229 44),(R u121 Z2942 121)⟩,⟨⟨Z645,Z4021,Z645,Z645⟩,Z1507,(R Z2434 u127 127),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z816 76),Z4125,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1757,Z2651,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z2025,(R Z2858 u127 127)⟩,⟨⟨(R u106 Z492 106),Z3959,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1251 57),(R u101 Z2320 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z685,Z4041,Z685,Z685⟩,Z1546,Z2485,Z3323⟩,⟨⟨Z897,Z4143,Z897,Z897⟩,(R Z1815 u100 100),Z2667,Z3617⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,Z1128,(R Z2086 u42 42),Z2898⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,Z1339,(R u106 Z2362 106),(R u92 Z3096 92)⟩,⟨⟨Z724,Z4060,Z724,Z724⟩,(R u63 Z1572 63),Z2579,Z3425⟩,⟨⟨Z936,Z4163,Z936,Z936⟩,(R u101 Z1894 101),(R Z2698 u100 100),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z294 u69 69),Z3876,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z2907⟩,⟨⟨(R u76 Z542 76),Z3985,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1365 u28 28) u59 59),Z2369,(R u57 Z3112 57)⟩,⟨⟨Z747,(R Z4080 u100 100),Z747,Z747⟩,(R (R Z1602 u96 96) u127 127),Z2590,Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u101 Z1939 101),Z2778⟩,⟨⟨Z400,Z3902,Z400,Z400⟩,(R u85 Z1170 85),Z2188,(R u121 Z2931 121)⟩,⟨⟨(R u76 Z593 76),Z4007,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1470,(R u63 Z2402 63),Z3187⟩,⟨⟨(R u32 Z791 32),Z4100,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 (R u1 Z1678 1) 37),Z2639,Z3510⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z2813⟩,⟨⟨(R u65 Z446 65),Z3945,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R u44 (R (R Z2249 u12 12) u42 42) 44),(R u57 Z2947 57)⟩,⟨⟨Z657,Z4027,Z657,Z657⟩,(R u32 Z1515 32),(R u44 Z2453 44),Z3302⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4130,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1775,Z2656,Z3572⟩⟩,⟨⟨⟨Z151,Z3833,Z151,Z151⟩,(R u21 Z1085 21),Z2045,Z2872⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3965,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u121 Z1277 121),Z2339,(R u121 Z3027 121)⟩,⟨⟨Z698,Z4046,Z698,Z698⟩,(R u32 Z1554 32),Z2511,Z3331⟩,⟨⟨Z906,Z4149,Z906,Z906⟩,(R u44 Z1829 44),Z2675,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3880,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1143 21),(R u106 Z2161 106),Z2911⟩,⟨⟨(R u76 Z546 76),Z3992,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1393,(R u106 Z2373 106),(R u121 Z3137 121)⟩,⟨⟨Z765,Z4086,Z765,Z765⟩,(R u32 Z1614 32),Z2594,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),Z1958,Z2793⟩,⟨⟨Z404,Z3909,Z404,Z404⟩,(R u32 Z1187 32),(R Z2217 u108 108),(R u121 Z2935 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4011,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u85 Z1490 85),Z2413,Z3205⟩,⟨⟨(R u76 Z804 76),(R Z4107 u100 100),(R u76 Z804 76),(R u76 Z804 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2644,Z3519⟩⟩,⟨⟨⟨Z113,Z3818,Z113,Z113⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R u63 Z2824 63)⟩,⟨⟨Z459,Z3951,Z459,Z459⟩,(R Z1229 u96 96),(R u37 Z2291 37),(R u57 Z2953 57)⟩,⟨⟨(R Z669 u69 69),Z4031,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1519,Z2465,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4135,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1808,Z2660,Z3578⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3858,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1106 85),Z2052,(R Z2884 u64 64)⟩,⟨⟨(R u106 Z504 106),Z3971,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1309 u28 28),Z2349,(R u121 Z3040 121)⟩,⟨⟨Z713,Z4052,Z713,Z713⟩,(R u63 (R u32 Z1560 32) 63),Z2548,Z3341⟩,⟨⟨Z924,Z4154,Z924,Z924⟩,(R u44 Z1836 44),Z2682,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u37 Z1915 37),Z2765⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,(R u85 Z1156 85),(R (R u106 Z2167 106) u108 108),(R u57 Z2923 57)⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,(R u92 Z1429 92),(R u63 Z2385 63),Z3158⟩,⟨⟨Z772,Z4090,Z772,Z772⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2618 u59 59),Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),(R u37 Z1970 37),Z2797⟩,⟨⟨(R u1 Z411 1),Z3914,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1197 32),(R Z2221 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z621,Z4017,Z621,Z621⟩,(R u32 Z1501 32),Z2426,Z3209⟩,⟨⟨(R u76 Z810 76),(R Z4111 u100 100),(R u76 Z810 76),(R u76 Z810 76)⟩,(R Z1734 u42 42),Z2648,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),Z2019,Z2842⟩,⟨⟨(R u76 Z486 76),Z3956,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1242 57),(R u101 Z2313 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z675,Z4037,Z675,Z675⟩,Z1536,(R Z2482 u108 108),Z3319⟩,⟨⟨Z883,Z4139,Z883,Z883⟩,(R Z1812 u100 100),Z2664,Z3614⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3862,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1110 85),(R Z2060 u100 100),Z2888⟩,⟨⟨Z528,Z3976,Z528,Z528⟩,(R Z1314 u28 28),Z2358,(R u92 Z3085 92)⟩,⟨⟨Z720,Z4057,Z720,Z720⟩,(R u63 Z1566 63),Z2563,Z3385⟩,⟨⟨Z930,Z4158,Z930,Z930⟩,(R u101 Z1889 101),Z2691,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,Z983,(R u101 Z1934 101),Z2770⟩,⟨⟨(R Z352 u69 69),Z3897,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),(R u44 Z2174 44),(R u57 Z2927 57)⟩,⟨⟨Z557,Z4002,Z557,Z557⟩,(R u92 (R u76 Z1436 76) 92),(R u63 Z2394 63),(R Z3180 u64 64)⟩,⟨⟨Z777,Z4096,Z777,Z777⟩,Z1659,Z2625,Z3501⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,Z1038,(R u101 Z1986 101),Z2804⟩,⟨⟨(R u65 Z437 65),Z3941,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1202 32),(R u44 Z2231 44),(R u121 Z2943 121)⟩,⟨⟨Z647,(R Z4022 u100 100),Z647,Z647⟩,(R u32 Z1511 32),Z2435,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z818,Z4126,Z818,Z818⟩,(R u106 Z1758 106),Z2652,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z2026,Z2859⟩,⟨⟨(R u106 Z495 106),Z3961,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1265 121),(R u101 Z2322 101),(R u121 Z2979 121)⟩,⟨⟨Z687,Z4042,Z687,Z687⟩,(R Z1547 u96 96),(R Z2486 u108 108),Z3325⟩,⟨⟨Z898,Z4144,Z898,Z898⟩,Z1822,Z2668,Z3618⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,Z1129,(R u121 (R u106 Z2093 106) 121),Z2900⟩,⟨⟨Z532,Z3981,Z532,Z532⟩,Z1341,Z2365,(R Z3099 u108 108)⟩,⟨⟨Z728,Z4061,Z728,Z728⟩,(R u63 Z1573 63),Z2583,Z3427⟩,⟨⟨Z941,Z4165,Z941,Z941⟩,(R u101 Z1895 101),(R Z2699 u100 100),Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
