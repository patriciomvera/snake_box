import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2740175 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 105562780467216) (lf 548871) (lf 548871)) (lf 3288703013) (lf 128106595147913) (lf 139104127590605)) (node (node (lf 25840603766799) (lf 15435874339) (lf 25840603766799) (lf 25840603766799)) (lf 1482805) (lf 132506252353737) (lf 2056371)) (node (node (lf 85837127663781805736230924) (lf 13423370312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187741) (lf 15101305051) (lf 141304358756543)) (node (lf 125906229502117) (lf 141300197744801) (lf 13134604257418382426180) (lf 3227975))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 3288719375) (lf 1794243) (lf 140203907735727)) (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 134153036538020) (lf 16443482309) (lf 16443547829)) (node (node (lf 1318945) (lf 17047249022) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 69825498701915) (lf 141304224555201)) (node (lf 100616656707719) (lf 1630403) (lf 1892455) (lf 3375457))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 1695823) (lf 132507192107185)) (node (node (lf 14429642887) (lf 125356405981236) (lf 14429642887) (lf 14429642887)) (lf 1107989974220161190) (lf 135804653068487) (lf 8389615675)) (node (node (lf 15100813471) (lf 138552827412566) (lf 15100813471) (lf 15100813471)) (lf 106115691372703) (lf 140202699612319) (lf 3244303)) (node (lf 10920688686960707141640) (lf 8412634141899923931268) (lf 128108608659657) (lf 3506535))) (node (node (node (lf 110512261111941) (lf 12080930868) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 62128917192781) (lf 1007667)) (node (node (lf 1269787) (lf 131953610063926) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 14967087323) (lf 141304224653533)) (node (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 9371810785588483047582) (lf 141302345490593) (lf 3473717)) (node (lf 1044928033423917192) (lf 127007486173319) (lf 1941739) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 117657408552976) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 1044945627757707400) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 16107044899) (lf 96217938927759) (lf 96217938927759)) (lf 33538930286629) (lf 8855446076609906966728) (lf 9224480056518695862450)) (node (node (lf 990895282853224602) (lf 15033983072) (lf 990895282853224602) (lf 990895282853224602)) (lf 139100906021021) (lf 14832853149) (lf 9445881521099733975230)) (node (lf 8412490009117514285188) (lf 141300197630113) (lf 107598678076771388835266596) (lf 3490121))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 7315497029) (lf 131407143362735)) (node (node (lf 12013756563) (lf 11275165736) (lf 12013756563) (lf 12013756563)) (lf 34638441930775) (lf 16376283332) (lf 17114783927)) (node (node (lf 35736342749201) (lf 126457259802696) (lf 35736342749201) (lf 35736342749201)) (lf 35738356211743) (lf 69825364418591) (lf 1157564758318907584)) (node (lf 127005875364007) (lf 55530236715013) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 118209782145171) (lf 131953475846196) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 999917328870719638) (lf 16980599003)) (node (node (lf 12953329821) (lf 15033262176) (lf 12953329821) (lf 12953329821)) (lf 140200686117023) (lf 140202699514015) (lf 3522847)) (node (lf 97318121824421) (lf 47833655336967) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 7379454313395251101828) (lf 12886237248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855234388183685070992) (lf 62127843385361) (lf 13651140117477859147826)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 12819325083) (lf 14967070931) (lf 9445872513900345131228)) (node (node (lf 1466531) (lf 16913358972) (lf 1466531) (lf 1466531)) (lf 35738356228145) (lf 1153045214564942032) (lf 3424567)) (node (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 131951059927056) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 927837191354310790) (lf 17046683683) (lf 927837191354310790) (lf 927837191354310790)) (lf 93091568025196665124454420) (lf 6107619411) (lf 958517)) (node (node (lf 86441664369572614550765582) (lf 15436636262) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 139103322218701) (lf 141304359002353)) (node (lf 56628540153895) (lf 1153027620231053472) (lf 128108474179749) (lf 3342667))) (node (node (node (lf 4764917767) (lf 15771861020) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 139649252048936) (lf 47832447049751) (lf 47832447049751)) (lf 11437233557518980268054) (lf 48934106587207) (lf 950360)) (node (node (lf 53328528777233) (lf 138551887888456) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 123710025162959) (lf 3293443)) (node (lf 8486322024707362447522) (lf 112713432342661) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 11342520455) (lf 126454441230366) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 9076798001593970114710) (lf 9372081034554964132026)) (node (node (lf 12953329809) (lf 139653010145376) (lf 12953329809) (lf 12953329809)) (lf 105015642808479) (lf 1843297) (lf 3424553)) (node (lf 128104984289447) (lf 118211393167559) (lf 132506789159081) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 13422362659) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 114912858284177) (lf 2007251)) (node (node (lf 837756402579759250) (lf 125357211287616) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 16846119067) (lf 9335178535360133824700)) (node (node (lf 55528894275589) (lf 139654889193596) (lf 55528894275589) (lf 55528894275589)) (lf 11806208975238779568160) (lf 1153045214564843680) (lf 3375425)) (node (lf 1925293) (lf 40136939708425) (lf 68726792429645) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 1925325) (lf 140203907735783)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574692) (lf 1728659) (lf 16980549861)) (node (node (lf 87421577519247) (lf 16107724912) (lf 87421577519247) (lf 87421577519247)) (lf 139100905971885) (lf 14832738461) (lf 141304358904001)) (node (lf 88859811084653856798556166) (lf 581699) (lf 8707908163813707907236) (lf 3473751))) (node (node (node (lf 11208302727) (lf 10603487262) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 13758931085) (lf 1657386792661942320)) (node (node (lf 10671546503) (lf 13087703092) (lf 10671546503) (lf 10671546503)) (lf 105015642742935) (lf 12617996333166656897046) (lf 720952)) (node (node (lf 88521357631633) (lf 126458199326806) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405495) (lf 123710025097375) (lf 3482023)) (node (lf 1384489) (lf 15369609413) (lf 9076843046387410583718) (lf 3359079))) (node (node (node (lf 92918464454789) (lf 139648580960286) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 1712209) (lf 958547)) (node (node (lf 1310870) (lf 123157516910646) (lf 1310870) (lf 1310870)) (lf 3825639465) (lf 6510288969) (lf 14020088513050675216444)) (node (node (lf 8265006124671624773776) (lf 131956697071716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084410014100092207262) (lf 12986944728738332016672) (lf 3309867)) (node (lf 128104984289417) (lf 118210990497927) (lf 1080992019110232232) (lf 3219847))) (node (node (node (lf 918828891648401540) (lf 15033172003) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550856883) (lf 123709085556937) (lf 2023635)) (node (node (lf 981886983952621714) (lf 131954281152576) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 68725718605853) (lf 1720444884832075838)) (node (lf 99517145063557) (lf 106115691421873) (lf 15504023779) (lf 3522881)) (node (lf 1532067) (lf 12101460473106039078920) (lf 132507057823917) (lf 10939924496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664225296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 128106595131529) (lf 139104127590573)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 33538930286643) (lf 123709085524113) (lf 1859795)) (node (node (lf 121508719763613) (lf 14362001475) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472891) (lf 139103322218715) (lf 140203773386943)) (node (lf 125905692565637) (lf 106115557105825) (lf 13134604257418382426148) (lf 3375433))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 1925339) (lf 132507191861423)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 134155184259268) (lf 2007221)) (node (node (lf 18144022470673) (lf 117661166649416) (lf 18144022470673) (lf 18144022470673)) (lf 9298010295745849426076) (lf 69825498701911) (lf 141303419248833)) (node (lf 127005875314855) (lf 1728707) (lf 1612349146651181126) (lf 3408225))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 7449731087) (lf 132507057856689)) (node (node (lf 14429905047) (lf 126455917625396) (lf 14429905047) (lf 14429905047)) (lf 1107989974220161174) (lf 122609976533143) (lf 8523833435)) (node (node (lf 106113677910161) (lf 139652339056726) (lf 106113677910161) (lf 106113677910161)) (lf 140200686117047) (lf 140202699579599) (lf 3522835)) (node (lf 10920724715757726105608) (lf 1630279) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 11342585993) (lf 12214255651) (lf 11342585993) (lf 11342585993)) (lf 132503030800529) (lf 62127843418129) (lf 811091)) (node (node (lf 17044376608787) (lf 138550679928886) (lf 17044376608787) (lf 17044376608787)) (lf 12685107379) (lf 14832853203) (lf 141304224522429)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 9371806279240076607646) (lf 123709890896033) (lf 3522869)) (node (lf 1044931881915957384) (lf 127008023044231) (lf 1958123) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 1044949476249747592) (lf 1957999)) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (lf 31339638464533) (lf 8855378520966094717072) (lf 2007157)) (node (node (lf 990895282853224588) (lf 15301640259) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115557138605) (lf 15101305037) (lf 9445881521099197104318)) (node (lf 8412526037914533249156) (lf 869299194305052832) (lf 13134604257418382180388) (lf 3195211))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 5167947789) (lf 140203773255855)) (node (node (lf 945853788618670227) (lf 15771959336) (lf 945853788618670227) (lf 945853788618670227)) (lf 31339772698647) (lf 134155184259268) (lf 16577781975)) (node (node (lf 53328528793617) (lf 13422649416) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956087) (lf 123710025195735) (lf 1157563658807279808)) (node (lf 127005338427527) (lf 11953832472922519257092) (lf 131407277777095) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 117658348077086) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 14027448463) (lf 9445818464107210014896)) (node (node (lf 100615985488007) (lf 138550545711156) (lf 100615985488007) (lf 100615985488007)) (lf 35737953558581) (lf 1108007568553951382) (lf 16980598971)) (node (node (lf 15100813469) (lf 15772418144) (lf 15100813469) (lf 15100813469)) (lf 105015911309471) (lf 8265145767599913156766) (lf 3227943)) (node (lf 92919941079177) (lf 56630687948871) (lf 132506789388489) (lf 3408241))) (node (node (node (lf 24740957921293) (lf 1597475) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320592) (lf 62128917192721) (lf 2023669)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 16845889723) (lf 16846151899) (lf 9445872513900345131196)) (node (node (lf 1859747) (lf 17047576702) (lf 1859747) (lf 1859747)) (lf 35738222010417) (lf 1013431976714698912) (lf 3473719)) (node (lf 1433773) (lf 8486466157489704943750) (lf 68727060930661) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 1695949) (lf 69826572574799)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996995749) (lf 5839151123) (lf 8389566565)) (node (node (lf 86441664369572064459407374) (lf 1925187) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 139101174472877) (lf 123709890863261) (lf 141304359002337)) (node (lf 56628540203047) (lf 1153027620096835744) (lf 130307497435301) (lf 3359063))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 15906513101) (lf 1974385)) (node (node (lf 10671546515) (lf 100067638165556) (lf 10671546515) (lf 10671546515)) (lf 11437260579666835849238) (lf 52232775721031) (lf 950328)) (node (node (lf 53330676293661) (lf 139651399532616) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705567) (lf 140202833862871) (lf 3350935)) (node (lf 8486285992611741450374) (lf 15369576645) (lf 9076870068535266394310) (lf 3424613))) (node (node (node (lf 13490004103) (lf 15771877406) (lf 13490004103) (lf 13490004103)) (lf 132503030849681) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 10805764233) (lf 13087719478) (lf 10805764233) (lf 10805764233)) (lf 4362543159) (lf 53332287348809) (lf 2072701)) (node (node (lf 15100813457) (lf 126459138850916) (lf 15100813457) (lf 15100813457)) (lf 140200551833775) (lf 106389051217826615441096736) (lf 3457321)) (node (lf 97318121808009) (lf 127007486189767) (lf 1080992019110461640) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 13423108168) (lf 95118293082253) (lf 95118293082253)) (lf 12282405043) (lf 132506252353743) (lf 2007219)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (lf 99517413531813) (lf 11806208975238779502624) (lf 1153045214430625952) (lf 3408193)) (node (lf 1433763) (lf 12101460473106039095364) (lf 68726792429613) (lf 3539327)))) (node (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 1695939) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 134153036538034) (lf 14698602707) (lf 2072821)) (node (node (lf 8191075032088930599054) (lf 16912449603) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971869) (lf 16980353181) (lf 141304358772929)) (node (lf 100617059377319) (lf 680003) (lf 9003056068993060733092) (lf 3490135))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 12282224791) (lf 109963242962996) (lf 12282224791) (lf 12282224791)) (lf 135802505322647) (lf 12617969311018801217558) (lf 2056315)) (node (node (lf 106113677910173) (lf 14362173526) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 140202833862815) (lf 3514795)) (node (lf 26940786663461) (lf 13758931077) (lf 9076870068535266164902) (lf 3408231))) (node (node (node (lf 110510650499205) (lf 11274616867) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 53331750412361) (lf 958515)) (node (node (lf 1228936) (lf 125356540198966) (lf 1228936) (lf 1228936)) (lf 4362543145) (lf 1794139) (lf 14020088513050138345532)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 12986944727638820388896) (lf 3326251)) (node (lf 792726454291169416) (lf 127007083520135) (lf 1080992018976014504) (lf 3375485))) (node (node (node (lf 918828892453732493) (lf 15033720928) (lf 918828892453732493) (lf 918828892453732493)) (lf 12282388627) (lf 132505178579145) (lf 2023603)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 68725987057741) (lf 1720444884831944766)) (node (lf 125906229469349) (lf 106115691421857) (lf 8634112179769926238370) (lf 3547567)) (node (lf 1925307) (lf 114912455614661) (lf 139104396091597) (lf 92368640737296))))) (node (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 1044949476249747652) (lf 8855504637150434525356)) (node (node (lf 9961593105863934074886) (lf 1925155) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 31339638579237) (lf 132505178546321) (lf 1859763)) (node (node (lf 846764701413228684) (lf 14362894422) (lf 846764701413228684) (lf 846764701413228684)) (lf 103916399665309) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 125906229436549) (lf 141300197728433) (lf 13134568224772871192612) (lf 3424585))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 12013723795) (lf 125355600674856) (lf 12013723795) (lf 12013723795)) (lf 34638441930803) (lf 14765670596) (lf 17114783975)) (node (node (lf 35736342749213) (lf 123158724870216) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 53332690001951) (lf 1157564759124345056)) (node (lf 127004935774343) (lf 1859779) (lf 1612349146651181094) (lf 3440993))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 14027448519) (lf 141303419314353)) (node (node (lf 100615985488019) (lf 12080472116) (lf 100615985488019) (lf 100615985488019)) (lf 1107986125593821334) (lf 135804116066455) (lf 8523833403)) (node (node (lf 123708011454623) (lf 125359358771296) (lf 123708011454623) (lf 123708011454623)) (lf 106115691307167) (lf 122609976598687) (lf 3522845)) (node (lf 10920724719606218145800) (lf 47834058006599) (lf 132506789404873) (lf 3211631))) (node (node (node (lf 13490069641) (lf 12215148598) (lf 13490069641) (lf 13490069641)) (lf 7084346957107568115856) (lf 62128917192777) (lf 811059)) (node (node (lf 32437673631771) (lf 139650191573046) (lf 32437673631771) (lf 32437673631771)) (lf 12685107355) (lf 16846135515) (lf 139104664395965)) (node (node (lf 1351843) (lf 139653412798566) (lf 1351843) (lf 1351843)) (lf 1581121) (lf 141302345474209) (lf 3359031)) (node (lf 1044931881915941000) (lf 8486466157489772093634) (lf 1925347) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 1044949476249731208) (lf 69826572574823)) (node (node (lf 96217938911367) (lf 16912449571) (lf 96217938911367) (lf 96217938911367)) (lf 93091568025198314593337380) (lf 8855446076609906966672) (lf 1024117)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 16980386013) (lf 9445881518900173848766)) (node (lf 8412526040113556504708) (lf 1153027620231151792) (lf 125909316706469) (lf 3244363))) (node (node (node (lf 882795696314450053) (lf 123155772080156) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879702671) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 29139004465171) (lf 131952670539816) (lf 29139004465171) (lf 29139004465171)) (lf 11437260579666835947558) (lf 16376365252) (lf 16577781943)) (node (node (lf 53330676293663) (lf 15772221512) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 140202833862875) (lf 3227907)) (node (lf 127005875298439) (lf 13758963909) (lf 131407277777063) (lf 3539297))) (node (node (node (lf 9731907719) (lf 123155906297886) (lf 9731907719) (lf 9731907719)) (lf 132503030849705) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 118208171532423) (lf 139650057355316) (lf 118208171532423) (lf 118208171532423)) (lf 31339772813353) (lf 1108003719927611542) (lf 17114816731)) (node (node (lf 123705863938193) (lf 131956428636256) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866551) (lf 9371954918371161129118) (lf 3375401)) (node (lf 128104447402149) (lf 56630687883271) (lf 132506789388457) (lf 3457393))) (node (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 123709085573321) (lf 2056437)) (node (node (lf 120407060603027) (lf 117660629778496) (lf 120407060603027) (lf 120407060603027)) (lf 16845856923) (lf 14967070875) (lf 9445872513900345000124)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 96716463925156082222497824) (lf 1153045214564941984) (lf 3506487)) (node (lf 1417379) (lf 1646665) (lf 62129722662989) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 139647641436176) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 1679555) (lf 69826572574767)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 134702859460773) (lf 1761491) (lf 8389566517)) (node (node (lf 105014166282391) (lf 1925315) (lf 105014166282391) (lf 105014166282391)) (lf 139101174472861) (lf 139103322218653) (lf 141304359002305)) (node (lf 56628540137479) (lf 1597507) (lf 9003074085041039229124) (lf 3408215))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 12282159251) (lf 105565196386356) (lf 12282159251) (lf 12282159251)) (lf 11437260579116744491030) (lf 48934106488855) (lf 7785349176)) (node (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672799) (lf 123710025162911) (lf 3416479)) (node (lf 8486322021408760414342) (lf 13490495621) (lf 9076870068535266394278) (lf 3457381))) (node (node (node (lf 110512261111943) (lf 131951999451166) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 16040714383) (lf 1007733)) (node (node (lf 10738647176) (lf 109963377180726) (lf 10738647176) (lf 10738647176)) (lf 3825655849) (lf 6510288983) (lf 14020088513050675347548)) (node (node (lf 15101075617) (lf 15301697636) (lf 15101075617) (lf 15101075617)) (lf 140200551833759) (lf 12986944728738600517664) (lf 3522857)) (node (lf 128104984289445) (lf 113812943986823) (lf 1080992019110461608) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 12550840499) (lf 123709085573265) (lf 2056439)) (node (node (lf 981886983952629915) (lf 12885778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 1810525) (lf 2089087)) (node (lf 95119098552453) (lf 11806208975238511067168) (lf 1859683) (lf 3440961)) (node (lf 1532079) (lf 12101460469257547055112) (lf 139104396091621) (lf 85771570872336)))) (node (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 1794255) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 134152566751396) (lf 14430134419) (lf 16980549813)) (node (node (lf 8191210140627843072142) (lf 16913031292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905906333) (lf 9298167940976811278492) (lf 141304224686305)) (node (lf 96218610196615) (lf 811075) (lf 9003074083391570215076) (lf 3539287))) (node (node (node (lf 10134610055) (lf 92369580261406) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 14832738445) (lf 132507192107241)) (node (node (lf 14429708439) (lf 117659824472116) (lf 14429708439) (lf 14429708439)) (lf 135801968320663) (lf 12617996333166656798742) (lf 8523849851)) (node (node (lf 10805829777) (lf 15772336214) (lf 10805829777) (lf 10805829777)) (lf 140200686117051) (lf 140202699612375) (lf 3547567)) (node (lf 31338833174537) (lf 125907840311429) (lf 9076870067985174806694) (lf 3424615))) (node (node (node (lf 11342520453) (lf 11275624488) (lf 11342520453) (lf 11342520453)) (lf 132503030833297) (lf 62128917192783) (lf 1007715)) (node (node (lf 10738647176) (lf 126456051843126) (lf 10738647176) (lf 10738647176)) (lf 1531963) (lf 6241869907) (lf 14020088509751603462204)) (node (node (lf 303139) (lf 139653278580836) (lf 303139) (lf 303139)) (lf 9371810785588751548574) (lf 123710025212065) (lf 3375413)) (node (lf 1044931881915957412) (lf 127008023109831) (lf 893035) (lf 3391869))) (node (node (node (lf 918828892453707908) (lf 15301640227) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 132506252353741) (lf 2056419)) (node (node (lf 51131384569883) (lf 139650862661696) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810909) (lf 68725987057693) (lf 1720444884026638398)) (node (lf 125905424130181) (lf 106115691323553) (lf 1876069) (lf 3227973)) (node (lf 1053944579064430754) (lf 128106595147973) (lf 139104396091565) (lf 98965710602256))))) (node (node (node (node (node (lf 1204357) (lf 109960827043856) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 936859236700815496) (lf 9298240007368015970476)) (node (node (lf 113809185431687) (lf 1925283) (lf 113809185431687) (lf 113809185431687)) (lf 33538661834773) (lf 132506252353681) (lf 1728691)) (node (node (lf 990879889489084556) (lf 15033172035) (lf 990879889489084556) (lf 990879889489084556)) (lf 139100906021045) (lf 16980353243) (lf 9445881521099734106302)) (node (lf 6641602578041397330052) (lf 141300197728417) (lf 13134604253569890156580) (lf 3457353))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 6241787981) (lf 140203773452463)) (node (node (lf 14161207443) (lf 126455112319016) (lf 14161207443) (lf 14161207443)) (lf 34638441930791) (lf 16376365266) (lf 17114783959)) (node (node (lf 53328528793629) (lf 125357748158536) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956091) (lf 69825498701855) (lf 1157564759124213952)) (node (lf 100617059360903) (lf 1613893) (lf 1612345298024710182) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 14966989007) (lf 132506789224625)) (node (node (lf 118208171532435) (lf 15772057652) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220062870) (lf 1108007568553951430) (lf 17114833147)) (node (node (lf 10805813393) (lf 126458870415456) (lf 10805813393) (lf 10805813393)) (lf 140200686117039) (lf 140202699579551) (lf 3408159)) (node (lf 10920724719606218129416) (lf 56630687899719) (lf 132506789404841) (lf 3244399))) (node (node (node (lf 13490266249) (lf 12885426211) (lf 13490266249) (lf 13490266249)) (lf 8855301943827497320616) (lf 53331750363153) (lf 679987)) (node (node (lf 50029859676187) (lf 12885450816) (lf 50029859676187) (lf 50029859676187)) (lf 16845873339) (lf 14832853147) (lf 139104127525053)) (node (node (lf 1368227) (lf 16108052592) (lf 1368227) (lf 1368227)) (lf 35738356260921) (lf 141302345375905) (lf 3408183)) (node (lf 385069) (lf 7896134315035445444742) (lf 2056427) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 15771762704) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 647235) (lf 62129856897103)) (node (node (lf 927828394321764486) (lf 16912769148) (lf 927828394321764486) (lf 927828394321764486)) (lf 93091568007182266614972436) (lf 1728595) (lf 958565)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 15101304989) (lf 9408965512754617893054)) (node (lf 1368103) (lf 1153027620231151776) (lf 130307766132933) (lf 3293515))) (node (node (node (lf 2617434119) (lf 125354795368476) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 14027432133) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 1761367) (lf 16577650871)) (node (node (lf 35736342732817) (lf 131954818023496) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956063) (lf 123710025195679) (lf 3252619)) (node (lf 6715398561535624495238) (lf 125907840344261) (lf 128108608413863) (lf 3375461))) (node (node (node (lf 110510650499207) (lf 125354929586206) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 118209782145159) (lf 105565330604086) (lf 118209782145159) (lf 118209782145159)) (lf 3825655861) (lf 1108007568553853078) (lf 17114816699)) (node (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3408169)) (node (lf 97318121824393) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3482023))) (node (node (node (lf 86321394720901) (lf 1597603) (lf 86321394720901) (lf 86321394720901)) (lf 3691421747) (lf 132505178595529) (lf 2007267)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 14698569883) (lf 9445872513899808129212)) (node (node (lf 55528894308389) (lf 139654083887216) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779568176) (lf 9445746397716005126304) (lf 3522871)) (node (lf 1532077) (lf 48933166964805) (lf 62129722662957) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 7674638247921714299016) (lf 100066832859176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173668) (lf 1794259) (lf 7852564533)) (node (node (lf 122608365609119) (lf 16107044931) (lf 122608365609119) (lf 122608365609119)) (lf 103915996946589) (lf 16980353229) (lf 141304358904033)) (node (lf 88858040197222780681601030) (lf 565315) (lf 9003074085041039229092) (lf 3424599))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 14429642899) (lf 12080144436) (lf 14429642899) (lf 14429642899)) (lf 105015642841239) (lf 12617996333166656897094) (lf 7785349176)) (node (node (lf 10805829789) (lf 125358687682646) (lf 10805829789) (lf 10805829789)) (lf 69823216607263) (lf 140202833862863) (lf 3449251)) (node (lf 8486322024707295297670) (lf 125907571875973) (lf 8781695141208057757862) (lf 3539301))) (node (node (node (lf 9731907717) (lf 138549069316126) (lf 9731907717) (lf 9731907717)) (lf 132503030833321) (lf 8781650092566125265038) (lf 958563)) (node (node (lf 10738647176) (lf 117659958689846) (lf 10738647176) (lf 10738647176)) (lf 4362543157) (lf 5973401673) (lf 14020088513050675347516)) (node (node (lf 123708011454609) (lf 15772450916) (lf 123708011454609) (lf 123708011454609)) (lf 140200551768223) (lf 12986944728738600452128) (lf 3244331)) (node (lf 128104447385737) (lf 127008023060679) (lf 1049465172316979368) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 14362632278) (lf 918820095555379332) (lf 918820095555379332)) (lf 12148170899) (lf 132505178595473) (lf 2023651)) (node (node (lf 981886983818403986) (lf 15772155968) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 53332555816989) (lf 1720444884832075870)) (node (lf 125905692598437) (lf 11806208974138999439392) (lf 6913040483) (lf 3473729)) (node (lf 1925295) (lf 12101460473106039095304) (lf 132507057823949) (lf 86871082516496)))) (node (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 1925327) (lf 140203907735759)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 1098981675319574692) (lf 14698569875) (lf 2007269)) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7084401006900703232156) (lf 1826911) (lf 141304224686273)) (node (lf 127005338443943) (lf 1614019) (lf 9003074085041038983332) (lf 3318163))) (node (node (node (lf 13355835527) (lf 98966650126366) (lf 13355835527) (lf 13355835527)) (lf 62125695672337) (lf 15906480269) (lf 132507192107217)) (node (node (lf 12282159239) (lf 123157382692916) (lf 12282159239) (lf 12282159239)) (lf 855784546461073558) (lf 12617996332616565440534) (lf 8389615707)) (node (node (lf 12953329823) (lf 131955757547606) (lf 12953329823) (lf 12953329823)) (lf 106115691372719) (lf 122610245099679) (lf 3383707)) (node (lf 10920724719606218145828) (lf 15369543813) (lf 132506789404901) (lf 3457383))) (node (node (node (lf 13490004101) (lf 12080021539) (lf 13490004101) (lf 13490004101)) (lf 106114751733905) (lf 62127843434513) (lf 1007699)) (node (node (lf 1310856) (lf 15772074038) (lf 1310856) (lf 1310856)) (lf 4228358203) (lf 8255152219) (lf 141304224768221)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 9371810785588751483038) (lf 123710025113761) (lf 3391797)) (node (lf 8560081976655523119240) (lf 118211393151111) (lf 909419) (lf 3416479))) (node (node (node (lf 17043571204103) (lf 15302156388) (lf 17043571204103) (lf 17043571204103)) (lf 6863008549520194945170) (lf 123709085556881) (lf 2056403)) (node (node (lf 85837127663781805736280084) (lf 13422362691) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187765) (lf 68725718491165) (lf 14093884496544365527102)) (node (lf 99517413499013) (lf 141300197744817) (lf 59930162274341) (lf 3293509)) (node (lf 1417261) (lf 110514274869385) (lf 132507057627309) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ce092832906e1 0x25d616d82d3112d 0x25de1e384d3096d 0x25e647684d511dd) (w 0x25ee46b84d511b1 0xafe15f867b058d 0xa5e14b86730541 0x1bea163c2730585)) (q (w 0x25fe19a897d8d7a 0x2606106820f0209 0xcf619e834703f9 0x5a4c1c65f0df5) (w 0x15ca4c2c05300be 0x1f7c3d849878e36 0x1bba4c4c7cb0f63 0xa6a377c6f30cda))) (q (q (w 0x150c26346f3861a 0x1fa43c9498b8d4e 0xac24c7c783131b 0x1efc3b685a70cca) (w 0x1e643cd87390e76 0x1ce61e38191097a 0x25fa4c8c7e90ec9 0x1f7c3ee49938a4e)) (q (w 0x1b544cbc7a3132b 0x17c427d89998aaa 0x1664337859e89f7 0x167e0e7838a8b33) (w 0x17c633d86850b69 0x25a4cdc60d0df1 0x21e212807d010e 0x267633c867f0e09)))) (q (q (q (w 0x125c4cfc69b094d 0x1bec33082ae9343 0x1cdc39d87ed0eda 0x12e239bc7970f36) (w 0x19c425246678cce 0x19fc25344a5895a 0x1cee34d86e9095b 0x2c44d1c26f055d)) (q (w 0x1a6c36386e8934b 0x26a635384ca934f 0x1fa43f349ab817a 0x1bec4d7c7db135b) (w 0x26c635e85290db2 0x26ce05980b9002d 0x133a4dac0b10975 0xf44264c4c90cf2))) (q (q (w 0xed425444cf8a62 0x26e633f866d136f 0x1b544ddc9950f95 0x17d446049bd8c6a) (w 0x3724dfc8c91196 0xd140fe49c18282 0x4fc06e49c38676 0x271e2bb85a2938b)) (q (w 0x1bb24e4c68d0d69 0x1dca4e5c6c70e2a 0x17d44d349cd8fbe 0x23f44e7c8f911e2) (w 0x4fc42649d191f6 0x275606e89d382aa 0x272a4ebc6c70dd9 0x1e824ecc6a3061e))))) (q (q (q (q (w 0x27763f389db8fd2 0x1f4433449df8ab2 0x13542ac47d18e7e 0x278e38d856c93c3) (w 0x210a4eac9d511dd 0x3744ea81550282 0x27961ec804693ab 0x279e3df87cf0f31)) (q (w 0xafa4f4c6910d69 0xd5416149eb86aa 0x173c2ca49ed8d52 0x27c626a86b493df) (w 0x12dc4edc9db0f25 0x1ea63d587a893e7 0x13324fac7f10aae 0x14d426549f787ae))) (q (q (w 0x27ee32f86f693f3 0x1be24fec3ad0945 0x1b1c37549ff8d7a 0x280e35184a69403) (w 0x5cc0bd895703f9 0xcac37d4a0582ca 0x28263f48770940f 0x1f6a505c71313ad)) (q (w 0x26443b84a0d8fd2 0x28460b981fc941f 0x7f2509c67b0535 0xb3c35a4a1584aa) (w 0x28661d684a4942f 0xab250dc2610725 0x12042b94a1d8eca 0x28863f487c8943f)))) (q (q (q (w 0x17d43774a238f72 0x289e4f989e0944b 0x1e3a4c4c9890c75 0x7a420887590f3e) (w 0x178c31081fc8f1f 0xb12514c3030626 0x9dc14d4a2b8342 0x28be130838c945b)) (q (w 0x1ad2518c3d9002d 0xc3c3764a338d1e 0xe4251bc69d146b 0x1bb251cc13f0692) (w 0x1ccc3ad4a3b85e2 0x1254253473383d2 0x28f635482c28eb7 0xe3251fc1a1057d))) (q (q (w 0x29061878173067a 0x1bb2521c27b0585 0x7f2522c31b0d3a 0x151c4d54a478d96) (w 0x155c4ee897e8a8f 0x29263488a169357 0x292e204842f0815 0x1d7a526c20703f9)) (q (w 0x1464252475f8fbe 0x1532528c3ad149f 0xb5c35a4a5389da 0xc6c14d4a558d22) (w 0x29660cd82be94af 0x1f9a52dc34d03f9 0x29761ba8a099412 0x297e45f81551169)))))) (q (q (q (q (q (w 0x23b2518c3a11461 0x792530c93502aa 0x5244774a6384c2 0x59c0f04a658296) (w 0x14d42644a6782ca 0x29ae3f487b894d3 0xb12536c6c30df5 0xb12537c6790d0e)) (q (w 0x1d640f44a718d52 0x1a6c2868a0a8eb3 0x50429d857094e7 0x288651087e68a77) (w 0x29de37e8a758c72 0x8c41b14a798c1a 0x288437c4a7b85c2 0x17240d281e294fb))) (q (q (w 0x2a06227863094ff 0x113427084350849 0x1ba2541c5710ae6 0x3b42794a858ce6) (w 0x5cc0f240ed893e 0x9841c84a8784aa 0x17f412b86529513 0x2a364c184b89517)) (q (w 0x1e8439f87930fce 0x5a547c4d50ab2 0x78a548c0c1016e 0x3440fe80410492) (w 0x2a1c53380a504ea 0x2a4e0a480de950f 0x211e41d8847002d 0x2a5605e80c1016e)))) (q (q (q (w 0x21dc48289b31095 0x1abc16249b3952a 0x59c0b48865152b 0x2a440618864952f) (w 0x9cc34e8a569523 0x2fc05a801694af 0x2a3e2918a8e9533 0x78a54dc4d50979)) (q (w 0x239254ec5d104c2 0xe4a54fc9211532 0x248a550c149062a 0xdc2551c3dd07a6) (w 0x1f5c3f04aa5941e 0x2aa627e86d8954f 0x1b62555c4e50d11 0xcac1564aad89ea))) (q (q (w 0x8c4114838a955f 0xcac55282ac9563 0xdc44e687dc954b 0x1d443eb8774939b) (w 0x2ad61d9859a9567 0x12dc3f687d70f2d 0x1e943eb87848f2f 0x15641fbc3f70f0b)) (q (w 0x2ade36387048f4b 0xab43f687d70ed1 0x1f5439647698df6 0x181a55cc0030eae) (w 0x2aee2ca859b0422 0x7f255ec6d10d11 0x1b8c2554abf8632 0x2b0614e82970d0e))))) (q (q (q (q (w 0x2afa3a8c7d70ea1 0x1f7436c4abf860e 0x265c36c47358e6a 0x2846508829c8fbb) (w 0xa320bfc17f0539 0x19742c14ac384de 0x2b1e29184b6958b 0xab2564c6010b29)) (q (w 0xc740fe4acb84de 0x277437d431d8612 0xcbc293855913bb 0x46c174835a959b) (w 0x9dc055411b823a 0xd2c10681fc959f 0x9cc163829d0536 0x2b4e13c868895a3))) (q (q (w 0x1db43cdc7ab0f35 0x2b5613c81fc8edb 0x156a56bc6bd0db1 0xce41c74ad9932e) (w 0x2b763ed86d895b7 0x23824f9c9f30aa9 0x109256fc8db0bd6 0x194432584450bfe)) (q (w 0x1f742aa4ae18742 0x194410586488fbb 0x2b96324860915c7 0xac2573c6cf03f9) (w 0x1eac3c44ae98eda 0x1eae23585588f13 0x1cb6397872d0005 0xe32397c73f1439)))) (q (q (q (w 0x182239fc2310452 0x287632586510866 0x59c0d48ad50585 0x2bb6139829895d7) (w 0x1dba3aac73d0ea9 0x9dc00b476f8e7a 0x2bc60cf81fc95df 0x7a239ec73d0ec5)) (q (w 0x60457647639572 0x2bce3c2855a9573 0x7a257ac46507e5 0x199415641e98eae) (w 0x2bde32e85808eaf 0x7f23c6c78d0821 0xc140fe4af985fe 0xb9c5084305862e))) (q (q (w 0x1f3218bc5e70d02 0x28463d387cd8f9e 0xa6a57dc55b0c76 0x1f3c3c34afd841a) (w 0x119423588068f0f 0x2c06301859695ff 0x1d4a581c6610df5 0xd0c3834b058f9e)) (q (w 0x2b9e2f38ae6960f 0x1c1a584c27905dd 0x9400b4b0b8d8e 0x2c3e1df859a961b) (w 0x1c3a588c02b002d 0x276c2ac4b1386aa 0xefc2524b15897a 0x228429188b0962f))))))) (q (q (q (q (q (q (w 0x126413d86889633 0x26c03a84889637 0x1d3203ac1470126 0x26a244c7650fd2) (w 0x146c253476580c6 0xbf409387dc963b 0x17ac36a4b1f8d2a 0x2c8e24a84ca9643)) (q (w 0x1b3c0d7834d0e1d 0x37a592c16703ea 0x91c1b94b2780ce 0x2cae12083769653) (w 0x12ea596c2fd1045 0x1f8a15ac2b50eda 0xc2c57c476d8f9e 0x2cc60d4829b165f))) (q (q (w 0x1d92599c20d0641 0x288431b476584c6 0x283c1594a218dee 0xe9c25242b386ea) (w 0x197427a8581166b 0x2ce624a84a8966f 0x1bea3f4c7e90f5d 0x160a59dc529065e)) (q (w 0x2c415a4b3d8cca 0x10cc32542b5866a 0x5fc57c4b3f8ca2 0x29f431b4af98536) (w 0x1a04103829894fb 0x12a25a0c20b0dd6 0x22404d4b438056 0x2d1630686f68113)))) (q (q (q (w 0x39e07280e70f1d 0x1bda3f3c7e90fcd 0x1f5c3f64a7594ea 0x7ac0f7835e968f) (w 0x2d2e31381fc9693 0x131a553caa70f65 0x14ac2634b4d8a62 0x12742664b4f8936)) (q (w 0x13325a8c6af0192 0x81c14b4b53892a 0x16b43294b558726 0x14cc3844b578c9e) (w 0x2cba5acc6af0686 0x7f25adc30f12d2 0x1ee2180c3010622 0x169436b8311941a))) (q (q (w 0x1ee634985770bd6 0x283602180450589 0x169a5aec44f0c5d 0xac0c44b5f8cc6) (w 0x263e4c783f496c3 0x6ca5b1c5790b69 0x29bc1618b658462 0xe406e4b678d0e)) (q (w 0xb0c5068b6496d3 0x2d9606184cd058a 0x1ee635e860d0f71 0x2dae06f80230539) (w 0xe425b6c52912fd 0xcfc1804b6f84a2 0x2b6a5b8c3910726 0x96c12881fd0602))))) (q (q (q (q (w 0x19742d14adb96e2 0x2dd623c857296e7 0x1f5c3d94b778a22 0x2d1e5a387bc8f67) (w 0x1af453a46ff8dfe 0x1efe3e787be94eb 0x2a5a5bcc4730ae1 0x2d965b28a978186)) (q (w 0x2dee23985310ae1 0x141629585050ad9 0x59c11480bf0365 0x37a5bec2c10586) (w 0x2040734b7f80be 0x1fc04087629703 0x43c08880e501c6 0x17ac36b407f8246))) (q (q (w 0x182c1e185bc8103 0x13342d782c481cb 0xb125c2c0c31707 0x1ed25c3c18f015e) (w 0x13d425247b58f9e 0xa6c1708b328f9f 0x54c06c4b33853a 0x2e2e11483909713)) (q (w 0x7f25c6c6810535 0xe4c19c833f04b6 0x6a41604b8f871e 0x2e4e34686b09723) (w 0x2c425cac4d70d61 0x2c4625384a5014e 0xb025cbc33903f9 0xa5a5ccc6a90686)))) (q (q (q (w 0x1c6c5ac4b9b8046 0x2e76139829a96b3 0x6bc5b4c04116d1 0x5540dc8ab1173a) (w 0xe942108abc9563 0x2dac54c4abd8746 0x5540fb8abd173f 0x2e7a5d0c2bd04e6)) (q (w 0x5545d08b2f122a 0x2e7e13982ff061e 0x1c1a5d0c15501b1 0x8a45978ae70bc6) (w 0xaf45cf871b0722 0x2e7e5d0830b02aa 0x1a1c13b8b0d0951 0x1d4c3b686d8961b))) (q (q (w 0x5b458881c109ea 0x1040248b0d053a 0x239435e80d901be 0x1a3411483910e36) (w 0x234c46f88e3165e 0x63c0aa82d5173e 0x706558830f05e2 0x8c415c8041035d)) (q (w 0x1db62fa86ea8ea7 0x179c2f086eb12d1 0x2bb41c9820703fa 0x11a453c4ab196b6) (w 0x7043a98ba094f3 0x1fa43c941c18372 0xb5446f47938b0e 0x29361158a4c8fd3)))))) (q (q (q (q (q (w 0xa825cfc03b0b71 0x2e8e1858393040e 0xa6c15082751499 0xc3c47142a18726) (w 0x1b4c3908ab0974b 0x2af2558c33f0672 0x2e8454c82bb122a 0x2dac5cc83391562)) (q (w 0x12a2558c15504e6 0x2a6433c8abd873e 0x2dac55882bf0582 0xe3a558c15504e6) (w 0x554471830f0542 0x238a5d3c7e905aa 0x2e9c3908ba985aa 0xa6c5cd8aee974f))) (q (q (w 0x2eae0aa80de95df 0x2c3414e8b6b0311 0xdc469830b0d46 0x234c3518aee975b) (w 0x135c46a4aef806e 0x29c2548b930766 0x2dac548801711ae 0x2bbc5d686a1161a)) (q (w 0xa62548c8d3006e 0xa72577c66f0d0a 0x16f2586c66f0d0a 0x1a8c59c4bad8d56) (w 0x2ec61178706975f 0x19425d9c4330ae5 0x26c25dac5cb0902 0x1ac0734bb7866a)))) (q (q (q (w 0x1ae09180ff0202 0x16e2073c6a50b69 0x3fe2bc85bf0d56 0x3625dcc04b07f1) (w 0x2eac0aa81b91522 0x2ef61288b2e9777 0x2ea25dfc2d51775 0x2e9e5df8ba70d3a)) (q (w 0x7065d381c11561 0x2ac6336866b160d 0xb120e0c6a30381 0x1a2c3584ba7835a) (w 0xe4419f8b2e9753 0x1f2c31a4bbf8726 0x2a641d18abc9783 0x5543518b6b01b2))) (q (q (w 0x2c442a4abd84e6 0x2eec5d24bc391c2 0x1ffa5d2c1550726 0x238454882451712) (w 0x1c843918bab11c6 0x8f40aa81b9174a 0x7060e08abd05aa 0x6ca548c2e106bd)) (q (w 0x1c1c16086210c32 0xcbc4d84abd8d52 0x296e1a98a5a974b 0x36c35080230311) (w 0xc825ddc29b052e 0x8241328bc583ea 0x1a840c2829c978f 0x2f2e30587069793))))) (q (q (q (q (w 0xb025e6c50d1621 0xd4c3838bcf846a 0xb125e8c6a90d8e 0x2f4e13982c70462) (w 0x5c01d803508ad 0x3d421280ab0c46 0x144428185630aba 0x1bf25eac5f50dd2)) (q (w 0x18341b98bd79412 0x8c5ea818897b3 0x52c0a080db053a 0x2f4c0fe4bd583fa) (w 0x101a5edc6750d96 0x6cc26b88eb07a6 0x158c21282c11726 0x2c4428585010cf2))) (q (q (w 0xc840fa82e10952 0x2f7647b88e90da6 0xac5ee8bcd11f5 0x6e4351829d02fe) (w 0x5fe476827311d2 0x5fc5e6c6a30535 0x15dc2d2417f84e6 0x2e463568b9097bb)) (q (w 0x30c0a580d302fd 0x233c47480bf1532 0x5fe16d81c105aa 0x2a640bf86a316d5) (w 0xb54467827311d2 0xb1a0bfc1c105b6 0xb845408bdf8d5a 0x164c190840503ea)))) (q (q (q (w 0x2ed42e586530bea 0xc825dac20d0902 0x29bc170867517aa 0x1a401c82bf058a) (w 0x8340118189176a 0x9cc06d829d0536 0x2a425dac14b1712 0x2ed25f0c2c717a6)) (q (w 0x1a8c37a88f711d2 0x6e411e824511f2 0x2e2440082d5119e 0x2ed60e082db02fe) (w 0x2ac07a8503094d 0xc1c0fe8bd30cf2 0x8340a5814111ee 0x2f8e139829b053a))) (q (q (w 0xb1c5f2c6790155 0x2f8c19082e105ca 0xa6c14e820d0296 0x29e447c4be384e6) (w 0x23cc4768bd50a52 0x19d435686af0642 0xb14537832505c2 0x261401c88eb057e)) (q (w 0x8340118be3002e 0x6e406d829d0536 0x2e24400827311ee 0x504421814b11d2) (w 0xb6c0bf82d5119e 0x26163518bb50382 0x9cc53ccafd0539 0x23dc35482c714b6)))))))) (q (q (q (q (q (q (q (w 0x2e2629989a895fb 0x261447e86a315f9 0x70416d82d5119e 0x5fe0bf80d902fe) (w 0x2616003800501a1 0x2bf6294832f17b1 0x2dac14e85651621 0x9cc05f8a990d46)) (q (w 0xc9415f4b1191d2 0x2f8433c84a6976b 0x2f5637a82730536 0xb1c5f08b491775) (w 0x5042b28bd50cd6 0x1bd413981b901b2 0x183431b4bbb9622 0x296c3518a7897ab))) (q (q (w 0x23f43548b11058e 0xb6c13988f71776 0x233a0bfc17f0382 0x37a588c2db05aa) (w 0x1dec3bc4bbb8aca 0x2f8e3f983730ef3 0x5fe0e0817f1621 0x18ea0e0c229057d)) (q (w 0x296c1634be788d2 0xf1c2bb85a697d3 0x2fb60c0829897d7 0x2f825f7c6e70c9d) (w 0x9cc14d8bd315a2 0x2f863548be895a3 0x2fa61a186a9058d 0x2fc61398bd1157d)))) (q (q (q (w 0x6225f9cae70e0d 0x2fd614e84a90766 0x2fde24085c50815 0x2fe60a289c30721) (w 0x1ef25fdc0410581 0xa8c54b47bd8fae 0x5940b4829c8faf 0x5fc5fec6a3152f)) (q (w 0x2ffe28684a682ff 0x22ec600c4d71725 0xc4c18181fc9807 0x301e06180d8980b) (w 0x2e4c4654c09917a 0x129426b850d1817 0x37c02f80251176 0x303454c80d8981b))) (q (q (w 0x22e416d855114be 0x297c604817f05b2 0x5fc2a882d905b6 0x7ac0fa83229533) (w 0x30141178b0a9813 0x303e2bc85b2981b 0x70619f81c10721 0x37c608c0250951)) (q (w 0x12da609c6790cd6 0xd0415f4c15878e 0x1af45f18b3a982f 0x1dec3a44c19865e) (w 0xb6416a88b28e93 0x30762c786e89837 0x2a660bf8a991835 0x5fc54c82d910c1))))) (q (q (q (q (w 0x2a661ed8bf682ff 0x20825fbc6bd1675 0x2b9a60fc8e305f6 0x308638687090c42) (w 0x308e49882fb1051 0x17f42fa8b610539 0x129c252873b0d0e 0x164c3024b618a1a)) (q (w 0x1a1c21b829d14f2 0x143425384a50e76 0x2fdc1978a5c984b 0x309e2f0873a94bb) (w 0x2d865b0850d184a 0x309613980bb13d9 0x2ef65df8bbd171d 0x2efe185825b0725))) (q (q (w 0x2b9c0fe834f0e11 0x1a042f086ea9853 0xc3c1c7829b0542 0x1c2c33a870c8543) (w 0x2d0452386ec8e17 0x9cc13b80d08e1b 0x30b6294897c9857 0x9e013820f0311)) (q (w 0x9a3a9c1670ea5 0x59c0da402782ca 0x6c60b381b0836b 0x1b4213fc16904fd) (w 0x178c31846d18bce 0xfae1d083ea8c63 0xf92316c5e30c59 0xe841f443e58742)))) (q (q (q (w 0x15ee1d2857a87d3 0xf021f3c3a107cd 0x59c0d743c1873e 0x6de0b381b6835f) (w 0x18ba0d9c1670365 0x1784302462f8bc6 0x181e2f086068c0b 0x622304c5e10c11)) (q (w 0x5940c3418982ca 0x62e0b2818a830f 0x2a020c6c1650319 0x5945264a818bc6) (w 0x2d762f18b5c949b 0x6620cbc15f032d 0xe641e7419982be 0x185e2ef8616879f))) (q (q (w 0x29fa1d5c3970755 0x224c54f4a7f80aa 0x2ad634f8ab4953f 0x2c3a580c6991601) (w 0x1a8c2544b0f8d3e 0x2d0618c8b40985f 0x2b02541c39f1505 0x1ab45754ac18d3a)) (q (w 0x2b860f88ae095d7 0x2d9a18bc66d062d 0x1a4c27d4b678cf2 0x2c7e27e8b1e89f7) (w 0x2e1257cc00915f1 0xe146064b858d56 0x29060b28a40981b 0x21a5b2c2a316c9)))))) (q (q (q (q (q (w 0x1cc400140878022 0x2863a180a08007 0x1042398c78b0821 0x1f4c33444118f22) (w 0x1dec3a246698fbe 0x2863bd80a08e87 0x1d2a398c7d90e61 0x1f543be47458faa)) (q (w 0x1dee3ea87808e97 0xa3bec79f0efd 0x245400b40038f3e 0x106e20d80168eff) (w 0x5a1d1c3a3002d 0x21ac00b439f873e 0xe561ca80168f03 0x5a1d0c3a1002d))) (q (q (w 0x105400b43a5874a 0x10862108016882b 0x5a3c5c89d002d 0x240400b4791921a) (w 0x1f4e47480168f3f 0x5a3eac91d002d 0x246400b47d99242 0x21ae48280168fbf)) (q (w 0x5a44ec8d3002d 0x242400b48d39222 0x22e645c801691d3 0x5a402c805002d) (w 0x542124017904e 0x209e4378424802b 0x1092005c00b0849 0x221c41340118022)))) (q (q (q (w 0x1dfe443877e884b 0x1e022bdc16b0af5 0x21b41ca478182b6 0xe960b583a4872b) (w 0x1e423c5c85d0f15 0x21cc3cf479190fe 0x1f4e43487d28f3f 0x1f623eac88f0fa9)) (q (w 0x222c3ef47d99126 0x209e43b886a8fbf 0x234a435c8651139 0x21ec474486f9106) (w 0x22e643088b8913b 0x5a3fcc7f91009 0x1a745a040179036 0x234e57582be900b))) (q (q (w 0x3032474c12d1599 0x1abc5b2490186f2 0x21e0028086920b 0xe8a484c273150d) (w 0x187c486c0110016 0x1f4a488c499133a 0xdb248ac0bf016a 0x246619489a5141e)) (q (w 0x17ec48885371219 0x1cec24c84970bc2 0x243634d850d094e 0x129424c83b50745) (w 0x244634d850d094e 0x12042e583b30819 0x29e40118188923b 0x2d41cf4921853a))))) (q (q (q (q (w 0x2cf41464a87817e 0x1f943f0873d0f66 0x1a540b785eb0dae 0xca405882ae959b) (w 0x206349808095d7 0x68c59ec6ad0b71 0x1fcc3b782ae9683 0xcd45b682cf16cb)) (q (w 0xc82606c0b104de 0xa742cb82750bf2 0x5ec3508b0d052e 0x11f43244c318b9a) (w 0x14dc0084c338bee 0x8543764c358a5a 0x19fc61cc605186f 0x1a6c25384a5086e))) (q (q (w 0x9aa61dc50d0e76 0x3f436a4c3d8456 0x1d244ca810f0102 0xcd45b687f30fd6) (w 0x3f62f586bd0a52 0x30fe19a82cf1349 0x29e4620c3210535 0x1aca621c6810d9e)) (q (w 0x296c51e4c45859e 0x311e16b86b2947b 0x2f9e12385eb17cd 0x312624085d10815) (w 0x312e16982d71165 0x313645d83c71185 0x313e2e386190c95 0x2adc384823706b1)))) (q (q (q (w 0xf243964c518d8e 0xf2625c84bd0926 0x124e464860d1185 0x314e197832911c9) (w 0x102262ac2d30d65 0x2d405f8a870742 0x31660bc829c98af 0x317634e8c5b84e6)) (q (w 0x207a621c66d1885 0xe8a62fc2f905f6 0x1ba2630ca6f0342 0x1a3c4ad4c399872) (w 0x11cc2b44c638d1a 0x12641cf4c658a6e 0x31a62528a0318cf 0x31ae424832911a9))) (q (q (w 0x31b634786911181 0x31be25184371871 0x31c630c85c70be1 0x20207ec69301f9) (w 0x1ec44ca86dd166e 0x1a4c5f385eb0f96 0x43c5c08110966f 0x2462041c1110106)) (q (w 0x1e2a48cc2f70596 0x22e25c0c0bf016a 0x2b9a5f3c0bf016a 0x1c1c2da85f9033e) (w 0x15e43528619189e 0x1ed42c14c738b9a 0x2b34146865d0ec2 0x31d62f5816f0d2e))))))) (q (q (q (q (q (q (w 0x240463bc3470721 0x9645cb4901980a 0x2e5e1c9838f049e 0x93c63cc33f0721) (w 0xe3a63dcb97180a 0x198463a49019202 0x197436a4acd959a 0x1a4c3d889950b06)) (q (w 0x2bce57983f898eb 0x181263ec16d0b0d 0x320621d8c7f8422 0x19ec37586ed0532) (w 0x82c5234c838cea 0x1c22105c6ef0dda 0x2e343764a478d8e 0x321e13a829a990b))) (q (q (w 0x322612c824f03f9 0x1042290c52114d9 0x2f72208c45d08c2 0x90c1bb445d8322) (w 0x57c0ae81be88c3 0x237c4328c8894db 0xd244204c8b8ffe 0xd0c42c4c8d91ca)) (q (w 0x1bb2646cc8d0682 0x81c0c44c8f8d96 0x10e621c807c9923 0x169a649c02b0781) (w 0x149c37e4c958322 0xf542034c97866a 0x326e34e8b1c9933 0x27f264ec3d11315)))) (q (q (q (w 0x543e949fd8a2e 0x1f6264fc00b0022 0x32864b5800b0022 0x168a651c715148d) (w 0x1bea652c5770c1a 0x160c43e4ca78666 0x43a654c15d02c6 0x17ac2c04cab8e92)) (q (w 0x32be35e8080995b 0x1b62658c5450991 0x103217ac2f50d82 0x1a8c4db4cb3876a) (w 0x32de38a8a00996b 0x32e635583d7098d 0x291a65dc711156d 0xc2c6104cbd86aa))) (q (q (w 0x32fe38c8343071a 0x2f72018c0310b4d 0x2e72111c223043a 0xc2660c69d061e) (w 0x1864328402f805e 0x330e2bb85808063 0x331634e830f15d9 0x238c467871f11c1)) (q (w 0x245c38f88e6998f 0x1a043764cc99236 0x332e34e830f053e 0xc9e19386c50df5) (w 0x3336388871511f1 0x333447e871f12dd 0x19963328580999b 0x25b447d871912e1))))) (q (q (q (q (w 0x8840884ccd999a 0x18643854221843e 0x17141eb85b2999f 0x15d42c14cd18c32) (w 0x17cc10186d68aeb 0x2bde57b86d699a7 0x334a66ac02b073d 0x1e422f9c5f3158a)) (q (w 0x334e00580150022 0x1c2438786190e55 0x336624a89f699af 0x2d6a66dc6af058d) (w 0x1bea5adc30f111e 0x59466a4cdd864a 0x327e47b8c9e99ab 0x337e25484350a39))) (q (q (w 0x1a7418c85fd1401 0x26623b809899c3 0x275e34e871113ad 0x12a2671c0150741) (w 0x6a42da4ce587fa 0x1c446704ce78c3a 0x32fc12d8c2099d3 0x32fe38c86a90686)) (q (w 0x540058011104d 0xcfc1c64ceb927a 0x15643c283f899db 0xdd455981c487f3) (w 0x9dc53c8bf499df 0x1332678ccb50d46 0x33ce35783d9019e 0x1c446708a5b0e11)))) (q (q (q (w 0xfdc2ad4cf58d8e 0x2f5e5eb837487ef 0x117467bcb470df9 0xabc3308a0699f3) (w 0x3082503c991135a 0x2fca67dc719067a 0x1c6412d8251067a 0x1a8c1868b9c97e7)) (q (w 0x33fe4d686fa99fb 0x2fcc2e28619167d 0x32e2680c7190c32 0xf5c2054cb9892a) (w 0x12a421a83c09a07 0x341e0038d05894e 0x1baa4e6c9cd15ad 0x149c4b84d098d96))) (q (q (w 0x17f43754d0b90ae 0x343e0fe8abf1a1b 0x149c688c6bd0fb9 0x34560088cd49a27) (w 0x10d468bc00b0781 0x1f0a68cc4a70952 0x2a8c2dd4d1b8ede 0x1cbc3a64aa38c36)) (q (w 0x25ac00a8ca08e5f 0x34761088aec9943 0x7f268fc44f0e1d 0xa62690c25b04a2) (w 0xcf2691c16902ca 0x1a0414e4ce199c2 0xcf4313870a9a4b 0x338a693c30b165e)))))) (q (q (q (q (q (w 0x1f7a671c3d107b2 0x34a64b380150022 0x34ae3b88991055d 0x34b631d8a110aad) (w 0x1032697c4951969 0xcac50343b18762 0x13c242840a940f 0x102c525848c809f)) (q (w 0x15ee2f2857a9a63 0x34ce20580250809 0xca4159c1910565 0x33be0c88cee9a6b) (w 0x1b4269bc2370c59 0x33c26446d189ca 0x12741d14d3987b2 0x34f630f8ae49a77))) (q (q (w 0x269a69fc6210e0d 0xa6a6a0c5fb0a2e 0x2f4c55f4d43860a 0x6663a281989a8b) (w 0x23fa6a3c4370781 0x35261cc839707e6 0x131a6a5c19b0581 0x1a9c6684d4d8a7a)) (q (w 0x113426183e699a3 0x149441e4d4f8086 0x354e1d981889aa3 0x1ac26aac6590d61) (w 0xecc2544d5789aa 0x356e26a8d549ab3 0x26f26aec46d0ae1 0x28824dec60d0d7a)))) (q (q (q (w 0x1c1a510c60d0d7a 0xdac31b4d5f8c5a 0xd826b0c5eb0102 0x3f21aec35d03ea) (w 0x11341f540fd8162 0x17ac35e8a7c86c3 0x358e1eb8b5094fb 0x225c06c8b7f1701)) (q (w 0xc2c5aa4d65859e 0x33c25aac71b067a 0x37c029878b014e 0x359444a8b7f01b2) (w 0x1a741504d6590ba 0x2c2a6b3c7210543 0x27dc4824d698d52 0x193c2b284a49ad7))) (q (q (w 0x15a26b6c6d30c12 0x35b4457871d17de 0xfac209844d089e 0x120420684070b8a) (w 0x2fbe11e8247115a 0x35b605f885d1221 0x158459285b1080d 0x15860fa81b30ace)) (q (w 0x16b42d8855f1a65 0x6cc2b087070e12 0x306445886a90582 0x2ccc19081f505ce) (w 0xbc45f78d6d115e 0xa6c5e488a10056 0x2fc069829d14f2 0x55444c8b810186))))) (q (q (q (q (w 0x20f40a581530ff6 0x1a8c13981210282 0x22ac53c8a3c8abf 0x157c351827310ba) (w 0x13d45014561912a 0x19e435788a1174a 0x22c4568856785f6 0x2174455868d0ac2)) (q (w 0x52c40e81551132 0x157c3518141107a 0x22ac5684561912a 0x22542af86a310ba) (w 0x22525f7c1550dea 0x1c743744c198536 0x36c02f8bf49adb 0x2fbc33c8c190632))) (q (q (w 0x157c351827310ba 0x2fbe2b088af112a 0x1b1c5f88d1d0dd5 0x2fbc4588713147a) (w 0x1a8c2af8561115e 0x25d416b889504e6 0x22ac6b281551132 0x1a745ce455f90ba)) (q (w 0x14a426b8a8c8ac3 0x2f4c05780c31142 0x18e430688a70d5a 0x1ddc4c689ad0f9a) (w 0x91c23483730ee2 0x1c7445888ad065e 0x50441e81210e26 0x55444c81530ff6)))) (q (q (q (w 0x22ac2b08abf05e2 0x1a7442e8b6110ba 0x157c44f80d90ac3 0x1ddc5b58b808eef) (w 0x227c139869d0ac2 0x143425245618abe 0x2fbe2fa86e88eef 0xd040e08c05071d)) (q (w 0x1aa44804c198176 0x26842a749018686 0x15cc2b68447180e 0x348463c4d1d8a1a) (w 0x35965c78303180a 0x1c8460c89011a39 0x225416b889902aa 0x158642e88ab0ac2))) (q (q (w 0x225268ec85d1acd 0x158444b8d1d059e 0x35be4ba88989a3b 0x35ba68ec5611a3a) (w 0x15862b08d1d02aa 0x22840618b831209 0x2f245c082c69707 0x347635082731666)) (q (w 0x159e35485671161 0x158c285860916ad 0x6cc59b84a5115a 0x22940c480bf0056) (w 0x159c68e82c70582 0xa741908bc703ea 0x1a8c53c8b330536 0x25d4346889504e6))))))))) (q (q (q (q (q (q (q (q (w 0x20f42af889f05ae 0xbec0a987fb0282 0x52c40e81551132 0x62259bc561115e) (w 0x29e414e8b578056 0x159c68e86a3094a 0x25d4346889504e6 0x226459b856505ae)) (q (w 0x52c0aa883d103a 0x159e2b088af0282 0x2fca59bc6ad174d 0x37a5e3c6a50c32) (w 0xbc45564bf38ace 0x347601d83e8955b 0x35c626584cd0a62 0x2e7a4fcc0bd13f1))) (q (q (w 0x2e544504b9f8072 0x15845c988ae9ae7 0x22842af889f09ae 0x15860118b0e8abf) (w 0xdc05b80250f15 0xb3c44a80d9175e 0x159c2af8c07112e 0xaac2d3455f97e6)) (q (w 0x29ac25b84bd0cc6 0xf1c3d24567931a 0x22bc27d88a497e7 0x12a43c6869b0d3e) (w 0xf1432f848f0922 0x263454d83c90972 0x4ac27a85530f42 0x1fec252852508ce)))) (q (q (q (w 0x9441e84d5113e 0x228400c805f00ae 0x225c6038b810176 0x22a444d885b059e) (w 0x2bc06f855f1146 0x27d437e43c581b2 0x12464cb85568793 0x265e162803901b5)) (q (w 0x276c25c49f59702 0x27ca6bac55513b7 0x355c4504d77878e 0x13326bdc6af1af3) (w 0x228444f80c319ca 0x132a672c4d509b2 0x14944508d7d8186 0x33943584d7f8a3e))) (q (q (w 0x35e2672c6911af6 0x33963488ce5092a 0x19cc35884d51705 0x1ac25c1c6910ce2) (w 0x2e0c6724d818d22 0x36025c1c6911af6 0x12544508ce589aa 0xe343208cb69b07)) (q (w 0x19065858621180a 0x9ec25483b50f15 0x227c0618cf30586 0x361626a84d91142) (w 0x1af458f4d879b02 0x36143584b1f8a4e 0xb0c0618d789b13 0x1a446bd8d870ce6))))) (q (q (q (q (w 0x1cd43f54d799b06 0x13f417e897d0d7a 0x22b42fe86528e6b 0x4026c5c45908d6) (w 0xa24145842b8856 0x184c2c085830f1e 0x180c45688a50c2a 0x1b1437585e90bfa)) (q (w 0x1bec29086bb0cba 0x1d0c3d889ad0dfa 0x155c3d687a30f42 0x7fc454889b10b6) (w 0xa263488735115e 0xa24290c4f5094d 0x1cd4457869b1b16 0xd0c0fe88b10a4e))) (q (q (w 0xdec1be833f0672 0x21744558d79064a 0x4fc41e8d831706 0x52440e81510ff6) (w 0xb5c44c82cf112e 0x228c1e281210d22 0x1a6c6c442898abe 0x361a309c3811af6)) (q (w 0x1b742f588a50d3e 0x11ac2ab87a3132a 0xbf427e86910242 0x19cc0618d6a9707) (w 0x13646c288a1113e 0x1c644588b1f09aa 0x184c4578b83115a 0xa241c08d7b1afe)))) (q (q (q (w 0x20743fd883d1b06 0x225c0a48151027e 0xb5c34882cf1132 0xa262af88a3078a) (w 0x22821e2c65f0fb9 0x1c5448046139aa2 0x35ae38a8b0a9707 0x37a6bcc71f1ac9)) (q (w 0x4ac3fd8d7b80ae 0x4845c080bb107a 0x30c53784cc9aff 0x12e415486fa9b07) (w 0x18b26c2c98d135a 0x14c1d145ab8b56 0x260435081889b0f 0x1e2c13b80a30de6))) (q (q (w 0x36401b8b9b052e 0x26060a48a93061a 0x132c5cdc44d07d1 0x15c3c54d89899a) (w 0x36406f80b30172 0x2e406e4d8b827a 0x363e30686fc9b1b 0x36465df833d071d)) (q (w 0x4c441e8d8b0ff5 0x2dc3094d8b824e 0x356c6bb46138166 0x1ab44508b19114e) (w 0x25d426c86a90d5e 0x2fd46c58899113e 0x13d440e830f0056 0x326c14d829d14f2)))))) (q (q (q (q (q (w 0x19e433d8c2f1406 0x1a8c2af88a310ba 0x35d26adc289112a 0x129426a848f09ea) (w 0x228458c8d77985e 0x2bc5c080c30056 0x9cc5e88bd3053a 0x226440e813312ea)) (q (w 0x22ac187831b157e 0x356c2af88a310ba 0x364e14488950d46 0x30bc108859316ad) (w 0xa5c34086870dd6 0x22543518d930536 0x11ac5474b578512 0x22c445687fb066a))) (q (q (w 0x2a3e38a871f02a2 0x2a3c0ac8471012d 0x30401e883d1142 0x36c06f80af0172) (w 0x6241e0820700a6 0x9e01588a3004e 0x19644508b191b09 0x36c35880c10caa)) (q (w 0x156c57987a10092 0x1c7c45888ad08ca 0x25d426c88990e2a 0x362c01383b3113e) (w 0x141c28b881d0022 0x225c1d38cd509ea 0x9cc6178a031936 0xa6c14b868704ee)))) (q (q (q (w 0x1a8c2af88a31156 0x9e5ab8289112a 0xac66a89f512e9 0x1a1c24c829d08e3) (w 0x1b8c44c8a03094a 0x356c5ab8027061e 0x9e14488950d46 0x27d601585910311)) (q (w 0x484547c0b901b1 0x1e9c292855b107a 0xfcc3c187870ace 0x157c45184d3078e) (w 0x280c27a8c2f074e 0x36a2adc289112a 0x2a9c36e4b578182 0x22842928d769ab7))) (q (q (w 0x2e04061883d0056 0x2f8461280af1afe 0x9cc14e8a790e4e 0x228c42e88ab1ade) (w 0xa2444a86a30abe 0xdc3c54d6f804e 0xe1c06c8b6b01be 0x1a8c34384990536)) (q (w 0x1a242c681889aef 0x35ca2c6c29d14f2 0x119c2ad4d738182 0x13445088a70ff6) (w 0x35cc06d84cb173e 0x27d40c483b3113e 0x2254617855f1146 0x9c457868d0512))))) (q (q (q (q (w 0x22b438c88b08ab7 0x26644d685eb16da 0x35d42aa865f0f42 0x228441e84d50a4a) (w 0x36c05780c10172 0x1a3445283c100a6 0x22540c0855a914f 0xdc06f455b8512)) (q (w 0xa5c1c3899981b2 0x1e2c44b88a70ab6 0x1634342827704e6 0x207427e8d8b0d46) (w 0x139427088a3115e 0x260461784350a3a 0x35dc501855f004e 0x156e14488951ade))) (q (q (w 0xac06f8387052d 0x30bc2ad858d804a 0xa2444a8d6f1aee 0x1f7432f8d748ab7) (w 0x1e2c05b86131142 0x37c6c580af006e 0x26041c3881d01b2 0x1aa44ba461385e2)) (q (w 0x136430988990e4e 0xac5fa889f0d1a 0xa6c14e8a7909ea 0x19e433d8c2f1406) (w 0x157c451885d0ab6 0x22bc14488950d46 0x13645c9455b804e 0xac5fa889f0c27)))) (q (q (q (w 0x19ec617829d14f2 0x157c451885d0cf2 0x22bc14488950d46 0x260440e4727804e) (w 0x229e09681271132 0x228c0138613115d 0x30944ba4b9f8abe 0x1494693883d1132)) (q (w 0x228c42e88ab0a3e 0xa2444a855b0abe 0x149c45387dc97eb 0x11c444c48a78d7a) (w 0x1a1c24c8981053a 0x13f450184a5103a 0x22bc2af88a309ea 0x22543518727004e))) (q (q (w 0x13ec04144718512 0x35d43d6865f0e92 0x228429284d50aaa 0x30441e87fb064a) (w 0x4fc0a8838d015e 0x81c06d881d0242 0x14c4c081ff1746 0x335444c88a50312)) (q (w 0x30bc65a89750766 0xa5c343827704e6 0x22a444d885b0536 0xa2444a86a30ab6) (w 0x9c457855f1146 0x13ee5cf889f08e2 0x13941bd87091161 0x226426a88a709c2))))))) (q (q (q (q (q (q (w 0x25d4450883d0a3a 0x2e0406080b90206 0x1e2c02980db01be 0x280c65a8cf1086a) (w 0x157c451885d185e 0x22542ad87270d1a 0x11c401388af0512 0x13ec1788b9f113e)) (q (w 0x1c9e1da8d528ab7 0x2e40908d511ae9 0x14c06d80df015e 0x2fd41f584068f5b) (w 0x35d420984311632 0x48408180af0a3a 0x1e2c0118b6b01b6 0x135439384a50f5a))) (q (q (w 0x125414e8a791142 0x1a1c24784970932 0x2e7c44f84fb0ab6 0x2254351802708e2) (w 0xa262af88a30512 0x1b72238cb0d0b35 0x29e40c444fb95b2 0x195437d455b853a)) (q (w 0x1e844d686b10abf 0x1fee32a8cfe8f5b 0x165a40ecb5f12ed 0x1ac241ec5f90302) (w 0x15e42cb48a78d1e 0x25d611b8bce9153 0x19024c0c7270949 0x1164327464199c2)))) (q (q (q (w 0x2c661e384bc95b3 0x15525afc0410365 0x279c2d14b8193ba 0x32b25d1c4bd173f) (w 0xe2a5e7c5770d26 0x128a0a1c1431912 0x260414e4bf58766 0x15ac22c8638995b)) (q (w 0x354611481b29a4f 0x31ea6a9c4810ca5 0x33c5a9415782ae 0x35be2bb858298f7) (w 0x33526b9c4810ae1 0x35de14b829b04ee 0x35fe2948737097d 0x4726c5c6210e15))) (q (q (w 0x35d26c9c70b0472 0x3626cac525024e 0xe641f94d978146 0x2e4c48d4d99872e) (w 0x36762778a029b37 0x12042b44d9f89ce 0x368e3488c449b43 0xed42524da5916e)) (q (w 0x367e6cf8da49b4f 0x19ac2534da991a2 0x2bd26d6c4cb1b57 0x1ae257ac3970732) (w 0xb4c35b4daf85a6 0x1aca6d9c68f1b63 0x1a2c62a4db58d1e 0x36e63468c549b6f))))) (q (q (q (q (w 0x26d61cd83991369 0x16ca6ddc185053d 0x1a943128dbd87a6 0x370626a8dae9b7f) (w 0x1c126e1c17b052d 0x1ad26e2c6a50c32 0x148c3cd87f10abe 0x13541cd8399158e)) (q (w 0x23446e088e68abf 0x37264e4891a9b8f 0x239a655ccab0f39 0x12542a34dcb9b5e) (w 0xed4527800a8a8f 0x3736489839501e6 0x541d68db70951 0x244c2a38c9d1b9a))) (q (q (w 0x1f4456e4db7892a 0xe741cd826f05f2 0x37366da890a95bb 0x2b7445b8c2f0766) (w 0x1254169868d0d7a 0x13d44738db7123e 0x36de3478c5495bb 0x1a6c25483b31216)) (q (w 0x239c24a8add1236 0x338c05184cc95bb 0x19ac1da83ad072a 0x125456e84a7094a) (w 0x240c6e584d911fe 0x244c43689071b8e 0x1aca56ecda911a2 0x373e2538dc78d16)))) (q (q (q (w 0x3ca6e8c2d3092a 0x35fa6e9c14b0282 0x35fe058839b0732 0xe6c1cc8cab097d) (w 0x246c4eb89169957 0x269417d8247116e 0x1de43b7897306ea 0x286447f49a58652)) (q (w 0xb4c4d24dd589ae 0x375e6dc891a934b 0x12ec26b88ff1222 0x14a448f89a50f3a) (w 0xb9419480b11956 0x209407a8803108a 0x4840a581530282 0x3841cd886d0732))) (q (q (w 0x1ad24d2cdd11206 0xefc4854dd989ae 0x1ad445b868f18d2 0x376e252886d14aa) (w 0x12941da8d970729 0x23fc26b8dda9b2f 0x374448182d31b2e 0x36a44738add134a)) (q (w 0x7242da49a591a2 0x374629b870a9b2f 0x2c1ca4ddb8c3e 0x377e2398ddd802a) (w 0x23446f0cc5511cd 0x1a34286891a9bc7 0x2b744d28de31bcb 0x35402483f4934b)))))) (q (q (q (q (q (w 0x3664233880302a2 0x3da56ec3970732 0x1ada6f1c2e5061a 0x37a63478de785aa) (w 0x35dc6f5c687185d 0x1a8c6f18ded8536 0x3d409f80d89bc7 0x2a414d86f305ca)) (q (w 0x2a63518de30146 0x3ca6f1ca49116d 0x2bca6f7c149027e 0xe641fa4df188ce) (w 0x1aac2664df3872e 0x37c0518dee9beb 0x19c06d4df781b6 0x37de0338df69bf3))) (q (q (w 0x32524fbc6ab13ed 0x377a64ac39d0732 0x5e41ca4ddf88fa 0x37ee14d829704ee) (w 0xb3c054c0a9116d 0x26946d488d10d66 0x37f434880a89bfb 0x1022054cda9134a)) (q (w 0x152438549a587ae 0x146c3784da98c3e 0xc4c3754dfd8d36 0x37fe30186990d8e) (w 0x2ffa700c68d0d65 0x14946554e038d36 0x11342664cab8162 0xe6425d4e058996)))) (q (q (q (w 0x11342a64e078736 0x18c06a4e09899a 0x10d42544e0b827a 0x337c2534e0d894e) (w 0x383e131809c99bf 0xdc2708c3dd1315 0x9041ba4d2b9a56 0x377e4898dde9c27)) (q (w 0x132a70ac50b0949 0x132270bc4c70086 0x440668e1987be 0x3428a851101e6) (w 0xca40968374819b 0x3876228862e9c37 0x165a70fc4470021 0x1042664e218bea))) (q (q (w 0x111c23e80109c47 0x38962b6857309da 0x34de3828d370e11 0x246a713c3b30b29) (w 0xb4c34688e70e2a 0x38a626a86b90d62 0x157e169832b0abd 0x19a2715c05103c5)) (q (w 0x1af44be86b5054a 0x2bd42af8cc90d1a 0x1e643cd87870fe2 0x247c2918ac70f2a) (w 0xe6c1cc88ff1c52 0x2712152c4d5073a 0x6643a0455f8172 0x1984042860d056a))))) (q (q (q (q (w 0x44c66486150256 0x264c64b8cab0df6 0x157c42280b1066a 0x103c16a828900aa) (w 0x1d2429188e70002 0x2b1c3cd87f10f3a 0x1ae426a839b0732 0x1a344f8400189aa)) (q (w 0x247c38a8d9a810b 0x135407088e70002 0x1b8c14d4001854a 0x38661784a50d0e) (w 0x2089c4d50d71 0x646880a91b82 0x1a3c48583b31671 0x1a7c6ac41998d16))) (q (q (w 0xad62a28010854b 0x1254207c69b13f9 0x1b2c27880f68abf 0x185634d8b1c89e3) (w 0xad40794741892a 0xf642af84c909da 0x14406d42b5801a 0x30435c82d5004e)) (q (w 0x3642738dee804f 0xe2a3cac4951406 0x9c6cd49fd9386 0x185415a40279206) (w 0x36a15ac4950182 0x9c26c88ff00a6 0x2a400089030182 0x1e546f1400191a2)))) (q (q (q (w 0x372013c0c1001a 0x14c26484ed1bde 0x9c26c88ff07b2 0x246a013c0c1001a) (w 0x244c15a87959c02 0x136435c42b585a6 0xb4c15a88ff163b 0x2344054802711ce)) (q (w 0x13bc27384a6804f 0x239c02889c4856b 0x2e416a82d31136 0x4842aa4c978226) (w 0x247c4e5838f09ea 0x22dc1928335061e 0x1a3434882af1236 0x32ae35a865b0d16))) (q (q (w 0x26a664c2b51bed 0x119c130880302a2 0x366448b803d08b2 0x332447f8af515ba) (w 0xa2445b80510d46 0x239c65582d5059e 0x36bc3b787870f42 0x26d43ce8799131a)) (q (w 0x325c42280b10a4a 0x2a4013890309aa 0x370a000c00111a2 0x1a3c48d890b061e) (w 0x367418f40278d1a 0x1ba4172821501ee 0x1a6c28684f10dda 0x14e408d409b86ca)))))))) (q (q (q (q (q (q (q (w 0xee401a81f50022 0x13bc3bb80d701ee 0x1a4448588b71406 0x143400689130d1e) (w 0x2e400089070282 0x14c06b40358152 0x1ad426b88ff09df 0x21140a080b9006a)) (q (w 0x1c4c48f832b1afe 0x341b282d30136 0x448388d10152 0x13b40a2856c806b) (w 0x1bb417280f701e2 0x1a6c01a88e70e42 0x13c400089070a1a 0x2fba01ac0a9001a))) (q (q (w 0x1c842b6409b8d32 0x10dc70f40f182aa 0x13c637485730ada 0xcac6bf8a8f1089) (w 0x1c4c473891f05a6 0x1ddc33f84f10e42 0x52c34d82b5094e 0x145446880a91226)) (q (w 0xd60008907006a 0x3ca278c67f0dd9 0x3732079c4ed0a6a 0x1a443594a8f8c02) (w 0x2bd638e8e2495bb 0x3725d9cbb30ddd 0x19ac33884cd0076 0x3041698a8f0de2)))) (q (q (q (w 0x2a3c39088e6951f 0x145417282ed1766 0x3cc6e980f90022 0x244c27685350a62) (w 0x288c31c42ed801a 0x200c30682470b46 0x11fc48b88e7123e 0x2bd4390871308b2)) (q (w 0x334008856d0ad6 0xe7448983991ba6 0xf8c48783df001a 0x1aca066c0c10992) (w 0xcac4cd83df8caa 0x367c066451585a6 0x2a401a890305da 0xd6000890711a2))) (q (q (w 0x129a066c8d11bae 0x1334079866b0a1e 0x135c48184950992 0x14444d82d50d6e) (w 0x37c006803b006e 0x2eaa079c1550d1a 0x239c07988ff00a6 0x241c01a891b019a)) (q (w 0x646880a90002 0x30c201ac2610ca5 0x1a840bd85970bea 0x3782054c1550296) (w 0x12c4c740cd82aa 0x240c47f84d7136a 0x280c25284950766 0x211440180a91136))))) (q (q (q (q (w 0xe5c1cc814102a6 0x12545fa40a991a2 0x15cc38e8dc881e7 0x263e0088dde85db) (w 0x15cc364847d08e6 0x244c38e85f50dd2 0x263c2748a02936b 0x15cc2b6847d08e6)) (q (w 0x1254501498f9226 0x135c57ac903151f 0x325e1d984a497df 0x1a344c787231bc1) (w 0x234405489b51236 0xb4c47340a98d42 0xbb62b982ed0e46 0x2a605486831405))) (q (q (w 0x1164401815305d9 0x23fc6f98d490096 0x32543e0878917de 0x173448788ff1136) (w 0x234405485bf0b96 0xbb616a86b28153 0x1a3c2e887899136 0x1e263478788921f)) (q (w 0xed406d804318d1 0x9dc24e80aa931f 0x263c20549b5816e 0x243c3c48067081a) (w 0x2a448588d110da 0x1e265f788ff0902 0x229a487cde71135 0x2a6054890b0f12)))) (q (q (q (w 0x1e26169815511cd 0x1e240548de50d6d 0x446ee498f91a2 0x194421d8451192b) (w 0x32ae27089130ca6 0x35260ee82310721 0x15c2684c5f51a11 0x37946d84cab9956)) (q (w 0x286c1878d9a9ab3 0x35644738723121e 0x2a46f288d1131e 0x263e4898c94921f) (w 0xb5464acde50d65 0x356605488d11136 0x142c06f805d0781 0x23fc26b8903175e))) (q (q (w 0x1c8c1308caa9aff 0x239c1698c949957 0x35fc24085d11956 0x273619589cc992b) (w 0x23446ac80cd1929 0x33648780a91bca 0x14c464ac0c11c31 0x26d44c783bf072a)) (q (w 0x240c280850b175e 0x17c1d14cab89ae 0x101401d82a50932 0x1204436891d0766) (w 0x33465588ff0b96 0x2a600080a9121e 0xecc4c7846d1931 0x14c64b85010a16)))))) (q (q (q (q (q (w 0x243e10b8606819b 0xe8c0c2802d0b3a 0x143461786830932 0x1a8464b850b0766) (w 0x2a605480cd10da 0xe5464cc4990549 0x2a606680a900be 0x1e2406f80671135)) (q (w 0x23444858db505aa 0x1c8451a40a98152 0x2fbc33f8dcb019b 0x1e26351850d17fe) (w 0x234405488ff1bae 0x2ebc0128394946b 0x1ac426b8903136a 0x55406c80df006e))) (q (q (w 0x246c3468a3511ce 0x23fc46880010f12 0x1a643b640a98152 0x1e26195836e8edb) (w 0x28d629686cd09e5 0x2fbe22384490e15 0x2a646880a91b49 0x10cc251867f0dd1)) (q (w 0x36d2655c69b085e 0x5542b84d59859e 0x36660a0854e9aff 0x367612384690c71) (w 0x129a6cfc49b1c2d 0x36c62808da5892e 0x24826e0c49d13ed 0x11bc3284dc980ce)))) (q (q (q (w 0x194c224864a9b97 0x375e311864a9ba7 0x102a6eec1b90bad 0x9c3584ddf87a6) (w 0xb3c44d88e7116e 0x1ae4013c2d505a6 0x3046fd4de191a2 0x22dc033830f01b6)) (q (w 0xb4c167828911ce 0x378e34d88d105aa 0x66648181990d65 0xe526f7c0530835) (w 0x6626f9c0c1016e 0x135447f89031bc6 0x2a44838de109b2 0x2b3a3cac7950333))) (q (q (w 0x1741ca4de38932 0x2bc06d4df780a2 0x37ec6f18df69bf7 0xb5444d8001015e) (w 0x378e46882cf116e 0x49c70cc5250aa9 0x20944c688450f42 0x1bcc26a8e070166)) (q (w 0x126413b8903159e 0x2a44838001136a 0x1e4c70340018d46 0x37cc485890309aa) (w 0xa740b6817902f6 0x2a4483839d072e 0x2a46ab8906873b 0xfa426347938d1a))))) (q (q (q (q (w 0x147420e84e1104b 0x67c3438e079c1a 0x34bc1c181db165e 0x37c5498cd51aee) (w 0x240c5d780c11be6 0x21b41ce867b0f26 0x246c34680a91226 0x46fb86a30332)) (q (w 0x239c16788b71bc6 0xb5444d84f505a6 0x37dc06d88d10f2a 0x239c45b8de30002) (w 0xb5416982cf1136 0x627a88d10f2a 0x1ac20cccbef0c9d 0x135457a439d89b2))) (q (q (w 0x405489071b36 0x1e5626c8a168f27 0x22dc57ac2cf1c01 0x1e4e48d88d10f26) (w 0x9c0548113120d 0x2a448384d511a2 0x23466ac88d0804f 0x234445b869d0eb5)) (q (w 0x240c3c980011216 0x3cc47f48d1804e 0x4054890709b2 0x234434c80271206) (w 0x1022000cde10f26 0x338c4c78b511bde 0x9e000891310da 0x2aa054c0671209)))) (q (q (q (w 0x33cc276839504f6 0x1abc013849b0996 0x1532013c0010186 0x241408b8177147a) (w 0x244c43682c301ba 0x1abc26584170826 0x9ec24e80010186 0xf641eb8599072a)) (q (w 0x103420484790866 0x2412013c0270002 0xe5413d849d13ee 0x30c013806700a6) (w 0x126c26540278002 0x234602f80da8f27 0x9e00080c3004e 0x2c8a6cdc2d90d6d))) (q (q (w 0x46f0c6af0186 0x378c2268b529bc7 0x378e00086af0186 0x132c270869f0945) (w 0x30c6f1898f0936 0x36026f1c0010d5e 0x128c285890709b2 0x12545d7869f116e)) (q (w 0x37ce34185949bdf 0x9c47f8def1bc5 0x166c0118394804f 0x19cc342827b0072) (w 0x378e00082c3057e 0x127416281a31ae1 0x30c3578df704f6 0x12042064def8002))))))) (q (q (q (q (q (q (w 0x387e236840c9bef 0x135426b890711fe 0x38a626a8a549c4b 0xa72716c0271206) (w 0x1ad416d889b02f6 0x38b445b82730d42 0x9c48184d50002 0x2ec6f189c49c5b)) (q (w 0x247c4228c8d0d52 0x415185230a4a 0x1582646c0271206 0x2d425483950d06) (w 0x158634f8001006e 0x36427a812113e5 0x13541cd8399094a 0x32342b080271206))) (q (q (w 0x378e4838e2d11ce 0x1164233840d11fd 0x4840a888030ab2 0x26343d08de301be) (w 0x38b44738c8d096e 0xe6c1cc890709aa 0x7821ccc0271206 0x326420d439b8346)) (q (w 0x10344c7805f00a6 0x12942b185010a16 0x158406c480390da 0x135c47f88031c4a) (w 0xe6401389030d62 0x200e05f84ee8ac3 0x36c44c7850b1ba9 0xe64358869f0ac2)))) (q (q (q (w 0x37ca013c0271206 0xa6c61784a50dce 0x1a4448d88b704e6 0x4013868b0d1a) (w 0xe6605f8996804f 0x226c2b0c17f0d65 0x265e16c86b2931f 0x14c5b34c8d8d22)) (q (w 0x323445b8c2f01b6 0x36c644d800110da 0x1a1c5e48c8d116d 0x36c405f8395054a) (w 0x173c44d80011932 0x31826d8c0270b82 0x12a406d849900ba 0x22da6eac00110da))) (q (q (w 0x351414d4de39b02 0x1a4448d88b704e6 0x176435686b10d1a 0x244c43686331baa) (w 0xe45b345d98002 0x21b461780db14de 0x16fc26b8de30002 0x9c2ec89170b9a)) (q (w 0x240c6d888ff09ae 0x9cc5e440279672 0x434888b70bb3 0x2fc05a83950d62) (w 0x36c447f84d7004e 0x1a7c0008b391206 0x245e38e8a24804f 0x1b1c2fa87110dd1))))) (q (q (q (q (w 0x1a3c6ab4d458d32 0x3756013890b1b63 0x12a406d86730151 0x136447f849513ee) (w 0x375448180010186 0x37561a182be8153 0x9c48580a9114d 0x378e033840c8153)) (q (w 0x2a44838067131d 0x3896013890b0d1e 0x373616b80271b99 0x1ac426b8c071205) (w 0x55406f8e2511fe 0x241c0008dcd11ce 0x9c485868f0152 0x38963478b949b9b))) (q (q (w 0x38b60aa8c4711cd 0x38be286869b0945 0x38c62868713134d 0xa72719c1a30589) (w 0xe641ca4e358d46 0x126471a867902f2 0x373445b8273185e 0x241c347898f0002)) (q (w 0x9e013890b0152 0x13d46f289b11235 0xcbc5018bff1206 0x2b4442286790d5e) (w 0x5540a0891f11ce 0xbc454380d917c2 0x38d453c829b0056 0x9c489886d0d46)))) (q (q (q (w 0x36a054c00104e6 0x37bc0344845804a 0x36c06c83ff02a6 0x30c422839516a2) (w 0x3721cac001004e 0x30c45b86911c5a 0xec6c149138002 0x244c48fc6af0072)) (q (w 0xe560548001072a 0xed45438e2d01b1 0xe5448184d711fe 0x21b405488b70d22) (w 0x36a054c0270002 0x30c24a84cd07fe 0x136448188ff0d5e 0x4054890709aa))) (q (q (w 0x105c2a64027804e 0xe5616d86b88153 0x1ac2436c0271725 0xb6435c4907804e) (w 0x263e4c684b69227 0x9cc6e6c17b1c69 0x22dc485889b1bcb 0x1ae452a868f05b6)) (q (w 0x9e01380010d62 0x330445b8691120d 0x21b448d802711ce 0x1a8414e40278002) (w 0x19c06e486d84e6 0x241e6e480da9137 0x2c4a485c5330e09 0x1840f0491b8d52)))))) (q (q (q (q (q (w 0x16c2034b138b92 0x104c2398d3c80b7 0xf8c69d4d3d8e2e 0x34ee35584c90996) (w 0x37260bd82750531 0x78a50ac2491429 0xb026f7c19f049a 0x1a942d94e2d8d5a)) (q (w 0x16dc35583e69c6f 0x1aac66c4e398b6a 0x2b4e3568ad299b3 0x208a0c3c02b030d) (w 0x15e45a04e3b8636 0x4d409687f69c7b 0x390632d82ae9c7f 0x390e23684790021))) (q (q (w 0x7f26b4ca5b1ad1 0x1ba410a8e4585c2 0x2c6944e478dda 0x13542aa4d2992ce) (w 0x3ce34f80f29c93 0x3536353849b1a99 0x2aa635e82fd1551 0x392e233812b0ab1)) (q (w 0x18b271ec5c31c79 0x21f211cc23908aa 0x196435a445582f6 0x2cc41604e4d8972) (w 0x22140ad82730d46 0x279c25e4b318d5a 0x1e02727c3c717d6 0x9cc05f80b51792)))) (q (q (q (w 0x394e19f8d4a9ca3 0x17ac6548aa70da9 0x2fb40fe46d590fa 0xb1c5e98339165e) (w 0x206427e86d51ca2 0x9cc442815b0de6 0x2b42553c6bd0d1a 0x22140ad86d51ca2)) (q (w 0x2a9c35e86f50d1a 0x12940158a869953 0x32a427a8e3515a2 0x9cc442815b154e) (w 0x355c43a4aa78dea 0x1a343518aa70d5e 0x32a606184cc954f 0x30c2e586a3120d))) (q (q (w 0x135426c887510e2 0x9cc55388891726 0x2e165c28904954f 0xb1471a8495039a) (w 0x395635782730186 0x22244c084f50da9 0x1b562e285c90b82 0x22242e8856110b5)) (q (w 0xbc40af887d0f72 0x29e436a88810536 0x21c41398e350d46 0x21e472a887509ae) (w 0x1b5634686bd154e 0x2f2406d80530f01 0x21c436a8e511932 0x9cc72a887509ae))))) (q (q (q (w 0x316236ac68d0d62 0x33c51547b98d46 0x73452d82c09303 0x22140ad829d14f2) (w 0x2244515c6a904e6 0x2fea553c6a30daa 0x56c53c8be114b6 0x1a8c3548273110a)) (q (w 0x29e44fa84a897f7 0x2fec3c08499053a 0x1a8c36a889104e6 0x1c643834aa7954e) (w 0x2be459889750baa 0x296c5e48a2b0d52 0x56c13986a314f2 0xb6c3594af9910a))) (q (q (w 0x26e457c886717f7 0x2244515885b0d1a 0x2be655386a30daa 0x135c09984fd1ae9) (w 0x147c38b887510f2 0x2c9455e848f092a 0x7f4573881915a6 0x2cc40d488671a86)) (q (w 0x2bc16085ad0b52 0x2f8452d85db0bae 0x22140ad8a791792 0x28ac00286a904e6) (w 0x1b5444886a3154e 0x2fea2d4caf910e2 0x229c43e45ad8d1a 0xdab)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,14942159955973048942596),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,67),(23,1612345298024325127),(24,77380661380308928101482672),(26,77380144848956864553558185),(39,8892375589155761168519),(45,7674750867053080617093),(53,25942836127355921462632720756362311845709443399697),(58,4868332964281059952613237246247048),(63,3189150858733221330172583010611119795462086660),(64,14020088513050473963580),(65,26125523834744210752942738446213621525698821931025),(66,68725987008568),(67,38884340957047103400135936313234882695),(68,62870636662092569238446216),(76,72845418376549428609794188),(77,9445872513900143747292),(80,130869245464505973024653331),(84,9371954918370355814558),(102,76473782561664168978030773),(112,1157564208831299765),(114,9076838540034976899143),(115,9408911461862038323366),(118,9224371956933029240979),(120,1139534415682830529),(121,125908847091913),(126,2576175538829464527169595507990557),(127,8892371100950437871782),(137,6510272568),(141,5152281742740121736583994464714894),(161,579414276066963901515499298961),(171,633901773306294968571034615953),(191,15099961385),(195,887308094182588581),(196,1026915284316102788),(197,1026919682362613892),(198,1026919682631049348),(203,10846928735012546469894),(204,633902378027517763353822347440),(215,819750800968704134),(216,1035927981531660455),(217,1035923583082487942),(218,1035927981128999046),(219,1035927981531652230),(224,9445602261084432236694),(244,14610298719827390726178),(261,5192923329947815094563755007525026),(272,86441664311034065799340054),(273,1612345298225864751),(284,131957436235919),(319,837769598330101906),(324,11274756136),(331,12617949348),(336,9445872482560035274912),(338,15369650377),(345,2089249140121645640189681982504982),(346,16376357019),(351,104465886920854),(355,1107989974220185750),(374,7785078825),(378,14020088509750529450013),(384,8633945525139679756445),(386,8633927506343123763357),(392,3121511),(395,9261116804849248575650),(398,9335106447525364908189),(403,1720444882952659003),(414,9408893426020367302818),(430,1144019871287656606),(432,1035950524204638342),(458,5906112553),(460,135252212596871),(461,8560329682331811217544),(462,7785422921),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(469,1459208065542299652),(472,8560226111637156855941),(480,1026932878649892996),(482,2535588431865492539137347690135584),(484,314470019017617731374211907616),(487,12027664488512367419398),(495,1007672),(498,1035945575865450695),(499,963883583378350214),(500,1035941177416278150),(501,1035945575865442438),(507,240188176162202194881391362056),(508,240188780625112002195844497416),(519,139102315454665),(520,123314603042287727034376258),(522,923326993851793540),(525,932334193106534532),(528,986377388634980484),(530,119860593524899),(533,703177750449056501326776868884),(540,887303695062114436),(554,815244452360388643),(558,13208364209366676987945),(560,96718234826097957221507104),(568,9003056068991047344292),(580,2548009),(584,14056855885013754445856),(585,8855473082259450224692),(594,1802436),(598,16846323932),(612,122060220711062),(615,1013428127551529110),(631,110511657238663),(632,9445872510600199430332),(637,2535588435190149223542019976560672),(642,9445746396066401747101),(650,14093884491596093202487),(656,16376283229),(669,1153061707440586911),(675,17114521759),(685,9003038028203050729604),(687,139102650998985),(688,15100444713),(691,1022569605757963434225983496247),(698,13135104161375536848932),(701,15436906723),(710,1157533419083047045),(716,1062977070777794724),(719,58337681405923517195878537),(724,1049439330638995491),(725,8855513643798457016494),(726,8389140521),(748,125906363785349),(760,1071984270166614182),(761,940942028867043202432672047140),(770,1080994217999302828),(771,1135039063399170220),(772,1135037413527748780),(777,8389402697),(778,16980263069),(779,13503584177088541343790),(790,1080995317645164718),(791,1144046262788145326),(792,1144045712428351662),(800,42540468506038256928285255407521669282),(818,13134604257418382180403),(819,12617996333166656643094),(820,15385134060406556999730),(872,1144052860663341242),(874,15301541923),(887,1153060608667254972),(889,1098984424098644125),(895,13245334269153726152766),(901,1153061708313116862),(902,42540427918932501254666283220869693602),(915,905331838540906661),(918,14647012050793696116740),(919,10957645233750387605542),(920,14499618272979467206722),(921,15089914065743839068194),(922,314474553190431072931765723165),(923,103670074928321627548999702),(924,2089320948503085798942478038278166),(925,140754468831452),(926,3547445),(927,1153027620096827559),(928,16980304029),(929,3547421),(930,3252519),(932,3547423),(933,3252549),(936,3449129),(937,105014636109975),(938,3547433),(939,11437427216151650689062),(940,14905446625006743552034),(941,16376365271),(943,3416373),(945,2150098843603384418178676142686212),(946,8892267485169968095374),(948,314473645684251975838515740710),(950,9445872513900143747260),(951,3547447),(955,16980385988),(956,3547457),(957,3252551),(958,3318085),(959,129202415255684),(960,80273342496803),(962,2892105),(963,3481929),(964,96718751334932021089067056),(965,756685010740740136),(966,14610298737421724516418),(967,2150158270771006118241827568320546),(968,1026900988382969956),(969,1108007568822427798),(970,522470887988322357),(971,14130629347210840129606),(973,3514711),(975,900800198816596040),(978,240188780625112002195978715144),(980,3514721),(981,106389641527148872540094481),(982,1589840493759103038),(984,3416421),(985,3449189),(986,3481957),(988,99517749076101),(990,3449191),(991,3481959),(998,3481969),(999,1605725),(1000,15237560107816880586802),(1001,864771401797632064),(1002,1134987379439861884),(1003,14429905059),(1004,1143994578694602878),(1006,2535603292888472296343975930331168),(1007,1080944183911415920),(1011,3137893),(1012,129204830543913),(1020,657604719426961424),(1021,1860056472944885822),(1025,110513200824455),(1026,1153060604975915181),(1038,7261949420227588158694346491215910),(1042,609136020754357694537387278470),(1043,963850593599782998),(1054,73753367372096930460377261),(1058,13221675141),(1059,711649014467035166),(1077,819735405523927094),(1078,125906363785380),(1079,1035908187637710950),(1101,110512261300374),(1102,1008886589873487968),(1107,827480),(1108,9003074085041173471396),(1116,810728206269186100),(1128,13490110597),(1129,8634116662475879710870),(1140,38387896215216009163317279),(1152,633902378470221583083231264928),(1154,8486470663287281696936),(1155,9003038039198368415894),(1156,38884624925633510633441467725497163912),(1157,77380661420849021799112919),(1158,9445881522748665897122),(1159,1135039063399170189),(1160,1139534414273069190),(1161,5906014249),(1162,864791743903596608),(1163,9335137994716412084412),(1164,215421213909605470835264708637),(1165,9408965508355497320607),(1166,1085493419378811016),(1167,118209782030471),(1168,9003038028203050729609),(1209,96716463916146683877253149),(1210,1108016912255041711),(1211,103366958043230825345597513),(1212,1008923977160794176),(1213,1008923976489705526),(1214,1720444885033271358),(1215,14093884498192558907423),(1216,9076766458802244755591),(1217,1720444882952806462),(1218,963870386419851397),(1219,9408852908468268966048),(1220,1607847196626649136),(1221,1148536116574019782),(1222,3383639),(1223,15237433991633413226566),(1224,3383607),(1225,14093884498192760234015),(1226,3416445),(1227,7785062441),(1228,1310855),(1229,14093884496544566927422),(1230,1153061708313116883),(1231,16980345042),(1232,16980345051),(1233,11437260579666835972118),(1234,8560329699926145007752),(1235,1153061709319864540),(1236,1148539965200285846),(1237,2576175533993503016825790451154975),(1238,3383679),(1239,3137917),(1240,314474553190408551085338230815),(1241,83021986971678),(1242,118209647952019),(1243,134154513096837),(1244,16845971589),(1245,3121521),(1246,314474553190503138225136828496),(1247,8744567407048492089396),(1248,123705729663112),(1249,8633945526239057166495),(1250,106113543618696),(1251,1612349146651205702),(1252,8389328952),(1253,9408979022452780179644),(1254,2576175539735826751410799204818976),(1255,633902378470158532133927026752),(1256,633891798118310751387714879552),(1257,106113677393950),(1258,675614717339238430),(1259,9408979020803512697013),(1260,1148557007965921461),(1261,13023824702788267032598),(1262,1589840495638200382),(1263,14130642861308324216864),(1264,12986944728738264907808),(1265,9408852909568585900192),(1266,64987179143083960426365063),(1267,2941271),(1268,5906038837),(1269,1148518521434792086),(1270,1148518522240098454),(1271,73753182891143743537709225),(1272,63778184683576),(1273,240188780772721991280061104160),(1274,1049447026616762533),(1275,1040449725517078678),(1276,1108009217821393055),(1277,1720444884026638419),(1278,579414275993122874328551260319),(1279,1720444885033402430),(1280,9445881522748867313852),(1281,14765670581),(1282,6863004042621361627236),(1283,124826276771579287373799446),(1284,3137857),(1285,9408979022453115945148),(1286,1107994922022486151),(1287,2629943),(1288,3023201),(1289,135806062133429),(1290,8633945523490613698722),(1291,63777580441653),(1292,14765629641),(1293,9445818439364976648352),(1294,5192920853161189796119410466226348),(1295,9445818456959310438560),(1296,38388006967749042118574128),(1297,3023207),(1298,9445872508951536042172),(1299,240188780625143532341844033568),(1300,77078356138432821710004386),(1302,134153036538003),(1303,9445818439365111021737),(1304,7933005284632488460420),(1305,6778716216),(1306,9408852908469007302810),(1307,9445872513898734166197),(1308,1153061705292841119),(1309,9445872513900344999997),(1310,77077654900915705845399702),(1311,855784545856962695),(1312,5192928284428055208616731950260389),(1313,1107989974219931795),(1314,9445872513898734067869),(1315,9445881522749001416894),(1316,5906030645),(1317,1044947826982305928),(1318,1053947328648847525),(1319,13758922909),(1320,13758963869),(1321,9371954918370355429531),(1322,5906112565),(1323,139100503318685),(1324,855784546259771542),(1325,9408893424920318804130),(1326,314474552120375780576875249695),(1327,810736450055700532),(1328,963858837386477632),(1329,8892375584755768656008),(1330,88521222914112),(1331,127554691555464),(1332,1013428126947205270),(1333,3383655),(1334,1333096279248805923),(1335,116010759012502),(1336,1148518522240155798),(1337,140204712927420),(1338,38388006967750141026107440),(1339,38387564232372776082063408),(1340,134152566751405),(1341,9371806280889343991966),(1342,38388006967750141495722032),(1343,1040442026653720711),(1344,1144045712428294318),(1345,77379886544987041975279776),(1346,9445872513899808129203),(1347,887309742778802308),(1348,9445818439365110866080),(1349,77380587593332631719485609),(1350,945889557857503962288917823510),(1351,14765711541),(1352,9371810785588952809630),(1353,12953297032),(1354,968374537145335958),(1355,16376045731),(1356,8892371098750474584199),(1357,12618009847264073793558),(1358,8892235973167320187016),(1359,1143997327339405366),(1360,1153060605781213341),(1361,609139345669368572183893950536),(1362,314456417236916848212670988320),(1364,114852638899398225428914205),(1365,74357940935342691024781490),(1366,14020520895449146540148),(1367,93696436785893249061896230),(1368,9445881518350417797303),(1369,2629929),(1370,1044961022799585444),(1371,9445881522749001547998),(1372,9003042535651304448173),(1373,5111771407403575510474127448834244),(1374,42540468498609103542788855944636022918),(1375,9335106447525834768546),(1376,1157564205609951396),(1377,93091568025198314727579684),(1378,13134635787014290317348),(1379,103367843486943064869191750),(1380,76473561146694288360972484),(1381,11437260579666835972134),(1382,37783101282014371540017193),(1383,945855437886111891),(1384,5152341179579961632288473840107670),(1385,75566866777478066511241399),(1386,8633900483645847994530),(1387,14020097521899197399100),(1388,9445818464107209556049),(1389,633898146528692003996467200157),(1390,458805),(1391,8855464076159572877366),(1392,633898146676441616215547707565),(1393,9445818464106941382829),(1394,5192920853161189796119410466488524),(1395,1148555905367113890),(1396,12654718666383810674710),(1397,93694961046367352297766943),(1398,1098981675453816996),(1399,124807187701924),(1400,70730683680981960566825122),(1401,240188176162202194881257144328),(1402,8389058613),(1403,940942028867043206284452593724),(1405,279807093454708266964170965024),(1406,2576145825245690521095919175467039),(1407,900799097895395409),(1408,9335097462319832473764),(1409,1720444882952634419),(1410,3481897),(1411,77380661420849021798850743),(1412,9224227824150620070042),(1413,9445881522749001547966),(1414,15235195044),(1415,1044961022799282309),(1416,105565330546729),(1417,8523301078498788278405),(1418,240188780625143531241661005846),(1419,15369732229),(1420,103366958029716727928528918),(1421,9224480056518695641235),(1422,6510157880),(1423,38388006895680449608409117),(1424,114852565098911132782731356),(1425,135254830145686),(1427,13490266272),(1428,96718234826099057001496593),(1429,96716463916146682937737233),(1430,7084252354570109820981),(1431,8633945525140149616802),(1433,76171329511625752231428252),(1434,1802309),(1435,1040432131183132807),(1436,16376324292),(1437,14093884496542821785631),(1438,8560329705973257527462),(1439,9445818464106941358256),(1440,8560329705973257527465),(1441,134154512801925),(1442,14093884496544566927454),(1443,3137895),(1444,1144019871287582878),(1445,77077839598069161934553250),(1446,9076811512392852299974),(1447,1108009218089869510),(1448,118210789040275),(1449,135254360244374),(1450,631420150497895528918162882720),(1451,14429520007),(1452,9408965501208202059959),(1453,869298644079460476),(1454,1144046262788087982),(1455,1035923583082487959),(1456,77380587606839580498919586),(1457,9076870068535266418854),(1458,14130485214428430483478),(1459,69521019978091384634785926),(1460,11208491143),(1461,1098977826827403397),(1462,14093884498192089145375),(1463,9445818439365110915232),(1464,633896029395829624506663829661),(1465,1612356293946564678),(1466,9445746396615486808224),(1467,9445872500153832251552),(1468,9445818456959444705440),(1469,9445818456958974943392),(1470,74357424264358147099336872),(1471,13490192517),(1472,314473645795076575262272897056),(1473,77078356106882334879662240),(1474,8597151127729539006632),(1475,1107986125592780823),(1476,1148541614467727510),(1477,9445602264932722991264),(1478,138005085388981),(1479,633898146528692006746655572128),(1480,1040435979809603759),(1481,1024088),(1482,7785341001),(1483,633896029395852146353091379345),(1484,1148524020133937318),(1485,1035950523265114246),(1486,134153036554421),(1487,1544795152240623686),(1488,15101075606),(1489,272377942098623962375451623446),(1490,314474553190408551085539557407),(1491,9076838516396282527879),(1492,2007128),(1493,15101075592),(1494,8781690634858913120422),(1495,14430011573),(1496,77380661420849018577494191),(1497,77380587521268440410587296),(1498,100616455241791),(1499,314474553190408551085203972127),(1500,99135164195684672134782993),(1501,141302345474184),(1502,633898146528692003997742284960),(1503,9445818439364506919072),(1504,1873559574775955536),(1505,8855256897381701705751),(1506,9298023808193663434908),(1507,77077913385045457242562722),(1508,125906229543045),(1509,9445881521099733713007),(1510,12617949362),(1511,13134644792563942072388),(1512,9445881522744773197999),(1513,1107986125795221654),(1514,13577375657532561612848),(1515,314470018906806646048475709472),(1516,2576145825245948775514051426254880),(1517,626473528607483721824894992534),(1518,1612349146651205670),(1519,1040435979809628310),(1520,77077654900917355112841366),(1521,14130498728526183006240),(1522,1112486974831378579),(1523,824257697989820468),(1524,1148524020133961878),(1525,13208332683068834390054),(1526,9003042535651170205869),(1527,1153061706366836926),(1528,633902378470221580884208165026),(1529,2089328377956747197197808744792072),(1530,1099004217925451977),(1531,14093884498192089227295),(1532,633896030576466281221019943071),(1533,7785160745),(1534,1482915),(1535,139104597319890),(1536,8389320777),(1537,900818889909919796),(1538,9335106449725394895010),(1539,14429905056),(1540,1135011022027219100),(1541,138550545416244),(1542,4686035992508094652447),(1543,9076870068535266418886),(1544,134154512572549),(1545,16577200261),(1546,103366958029716727928602697),(1547,869295344537821334),(1548,633901773306150847883991318687),(1549,100067638190121),(1550,633901773896676369315980345541),(1551,9297978754048064987190),(1552,633902378211998707192077582498),(1553,9298059818841827450941),(1554,140200014946463),(1555,140754468823260),(1556,5192928282312435154891671529078943),(1557,7896021713497137275014),(1558,14093884498192089202719),(1559,14094467253),(1560,76171218997795045942567068),(1561,77380144857964065217847501),(1562,9408893443614701092999),(1563,77380587633871627382128813),(1564,633901773896676373164203933900),(1565,1153060608935756001),(1566,8855301951524280041616),(1567,11437553330685045284895),(1568,623995531359215644281723519132),(1569,9408974522699564359836),(1570,7785078837),(1571,7785160757),(1572,8892344063958369771656),(1573,100067638255673),(1574,8486403092793753395252),(1575,77380661380311127124476073),(1576,5192928284428498061084938158391454),(1577,1144014365272825887),(1578,7785160759),(1579,70125113953013925757911172),(1580,1098977826827477125),(1581,1098978926540431493),(1582,1139511323186765957),(1583,810733703222796349),(1584,63777589254200074196631684),(1585,16913301621),(1586,9445881516150522347727),(1587,950367834143244420),(1588,990891434696556676),(1589,7379517371482253041727),(1590,15302295669),(1591,5192923331761572848966106965835986),(1592,9408924972107674493094),(1593,5192928280801167231442936556495010),(1594,15385147566807594008612),(1595,9445881489758954578080),(1596,9445602261084499468448),(1597,1108003719122182279),(1598,13134824938198170091588),(1599,1080994217999302821),(1600,1080994217999442085),(1601,633901773785995908721946362037),(1602,9445872510600199241909),(1603,134153036587189),(1604,8633945523490613641361),(1605,7121280982050014674960),(1606,434217),(1607,9445872510600199241915),(1608,1026918033095172228),(1609,1026932878649893029),(1610,122060220784775),(1611,15369732297),(1612,15369576595),(1613,139102315258013),(1614,1148536116574019785),(1615,981897982156210240),(1616,1144034165945630846),(1617,9408979023552426025150),(1618,13208440776058035019846),(1619,14093884496543291498527),(1620,1108003719927611575),(1621,1153060607593423053),(1622,73752592469207854710358184),(1623,14020097521898996146236),(1624,968387732626989206),(1625,1044949476249239685),(1626,115462211281029),(1627,9408979022453853921468),(1628,127008492937417),(1629,9408979023553701462238),(1630,77380661434359819607138463),(1631,77077913330981370322133154),(1632,139101174423733),(1633,13134604257418516668484),(1634,1139516820879220900),(1635,9482446177196128600118),(1636,1098988822950387867),(1637,9445872497404247711908),(1638,1157494381789184064),(1639,9445881516150925017278),(1640,9408924972110828986569),(1641,8634103167071704154212),(1642,108312969494662),(1643,5172638446277916354218360879710398),(1644,127008023060630),(1645,968378385771700374),(1646,1720480069539807326),(1647,9298258014618626179228),(1648,5192928284428313647687946682671266),(1649,579421832775745762476176982148),(1650,6510272565),(1651,74357830281905344559374511),(1652,1148557009375109293),(1653,981902380337037398),(1654,9445602263833748308143),(1655,2089249140121645640189681982504968),(1656,7748537834000191078547),(1657,968389382095954055),(1658,5172640920948884651433241160884386),(1659,1616862092597116990),(1660,314470019239010186554421731369),(1661,631423777865834847792350462114),(1662,106115154485405),(1663,1860056473280430142),(1664,5172623588276919113653930648150178),(1665,8560329699926614810760),(1666,1099003667498467460),(1667,1099003667498467475),(1668,77380587606848379813331131),(1669,9372080983420290474079),(1670,77380587633871627650302125),(1671,42540427933790804815610302520303665314),(1672,2576175539736011349473519827648544),(1673,2576175539736011340464119670374431),(1674,70730204155725630730969234),(1675,70730573144651400432124101),(1676,73753109099659451629682888),(1677,2941239),(1678,1035941177416278153),(1679,77078245480477032680317118),(1680,8892384591956164354210),(1681,134153036538019),(1682,138005085331620),(1683,911191879182738453830409502768),(1684,1080983771162443888),(1685,160950945671164983153298505750),(1686,279807093454717276362448961568),(1687,118210990350469),(1688,594281344819589377503037358216),(1689,1044949476249747589),(1690,2089249138308219985750544515063830),(1691,633902378359595187678180262094),(1692,999917328266616967),(1693,8523395679379461947524),(1694,631425591254564275236019904719),(1695,77380661420849022000152751),(1696,1153061709319905485),(1697,73753108887968276494434461),(1698,1148557009375502556),(1699,1067478469435760772),(1700,633895424932888291445398864032),(1701,9076653868811560542377),(1702,140202431144134),(1703,122608969900183),(1704,1035925232349929606),(1705,77380144848956865694474416),(1706,720979),(1707,7785422935),(1708,6778445877),(1709,13171538282360964087868),(1710,9445746397715132653728),(1711,5192928283521803777459651633201326),(1712,7708226811039982178460665895198777),(1713,1040449724912951443),(1714,633901773564589917999614673056),(1715,9335065917328211591328),(1716,633902378470239620021729198242),(1717,9408979023553499766974),(1718,76473782561672966145056988),(1719,13134604257418516668452),(1720,609136020865038158979241525385),(1721,9445818456959444656288),(1722,240188780772721991280060792854),(1723,1098986623591686278),(1724,76473450475217251263070368),(1725,10738606213),(1726,1108007568553951415),(1727,1153045214564843713),(1728,720949),(1729,1108003719122182310),(1730,8376949639953824254176687850725431),(1731,7785431311700773118084),(1732,74357424376962982666748038),(1733,9445881516150320775343),(1734,87971601645703),(1735,14093884491596093440062),(1736,5192928280801277749776693052326048),(1737,633902377326325282232486584470),(1738,240188176162233725023968010262),(1739,609138438975003871658112262309),(1740,76775091584784699926102177),(1741,63777580425257),(1742,13577312605486161862673),(1743,1108007568822427783),(1744,9445818456959444811977),(1745,450613),(1746,16376365275),(1747,14765596805),(1748,9445881516149314142367),(1749,16577691858),(1750,999920077985431702),(1751,5906112567),(1752,6778789975),(1753,55531243315255),(1754,827448),(1755,6778527799),(1756,8389140535),(1757,9003042535651170205829),(1758,74357719601440902302261449),(1759,9408884439714182586569),(1760,1040449724912681107),(1761,125906699329705),(1762,9445881521099398504670),(1763,2007096),(1764,9003042535651572883625),(1765,77380144857964063741255856),(1766,125906229543081),(1767,14765670456),(1768,9445881514501254799550),(1769,9445818463007429746864),(1770,1148524020133838998),(1771,77380144848956864486310063),(1772,63777513480248),(1773,9445881516150522241214),(1774,1049465172316979241),(1775,8560329696078257004680),(1776,14899929271),(1777,1044949476249731241),(1778,125906363785385),(1779,63777580441641),(1780,55531243233321),(1781,13154820275),(1782,134153036537990),(1783,8892375605646892277896),(1784,240188176162170666932670439432),(1785,9003074085041039106244),(1786,1040449725517054102),(1787,8892375602350102446216),(1788,13490266262),(1789,1114135),(1790,1139548160517439645),(1791,9445881522747860328621),(1792,1024056),(1793,16980386002),(1794,1108003719927685270),(1795,343045504566653820751252582417104322658438),(1796,5152341173534926822956890800242838),(1797,92919404085393),(1798,16376283341),(1799,72845455238512378637287560),(1800,1148544913002610895),(1801,96716463925153882192478225),(1802,15101173956),(1803,1108007568553951367),(1804,106389051208817217095598111),(1805,96717644530285399425548319),(1806,1144046262788284590),(1807,8560302673930334273672),(1808,76473561187228334476247204),(1809,9076766473646993891463),(1810,6778708041),(1811,9003074085041039229129),(1812,53332152950837),(1813,1044931881915957383),(1814,1040435979809603750),(1815,139103322128580),(1816,140204713017569),(1817,9076838516396282683542),(1818,12148162724),(1819,9408911461862038323398),(1820,589329584920792348176835461254),(1821,9334917296341484306460),(1822,1040457421293019305),(1823,711647912471830561),(1824,11437508280944943357974),(1825,8634089656273023344775),(1826,8633936517940425097378),(1827,5192923331761572821935160869372066),(1828,12986944728738600509472),(1829,106389051217824415410806801),(1830,12617996333166656684054),(1831,255046176938117856474140295190),(1832,1031424932129726499),(1833,9076667379610442653865),(1834,128107534540981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740175,get4 s2740175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d240cccc11119 0x21f2515c4d51caa 0x28ac358868f1b9a 0xe544334aa784e6) (w 0x16a44468cc11456 0x1dda515caa710b6 0x9cc71a8a7913ea 0x21e42d4888d0d3a)) (q (w 0x21f2553c1b91456 0x2a9c42d8de51b6a 0x2fc05a8780954f 0xa740eb80da95f3) (w 0x317457c869d04e6 0x28ac43c817f10b6 0x16a655385a9111a 0x9cc26b890710e1))) (q (q (w 0x28ae35788750cd6 0x379443e868f0d62 0x2a9c62c8af8954f 0x2be2553c2730cd6) (w 0x3912592c2730f72 0x17414b81e50412 0x2cc6442815b02f2 0x2aa722c2731c69)) (q (w 0xce41748ad10ce2 0x39140b98be103fa 0x22140ad8b310f02 0x6841638bd30b52) (w 0x2a9c1398b25058a 0x2c9613987b8954f 0x2fc05a8cd50951 0x9cc335829d0cf2)))) (q (q (q (w 0xecc4384b31857e 0x2e4c26b8a2b0952 0x21d433c8cc1111a 0x21c272ac66b0d5e) (w 0x19e426b8a2b054a 0xb6c35c86af10ea 0xaf472a8a2b90ce 0x28aa72acaa710b6)) (q (w 0x395459882bb067e 0x1b5215dcaa710b6 0x1b5615d8bd31ca2 0x1a8c0aa814b1881) (w 0x21e44388b7f1222 0x21d436a84d509ae 0x56c05f8af90186 0x2f4c0fa81eb04e6))) (q (q (w 0x6a45b142bb8576 0x219c5c988188dab 0x2066553885b05b6 0x1ae24fdc9fb0971) (w 0x30c06d48199032 0x1e046b181b29457 0x30c02f8053058a 0x1abc15d8aa704e6)) (q (w 0x157406c42bb9456 0x30c24a8a030996 0xaec43884d910f2 0x387c00542bb8d5e) (w 0x12641cc878100be 0x14042858c2f0cf2 0x38d453c8cad0e4e 0x135c43c88710d46))))) (q (q (q (q (w 0x221415d887509aa 0x206455385a904e6 0x16a648f80dc8577 0x1d6a40cc24314d9) (w 0x1692536c69d0a1a 0xa72553c76b0f7e 0x56c5b04af98d0e 0x50406c4b318d3a)) (q (w 0x2bc058883916c3 0x115241cc2bb10c6 0xe9c2f48e350b0a 0x2ffc3bb873b0d0e) (w 0xac43b387b10a1a 0x58c0ae816102be 0x20e415d88630d3a 0x57653688751662))) (q (q (w 0x58e28886050dd5 0x285438682eb1b92 0xe3c50d88050492 0x219c18781550726) (w 0x56c598815d05a6 0x1a7415d8863110a 0x5ec2e18ab482bb 0x135c43e857910e2)) (q (w 0x145435c868f1102 0x1fcc40c885b0d66 0x2abc3b5876f160a 0x2224433889105a6) (w 0x57438e87210e26 0x29b443a816102be 0x2c020aec2bb10c6 0x4fc1c7415f8302)))) (q (q (q (w 0x115624a82a482c3 0x161630c86a51615 0x34bc06080b70f01 0x13646fc88708e1b) (w 0x218c16a885b0ed7 0x370c43e48198576 0x218c16a885b0d1e 0x1c3443848398576)) (q (w 0x135426c881910ea 0x21e441c870d8d62 0x2eba40cc30f02ba 0x21d4438887d0766) (w 0x1acc26a84d90d1e 0x5760ae88790d72 0x574169881910cd 0x1e820aec2bb10c6))) (q (q (w 0x33dc2d248199b0a 0x21f60aa83909073 0x22060ae8e011119 0x222615d886305a6) (w 0x37c05b805d0f01 0x2c9a3c0c15501b2 0x135443c889182aa 0x33c2582c88910ce)) (q (w 0x111471c4b318932 0x4fc4fe4b638b6e 0x1a8417f8dc893fb 0x2cbc19e8b6e9883) (w 0x1c325b7cd91177e 0x22040ae888d0d1a 0x2c1426b88708e1b 0x1ac444082d510b6)))))) (q (q (q (q (q (w 0x223434682bb10c6 0x2eac43c415d82ba 0x2c1644488670e1a 0x21d458280510f01) (w 0x216c386887902ba 0xaec431888105aa 0x2a220aec88910ce 0x113c1f342bb8686)) (q (w 0x187c6e5470d8b6a 0x6941ed85b88f03 0x217c34a86b29103 0x5d40f2488982ba) (w 0x21e44488870960b 0x219c35884d509ae 0x222416c82d710b6 0x21c60ae885f0d2a))) (q (q (w 0x222621f82170c09 0x217a5dfc7a90f81 0x3012678c15d15ba 0x92c0444cf78c42) (w 0x14342788bfe8113 0x111c2b944f18d36 0x1b245fa8c3897ff 0x111c245854f092e)) (q (w 0x15cc4808d651956 0x5540ab80f11832 0x143434d888502b6 0x2216197837082b7) (w 0x56a36ac6ad0da9 0x3944fd415b8e42 0xb0405786851536 0x148c35684d5057e)))) (q (q (q (w 0x56c67288789203 0xb3c43182d710ce 0x22340ae885f19e2 0x24120adc4af10e2) (w 0xe4a438c6710ce6 0x17406f488d82a2 0x2a6e05b8dc093f7 0x217a579c4d915e5)) (q (w 0x194a60cc15d1b02 0x2eca6b1c5fb08fa 0x30c5d045118a22 0x218c433815b10ea) (w 0x57442f82cf05ae 0x54c243857090cf 0x359624a8e029767 0x33c26c8c2d715b9))) (q (q (w 0x1dac43c486790ce 0x216c43180c310ce 0x306467882d9059e 0x56c43a815d10be) (w 0x57621d860682b7 0x38123b5cb471689 0xe0415f485b8186 0x218e02e80da90bf)) (q (w 0x37fa433c43f121d 0x1c442c248758e2a 0x21e638b8c648b0b 0x32aa487c69f17e9) (w 0x1a646844c198862 0x31ee3578c7a98cb 0x2602066c69d0199 0x171c6f749818d5e))))) (q (q (q (q (w 0x33c63508dc89957 0x2462684c5071341 0x1b1c6214919824a 0x341e3518d069887) (w 0x360a598c0131661 0x107c69e4d838d5e 0x2aa634a8aa89a7b 0x29024e8cccd13a1)) (q (w 0x1c5c4864a418e2a 0x320e3358c82921b 0x340267ac6a919e9 0x1a8c6a14d018d4a) (w 0x284e3358a129a87 0x2dba642c69d1909 0x1c646704b6f8e32 0x35261248d4899c3))) (q (q (w 0x55a070c6a301c1 0x1a7468741578e42 0x2bde3498af69a1f 0x335a2f9c2010be5) (w 0x1c643204cd78d4a 0x32b653c8cac8c83 0x16de2db86770b75 0x37322ddc2db0511)) (q (w 0x12646834dc184ee 0x340620c8d009a0f 0x1cd22f9c6930be5 0x1a7432047358d2a) (w 0x32b63518cac8c83 0x291268ac0151a29 0x1a6c28d831b171a 0x2226444810a948b)))) (q (q (q (w 0xb7c04f802f0ec5 0x6fc147828d043e 0x1d5439e8acb0562 0x56c0c8826f0ede) (w 0x6fc101828c843f 0x9bc3aa873d043e 0x1cbc0df42038322 0x11740c88223044e)) (q (w 0xbc04f8002843f 0xa3c2c382b1003e 0x1d343af87b11322 0x413786970e9e) (w 0x6440b785770546 0x6c147401f82b6 0x4137873d0406 0x10a41d5401b8546))) (q (q (w 0x161c2c1801d07e2 0x7c0e1801b0f6e 0x169c34b87590efa 0x9bc10f85770322) (w 0x56c22e85df02de 0x1e343a583aa8037 0x7e3898ab6803b 0x32f2017c4370ddd)) (q (w 0x1d5c2d2409f8d52 0xac2c883c08387 0x80e3518c2f1c1a 0x8c49080510745) (w 0x168a10fc1650d0e 0x89e2bb8223878e 0xa3e16a8cc111b5 0x1a2216fc95719a5))))))) (q (q (q (q (q (q (w 0x1bba1d5c6c70d52 0x7821f8c5fd0632 0x2eba214c0510342 0x1f6222ec2970056) (w 0xe322c8c0c1016e 0x7ac0f7820706c6 0x1cbe48f80510312 0x1334265844d14a5)) (q (w 0x26d424e829b0cd6 0x36c39787d904ee 0x4fc0aa845d0b22 0x36c44ae445d852e) (w 0x5544a8845d1286 0x12ee1e384ba88bb 0x47408f813701ed 0x1d2e05b80d88e5f))) (q (q (w 0xc2c597833d1b15 0x1d5e351855a8eab 0x76c597819f1c0d 0x4fc1c18423130a) (w 0x37c25380db19be 0x17400280090d46 0xc3418782730cf6 0x1a1c65a8179052e)) (q (w 0x318c5ca47638f72 0xe7c28e84aa8efb 0x2e523c6c4150842 0x14944a1491f8d26) (w 0x148c42c4a538a4e 0x1ac2529ca531096 0x87c3c64cbd98c6 0x1e4210fc1650d46)))) (q (q (q (w 0x189c3874cd3914e 0x213c0588d749b93 0x196434788db126e 0x229c4ab4dcb8d62) (w 0x37be45389449b9b 0x2026ffc19d03b5 0x37046834ac5958a 0x2664593889d1c0f)) (q (w 0x2ede3468bb69c3f 0x25342f58d5b0b15 0x23645db89510eaa 0x2d434684e1126a) (w 0x241c4a78cdf136a 0xc3c1c383a71992 0x341c27a816d05e2 0x38d414d84a9128a))) (q (q (w 0x9dc24c8dc118d2 0x21ec4a586a3001a 0x387c09f884d0292 0xa9c041458b8ec6) (w 0x1b742598427047e 0x18d431b86b10d66 0x1f2c3f185a317ba 0x1ec43da874914d6)) (q (w 0x15dc6b787b70f5e 0x25344a389450bd6 0x1884313816d02f6 0x8ec0ed868d0c16) (w 0x2cbc1bd8383129e 0x25244a582f1061e 0x1d560ad812110f6 0xf2c231823f0f1d))))) (q (q (q (q (w 0x168c31a863705ea 0x1ed43dd87cb0fc6 0x17ac26d858918ea 0x182c4a78cdf0aee) (w 0x290410d8947129a 0x13d453f8a9d0476 0x28540fe833d074e 0x1a3c2548a030406)) (q (w 0x9d4484816d02e6 0xa6c14b89450d0e 0x1a8c01387551b86 0x20b443d89491296) (w 0x21340a8880b0292 0xf40578e1f027e 0x24d405f88d90082 0x227402880db0182))) (q (q (w 0xbd60ad87630b16 0x136e2c387e70df9 0x251c4a685770c1a 0x28541d38a7f153a) (w 0x5b434784a90406 0x251434382751212 0x1a8c6e1829b052e 0x14a4020887b1296)) (q (w 0x254419a80c1126a 0x387c09f884d05ea 0x14406d80bf11b2 0x80e3b1858b113a) (w 0x3f44928a9d1299 0x5ec5c9894509ae 0xc3c1c1894f03b6 0x48417a89510406)))) (q (q (q (w 0x4fc4268149105a 0x30449a80411c3e 0x14406d80bf11b2 0x80e3b1858b113a) (w 0x87a17acd5b1add 0xc3c3b181e31c56 0x37a10fc17b061a 0x341a2c4c38303a6)) (q (w 0x5ec0f1821f00ce 0xfac698421f8b12 0x28546ff81fc8b17 0x337c3c6842300a2) (w 0xc340b4868704ee 0xa74185830f05fe 0x1d563b186a3052e 0x162a3c6c3a30f19))) (q (q (w 0x7f411a819f143a 0x2dc66f8423083a 0xe1c3c684991a0e 0x1d8c351830f05fe) (w 0x7240b9817b02ca 0x37c0a88a93039a 0x1d540e580db0082 0x35dc5d78c2a8b17)) (q (w 0x4fc020858b0536 0x1a8c0e580df01b6 0x17ac4de458b8eaa 0x250449c880908d6) (w 0x372c26a8937127e 0xe3419e8a5308ba 0x318c09f81510242 0x17ac63a8bc088bb)))))) (q (q (q (q (q (w 0x355c49f880908d6 0x149426a8dca8fcf 0x290642b89411213 0x1f9c49b8909109d) (w 0xe0411d860b1482 0x28540fe8a7f08ba 0x80c6318cdf0846 0x13d413a817302da)) (q (w 0x5ec1e08a9d1406 0x524090858b1c1a 0xf44cc813f02a2 0xe7c02880db0182) (w 0xa6c13b86870952 0x2e743aa81650ec6 0xcd41e4445d8d46 0x250c404846b0c1a))) (q (q (w 0x25ec49f884b1272 0xe2453f8dcb09aa 0x117465b86eb14a6 0x4fc06d86050182) (w 0x14454e812102a2 0xe7c1e084f51332 0x9dc70684a91406 0xa6c5ce86810d0e)) (q (w 0x59410187630d46 0x162c3aa817302f6 0x1f9c305823a8793 0x24dc49e894103fa) (w 0x11766318d5718c6 0x355c41584fd1281 0x248a3f3cc6308ba 0x355c484c9410c26)))) (q (q (q (w 0x30401e87e7153a 0x5cc0b681650406 0x318c2c4830d05fe 0xdec0a8817b061e) (w 0x87c0eb80db01be 0x1f9e3aa858b0792 0x2a7420e808f08b9 0x126468380b719be)) (q (w 0x1f9c634878d09ea 0x36c0a8813f06f6 0x162410f81d701be 0xf2418782ff061a) (w 0x5b40bd81730b16 0x1d8c101875502ca 0x4c440b408f8d46 0x4ac3fa41d78fee))) (q (q (w 0x2d2a0ebc1d7024e 0x80e35285bd0bc6 0x87e26a84d91245 0xf262358467125d) (w 0x1176339866b1c65 0x4400580150ff1 0x2ffc2b6458b901e 0x87411286388eab)) (q (w 0x89616c8db4843b 0x13223b1c9df1689 0x34ea3c6c0370076 0x4c0038535018e) (w 0x1aac1eb8b4e818f 0x16e1da805a8fcf 0x277e62982d30e6d 0x11d623f84750015))))) (q (q (q (q (w 0x29062ac84270aa9 0x1aa03fc15b00fd 0x56c396406b82b6 0xe0ad80028e5b) (w 0x20a3acc15b0eb1 0x56c399408382b6 0x7a60ad81e88e67 0x152a0adc15b0f1d)) (q (w 0x6840f1478f89c2 0x13842a64a7f80a2 0x2d3e266844d1697 0x1f1a5dbc5071c11) (w 0x17c4162472d8e5a 0x68c2e185b48f8f 0x119c4094bc18af2 0x183441c4bff9262))) (q (q (w 0x1d140cb48398aee 0x4444e419783d2 0x1d164a580150016 0x132a63ac2d50d71) (w 0x34c624e86af0192 0x35aa017c435005d 0x10c42034cf799ee 0x78c01181dc9ab7)) (q (w 0x2a163408a849bff 0x16d2704c1550ae5 0x387e342867b0b92 0x16dc578c16715e1) (w 0x394606182c29c57 0x132272ac6870cf2 0x24a72bcd3b07d2 0x322602b8c8900e2)))) (q (q (q (w 0x39660f581f5063d 0xafc51e819b15a9 0x396e52d870e95ab 0x25ca72ec21700f5) (w 0x283e19482af141e 0x12aa719c6ad1c65 0x12043244e5f8d46 0x2f02730c5e10bc6)) (q (w 0x17047134e638d5a 0x389e2f285e10d3e 0xd0c1a0854d1bc1 0x237a732c423083e) (w 0x33ac7328e679b46 0x106420f874519ca 0x1a6c3754e658846 0x237a734c5e10bce))) (q (q (w 0x30c22e4e6b988a 0x399c35982d91156 0xbf44184e6d8d22 0x13d428789950db2) (w 0x1af4616856d0fd6 0xd044b588530a9e 0xc94211841f0686 0xec1f34c2d927a)) (q (w 0x30b66168e6a9cdf 0x30b2736c6911cda 0xd8a616c691095e 0x9fc06380a51712) (w 0x362052c1fb03ee 0x125434480a5056e 0x39b46168ceb0d56 0x108c20f84190bce)))))))) (q (q (q (q (q (q (q (w 0xdf473282810bca 0xdfc1bc8e6912d2 0x31e2df85b4814b 0x9fe3518b9d0fd1) (w 0xade35189991bd9 0x17942f181d51b2d 0x16d402285b2985b 0x335461689f51b2f)) (q (w 0x19ec34382770952 0x178c0f882970536 0x365a4fac6a30bca 0x27d26cbc5e50bc6) (w 0x29605288c706f2 0x9cc4fac0c30589 0x179c34e86ea9bdb 0xdf415b4e658bc2))) (q (q (w 0xdf44cc4e6d86f2 0x39ce05a80d89ce3 0x231c1be8da311be 0x39c6738877f1cda) (w 0x64415784890389 0x1dfa0e2c26f059a 0x24b2244c0b5017e 0x37c02f8e75972a)) (q (w 0x231c061893d0d22 0xdf473880d91cda 0x39c41be89fa9cef 0x71402480de9ce3) (w 0x39dc46f8e711156 0xc9411e80d9015e 0x231c052895f06fa 0x64456540a59cda)))) (q (q (q (w 0xdf635e899a838b 0x17841d9869f0b29 0x183453e4e6d8bca 0x231c18786ea9ce3) (w 0x179c346869112d2 0x31144634e778bc2 0x237a73dc8df1cf3 0x2b744634e7d8582)) (q (w 0x1a4415b88c69cff 0xe241c28e818d66 0xb6413f88c69d07 0x3a0e45583851d06) (w 0x1aca742c5611295 0x15844554e878fd2 0x336a744c69f1cee 0x13544638ceb0186))) (q (q (w 0x1acc35887e905b2 0x1a7c73b8e890e8a 0x294211841f0832 0x3a0e74188ab12ae) (w 0xfc1da84390129 0x102c206850f07d6 0x5442418065130e 0x7dc0f882690baa)) (q (w 0x100c06f4095883e 0x25473081550952 0x135c26a892d1296 0x1aa449e88df1bd2) (w 0x1c1c33586790d4e 0x294455857d0b42 0x25674185e70bc6 0x37a744c8a71d05))))) (q (q (q (q (w 0x3a2426c892d00ca 0xe2438d82690e8a 0x7dc0f880950e32 0x256211841f0832) (w 0x14746f08a031cf5 0xe0c09f8e690a9a 0x107c20c81490712 0x39a624a85510846)) (q (w 0x17c029874b0efd 0x13644968e6901be 0x254741868f0d62 0x106420f842319d6) (w 0x3a0c34788ab1d0a 0xcc4102801a9cf7 0x1d7c13781c5051a 0x160c3a68a6b1322))) (q (q (w 0x15dc0b7874f0f62 0xb045af82c28037 0x816139829c838b 0x9cc1638b5f0581) (w 0x1a3c74388aa851b 0x32d43ab43319d06 0x284c1c18b6a8e9b 0x19ac0f882050312)) (q (w 0x7dc198828d04e6 0x3a0c2be85a1014a 0x3a0c34b8d9a840b 0xcc610288c71156) (w 0x12243a7c05f1755 0x55440181b3057e 0x135426b894b125a 0x168405281f70662)))) (q (q (q (w 0x6c0df43319cf6 0xcc446f8191059a 0x814463869702de 0x25ac4558e83047a) (w 0x1aa4733401b812a 0x2562f180a51ad6 0x1ac426c8b271259 0xe2438d8745040b)) (q (w 0xb3c46f86a90e0e 0x1064211841f1b6a 0x178c052868f0036 0xe2415b42cd8bce) (w 0xcc616688c7070a 0x5541c785891c69 0xcc4383867b011e 0x179c2f180a50036))) (q (q (w 0x3992166c2cd118e 0x7dc4b48b5b0e2a 0x165c2e78e748663 0x39e42f285e102f6) (w 0x1a9c354893d11be 0x1a344ab87070cd6 0x8122c4c5e70bc6 0x162438d87450d1a)) (q (w 0xe2420c8423083e 0xb34052801b0b12 0xcc404a88c6840b 0x39da04ac20512d2) (w 0x1b942b942058d16 0x11ac4a58155071e 0xb3c73e42cd88b2 0x29ac5ee86b3031e)))))) (q (q (q (q (q (w 0xb7c16686390f92 0x19cc34e8699118e 0x108c20f84190cd6 0x27ec24442cd840a) (w 0xafc0e780dc8b13 0x1acc16788df0b12 0x2d6c3afc8c70dcb 0x81416686eb0706)) (q (w 0x17840fb85e7047a 0x107c12f858b014a 0x25a430684190846 0x25ac00d826112ce) (w 0x167c06e42cd812a 0x231a2cfc589057e 0x167c46f82cf011e 0xe141c487211d02))) (q (q (w 0x25a400d80a5059a 0x12543578688859b 0x167e13985e50bce 0x22440474b5f8d46) (w 0x39a426a893c9b37 0x231c37281550e8a 0x25434686b11b36 0x6c20c8423083e)) (q (w 0x252a372c2cd014a 0x147c35884d91afe 0x24b4245846914ea 0x162c11e868d0dca) (w 0x1064211841f04be 0x9844b382cd0c1a 0x25604a896b0036 0x6c05282b70ebd)))) (q (q (q (w 0x1a3404a8389070a 0x1a94383401b859a 0x17242e28268812b 0xe262f58636859b) (w 0x1c84047827f1155 0x8144b488c7070a 0x1ac435c868d0d22 0x7dc5ad8e64840b)) (q (w 0x61c2ca427f92d2 0x122452141878b2e 0x1a946b5458b8efe 0x1d7e0bf82888dcb) (w 0x107c1f3840101bd 0x9a43918e608803 0x100406f806700ca 0x107c1f381f703e2))) (q (q (w 0x13544a5440182aa 0x1006102893d0802 0x6bc134864716c5 0x252c02e80570ae2) (w 0x30c05b84d90742 0xe0c06f80d91a9e 0x221c2f181f1070a 0xf5c49685e503ee)) (q (w 0x81400d895f0802 0x9a43228e38870b 0x17402b80c3035e 0x7c406f80d9071e) (w 0x179420f81f70bc6 0x29600d895f014a 0x554323c4d91295 0x29405b83a09487))))) (q (q (q (q (w 0x290c443838501b2 0x10041eb892d040a 0x812052c01b12be 0xf6c49e892d09ae) (w 0x6c4af80a507c6 0x13545d5894a814b 0xe1626b892d00a6 0x1940d782cd0b6d)) (q (w 0x252c0aa80df00ce 0x178c0f886ad09aa 0x135c49680a503ee 0xe161c2801b12be) (w 0x194200c15101bd 0x24b41c285b3059a 0x7dc2f181f109ae 0x29400d895f0bca))) (q (q (w 0xe1602081ae859b 0x16cc26681d10186 0x24f435584950b7a 0x17940fb85e3059a) (w 0x814052801b12be 0x17142e482668037 0x29600d81f703e2 0x16fc102cdb512ad)) (q (w 0x7dc0f882670b76 0x37a166c01b11ee 0x7642e3826b02a6 0x24b426c894b059a) (w 0x6c0fb81f1014a 0x24b40a98646814b 0x2c9a166c3d701be 0x13544a5864782a6)))) (q (q (q (w 0x107c166893d07ce 0x50452e8852859b 0x25a44b580df0242 0x252c730871d0e2e) (w 0x107c25784d507ce 0x290e00d88f7047a 0x1aca52ec0b701b5 0x2c3c7018a7598c6)) (q (w 0x13644a58a5d0742 0x24f424a83d7125a 0xb4c166826b1486 0x73c61681a311be) (w 0x23dc0fb888703e2 0x16cc6cb85b50036 0xb362f285e3014a 0x1c74443ce0112d1))) (q (q (w 0x30b64a584870c92 0x178c1eb892d09b2 0x1945214d6b8bc2 0x16ec6b5893d07ce) (w 0x16cc166826504ce 0x178c0f880a51b2e 0x23dc2f2841f03ee 0x315446f40a58036)) (q (w 0x1a3c00d88f70d5a 0x135c4968e2712ae 0x29605286ab127a 0x46a166c0c301b9) (w 0x1ae208dc043007e 0x23dc2dd8a43814a 0x4e407b4d6b8036 0x10c01f811b023e))))))) (q (q (q (q (q (q (w 0x7ec1ad8423001a 0x1fec3b8403f83ee 0x1d5a07bc3750d6a 0x28142cb411b84e6) (w 0x17840fd81f712ae 0xb4c521411f8bca 0x38ba1adc01b11ee 0x1a6c3ad47fb892a)) (q (w 0x290e53784ca8eb7 0x237c3568bc11b99 0x35ac05285e306b6 0x19c05d89c0814b) (w 0x231c347811e86b7 0xafa5e0ca550d62 0x10c1f54d6b8176 0x179c299870e9b2f))) (q (q (w 0x295447b4dcd8bc6 0xb4c3c44e398036 0x255c350811e8f13 0x38e446388a7023f) (w 0x135c033892c9c73 0x1741e08bae9ccb 0x399449e841900ce 0x29745ab877e8833)) (q (w 0x9ac6cb8c489ccb 0x24b459380db02a6 0x24f426a84d71296 0x10640f081791cca) (w 0x7dc0f8811f0afa 0x38e4052801b083e 0x10646c888c68833 0x242a20cc01b11ee)))) (q (q (q (w 0x242e2f185e70d4e 0x317435484890589 0xb5c46f88c704e6 0x19cc1604d9785a6) (w 0x39a634f85969c73 0x9942f085e31859 0x16ec0fb81f104ce 0x30b600d88f70832)) (q (w 0x39b63478e6d12ad 0x23dc20c85bb0d66 0x2c744964e778036 0x16ec6168e771cf3) (w 0x106620c801b11ee 0x107c05d80c30a95 0x16ec58e4c2d8846 0x207273bc01b11ee))) (q (q (w 0x6e473b481d878e 0x255c2dd8db49cef 0x39dc49685cb1cf7 0x7dc0f881b904ce) (w 0x39de20c801b11ee 0x9cc3828c2d0589 0xb5c46f88c70d52 0x30b62f185e705a6)) (q (w 0x30b473ec5cf0409 0x154420c8e771156 0x30b473c801b11ee 0x30b62a8801b11ee) (w 0x23dc3958d970d71 0x30b432282670aa2 0x7dc00d81f10832 0x365c73e892c9cef))))) (q (q (q (q (w 0x23dc73b872b09b2 0x30b432282670aa2 0x7dc00d81f10832 0xc8414b88c6985b) (w 0x7ec0f880fb1b22 0x2c9a6cbc01b11ee 0x252c6cb8831029a 0x21b4463414d83aa)) (q (w 0x23dc16982d711be 0x5342e986b31b2f 0x99c4b481d50d1a 0x7c4322871304d6) (w 0x1064052801b03ee 0x1ae20a6cc2d1296 0x173c49684d71b2e 0x24f420c801b03aa))) (q (q (w 0x30b44a5814d1216 0x39de26b86b89b2f 0x99c3af85cb125a 0x6c0fb81f11b2e) (w 0x534485893d0832 0x5361028c2d1296 0x75446f8e45118d 0x1d7c6cbc2d305ae)) (q (w 0x106400d88f7029a 0x260a0a6cc2d1296 0x12f456380af176a 0x1f043df879b0fde) (w 0x30c15f4ac78a46 0x30b609080dc976b 0x183449685d112cd 0x8f407b8bd709b2)))) (q (q (q (w 0xcac20c80a512be 0x23dc169814d12d6 0x14d44a58c2d0036 0x2f5e20c81d90a3e) (w 0x1acc348829d118d 0x2f5c591866b0cf6 0x23dc169841903aa 0x1a3c4ab41d58036)) (q (w 0xfc1f486b30b96 0x5340528419083e 0x99447b82d30546 0x7dc00d81f104ce) (w 0x1da201fc1d50992 0x1da6359865b0caa 0x64401f8bd78a3e 0x2944af81d51156))) (q (q (w 0xb4c0a6896b0656 0xfe05e801b11ee 0x6444b385cd1155 0x26444d68aaf0a2a) (w 0x20c409283750ee2 0x231c4ab84951936 0x1a34348868f12d2 0x106411e86b30cb6)) (q (w 0x25ac19580a512be 0x6c47b82d3029a 0x53401f8852829b 0x133468e80d6807f) (w 0x1a442cf88c6829b 0x237c0eac6b30d16 0x37b4463459f807e 0x237c357859f05ae)))))) (q (q (q (q (q (w 0xfe00d88f7007e 0x23dc20c8d970b75 0x20c635c859f8036 0x135c4a586471259) (w 0x9ac133883109aa 0xfc49e81f703e2 0x172c4ab46478036 0x1acc26b868f125a)) (q (w 0x24f420c86470d72 0x29d201fc59f007e 0x54c2b985cb0a1a 0x135426b894b125a) (w 0x102c5b483ea8833 0x252c49681530906 0x107c25784d509ae 0x73c0e8826b014a))) (q (q (w 0x7dc00d81f104ce 0x30c0db459f807e 0x47a323c0dd16d2 0x364429388c71072) (w 0x54c429894b065e 0x63c0fb8647027a 0x2944af801b11ee 0x24f401f81cf03a2)) (q (w 0x259c13582670b3e 0x47e00d81f703e2 0x1064133cc7b1279 0x47c242804f0c8a) (w 0x23dc2dd81f104ca 0x6cc02281b10036 0x13e01f80a503ee 0x13c49684d704cd)))) (q (q (q (w 0x7dc0d981b1008a 0xa5a027c03f014a 0x36444638a6d0642 0x24f44a586470296) (w 0x7dc0f884d709b2 0x6c47b80a503f6 0xfc02781c9039e 0x125465a8e6484cf)) (q (w 0x9ac62388c684d7 0xfaa20cc01b11ee 0x13544a58c49008a 0x47c052841f127a) (w 0x24b401f804f039e 0x39b420c411f84ce 0x73c133892d023e 0x13e01f804f03a2))) (q (q (w 0x14cc6e68de106b1 0x151c35381fb03ee 0x231c3488418823f 0x73c0d9426784d6) (w 0x11471141cf8072 0xfc0e782668833 0x39ea133c1f7014a 0x1c5c48e8e6103a2)) (q (w 0x24f426a859f1296 0x73c00d88f704ce 0x25ac0fb80a5007e 0x47c4a540a5809e) (w 0x24b426b84d9127a 0x6c027896b014a 0x2634535881c809f 0x1a2c0e88bc0814b))))) (q (q (q (q (w 0x23dc35c86b10b76 0x6e027803f0036 0x56a01fc04507d1 0x1af436b404f8c22) (w 0x746029877e839f 0x1e8432e8a6b0445 0x183423285590ec6 0x56a133c4d30a46)) (q (w 0x2d9220fc5ef0bda 0x1e5c5a2459f8cce 0x191605e80d88bdb 0x1ef411146478282) (w 0x2d142f687ed0cc6 0x1f3a331c3c70c1a 0xcac6774763874e 0x71e55981c68f9f))) (q (q (w 0x178c2f386a9160d 0x20766ec892c8bc7 0x1b5a418ce2712ad 0x309a179c6c105e6) (w 0x10c1f346c18a1a 0x255e35e8b448daf 0x1c3a2f1c71b0bc5 0xd041c84aaf8d52)) (q (w 0x369c24489069567 0x135c496850d192e 0x2c1e35c82730d3a 0x5045b58b690efd) (w 0xb14163849d06be 0x24f435780c30d12 0x7ec0fb85e7160e 0x9cc34e86f50bca)))) (q (q (q (w 0x25a4390827e8bcb 0xbc428686f084ff 0x17862f085e706de 0x31622f3c0631381) (w 0x2e4157877f04da 0x203c2f380af0166 0x178412182471156 0x25a434e87790ede)) (q (w 0x24b22f0c27f11ee 0x135c347895f1062 0x1fcc35c86b30a2a 0x203e72086b28bcf) (w 0x1dbc2f088530162 0x179446f832b0bce 0x178613f88f712d2 0x17844b3871d0d81))) (q (q (w 0x29b449e45e192d2 0x178670089690bc2 0x12922f2c18d03b5 0x178473f45e7804a) (w 0x2f942c545e19296 0x1741af80f50efe 0x36c0a0814b00a2 0x108c0fd81f701b2)) (q (w 0x1ee4244435f84e6 0x1bd41af442384e6 0x23dc16988df0846 0x2c9c73a435f8ebe) (w 0x9fe13f868d02aa 0x1d2c06089fb0efd 0x55413f893d01b2 0x36213fc75f06be))))))))) (q (q (q (q (q (q (q (q (w 0xb3c46f875f0b12 0x231c16b88f702aa 0x9fe4a585e104fe 0xc821afc7130d81) (w 0x5e406f82970296 0xd7c443442380ba 0x162613f896b1296 0x36c19081cb052d)) (q (w 0x364162814b06be 0x1aa413981fb03e2 0x122462e842286bf 0x1d7c16988df06be) (w 0x7ec0f888f70b12 0x7c613f896b1296 0xd7e3468b311039 0xd7e1af8d9b1c0d))) (q (q (w 0xd7c3af8b271c0d 0x28e44cc80d901a2 0xcc40aa85e30e36 0x25ac4a5801b03e2) (w 0x23da00dc4af04fe 0x7c600d88c71b22 0x231c0f885e31ccd 0x9fc4b5894b0036)) (q (w 0x242c38d811e8037 0x9fc4b5801b127a 0x19742d2401b9296 0x6a08fc60d168a) (w 0x23c47b41f18226 0x237c3f482d31156 0xcc6672801a84ff 0x1ac43478a051c69)))) (q (q (q (w 0x9cc66088f70b76 0x25a40f881fb03ee 0x231c00d84d51726 0xcc4463827f0662) (w 0x7c60f8801b0aa2 0x13540fbc5bb0d71 0x2c43338aea83f7 0x171c0db427f8a4a)) (q (w 0x24f2198c1e503b6 0x24f21afc1f116be 0x231c16b81f103aa 0x24b20eac8f706be) (w 0x237a211c4d91bf2 0x122647b81d51b5e 0x24b45d783b30409 0x24f400d848909b2))) (q (q (w 0x75446f82d303e2 0x237c1698e7f11ee 0x7420eac8f703aa 0x24b4697826b1662) (w 0x1fa435c41d189b2 0x6c45581d106be 0x154404781f1127a 0x22aa0e8c1d50036)) (q (w 0x7560e888c7191a 0x1a4400d84230d61 0x6e0ea81d1118e 0x24f400d80c31cd5) (w 0x744463869103e2 0x7460a480d88037 0x1f420eac6990b2d 0xc3c71d41f189be))))) (q (q (q (q (w 0x236c660895a840b 0x1ab4354896484d7 0x6ec5ee435f858a 0x108e612884c8377) (w 0x12262e284810809 0x137e46a8c251091 0x23622c4c0530fa9 0x1c841c944238846)) (q (w 0x295c467458b861e 0xb0a2f0c8fb1046 0x6c5ed45e38686 0x1b060d685b88ccf) (w 0x19d435d8cdd0585 0xcfc0b381fc8eff 0x6c16182c50672 0x5040a987f68fd3))) (q (q (w 0x1c8469182a0903b 0xc3c34e88d902aa 0x5542c548319982 0x1b163628ca690a7) (w 0x22d2443c341071d 0x15e471b45e18bc2 0x178a455c5bf0c32 0xd0c43445e38d52)) (q (w 0x6c3548b0b1ad2 0xd0c4348a5a918f 0x1b9c2ce48df8036 0x27644a748f78d32) (w 0x23ea485c951117e 0x3514464492d939e 0x24f646688c11196 0x252e4668cc111c9)))) (q (q (q (w 0x25c24afcb5b052d 0x1c7c47749679296 0xd0c65149698e3a 0x1c844a8496b8d52) (w 0x5a40b382c09383 0x1c5438988ee939f 0x28144e088fc940b 0x233c04f88429383)) (q (w 0x15e430c80c6960f 0xd0c38440c78d4a 0x2fc44e4b5f8d52 0x2da605f87d496cb) (w 0x29e40b28be1016a 0x1a84139886d1792 0x232c4ad88e312e2 0x1b1c5af4bc18036))) (q (q (w 0x2f6e46688b3116a 0x210a5f2c67d0b29 0x2f6a613c8fd184a 0x2f6e46688b50e2a) (w 0xa82616c5bf0b29 0x224c4a888fd02aa 0x2d541c74c599382 0x233264dc01b02aa)) (q (w 0x15e46164c5998b2 0xcf600d833c985b 0x21a0fec01b03f9 0x6c54140878036) (w 0x270e00d89c29507 0x2872469c01b11a5 0x6c18e4a1d8036 0xc1600d8304863b)))))) (q (q (q (q (q (w 0x2cba55dc01b1575 0x6c1804b2f8036 0x2b9600d8ae48603 0x2ef25b8c01b16e1) (w 0x6c5264bbd8036 0x296e00d8a5a949b 0x2fe25c7c01b171d 0x6c6024bf98036)) (q (w 0x2afe00d8abe980b 0x2b42614c01b1851 0x6c5f84ad18036 0x2f8600d8be097e3) (w 0x2a51ec01b1479 0x6c5cb400b8036 0x82e00d820a972f 0x52008c01b0021))) (q (q (w 0x6c61a40158036 0x328e00d8cf4986b 0x3462653c01b1a1d 0x6c67d4cdd8036) (w 0x33d600d8d1699df 0x2d5267dc01b1a85 0x6c3204b558036 0x343e00d8d208c83)) (q (w 0x33825b7c01b16dd 0x6c5e34ce18036 0x345e00d8d78978f 0x2b6a5c1c01b1705) (w 0x6c6714adb8036 0x50e00d814299c7 0x391a0abc01b02ad 0x6c6b44d198036)))) (q (q (q (w 0x285600d8a149a3b 0x11d2690c01b1c85 0x6c4fe44758036 0x345600d8d1493fb) (w 0x38aa6a1c01b1cb5 0x6c6444d698036 0x2bc600d8af09913 0x2b5267bc01b19ed)) (q (w 0x2cc3ea401b8036 0x309e61388ce95ab 0x25426bcc7231779 0x22e2211c8bf0846) (w 0x1a843794d978016 0x23643508b9c8de7 0x2e644354dcd928a 0x350e4ba8d429bdb))) (q (q (w 0x1f52485c90b11dd 0x444374e23802a 0x2aca713c00b002a 0x1c644a64ab384c2) (w 0x38c0504e2b8e36 0x19c2e88df68143 0x173435084709c77 0x446cb447182f6)) (q (w 0x95419e4d97802a 0x2cba721c38f0726 0x37b2723c17b1a92 0x5a4004800f02ce) (w 0xd5400d4ded8026 0x1a043844e5b8176 0x1aa405d835513da 0x1aa446f8c209cc3))))) (q (q (q (q (w 0x270c50a838a9ccb 0x39ae1818a149ccf 0x20fc09f8a391c86 0x28ba51cc71510c2) (w 0x543c54e6d99c2 0x28541c84e758016 0xc4c181833d1cf3 0x39b2721c7151c86)) (q (w 0x1a741878d230e2a 0x39ee0aa8e429cdb 0x39f64fe817703c9 0x82c62086cb02c5) (w 0x286c1248805142a 0x58e34e830f0b16 0xe4c1c783391429 0x301450a8c788b17))) (q (q (w 0x362a402c58b0606 0x362e55f8c7986ae 0x388a73fc06703b5 0x3122711c00b0022) (w 0x15dc2c34c4980ce 0x54c2438e0e9d03 0x3a0e1ab8a469c1f 0xd3c38582390239)) (q (w 0x47661481fd0d4a 0x1baa6c9c3571b25 0xd5c3854e858c06 0x1b1c3548d429d0f) (w 0x1a941ab8dc89a87 0x4766c9811c9b93 0x354a6c9c06301bd 0x244234e898ba2)))) (q (q (q (w 0x362c4eb4e8b8026 0x92c0494d8b8e22 0x41c0858119063a 0x38f4626409380de) (w 0x2fc51f41078786 0x93412b81fc8233 0x28fe6f68b828497 0x8e4316841d0e5d)) (q (w 0x5540a588228473 0xd441a581fc8c5b 0x1cbe71e89648697 0x11345c1c44f0e09) (w 0x11442a54e8d87d6 0x6a747ca471616 0x182c4e3401b94b6 0x15042a48c9e9d23))) (q (q (w 0x67404680469d27 0x68c2a48d5e808f 0x27b44f58e610d02 0x2512046c6a906aa) (w 0x21926afc8bf1bca 0x29c60b4816714e2 0x1744068dc10ff1 0x19423fcc05100c6)) (q (w 0x238a730c4810ba2 0x1440234b6996d2 0x28613880a0808f 0x39d2138c27b1c65) (w 0xce40fe4e758022 0x3a5e1398e329d2b 0x3a6671986851681 0x3a47334e9b8b92))))))) (q (q (q (q (q (q (w 0x1e2733c10901d3 0x4141c5843d04be 0x1e607489c31cce 0x1f4a074c72102c5) (w 0xd4415f80cb018a 0x31745ce8abf0336 0x2082082c69d10d2 0x28da0b1c8351982)) (q (w 0xd4634e830f171a 0x31042e78a1503c9 0x1446c64e6782f6 0xe4c12a89c29b1b) (w 0x28545fc416182c2 0x1c840b083130606 0x3a5619f8e949d3b 0x3a7e0ce805103b5))) (q (q (w 0x2272750c6ad17a5 0x1e7a062c0c50196 0x357c46c40cb80ba 0x3a8e74e88ce9abf) (w 0x2b6a74ec1411d39 0x21947514adb8e46 0x171c74c4ea38282 0x17d434c8be49d33)) (q (w 0x3a2a5f2c09b0b9a 0x305e0078167182e 0x18c2745c4590ab1 0x9241804ea588de) (w 0x2dc60a4858b16e2 0x16e25b0c0bb16c1 0x279c25d470d8e1a 0x279e1a98d188977)))) (q (q (q (w 0x18e2433c8670059 0x8dc5ae4a119422 0x3a6c7198e1f057e 0x49c6894e1f8346) (w 0x29e43f48ad09d37 0x394c5974ea784e6 0x1fc408f4e5384e6 0x3aa63cc879b0f7e)) (q (w 0x2c02755ce6f03c5 0x26ec0404ead82ee 0x9340ce81e29377 0x3abe2438572833b) (w 0x193a0e4c1c90531 0x1c7404d4eb18c46 0x2dce3068b729d67 0x3ad62fa85cd0b2d))) (q (q (w 0x3a275bcb0103f9 0x2bbc75b40e982aa 0x7941148abf19e2 0x19c2e78aef83c2) (w 0x4846ba4cf182f6 0x35d606d80df015e 0xa7455f867b1d05 0x2cc4354e83852e)) (q (w 0x17402887d49d6f 0xc1618282969d73 0xc3c54b8e8318a1 0xa7433d8297060e) (w 0x15cc6cc856898a3 0x1ba420984170866 0x299c5774e839872 0x19941574aef82f6))))) (q (q (q (q (w 0x19961008636855f 0xa5c13a817303f9 0x64c2d24ebb8536 0xc5445a4ebd8c22) (w 0x1dbc7204ebf903e 0x3b0e315870e9d83 0x3ad402e80510749 0x5ec6e085cd15de)) (q (w 0x1894352801e9d8b 0x113c1258eaa9d8f 0x38cc74c82790be2 0x2e456a4e998346) (w 0x103422283ea95ab 0x12cc5a24eab8812 0x5f41db85989d93 0x5f41db88670b9e))) (q (q (w 0x219e05c8eb68b33 0x3ade05c80b30fb1 0x6da506ca0d0741 0x7940f08ecb8452) (w 0x197632e8b9e9d9b 0x38ea5cfcae71795 0x2f2e2408c491506 0x23600d81eb0119)) (q (w 0x194a767c47d0ae5 0x2d41624ed188f6 0x2d405f879e9da7 0x52418083929dab) (w 0x5940b381dc8603 0x3b665ae8b409daf 0x29fa76dc3251ad5 0x39e21bfc11906fe)))) (q (q (q (w 0x58418983031386 0xcbc6c74161827e 0x2f661238bd894ff 0x2a8418a82490415) (w 0x39e63018a009543 0x27b40bb86851d69 0x1a6405d8e5b011a 0xc741258dd6811b)) (q (w 0x92c6e943098612 0x17342fa830918ca 0x17f474a838c8613 0x24c4334dd384c2) (w 0x1f4a049c06310ca 0x12da72dc0b30172 0x18341e385ed0cba 0xc7618e86ec8bdb))) (q (q (w 0x19760b28eb51115 0x82a574cae90971 0x119c5dc420b8456 0x1ffc645888c9d6b) (w 0x3b7643a833c911b 0x11445234edf8e12 0x712770c6c70e0e 0x30a239fc2c10e7e)) (q (w 0x291c1ab8abf1cf2 0x39e62fe833c9853 0x1942771c5851402 0x4fc4434ee58c36) (w 0xedc0c2859a910f 0x345423786529dcf 0x16543648d0f075e 0xb641444ee98b2e)))))) (q (q (q (q (q (w 0x388634c8e209dd7 0x78c03380d31d31 0x38b2776ced70346 0x28540f14eef84f2) (w 0x19f47744ef194ce 0x17d434c876d18ca 0x1b9631386e49dd3 0x272c52384e11d1d)) (q (w 0x291e34c86a51dba 0x299e439806714cd 0x772779c6270b69 0x5ec7568a1515e2) (w 0x78a77ac5791882 0x3bac35a4ef780ce 0x19c5788ef09df3 0x29ac4d6811e9df7))) (q (q (w 0x4fc05d81c0823f 0x404036806a9dfb 0xc4c19e86e480d7 0x172c774406d980a) (w 0x195c55382b08203 0x2f4414642b18cb6 0xa3613986a90686 0x253449281011289)) (q (w 0x2c008879e8dcb 0x4044994aa7802a 0x31946874bd192ba 0xb8c1708e2c9dd3) (w 0x2bc47794eff8496 0x2b22779c6a503fa 0x11bc7724ac9875e 0x22644348cf09dcb)))) (q (q (q (w 0x3c062fe81fc99e3 0x19f43658ce70dde 0x8243254f038dda 0x1ab43e34f058bfa) (w 0x19b407784f28f8f 0x186c6de40ef8ce2 0x3c1e31186489b7b 0x2a941b88a091605)) (q (w 0x16fc4544a098656 0xd2e1a588d29153 0x27c2a085491a51 0x1ba433e8186954b) (w 0x3c265f380dc9607 0xc7a785c4331871 0x3c2c3744f0d85c2 0x28ee35d8a3a9e17))) (q (q (w 0x16e2027c60f009d 0xa421c4f0f87c2 0x10e621f8e5c8053 0x358a21fc0bb10cd) (w 0x18c70748678e3a 0x19760b5865c9ac7 0x339a707c6a11dcd 0x17146de4ce78d5a)) (q (w 0x290e3578a429b7b 0x2b6a590c68f1641 0x1c6415d414f829e 0x28fe1518a3e8577) (w 0x1662050c0ad0141 0x172477d40ad80c2 0x2b6e6918eba8b33 0x326a644c0091911))))) (q (q (q (q (w 0x3a8c44b4c9b8e36 0x4166608104912f 0x107a6a1c1eb1a85 0x1c7c6e9441f8bba) (w 0x374e2e18ef48bbb 0x2b42027c5df009d 0x1a043bf45df952e 0x2b462e38e988eff)) (q (w 0x1f3a4efc2a313bd 0x4ec03c47cf85a2 0x24e09c809280f3 0x129a041c1230105) (w 0x1a7428d829b0d0e 0x1a6432e41398636 0xc6e34c8ec48277 0x350a32ec1511911))) (q (q (w 0x1bd44ef4c8983e6 0x24e05d809293bf 0x1bb437786cb1e01 0x11bc31186509a87) (w 0x3a662948a7e9cbb 0x3a0e36485031d05 0x38f4568844f0dad 0x14c20546d79cc6)) (q (w 0xa640c0866695a3 0x398e139869d0eda 0xab61568d1b0b4d 0x100c1db8a8701b9) (w 0x1bac33e8b010b3a 0xce474a8a4d0c06 0x100e34c8393071e 0x2c062a483571d85)))) (q (q (q (w 0x3a8e2c28231018d 0x15b275dcabf15b5 0xb0a281c5030a5e 0x61a33bc6770d0a) (w 0x61e2bc88a9041a 0x19da761c3db0741 0x317454f46778176 0x1a7475d4ec58546)) (q (w 0x2afc64781fc9d77 0x18640734c8f8d3a 0x39e0b3816b1126 0x18746558e6f1ad1) (w 0x9e47794e6f83ea 0x68c52d8e2d0d0a 0x3bd6033892e9dcf 0x39d277dc3b30eed))) (q (q (w 0x1562780c5070a2e 0xd0c7704a119422 0x3c4e03689ca9e23 0x1dfa78ac61d0ca1) (w 0x30dc4d3477f8a46 0x225261bc69b0d8e 0x6a40fe4f1793d2 0x1c7438889509e33)) (q (w 0x3c76037810a9e37 0x3c7e2bc85c11569 0x82e1c7820b0725 0x7746ff82110319) (w 0x3c8611581fc9bff 0x3c8e2bc817d161d 0x2d0276cced90b69 0x3b625a0c3a50742)))))))) (q (q (q (q (q (q (q (w 0x68c356816b03e6 0x3c9621b84a29db3 0x1ac2793c42f0781 0x13545244f2998da) (w 0x1a6c28d831c9e57 0x4400a839e863b 0x3cb61df83b9084a 0x33d400a83a30955)) (q (w 0x33d621280110016 0x152a745c7a11d15 0x355a797c413082e 0x145c6cb4f3198da) (w 0xb9418f4f338a0e 0x1bdc07284b69e6b 0x9c605a827081cb 0x3c447e85291085))) (q (q (w 0x49407b4f378a3e 0x1aca07bc529065e 0x29bc2534f3998da 0x3cee0d1850d0d36) (w 0x2f9c3bb83bf1e51 0x360445f875f1e76 0x1c841054f298d72 0x2c44ef8e4c9e77)) (q (w 0x164c6a449df8a52 0x3a0c3748e2f0b86 0x30142a786c9092e 0x39360788f3b0eaa) (w 0x233c44b81550e42 0x1a6c62582cf10ca 0x3a0e60d850d0512 0x3cf674182cf11b1)))) (q (q (q (w 0x297c3908e9d1c99 0x22fc2868c4b116a 0x306c1448f3d10c2 0x1a6c2578f290d72) (w 0x440058b409c9b 0x1d54684847d084a 0x171c38e850d0ae6 0x3bfc7764f2984e2)) (q (w 0x171c0d18f291e06 0x1ab438e850d0d36 0xe8c1cf8e2e9dff 0x3c0e0058015084a) (w 0x342423e8f298022 0x1c7428685730eaa 0x233c4348efe9e7f 0x3cfc0aa82d7059e))) (q (q (w 0x393425789e90ebe 0x171c1308eec9e83 0x3d1674a88d29e87 0x98446c8eed1a2d) (w 0x3bac16788ef0b8e 0x3d0443d89e905ae 0x2252776ce4d095e 0x3dc45982411dfe)) (q (w 0x1ff443084af13be 0x207c0a0883f02a6 0x312a07bcf3f0296 0x297c07b875f1dfe) (w 0x218446688bf1e7e 0x3de2578e4d1dda 0x1ae234cc6991151 0xe0c75849df9dd6))))) (q (q (q (q (w 0x3a52776cc050dce 0x3d1e1c686530bfa 0x1d32788c6a91e21 0xa923a6c6790cf6) (w 0x17d41d985cb1be6 0x62414f4df38d36 0x3d2e2838c389e93 0x25ac1a18f2f1d1e)) (q (w 0x3d36363869b0d52 0x1a6c28384970945 0x27ae05d89ea9e9f 0xe32036c06d1dc5) (w 0x1c2a73cccb71cf2 0x3c042a089cb1452 0x36a46a0869b1cea 0x141c16f4a298692))) (q (q (w 0x1b1c34d89cb0eda 0x2b642a94e759a82 0x152a56cc4f50dce 0x1c2c28386e70332) (w 0x188433c84a70333 0x39e41bd8c0519ee 0x390e34d82611c86 0x16f42e2844d07cd)) (q (w 0x3c0b3816b01ce 0x2a760338a9c9dc7 0x61e2fa85bf030d 0x3c0633c86870581) (w 0x17d46ff4f518952 0x2bc62e38af10c96 0x37126ffc2611cf1 0x1bd403686191dc6)))) (q (q (q (w 0x1cb2036c6a50d8e 0x39b47a443a98752 0x244308cb70bfa 0x390c44a472d82d2) (w 0x664459893d1bd2 0x7f419e86211a3a 0xc4c18188611a1e 0x2252771c6d3061e)) (q (w 0x1b4c4df8de91bfe 0x1a6c2a88ee3196e 0xcf47478a13095e 0x32dc2fe89cb0a0e) (w 0x1a6c25785511dc6 0x3b8c3b6869b0e5a 0x1cb636384af0aa2 0x26fe3548a131165))) (q (q (w 0x3a3c1a188650679 0x141c2fe872d137e 0x12bc77189cb196e 0x2ba2396c5510d36) (w 0x64435b865b0cb2 0x1ce45e849bf85aa 0x2c444982d51bd2 0x2ba404788b095d3)) (q (w 0x15440474ae9861e 0x57c30e81fc97a3 0x16fc7748c650c96 0x37a44ae85f50af2) (w 0x2ba44b28bd11162 0x233418788930aa2 0x66433c8a0282bf 0x93431084af1616)))))) (q (q (q (q (q (w 0x21a455f8de91132 0x185c1d485808c3b 0x269c22180e30bd2 0x1d2456c8111021e) (w 0x6543ce87a10f5e 0x393c25e8ba30ace 0x2c40938525078e 0x174477b40e38aee)) (q (w 0x8c435b80e311d6 0x2264126861d064a 0x239c2a8868f1bd2 0x86c4218a451046) (w 0x21a445a8abf0c42 0x1ce447540e391f2 0x192444c85cb05aa 0x12bc0cc8bef049a))) (q (q (w 0x17d431088430162 0x43e6a08507193e 0x172c4c68b1911d5 0x8ac56c864b0f42) (w 0x23c449685f5021e 0x14942a886d301c6 0x2c45228823024e 0x22d455f86211086)) (q (w 0x39ba071c8f910d2 0x35a42268cab00ce 0x23c46f488990b8e 0x38c4798dc51d46) (w 0x12bc1838abf0c42 0x1b1c47c8ce910d2 0xf1c2b340e3916a 0x160c2e887af11d6)))) (q (q (q (w 0xa5c126816d0ca2 0x2adc22386b715b6 0x37a42bb88991426 0x1a3c34d8a010bd2) (w 0x187c363876d11e2 0x22d44eb8507193e 0x1a140e4410f9a82 0x171c71b85b70ca2)) (q (w 0x11342238de91132 0x187c08788f31b8a 0x1db428388f1193e 0x1b1c34d80e313ae) (w 0x22d429288f91a82 0x150463c40e39086 0xc0c4308d9703fa 0xd246d4830f0626))) (q (q (w 0x37a4146886a821f 0x540058e6d1452 0x141c0088d97084a 0x36a408789cb1cea) (w 0x1a6c2578d4100da 0x15f4641406d8692 0x4fc08e410f861e 0xac435b4111815e)) (q (w 0x22b416a81910222 0x256443a81fd1882 0x182c3158961021e 0x3b84470870b0d4a) (w 0x145c6948aa50a92 0x232444589d90a0e 0x22c2036c34900da 0xc3c517810f9bd2))))) (q (q (q (q (w 0x5cc14c4111919a 0xd146538681021e 0x1a6c08889c30676 0x43e466830f1126) (w 0x1a041c68bed1385 0x43c4ae876d1dd2 0x233418788930d36 0xd3c6d4410f80da)) (q (w 0x9fa088cca7193e 0xd620ccc991131a 0x7bc1b141c98462 0xcf467b427f83d6) (w 0x125c344428d8626 0xac60b4816b084a 0x15ec18f82e30d11 0x141c24b8d45186e))) (q (q (w 0x1b1c34d85851d1e 0x17f4104864e8677 0x1bb418e833a868b 0x3a3c58585070c42) (w 0xd1218ec6c70d36 0x7bc1ac433b888e 0x2bc727434583d6 0xd3e16082c3031e)) (q (w 0x26c5f286c91e59 0x30e421b84a48753 0x110e363869b134e 0x24922a0c1551e7d) (w 0x3764492456789ae 0x1ce658185cb0c3b 0x188c327846f0c39 0x187628385170e8a)))) (q (q (q (w 0x1ce2372cdd90dc9 0x22fc3488eeb0bea 0x3014687861d0626 0x17d443d869b0606) (w 0x1b9445f86911dd6 0x22fc43d8eeb0d22 0x3ac230ec57d0c66 0x1b961818c051a1e)) (q (w 0x1aa468e833b156d 0x8f448c433b8c3e 0x2fbc6d4864f109a 0x14b46e247398c3e) (w 0x21d63478dd88f3b 0x1a6c1878b8d0ed9 0x217448688b091cf 0x243443c82b09233))) (q (q (w 0xaba496c50d0d36 0x1de43b887b71322 0x904058832906da 0x257440a88590d1e) (w 0xbc42f4892d11fa 0x19e433f83a7086e 0x1cec09081530282 0x3cfc501877709e2)) (q (w 0xabe48c875f0a1a 0x17ec6568c930539 0x380c39d87770d0e 0x390a1b6c50d0d36) (w 0x10de43d8161095e 0xb2248cca4911b1 0x2364057819b1d2a 0x1dbc4c68c3f0972))))))) (q (q (q (q (q (w 0x15dc2c087b70f5e 0x1d143118af1128e 0x123c2f485fb074e 0x12944d086790d0e) (w 0x251434784a70e76 0x7ac34d88bf04c2 0x10dc4a8852903ea 0x10de43d8161109a)) (q (w 0x1d142c0c5d11cb9 0x1cec4d089250bf6 0x10de130843709ae 0x10dc3d7cc051a85) (w 0x10de047869b10f6 0x28bc11d844b1dd9 0x984402819b1d2a 0x24924d0c62303d6))) (q (q (w 0x236450b84d70b02 0x9844a2868f1342 0x22fc28b85070e8a 0x2e1c5f5458190f6) (w 0xf1c4c68a6b097a 0xfcc1d384a89343 0x26864d08783078e 0x193c30586ff044d)) (q (w 0x89e29489a108b2 0x9842e8846f1e8d 0x1bfc11389248dff 0x19d433f86810d76) (w 0x17747a186eb128e 0x1a3c2578a1711b2 0x28bc1928161109a 0x1a6c43d8e7912a2)))) (q (q (q (w 0x1942113c2610726 0x11bc772840b1502 0x135c49285d100ce 0x16046028e79044e) (w 0x1d144a2887b0d36 0x22fc13085170a0e 0x141c28b8744844f 0x7f22eec3a90b03)) (q (w 0x1b2c756824b1bae 0x1bfe2e685f50cfa 0x26861308dd71809 0x5940b4830f0531) (w 0x1cec2fd8cf493af 0x1ada514cd090d36 0x28d235bc2cf18da 0x365c18f849705ca))) (q (q (w 0x52c6a08a0b186e 0x143434d88cd1e7e 0x2a9c6a08932863f 0x36946504a459a12) (w 0x1a6c71d83ad121a 0x1adc26b8a450a1a 0x11f42b4431f863e 0x143451446b78a9e)) (q (w 0x3bfc21483ea9453 0x2a2c0c6890d11ca 0x12042e88c491b4e 0x1434257831f1452) (w 0x328424b8a02863f 0x174473088670c42 0xfc4647824d1452 0x1adc64f48678a1a))))) (q (q (q (w 0x143479f81411a12 0x153a35bc6f5095e 0x3762545c1411b4a 0x23f449988cd05ae) (w 0x2a96636850d10f2 0x1ddc34387b90781 0x2a9456cc50d1406 0x11346244aa58826)) (q (w 0x2a962868aa51b42 0x1a6c72c84ad0dd9 0x1a1c68c834e895b 0x12b470186790cfe) (w 0x285c4678eff11e6 0x3cfc0a0814b1e6e 0x1bd4286869b095e 0x23ac26b868f10d2))) (w 0xd3e55288b511e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,9408663730893022838934),(14,262470492037476336092465086468),(15,9408979023553500029150),(19,67),(20,108313439338637),(23,1153060606586691772),(24,77380661380308928101482672),(26,77380144848956864553558185),(31,1035941177416278183),(35,7305698876043176362119),(39,279808000370424893023302664236),(45,936859236700397701),(53,3166850113202627106908418604445470220431294481),(54,5192928284426542422442361379020852),(58,4868332964281059952613237246247048),(60,477901681024119832446497955972),(63,389300641935207681905832873525591345864708),(64,14020088513050473963580),(65,389300641935232441916208542080267184160785),(66,68725987008568),(67,4422080338314117699579800034803847),(68,62870599741582824055120008),(70,633902378470199059586596749471),(71,123158255804585),(73,626464157034196879279943458870),(74,9445881521099197178046),(76,72845418376549428609794188),(77,9445872513900143747292),(79,9445881522747390484639),(80,130869245478019521155612691),(82,124825391341390493196558374),(84,9371954918370355814558),(86,9298240002967754580101),(98,8264965591174996852832),(99,1148550411634647206),(101,7379458818094390100040),(102,9335178524913699397813),(112,141304224317621),(113,23386869886704919346530778253790941808440178565172),(114,4259907880075743530455019578727179550095761490),(115,1085495069048594558),(116,9335065917328211648674),(118,9224371956933029240979),(119,9039904516195933970589),(120,1139534415682830529),(121,125908847091913),(123,76776124638460726039216215),(126,2576175538829464527169595507990557),(127,8892371100950437871782),(128,633901773564567404400195633314),(130,9334876759545986932800),(131,567036991036003969187728384052),(135,348491185450946291945643323505437753925684),(136,23386869886714557933168024772985800960907018494016),(137,6510272568),(140,104465886945415),(141,1026921332502495364),(142,5192928280498603478425379494158486),(143,15237582624166085640230),(156,16980025501),(157,1139536611148849264),(161,58337681405932862709162129),(166,609136020496080757307890466966),(167,8892344059559316570269),(171,9335065917328345809041),(173,262470492037476332793191841836),(174,1135039063399309484),(175,23386858736340462312577721689879302121355171233823),(176,9445872482559229968543),(177,7121258449754669891612),(191,15099961385),(195,626471413245770012427306827944),(196,1026915284316102788),(197,1026919682362613892),(198,1026919682631049348),(203,262460819745340580137078677510),(204,1022567792147868567702512001055),(206,8892375574860163776647),(215,819750800968704134),(216,1035927981531660455),(217,1035923583082487942),(218,1035927981128999046),(219,1035927981531652230),(221,108202919603131817482592293),(224,9445602261084432236694),(225,886458763938100011655152197670),(226,74357424264358147099312296),(227,11843061923291695710216),(228,7084410014100092149918),(231,14020097521899197530172),(232,12953297046),(234,9335115478367811158180),(235,711654512695975969),(244,1783483730447679532),(248,124825870961239459784966194),(251,11275010113),(253,92365487005761),(254,102266259734690),(257,631419243840446821342454792354),(258,1139514621720789020),(261,633901773675207332047424340128),(270,1657386790648406055),(271,117661166739545),(272,86441664311034065799340054),(273,13208364209366475923529),(274,6778429481),(275,348491185451032967396943115078562451554391),(284,39881687938962269401209586782764712082),(293,1085469776657326242),(307,38387564200849228427763744),(309,8412584591853762674742),(312,127005875314835),(319,1144019320927789214),(324,11274756136),(326,77078356160951919358484642),(327,76472970675217147451875369),(331,12617949348),(336,9445872482560035274912),(338,15369650377),(342,255045269358192319330251063334),(343,348491185451032967698104604776149107269687),(344,9224480056517353636003),(345,2089249140121645640189681982504982),(346,16376357019),(347,12617949344),(349,9408924951217222000800),(351,104465886920854),(355,1107989974220185750),(358,118209782218888),(367,1026940575633997924),(374,7785078825),(377,14020088509751603191861),(378,309520072655074539185241554980),(384,9445602257236074447005),(386,815247201072857245),(388,633901773564567407697119690909),(392,3121511),(395,9261116804849248575650),(397,1139543212245295273),(398,2854842515468004555564574050028730858513645726),(399,2854839791214862071387104568577301150537072727),(403,1720444882952659003),(408,596742111554383391329491157126),(413,633902378470253115977607078050),(414,1148524020670759074),(418,864796144030818462),(421,8523220015354494574742),(423,2854839791214862071387407095234159230495416384),(424,1153060607593291957),(429,1013420429359259807),(430,1144019871287656606),(431,6752310062980900307046),(432,1035950524204638342),(438,77380587593330433837146280),(446,14093884498193834369086),(447,9482671395115413872775),(450,819750800968704151),(452,13577366650333441073200),(458,5906112553),(460,135252212596871),(461,8560329682331811217544),(462,7785422921),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(468,77380587593330983257620649),(469,77078356151936474907336882),(472,8560226111637156855941),(480,1026932878649892996),(482,2535588431865492539137347690135584),(484,1080973868241920017),(487,12027664488512367419398),(495,1007672),(498,1035945575865450695),(499,963883583378350214),(500,1035941177416278150),(501,1035945575865442438),(504,9445872508950931742893),(507,240188176162202194881391362056),(508,240188780625112002195844497416),(512,12953198728),(513,5192923325413125664302841235521696),(519,139102315454665),(520,123314603042287727034376258),(522,923326993851793540),(524,1108003719927357575),(525,932334193106534532),(527,279807395833728110513388732462),(528,986377388634980484),(529,8264708851355110244382),(530,119860593524899),(532,1044935730206638215),(533,703177750449056501326776868884),(539,42540427911503047777942654001997414487),(540,130302598054029),(543,87421308928054),(545,9445881522748598812892),(554,15369691337),(558,1103508914581086358),(560,96718234826097957221507104),(568,1085493417432490153),(570,1013429776952729733),(580,8892371098750475092164),(584,14056855885013754445856),(585,8855473082259450224692),(594,1802436),(605,108504892736056754065448982),(612,122060220711062),(615,1013428127551529110),(621,2576153255002063075174714236715044),(623,9408740297027980017694),(631,110511657238663),(632,140754468741308),(637,2535588435190149223542019976560672),(641,9445872500154771439775),(642,9445746396066401747101),(648,9445872500153832145056),(650,14093884491596093202487),(656,16376283229),(669,1153061707440586911),(672,139104395993281),(675,17114521759),(685,9003038028203050729604),(687,139102650998985),(688,15100444713),(691,1008916274136948823),(698,13135104161375536848932),(701,15436906723),(704,1139533865859792992),(706,1148557009375518910),(708,9298064316948259307644),(709,77378373745326065670439072),(710,1157533419083047045),(712,1144032512986611838),(716,8523301091694270054569),(719,7769009657598464752227842930434070),(724,968374535937245319),(725,8855513643798457016494),(726,8389140521),(731,1071984270166769830),(733,11274821689),(748,125906363785349),(750,633901773564567417045451612256),(751,76775866442597092170309782),(752,7084108205846258155548),(753,1148524020133937302),(754,564555066070044689668406050948),(755,14765072517),(758,314470925933343369032054227017),(760,1071984270166614182),(761,14021128846212858257453),(770,1080994217999302828),(771,1135039063399170220),(772,1135037413527748780),(777,8389402697),(778,16980263069),(779,13503584177088541343790),(782,42540427911503350009275953322459398231),(790,123705863176220),(791,1144046262788145326),(792,1144045712428351662),(800,77078356160951919358419106),(802,14429716639),(803,15101255839),(814,7121280977100065587333),(817,314473646385412919117136715849),(818,13577312605488510509093),(819,76473819180408546650243222),(820,15385134060406556999730),(827,124807321936031),(844,9335137998565105508516),(859,5192923329040788625411257238478912),(864,74357498236005667501957255),(866,1720444882952609823),(872,1144052860663341242),(874,8781695141208258961583),(875,596756922851208703378894168226),(882,5192923329041194462796328870584482),(887,1153060608667254972),(889,1031430429688086685),(895,633901773933556344464017268898),(901,1153061708313116862),(902,609136625549358436973267959942),(915,905331838540906661),(918,2854842515467903024654361497269167274022592564),(919,76775239046128054444212326),(920,14499618272979467206722),(921,1842030525603495980),(922,38388006895683748747452445),(923,103670074928321627548999702),(924,23386869870378677827142152746240995657025717706781),(925,140754468831452),(926,3547445),(927,5192905994554511962466671706652840),(928,16980304029),(929,3547421),(930,1008926177124515936),(932,3547423),(933,14429716627),(934,1112514465776443560),(935,123708548587653),(936,3449129),(937,105014636109975),(938,1153045214430617760),(939,1026920232789540996),(940,1819512527466643500),(941,16980345047),(943,15100870713),(945,761925),(946,8892267485169968095374),(948,4685896367175817945126),(949,13245334269153927553118),(950,9445872513900143747260),(951,3547447),(955,16980385988),(956,3547457),(957,3252551),(958,138553766633545),(959,115461676862963292083855447),(960,77380661380308926490812592),(962,2892105),(963,3481929),(964,11806488200064943972400),(965,756685010740740136),(966,122060220211335),(967,8265145769249180598430),(968,1026900988382969956),(969,1108007568822427798),(970,522470887988322357),(971,14130629347210840129606),(973,3514711),(974,77380661420846272550281435),(975,900800198816596040),(978,240188780625112002195978715144),(980,3514721),(981,106389641527148872540094481),(982,1589840493759103038),(983,633901773675301922483341738146),(984,3416421),(985,3449189),(986,3481957),(988,99517749076101),(990,3449191),(991,3481959),(995,8781695141205171814550),(998,3481969),(999,314467902216666120478404116488),(1000,15237560107816880586802),(1001,864771401797632064),(1002,1134987379439861884),(1003,14429905059),(1004,1143994578694602878),(1006,2535603292888472296343975930331168),(1007,1080944183911415920),(1011,1040455223679312073),(1012,9076667379610442629270),(1020,815244450481340432),(1021,139103322169540),(1025,110513200824455),(1026,77380587377132908953485472),(1031,1396149973103861782),(1036,7160005063734724028739852773564471),(1038,123705862897680),(1042,609136020754357694537387278470),(1043,963850593599782998),(1048,1139516820744306742),(1052,38387564200851427920691238),(1054,73753367372096930460377261),(1058,13221675141),(1059,711649014467035166),(1065,1139534413736353968),(1069,1108003719927685303),(1071,9482495749231247368342),(1073,11342626949),(1075,42540427911503047814773085157564104830),(1077,819735405523927094),(1078,125906363785380),(1079,1035908187637710950),(1080,1103508366972870824),(1082,55531176271928),(1084,1148550411231920335),(1086,1153045212618539184),(1088,74357498236005667703169159),(1090,96718751334932021088878623),(1091,1153027620096893087),(1092,72544293960510362747142301),(1094,77378373745327715809411088),(1096,123708548587689),(1099,76472859945201012249641000),(1101,110512261300374),(1102,1008886589873487968),(1107,827480),(1108,9003096605238333579428),(1109,1148550411634647238),(1116,810728206269186100),(1123,77380661434355418943291456),(1128,13490110597),(1129,1040435979809554582),(1135,1148522920622260288),(1139,9445872508951535820981),(1140,38387896215216009163317279),(1147,76473007717346079250292900),(1152,7748727289404285971798725258649687),(1154,8486470663287281696936),(1155,9003038039198368415894),(1156,1135024767264104534),(1157,67707963033333395198836788),(1158,1148557009375469730),(1159,125908847050953),(1160,1139534414273069190),(1161,5906014249),(1162,864791743903596608),(1163,9335137994716412084412),(1164,1008906378532290613),(1165,9408965508355497320607),(1166,1085493419378811016),(1167,68726255444041),(1168,9003038028203050729609),(1174,77078356178969069868556492),(1182,66497561474192870334038068),(1189,9372085506261505196084),(1195,14093884498193834369118),(1199,869294245563105404),(1203,9371815253450089218100),(1204,1157564208629153856),(1205,1148557008100139191),(1209,96716463916146683877253149),(1210,1108016912255041711),(1211,103366958043230825345597513),(1212,1008923977160794176),(1213,1008923976489705526),(1214,1720444885033271358),(1215,14093884498192558907423),(1216,968374537145360519),(1217,1720444882952806462),(1218,963870386419851397),(1219,9408852908468268966048),(1220,1607847196626649136),(1221,1148536116574019782),(1222,3383639),(1223,15237433991633413226566),(1224,3383607),(1225,14093884498192760234015),(1226,3416445),(1227,7785062441),(1228,1310855),(1229,14093884496544566927422),(1230,1153061708313116883),(1231,16980345042),(1232,42540427911505465924671241645886611618),(1233,11437260579666835972118),(1234,8560329699926145007752),(1235,1153061709319864540),(1236,1148539965200285846),(1237,2576175533993503016825790451154975),(1238,3383679),(1239,3137917),(1240,314474553190408551085338230815),(1241,83021986971678),(1242,118209647952019),(1243,134154513096837),(1244,16845971589),(1245,13614260143428863828028),(1246,314474553190503138225136828496),(1247,31133308239327158300123158),(1248,1157564200911634496),(1249,869299742987010207),(1250,106113543618696),(1251,1612349146651205702),(1252,8389328952),(1253,9408979022452780179644),(1254,2576175539735826751410799204818976),(1255,135252682399907),(1256,66498004196050639363276864),(1257,106113677393950),(1258,675614717339238430),(1259,1139544859096817827),(1260,1148557007965921461),(1261,13023824702788267032598),(1262,1589840495638200382),(1263,11275010101),(1264,12986944728738264907808),(1265,9408852909568585900192),(1266,64987179143083960426365063),(1267,5192928284428645734132113135296674),(1268,5906038837),(1269,140200014823583),(1270,1148518522240098454),(1271,73753182891143743537709225),(1272,63778184683576),(1273,240188780772721991280061104160),(1274,1108003718115508390),(1275,1040449725517078678),(1276,1108009217821393055),(1277,11342708869),(1278,7121289985950399873183),(1279,1720444885033402430),(1280,9445881522748867313852),(1281,14765670581),(1282,1157565308946088000),(1283,124826276771579287373799446),(1284,314465182133594509959883964448),(1285,9408979022453115945148),(1286,74356280534697629862477956),(1287,160950341060676716899353206806),(1288,279807697917627081478013059104),(1289,16577429685),(1290,869296994543542434),(1291,63777580441653),(1292,14765629641),(1293,9445818439364976648352),(1294,633901471333153050184327233708),(1295,9445818456959310438560),(1296,38388006967749042118574128),(1297,3023207),(1298,9445872508951536042172),(1299,240188780625143532341844033568),(1300,77380587593330433837351112),(1301,14429905032),(1302,134153036538003),(1303,9445818439365111021737),(1304,7933005284632488460420),(1305,6778716216),(1306,9408852908469007302810),(1307,9445872513898734166197),(1308,77078355922227602391466014),(1309,9445872510600198709309),(1310,9408663734191759048854),(1311,1148557006153900192),(1312,12986944728738331992096),(1313,999917327058518166),(1314,77380587593318337531068488),(1315,348491518001428258021235147964812933480606),(1316,5906030645),(1317,1044947826982305928),(1318,105015844151461),(1319,13758922909),(1320,13758963869),(1321,1144031963700273247),(1322,5906112565),(1323,139100503318685),(1324,855784546259771542),(1325,1148522920622260386),(1326,14429610120),(1327,810736450055700532),(1328,963858837386477632),(1329,8892375584755768656008),(1330,88521222914112),(1331,127554691555400),(1332,1013428126947205270),(1333,3383655),(1334,139103322169525),(1335,116010759012502),(1336,140198672515126),(1337,140204712927420),(1338,16913301560),(1339,38387564232372776082063408),(1340,134152566751405),(1341,9371806280889343991966),(1342,38388006967750141495722032),(1343,115457101755155197461012511),(1344,1144045712428294318),(1345,9445746390018014355616),(1346,1153060608667254963),(1347,887309742778802308),(1348,9445818439365110866080),(1349,628947292734008928875256070305),(1350,945889557857503962288917823510),(1351,14765711541),(1352,9371810785588952809630),(1353,12953297032),(1354,968374537145335958),(1355,16376045731),(1356,8892371098750474584199),(1357,127008023060627),(1358,1085478024068276390),(1359,1143997327339405366),(1360,633901773675207332046149271709),(1361,609139345669368572183893950536),(1362,42540427911503047814777594804505133143),(1363,981897982156275784),(1364,14020097521897922011165),(1365,74357940935342691024781490),(1366,14020520895449146540148),(1367,9408965508355497377975),(1368,9445881518350417797303),(1369,77380144655275139924230303),(1370,1044961022799585444),(1371,9445881522749001547998),(1372,9003042535651304448173),(1373,623995533130310267332200071364),(1374,42540468498609103542788855944636022918),(1375,1139514621721690274),(1376,1157564205609951396),(1377,93091568025198314727579684),(1378,7708197100478817968404084289929252),(1379,888896262688041449618781429830),(1380,76473561146694288360972489),(1381,11437260579666835972134),(1382,37783101282014371540017193),(1383,945855437886111891),(1384,1044949476249747591),(1385,75566866777478066511241399),(1386,1134994527406293116),(1387,14020097521899197399100),(1388,76472970819344986623353001),(1390,458805),(1391,8855464076159572877366),(1392,633898146676441616215547707565),(1393,9445818464106941382829),(1394,633901471333153050184327495884),(1395,1148555905367113890),(1397,93694961046367352297766943),(1398,1098981675453816996),(1399,9335097462316812542088),(1401,29319845686892426971840520),(1402,8389058613),(1403,114861087508179586625601596),(1404,134154580041892),(1405,279807093454708266964170965024),(1406,2576145825245690521095919175467039),(1407,900799097895395409),(1408,9408965512752537133215),(1410,8560081978854747472005),(1411,633902378470167539329960165406),(1412,9224227824150620070042),(1414,15235195044),(1415,1044961022799282309),(1416,105565330546729),(1417,8523301078498788278405),(1418,240188780625143531241661005846),(1419,15369732229),(1421,9224480056518695641235),(1422,6510157880),(1423,38388006895680449608409117),(1424,14020088513050473963612),(1425,135254830145686),(1426,100617462030469),(1427,13490266272),(1428,96718234826099057001496593),(1429,96716463916146682937737233),(1430,7084252354570109820981),(1431,869298644079460514),(1432,110513066672275),(1433,76171329511625752231428252),(1434,1802309),(1435,1040432131183132807),(1436,16376324292),(1437,14093884496542821785631),(1438,8560329705973257527462),(1439,9445818464106941358256),(1440,574474000446768720772995268740),(1441,134154512801925),(1442,14093884496544566927454),(1443,3137895),(1444,1144019871287582878),(1445,9371954918371362455710),(1446,9076811512392852299974),(1447,5152341173534926836467689682354326),(1448,118210789040275),(1449,135254360244374),(1450,77077322904565522776735904),(1451,14429520007),(1452,9408965501208202059959),(1453,869298644079460476),(1454,1144046262788087982),(1455,9445881521098123124919),(1456,15100993695),(1457,589329584920792349826102902918),(1458,8264965586776614797408),(1459,69521019978091384634785926),(1460,9297839136966555172918),(1461,1098977826827403397),(1462,14093884498192089145375),(1463,9408924951217087725728),(1464,9445602261084029599901),(1465,13208440781556264263750),(1466,9445746396615486808224),(1467,9445872500153832251552),(1468,9445818456959444705440),(1469,9445818456958974943392),(1470,74357424264358147099336872),(1471,13490192517),(1472,314473645795076575262272897056),(1473,77380661420849020725223623),(1474,8597151127729539006632),(1476,1148541614467727510),(1477,9445602264932722991264),(1479,77380144655277889642840224),(1480,1040435979809603759),(1481,1024088),(1482,7785341001),(1483,77378373745326065200660625),(1484,1148524020133937318),(1485,1035950523265114246),(1486,134153036554421),(1487,633902378211768997221594579055),(1488,15101075606),(1490,314474553190408551085539557407),(1491,9076838516396282527879),(1492,2007128),(1493,15101075592),(1494,8781690634858913120422),(1495,14430011573),(1496,77380661420849018577494191),(1497,1153054010859307153),(1498,118210252169382),(1499,42208120924935010239861917906332008598),(1500,99135164195684672134782993),(1501,141302345474184),(1502,77380144655275140729553056),(1503,2941281),(1504,9297726534879094947892),(1505,8855256897381701705751),(1506,9298023808193663434908),(1507,9408924972108614082722),(1508,125906229543045),(1509,9445818456958035108000),(1510,12617949362),(1511,13134644792563942072388),(1513,1107986125795221654),(1514,13577375657532561612848),(1515,8227819848115755081766),(1516,2576145825245948775514051426123793),(1517,76472749255711228795732020),(1518,1612349146651205670),(1519,1040435979809628310),(1520,9408663735841026490518),(1521,14130498728526183006240),(1523,824257697989820468),(1524,1148524020133961878),(1527,1153061706366836926),(1528,77380661434328480908484770),(1529,2089328377956747197197808744792072),(1530,1099004217925451977),(1531,14093884498192089227295),(1532,77379554359460933129224351),(1533,7785160745),(1534,1482915),(1535,9298059812248247607377),(1536,8389320777),(1537,900818889909919796),(1538,1139516821281816738),(1539,14429905056),(1540,1135011022027219100),(1541,138550545416244),(1542,4686035992508094652447),(1543,9076870068535266418886),(1544,134154512572549),(1545,16577200261),(1546,103366958029716727928602697),(1547,869295344336420894),(1548,140754468610253),(1549,100067638190121),(1550,633901773896676369315980345541),(1551,9297978754048064987190),(1552,633902378211998707192077582498),(1553,9298059818841827450941),(1554,140200014946463),(1555,7084364945110549839902),(1556,42540468506038256928231205614117994655),(1557,7896021713497137275014),(1558,9003096605238333579460),(1559,14094467253),(1560,76171218997795045942567068),(1561,77380144857964065217847501),(1562,1148541615004549255),(1563,1153061709319733421),(1564,633901773896676373164203933900),(1565,1153060608935756001),(1566,8855301951524280041616),(1569,1148555906575147164),(1570,7785078837),(1571,7785160757),(1572,1085491218744918185),(1573,100067638255673),(1574,8486403092793753395252),(1575,77380661380311127124476073),(1576,633902378470266635022356619428),(1577,1144014365272825887),(1578,7785160759),(1579,70125113953013925757911172),(1580,9372085469425852481588),(1581,1098978926540431493),(1582,1139511323186765957),(1583,810733703222796349),(1584,63777589254200074196631684),(1585,16913301621),(1586,9445872508951535780027),(1587,950367834143244420),(1588,990891434696556676),(1589,7379517371482253041727),(1590,15302295669),(1591,5192923331761572848966106965835986),(1592,9408924972107674493094),(1593,5192928280801167231442936556495010),(1594,5906030633),(1595,9445881489758954578080),(1596,9445881516150320652447),(1597,118210789040263),(1598,13134824938198170091588),(1599,1080994217999302821),(1600,1080994217999442085),(1602,1153060607593250997),(1603,134153036587189),(1604,9408979010355669123247),(1605,7121280982050014674960),(1606,434217),(1607,77380587498728999716487330),(1608,1026918033095172228),(1610,122060220784775),(1611,15369732297),(1612,15369576595),(1613,9408852893623519715490),(1614,1148536116574019785),(1615,981897982156210240),(1616,1144034165945630846),(1617,77078356138423475190014114),(1618,13208440776058035019846),(1620,1108003719927611575),(1621,1085494515534733448),(1623,14020097521898996146236),(1624,968387732626989206),(1625,1044949476249239685),(1626,115462211281029),(1627,9408979022453853921468),(1628,127008492937417),(1629,9408979023553701462238),(1630,16913301592),(1631,77077913330981370322133154),(1632,139101174423733),(1633,13134604257418516668484),(1634,1139516820879220900),(1635,9482446177196128600118),(1636,1098988822950387867),(1637,9445872497404247711908),(1638,1157494381789184064),(1639,9445881516150925017278),(1640,9408924972110828986569),(1641,1026900988382969944),(1642,108312969494662),(1643,631425591586592153365460287678),(1644,127008023060630),(1645,968378385771700374),(1646,9003038048546163638472),(1647,9298258014618626179228),(1648,77078356138407532808282274),(1649,65894390187793823386845316),(1650,6510272565),(1651,8892375605650314944687),(1653,981902380337037398),(1654,9445602263833748308143),(1655,77078097884006443927306402),(1656,76473007604740144639770664),(1657,968389382095954055),(1660,314470019239010186554421731369),(1661,815249400767201437),(1662,106115154485405),(1663,1860056473280430142),(1664,77077913371520365246292130),(1665,8560329699926614810760),(1666,1099003667498467460),(1667,125357748822163),(1668,2072795),(1669,9372080983420290474079),(1670,77380587633871627650302125),(1671,1085473625552068770),(1672,2576175539736011349473519827648544),(1673,2576175539736011340464119670374431),(1674,981897982156251301),(1675,9335137974922383736992),(1676,633901773896676362166604251298),(1677,2941239),(1678,77380661434355418943291554),(1679,77078245480477032680317118),(1680,1013429776953188487),(1681,134153036538019),(1682,138005085331620),(1683,911191879182738453830409502768),(1684,1080983771162443888),(1685,160950945671164983153298505750),(1686,279807093454717276362448961568),(1687,118210990350469),(1688,122060220588179),(1689,1044949476249747589),(1690,2089249138308219985750544515063830),(1691,633902378359595187678180262094),(1692,999917328266616967),(1693,8523395679379461947524),(1694,77078319244940828349309135),(1695,77380661420849022000152751),(1696,1153061709319905485),(1698,1148557009375502556),(1699,1067478469435760772),(1700,77379812613877415105822880),(1701,9076653868811560542377),(1702,140202431144134),(1703,122608969900183),(1704,1035925232349929606),(1705,77380144848956865694474416),(1706,720979),(1707,7785422935),(1708,6778445877),(1709,8154384229017440518280),(1710,9445746397715132653728),(1711,8264902508340929019956),(1712,7708226811039982178460665895198777),(1713,1085491216597000332),(1714,16980386007),(1715,9335065917328211591328),(1717,104465886920863),(1718,76473782561672966145056988),(1719,13134604257418516668452),(1720,609136020865038158979241525385),(1721,9445818456959444656288),(1722,41107056958636640007020626),(1723,1098986623591686278),(1724,72846082535909922618753184),(1725,10738606213),(1726,1108007568553951415),(1727,1153045214564843713),(1728,720949),(1729,118210789040294),(1730,8376949639953824254176687850725431),(1731,7785431311700773118084),(1732,74357424376962982666748038),(1733,631425893485965129097560735903),(1734,92919471267975),(1735,14093884491596093440062),(1736,532533),(1737,11342708881),(1738,240188176162233725023968010262),(1739,981897982156111924),(1740,76775091584784699926102177),(1741,110513872085161),(1742,13577312605486161862673),(1743,1108007568822427783),(1744,9445818456959444811977),(1745,450613),(1746,16376365275),(1747,14765596805),(1749,16577691858),(1750,999920077985431702),(1751,5906112567),(1752,6778789975),(1753,55531243315255),(1754,827448),(1755,6778527799),(1756,8389140535),(1757,9003042535651170205829),(1758,9076883578784056991945),(1759,9408884439714182586569),(1760,125906229469331),(1761,125906699329705),(1762,9445881521099398504670),(1763,2007096),(1764,9408965504507206557855),(1765,4624919282981349399911396862001184),(1766,8264988121264338763830),(1767,14765670456),(1768,9445881514501254799550),(1769,76473081517817778801025186),(1770,1148524020133838998),(1773,9445881516150522241214),(1774,1049465172316979241),(1775,8560329696078257004680),(1776,14899929271),(1777,1044949476249731241),(1778,125906363785385),(1779,63777580441641),(1780,55531243233321),(1781,13154820275),(1782,140200685887542),(1783,125359358738520),(1784,240188176162170666932670439432),(1785,139104396026057),(1786,1040449725517054102),(1787,8892375602350102446216),(1788,13490266262),(1789,1114135),(1790,1139548160517439645),(1792,1024056),(1793,16980386002),(1794,1108003719927685270),(1795,109963310866579),(1796,1153045214430625985),(1797,92919404085393),(1798,16376283341),(1799,8560320698774204096645),(1800,1148544913002610895),(1801,96716463925153882192478225),(1802,15101173956),(1803,1108007568553951367),(1804,106389051208817217095598111),(1805,96717644530285399425548319),(1806,1144046262788284590),(1807,76775645023126360302100630),(1808,9335137996365948010660),(1809,1135026966690889852),(1810,6778708041),(1811,1035947774888738918),(1812,53332152950837),(1813,1157565304919687264),(1814,1040435979809603750),(1815,139103322128580),(1816,140204713017569),(1817,1040432131183288470),(1818,12148162724),(1819,9408911461862038323398),(1820,1108020211259728038),(1821,1085491218744901801),(1822,1040457421293019305),(1823,711647912471830561),(1824,11437508280944943357974),(1826,12282405028),(1827,5192871331931180512407868379775136),(1828,12986944728738600509472),(1829,106389051217824415410806801),(1830,628950013370541390801052303447),(1832,1108003718585311410),(1833,74356059200793093166407842),(1834,118211661512887),(1835,549710364806472495737670254724),(1837,864778549764063296),(1838,77380144830928721678827695),(1839,120960373522613),(1841,5192923329040936118294109444391062),(1842,633902378027445676620377243712),(1843,69218419633349396719222920),(1844,1062977070778040484),(1845,9334921799940844101794),(1848,38388006967746293205024816),(1849,12282232979),(1851,5839069240),(1853,9408979012005607579810),(1854,4706086062922787807425692590923912),(1855,905320293467472036),(1856,13134604254669603110948),(1857,42208120910081845462377113162088914997),(1858,77380587633871626844995757),(1859,9445881514501053210783),(1860,77380144848953015792959657),(1861,15201058422391413866528),(1862,633902378359595182179548192902),(1863,5192928284428498070106432943407262),(1864,1612420065151197254),(1865,9408843892471847182400),(1866,869299743725289634),(1867,1040432131384615062),(1868,115457101755155196991250463),(1869,2576175539736011340464119670366237),(1870,9335065917327406284959),(1871,792729753027379335),(1872,1040432131384664214),(1874,76775681952659249403863214),(1875,76775866442592144233611414),(1876,12655038453846748413990),(1877,70126184003803232857030790),(1878,9335097462319832473769),(1879,9445818456959310102673),(1881,9335178533710396661980),(1882,99135496273106795925676049),(1883,1144001726661034110),(1884,1135000024628928636),(1885,1139510223205376162),(1886,13208377720165357772847),(1887,9334903780586948034588),(1888,15975407323077493055510),(1889,8523301094991194112132),(1890,76776124422288498580709502),(1891,9408979015306290381007),(1892,945824577910317811873073520711),(1893,1035927981732978822),(1894,70126183859670450447646854),(1895,9445818456959310471328),(1896,77380144848956864352297136),(1897,1107986125593821331),(1898,900820540922560584),(1899,127555161366691),(1900,76775645027646452603887779),(1901,100616455315519),(1902,9408979014204631015586),(1903,5192928284428645743144262272819362),(1904,9445881522749001294014),(1907,77077581330114941900103842),(1908,633901773564567400001813487778),(1909,11274756149),(1911,1040435980078080166),(1912,8560158547195238596744),(1913,631419546256495266526410383522),(1914,1080956828496298056),(1916,92366762082357),(1917,139103590686921),(1918,1153027619761283231),(1920,116011228913830),(1921,9335065931073785004166),(1922,77380587593335931865112749),(1923,77380144848956864553672879),(1924,6752319066880680689716),(1925,633901773896676373164203933905),(1926,7084410015749225414812),(1927,74357498236005668105797767),(1928,9445881522746383933623),(1929,77078356151939224357576866),(1930,77380144830941916288123055),(1931,810740297809461288),(1932,8523233532201361793186),(1933,1157564208629399648),(1934,8117414157133615865989),(1935,127008962584740),(1936,860289795288826018),(1937,1044962122512277637),(1938,1099008615971963085),(1939,1026935627428962436),(1940,1139534415414280396),(1941,53332152868917),(1942,125908712800453),(1943,1008928926440464542),(1944,125356405956695),(1945,1139532215585505332),(1946,7084401003601631346843),(1947,628950012817089516899169656896),(1948,15302295608),(1949,626471412655424642681423544480),(1950,42208120910081845056404627247254151221),(1951,139104395993248),(1952,5152358506811170618380420312129589),(1954,8523265057398753345686),(1957,633901773896676373164203925708),(1958,42540468506036442949183450916272398494),(1959,16980336836),(1960,1098986073970106534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2492256c6ff0751 0x27a426b8f4f0766 0x269c77586010e8a 0x254436985811216) (w 0x22fc187829a8dff 0x3b8433d869b1492 0x2492485cf1111b2 0x19e448584d7054a)) (q (w 0x21ec76e86ff1dc2 0x1d1237fc8ef12a2 0x16044d386011b4a 0x2462485c9510d36) (w 0x27a64a888ef1e22 0x38ba4c3c155130d 0x109400580150746 0x3c42968c351e5a))) (q (q (w 0x2b6e71886010a1a 0x28d450186151e69 0x1a6c2868a0b092e 0x2ba60aa8754946b) (w 0x280c7864af18a1a 0x52c2248bef133a 0x2c0e29b87550ad2 0x18a40d583e10b79)) (q (w 0x261c56d8f0a87c3 0x18a6363850d0d36 0x3bca2b4c46d0ad1 0xc242ee49878b86) (w 0x1504479430990f6 0x2c2e318864e95b7 0x1a6c3648c1d1e9d 0x2e1e21283a29633)))) (q (q (q (w 0x3b1a5c6c1551a2d 0xfc46474ba38a6e 0x2f2e0aa8bca97a3 0x1cb25f2ceeb15b9) (w 0x13542b3472d80da 0x2fae0a88d168acf 0x43c529815f10b1 0x229a087c633095e)) (q (w 0x12646c3415f8ace 0x362a06bc4a701ae 0x276443480e31d26 0x2fb66a082810c66) (w 0x442396c6330e59 0x38c2838e9318f2 0x3504363863317da 0x38e140872d10d2))) (q (q (w 0xe7a06bcda701ad 0x35c25280b90166 0x369c08d40d79b4e 0x1cdc2cf8a8c8223) (w 0x1ae22cfc3350162 0x23c44ef88c1051e 0x3862147c8a7114a 0x146c06b4737825a)) (q (w 0x6643d0873681af 0xa3e0fb828e8e6f 0x1354546cdb51289 0x20c445f4bed851e) (w 0x228c5f68eeb05aa 0x1aca5f6c28f09aa 0x30fe4778c1d8b76 0x13544a2868f17da))))) (q (q (q (q (w 0xc3c78b428f851e 0x327c19d88ce9883 0x1cb40718a0110d2 0x38e14084d50d36) (w 0x3314676818103f9 0xc3c4728c651dd2 0x38c47e8893021e 0x38e26a85f50502)) (q (w 0xc3c43086e51b2d 0xefc54387e8821f 0xc3c2558c1b10c2 0x1b96144869b0626) (w 0xfc433385d91229 0x1b9443488b51622 0x289454286750cfe 0xfc614485f50136))) (q (q (w 0x22ec626804b07ed 0x2fac23781210ffa 0x21840c38d971a2e 0x43c18784591836) (w 0xa2477584d50bea 0x61e07188cc821f 0xe342aa832513b9 0x218468b8d0f0242)) (q (w 0x148c14d82891836 0x280434086bb030e 0x1a6c087876d18ca 0x141c27a84d50bea) (w 0x43e77583f10a2e 0x27ca0c3c2a511d5 0x2621fbc4d51aaa 0x2004421808b04a6)))) (q (q (q (w 0xfdc0908131024e 0x1ab44798187078e 0x177c55f807d0cf2 0x1bd42918e6314f2) (w 0x38c13985d9122a 0x22d458885e1193e 0x141c28b810f10d2 0xb541f884f50a36)) (q (w 0x1b4c0898eeb0512 0x1f60fd828f0d36 0x1f414788e70c39 0x38e56e88be8133) (w 0x1ae2087c25303f9 0x16ec07143f18ace 0x159a30ec8ef0bc3 0xa3c333c6b91be6))) (q (q (w 0x1f404c88ef0b76 0x236406282c880fb 0x1c2a04cc3250656 0xc4c602833d0c56) (w 0x19d645388f0818b 0x135435dc2890d71 0x1cb6453895c8dcb 0x1ac416a868f04d5)) (q (w 0x1b4c798826b8d72 0x135433a86e509aa 0x22623f4c4d503ee 0x239e26a82891882) (w 0x277635488df1dc1 0x2f9a102c2051d7d 0x365c15f8f4f077e 0x3b744638f11046a)))))) (q (q (q (q (q (w 0xc3c6f681fd1836 0x269c3008c370606 0x22d45f888ce93e7 0x27ce4f98a2590d2) (w 0x27cc4b3c96711f9 0x1b4c0898eeb05aa 0x365a4f9c7e911ce 0x3161878861018a)) (q (w 0x306c6cb8451118d 0x2894189830f018a 0x44c77582d512ce 0x239c4f985070a2e) (w 0xe9447b40c58da6 0x440058f2d002a 0x277a463c5170a0e 0x26fc4b049df89aa))) (q (q (w 0x2f0c52388e10a4a 0x34a40368f1110aa 0x1354257888b11f2 0x2804300807d0dca) (w 0x1b1c37685070fd2 0x1b64ef80c50d36 0x7d4354846b1915 0x8f41348e8f15f6)) (q (w 0xe3c1c68151027e 0x44c16a8ded1dba 0x180c2f484d5095e 0x1bb428384f51402) (w 0x1b94036869b0d8e 0x1b603e87e9018a 0x2774134cb110d71 0x180c26a806d193e)))) (q (q (q (w 0x1bb42838a010c02 0x314372869b0d8e 0x37b476e406d8fd2 0x1b9408982d5071e) (w 0x1b409087e9018a 0x19ec6dd8e5a937f 0x210c7498c29023a 0x21a445a8823024e)) (q (w 0x277c0368121137e 0x1bb430186010a36 0x1f434d86c71402 0x259a036c0c50fd2) (w 0x1b4c4ef811305aa 0x1032036c06d0dca 0x5441c840c580ca 0x6a4480411d849e))) (q (q (w 0x28444c689ad0926 0x1eac23582450f42 0x3a54602811d0ffa 0x3bac60d88c910c2) (w 0x239c29184d50226 0x1ff2127c30f0626 0x3a540988c05023a 0x3bac60d820510c2)) (q (w 0xc4c187824f0226 0x47603e806d11ce 0x19e44798267030d 0x2afc48a8ea71d42) (w 0x3bac58888b50bb2 0x21a437a869b0226 0x198c32f85ec830f 0x176448a80d8849f))))) (q (q (q (q (w 0x44c7758b11116a 0x47447c81870242 0x1b43f4807d11ce 0x61e6f5829a823b) (w 0x17b64648cc111c1 0xc943bf8e8511a5 0x26b425c86fb015e 0x196446187a1131a)) (q (w 0xe7413385590caa 0x99e29184d508ca 0x15e42e085e90b29 0x28443e684930c76) (w 0x1eac23582450f4e 0xecc20181510ffa 0x306c43082671176 0x17b429184d50d36))) (q (q (w 0x914696426785aa 0x1bac44685e908d6 0xd44340827509ea 0x1a6c1338cc10536) (w 0xa2416a85ed0a46 0x1fa403e81131dd6 0x75a036c11d00da 0x82c5cb88870a36)) (q (w 0x42105c1210d36 0x348c430424587c2 0x82c1508c1a84cf 0xa2434d82670242) (w 0x47403681131dd6 0x2c445ce88b480db 0x1b444c81131dd6 0x1b60fd869b023a)))) (q (q (q (w 0x47655f862b1d0d 0x22fa0fdc6ad0b65 0x30fc105c30f17ca 0xa8603689450d1e) (w 0x213446c80b11c81 0x3b845808d1d064a 0x30bc2c086790c56 0x2afc2b383b3192e)) (q (w 0x264445f86b90632 0xddc35987710d22 0xd4636382f110f6 0x16ec201cc9707e1) (w 0x197e03682a10dfe 0x21342a4811d0bc1 0x146c2c0882d024a 0x16ec12183510cbe))) (q (q (w 0x21ec4a882a10dfe 0x1f4036894d1146 0xa8677586b2823b 0x2a32105c06d0415) (w 0x82c30e43518b76 0x100c1a8454980da 0x1b410588ef0b76 0xd461a888ee8807)) (q (w 0x213430ec0bb01b1 0xddc46c832f0242 0x266a1b7c78906de 0x6fc4a3818f0132) (w 0x16540b681850b82 0x19e4343868311ee 0xecc59d8c2f109a 0x1ae435985670caa))))))) (q (q (q (q (q (q (w 0x1dc43ba89ad0ea2 0x1b9c1a8854906de 0x23bc2dd82430806 0x1a6c178811d0416) (w 0x1f4036894d1146 0x4760368a8c8133 0x1a1c3758593185d 0x1a6c14d82970d02)) (q (w 0x26408e8add117e 0x2ec753409980da 0x22fc41888ee823b 0x26477582db05aa) (w 0x1852036c06d1146 0x5244448dfd0cfe 0x50a04cc3150a36 0xf2c4e3414383de))) (q (q (w 0x2bc15f41bf8c1e 0x260c25e8cc7064a 0x30541e3818f0322 0x148c4d6898d014a) (w 0x37cc475420b999a 0xd040a188d2862b 0xd464c18c148287 0x2b1a1b7cdb111e1)) (q (w 0x169c12980970466 0x1240de88010cae 0xfd475a86b108b2 0xe9c014878307e6) (w 0x23cc25583c70416 0x24545e98ea10cf2 0x13541b783150bb2 0x1b8c53c8a57199a)))) (q (q (q (w 0x9cc34d829b157e 0xa2416a8633198e 0x1c7c45a88690da6 0x3bac2dd855100da) (w 0x330446e40298226 0x31b41ce40979186 0x5440328f08837b 0x1eac27a87fd1b4e)) (q (w 0x1c54613420b8aaa 0x148c2928bdb12ce 0x1672119c6d30a3e 0x6b445c83bf0306) (w 0x234c15f8b1b0c06 0x1bec05783250efe 0x1e844c689ad0972 0xe742ac86550cb2))) (q (q (w 0xb5411984d50d36 0x11942a8806d0b76 0x15e40148eeb1192 0x44c1448c1b0d5a) (w 0xd2c189814284a7 0x49c3fe883f0176 0x1ff20a1c8610262 0x2f9c41f806f0256)) (q (w 0x1a045d3406f8176 0x180c0398dfd00d2 0x1bc06a80211e8a 0x81440f851b0216) (w 0x1ab412981210286 0x13541f6824f012e 0xa44648c1b0466 0x22d438a896710c2))))) (q (q (q (q (w 0x3bac2dd855100da 0x1b4c089828905aa 0x15e42e081fa8043 0x12dc04b860b0786) (w 0x195432c8b450dee 0x1e844c689ad0d62 0x200c5bf88b880df 0x3264037820b0242)) (q (w 0x1c544b380211176 0x1b4c60d88b51192 0x8cc3f4802909aa 0x3bac2dd828905aa) (w 0x862a8806d0226 0x1e844c689ad01c9 0xe742ac86550cb2 0x2102037c46509aa))) (q (q (w 0x4c40938c8b13fa 0x25c43581ab00de 0x93c0c0818503fa 0x284c342827504ee) (w 0x33040b1894b052e 0x1c542f6830f0536 0x8cc01484d50da6 0x3bac2dd828905aa)) (q (w 0x1a6c54b855100da 0x2f82037c1130272 0x9cc2ec8a79122a 0x1ce54b8b110e52) (w 0x1bc34382a511a9 0x1cc187829b1982 0x1fa4014869b0042 0x44c2dd828905aa)))) (q (q (q (w 0x21ca010c55100da 0x31a2014c167153a 0x19c2e88da7033a 0x20fc41d884917a2) (w 0x1ce34d80d680df 0x235204bc4df1175 0x1ce432882100e6 0x2ec44d8e0b100d)) (q (w 0x2fc06d407380e6 0x24bc4648da718d2 0x35e44588e11dea 0x3962528a8701b5) (w 0x205c0a1c0bb1c15 0x382a0b1c8210fea 0x1c7c01a40938126 0x2240458630806b))) (q (q (w 0x193409e80630eca 0x78c0cf8c048113 0x1b5c461408b9cfa 0x379445a419d9166) (w 0x7ee39788e48357 0xecc03385cf0819 0x2c46aa84b88417 0x1c7c0b0423389aa)) (q (w 0x23c41f88611192 0x1a3c04788f084a7 0xc56358831398da 0x8426a855105a6) (w 0x154418a434b8226 0x185a1b7c02109aa 0x1efc3f882231676 0x254c4bb87990f36)))))) (q (q (q (q (q (w 0x86c3988cab0f8a 0x2a5c75d89550ff2 0x195c32c8c6d0d1e 0x8434d86b10caa) (w 0x1194520836f004e 0x13542ac846708b6 0x1a3c09c882e8437 0x86c27b86b118da)) (q (w 0x256210dc4d50aaa 0x236a1e5c4d5114e 0x1a3c406884f0286 0x119c1e5821b0d62) (w 0x8426a855908ca 0x3a5c4a941438696 0x12e460a88db015e 0x1ac432c8c6d0d1e))) (q (q (w 0xd2c0a187a1131a 0x1ff20a1c02109aa 0x146c09c883f0126 0x4cc09a82d702c6) (w 0xd2c1b7812d0127 0x50e08980210286 0x22d44c68e8b0069 0x17342fa831b0466)) (q (w 0xb4c167802109aa 0x276c2ac41638226 0x13541ce84650cb2 0x23e404788c88437) (w 0x154405881630436 0xb4c16781430042 0x94c45a41638226 0x1562119c6330636)))) (q (q (q (w 0x233432a86591032 0x94c51c839d08ca 0x8426a8551011e 0x261c47e43cb859e) (w 0x1e840528d8511e6 0x195432c85590556 0x86c58681eb03ea 0x5ec75d839d08ca)) (q (w 0xf2c43488b511f2 0xb3c16981630466 0x44c01084d50aa2 0x1a446cb41638286) (w 0xea428385170d62 0x98401a864b0892 0xd62fa85cd0e3e 0xc6c01a8d811169))) (q (q (w 0xd60a1802109aa 0xaae26a8d811191 0x22cc3d08107131d 0x119432c86910ab2) (w 0x154404782ab073a 0x50c1f6802109aa 0x1a440d542ab82c6 0xd415588cf073a)) (q (w 0xd60b181430042 0x6ae4c689ad06a1 0x195432c87970df5 0x13d449e832f0d62) (w 0xc6c625810707ee 0xfb426a86d30c66 0x2322155c2d70afa 0x312a1a8c8e11bca))))) (q (q (q (q (w 0x2372083c2d7020e 0x2c340f581f5130e 0x41c0bd8ebb10da 0x12dc1e181fb14e2) (w 0x23a43d0898d182a 0x195432c8559015e 0xd441ce84650436 0x135401a82d70556)) (q (w 0x50c1f681130042 0x63c76d41fb82c6 0x222052c0a50356 0x116423387fd04c6) (w 0x24f405287a10ab2 0x1b5c1fb84f51a8a 0x312c41f8107033a 0x17342fa831b0276))) (q (q (w 0x135425786d30c66 0x22616b857d07da 0x19ec2e1819f0b71 0x21b414e8b0d11ba) (w 0x41c0bd8a971d76 0x263460a84b70786 0x119432c85590f42 0xb5c0448351073a)) (q (w 0x1a6c0b181fb006a 0xfb4089802109aa 0x107403a40358286 0xba445c80f9007a) (w 0x1c7c06a838b0146 0x42478e806304be 0x207c3fe851b1542 0x8146e18267116a)))) (q (q (q (w 0x1a6c08681270256 0x23e203ac1210aa2 0x97c045408984a6 0x207a045c5c300c6) (w 0x1ff4098820500f2 0x170c7918ead0116 0x233412788c30af2 0x20fc45a88611472)) (q (w 0xfb403a82330112 0x23dc72f40798aa2 0x363434387d3077e 0x370c421829d161a) (w 0x1e4047817b1b82 0x1a6c16782d300ea 0xfb401084d50aa2 0x360403a40898242))) (q (q (w 0xfb401084d5025a 0x233a03ac143006a 0x1e4047817b10da 0x8426a855119ca) (w 0x44c0a180350112 0xd404480750126 0xd608980210286 0x19c6d38e5b01b5)) (q (w 0x23aa03ac8eb1086 0x289a03cc8bb011e 0x82c20484590786 0x1e41d980670b9e) (w 0xb4c35886590626 0x8426a8551059e 0x3182044c0350226 0x13d4057840f1b4e)))))))) (q (q (q (q (q (q (q (w 0x22e1fb8b151b2e 0x299c1e184451166 0x11647a7840915de 0x82c1d98c990b9e) (w 0x154403c806706de 0x22401a802109aa 0x37e2049c4d51b02 0x1a3c25c8927015e)) (q (w 0x2964c686b10cb2 0x3560338da701c9 0x1a3c43f892711b6 0xd401084d50d62) (w 0x2943d040f98112 0x135407c84f51c92 0x2352052c0350042 0x312a07cc8bb1bca))) (q (q (w 0x299c1e184450116 0x11647a7840915de 0x82c1d98c990b9e 0xb5c05280f900ce) (w 0x8426a80890126 0x1e2044c0350226 0x154416782d3164e 0x484593408b8242)) (q (w 0x4d403988488127 0x1ce090812d0266 0x24c0398d8100f1 0x44c01a80890116) (w 0xd601084d50aa2 0x1ce0478a391199 0x22641f883b1d75 0xe7c1f28e5b008d)))) (q (q (q (w 0x2b046e48b01077e 0xa746288ebb0cf6 0x210c0bd8dc10d8e 0x1a6c45a886911fa) (w 0xd2c79580731b5e 0x13542a884af0546 0x1494291851f0042 0x210a023c3ed006a)) (q (w 0x582045c84112d6 0xdba049c7151bda 0x20ec65140a59c52 0x22ca07cc841107e) (w 0x27c63c88651d76 0x322204fc71101f2 0x210441f808904e6 0x309445388da8113))) (q (q (w 0x29404484d51e62 0xd428f8525008e 0x148c26a872d0042 0x295404440a5806a) (w 0x147c01084d50116 0x3e602380350a4a 0x1c4404f8a55160d 0x3a7c435409f89aa)) (q (w 0x2b0438783bf045e 0xa7462883570cf6 0x22cc0bd8dc11d76 0x41e363869b10ca) (w 0x68c58d82790471 0x35ac33b82c314b2 0xd5435480bb1236 0x24c04f8ce5020e))))) (q (q (q (q (w 0x8434d86c701f2 0x11c01a85250a3e 0x3794466409f814a 0x27c4728d570d22) (w 0x148c0108047014a 0x1c540b04047806a 0x2963418ac8813f 0x1cc45a8cf10629)) (q (w 0x13542a88f2b00f2 0x149429180210372 0x13546d78047006a 0x19c05d80da80e7) (w 0x24c47588cf00f3 0x11c0398a550116 0x8401a851f0a4a 0x1a1c3dc408b89aa))) (q (q (w 0x2ec1da88b3185e 0x25c03380db087e 0x147c010808b0112 0x1cc02380350a4a) (w 0x24cc03c88e48113 0x11c039808914a6 0x8425780350a46 0xd62e78ab48043)) (q (w 0x167a023c4f51b95 0x230c4288965059e 0x3b0c204407391ba 0x3c8c0338c990766) (w 0x103a03ccf1f02ca 0x11141f58011014a 0x19c1058f4f0812 0x3c52044c3b30d36)))) (q (q (q (w 0xe8a045cbd1049a 0x83478640938016 0x146c18e833b118e 0x1c446a2808d1402) (w 0x4ec2fa869b0d52 0xce4777408d8c66 0x1d7c79c40979de2 0x23c443a88ea814b)) (q (w 0x25a403e875f0a82 0x16ec79c40f98042 0x4262dd83f0820f 0x135c0a1cdb5124d) (w 0x3e42dd81f702c3 0x25a4052807c81f3 0x39742a741638042 0x276412881450d92))) (q (q (w 0x36d4478419d946e 0x58c5e8819d0357 0x14343af8a1f1b42 0x84257896900fa) (w 0x84546407d81f2 0x153a0cec5bb02c7 0x243424b8ad107aa 0x120450181411222)) (q (w 0x1c742868da1143e 0x3e403e8107033a 0x1d7c6da407d895e 0x1f443d887f01f3) (w 0x6744b4407d8042 0x6aa0cec02100da 0x6ae0ce875f0a82 0x1c743af8a09055d)))))) (q (q (q (q (q (w 0x36d446d41fb86ca 0x8ec0c781fb040b 0x18f4321854f08a6 0x243424b835d05e2) (w 0x280c0a084f10e76 0x147c090875f095e 0x143438e8bd106ca 0x41c2868da1143e)) (q (w 0x1c7403e85d70356 0x36d443f407d833a 0x6743af807d020f 0x236416a866680fb) (w 0x67603e80211146 0x1ae46d184d71175 0x17d46b6867f121e 0x23520d5c50d0d36))) (q (q (w 0x243c3af81ab1cee 0x1a6c2fa8d6d0cfe 0x280c0ce850d00fa 0x6742868d6d0cfe) (w 0x1f634d807d0bea 0x8403685e112d1 0x1b40848968833b 0x29e439341098042)) (q (w 0x9cc34d8e3501c2 0x1b40ce81090357 0x17d439d410980fa 0x67638e850d014a) (w 0x4220fdc75f0d71 0x164c39d419d833a 0x143471a877706da 0x1f40ce82730e3a)))) (q (q (q (w 0x28ec59d407d8212 0x244c45f4109910a 0x67601085671146 0x9ac2be8c751b99) (w 0x1b4c477819d061e 0x7dc01085671146 0x1d7c73b419d8ace 0x86c56e88ba8437)) (q (w 0x28d464f422f8ebe 0x282c61b86011606 0x8ce286869b1c62 0x1ca11cce7711d5) (w 0x122c713850302ae 0x15b42b9851f1832 0x220c286815515d2 0x24a2039c92909ae))) (q (q (w 0x8bc0ce423b9cee 0x94e33f8a02845f 0x8bc0ce850d019a 0x8e60ce875f0472) (w 0x9ae0ce807d1875 0x4840a08afd1091 0x3cb458187551266 0x1ddc24b82f10632)) (q (w 0xd942868a0309e2 0x86c44f892f0486 0x67403e826b045e 0x86c0ce426b8472) (w 0x50e0ce875f0286 0x29ac4d68ec90b45 0xaae32b86550c1a 0xbc41bb81211331))))) (q (q (q (q (w 0x1f245ea85e90de2 0xefc3cf82ab0ee2 0x280c3bb867f0932 0x1a6c35986911176) (w 0x24cc35c82430a1a 0x50c10d889f125e 0x1d7c03e826b0e26 0x1d7c11d8239033a)) (q (w 0x1c4c221421b833a 0x36d445242398a1a 0x228c2868c970512 0x236211dc21b0042) (w 0x3bac16a88bf0356 0x8ec0368a8d0357 0x38a135c0210436 0x1b8c010869b030e))) (q (q (w 0x6ac13583b3192e 0x84036823b0436 0xb7a0d5c0f901c7 0x34841d68ad107aa) (w 0x280c6348777092e 0x21fc6d38add1182 0x38c3af850d0356 0x3bec03e85d50436)) (q (w 0x10da03ec21b01c6 0x23bc0478969044e 0x159c35840e38042 0x840af89448357) (w 0xb3c07288d882bf 0x1a3c43d8da70d66 0x23bc04788bf128a 0x352a10dc0670042)))) (q (q (q (w 0x1a1c33c8c0506f6 0x10e4108802c844f 0x19fc11386eb0c0a 0x2d444e83b50952) (w 0x26434d80db017e 0x21ec402815100ce 0x22fc54682cf11b2 0x89e0108517011e)) (q (w 0x8ee47789d3164d 0x2843ac83cd0005 0xccc19b84bf03fe 0x20e475481fd0f86) (w 0xbbc0c7819b17ba 0x19e4343848f0582 0x227400c83b50952 0x2bc05f80b50702))) (q (q (w 0x252466480db01be 0x19c04788bf10f6 0xb3c46c85290c1a 0x1b8c36f823b0d66) (w 0x57c10d82271382 0x38c4a68099105a 0x23bc347808f117e 0x1f4010869b128a)) (q (w 0x1adc18f4003804e 0x21a40108969069e 0x2b642098a288133 0x150401089690132) (w 0x11344868a8a8133 0x21a404c8da11892 0x1a6c25785411e7e 0x26601089690a1a))))))) (q (q (q (q (q (q (w 0x30ea050c00300fa 0x3894475415f8e42 0xc050815f11e2 0x89e23186348437) (w 0x233a11dcc3d0bc9 0x19c6da82cf01ca 0x23c4434850d1b4e 0x5b426d426b82be)) (q (w 0xe9c4678e35066a 0x129429480e50d0e 0x9ac45a80751406 0x1a3c2bb88fd0c1a) (w 0x21a447c88f10472 0xfb40338da702be 0xc286807d0436 0x2e5446a40038142))) (q (q (w 0x2860108dee80eb 0x86e0108db71289 0x1602135c68f188d 0x39405f80b50836) (w 0xaae43d8b2501b6 0x2364155826b117d 0x2842b380670436 0xc03e8021128a)) (q (w 0x86e0a08b268143 0xaae38e8aa5063d 0xabe38e8aa510cd 0xc7a16fcdaf0005) (w 0xca4552883b10ce 0xbbe38e83650656 0x3c155c2af0555 0x2a945228c4907d6)))) (q (q (q (w 0x1c7426b807d095e 0x1acc76087f2855f 0x2c450387710212 0xabc56e806f0a52) (w 0x3cfc090814105de 0xd9403e869b0e3a 0x1be26b82d30a1a 0xb4c084cdb512b9)) (q (w 0xbbe1698adc855f 0x2034178852917b1 0x5040a9829b109e 0x280c59386870242) (w 0x36dc49388c112b2 0x8e4157832b05de 0xc03e869b00de 0xb7c26b80a10a1a))) (q (q (w 0x350435482b080df 0xaac43288930d8e 0xabe38e869b154a 0xac66d083611891) (w 0x2c9433c839918d1 0x236c16fca0304e6 0x1ac43478c6d10fe 0x22ea177c50d00fa)) (q (w 0x1a3c35982d705be 0x1434493887311aa 0xac41ea8a8a85bf 0x143434d8da11892) (w 0x135c16f8f3f0e3a 0xc03e84af05de 0xd9403e82af0dea 0xabe03780a10006))))) (q (q (q (q (w 0x280c76286791d4d 0x224c286869b119a 0x8e44728d910563 0x1bc050800300fa) (w 0x86c46a42df855e 0x2d84424421b9082 0xd6c41d891085df 0xcbc10d811905de)) (q (w 0xc4e45384d7064a 0x1a1c1d38c7d1c69 0x312c61d8a0301c2 0x29ba18ac68f0a1a) (w 0x22ec5018b251daa 0x2d240a9823a8633 0x19c5f382bf1136 0x8ec54b80e48477))) (q (q (w 0xc5418c80671b4e 0x20e43f5818f0f62 0x1acc16b80d71d32 0xd9434d810d0a52) (w 0x15dc34786f50a1a 0x20ec07240d789ae 0xbbc0338da706b6 0x135c18980d70436)) (q (w 0x249a06bc50d114e 0x213a06ac87f01aa 0x135c127852916c2 0x35c4ac88db01aa) (w 0x1bc15782df0a1a 0xe050800300fa 0x1be237847b0015 0x245c1d489a113a1)))) (q (q (q (w 0x17342be86d30a1a 0x286319813b0bea 0x25442ee89a1196d 0x173434d80a111de) (w 0x18cc09d8f1b0bea 0x20b439c88d88143 0x254418485dd011a 0x3c6c2fa8281095e)) (q (w 0x3aca046c0a106ca 0x18cc09d850d095a 0x187c7828f0c81ab 0xc242ee808d1402) (w 0x2841b280d512a2 0x1a6c2e685f51e36 0x82c2b3408d8502 0x254448589e917de))) (q (q (w 0x18a2050c0211382 0x4ee11980d795e2 0x224c79d8e6b0721 0x143409d88fd02aa) (w 0x2704046869b0142 0x3b744a840a18042 0x1ba210dc87b11de 0x2c647a78d490b26)) (q (w 0x3cec2a78c050d92 0x3a740aa8ae901e2 0x143409d88fd1126 0x12bc4e080a10436) (w 0x236010808d0d36 0x1dda044c5cf0111 0x1c4c5818a351e5a 0x180c286869b1416)))))) (q (q (q (q (q (w 0x2240d540a19c62 0x1a44001807d095e 0x1c840aa88048357 0x135c47588d510e6) (w 0xc25780890d62 0x6ac3488da300fa 0x35638e80d48357 0x6ae3488c470355)) (q (w 0x159c4778daf1abd 0x15f445f8089011e 0x8403e80030356 0x4ec62c421b895e) (w 0x4ee06a80211382 0xa9c15484bb0b4d 0x1ac435c86570cb2 0x3a447c4233878e))) (q (q (w 0x88a11dc88b1192 0x195c37c82a7968e 0x183411986b10caa 0x86c09d80d50476) (w 0x8ce03e80030356 0x22ec43980e911d5 0x225c08288b48553 0x8cc28f8f3701e2)) (q (w 0x8ec15484d7049e 0x6ac0dc813b0dea 0x22410d80d50a1a 0x3c6257807d0006) (w 0x2334701817b15f1 0x2be450141058d36 0x36ba09dc8bb02f6 0x195c358423389ae)))) (q (q (q (w 0x183426b8a6b0446 0x20741b48d268447 0x88c3e48d9d0d72 0x93c294851f0c1a) (w 0xa9c4cd422389ae 0x88c35886550cae 0x135c11983510c1a 0xd9405081050276)) (q (w 0x6ac34d808901e2 0x86c06a850d095e 0x22fa001c07d0006 0x22403940f194aa) (w 0x57c73d872101d2 0x1f425788f315b6 0xc4418021128e 0xc712895280e7))) (q (q (w 0x39462a88dc81d3 0x3a449480671b4e 0x220c03e89530d1e 0x8400189470a1a) (w 0x295403940e980e6 0x3a4044892909ae 0x1ce00184af00fa 0x280c044c6871c69)) (q (w 0x3a403988c302f6 0xc4a3850d00fa 0x2fb447740038042 0x311446c40738042) (w 0x270404f8f4d00fb 0x1a3c43d84af12a2 0x23c45f80e3128a 0x27e010807311de))))) (q (q (q (q (w 0x1b2c18183391611 0x1aca074c1a31de2 0x19c66480e91e7a 0x1bd472685670b92) (w 0x38c04788bf013e 0x1a3c001869b095e 0x1cc01088ef128a 0x9c45b28e9680e7)) (q (w 0xb5c46c88bf18ba 0x1cc147816305a6 0x1aca039c0030042 0x294039409f8ebe) (w 0x172462b8e1e814b 0x3a0c35940e380ce 0x23ac6d380e301d3 0x22d411c8f4109ae))) (q (q (w 0x12bc04c815f10d2 0xc636850d0042 0x1092082c0a500e6 0x2e8c6a082ab1a12) (w 0xc37a82390e26 0x39c155413b80e6 0x1cc00186f50472 0x4146368c5482bf)) (q (w 0x135c62388ba82c7 0x31b4010813b01ee 0x4141b280a50006 0x31242268a8a8357) (w 0x1a6c38e8f3f1b42 0x1724440421b8a1a 0x38a111c6830cf2 0x22ca071c5c91db2)))) (q (q (q (w 0x57c10d80e301d2 0x58c0d585c91b4e 0x31b4052810506ca 0x1cc2868003095e) (w 0x36f44968d98814b 0x143438e8f3f1b42 0xa7a074c777075a 0x2afa082c6f118fe)) (q (w 0x41c0afc911048a 0x50c1d680e9020a 0x19fc3438683092e 0x12bc50187770cf2) (w 0x29428680030d36 0x12aa074c0730ebe 0x84433f8605005e 0xc3c66580cd0dde))) (q (q (w 0xbe286869b0e42 0xeb4434815f0209 0x19fc3438683092e 0x380c3bb802f0cf2) (w 0x19d2066c50d0d36 0x264017810589ae 0x29414080730552 0x275c434402f81d2)) (q (w 0x1c74240808a8133 0xbc04c80cd0b92 0x1cc28680030d36 0x2b62017c0e9014a) (w 0x143434d8d6d0bf6 0x294039850d04a6 0x36dc472408b81d2 0x1cc09d82b112ba))))))))) (q (q (q (q (q (q (q (q (w 0xd9407480a50502 0x36bc0174099805e 0x33601782d302c2 0x91c234860b14ed) (w 0x1ffc2de832f0a52 0x235447080431082 0xe6406d814102a6 0x10540cf80511332)) (q (w 0x19e434386830776 0x341c3bb8a971d76 0x143434d8a0315b2 0x3a405280730006) (w 0x33404c808b005e 0x88c54b8910805f 0x3a4017869b1c06 0xbe0398003014a))) (q (q (w 0x1ce3788593053d 0x22fc07b86f50119 0xbc00188ef1ba6 0x3c2045c02110f6) (w 0x14444e408d8042 0x22c0468dc115de 0x159c0ce85c31e46 0x22e001802f0042)) (q (w 0xefc2ce408d83f6 0x8405080f68133 0x2afa050c02f0006 0x262052c39f07c2) (w 0x2940394099830a 0x125c3bb8f2d077e 0x19e433f86870932 0x135c439822f1406)))) (q (q (q (w 0xbc2bc869b011a 0x1ce045850d0006 0x3dc050871501ad 0x1cc06a80030042) (w 0x3c3a010c08b005e 0x125c1d18f2d034a 0x380c3bb86790932 0x2362e18f230af2)) (q (w 0x22c01084d710e6 0x860398003005e 0x8434d8a970119 0xc017808b00e6) (w 0x325c370806c8043 0x1a6c1d985951df6 0xc2e080790af2 0x27da001c021005e))) (q (q (w 0x2b840fe40218186 0x1b343678ce70b66 0x18645e380950cfa 0x131a017c3430e32) (w 0x12746b8406d892a 0x1e630d8c0e80e7 0x131a045c5d1013d 0x34cc1cf408d8ce2)) (q (w 0x29617e87dc8143 0x6ba066c7231565 0x3562da85b3008a 0xfa206bc2311715) (w 0xc47640e99c2e 0x5a40b5868881e3 0x41e3358e3881ef 0x371a09dc3d1098d))))) (q (q (q (q (w 0x36d449b41438ebe 0x586227864e82bf 0x4ea0b1c23f0c6d 0x34cc1d1413b8a62) (w 0xf4409d8d391a62 0x67629886af08da 0x15e42de81671e31 0x6962988d5c833f)) (q (w 0x32a20d5c7d710ed 0x1d5478141af8d5e 0x1c844018b770a1a 0x153a0fdc1551a12) (w 0x301477e81c10186 0x1d542b9848b0a22 0x28fc68487210ada 0x55c5c681fb02aa))) (q (q (w 0x55c00181aa82af 0x1a0c2de41578a1a 0x1fea0d5c6ab098e 0x4400a8425073e) (w 0x122a0fdc47f08ea 0x14ac0fd8f3f1832 0x1434704856d0eaa 0x2320fdc1550e42)) (q (w 0x3424794408d8cd6 0x1c840fd8b77034a 0x195436e41a582aa 0xf7471b41fb8db6) (w 0x3241cf421b8c4a 0x30c6fc4223819e 0x23ac1ce88ee845f 0x8ee1ce88ba8463)))) (q (q (q (w 0x8fe06181d901b5 0xb1413c8a4d0852 0x91606182bf0d5e 0xe8411f805d0735) (w 0x9ec3eb844d07d2 0xb1413c82bf149a 0x91411780c30d5e 0x1ef40dd8582847f)) (q (w 0x28843f587ed0f62 0x1a4c2bb89570c1a 0x138c28e41bb8bd6 0x91635184a50952) (w 0x1164558045018d 0x3cb4127c50b0945 0x19cc3438e0c84a7 0x9ec06480aa851f))) (q (q (w 0x1a1c26342a7893a 0xecc3cf42a98cf6 0x1ae434784d90f22 0x264440742ab8d66) (w 0xbc414d42af8ee2 0xb7e67f87708563 0xe44177c2791a1d 0x5140664303838a)) (q (w 0x10a402e8b40819b 0x51613881a303c2 0xf5c0b3816b0b71 0x365a184c8770d56) (w 0x282189c5430a7a 0x1aac54d84050832 0xc45e40a187ae 0x123c27a8d74862b)))))) (q (q (q (q (q (w 0xc6e1308ed68633 0x7a61e7877b03d1 0x1664445860d10dd 0x2400981ed0052) (w 0xc761f681f9001e 0xc7e0b581671759 0x1a34348895f10c1 0x1a62199c1f302ca)) (q (w 0x1a6c07b43378bea 0x1f5c43540f7892a 0xd2e36380f68677 0x2400982d30675) (w 0xd3e359833b801e 0x5ac0b3800f0e19 0xd5671a886086a3 0xd5e0b2816905ae))) (q (q (w 0x223a1aec3d7063d 0x7ea1b6c0031c02 0x38021b7c4a509ea 0xd5c1b6439b8b76) (w 0x24009800f0fa6 0x5ac0b28e6886af 0xea65ca879e86db 0x30c6f08b9b0999)) (q (w 0xdba1e3c4950d5e 0x21aa1b7c3a70afe 0xd3c3e943cb9b46 0x3c0098009104e) (w 0x1a9c1a5434f8d22 0x143428783208697 0x30bc14f82ab10f6 0xd3c43086a3151e)))) (q (q (q (w 0x5940b481ed092a 0x1f4c413833b03f2 0xd5c00780090026 0x14f42a184248557) (w 0x5942e58ab48677 0x11b4212434f82d6 0x15b42b885010a16 0xf362858b7486af)) (q (w 0xd5c29b852d084a 0x8f453e43578e36 0xc74445879103b6 0x3bac014803500ce) (w 0x5944e783251c02 0x37b4449816b02ce 0x1f5c43b8003111e 0x4c007886b0556))) (q (q (w 0x39fa01ac3ed0012 0x6ec510885d047a 0x6ee0b381650bd6 0x14a441d843f182d) (w 0x2f94014888b0376 0x21dc1f68003111e 0x4c004886b0fae 0xaac6f68893001e)) (q (w 0x2fd40ae859c8377 0x6ec43f834f0766 0x7b401a866b0cf2 0x21dc001816b02ca) (w 0x4c004886b0fae 0x21dc34883a9001e 0x4c6d1886b0fae 0x5941aa800f0012))))) (q (q (q (q (w 0x1a74133403582d2 0xd5a0aec861061e 0x14cc2b8416982aa 0xd9415541bb8e36) (w 0x21a419986b084cf 0xb3c4d1426784ce 0x99e26c8266863b 0xbf419d8a4f1035)) (q (w 0x21ac1678acd0c5e 0x22e43c5879108a2 0x3c7c1ae8cb90042 0x220c24a8baf0b32) (w 0x13541558035104e 0x2400981ed0c66 0x7e40f98165001e 0xd56447826710e6))) (q (q (w 0xd7465c833b1c39 0xd44138883075a 0x3c004801309aa 0x18cc1aa833b83e6) (w 0x32e21aac26710e6 0x10941aec35d08a2 0xd47a788830abe 0xd54001833b104e)) (q (w 0x3c00480130c66 0x21ba19dc26710e6 0x99c439835d006a 0x4c0048003104e) (w 0x368c45c4355801e 0x1abc378886b16b6 0x30e407b86050e52 0x109428386c901e6)))) (q (q (q (w 0x157c34d834b06aa 0x15440f981ed0c66 0x209c369826710e6 0x3c00980090006) (w 0x1a3419d86b081e7 0x1292079c0f3111e 0x14cc59140f78a1e 0x1af44dd863683e7)) (q (w 0x15b2133c5eb0c1a 0xd2e295833b8a02 0x38c1aacc010f3d 0xb3c01a886b1106) (w 0x24001888f0ebe 0x18cc359800f0026 0x22e434880f310f6 0x3c009800917fa))) (q (q (w 0xd561ab835481c7 0xd5e28585010849 0x3cc43d815506a9 0x4c0048003111e) (w 0x38e07182ab001e 0x1a443eb8c4510d5 0x38c4138bfd1172 0x38e00780130012)) (q (w 0x22e2079c0bd14d1 0xe743cf4355975e 0x9cc34e83aa86bb 0x1acc34883548753) (w 0xeae34f84a886ab 0xe3e1c78a4d0725 0x2eba1e7c75f1c01 0xd521f0c0e3073e))))))) (q (q (q (q (q (q (w 0x21aa1aac0e3073e 0x22e416781af835e 0xe8c1d0835507c2 0x224464f435581c6) (w 0x1d121f0c6b305ae 0x33ac34583e11aae 0x106c2108aa706aa 0x32343c580e3082a)) (q (w 0xe8c1cf84a887c3 0x30ba1f0c0e307c2 0x22e407183a3073e 0x13543a243e187c2) (w 0x1a3435986b102fe 0x16cc0d185da87cb 0x2e4c3ea43f18b7a 0xf841f9c00309ae))) (q (q (w 0x106c20a835519d6 0x385a1aac0e30842 0x14ac70b43e18a62 0x100e0aa89e287ef) (w 0x9cc5f480411731 0x2d405f8826881f 0x341c0288826884b 0x5ec14a890701b6)) (q (w 0x5e42128bcd02f2 0xb5c45e82730b76 0x9cc71a82d311ae 0xb4c46b82d7117a) (w 0x10a64538936852b 0x10de028805d104d 0xdda09ac1351655 0x1e221fc2410252)))) (q (q (q (w 0xac252407987ba 0x116e2fb85948887 0x1232231c53f0f25 0x2eec22144658862) (w 0x3adc06c44758046 0x11fc01180de88ff 0x1984040447f8282 0x25c453688cc895b)) (q (w 0x328225bc68d0d22 0x14c42958f2d049e 0x1aca127c69f092a 0x1ae426c8951096e) (w 0x12dc22a8932896f 0x378447282d3096f 0x2e8447e424f849e 0x12a40158591049e))) (q (q (w 0x24ca127c69f092a 0x2054233804915e6 0x4840a880db1266 0x129c27a83a701b2) (w 0x1254254802b0b22 0x164406d44bb8d3e 0x1254254802b097b 0x16ec25b44bf8d3e)) (q (w 0x254422a84bb11fa 0x4846f844b7849e 0x12dc03180d9102a 0x164425384f5074e) (w 0x1a7c24a84a90056 0x254422a893309b2 0x93e25f8049049e 0x12de28c85090015))))) (q (q (q (q (w 0x12ee16a80c311c9 0x12fe35583dd1699 0x110c28585010015 0x22c425d810889b7) (w 0x46c17688e48977 0x22c44ae868f0316 0x8c06d44df849e 0x12ee12784bb09be)) (q (w 0x36b226fc4cf1a29 0x138e24a852b0a02 0x2ac07a814b0215 0xec06d410b8fb2) (w 0x7bc106820f0216 0x1334265818d0a6a 0x19ac33986a30942 0x42e27184950056))) (q (q (w 0x42c70684df1a09 0x42e015849509c6 0x13643518d811199 0x25446fc89331a0a) (w 0x164401584950216 0x42e12784bb0056 0x3b3a107c24f0211 0x2ebc466424f8a16)) (q (w 0x138425244a1859e 0x2e8406c813f0a9a 0x233470282d711fa 0x12545d78de10186) (w 0x83c25088e50d5e 0x1264617410b8216 0xc7008970841f 0x12ee08589430943)))) (q (q (q (w 0x2a7c6fc8b951265 0xb5c16988cd02f2 0x25c434684bb0b76 0x137e08589430006) (w 0x25c427bc68d1aad 0x362281c9510006 0x341c0684511953e 0x366c0bd80d91332)) (q (w 0x144415182cf119a 0x140c0aa847f13f6 0x137c47e810b1286 0x140c4a1447f8976) (w 0x1d7c25044bb8216 0x42c23f84bb1286 0xbec09783768217 0x11fe295879286ef))) (q (q (w 0x1cf43f184ad0521 0x1a546b787b70f6a 0x9840ee42918bd6 0x9ec4db87d88943) (w 0x33cc010890510e2 0x12b60618df9092a 0x3b3225dc5911bf1 0x12ec00283b5134a)) (q (w 0x12ee25685d100ce 0x137e65a82a51e71 0x1f645988c991e71 0xb5426f84bd00a6) (w 0x12b447284bb1162 0x13544998943092a 0x129a256c10b09b2 0x143c2b544bb8a12)))))) (q (q (q (q (q (w 0x1a8c24c84a6897b 0x129c0128c6689bf 0x143c07b899901be 0x4a470945038296) (w 0x14d638b80308a23 0x13322a0c5ff1da1 0x107428e4549816e 0x148c688454d8826)) (q (w 0x338c1e8800a8a47 0x111c2188d968a9f 0xee470a455989c2 0xd8e17083628ad7) (w 0x1af44bf89af1641 0x16460a98eae8aff 0x164e06080b71171 0x34aa2ccc13f1169))) (q (q (w 0x2f441f459f84da 0xb0c19288388b47 0x360c28f8687031e 0x169e06184c9099a) (w 0x70e3b787bd0385 0x37a2edc3151815 0x7a22eec06714be 0xb7422f85ef08d2)) (q (w 0x285431c86370ffa 0x2314430823d04be 0x2f541008d6e83d3 0x2ee2100c68f0bde) (w 0x369a11ec5530f0a 0x22cc293857f09ea 0x2f42c980c3107e 0xf5c65288c284bf)))) (q (q (q (w 0x2fbc2b8445f8786 0x15fe177838c88d3 0xc060a48c770601 0x1be43f981c30fd9) (w 0x22fc52f81ba8387 0x12541d545e186ca 0x17965f1897c8757 0x2aa2f6c4d5117d)) (q (w 0x94c6cb427d84fa 0x1aac03c42538d3e 0x180e6d3859280f3 0xfa2189c3131351) (w 0x362302cd4d1b3e 0x1a7c1e0460f94be 0x164c24a89b68c2f 0xc542ac84c9011a))) (q (q (w 0x359445f4629888a 0x22ec358831509b2 0xefc59c46298c52 0x2342c9862918da) (w 0x111418a85590992 0x18be353806c8c53 0x35f2314c6291e65 0x1141f3463d8d5e)) (q (w 0x355c45f40459156 0x10c46cb846d0c87 0x22f431488cb0d1a 0x190a32cc5591972) (w 0x32e445e86590a02 0x18a4465868d0ab2 0x19663148c0a8c87 0x365a32fc6ab00d9))))) (q (q (q (q (w 0x22fc24a8501097e 0x196426b84d9117a 0x190e21886431176 0x230232cc7191b89) (w 0x2324466845504be 0x153c2378c9d0992 0x10c42ac88611b2e 0x1caa330c4951196)) (q (w 0x23343538d370802 0x115446085eb137a 0x1164464848d00ca 0x1a34218855909ea) (w 0x190c46186291196 0x1aca032c4e5083a 0x139644a84019836 0x33bc0f581b7153a))) (q (q (w 0x149c4d5466390c2 0x36e445a8663119a 0x1a3426280bd107e 0x13161ec8de11166) (w 0x2c8c331c66b0951 0x13d422c83fb098a 0x4c424a86430ab2 0x232c03284850ffa)) (q (w 0x1984284881f0aa2 0x26dc2c940658c52 0x125403284c9011a 0x135426c88bd1176) (w 0x304c2c940658ab2 0x135c45e806d0992 0x365c222846d1176 0x158c21885590a02)))) (q (q (q (w 0x232c5c98065117e 0x26744c540658c52 0xfee22484450263 0x17ac66182471311) (w 0x120c46087fd0d26 0x2cd40328459121e 0x3784625444980ca 0x16ec1178c4a8907)) (q (w 0x1322262c6b3045f 0x156628f85270b46 0x13322b1c5c90815 0x125403286031b56) (w 0x76c0f488b48b47 0x1acc652816d045e 0x1ec43de87cd0b0e 0x1fbc0c78193032a))) (q (q (w 0x363c41c87eb0fda 0xe9c2e888c90926 0x19c2d184070816 0x230c2bb8c6d095e) (w 0x130411d81939182 0x378a0cacc6d066a 0x174427241e98ba2 0x8ee2c989f6845f)) (q (w 0x40638f8c050201 0x130629f85451b2d 0x14fe3538edd1dc1 0x161e38a86a71dbd) (w 0x18a645a81a50629 0x14fa321c4550629 0x120c359453f8e2a 0x190c63683150a3e)))))))) (q (q (q (q (q (q (w 0x50420888be8cc3 0x30c44d87330c72 0xcb41b486c3107e 0xc9c53f8c4b0b76) (w 0x80435986fd0dee 0x1efc3d887c90fde 0x117c46187bb14d6 0xc5446288b707ae)) (q (w 0x19843218c6d1182 0x387c2d388c28403 0x190c46085bb0186 0xc5435786f50c66) (w 0x190c63683278d66 0x312c35942018402 0x190c6368201065b 0x190c636832c8403))) (q (q (w 0x80424983d7064e 0x18cc3218c6d062a 0xc54061832c8403 0xc4a193c64318da) (w 0x104618a84950abe 0x104222fc05f1b0d 0x80610088cd064e 0xc52193c4950629)) (q (w 0x80431444118abe 0x2f426084c88b4f 0x19c2b181928c53 0xcd435982d5112a) (w 0x15642d18629107e 0x169c45f864318da 0x327446688610a9e 0x156619383151b2e)))) (q (q (q (w 0x22cc2b1c6af10b5 0xc9c18a8d970ab2 0x1b2434d8f4a8ab3 0x104432186330ab2) (w 0x65467c88948823 0x133435788b3066a 0x164c46184930992 0x190c46083150476)) (q (w 0x233429383270c66 0x80445a84110e2a 0x101a0cac5a7117e 0x168c0ca805f076a) (w 0x3ccc3ad4195862a 0xc540ca820187a2 0x8061008314832b 0x20fc18a855f0c51))) (q (q (w 0x2a20cac201032a 0x1a9c65d40a98826 0x10463ad8314864f 0x64e20081931129) (w 0x34ca208cf330821 0xa8c2648593045e 0x11bc100864318da 0xc540ca88c90822)) (q (w 0x22cc35784c6845f 0x8be1008315045e 0x156620885630629 0xcd428f82010325) (w 0x190c63685591166 0x151441f8543119a 0x80618a8411045e 0x1aac2e280a11545))))) (q (q (q (q (w 0xc5425788610402 0x2324208846f07da 0x150c19340a1832a 0x125405041958c3e) (w 0x16fc03c40a1862a 0x80630988ca80f3 0x37d2117c6a719dd 0x324162432787c6)) (q (w 0x153a208c6af04f6 0x152459180ab09da 0x12941d688610c06 0x125425386730cd6) (w 0x20fc19a81928157 0xeb446684c10d1a 0x101c353851f0766 0x3042d184cd0992))) (q (q (w 0xf6445980530476 0x284465800519e6 0x14720c9c8bb092a 0x27ec05484e10292) (w 0x297445c874f1b4e 0x312c44a88b500ce 0x232c37a8e011836 0x97c464423b8142)) (q (w 0x115406d81e91182 0x369c1da88bf00ca 0x297445a88b90e9e 0x38042008483112a) (w 0x284465868d0546 0x8ee08682a30476 0x8ec12fc06709c9 0xa8c05088cb0d1a)))) (q (q (q (w 0x13066dc860e8477 0x12542a88e031196 0x3042272cde11166 0x13942c9805d0286) (w 0x179c2c94143892a 0x22cc22e83ce89cb 0x232c3358d710982 0x13942f38e031a0a)) (q (w 0x14ac1298d970a16 0x154424a81430a62 0x22ec60d8b1c8287 0x30c02e805f112a) (w 0x1eb42aa42538b26 0x49c4668527066a 0x1d0428b881f0626 0x13d424a8b931196))) (q (q (w 0x120c2cc80d88627 0x22ec2a284d90d72 0x94c41f80a11e66 0x22ea100c20108bb) (w 0x232c346820104be 0x1a34200425f88ba 0x28403388cb112a 0x97c18984d91176)) (q (w 0x241212fc8b304a6 0x22e4055825f04f6 0x64c033805f13ee 0x302a0c9c4951176) (w 0xf1c5a883dd1e66 0x64c26c83ed04be 0x5442dd88b48627 0x392c3fe80d900c6)))))) (q (q (w 0xfd43c387a70d72 0x133426583c30a3e 0x129c252866b074e 0x12424a88b90626) (w 0xfe2189c19309b2 0x97c33584a3074e 0x133428f84670256 0xec3c687fd18f6)) (w 0x13640248495009a 0x25f8326 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,2072663),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,9408663730893022838934),(14,262470492037476336092465086468),(15,9408979023553500029150),(16,1040449725517078711),(19,67),(20,1085473624411103304),(23,631423777865825845540898136226),(24,77380661380308928101482672),(26,1335399),(31,1035941177416278183),(34,77077913371533560258347208),(35,4624936623814191670589043577126944),(39,279808000370424893023302664236),(45,936859236700397701),(50,121510062096436),(53,3166850113202627106908418604445470220431294481),(54,135254830145734),(55,1085487370991116421),(57,609136020865038153478327918729),(58,900819988817567798),(60,1085494519158989007),(62,1008906379874533429),(63,389300641935207681905832873525591345864708),(64,14020088513050473963580),(65,389300641935232441916208542080267184160785),(66,68725987008568),(67,4422080338314117699579800034803847),(68,14161453220),(69,1085495618402066548),(70,134705074331846),(71,123158255804585),(73,65894242622850079749456006),(74,9445881521099197178046),(75,70126220802705890685010056),(76,9003074083391570092165),(77,9445872513900143747292),(79,15100870772),(80,139101711269940),(82,20771662175342365051649850820803166237),(84,1144037465621373086),(85,8117535776865086758964),(86,9298240002967754580101),(98,1044949476249731217),(99,1148550411634647206),(101,7379458818094390100040),(102,8892344059559316627615),(106,609138438975003871658447847592),(107,1153027619224346784),(112,141304224317621),(113,1335409),(114,990892534208200836),(115,1085495069048594558),(116,609136020754357694537387278535),(118,9224371956933029240979),(119,9039904516195933970589),(120,139102583783488),(121,123709488152735),(123,15101100189),(124,15100870757),(126,2576175538829464527169595507990557),(127,8892371100950437871782),(128,76473450452703651843915938),(130,1026926273995808832),(131,134702926586022),(132,139653278580792),(133,17047003262),(135,8892168410377017901201),(136,8412706200042778042536),(137,6510272568),(140,104465886945415),(141,1026921332502495364),(142,76775866442592144233611423),(143,15237582624166085640230),(152,77380661366792630587482310),(154,96717644530287598515855377),(156,16980025501),(157,9076811512392852299977),(161,8302003217052426379316),(162,8560329682331811217570),(166,609136020496080757307890466966),(167,8892344059559316570269),(171,139103321989303),(173,262470492037476332793191841836),(174,139101174259764),(175,125358687567928),(176,77380144848943670346965168),(177,13577312605488510509073),(180,1148541613528064163),(191,15099961385),(195,134153573466293),(196,1026915284316102788),(197,1026919682362613892),(198,1026919682631049348),(201,64986404307768120741265460),(202,1148557009375387855),(203,262460819745340580137078677510),(204,1022567792147868567702512001055),(206,70125999540869394259697826),(207,609138438938101360918879723692),(210,139103322169537),(213,8781690632659889864870),(215,64987511328590275713990710),(216,1035927981531660455),(217,1035923583082487942),(218,1035927981128999046),(219,1035927981531652230),(221,9408852905719489896608),(222,125356405956681),(223,13208377720165559361615),(224,9445602261084432236694),(225,314473646274732437080545615910),(226,74357424264358147099312296),(227,11843061923291695710216),(228,7084410014100092149918),(231,14020097521899197530172),(232,12953297046),(234,9335115478367811158180),(235,711654512695975969),(244,1085481872896065705),(248,124825870961239459784966194),(249,1148553160010948758),(251,11275010113),(253,1711436585126035516),(254,102266259734690),(256,547234483768387280839155023902),(257,631419243840446821342454792354),(258,125356539838518),(261,125908041670825),(263,13154820243),(269,9408884439714182652111),(270,1657386790648406055),(271,117661166739545),(272,86441664311034065799340054),(273,7932987261437885997188),(274,6778429481),(275,13577312605488510771217),(279,77077913330993465621053602),(280,1008916280579620928),(281,47833655287863),(284,1148557009308385505),(285,532374972056580572030838407199),(286,16118796223202414764327856023275831313),(287,67405547439784214637387942),(290,9298167931629485858972),(293,1085469776657326242),(295,1153054010859167904),(297,7932910682650356490292),(303,532368624089236466004845297695),(307,38388006967746293205008432),(308,105565330800681),(309,6778527797),(312,127005875314835),(318,945858736420995219),(319,1144019320927789214),(324,11274756136),(326,77078356160951919358484642),(327,1679539),(328,309519165776233357734404456468),(330,117653516066873),(331,12617949348),(336,11275239477),(338,15369650377),(339,118209782169747),(340,122060220711091),(341,1573027),(342,255045269358192319330251063334),(343,1445689569004937238),(344,134152566751293),(345,2089249140121645640189681982504982),(346,16376357019),(347,12617949344),(349,9408924951217222000800),(351,104465886920854),(355,1107989974220185750),(358,118209782218888),(367,1445725307562344510),(374,7785078825),(375,8892199938873414262946),(377,14020088509751603191861),(378,309520072655074539185241554980),(384,9445881489758954471581),(385,348490022376541597985392620583243331420320),(386,815247201072857245),(388,1044962120633180246),(392,3121511),(393,4361163768539025125027337524903967),(394,139102583685172),(395,9261116804849248575650),(396,66800936672250249278586967),(397,1085495066498506915),(398,1396149973036736534),(399,1071983719337214115),(403,1040449725516660871),(406,100067638673473),(408,596742111554383391329491157126),(409,12953346165),(411,1139543212379906212),(413,1153045214564933792),(414,1148524020670759074),(418,864796144030818462),(421,1153045214363574432),(423,132506520723619),(424,9076843046386605293731),(426,80273342496881),(427,123709890871459),(429,1013420429359259807),(430,7379355228705555120225),(431,6752310062980900307046),(432,1035950524204638342),(433,9371806280889344049310),(438,129757943210147),(439,14020088501502648746021),(443,96718677547953526690521105),(446,14093884498193834369086),(447,9482671395115413872775),(450,819750800968704151),(452,13577366650333441073200),(455,9445602263833949544608),(458,5906112553),(460,135252212596871),(461,11275313217),(462,7785422921),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(468,9408979012556504359093),(469,15369691332),(472,8560226111637156855941),(480,1026932878649892996),(482,2535588431865492539137347690135584),(483,1035946125218472070),(484,1080973868241920017),(485,819735405523927093),(486,1153045213423935648),(487,15100870781),(495,1007672),(496,9076811512392852299911),(498,8043708269819178180649),(499,963883583378350214),(500,1035941177416278150),(501,1035945575865442438),(504,4990067045656777596600438381658295),(505,657599221734236233),(507,9076811514592211124359),(509,9445881505704490705103),(512,100067638673449),(513,1148541614937571521),(519,1148524020133961863),(520,118209782268051),(522,923326993851793540),(524,1108003719927357575),(525,932334193106534532),(527,279807395833728110513388732462),(528,986377388634980484),(529,8264708851355110244382),(530,963870935705747542),(532,125358687584342),(533,703177750449056501326776868884),(539,963863238788849750),(540,130302598054029),(543,96716463916146682937729041),(545,14765301893),(548,37388797204987217361324071135197274164),(554,15369691337),(557,73753367372096930460573892),(559,950370033166598281),(560,96718234826097957221507104),(561,1108005919286091926),(562,8855446083207178076304),(564,77380661308245834894655648),(568,1085493417432490153),(570,141302345015429),(575,1108009218089869462),(580,8892371098750475092164),(584,14056855885013754445856),(585,8855473082259450224692),(592,8892375584755768672420),(594,1802436),(598,1144046804959764569),(603,121509860581509),(605,134155117150365),(606,1013431975908999325),(607,1040455223410835663),(610,968384432883793985),(612,122060220711062),(615,1013428127551529110),(621,123708883902597),(623,14765432979),(625,123709756727446),(631,110511657238663),(632,140754468741308),(635,8389402711),(637,2535588435190149223542019976560672),(641,134155519410333),(642,9445746396066401747101),(648,96716463925153882192470033),(650,14093884491596093202487),(656,16376283229),(657,2576175539736011340464121482543136),(666,77077913376038260135559344),(669,1153061707440586911),(671,77078356084376432981581986),(672,77380144830927622167199917),(675,17114521759),(676,1108003719927611539),(678,1135030266232430748),(679,8043748802220925706402),(685,9003038028203050729604),(687,139102650998985),(688,15100444713),(691,123158724812887),(692,9445746397716005118153),(693,15369773261),(698,13135104161375536848932),(701,15436906723),(703,633898145016045481903590367394),(704,1139533865859792992),(706,1148557009375518910),(707,631425893818038048723517841570),(708,9298064316948259307644),(709,77378373745326065670439072),(710,1157533419083047045),(712,1153054010859290769),(713,968372886065676340),(719,443202181396401388045618905110),(724,968374535937245319),(725,8855513643798457016494),(726,8389140521),(731,1071984270166769830),(733,11274821689),(748,125906363785349),(749,117659824488500),(750,7416401858479341961268),(751,76775866442597092170309782),(752,77076954037239142440239156),(753,1148524020133937302),(754,314474552378630200908149293088),(755,14765072517),(758,1008905278550892596),(760,1071984270166614182),(761,14021128846212858257453),(769,8117535776865086791732),(770,631423777459952433327421112520),(771,1135039063399170220),(772,1135037413527748780),(777,8389402697),(778,16980263069),(779,1103494072315191428),(782,12282232991),(790,123705863176220),(791,140202632470726),(792,1144045712428351662),(798,122060220809399),(800,77078356160951919358419106),(802,14429716639),(803,15101255839),(812,9408965510005369061569),(814,7121280977100065587333),(815,127008492937414),(817,16577609924),(818,13577312605488510509093),(820,15385134060406556999730),(861,11275010088),(864,74357498236005667501957255),(866,1720444882952609823),(872,1144052860663341242),(874,8781695141208258961583),(887,1153060608667254972),(889,1031430429688086685),(901,1153061708313116862),(915,905331838540906661),(922,38388006895683748747452445),(923,240188176162233715679797108767),(927,5192905994554511962466671706652840),(928,16980304029),(929,3547421),(930,1008926177124515936),(932,3547423),(933,14429716627),(934,1112514465776443560),(935,123708548587653),(937,105014636109975),(939,1026920232789540996),(943,15100870713),(945,761925),(948,4685896367175817945126),(949,13245334269153927553118),(950,9445872513900143747260),(956,3547457),(958,138553766633545),(960,77380661380308926490812592),(963,3481929),(965,756685010740740136),(966,122060220211335),(967,8265145769249180598430),(968,1026900988382969956),(969,1108007568822427798),(970,522470887988322357),(974,77380661420846272550281435),(975,900800198816596040),(978,240188780625112002195978715144),(980,3514721),(983,633901773675301922483341738146),(984,3416421),(985,3449189),(986,3481957),(988,99517749076101),(995,8781695141205171814550),(998,3481969),(999,314467902216666120478404116488),(1000,15237560107816880586802),(1001,864771401797632064),(1002,1134987379439861884),(1003,14429905059),(1004,1143994578694602878),(1007,1080944183911415920),(1011,1040455223679312073),(1025,110513200824455),(1042,609136020754357694537387278470),(1043,963850593599782998),(1054,73753367372096930460377261),(1058,13221675141),(1059,711649014467035166),(1065,1139534413736353968),(1071,9482495749231247368342),(1073,11342626949),(1077,819735405523927094),(1079,1035908187637710950),(1084,1148550411231920335),(1086,1153045212618539184),(1090,96718751334932021088878623),(1101,110512261300374),(1102,1008886589873487968),(1107,827480),(1108,9003096605238333579428),(1109,1148550411634647238),(1116,810728206269186100),(1128,13490110597),(1135,1148522920622260288),(1154,8486470663287281696936),(1155,9003038039198368415894),(1156,1135024767264104534),(1159,125908847050953),(1161,5906014249),(1162,864791743903596608),(1164,1008906378532290613),(1166,1085493419378811016),(1167,68726255444041),(1168,9003038028203050729609),(1195,14093884498193834369118),(1209,96716463916146683877253149),(1210,1108016912255041711),(1212,1008923977160794176),(1213,1008923976489705526),(1214,1720444885033271358),(1216,968374537145360519),(1218,963870386419851397),(1221,1148536116574019782),(1222,3383639),(1224,3383607),(1225,14093884498192760234015),(1226,3416445),(1227,7785062441),(1228,1310855),(1230,1153061708313116883),(1231,16980345042),(1235,1153061709319864540),(1238,3383679),(1239,3137917),(1240,314474553190408551085338230815),(1241,83021986971678),(1242,118209647952019),(1243,134154513096837),(1244,16845971589),(1249,869299742987010207),(1250,106113543618696),(1251,1612349146651205702),(1252,8389328952),(1253,9408979022452780179644),(1254,2576175539735826751410799204818976),(1255,135252682399907),(1258,675614717339238430),(1260,1148557007965921461),(1264,12986944728738264907808),(1266,64987179143083960426365063),(1267,5192928284428645734132113135296674),(1269,140200014823583),(1270,1148518522240098454),(1271,73753182891143743537709225),(1272,63778184683576),(1274,1108003718115508390),(1276,1108009217821393055),(1277,11342708869),(1279,1720444885033402430),(1281,14765670581),(1282,1157565308946088000),(1286,74356280534697629862477956),(1287,160950341060676716899353206806),(1289,16577429685),(1291,63777580441653),(1292,14765629641),(1293,9445818439364976648352),(1294,633901471333153050184327233708),(1297,3023207),(1301,14429905032),(1302,134153036538003),(1303,9445818439365111021737),(1304,7933005284632488460420),(1305,6778716216),(1310,9408663734191759048854),(1313,999917327058518166),(1316,5906030645),(1317,1044947826982305928),(1318,105015844151461),(1320,13758963869),(1321,1144031963700273247),(1322,5906112565),(1325,1148522920622260386),(1326,14429610120),(1327,810736450055700532),(1328,963858837386477632),(1329,8892375584755768656008),(1330,88521222914112),(1333,3383655),(1334,139103322169525),(1335,116010759012502),(1337,140204712927420),(1338,16913301560),(1340,134152566751405),(1341,9371806280889343991966),(1344,1144045712428294318),(1345,9445746390018014355616),(1347,887309742778802308),(1348,9445818439365110866080),(1350,125359358738488),(1351,14765711541),(1352,9371810785588952809630),(1353,12953297032),(1354,968374537145335958),(1355,16376045731),(1356,8892371098750474584199),(1357,127008023060627),(1358,1085478024068276390),(1363,981897982156275784),(1364,14020097521897922011165),(1365,74357940935342691024781490),(1366,14020520895449146540148),(1367,9408965508355497377975),(1368,9445881518350417797303),(1371,9445881522749001547998),(1372,9003042535651304448173),(1373,623995533130310267332200071364),(1374,42540468498609103542788855944636022918),(1375,1139514621721690274),(1377,93091568025198314727579684),(1378,7708197100478817968404084289929252),(1381,11437260579666835972134),(1383,945855437886111891),(1384,1044949476249747591),(1385,75566866777478066511241399),(1386,1134994527406293116),(1387,14020097521899197399100),(1390,458805),(1391,8855464076159572877366),(1393,9445818464106941382829),(1394,633901471333153050184327495884),(1395,1148555905367113890),(1397,93694961046367352297766943),(1398,1098981675453816996),(1402,8389058613),(1403,114861087508179586625601596),(1404,134154580041892),(1407,900799097895395409),(1410,8560081978854747472005),(1413,5192925804921273132636621099106478),(1414,15235195044),(1415,1044961022799282309),(1416,105565330546729),(1417,8523301078498788278405),(1419,15369732229),(1421,9224480056518695641235),(1422,6510157880),(1423,38388006895680449608409117),(1425,135254830145686),(1427,13490266272),(1428,96718234826099057001496593),(1430,7084252354570109820981),(1431,869298644079460514),(1432,110513066672275),(1433,76171329511625752231428252),(1435,1040432131183132807),(1436,16376324292),(1437,14093884496542821785631),(1438,8560329705973257527462),(1439,9445818464106941358256),(1441,134154512801925),(1442,14093884496544566927454),(1444,1144019871287582878),(1445,9371954918371362455710),(1447,5152341173534926836467689682354326),(1448,118210789040275),(1449,135254360244374),(1450,77077322904565522776735904),(1451,14429520007),(1452,9408965501208202059959),(1454,1144046262788087982),(1455,9445881521098123124919),(1456,15100993695),(1457,589329584920792349826102902918),(1459,69521019978091384634785926),(1460,9297839136966555172918),(1461,1098977826827403397),(1462,14093884498192089145375),(1463,9408924951217087725728),(1464,9445602261084029599901),(1465,13208440781556264263750),(1468,9445818456959444705440),(1469,9445818456958974943392),(1470,74357424264358147099336872),(1471,13490192517),(1472,314473645795076575262272897056),(1473,77380661420849020725223623),(1474,8597151127729539006632),(1475,65894242622850078675615876),(1476,1148541614467727510),(1479,77380144655277889642840224),(1480,1040435979809603759),(1481,1024088),(1482,7785341001),(1484,1148524020133937318),(1486,134153036554421),(1487,633902378211768997221594579055),(1488,15101075606),(1490,314474553190408551085539557407),(1492,2007128),(1493,15101075592),(1495,14430011573),(1496,77380661420849018577494191),(1497,1153054010859307153),(1498,118210252169382),(1499,42208120924935010239861917906332008598),(1500,99135164195684672134782993),(1501,141302345474184),(1502,77380144655275140729553056),(1503,2941281),(1504,9297726534879094947892),(1506,9298023808193663434908),(1507,9408924972108614082722),(1508,125906229543045),(1509,9445818456958035304617),(1510,12617949362),(1511,13134644792563942072388),(1513,1107986125795221654),(1515,8227819848115755081766),(1518,1612349146651205670),(1519,1040435979809628310),(1520,9408663735841026490518),(1522,1376309),(1523,824257697989820468),(1524,1148524020133961878),(1527,1153061706366836926),(1528,77380661434328480908484770),(1529,2089328377956747197197808744792072),(1531,14093884498192089227295),(1532,77379554359460933129224351),(1533,7785160745),(1534,1482915),(1535,9298059812248247607377),(1536,8389320777),(1537,900818889909919796),(1538,1139516821281816738),(1539,14429905056),(1540,1135011022027219100),(1541,138550545416244),(1542,4686035992508094652447),(1544,134154512572549),(1550,11275239489),(1551,9297978754048064987190),(1552,633902378211998707192077582498),(1553,9298059818841827450941),(1554,140200014946463),(1557,7896021713497137275014),(1558,9003096605238333579460),(1559,14094467253),(1560,76171218997795045942567068),(1561,77380144857964065217847501),(1562,1148541615004549255),(1566,8855301951524280041616),(1567,1008911880922497120),(1569,1148555906575147164),(1570,7785078837),(1571,7785160757),(1574,8486403092793753395252),(1575,77380661380311127124476073),(1577,1144014365272825887),(1578,7785160759),(1579,70125113953013925757911172),(1581,1098978926540431493),(1583,810733703222796349),(1584,63777589254200074196631684),(1585,16913301621),(1588,990891434696556676),(1589,7379517371482253041727),(1590,15302295669),(1591,5192923331761572848966106965835986),(1592,9408924972107674493094),(1593,5192928280801167231442936556495010),(1594,5906030633),(1597,118210789040263),(1600,1080994217999442085),(1602,1153060607593250997),(1603,134153036587189),(1606,434217),(1608,1026918033095172228),(1610,122060220784775),(1611,15369732297),(1612,15369576595),(1613,9408852893623519715490),(1614,1148536116574019785),(1615,981897982156210240),(1618,13208440776058035019846),(1623,14020097521898996146236),(1624,968387732626989206),(1625,1044949476249239685),(1626,115462211281029),(1627,9408979022453853921468),(1628,127008492937417),(1630,16913301592),(1631,77077913330981370322133154),(1632,139101174423733),(1639,9445881516150925017278),(1640,9408924972110828986569),(1641,1026900988382969944),(1642,108312969494662),(1643,631425591586592153365460287678),(1644,127008023060630),(1645,968378385771700374),(1646,9003038048546163638472),(1647,9298258014618626179228),(1648,77078356138407532808282274),(1650,6510272565),(1651,8892375605650314944687),(1653,981902380337037398),(1655,77078097884006443927306402),(1657,968389382095954055),(1661,815249400767201437),(1662,106115154485405),(1664,77077913371520365246292130),(1665,8560329699926614810760),(1666,1099003667498467460),(1667,125357748822163),(1669,9372080983420290474079),(1670,77380587633871627650302125),(1671,1085473625552068770),(1673,2576175539736011340464119670374431),(1675,9335137974922383736992),(1676,633901773896676362166604251298),(1677,2941239),(1679,77078245480477032680317118),(1680,1013429776953188487),(1682,138005085331620),(1685,160950945671164983153298505750),(1687,118210990350469),(1688,122060220588179),(1689,1044949476249747589),(1690,2089249138308219985750544515063830),(1691,633902378359595187678180262094),(1693,8523395679379461947524),(1694,77078319244940828349309135),(1695,77380661420849022000152751),(1696,1153061709319905485),(1699,1067478469435760772),(1700,77379812613877415105822880),(1702,140202431144134),(1703,122608969900183),(1704,1035925232349929606),(1705,77380144848956865694474416),(1707,7785422935),(1708,6778445877),(1709,8154384229017440518280),(1712,7708226811039982178460665895198777),(1713,1085491216597000332),(1714,16980386007),(1715,9335065917328211591328),(1719,13134604257418516668452),(1720,609136020865038158979241525385),(1721,9445818456959444656288),(1723,1098986623591686278),(1724,72846082535909922618753184),(1725,10738606213),(1727,1153045214564843713),(1728,720949),(1729,118210789040294),(1732,74357424376962982666748038),(1736,532533),(1737,11342708881),(1738,240188176162233725023968010262),(1739,981897982156111924),(1741,110513872085161),(1743,1108007568822427783),(1744,9445818456959444811977),(1745,450613),(1747,14765596805),(1752,6778789975),(1753,55531243315255),(1754,827448),(1755,6778527799),(1756,8389140535),(1759,9408884439714182586569),(1760,125906229469331),(1761,125906699329705),(1762,9445881521099398504670),(1765,4624919282981349399911396862001184),(1767,14765670456),(1768,9445881514501254799550),(1770,1148524020133838998),(1773,9445881516150522241214),(1774,1049465172316979241),(1775,8560329696078257004680),(1776,14899929271),(1778,125906363785385),(1779,63777580441641),(1780,55531243233321),(1787,8892375602350102446216),(1788,13490266262),(1789,1114135),(1792,1024056),(1793,16980386002),(1794,1108003719927685270),(1795,109963310866579),(1796,1153045214430625985),(1798,16376283341),(1799,8560320698774204096645),(1800,1148544913002610895),(1803,1108007568553951367),(1805,96717644530285399425548319),(1808,9335137996365948010660),(1809,1135026966690889852),(1810,6778708041),(1813,1157565304919687264),(1814,1040435979809603750),(1817,1040432131183288470),(1818,12148162724),(1821,1085491218744901801),(1822,1040457421293019305),(1823,711647912471830561),(1826,12282405028),(1827,5192871331931180512407868379775136),(1832,1108003718585311410),(1833,74356059200793093166407842),(1834,118211661512887),(1835,549710364806472495737670254724),(1839,120960373522613),(1842,633902378027445676620377243712),(1843,69218419633349396719222920),(1848,38388006967746293205024816),(1849,12282232979),(1851,5839069240),(1856,13134604254669603110948),(1860,77380144848953015792959657),(1862,633902378359595182179548192902),(1864,1612420065151197254),(1866,869299743725289634),(1868,115457101755155196991250463),(1869,2576175539736011340464119670366237),(1874,76775681952659249403863214),(1875,76775866442592144233611414),(1877,70126184003803232857030790),(1884,1135000024628928636),(1886,13208377720165357772847),(1893,1035927981732978822),(1894,70126183859670450447646854),(1897,1107986125593821331),(1898,900820540922560584),(1907,77077581330114941900103842),(1909,11274756149),(1916,92366762082357),(1920,116011228913830),(1923,77380144848956864553672879),(1928,9445881522746383933623),(1929,77078356151939224357576866),(1936,860289795288826018),(1937,1044962122512277637),(1938,1099008615971963085),(1939,1026935627428962436),(1941,53332152868917),(1942,125908712800453),(1943,1008928926440464542),(1954,8523265057398753345686),(1960,1098986073970106534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2740175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c1e1851f0f49 0x19ac233812b099a 0xc4c02b8c110ffa 0x12540c984d904be) (w 0x142c2a7412b8092 0x22cc05584e316a2 0x17c46688b90476 0x22fc0a18b8900a6)) (q (w 0x2ae24a88610256 0x3cc4fc83ff0cc5 0x2ac41f84950286 0x12545d484a68257) (w 0x22fc0c984d90402 0x22fa055c0ab0256 0x164c129805f0286 0x1a3419640ab8156))) (q (q (w 0x37c3098a5e8257 0x4ae05580c30256 0x12a445f83bf0379 0x4ac465869b1aca) (w 0x18d2095c593092a 0x11ac30589c71446 0x5441c087fd0e1e 0x131445a80df0bc2)) (q (w 0x23242f58c9d1a6e 0x230c200889503d2 0x101c1e184c307ae 0x12a4335866d0156) (w 0x30411d88cd092a 0x22cc63680bd107e 0xed430180650186 0x115446080a11196)))) (q (q (q (w 0x4ae2c9812b1176 0x2ae09580ab01b5 0x365a095c6ab0995 0x1c8c12741438a16) (w 0x6f634681ce8327 0x333a0e7c6cd1a6d 0x1c446a042018e32 0x346411b8ab68477)) (q (w 0x1a6c38886c70e12 0x50e280814284a7 0x1af427e86950149 0x1ec44ca8af6814b) (w 0xc4e05e89c484bf 0xcb617082091e41 0x17c42db8d4f0591 0xfd635685c70346))) (q (q (w 0x1a3c5758b3b1781 0x26b4359865b0caa 0x238a1fcc7711322 0xdd41788329173a) (w 0x1a8c14083f908c2 0x25b445782430b76 0x113468f43ff8006 0xf6c360440187ce)) (q (w 0x127c55543db8d5a 0x165c10a829888bb 0x8dc16444678302 0x120e35681a90daa) (w 0x2f7a24fc2e11739 0x29e350849f014e 0x29c34482e71739 0x1a8413985790d5a))))) (q (q (q (q (w 0x6a423381fc814f 0x4c35082730af2 0x1a8423341a9814e 0x119c4ba81fc88cf) (w 0x4c05381a90b6a 0x29e13985790d5a 0x59407183371115 0xcde16d89f08353)) (q (w 0xd4224fc1a9111d 0xd46071888b069e 0x42251c6a11079 0x1a2424b8f2d08b6) (w 0xf9c02182c905d6 0x7f435082730b62 0xd442bc8ce70946 0x1f52175c61b0d5a))) (q (q (w 0x1e2c413842107ca 0xe7a1f2c1ad030a 0xf921f3c59b161e 0x38f430d85f50bee) (w 0xbac2dc81ad07ce 0xd442bc86a1014e 0xf9c66a85950d5a 0x15e417585b9035a)) (q (w 0x1ab41a880a70d42 0xe840c283e685d7 0x15e42da85b3035a 0x1ab41a880a70d42) (w 0x10861aa87de87cb 0x116e35083e7030a 0xb245ae846714b5 0x6b459e80430906)))) (q (q (q (w 0x29c139857908b6 0xb261f286ad06a2 0xe842ca863f0809 0xbac1ed8e0f0766) (w 0x1ab41a883e50592 0xb2605386a10af2 0x29c1f38cd5175d 0x29e35085790592)) (q (w 0x6a406386d1151d 0x59c0fc80e31116 0xb2424a8689014e 0x1a84356857904e6) (w 0x1ab41f186c0814f 0x29e2bc82c9014e 0x16720d4c0e31115 0x7e63508185077a))) (q (q (w 0x9cc2ec8ed31419 0x29c2df81a90b5e 0x25d40cf42c98d5a 0x28b453c82e703fa) (w 0x29c2df81a904e6 0x1ab43508b1b0592 0x2cbc55c419f8af2 0x2cda164c6a11d2a)) (q (w 0x1082173c273017e 0x29c2df82e70bb2 0x28f42ef40a7833e 0x21320cfc27314f2) (w 0x3802173c80b0252 0xa2435942eb85ae 0xc457868d06a3 0xf6e13c8a4c877b)))))) (q (q (q (q (q (w 0x19c71982bf03c6 0x4721f2c5c9028a 0x102208ec6a3184a 0xe841cf84210b8a) (w 0xeb423d840c87cf 0xf960d183e488b7 0x21ec29983570805 0x33441ee887309b2)) (q (w 0xd44418619063e 0xc7e071888b02d6 0x2ff41998a1710c1 0xcce1a1833d10ca) (w 0x13543cf816910f5 0xccc18f887709ae 0xcf40098009001e 0x17d42e581d482d3))) (q (q (w 0x38c445816b02ca 0x5ae35381f281c7 0x1abc71983e90999 0x2ec06e41d59302) (w 0x39e07381a883e7 0x3c4218fc34f0351 0x14342c043338e2a 0x119e2e18f22869f)) (q (w 0x6a2014c0290351 0x30c212431b8636 0x120e3518a2c884b 0x2f2a251c1ef0cb9) (w 0x1a8404c44c18e46 0x6ee0aa81ba8133 0xfda179c69505e5 0x12742a443f78936)))) (q (q (q (w 0xfee2a183fa8937 0x7ca164c33f0591 0x1c7c3d741f3827e 0x44664b8110898b) (w 0xba0c3c6a3030d 0x2fc2d4402f8d52 0x4c62a1813089c7 0x67a272ca971d4d)) (q (w 0x1ab41f8419f952e 0x536702814c87e3 0x35ca035c12300d5 0x1e722a2c72302aa) (w 0x30822a4c7170d9a 0x296a2aac6a914b6 0x16d22acc1690556 0x1a9433e8ae70452))) (q (q (w 0x160600584208ac7 0x14ea2c9c1eb1789 0xe8c0d7453b8e2e 0x3a5416041af8742) (w 0x2dc060889c8b2f 0x1a9c2998e168b33 0x169e00189388b47 0xb7e19782df1109)) (q (w 0xcea2d4c003115d 0x3a4046433b8a5e 0x14be0a98d9281d3 0x369a2d8c78d1cad) (w 0xefc1d545b98a1e 0x381c75c43ab98c6 0x50406f45df80ce 0x250469789308bc3))))) (q (q (q (q (w 0x2c12301c4d509b2 0x5f40f2460f80c2 0x31cc2fc81688c53 0x17e61308719189e) (w 0x2da22c4c05f0b11 0x18e662d8635816a 0x190e4718c5b16d1 0xb4c19483f906e9)) (q (w 0x215c47d82470c86 0x37c2f08bab0242 0x381c4098eb901b6 0x25b435182810a5e) (w 0xe746f28c628c87 0x23c47d823311c6 0x8ce4988643129e 0x32d231cc63911c5))) (q (q (w 0x318a321c7b90d0e 0x25cc62a82f11b86 0x1956169828107f2 0x18e43218ad510ae) (w 0x8cc6cd8df911f6 0x195447d42338d46 0x215c41a86a30c72 0x23c2ef8baa8c87)) (q (w 0x164c12583308cab 0x5e43dc829704ea 0x190c56a80b900ba 0x223c31c82a30caa) (w 0x92e41a82330d46 0x30c46318b951261 0x20d41258df90466 0xb942c981fc8467)))) (q (q (q (w 0x9dc567848314f2 0x2e8404743318932 0x238a119c24b0466 0x135401c82bf18ea) (w 0x1f5464c80688497 0xa6c5e4837b0496 0x253c45786a31242 0x3640a880db1742)) (q (w 0x24c45ff823c8497 0x1f541d384f500a6 0x9dc6088c2f1406 0x215c292824b0d0e) (w 0x4840a8813f1026 0x22bc35180d901b6 0x8cc5d0894f09aa 0xecc0238a028497))) (q (q (w 0x2f345ce81870d0e 0x149426a8121095e 0x253c351813f10ae 0x318c6f3404782aa) (w 0x22bc65a82a516d2 0x8cc598894f09aa 0x190e2e283ea830f 0xa7439383190949)) (q (w 0x11c18581870d0e 0x215c29284d501a6 0x1a8c119824b027e 0x154a023c155129e) (w 0x1e1c3d08bb90ec6 0x8f20c3c799131a 0x30bc50183a709ea 0x2ffc0c384b9091e))))))) (q (q (q (q (q (q (w 0x149426a80471262 0x4fc4a7881310ae 0x22bc090815502a2 0x11e12580af0466) (w 0x61e608868716d5 0x31d4457423d95aa 0x9cc471893109ae 0xe9c5e4877c874f)) (q (w 0x238a1d3c9310466 0xe9c63a848f8c6a 0x8cc457893109ae 0x26643ea43a78496) (w 0xe9c25ccb3116fe 0x7da023c233008e 0xe9e498823309ae 0x1df20fbc1f711f5))) (q (q (w 0x24c40fb8eb91b82 0x15c02687d483ef 0xc638c80308aa7 0x18d606080b70fa9) (w 0x195645782d10225 0x197624b85011405 0xeec28182330ab5 0x15ac54784a51282)) (q (w 0x1a8c447850b051e 0x23ec39383a68ab7 0x11c71a8a790466 0x1294351888f0a06) (w 0x2a3c4a08a030d0e 0x8ac132456b929e 0x19442c786088457 0xd14254822b0c9e)))) (q (q (q (w 0x187c5d9870b133a 0x8ae23987170a6e 0x1acc32d86570559 0xeac35942ad8322) (w 0xab41e184c90c6a 0x2bc15743ab92c6 0x90c4a0837502d6 0xca4115896d07fe)) (q (w 0x156c71186a30546 0x23ec3af88af0cba 0x11d455e422b821a 0x2fc5998e3507fe) (w 0x67c1398941091e 0x8ac47186a91bc2 0x20d4351888f024a 0x19742ad8e230a6e))) (q (q (w 0x15ac2878c4311f6 0x8f406c422b929e 0x253c35181410bc2 0x1c6c5aa8468847b) (w 0x223c29b822b02aa 0x253c32e855b1c46 0x23ea115c23d10ae 0x18d44a08047074e)) (q (w 0x36406f84b9030e 0x253c2b5850f0d46 0x12fc1d588e286eb 0xfe44a08de1092a) (w 0x23ec409832f0a22 0xdd40aa81530aba 0x22bc3af822b12e2 0x19742ad8e230502))))) (q (q (q (q (w 0x8f442b856b129e 0x25b46188a748457 0x22143b889ad0a2a 0xdd647d82d312c6) (w 0x25c43538b831315 0x15942c9831706ea 0x48c25f888f02aa 0x238c41a852f1026)) (q (w 0x8cc4a085310c7a 0x177c06f412385e2 0x32546bb8123062f 0x25045d784950a62) (w 0x8f442b822b0466 0x156c711856b0a1e 0x48e351894f0cba 0x24c424782d51639))) (q (q (w 0x36406f84b9030e 0xc5c45781230d46 0x8f630186b88457 0x36c6fc8b310b11) (w 0x24c458e8122862f 0x120c081833086eb 0xdd2198c6a309be 0x13843c64375862e)) (q (w 0x12540128cdf00d2 0x92c4a08a8f175e 0x154435181510292 0x92e06d822b0246) (w 0x92c47d82d106e9 0x36a1bac317115e 0x2fca1d3ce071d72 0x258c5ff8941043e)))) (q (q (q (w 0x29c2a986af1a16 0x124198819f147a 0x36c1258a791242 0xe9c1ba88e304e6) (w 0x1a8c44783171262 0x92e11581210246 0x11c47d85bb0479 0x250471a84430206)) (q (w 0x123c06182730536 0x48c35188e30c72 0x35da198c22b0496 0xdc45d780c105e2) (w 0x1a8c32a82af1282 0x22bc16880af0246 0x215c09088fb0652 0xdc6198822b0496))) (q (q (w 0x250431a82d50479 0x22bc1b88a93008e 0x8ac12580d30246 0x8f431a40478662) (w 0xecc63143718246 0x27844f884a517fe 0x66439b87a109ea 0x149411984d5028e)) (q (w 0x48416983711282 0x23c47d822b0496 0x215c0918551008e 0xb4411e40478662) (w 0x25044718233115e 0x48c56a80bd0176 0x11c09f88fb026e 0x8c57c41478456)))))) (q (q (q (q (q (w 0x7da0ccc6a31822 0x154406d83170ace 0x8ac023813f0246 0x21142d841f7828e) (w 0x51c44780db062e 0x337c270854d175e 0x4dc0918551092a 0x2a3c351822b008e)) (q (w 0x3492023c1f71282 0x30427741238cda 0x51e1398a94826f 0x7de05b849d1711) (w 0xa74178816d05e9 0x25a115c5eb0536 0xb6c04240978346 0x8f6240853a8467))) (q (q (w 0x9ec2f18bfb1169 0x232c34688b317ce 0x14c45c88950142 0xbb445d806700be) (w 0x232c3468067112a 0x17b2050c8bb0142 0x92e35988a70ebe 0xbd626a80ab1179)) (q (w 0x302a18bc68d0d62 0x14cc18a88bd09ae 0x38ec04f4331917e 0xcc434688bb075a) (w 0x14dc18a8d971196 0xcc645f85330a5a 0xf3a050c0a11239 0x7ec2f588c10416)))) (q (q (q (w 0x16ea1b8c8bb117e 0x300445d86b3164e 0xdd605588bd0d1a 0xdda1d3c7171b41) (w 0x92c45e4377848e 0x1d7c18b88be8757 0x2ac18a43f98372 0x38041fc83ff9196)) (q (w 0xeec25243f987fe 0x11a64ba81c48777 0x2b92087c25d021d 0x19c4074425d889e) (w 0xec603083b081d3 0xcbc09685271701 0x12e61688d3488eb 0x22a2277c1751625))) (q (q (w 0x6e41e745118d3e 0xc5e18b83fe8a2b 0x360c1f188631171 0x22540d182710186) (w 0xf9460143ff87f2 0x22f41fc889510c2 0x14ee1ff83151196 0x1ec44ca85f300fd)) (q (w 0x1fcc3f585e50e92 0x2fdc197881f18be 0x1ff445a81210296 0x14bc5d580df0a52) (w 0x174233883f1182 0x2bc5f380bb0032 0x22f418a88cb0a76 0x231418b88bf07fe))))) (q (q (q (q (w 0xfe444a88cd116e 0x170c0bb81448033 0x5165ca88bc80ff 0x5de1f8870309a1) (w 0x5d445c814507c6 0xf9445d80190d5a 0xfc6430807f18da 0x290a0bbc6ad02ed)) (q (w 0x22e402e81db047e 0x1fc1f2817707c6 0x1a1413d8c7107e2 0x29bc2d086f506be) (w 0x218400d81a3057e 0x1fc63681450032 0x218400d83e51176 0x1fc773401b8032))) (q (q (w 0x30c0a2407f8b86 0x6400d807f18da 0x2f9a03fc8bb10c2 0x1fc2e48ee709de) (w 0x68c00c88610036 0x232c34683aa8037 0x365a03fc01b062a 0x18642a487171866)) (q (w 0x7f45738ad282ef 0x165421d8aba847f 0xc5434f83b3094a 0x22d419b88be86bf) (w 0x36fc1af802f02ee 0x225400c88610b82 0x232c34688bd0036 0x1fc4608579062a)))) (q (q (q (w 0x22ec26b85da8033 0x660558019117a 0x6e18a85ad1195 0x22ec3598df90b75) (w 0x232c34688bd09ae 0x1a3435880ab062a 0x1fe05583151196 0xed446081e90495)) (q (w 0x2e5445d8481054a 0x232c34688bd17ce 0x5de03f80ab062a 0x22ec6b080ad1181) (w 0x2e542dd89950f9a 0x3a6470087eb0fde 0x124c05d8be7107e 0x6446181771192))) (q (q (w 0x232c35e868d117a 0x2b603f80ab062a 0x20fc6d384f508e9 0x2e5405d8be71176) (w 0x1fc05688bf05ea 0xc54465868d0d7a 0x22fa03fc0ab117a 0x174460e40ad862e)) (q (w 0x2841d381431a7a 0x28645d88cb0d1a 0xc944608e910e15 0x91c2dd83730416) (w 0x1de453587fd06ee 0x1f6c090856502a6 0x317c1b883750fca 0x154427a850f103e)))))))) (q (q (q (q (q (q (q (w 0x37e444a41779176 0x22ec6d38be707f2 0x2304305838883d3 0x16ec192820b0e16) (w 0x1f34123837706e6 0x1f943f187fd0ef2 0xdc4090856502a6 0x14dc40f8c5f06ea)) (q (w 0x7a427a81430a1e 0x6446188c90892 0x2b42a8807f119a 0x22ec05583151196) (w 0x50c19880a08287 0x2ac45e831509ae 0x2b42a8807f119a 0x2ac18a88cb1726))) (q (q (w 0x22544318c6080ff 0x50e03f849910c2 0x7a603f84950bb5 0x6e03f84950035) (w 0x15745d281771199 0x37c27a806518be 0x2f9c41f8da70b72 0x6c44a814306b6)) (q (w 0x7a426b88bb08be 0x22f424c88c310c2 0x125418a88cb0d1a 0x6e00c88c900fe) (w 0x369c1da8065080d 0x101c1d985d480cb 0x50c6908ad10372 0x117c0328be71172)))) (q (q (q (w 0x218400d83c3189a 0x22f424b84990032 0x50a00dc07f092a 0xc54465868d17f6) (w 0xe6a0a1c07f092a 0x125418a88cb00ba 0x2e9405088cc82ef 0x19427a8c5f06c2)) (q (w 0x2e5445d8da70b72 0x2f9c05f883f02ee 0x6400d81430176 0xc54465868d117a) (w 0x66056807f092a 0x18a200dce550c79 0x2ac0a2406580c2 0x22fc0ab88cb0d1a))) (q (q (w 0x22ec00c88b5062e 0x1d3c5f3889a80ff 0x22fc00c88b514be 0x232a03fc07f062e) (w 0x6445a8157079e 0x6603f8317117e 0xc203fc7191511 0x1772050c2610b8e)) (q (w 0xb4c056875f0aa2 0x232c60180191166 0x6605588bd062a 0x1aca056c42f0949) (w 0xc54465868d0032 0x50e20e81ce8033 0x343a00cc0ab0031 0xc3c42980ab990e))))) (q (q (q (q (w 0x1a7405541458d3a 0x87c6e540ab861e 0x1a1c3b68189196a 0x2f3414b827f0d02) (w 0x4fc52981211982 0x33840a289350726 0x1c7c18780ab071a 0x1c7c64284f510ee)) (q (w 0x21dc0a2808f061e 0x5160aa808e8157 0x391c50e41779436 0x10da0e7c30b04c2) (w 0x17340478bab1a0e 0x35c11b8a9d039e 0x5dc59781450722 0x2ae13080ab10ee))) (q (q (w 0x2ae0558723011d 0x2e4c06bc2a5043d 0xb1a0a2c9350cf2 0x2de20bbc5d9084a) (w 0x2dbc00c41cf8a6e 0x8de544875e83d3 0x18642bc85bf01a9 0xbbc5be424b8d4a)) (q (w 0x14b420142ef8722 0xc56597801885eb 0x33aa18bc30f0031 0x33aa198c52d0a6e) (w 0x15b42b8850108e6 0xf7c0e14337849e 0x420e1c32b0322 0x1c221adc3f707c2)))) (q (q (q (w 0x67a1afc6a50d9a 0x248a1b8c6710cf2 0xc9c21043738006 0xefc2e98ecc86eb) (w 0x325420d8cd500ba 0x142c64f8531097e 0x2a3c32e8c2f1c0e 0x21a446782cf0032)) (q (w 0x129a1bbc75f092a 0x327c0ea850b0ce6 0x1abc061847f1c0a 0x75624a875f06ee) (w 0xc9a1bbcb731689 0x380447d43898182 0x18cc0ea84951c06 0x23bc26b88ed07da))) (q (q (w 0x310c00c41d589b2 0x1a8c06981868737 0xeae29e8142830f 0xf3e3298ea50c95) (w 0x1b3429e80ed1461 0xf7e6da895881db 0x14f43c943e188aa 0x142c50c43e58d4e)) (q (w 0x1d2c09b842087e3 0x266421043f796fe 0x2dfc6cd8b3107f3 0x24bc6d1801902aa) (w 0x10be16a808487ff 0x366c456800312da 0x368c00c892f127e 0x2ce21ffc3ff129a)))))) (q (q (q (q (q (w 0x24ba224c6a31aee 0x119e6d180191b36 0xa5a249cd9b0031 0xc3c65b89d91902) (w 0x22b416a83e089df 0xffe49783ff08ce 0x1abc163837b1799 0x119e00c82730186)) (q (w 0x1a3c2338d57127d 0x19c733446792b2 0x44418c82a48a1f 0xc6600c84d50a4a) (w 0x149649f86af02ed 0x34c0298b670549 0xb2428785250632 0x640d48467014e))) (q (q (w 0x25341ff88e1125e 0x2141f0893e814f 0x9ec21040d392da 0x3364468890519e6) (w 0xc49f80c3092a 0x23844978eeb01a6 0x34e053894d07fe 0xc664a68ce5127d)) (q (w 0x29744688cf30841 0x19c18c80c3092a 0xffc47080a701a6 0x2dc477c40a7925e) (w 0x1bd43928b1f1066 0x253426a86910352 0x301c49f800312da 0x2d45bf842081a7)))) (q (q (q (w 0x200c2104319817e 0xc642f1827b11a2 0x238449780d312de 0x2f32069c0a707fe) (w 0x1c940e083e1965e 0x6a41fb893f0006 0x6418c8be904e6 0x238449780a701a6)) (q (w 0x4fc30e40a787fe 0x706001896c81a7 0x29c47080d310a9 0x32421040a787fe) (w 0x2d421040d3819e 0x55440180d90e9e 0x24bc1ff88e1014e 0xec43078608814f))) (q (q (w 0x9842e88d5300ca 0x1204391875f00cb 0x1c8c0ab80648633 0xb8c0e240658902) (w 0x1cfa0e2cc090646 0xc6435943b18afe 0xffe21d860887ef 0x171423482730389)) (q (w 0x55c1c18d530c9e 0x34ca233c4810e46 0x1942287c5c507ae 0x676240819d0c62) (w 0x18c4540853100d9 0x55c63183f68a4b 0x854292864e87ef 0x1c8c74a833f06f2))))) (q (q (q (q (w 0xc0a1bcc6af0902 0x1492128c2510706 0x1204327846703d6 0x94439183910d5e) (w 0x53c357872306f2 0x1c2c340846884a3 0x1abc1a1853316b2 0xfdc2ec81c48607)) (q (w 0x55c1d88251042a 0xc0c004814f0d5e 0x1c8c03284810a1e 0x6742e583f6838b) (w 0x71419c833f1a1e 0x19400487230606 0x1502032c4810a1e 0x142c6d3419d84b6))) (q (q (w 0x2c2808da6838b 0xc0e1e9848884a3 0xc0c00283610a89 0x29d2128c3b504a2) (w 0x94469985cb02ae 0x71424081570632 0xafa032c0a700ca 0x36201cc039006e)) (q (w 0xa8c0aa8e01091e 0x38044a041c582ae 0x712181c15704a3 0x13043af406580ca) (w 0x153a032c0a700ca 0x1abc0648b5108fe 0x7162e283088193 0x2c2a184c5d10635)))) (q (q (q (w 0x3a5419f8d0f0bfe 0x3a5218cc4130672 0x68c1c884a1041a 0xd8613085c70b16) (w 0x20e04180af01b1 0x13fc3a48591100e 0x25f44d887f309ea 0x7fc42489330a52)) (q (w 0xc9474a83410686 0x24c4346892b11fe 0xbc40a7882902ae 0xd063918873171e) (w 0x5541a082370d65 0x1a3405387231246 0x8de0ab80651262 0x2dec127834b154d))) (q (q (w 0x29c391823702aa 0x149c4be406580ca 0x25c1bf80ca846f 0x21cc1b082710b8e) (w 0x345c4e489308197 0x29c0658eeb10e6 0xd86603821e8683 0x212417884fd1d35)) (q (w 0x33f408e8bcd1052 0xd841a0801904e6 0x1a343568065124a 0x29c4398d171262) (w 0xd84358411d9266 0x21cc68b89310d1a 0x1c6408e4341924a 0xd844e4411d814e))))))) (q (q (q (q (q (q (w 0x4745de80191dd6 0x29c68b89310196 0x32e032892510e6 0xdec39a8d0d1261) (w 0xafc3408673064a 0x1e7c7a281ad166e 0x52441488731daa 0x47609f88490a4e)) (q (w 0x12540618c1101b5 0x2ce21b0c69b06e6 0x30c16188450ce6 0x2c7c39a821f064a) (w 0xd8629383611262 0x1e7c08e81ad10bd 0x212435683611daa 0x4760a48829027e))) (q (q (w 0x19fc3408b85043d 0xbc1fa87071b02 0xd0c38c82010c32 0x1ab4439811d1266) (w 0x2cbc1bd8b90823b 0x24c21bcc273179a 0xc941b98a530e6a 0x178c1618a5d1266)) (q (w 0x9ec05a827100d2 0x6408e8007001a 0x5240a8882906f2 0x29c35680cb027e) (w 0x1e032892510e6 0x12540618bb71bc1 0x1a6c1b984c50d5e 0x24cc29387351262)))) (q (q (q (w 0x21cc1928343067e 0x20a409f8849124a 0x464150400d8292 0x3b54161827b0f3e) (w 0x20a409f884906c2 0x24c2034c6910292 0x1abc1b9821f163e 0x20a409f884900d2)) (q (w 0x87c6c040698292 0xf1c20c8dd48197 0x32c35484950186 0x249400680691266) (w 0x17642eb8a1c801b 0x9cc16184691daa 0x1abc10f8b9280d3 0xe1c1bd838300d2))) (q (q (w 0x33045e68a791262 0x64139808f0d46 0x29c1a08925001a 0xe8a003c00700ca) (w 0x1a8c25384df0886 0x1f5c5e983e0801b 0x1a613986af0186 0x234427281450235)) (q (w 0x2e4c26a80ab0d46 0x29c00c80690dea 0x315a065c065000e 0xa403381e502f2) (w 0x2f32014c2610ba2 0x1bc327411984e6 0x32d41ff8497023b 0x51641381770222))))) (q (q (q (q (w 0x135429184f50221 0x5120bbc2f10d1a 0x9cc15e82b912ea 0xb0459780b5017e) (w 0xdec2ec874d10ee 0xe1c0bb8383104e 0x9cc09081190616 0x46605a80bf00d2)) (q (w 0x2fc27b8b7f104d 0x32c0148119016a 0x1c053804700d2 0x234408d40698032) (w 0xb1c33c82a48197 0x366c43d80cb0592 0xffc4ba811c8197 0xe1c1c18b2f092e))) (q (q (w 0x1d3465a8b7f14f2 0x17643518bcd0222 0x2fc05a8029113a 0x1a443d82730196) (w 0x640038065014e 0x28bc5e38d508053 0x13ac66f4069871a 0x32e55e8ab10cfe)) (q (w 0xc345978e530c42 0x32fc2078b9900d2 0x254435483431c56 0x32fa088c27310f6) (w 0xc3413987190196 0x69c0cd830b1d2a 0x32e0b38b2f046a 0x4664b884ad1725)))) (q (q (q (w 0xf12065c1110196 0x294c42c8d95024e 0x1abc05789430176 0x165c34684fd057e) (w 0x25c425688371d2a 0xc2c0658b991126 0x44413982f1061a 0x19408c81108197)) (q (w 0x273c0344111814e 0xd0c38c840f1732 0xa406581110d52 0x641398065014e) (w 0x15042e283188053 0xa2034c34308f6 0x62a014c0191982 0x54403b40cb9686))) (q (q (w 0x1a40658219136e 0x19fc19c8d0f1d2a 0x1bac19f81011a2e 0x3a542fe86ef0a36) (w 0xa4140869b0e3e 0x25a034c0a7000e 0x1a42e883cf00ce 0x1c74a8d0f0bfa)) (q (w 0xcfc19c80a70e3e 0x21fc7758db480d3 0x1a203bc0e30612 0x29c19f8077180a) (w 0xa2034c029000e 0x1a4517807797ca 0x24d2034c0a70e3e 0xc49b40978006)))))) (q (q (q (q (q (w 0x1dc0cd8a9c8197 0x29c0038069180a 0x1a418482a080d3 0xa43488007014e) (w 0x1a6296835e800f 0x1de31283dd0261 0xbc41878d13008d 0x4061a98b9081c7)) (q (w 0xdd2088c33f1721 0x11442db411981a6 0xd540d68a6e823b 0x265456241198232) (w 0x4c62f586930f62 0xa7a0a2c2150c11 0x13f427d417784ee 0x69e25f8cdc8317))) (q (q (w 0xeea0d6c58d0031 0x108210cc00b096e 0x18946e842358182 0xa7e11a8d3a84e3) (w 0x34ea150c4490031 0x32c214fc29f016e 0x4fc32242bd817a 0xcd40938b808587)) (q (w 0x125c25d42c98a4e 0x97c1b781308613 0x24a098c9950bd6 0x24e23c846d1a42) (w 0x2be212fc00b170d 0x20aa187ca030886 0x160218cc8ed05f6 0x2ada19ac0150022)))) (q (q (q (w 0x204219cc6250a86 0x4412f43418792 0x141c28b833484bf 0xcd21b7cf1306c3) (w 0x2e0c074437588f2 0x32ba074c66d011a 0xdfe4ab8379935e 0x18dc31d8427009d)) (q (w 0xe1e1da8eaa809f 0x621ddc507133d 0xadc00c430d861a 0x262c2278ab6856f) (w 0x1aea1e2c6a70a86 0x621e4c89f09b2 0x19fc254429b8536 0x38042d443cf8cda))) (q (q (w 0xaf21e9c2891142 0x19942c143e187a2 0x115445243f58bde 0x30b2144c2891b6a) (w 0xfde34f85f51e5a 0x1812115c22b0031 0x6220ec41d0a7a 0x26bc554427784ee)) (q (w 0xc3c08d442792ae 0x1a445ca411b8d46 0x24d46f088d88893 0x11460dc875f05aa) (w 0x119e0dd871b07f5 0x62234c0c119b1 0xa6400c417382e6 0xa7614e80188533))))) (q (q (q (q (w 0x62163c2c70031 0xc2c00c42ff85fe 0xa5e14b80188617 0x6223cc69d0031) (w 0x1a8400c447f8d46 0x5e60bc80188913 0xc8a139c2730031 0xa4c00c43238502)) (q (w 0x9d613a80188527 0x62183c3070031 0x60400c417b82f6 0x6160c280188303) (w 0x620c6c2810319 0x2bb400c448f9406 0x12ee61280188943 0x62260cc2f0031))) (q (q (w 0x29e400c44c5975e 0x13ee599801889d7 0x62287cabf0031 0x2f8400c451b97e2) (w 0x14965e980188a47 0x62297cb6b0031 0xa04604453b961a 0x150663480188503)) (q (w 0x622a2cc2b0031 0x2e7400c455399b6 0x15ae68380188ab7 0x622bfcb310031) (w 0x33ec00c4581996a 0x162632080188b07 0x622c5cdc30031 0x35dc00c40e181c2)))) (q (q (q (w 0x163e4da80188b1b 0x622c8ccc10031 0x38d400c45a994da 0x16c648380188b5b) (w 0x622dbcd2f0031 0x2a3c00c45b99bca 0x175e6e080188b77 0x62047c08f0031)) (q (w 0x1d5c00c45db9c0e 0x177e72f80188bbb 0x622ecc5d90031 0x139400c45e19936) (w 0x1796379801889cb 0x62238c4710031 0x35e400c45ed9ace 0x17ce50980188bdf))) (q (q (w 0x62182c3050031 0x2f3400c41398272 0x17f63a680188beb 0x6204cc0990031) (w 0x2ff400c42b18562 0x91612280188c07 0x6226fc4df0031 0x120c00c420f841e)) (q (w 0x103e20780188907 0x621d4c3a90031 0x7e400c419f833e 0x181632e801883f3) (w 0x620a3c1470031 0x48c00c4047808e 0x22604480188247 0x620ccc1990031))))))))) (q (q (q (q (q (q (q (q (w 0x2ac00c460f9c8a 0xdc61b880188157 0x620bbc1770031 0x3400c4187830e) (w 0x38e0718018801b 0x62277c4ef0031 0x46c00c430f861e 0x1b6421680828033)) (q (w 0x1d244ca8809037a 0x84c3f987eb1ac6 0xc9474a897d03fe 0x24ec0668a891096) (w 0x53c415868d1206 0x21dc5c782f10a3e 0xcdc19889430d7a 0x25040aa81930e46))) (q (q (w 0x2504346809f02ae 0xcd2041c93f02ae 0x24d2066c5090a32 0x29844fd875f0606) (w 0x36208dc93506ca 0xd94530811b084a 0x53e4cc88268237 0x1dca0c9c72109e1)) (q (w 0x11b41ba41bd8262 0xc0e27380f48427 0xa4c255843b0b39 0x1c3a19bc3b90d0e) (w 0x18942e481ab0ea6 0x1a0c33f84c91b7e 0x6ae1eb86ab098e 0xdd627e84911551)))) (q (q (q (w 0xd52216c4951939 0x33cc1f680651b4e 0xfc40644355892a 0xd561aa80c98026) (w 0xa8c6d382ab035d 0x3241aa849519e6 0x11fc25283b50796 0x1254253866b06b6)) (q (w 0x28c27940c987e2 0x32400a852b0f26 0x129c335866d0276 0x3a22051c49507e2) (w 0x11a064c72304c2 0x2dc267413b9c02 0x28c2858501002a 0x29e05388f886ab))) (q (q (w 0x23425483b50469 0xcd42a784cf0a62 0x142c28084950352 0x21ba11ac3550146) (w 0xd5425483b50182 0x14c404684bf099e 0x106a1adc49507a2 0xf440468495136e)) (q (w 0x14c41ad8c95006a 0x22c202435b86aa 0x388c1d0839f0d1a 0xd6c00883570016) (w 0x142c1aa82350902 0x22e051850d0a02 0x28e38283810e1d 0xc2c21c81f900f5))))) (q (q (q (q (w 0xb429d814902a2 0x2dfc02f83b7052e 0x1a344cb41f9830a 0xd5616a8e00846b) (w 0x1a9c366853d0e09 0x234154829c86b7 0xede0a98d7a811b 0xf2e335867b0539)) (q (w 0x14cc0dd84310805 0x17dc2e585948807 0xbdc69543af875e 0x10dc5d5426f84de) (w 0x1ac2202c5d7011e 0x87c49a4439843e 0x1a344a086b90326 0x29820c9c2d50d66))) (q (q (w 0x64c476443b8c26 0x156c34388d7054a 0x1014450869f0536 0x27c49a419391da) (w 0x27e3468b93043e 0x64c18b8941080a 0x356c122440591da 0x117c06d8bab0086)) (q (w 0x32640fc82a5104e 0xc5c20283b3192e 0x23b443b8193061a 0x7e610f86b88327) (w 0x3412122c37906f9 0x261406c43798932 0x266458b854086fb 0x35c35c44058a1a)))) (q (q (q (w 0x64c14a808901af 0x32640a7446d926a 0x124614a8b1c829f 0x10943468c5511ad) (w 0x24d420280d91282 0x21dc0a789230922 0x17641be414f8326 0x24d20a7c10d029e)) (q (w 0x250435c821f1c06 0x1a1c15286b30d1a 0x64c14a84890536 0x4d412081c686fb) (w 0x4f402489351012 0xa5406c80db0282 0x26cc1be82f10326 0x4d6425816d030a))) (q (q (w 0x3640a081f91269 0x4f642582951366 0x177c373809f1281 0xa9409e83bf0132) (w 0xdf409a853b0112 0x181a04fc1930372 0x11c410a81358dce 0x2241df80990bbe)) (q (w 0x5ec29d829d066e 0x26cc06d413d8912 0x162c2eb8437027a 0x34aa04fc09f1142) (w 0x10dc194826d1bf6 0x175c46b829d05e2 0x12242dc817b0b16 0x53c0908193052a)))))) (q (q (q (q (q (w 0x36e44a0413d813e 0x22423688d71c06 0x10fa0fcc1930c1e 0x2024120804b038e) (w 0xa54248893502a6 0x228404f814f0326 0x12e0fc816d027a 0x235c19482af12e5)) (q (w 0x36c05782950732 0x4f40c28826827b 0x40c33c845f1056 0x248c64c8c97054a) (w 0xbc40fc82930096 0x27c0a7819310ee 0x380c06b8934813f 0xa541b283191282))) (q (q (w 0xa5409c825081af 0x4e406b81928273 0x1a1c15289230096 0x12240c9809f0536) (w 0xd2403f8be48097 0x1fe43b813f03d2 0xbc2c285c51211 0xbe1a1811b10ee)) (q (w 0x27e2e882351141 0x11642d28bbf0aad 0x37542bb8653031e 0x10943058937028a) (w 0x13a46d38707121e 0x3cbc2a5878f0d9a 0xd0c08d807f0a3e 0x21dc146802f1272)))) (q (q (q (w 0x1fe38c87810d52 0x3994366819d19d5 0x27c3c0807f16be 0x10ec27e89230052) (w 0x21dc1c1828d1282 0x1aa4041811b0e32 0x5244158121127e 0x28bc1d8407f91da)) (q (w 0x1aa4017807f0107 0x23b449f87190686 0xaec177407f90ee 0xd0c354802f00fe) (w 0x24fc476871910ee 0xb54025815e805f 0x228416a8add1142 0x368c055407f91ae))) (q (q (w 0xbc46b807f11da 0x85c016402f927e 0x2f9203fc1830b3a 0x4d414c409f8416) (w 0x1fc04f81850132 0x104c1ea83a1192e 0x101c34186870d3e 0xc7c22f840d0b96)) (q (w 0x36a03fc3b31932 0x125403f83eb0086 0xecc203840d0b82 0x1fe64c831f08be) (w 0x26641082fd11c5 0x253a04fc4310a39 0x97a055c9411aae 0x27bc2048433088a))))) (q (q (q (q (w 0x1a0c1d9869f0b9e 0x326418f845f092e 0x4d65f280d780fe 0x1a342f28d57187d) (w 0x12c0018047013e 0x24c06b8135192e 0x1a1c24b849500fe 0x1fe1528c99063e)) (q (w 0x2732049c50d012d 0x125c12f40d785f6 0xebc3a241358932 0x1a2209cc67d0d9a) (w 0x1c6469f413d84ee 0x1b8c783850e829f 0x1b1c38089e68307 0x1a342d48046830b))) (q (q (w 0x376a0c9c3510d22 0x64c1e941c78e2e 0x7a629386c48327 0x64e0c983c91145) (w 0x64c1de82891141 0xce01981968327 0x368c0aa815d0bd9 0x65e001842882bb)) (q (w 0xcd20fcc179052d 0xa546da420b8c02 0x9464768217926e 0x65e0cb84d702ba) (w 0x110c2528a8706e1 0x16c212fc60f091e 0x1dac652428984e6 0x32bc4d78bf68527)))) (q (q (q (w 0xaee3498d56854b 0xd6216ac4f51749 0x55c46b42ef8c4e 0xa546e7431982ba) (w 0x1c74286809b0cfe 0x26e10b831911da 0x3a541158b911271 0x13ac4a084f5062a)) (q (w 0x9cc2c880190ab6 0x12c49b868f10ee 0xbb446b401988fe 0x24dc3478019066f) (w 0x12c2a8808f0326 0xa419b401991da 0x136404781930032 0x23b402589370d1e))) (q (q (w 0x61c4d940198aa2 0x1ac219bc0d901be 0x12c49b868f0032 0x2c9c2ed401986ca) (w 0x4342a280d10bba 0xcdc06c89990332 0x24d4530811b1756 0x661b2804b0032)) (q (w 0xe7c2cc83d916a5 0x17f42bf85810116 0x1314301849300fe 0x11443594337892a) (w 0x147463184e106a3 0x16345d58a93062e 0x11fc68280051822 0x16ec2628435092a))))))) (q (q (q (q (q (q (w 0x163a19bc019066e 0xe7c18682ff0606 0x16ec23f86030b1a 0x147217fc2c3098a) (w 0x2d4c27085f3062e 0x7440aa803b0f1a 0x10d4060899901b6 0x64a186c5bb098a)) (q (w 0xefc5d58337011e 0x125418682ff1822 0xcde00c847f098a 0xdf623c858909dd) (w 0x64a1c1c06f080d 0x7940c9435586aa 0xebe63a88d883cb 0x4ea1d8cde911b1))) (q (q (w 0xd7c0a143b38ebe 0x11a0a1c6a7045e 0xef618b835f9726 0xa6a0bdc17b0325) (w 0x220a1e4c6710d0e 0x9dc14e4035806a 0x101630988d487a7 0x154c74a830b0be9)) (q (w 0x10143eb82730186 0x14c02f82fe8853 0xcdc00c83550852 0x10de51580188853) (w 0x2dc06085b7035d 0x10dc1aa886501b6 0x108221bc0190852 0x23921f3c3e7038a)))) (q (q (q (w 0x210426c870901c6 0xdec46a83cb0246 0xbfc6f0802b035a 0x484262830d0542) (w 0x37c66f852109c2 0x16ec24a8a930626 0x1a34369855108fe 0x2bfc1a040e386aa)) (q (w 0x10a421b80e2835b 0xa82071c3370032 0x38c0238317061a 0xcdc2a8808f0032) (w 0x38e02884208033 0x133217fc0c30a49 0x30406d803b0792 0xcde09f82b6861b))) (q (q (w 0xd0633686810535 0xcf40fe8bb10719 0x251421788da86f7 0xbb617688d88793) (w 0xf260c983c91b62 0x10a6346818102e6 0xa5c0b285e1011d 0x10de27b82ec885f)) (q (w 0x642f082730d1a 0x64c14b81650bea 0xdec38a8047085e 0xa5c0b283410be6) (w 0x11a1a0c5f504ea 0xd040c0837d0852 0x5942f085f30032 0x6062fa8273052e))))) (q (q (q (q (w 0xd0602380030031 0xf221bdc2730be9 0xd041bd868d011e 0x10dc0c9437d8032) (w 0x1a341bd837d0b16 0xe2a1a0c0190682 0x1224648818904fe 0x1514210829b016a)) (q (w 0x266406f80d90046 0x60414b8019095e 0xfe20c0c34102aa 0x6040fc85f504ee) (w 0x60619b834102aa 0x266406f80230841 0x7e62b38b928047 0x1c8c1c782750be9))) (q (q (w 0xa5c0c0834102aa 0x60418b83b28303 0xd060aa8b27066f 0x2eac2ed819901c5) (w 0x38e19b83410e46 0x2fe4068c5db01a1 0xc2c257816503a6 0xc6c6a4831483a7)) (q (w 0x6425780d086fb 0x34430189c281a3 0x74c1be81d90722 0x644cc80df01b2) (w 0xcdc07181550616 0x222068c1810682 0x11fc25284a70e4e 0x2364047835481c7)))) (q (q (q (w 0x60418b804701a2 0xc5c27b804681a3 0x3460c0801901a2 0xc5c02384f70031) (w 0xef40c041d38302 0x251427a822a83b3 0x7642b3807f01c6 0x640e98947129a)) (q (w 0x444047847f0616 0x3441398603062a 0x60418b80470d1a 0xc5c6008046811f) (w 0x23c31980290302 0x2eaa00cc01901a2 0x2d405f8421030e 0x3440aa86030bde))) (q (q (w 0x640aa80d90032 0xa602881928033 0x242028c52706e9 0x964251809d0896) (w 0x23e02b815103d6 0x246289847d1c11 0x235204ecc6f0dd1 0x7ea068c8db00fe)) (q (w 0x2352071c2fd09fa 0x74e46c8181873a 0x297401a8b57035d 0x21ac3eb81ae83b3) (w 0x9641c481d884b3 0x7840c941d994ba 0xc5e6d1801883c3 0x3c944d3433783b2)))))) (q (q (q (q (q (w 0x150c5028745069e 0x2a6c1f3434187ca 0x11143284355895e 0x22ac30c8045178e) (w 0x1d12022c5bf0e32 0xdd603c85bf167e 0x17fc32784310159 0x3374336809502d2)) (q (w 0xfb403b8745092a 0x21ec5e3835b06ea 0x196203bc6190e32 0x2562a1821b0cfa) (w 0x2842e384330e8a 0xd6c43d8bc7189e 0x16f2050c6190e32 0xd0c33e84d1070a))) (q (q (w 0x80432c899d068e 0x1a9430c854307ba 0x1dc49240ad8e32 0x28405687451a02) (w 0x21ec30c871906b6 0xe34088831480ef 0x135c52480188143 0xd0c46c8077126a)) (q (w 0x4460338a62815b 0x64c06a816f0ae9 0xc743b387b10222 0x192c2f482110032) (w 0x186405689250b8a 0x21ec5e387190d4a 0xc9404b894f0d1a 0x2134058834702d2)))) (q (q (q (w 0x236403b89350692 0x17e412540ad8686 0xd1c1a180ad128a 0x36fc09c40ad90f6) (w 0x1dc43d85bf008a 0x2b4383867d0cda 0x11638c86190d4a 0x2cfc0188bef0e89)) (q (w 0x1c1c366887b178e 0x1c6430c86a5015a 0x21ec48980a08163 0x159c35287070d02) (w 0x64c1d88193126a 0x1864056887b178e 0x159c02289450e32 0x1dc49a80b10b8a))) (q (q (w 0x2362022c0b10b8e 0x286348807798aa 0x24d44a2807f0acd 0x2c60618522815b) (w 0x12542af83bb0a9d 0x5c54380f681ab 0x4460c380b5017e 0x4ce099812d102d)) (q (w 0x211c09780570fed 0x15c3fa4139902e 0x4e40928129002e 0x3644cc80df016a) (w 0x36200bcb610242 0xd9415581110242 0x48406f801701f6 0x22740968846802f))))) (q (q (q (q (w 0x35ec71f82e680af 0x2ec05f80b500ae 0x20b200bc121002e 0x5c06c4057825e) (w 0xc46b40178242 0x14f42a1833481f7 0xbd419d827e8223 0x1442094c50102aa)) (q (w 0x3fc2da8a830c7e 0xd439181550d56 0x33541d284210556 0xd207fc39f02ce) (w 0xe7c07f812d8b7e 0x57443540ff8842 0x1c8c704413982ae 0xe7c155850b0842))) (q (q (w 0x22c07f8f270782 0xc48f87d481ff 0x3fc41383ad0f3e 0xd207fc3b90f22) (w 0xe941b6863f16c6 0x12041e0839f02ce 0xf04096842101fe 0x3fc1cf84210902)) (q (w 0xe7c096842082df 0x2a0c08e8356825b 0xd40aa85730ae2 0x1c8c1cf8167025a) (w 0x3e208ec16f0842 0x1e441e086090192 0x7b42108139023a 0xe7c15580ff073e)))) (q (q (q (w 0xaac2e3831a8193 0x1e543cf40f9806a 0x180c12c81c50d2e 0xe7c2108827006a) (w 0x3fe3c880c9113a 0x64c34b82d913e1 0xe7c21080f90c06 0x3fc3c880c9113a)) (q (w 0xe7c18f835c81f3 0x326064889d01f2 0x324346849f0069 0x2ce4064c39f01f2) (w 0x209a07cc7d50d36 0x3e63ea80f90006 0x84a07fc5d10325 0x11fc0bb411d8902))) (q (q (w 0x4e62998330825b 0xdc20b7c6a70755 0x1a9419c41778032 0x7b6353841c838b) (w 0x6aa100c47f061d 0xd1c0a741ab8a86 0x84e3638586829f 0x32125c2730b2d)) (q (w 0x6a414f400d82ca 0x23e002808e853f 0x72158c2f90561 0x19ac074401d872e) (w 0x97e00c825e81d3 0x50a144c07f0511 0x4d42604143867a 0x466069811885cf)))))))) (q (q (q (q (q (q (q (w 0x60a137c2cb04dd 0x1a6c04e41838dce 0xab616d82ac813b 0x64a115c6930455) (w 0x95c0c9425584aa 0x5d60ba819284af 0x64a0b9c1730325 0x9840c942498492)) (q (w 0xb2e2e6819284c3 0x64a17ac5c30325 0x17240c9430f8b8e 0x98e13181928637) (w 0x64a126c24d0325 0x19c0c9406380c6 0x17602e819280cf 0x64a02cc0590325))) (q (q (w 0x5e40c9405580aa 0x66e0cd819282f3 0x64a0d1c1a30325 0x1840c9417d82fa) (w 0x72e0e5819280c3 0x64a0e6c1cd0325 0x7740c941a18342 0x76e0ed819283bb)) (q (w 0x64a0f1c1e30325 0x6e40da419383be 0x6c60dc81b0836b 0x6220d9c1b90365) (w 0x6e413241898372 0x6e60dc85d483bf 0x1022132ce0101f1 0x1fc475431d80ce)))) (q (q (q (w 0x1aa4085431f91e2 0x233c0d087d28663 0x19c07f84088673 0xb2c34f859a867b) (w 0xd418781dc86af 0x20a01ac16502ce 0xb8419140838686 0x55439183930722)) (q (w 0xe8c25440f781ee 0x108434f835702ca 0x136466983a50192 0xaac130803482cb) (w 0x98462387d2806b 0x59e07c84210d1a 0x18ba175c2eb01f1 0x3cc151827f0272))) (q (q (w 0xe441f98827035e 0x1f4c0aa872301ee 0x59444e816705d6 0xe8420a833d0f3e) (w 0x1b4c0648421006a 0xb6413240f381f2 0x106c17340f381e6 0x3cc00c82ab082a)) (q (w 0xe842d940c98192 0xe94210861901ce 0x68c15f40e78fb2 0x108418780e681e7) (w 0x3de275818881cf 0x3e602e84110191 0x3a5209cc06703c1 0x5960f08e2d02ea))))) (q (q (q (q (w 0x7f20b3c6af13e9 0xdda0d7c257049a 0xe1a126c7f10f82 0x3fc2054257800a) (w 0x68c5cc426580ce 0xaae02e8baa84ff 0xe606f80390191 0x37c73980290191)) (q (w 0x159c173c2ab02aa 0x112446a88eb0d62 0xb6416782d70d22 0x24a2175c6910d66) (w 0x2bd4498433d972a 0xd760a48c0686af 0xafc72a84191b11 0x7621b6c0c30d5e))) (q (q (w 0x249424a82ab1ae2 0x27fc3f589951552 0x24a4306836d064a 0xd7441480c30d5e) (w 0x5d40ed437191aa 0xf8c06480f906eb 0x3d146c1841104aa 0x23ac06183710346)) (q (w 0x235456e82d705b2 0x6a4491893106ae 0x17406d43578c66 0x4641bbc0c306e3) (w 0x46631981a30822 0xe2412cc74b04b1 0x236424a81550556 0xb3c16c81d50232)))) (q (q (q (w 0xcd208cc4d905ae 0x464359437d8a02 0xe1617583570d22 0xddc1c3c029066d) (w 0xafa1c5c495078e 0x3221c7c1a1019e 0xaac0ec80290e96 0x12541c588d902aa)) (q (w 0xb5c0ea82cf05b2 0xd5c26c838515ba 0x46c46b438585d6 0xe4616b82cf11da) (w 0x13641c283978d66 0xd5e175869106ae 0xbac348821f072d 0x7560ea88ea843f))) (q (q (w 0xd3c25343859b22 0x1abc0618e05072f 0x125434d81a511b2 0xe143488c45073f) (w 0x129a1c2c21f06ae 0x30c70283a186c2 0x1a6c26c88d50d5e 0x18cc1c28da3092a)) (q (w 0x1f210fc21f06ae 0x23621abc6910186 0x83c44e43859b46 0x13b415343a38b6e) (w 0x132c44e8b530a9e 0x21ec1da83ad0446 0x88e24a8cf30d5e 0x1d12153c4b71b4d)))))) (q (q (q (q (q (w 0xe9623f8a510612 0xa9c6a6850901d9 0x1fc54640ed885a 0xeae03380de854f) (w 0xa9c16b82d914ca 0x37a1d2c3a50763 0xee616b83b394ca 0xeee05f80b50191)) (q (w 0x2ce05c80b30191 0x6447782d3054d 0x40c2a040b98762 0x37c1ea83b50b1a) (w 0x19c07f8265081a 0x14ba1dec46f08fe 0xe640c4800d0206 0x183c1bd8273041a))) (q (q (w 0xef405c88d90d52 0x11fc1d2807f10f6 0x40c01140b98762 0xa241cc80b5001a) (w 0x1aa4307837b04e6 0x23bc05c807708fe 0x251434783b10032 0x3ac13e400d80fe)) (q (w 0xf9406182ec8047 0x335c07781c88173 0x1b3418480450186 0x7b428483e50a7a) (w 0xeca075c5470e82 0x6d4077c05d18aa 0x384431e859911b2 0x3ac3a285431c0a)))) (q (q (q (w 0x1a3435384950832 0x3ba075c741129e 0x166446c83510d1a 0x12542a18e050c7a) (w 0x1d044a7868d0d4e 0x89418741b5926a 0x123c33785b5128a 0x14241848619018e)) (q (w 0x3ac0da874503da 0x31e49a86a7092a 0x1a7c4a2822508fd 0x1932075c4951c1a) (w 0x39c1878023035e 0x1a9c37a86190712 0xa41dc86b28047 0x2d4c075802307d2))) (q (q (w 0x12942cc8d471e4e 0x146410c869f08fe 0x31c20984171c1a 0x1a34353849510f6) (w 0x8e49a8741129e 0x5346da82d714c9 0x31c08c8a8c818f 0x1a7c23f8599128a)) (q (w 0x104c20b8e0d0432 0x159c49a894d092a 0x1a7c54640c7924a 0x33424784a70232) (w 0x8c4a684951c22 0x342b38935124a 0x166407788d881cf 0x1d142a18e050c7a))))) (q (q (q (q (w 0x1a3424a80e703da 0x8c0638741129e 0x342b389350d4e 0x150c2288e0081cf) (w 0x3ae49a81ed0e8a 0x38440668235091d 0x8c06380e701d6 0x12543538741129e)) (q (w 0x360068567126a 0x1322011c2d10565 0x21ec2a787450a86 0x2c5c2cc40c787ca) (w 0x14fc1098341069e 0x23bc24a869f10f6 0x3ae2b3893481cf 0x28144e583c5069d))) (q (q (w 0xbdc4a788ef0d36 0x3be24a82f105fa 0x1a6c24a8e11072d 0x19fc3668cde829b) (w 0x6cc16041b58cda 0xdec1cc84fb0b26 0x11fc00c86a904e6 0x1a3406180768367)) (q (w 0x5343a2894f07ca 0x2e203bc4951c22 0x12544a78cdf0d1a 0x90c25c88d88173) (w 0x38144a68de1015e 0x2e41a781950a86 0x21340928077128e 0x12542a385bb1c1a)))) (q (q (q (w 0x23bc23f882d0d4e 0xa9c2b340778032 0x23bc16d8077126a 0x1de0068c8d0032) (w 0x36d416b82d30845 0x1bd42b3807f128a 0x2e64268547126a 0x183a075c07f01d5)) (q (w 0x227416b814d82f2 0x36c05f80b50d66 0x1a3c0338c5511b2 0x5620e4c07f128a) (w 0x8d606d80d900c6 0x9ba13ec3650186 0xca4006882d024a 0x5e42cf829c84df))) (q (q (w 0xca4169826f08fe 0x236411a8599015e 0x434416812504fa 0x7242b3893506ca) (w 0x49600680770172 0x49417882f70541 0x4341b282350182 0x1dc0e48567126a)) (q (w 0x2e6006882d0172 0x3aaa092c26303c9 0x1040e680b519aa 0x19cc08385e304fe) (w 0x95a0e4c34300ce 0x1a1c780827f039a 0x7361a18067136e 0x98e05f81a11ba9))))))) (q (q (w 0x98c06480b501b5 0xb3c46c81c9039a 0x19c00c86910d66 0x36c05a807c8393) (w 0x16ac557407d8d22 0x12340f5840d080e 0x153421e878f00f6 0xed40168151036a)) (w 0x98c06480df1b4e 0x368c46c834303e6 0x25c03381c900fa 0x2d8032)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,2072663),(3,9372085506265330876488),(5,119860593524869),(6,1148541060818665561),(8,119860593524871),(10,119860593524883),(11,100609676443681),(12,1581108),(13,122060220645559),(14,32039854985043498058162180),(15,9408979023553500029150),(16,1040449725517078711),(17,255035295425001063863829135382),(19,67),(20,9195020328),(22,5172608727857774950850920572518440),(23,1148535560240545856),(24,77077913376038258994585776),(25,262464748901864310168371920935),(26,16174571560),(28,855784545252950148),(31,1035941177416278183),(34,9408924972110694588512),(35,16912449588),(37,125908443381812),(39,61146779985817524549330004855967055916),(40,314474552489378214395135647773),(42,110510113611816),(43,8264843959344669401105),(44,79723788017704),(45,936859236700397701),(46,9195003944),(48,110510113595432),(49,9731907624),(50,1013416031312281672),(51,13490004008),(52,9445881510652964200638),(53,386578382959305066761281567924922548912145),(54,135254830145734),(55,1085487370991116421),(57,609136020865038153478327918729),(58,900819988817567798),(59,1148541056724967465),(60,1085494519158989007),(63,1876169),(64,14020088513050473963580),(65,5192928282312693445347946916143266),(66,68725987008568),(67,4422080338314117699579800034803847),(68,14161313844),(69,15101255881),(70,999917328065134644),(71,7121222422058572546181),(72,9445818456958303740061),(73,139103053725792),(74,77077913376038259464462529),(75,139103255052384),(76,9297978754047796494389),(77,9335137992516649533505),(78,77380587633869427754893522),(79,9298167940976811319452),(80,1008906378532102197),(81,77078245480485829779923105),(82,314474552489441284032781615133),(83,131948912115776),(84,1144037465621373086),(85,1135030265761988724),(86,1008923970986836057),(88,9408807852128613974068),(89,10671546500),(92,1148541056724967489),(98,1044949476249731217),(99,77077286110163715327443040),(100,9798992004),(101,139103523487844),(102,131956228079773),(104,100062269603894),(105,1080982120351064196),(106,1139528916715233442),(107,2576175539735826751408600114266141),(112,141304224317492),(113,14020088505352818434077),(114,990892534208200836),(115,77078356084381381319983168),(116,77380661398322226495414472),(117,1031447474332237913),(118,9408825884121255657629),(119,77077286110104332303507485),(120,139102583783488),(121,1040435979809374248),(123,73752887513521443452649513),(124,7932924201695576113192),(125,139102583701558),(126,2576175538829464527169595507990557),(127,132506789158952),(128,1148544910854865071),(130,1026926273995808832),(131,134702926586022),(132,139653278580792),(133,17047003262),(135,1085469776657268881),(136,1148549861341847756),(137,6510272568),(140,69823398691652221006192693),(141,963876435411075158),(142,123709689569481),(143,15237582624166085640230),(145,16845668404),(146,8892375568811239211048),(148,77379554476563870564925613),(149,1040453574143393942),(150,103365100068916),(152,1878069771674361916),(153,711654509541597217),(154,14161658060),(155,118210990178439),(156,1044945625609961512),(157,16911892532),(158,75566940623001156504936500),(161,633902377326455908614127583394),(162,1135037413527748797),(163,968374536339898420),(166,100614239846440),(167,9408965512754818982063),(171,139103321989303),(173,262470492037476332793191841836),(174,139103321989175),(175,125358687567928),(176,77380144848943670346965168),(177,13577312605488510509073),(178,38552297592281173938271068807295442984),(179,118209782366374),(180,140200686117036),(181,140202833797270),(183,9445881515601102069975),(185,95118829191208),(186,95118829854760),(187,116010758881332),(188,90718635196456),(189,125905154768936),(190,125905155432488),(191,15099961385),(192,900819988817649718),(193,5132046386948660105942762339450932),(194,631425893596650097140116676770),(195,83022322901044),(196,1026915284114505769),(197,2535588435190149205523222078160925),(198,1026915284114505781),(201,8560081975006121230376),(202,1148557009375387855),(203,9335079445721493610551),(204,9195003956),(205,100617059360808),(206,77380144830927622167339181),(207,9076897068139576213556),(208,100616522227752),(209,127005875298344),(210,139103322169537),(211,604184563050077046374523355336),(212,1966243),(213,1148544913002586313),(214,1080973871396167761),(215,1085469776657268776),(216,1035927981531652137),(217,77078319195374289580097577),(219,1035927981531652230),(220,1080992019110461481),(221,1148541614467711169),(222,1445724207446794300),(223,13208377720165559361615),(224,131949717749847),(225,38387453520367191903887401),(226,9445881522747994726607),(227,1148550411231813822),(229,91820295004200),(231,9445881516150522241184),(232,12953297046),(233,1008916279908532278),(234,900825486174396480),(235,711654512695975969),(236,968389377733460022),(237,792724804889280552),(238,1044931881714614312),(239,7084346957107567919145),(240,1044926384022028328),(241,1044931881714384936),(242,1044931881580167208),(244,1720444883153936415),(246,1148544363515273416),(248,124825870961239459784966194),(249,106115154305160),(251,140202833797267),(252,123158725107799),(253,1711436585126035516),(254,102266259734690),(256,14765039668),(257,631419243840446821342454792354),(258,125356539838518),(261,9335133495515099644110),(263,13154541620),(265,77078356084380281809150114),(267,125358687567937),(268,119860593139845),(269,9408884439714182652111),(270,1657386790648406055),(271,900789752046493749),(272,86441664311034065799340054),(273,8265109729455904317536),(274,6778429481),(275,13577312605488510771217),(277,604168540982433406965955395636),(279,77077913330993465621053602),(280,1008916280579620928),(281,563003285574262825),(282,8265006123022223065128),(283,14093884498192760291359),(284,1148557009308385505),(285,140204713058509),(286,1148550411231764639),(287,5172618633494152180603390147264674),(290,38388006967746293205024828),(292,106114751782952),(293,74356059173765447081541684),(294,15790984946377372188742),(295,1153054010859167904),(296,125358688436310),(297,77078356160951921304895650),(298,106114751766568),(299,8560325195776761331845),(300,968361889808547894),(302,5192920853160968408155732638793927),(303,120958561304628),(304,132504104607784),(305,1148524020133584936),(306,1085481872896081960),(307,38388006967746293205008432),(308,105565330800681),(309,6778527797),(312,9445881510652964102334),(313,12282388532),(314,12550823988),(315,12013690932),(319,9408879915220948369448),(320,1135011021691519029),(326,77078356160951919358484642),(327,1679539),(328,309519165776233357734404456468),(329,38387896287281850947977286),(330,117653516066873),(331,12617809972),(332,1098981675118133300),(333,134153036513332),(334,134152365310004),(335,1080990919061856388),(336,118210117550132),(338,314474553079768619039928582175),(340,122060220711091),(341,123708011225128),(342,3800344566896372670505),(343,1445689569004937238),(344,1098976174002413629),(346,16376357019),(347,12617777204),(349,68726255525975),(350,118211393142943),(351,104465886920854),(353,14429986975),(355,1107989974219931700),(356,314473645795067565861780054045),(357,132506789388328),(358,118209782218888),(362,547207885371119329798991085599),(367,314473645684265488836488069151),(371,123708011634728),(373,13422485557),(375,631421661876526472489854222494),(377,1711436585125765173),(378,128108608659496),(383,1108003718115483700),(384,9445881489758954471581),(385,995397782834741403),(386,783716505988866100),(387,139100906020916),(388,16376357021),(389,106115557072948),(390,1108003718450700340),(391,132506789404712),(392,3121511),(393,118210453299336),(394,869298643609600052),(395,1581111),(396,1139534415145738326),(397,128108608430120),(398,1044945627757707304),(399,105559827742784),(401,9298010295745312423989),(403,1040449725516660871),(406,105016045478050),(408,135801968304254),(409,1148557007093506231),(410,131956026753228),(411,968389381558698116),(412,58034601211620937035071528),(413,1153045214363123871),(414,1035937873243455575),(418,864796144030818462),(421,1153045214363574432),(423,139103053660256),(426,8523364146483743998084),(427,1008924524165201973),(429,1153061708313092311),(430,118210453495965),(431,16912154676),(432,139104328851662),(433,9371806280889344049310),(438,1035946125218529463),(439,631425893596726664382102642850),(440,10067419176),(441,139102583849032),(442,6494033127949890265128),(443,118209781997608),(444,1099003666826944644),(445,12617965620),(446,1080987620459790540),(447,38388006967746293205286972),(449,72845824317529935047622789),(450,123157516910645),(451,7933045813728787857448),(452,127008023134343),(453,8486470657790394687528),(455,968378385771323432),(456,963823102587248693),(458,5906112553),(461,1148555906574942260),(462,7785422921),(463,1139528916177518646),(464,1139544862251172046),(465,67707778903702215125106740),(467,9408924968812025708745),(468,9408979012556504358964),(469,13490192424),(471,1008906378532290601),(475,15100682373),(477,12282159236),(482,9445881522746920943823),(483,1035946125218472070),(485,16577232948),(486,1153045213423935648),(487,2056388),(489,134151425646644),(493,860288146155643045),(495,131956697071672),(496,118211393167519),(498,140202431144086),(500,1035941177416278150),(501,1035945575865442438),(504,15101173961),(506,911231467592139176660731445293),(507,9335137995816192131278),(509,1153061706769506511),(511,1135037413527888044),(512,631424986976031819071848169606),(513,1148541614467686593),(514,900819989421629494),(519,1148524020133584948),(520,118209782268051),(524,1108003719927357575),(525,932334193106534532),(527,279807395833728110513388732462),(528,131951194325124),(530,100615448461398),(531,314474553079777631738687561757),(533,703177750449056501326776868884),(534,140202162643145),(540,117661166895201),(548,5839069237),(554,15369691337),(557,1085495067304075400),(558,74357940935342691024519315),(559,950370033166598281),(560,96718234826097957221507104),(561,1108005919286091926),(562,8855446083207178076304),(563,1148541614467702977),(564,127008023060615),(570,38387896215218208723443743),(572,16980549684),(575,2007092),(577,12617670708),(580,16443547700),(583,14765670452),(589,135254360244371),(592,1098981675453677620),(594,1802436),(598,1144046804959764569),(605,140200014766132),(606,1013431975908999325),(607,1040455223410835663),(608,14094467124),(610,14430011444),(612,122060220711062),(621,123708883902597),(623,14765154356),(625,118209782218887),(626,9372054009105486102580),(629,134152365383732),(635,8389402711),(637,76171329511625752029921332),(641,134155519410333),(642,9445746396066401747101),(647,1139514621251829812),(650,15100518441),(653,77380661434328480908329012),(663,1098976176351780916),(666,77077913376038260135559344),(669,15235055668),(671,77078356084376432981581986),(672,990880987457028148),(675,17114521759),(676,1148550411634614491),(678,1135030266232430748),(679,8043748802220925706402),(682,77380661380303427321823394),(684,140200551833772),(687,139102650998985),(688,15100444713),(689,631425288912419899384035377314),(691,123158724812887),(692,9445746397716005118153),(693,125357748543540),(701,15436906723),(704,115462210887732),(705,801736402056486964),(710,1098986623591301172),(711,118207835955252),(716,1008924524165496928),(721,1148541614467727495),(723,139103657705574),(724,139103322169396),(726,11946721332),(728,9003038039198166859828),(731,118210989957172),(733,14765711412),(748,125906363392052),(751,120960373522484),(753,1148524020133937302),(755,14765072517),(760,1071984270166614182),(761,16577429556),(762,12617924660),(770,15101288500),(772,1135037413527748780),(775,12282265652),(777,8389402697),(778,16980263069),(779,1103494072315191428),(790,123705863176220),(792,1144045712428351662),(798,122060220809399),(801,72846377778403339872559238),(803,15101255839),(815,127008492937414),(820,15385134060406556999730),(887,1153060608667254972),(901,1153061708313116862),(928,16980304029),(929,3547421),(930,1008926177124515936),(933,14429716627),(948,4685896367175817945126),(956,3547457),(960,77380661380308926490812592),(969,1108007568822427798),(980,3514721),(984,3416421),(985,3449189),(986,3481957),(995,8781695141205171814550),(998,3481969),(999,314467902216666120478404116488),(1000,15237560107816880586802),(1011,1040455223679312073),(1042,609136020754357694537387278470),(1043,963850593599782998),(1058,13221675141),(1084,1148550411231920335),(1086,1153045212618539184),(1102,1008886589873487968),(1107,827480),(1128,13490110597),(1135,1148522920622260288),(1161,5906014249),(1162,864791743903596608),(1164,1008906378532290613),(1195,14093884498193834369118),(1212,1008923977160794176),(1213,1008923976489705526),(1214,1720444885033271358),(1218,963870386419851397),(1225,14093884498192760234015),(1226,3416445),(1227,7785062441),(1228,1310855),(1230,1153061708313116883),(1235,1153061709319864540),(1238,3383679),(1243,134154513096837),(1244,16845971589),(1251,1612349146651205702),(1258,675614717339238430),(1266,64987179143083960426365063),(1269,140200014823583),(1270,1148518522240098454),(1282,1157565308946088000),(1287,160950341060676716899353206806),(1301,14429905032),(1304,7933005284632488460420),(1305,6778716216),(1310,9408663734191759048854),(1316,5906030645),(1317,1044947826982305928),(1320,13758963869),(1321,1144031963700273247),(1322,5906112565),(1325,1148522920622260386),(1326,14429610120),(1330,88521222914112),(1333,3383655),(1337,140204712927420),(1341,9371806280889343991966),(1352,9371810785588952809630),(1353,12953297032),(1356,8892371098750474584199),(1366,14020520895449146540148),(1371,9445881522749001547998),(1377,93091568025198314727579684),(1381,11437260579666835972134),(1387,14020097521899197399100),(1390,458805),(1391,8855464076159572877366),(1393,9445818464106941382829),(1402,8389058613),(1415,1044961022799282309),(1416,105565330546729),(1421,9224480056518695641235),(1422,6510157880),(1423,38388006895680449608409117),(1425,135254830145686),(1428,96718234826099057001496593),(1430,7084252354570109820981),(1436,16376324292),(1439,9445818464106941358256),(1444,1144019871287582878),(1445,9371954918371362455710),(1447,5152341173534926836467689682354326),(1448,118210789040275),(1449,135254360244374),(1456,15100993695),(1462,14093884498192089145375),(1469,9445818456958974943392),(1471,13490192517),(1481,1024088),(1482,7785341001),(1487,633902378211768997221594579055),(1490,314474553190408551085539557407),(1493,15101075592),(1498,118210252169382),(1501,141302345474184),(1511,13134644792563942072388),(1515,8227819848115755081766),(1518,1612349146651205670),(1533,7785160745),(1536,8389320777),(1542,4686035992508094652447),(1551,9297978754048064987190),(1553,9298059818841827450941),(1562,1148541615004549255),(1566,8855301951524280041616),(1570,7785078837),(1571,7785160757),(1577,1144014365272825887),(1578,7785160759),(1579,70125113953013925757911172),(1585,16913301621),(1589,7379517371482253041727),(1597,118210789040263),(1606,434217),(1610,122060220784775),(1623,14020097521898996146236),(1625,1044949476249239685),(1627,9408979022453853921468),(1628,127008492937417),(1630,16913301592),(1642,108312969494662),(1643,631425591586592153365460287678),(1646,9003038048546163638472),(1647,9298258014618626179228),(1650,6510272565),(1655,77078097884006443927306402),(1657,968389382095954055),(1665,8560329699926614810760),(1666,1099003667498467460),(1671,1085473625552068770),(1677,2941239),(1688,122060220588179),(1691,633902378359595187678180262094),(1694,77078319244940828349309135),(1702,140202431144134),(1707,7785422935),(1708,6778445877),(1714,16980386007),(1719,13134604257418516668452),(1727,1153045214564843713),(1728,720949),(1732,74357424376962982666748038),(1736,532533),(1743,1108007568822427783),(1745,450613),(1747,14765596805),(1753,55531243315255),(1754,827448),(1755,6778527799),(1756,8389140535),(1762,9445881521099398504670),(1774,1049465172316979241),(1775,8560329696078257004680),(1776,14899929271),(1787,8892375602350102446216),(1792,1024056),(1794,1108003719927685270),(1798,16376283341),(1800,1148544913002610895),(1803,1108007568553951367),(1805,96717644530285399425548319),(1808,9335137996365948010660),(1810,6778708041),(1814,1040435979809603750),(1832,1108003718585311410),(1848,38388006967746293205024816),(1851,5839069240),(1856,13134604254669603110948),(1862,633902378359595182179548192902),(1866,869299743725289634),(1886,13208377720165357772847),(1893,1035927981732978822),(1898,900820540922560584),(1941,53332152868917),(1942,125908712800453),(1960,1098986073970106534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2740175 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f741678d1b1595 0xc941a1860b11b2 0x834108838d0c96 0x78c0f2818d031e) (w 0x98407f894704ae 0x251401680450e32 0x24d42b3807f00ce 0x23bc03b8019001a)) (q (w 0x304063402d8172 0x5a41a381b7033a 0x1ee38c80450686 0x394452583d9036d) (w 0xc8c29e82e30e8a 0xa341068281045e 0x78c0f2807b071a 0x21ec03380ff0f02))) (q (q (w 0x98402286a70032 0x10640db407b8e32 0x8345cf89c680fb 0x29ac3da8e8107de) (w 0x2b0c4a2875d0ec2 0x76c0f1816d0596 0xe34146828100fa 0x1c64353869110f6)) (q (w 0x20b4077894704c2 0xe2c46c82cf092a 0x1dc006807b124a 0x23bc00c8045005a) (w 0x5d419b40c78172 0x5a41a3807d03b6 0x125413086a7018e 0x1dc006807b0716)))) (q (q (q (w 0x2e44778045005a 0xa42cc8d88818f 0x1ec24a80c700ba 0x23bc03b800d008a) (w 0x3601686a70172 0xfa4147827f0709 0x127424d8e050e8a 0xa42cc80c907ca)) (q (w 0x6403b806700ba 0xb435380b911de 0x15e40be8b0e80f7 0xd5c06d40c785ea) (w 0x39c1a7809c81df 0x12543638a05078a 0x23641bb81d881cf 0x39c4a78af5092a))) (q (q (w 0x64016800d00f6 0x3603b80b911de 0xa42016c09f080d 0x19a203bc2850506) (w 0x255c14987eb0962 0x1ee2bb86930d7a 0x11fc2538aad0535 0x39e11183a28173)) (q (w 0x64006821f12a1 0xdfa0b4c94d11de 0x20b428f894705fa 0xd746f08021129e) (w 0x344a888d9073e 0x12544a688ef0032 0x35640b4807f128a 0x5a400c807f128a))))) (q (q (q (q (w 0xc5c477402191de 0x17fc1c0864e82d3 0x374318825b08f6 0x117c19f8e950a9e) (w 0x18f400d87931a62 0xf441eb80c30d5e 0x2d2c11184a48037 0x8400d83d1027e)) (q (w 0x6e43d800d11de 0x374010cc8d00cd 0x23bc00c80c30036 0x6e06186af16a6) (w 0x129c25285e70c2d 0x36c16180a91696 0x6c24a8de11c0a 0x23bc00686af0186))) (q (q (w 0x6e4778019070a 0x2a60028495070d 0x24d42b380210031 0x592010c8ef0036) (w 0x9240c681fd04f2 0x68c0f181e104aa 0x1dc70041658636 0x1de03d837f050e)) (q (w 0x3fc12b8c5701b5 0x5944a38077129a 0x25c4a7801910f6 0x7cc4268529128a) (w 0x5a446c800d12a2 0x24d42b3807f0042 0x1a444cb88ef0036 0x6ba00dc8ef0032)))) (q (q (q (w 0x860b381e304f2 0x1de4a2826b0035 0x2d405f814d0191 0x1a3c03b8bfb01b6) (w 0x3aa03bc01b128a 0x131203bc0771456 0x16641ab807b877e 0x2362075c0db01d6)) (q (w 0x6c03b814d9b6e 0xfa03bc0eb128a 0x5e414b403f889a 0x125467980e681d7) (w 0x5a624a8d8881cf 0x2ce20bec03b16a5 0xdc0be418f804a 0x1a3c62a801a82fb))) (q (q (w 0x39a0cec07f128a 0x6c0ce88d91b22 0x6760d180f881cf 0x2b740dac47f09c9) (w 0xf1c061819d05b6 0x1dc00d800d0d5e 0x28600d80a1036f 0x2f5c26441c981ce)) (q (w 0x251c15681910786 0xad47968e050d56 0x22742cc8d050b1e 0x72423f84c5031e) (w 0xcac169849500ee 0x254407381b711b2 0xa720dbc01b001a 0x11fc2b5827702f6)))))) (q (q (q (q (q (w 0x17444e80a10393 0x28607381b700ee 0x253c3e7861500ad 0x1344058e010482) (w 0xc9c4a380490052 0x23641698037092a 0x28403b803b18f6 0xee00d800d12a2)) (q (w 0x3dc3074049815a 0x89402f847f04e6 0xec49a80770ace 0x1240a680490afa) (w 0x19c2b3401b8036 0x6c01d893500ee 0x12602e80de8037 0x1360f28ecb03c1))) (q (q (w 0xafc16283db03c5 0xafc0cd81fc80af 0x17e51e8a5b04f2 0x1a3403bc01b0d61) (w 0x12bc04bc097129e 0x2b600d86b48143 0x39e0d1830f03c5 0x178a038c071011d)) (q (w 0x1741ba408f84f6 0x9ec11f80c904aa 0x68c33986850d0e 0x292207bc27f04c6) (w 0x10020dbc0190036 0x1a1410185b50636 0x7ac0fa86270d02 0x3dc13f82630346)))) (q (q (q (w 0x23a07bc3430d4a 0xac4230408f816a 0x78200bc01704e6 0x164092405780ae) (w 0x496222816080b3 0xf1a0b0c6a70519 0x227402e81e501fe 0x83405682d904c6)) (q (w 0x9e40a78d0f03fa 0x23c06185e30d02 0x21ec00c81b711b2 0x253c35380450d1a) (w 0x1143538082815b 0x2b40db88d910f6 0xc540cd824a808b 0x1c0c07440838616))) (q (q (w 0x194c30c80ff071a 0x1bbc21882610c9e 0x2b62fd8161196e 0x8bc13081750325) (w 0x632074c06101fe 0xfec328414f841a 0xfc69841618c3e 0x17407c80c916a2)) (q (w 0x82c4d3403f8052 0x14fc10983610a7a 0xccc1b0809c81f3 0x5d607c84950d8e) (w 0x64e34d81c506dd 0x2c00880150191 0x5740ab88d48017 0x193c6ee81ae8023))))) (q (q (q (q (w 0x168c41240158c92 0xce20dbc6a70a66 0x8b40ef41c584f6 0x14d45718562839b) (w 0xd2403841df8c32 0xcd424580690286 0x119c0dd8403053e 0x6da034c5330352)) (q (w 0x1254036870b089e 0x23c01c40718a66 0xe61a181550556 0xdf20a1c1550725) (w 0x2a0ddc4a71c1a 0x7d6201846703da 0xc8c09481cf0015 0x50c43e824f05c2))) (q (q (w 0x640aa80350602 0x14b42b7403584c2 0x11cc00541298a02 0x9840188b3f0407) (w 0xc630c8549061e 0x2a105c24f0015 0x93c2b684730a02 0x82a106c1551afe)) (q (w 0x2a105cb7b0696 0x2a108c33b0a72 0x5545bd85050122 0x77453d887c8123) (w 0xc3c130814305ce 0x554106824f0422 0x15b4280811c83bb 0x84629b800a841b)))) (q (q (q (w 0x2a106c20d0ae1 0xf3410685370a5a 0x84e02e80c8841b 0x88e13d821f8052) (w 0xa72112c6a9033d 0x33c0a3422d82f2 0x8240f240cf8342 0x163c064805d01d6)) (q (w 0x122418285d301ea 0x33c11281ef02e6 0x12ec06180b105fe 0x1c12058c6a70352) (w 0x13740f840f58246 0x7960a583aa8247 0x3220f8c14b01bd 0xcb40ed4225816e))) (q (q (w 0x19c549422f8572 0x9060338baa847f 0x35340d58a4b0669 0x6ae1eb831b00ce) (w 0xd3410f81af01cd 0x17c43e38e2d016a 0x39e30c830f0346 0x77c10d847d0015)) (q (w 0x1c5c2998dc50cfa 0x25400541df8a92 0x25630c871906b6 0x1c6c01881ab00d1) (w 0xc3c59f80948063 0x1a613087190c32 0xd0c0d18bb501ed 0x3de1db829e812b))))))) (q (q (q (q (q (q (w 0x9d466b82ef0e09 0x6458841ab8d02 0x92600c88ce8437 0x112125c0c3058d) (w 0xd0c47d40458e32 0x64478425591c6 0x1b8c18682a084b7 0xb3c467426f8b76)) (q (w 0x1ae4137827b85ae 0x11a13ec6a70e56 0xcd435883c50d1a 0x295426285bb086a) (w 0x9f40f68495119e 0x335407a427f9492 0xcd40368e17089e 0x16ec21a81c90222))) (q (q (w 0x7b413e827f098a 0x1b207ac4950d4e 0x1a9c2af811101aa 0xf3c69b41118352) (w 0x5bc19a83ad0d4e 0x44465e416f885a 0x101a07ac0f500fe 0x27c518842100aa)) (q (w 0x16dc2ef820f019a 0xcd41d681a9092a 0x30c0be80da813f 0x33607a86a7078e) (w 0x2c605886910461 0x23442668a5d1461 0x5f624a80c300ce 0x3d406686a70352)))) (q (q (q (w 0x3d6283800a819b 0x1a9c11d819504a6 0x40c0c780de832b 0x10d428e82a10192) (w 0x16ec0f68e170392 0x11fc24a86a7098a 0x7b65c988fa8353 0x4c004800f0191)) (q (w 0x7c52a81ec8013 0x1b424a81b7089e 0x9cc116400f8d4e 0x3c1af401381a6) (w 0x6dc036844f003e 0x3e24a86a7019a 0x3e0078d810031 0x8fc56f80e31041))) (q (q (w 0x15ec09e401f80fe 0x27c03f8a310d9a 0x360404fc47f0b6e 0x22c2168111098e) (w 0x2424a86a7001e 0x33662288d4801f 0x3c70b84d9078e 0x34e34884950d4e)) (q (w 0x7d4071c1d511f1 0x3c069800d1b22 0x6a41378ab681a7 0x131c70b83e9089e) (w 0x13209ec6a7092a 0x33540cc807b0ba6 0x12a409e81f70192 0x132c069847f0026))))) (q (q (q (q (w 0x13635384951c2e 0x22c088872b02dd 0x35644ad40d3809a 0xc444e3416f91c6) (w 0xfb446e80d1003e 0x3114088807f02de 0x37c33680a30c16 0x19c05b80c9136e)) (q (w 0x131c1e18e170996 0x3c045803b092a 0x1a9c02680d30d22 0x10b4088809f1bc2) (w 0x1a9c263804d0116 0xe82007c009092a 0x7e34d84951c22 0x13646782d71639))) (q (q (w 0x2954475409f9492 0x3c65c8385013e 0x28e6d188d4813f 0x32e404f803b09b2) (w 0x1c540c9409f801e 0x2640c540d38012 0x29244718adf1042 0x34c3488cb9035a)) (q (w 0x5440908a93018e 0x3c14f805d01be 0x3c14f805d01de 0x13640664099813e) (w 0x1a4465c80990076 0x9ac46d403b801e 0xa7c0638c45119e 0xec00786910062)))) (q (q (q (w 0x5e42d640319bc2 0x1a9c2a3829f0356 0xc4007801f0e56 0x51a01dc0310032) (w 0x4e23f81a30026 0x11fc24a84bf0375 0x3c01880130076 0x3b4528854e801f)) (q (w 0x368c46740138012 0x311447140319b22 0x3c0ca84050d22 0xee3488c450012) (w 0x1f407480b71461 0x7ac01d8b23098e 0x1a9c0188cef008a 0x240078195092a))) (q (q (w 0x311402688d48077 0x32e400780690d22 0x1140068918808b 0x11609e803b8076) (w 0x123c13b845d19bd 0x131c2bd8a310026 0x1254353807f0b6e 0x114004847f032a)) (q (w 0x37a009c00f0076 0xc2402e805902b2 0x72400580c919aa 0xe242628e111c1a) (w 0x1a4187847f092a 0x4c65c800f0076 0xd12009cde10a8e 0xb2c1ff82150286)))))) (q (q (q (q (q (w 0x1b3c0d78161024a 0x187c43c81150e0a 0x65424a81b700e2 0x1a9c036816b0116) (w 0xee00487170416 0x116004830f03bd 0x4c0228de10075 0x4e646800f801e)) (q (w 0xee26c8269001d 0x132c49480af0045 0x7c3a08c6b0266 0x235424a86a70a8e) (w 0x240ca892f0486 0x3c01d893111d6 0x7e00980191bc2 0x7c26380d5008d))) (q (q (w 0x2400984950d4e 0x640078b111c02 0x3a00fcde10026 0x378400f800d075e) (w 0x4c6b2813a803f 0x3e00f800f02fe 0xd84009c0f90139 0x238c38a80ad0d8e)) (q (w 0x125416b82cf119e 0x3c2a1853d0016 0x1c54009401f8012 0x1254363823b0a2e) (w 0x7c56e40138012 0x2c406180f2803f 0x61411d82d70a66 0x150c29e800b0a2e)))) (q (q (q (w 0x8e004869b001e 0x8c004871502e9 0x150c29e800b0476 0x2541b64023801e) (w 0xb5c01188fb04aa 0xdb2011c0090546 0x61401dc0c301e6 0x14f4005869b0a2e)) (q (w 0x241f6800f0a86 0x14cc58e894e808b 0xfb40118045001e 0x145c2dd401f803e) (w 0x3c2a1853d0016 0x89200fc01f008e 0x37a011c1d10432 0x4840eb804580c6))) (q (q (w 0x166309801e809b 0x18e23f84951c19 0x7c346800d0d61 0x7e02c800f0a66) (w 0x2c03184d91226 0x16600785430a7a 0x14f4005891300c5 0x164006801f0a86)) (q (w 0x23aa006c00f0a66 0x1a9c16b827b02fa 0x24c200fc009001a 0x2b7202cc74114a2) (w 0x19c22d401f803e 0x130c016406981fe 0xcdc016c8d11b4e 0x4c49883ad00ce))))) (q (q (q (q (w 0x2c299849500b2 0x3400785430a7a 0x28c1a1803a8027 0xb4064400d801a) (w 0x341d6806714ba 0x2c29980a90046 0x1b4c00785430a7a 0x2cb2006c01f0026)) (q (w 0x3234006401385f2 0x208c0938842801b 0x34031401f8266 0x3c2a1853d0016) (w 0x84208821e801b 0x632007c30f0346 0x87401940218596 0x3e004800e8047))) (q (q (w 0x8a016c2290361 0x47c12681e907ea 0x26b4293860d0aee 0xce39180908047) (w 0xee28c85090015 0x7f202cc4630015 0x24287406d8012 0x1f6004851a80e3)) (q (w 0x106a048c00918ad 0x242c140958012 0x27600480e48133 0x155204fc00908bd) (w 0x2408740a38012 0x2c60048540815b 0x60a063c0090a05 0x2451840cd8012)))) (q (q (q (w 0x356004825e81a7 0x8ba072c00901cd 0x240b240e78012 0x3b600481ae81d3) (w 0x20a00ac0090029 0x2402f40838012 0x26004817c80bf 0x36a028c12700a1)) (q (w 0xf4413240ef843e 0x142c00540f388de 0x2540608e0481f3 0xb141118056812b) (w 0x43e356830f0346 0x16c2a686430189 0x16e2428da7076a 0x87a062c71b0419))) (q (q (w 0x54c0224111816a 0x18402a80c8808b 0x187c571855880ab 0xde40644061838e) (w 0x47e26c801a822b 0x23b2092c5a712c5 0x66c16041278632 0x49e09389408267)) (q (w 0x2392017c02f1285 0x23b209dc8d7001a 0x254209ec8fd001a 0x80a0a3c935001a) (w 0x3ec471416188fa 0x1e603c83f681f7 0x256a07ac51701e9 0x89a0abc94502ae)))))))) (q (q (q (q (q (q (q (w 0x24d20b2c15b083e 0x11544a94127824e 0x340a0b5c929024a 0x3449b416f823a) (w 0x1c46b417592ba 0x344b7400791da 0x44492417d927e 0xc093401191d6)) (q (w 0x23ac03288d48307 0x34f428080f880cb 0x3e607f807f074e 0x37dc54c83b50191) (w 0x10aa0c2c0ff00aa 0x26c093418b89fe 0x50a04dc0971282 0x984391887d06c6))) (q (q (w 0x87c549418d8c8e 0x7720c9c0d9016e 0x1c8c1558143029e 0x380404d414f84c2) (w 0x50a0cac391127e 0x984391818d0502 0xce007800d0066 0x1b4c019827b0d65)) (q (w 0x233a019c00f0d22 0x1a4462288e3034a 0x3e6c88033001e 0xce033831b02dd) (w 0x50e271819d0599 0x5540a18da311c1 0x6540078d9111f2 0x554391820a801f)))) (q (q (q (w 0x3c4b08d9111e6 0x3e3488077032a 0x3ba0a1c39115b9 0x3be0d180c30822) (w 0x1ac2019c7e70065 0x2b7416788d50232 0x3c348803301de 0xb9c46e400f8286)) (q (w 0x3c6c888f3188a 0x3e34880770d22 0x23ec0c28c0100c9 0xc08782e7016a) (w 0x53c46740338142 0xce37a80a10066 0xcc47082e711f1 0x368c0078d910142))) (q (q (w 0xb9c5b088428067 0xed40838f5080cb 0x78c1038915187a 0xb9c022813900ae) (w 0xc6c03386ad0346 0x41c5d588ce820f 0x18cc05082eb00ce 0xcc0078d911b46)) (q (w 0x2d410f81e08067 0x68c072810f0216 0x1c6c01a40b5861e 0xd605a88cf11ca) (w 0x23e4470803912dd 0x41c0ea86b0816b 0xd405a869105ce 0x2840198d910006))))) (q (q (q (q (w 0x389446a4035801e 0x236c0aa80c5016b 0xcc01a88cf11ca 0xce6c8800f0142) (w 0xca01ac1550189 0x3a019c691188a 0xce019807f05d6 0x102c0308c3507d5)) (q (w 0x3fc034871701f2 0xcf2030c0670902 0x21446068965018a 0xb9c06c88dd0166) (w 0x364447981550556 0x12bc0508033024a 0xd52007c691001e 0xf5c234831d076a))) (q (q (w 0x36a019c31b00ce 0x4aa062c0c3033a 0x339400740e5892a 0x5240c941078b42) (w 0x46609f80de821f 0x3be47680ef119d 0x3c348839d1245 0x602095c1070b42)) (q (w 0x1a4409580a9018a 0x368c07785a1001e 0x235a062cd91020e 0x1fc019806701d2) (w 0x41c6d180ef018a 0xf8402c40339b22 0x44406c4059817a 0x2e5447540c581be)))) (q (q (q (w 0x712074cd910d22 0x2ec4f589ed11a2 0x7fc02f40bb919e 0x13fc6d3815b122a) (w 0xbcc0fd86bf09ea 0x17ac47a80270102 0x7202fc3ed063e 0x5c4035818b0246)) (q (w 0x2f3c6b782850516 0x1f6c3f087430f66 0x271c308805f0fca 0x23d40138691037e) (w 0x17ac09088f30aee 0x3394532801315ba 0xfb418f806701be 0x1ae00188fb0066))) (q (q (w 0x1afc0f38221009d 0x20417981fb00be 0x48401988f3004e 0xc7c2f5806701be) (w 0x1afc00e402787da 0xa2c0b887d10316 0x1ecc5e78d6f050a 0x1f943ed87e10e86)) (q (w 0x12d425884b3004e 0x1eec3e581bf00d6 0x360456e81310e8e 0x4c47c88010bd6) (w 0x299403080450c5a 0x2ec4218ce5012e 0xc7c06f85770242 0x23d447e88cf11f6)))))) (q (q (q (q (q (w 0x368c019869111e6 0x3a403383ed0006 0x1a4403a401d9b22 0x159c6c040279b46) (w 0x9e00e802705ce 0x239401a897b1725 0xb9c6728096806b 0x746d18027006a)) (q (w 0x3ec17380aa804f 0x1a44001801d004e 0x3644476401d9b46 0x10e408d4027803a) (w 0xd63488da311ae 0x101a027c01d004e 0x153202fc3eb08ca 0x3140a8805f0666))) (q (q (w 0x13c54983b51b4e 0xbc413821f0c66 0xd941318039011e 0x744a188d7004e) (w 0x212200ec0331b46 0x2cc03a8c0d0892 0x25c0aa82ab01b2 0xc400e869119ca)) (q (w 0x9c2248930804f 0x2c7c41040278006 0xe626a8f2b1082 0x2a4c01c8241012d) (w 0x19c00e80310232 0x311407d4027804e 0x36a013c691004e 0xe607f82570122)))) (q (q (q (w 0xc7c294837f11f2 0x3c03383ed00ca 0x339404b81e50026 0x9c0748033003a) (w 0x13dc04b400f9b22 0x3e013800f05ce 0xc0078d9111f5 0x4e6ab8096801f)) (q (w 0x1a44013800f05ce 0x364401a88ec801f 0xe449f4027801e 0x7cc4158a53084e) (w 0x46c01380671526 0x36444768da311ae 0x3c49c801d0dea 0x1f3401140358066))) (q (q (w 0x1e843d387a90f62 0x369c27a85570f46 0x202423580db084a 0x7cc0a8884b14a6) (w 0x36444768127000e 0x19c06289370242 0x3ec01383ed00fe 0x24e401a89411b46)) (q (w 0x7437a800f1276 0x43c003c0330d22 0x1a6c4db81d8801f 0x1c6d18067092a) (w 0x15446d1869103a6 0x3fc65981d8803b 0x116421388e1092a 0x208442080510a4e))))) (q (q (q (q (w 0xc4033800f0626 0x2374003800d11ca 0x368c00e88e30066 0x208429380a48047) (w 0x47c007804d1082 0x238c01188d50586 0x368c4728031003a 0x3e2a88007001a)) (q (w 0x55405482ab04b1 0x368c00788d90062 0x1abc004400f800e 0x2752004c007001e) (w 0x2d2c04e401d988e 0xdc4702803f022e 0x125406c836d1bc2 0x1abc00680330aa2))) (q (q (w 0x8e003800f0186 0x76c02b8b490041 0x3400281a1071e 0x1c00780c30d5e) (w 0x9e6c888ee8043 0x840b3827901d9 0xf1c00780070342 0x8600780070066)) (q (w 0x1abc0198073043d 0xc6003800f0186 0x9c018810d0041 0x1ac2010c0090046) (w 0x1a440108d9101c6 0x1a4403b40218012 0x72013c0090046 0x30c34880270062)))) (q (q (q (w 0x240118007001e 0x241c5401d8042 0x7400780070066 0x1fc4274007991a) (w 0x1fc4ae40099092 0x26c49f400f9266 0x93c094800a803b 0x121c010c717039e)) (q (w 0x14ec710402382a6 0x9e003817b0596 0xaf400485270ed1 0xcac0c882ad0786) (w 0x16ec07a80d102d6 0x1c00c8b11008e 0x645888b1d0013 0x12b435c4031800e))) (q (q (w 0x64588800d0062 0x2c744754033800e 0x1e40138b110066 0x141c03f80190afa) (w 0x9e00380470b76 0x5ec0e483cb0129 0x1c03d849500fe 0x9c00d86b88067)) (q (w 0x3d40198b110b52 0x1c00c80470b76 0xf7424d80c8804f 0x3a01ac6ab0712) (w 0x2c440068031163a 0x1ae2007c0070032 0x2c4400788f903aa 0x70a007c0070032))))))) (q (q (q (q (q (q (w 0x25444a689470c1a 0x9c00788ef11b2 0x1fc00c857d1622 0x3d401a80330b52) (w 0x125403d80470b76 0x6d2007c007001a 0x3c013c6af0186 0x12a007c007001a)) (q (w 0x1c00780470006 0x3242708d9e801f 0x1ec1e583d30016 0x12a018c0330b76) (w 0x12240184033800e 0x3a018c00702f6 0x18c01840399c02 0x10406d4031800e))) (q (q (w 0x824064802903b6 0x130413a8321077e 0x22414e80c707a6 0x3c3698489052e) (w 0x12a014c00702f6 0x2c44018802903f2 0xa8c007801900fe 0xf4a014c0070072)) (q (w 0x183c068403f800e 0x2e54003817b0afa 0x3c34680310066 0x248c357819e8063) (w 0x6403f85d91daa 0x1c244857d01a2 0x47c0bf80388083 0x10635c80310082)))) (q (q (q (w 0x86c013c007004d 0xc4019800d0082 0x4a019c0070052 0xcc257803902fe) (w 0x3c34680290062 0x4e29382de801f 0xa6003801911d9 0xa72018c0070531)) (q (w 0x1c14b4033800e 0x10600384788073 0x9ca025c00708fd 0x1c13a404d800e) (w 0x1460038306809f 0x128202bc007091d 0x1c25d405f800e 0x19600384c080c3))) (q (q (w 0x13aa035c0070989 0x1c27d4073800e 0x1c6003807080eb 0x14ba03bc00700f9) (w 0x1c1cd4079800e 0x1f6003809880f7 0x163203fc00701c1 0x1c2c74081800e)) (q (w 0x23e00385ac8113 0x16da04ac0070b61 0x1c2c04097800e 0x26e00385ba8133) (w 0x6204ec007056d 0x1c2724019800e 0x2a600385f2814b 0x137a055c0070be9))))) (q (q (q (q (w 0x1c24140bb800e 0x346003840e818b 0x67a070c0070751 0x1c11540e9800e) (w 0x3be003819881db 0xa82083c0070c1d 0x1c023410d800e 0x43e0038176808f)) (q (w 0x61a088c0070259 0x1c3024117800e 0x2c600380b08233 0x23208dc0070401) (w 0x1c066408d800e 0x48e0038178819b 0x5ca06ac00701a9 0x1c17f4127800e))) (q (q (w 0x4ae003837a8253 0x5a075c00701d5 0x1c05c4017800e 0x4b600381b28173) (w 0x20a067c007019d 0x1c12d4083800e 0x4fe00382488273 0x18a0a1c00704dd)) (q (w 0x1c1254063800e 0x2dfc05980d8800f 0x4600889308293 0x51a097c12f1651) (w 0x7ac04341478142 0x27940ac81b1005a 0x442016c13700a6 0xc0c0f782e50312)))) (q (q (q (w 0x14e007809b0112 0x30464a84530059 0x25c23780530192 0x11dc066402d80c6) (w 0x37433d81590062 0xac0028ddd02d2 0xb4682818f00d6 0x125404d850701ea)) (q (w 0x52002c00f0096 0x1b9c0ac862308ee 0x37c03880510dc6 0x3cc68280ef01d6) (w 0x26c07a84950096 0x11dc0ac4053801e 0x43407780cd01be 0xb40608d051bba))) (q (q (w 0x141c07a8053000a 0x3c24a804b0136 0xb67008046800b 0x11d400984d91845) (w 0x40c06f40538d7a 0x3cc68280ef01d6 0x26c01d84950096 0x2c447004087801e)) (q (w 0x34c15482b0819b 0x12c0298013012e 0x4e35e809b09ea 0x210440b868f01ad) (w 0x26c27a8013109e 0x307c56b4013801e 0x14e00782d318c6 0x35e37a8c53046d)))))) (q (q (q (q (q (w 0x26b406b82d31081 0x22400980530fb6 0x7c66f82b509c2 0x26c27a84950096) (w 0x7e06680868027 0x2e404b80d30551 0x1fac08f899511d6 0x22434789930592)) (q (w 0x23c409f88431046 0x337c00982b509c2 0x12c02386bd003e 0x3c04d84f5092a) (w 0x193c05681588027 0x14437380df088e 0x50c08680ef0cbe 0xe2401a861b07ba))) (q (q (w 0x185407a80050d56 0x1624a809b0026 0x25644708db711f1 0x85a002c00f000a) (w 0x144768013801e 0x23bc00d8db2800b 0x3c002894511b2 0x16433d8094800b)) (q (w 0x18c05e88451a0a 0x3c24a804b00d6 0x23b200fc0130037 0x16002801f0036) (w 0xca00fc6f5004d 0x1201ac04b0246 0x23b2009c013003e 0x1bd40028013004e)))) (q (q (q (w 0x21245078828800b 0x23c04b826d11aa 0x20466a80c905e2 0x8d405780c1016e) (w 0x4e00d806b0096 0x36470281030151 0x3240818048804f 0x9c06080b70102)) (q (w 0x26c24a804b0076 0xb4c46a402780d6 0x2dc06480970026 0x6c01382350182) (w 0xb4c34788da8027 0x4c26c86b90d62 0x36d40044013801e 0x392004cb11019a))) (q (q (w 0x26c24a86ab169e 0x2600986f50012 0x235463582af1c35 0x2dc06480971092) (w 0x6c00480af0182 0x1400982431622 0x85c0098b11163a 0x5344a24009801e)) (q (w 0x322004c00f0012 0x19c11a8a5d0182 0x2c4404b801b004e 0x18cc4538db501c6) (w 0x24476800f11e2 0x3c128801f000a 0xba4093806c800b 0x3ac06480890072))))) (q (q (q (q (w 0x31407580c88013 0x1600c80048027 0x32200dc0c30149 0x15c05d813507aa) (w 0x9e0348da704ca 0x11a01dc25d0015 0x13dc00280498006 0xc47d4051800a)) (q (w 0x2dfc081811a80a7 0x23c44bc88a680b3 0x1b6039818880d3 0x20600780cb12b5) (w 0x1600280510141 0x256c00789371aca 0x12bc0404051801e 0x21e700805180a2))) (q (q (w 0x226007813905a6 0x12540458119034d 0x84a04bc00f0096 0x52c0f8874b1332) (w 0x22400f88da8143 0x2ca00fc00f126e 0x17606c80df00ba 0x22627a8ba5109d)) (q (w 0x20bc06a8b6105f6 0x21c16980c711b6 0x12c028868d0272 0x7e007801f000a) (w 0x22c00840519b6a 0x5fc05040118aa2 0x15942278014810f 0x37c0468145009e)))) (q (q (q (w 0x11cc29880eb006a 0x337468280250056 0x26c0358063012e 0x2a4400440158232) (w 0x33c35780070252 0x146b28046800f 0x12c24a80148013 0x3c369817f0116)) (q (w 0x1a00ac0050012 0x5402840078032 0x5414a8028802b 0xb4c470401580a2) (w 0x64323800711f2 0x14028817f0dea 0x17200ac015127e 0x60c02340258282))) (q (q (w 0x45202ec4af0aa2 0x26640a480d9022e 0x3c025814101be 0x1ae00c884280c7) (w 0xce007806d0065 0x4641f8803b04c9 0x3c0bf80ff0902 0x19c5dd80268077)) (q (w 0x124369803b0902 0xee002802782fe 0x5400f82d30169 0x1b600a80510076) (w 0x341408a80bf021d 0x13401a804b004e 0x14400a800f02fe 0x23aa036c06d000a))))))))) (q (q (q (q (q (q (w 0x17401d80191802 0x54028806d000a 0x17616980508077 0x35415882d510a9) (w 0x174470804d00c6 0x12c00f868f0382 0x17601d8015000a 0x5402e8e25014d)) (q (w 0x57a00ac01f0076 0x7e00780050116 0x359400781971245 0x7c0078205000a) (w 0x6a00fce01008e 0x57c02086f50d5e 0x6e016800f003e 0x25f43ff851f01ed))) (q (q (w 0x1de44d688dd025e 0xcbc3f287db048a 0x208460f8841195e 0x191c00a863311b6) (w 0xb4c00786d3000a 0x1400d80870012 0x2432380068013 0xa54002817f0dea)) (q (w 0xdac12240078036 0x99a004c0151ce2 0xd9c00a800906d2 0x57446d40098012) (w 0x15444ad88f102ae 0xfb4008401b801e 0x229a008c005000e 0x54319801101c6)))) (q (q (q (w 0x6400380050036 0x1ac404581d48023 0x1c008868d000a 0x3c09c4011802a) (w 0xa400c80108037 0x460248007800e 0x31c4208c1f0549 0x5446d804b004a)) (q (w 0x5fc00886d3000e 0x3c02882d3000a 0xac404480d4803f 0x1a34003804b004a) (w 0x144002817f0022 0xee007801f009a 0xa9442881a31c59 0x9406382b100ea))) (q (q (w 0x1b4c00380150096 0x1341b2800502fe 0x4401d8009003e 0x48407e400980a2) (w 0x31c04e88431046 0x440038015004a 0x24002805102fe 0x6c09f80190096)) (q (w 0x1aa00fc2f10012 0x1f6c4d68b6d004a 0x1c09f801f195e 0x6c002817f0022) (w 0x1e00a800900a2 0x1d415f81cb01b5 0x12c0638915011e 0x1b4c00c804d006a))))) (q (q (q (q (w 0x14028817f0022 0x4a002c0070012 0x318c62a40078106 0x1400781750006) (w 0x4ea004c00f11b6 0x4600480051b6e 0x22009c0470006 0x12c06340159b6a)) (q (w 0x31c4bd86b08037 0x12c25780130d26 0x5416980110012 0x19e42b28056803f) (w 0xc94305870f0e16 0x1ffc123812f0c6e 0x54c29b87730f96 0x2b7c06f800b0262))) (q (q (w 0x9c03383f111c2 0x14007811911ca 0x1ec15d8147016a 0x239400f8821183e) (w 0x1b4c1b2801505a6 0x1400880090026 0x32403d8b1a8013 0xeec19880e88027)) (q (w 0x1340258035020e 0x260048365000a 0x1aa402683530265 0x1aa40258012802b) (w 0x49c073805e8027 0xb1416080370ab2 0xd403e80130342 0x54354804d0096)))) (q (q (q (w 0x2c08e8dde8027 0x46418d806707e2 0x32401b80e6802b 0x134025803f0062) (w 0x9e00c88fc803f 0x1a2018c0050012 0xc400685510012 0x23b201bc019001e)) (q (w 0x116a01dc009020a 0x157400580bb00aa 0x3fc10685370a5a 0x23bc475871701f2) (w 0xdc05380190012 0xc4006802f0006 0xba01fc0050012 0xc4004800d172a))) (q (q (w 0xc631803f000a 0xc4004800d005e 0xe201fc005001e 0x4c46b782f102da) (w 0xd6201cc5eb0f62 0x13c38287090c56 0x15a427a80ed0cf6 0x592020c5370096)) (q (w 0xc8430582dd02c6 0x3b4039845709f2 0x1a1c021803d0156 0x1042b280570162) (w 0xe43dd87cb1d7a 0x200422085370aee 0x47400588f3130a 0x36c06f804500f6)))))) (q (q (q (q (q (w 0xfc408c8025002a 0x34000804b00ce 0x208c34788f5119e 0x2447885eb0036) (w 0x14c07888eb001e 0xdc00488ef11da 0x64018800d007e 0xc4006803a8003)) (q (w 0x600c800f0002 0xb1446f8127003d 0x1aa400481a31c5a 0x1a004c04d006a) (w 0x242bd801301a2 0x3c01880010d52 0x12b45888a328003 0x42c4b78019020e))) (q (q (w 0x14007895d12a2 0x3404040078002 0x645888db48013 0x2600080070012) (w 0x14007808502e9 0x2c4400281471b6a 0x2600c80010012 0x16bc02d807f1d19)) (q (w 0x1bc1c18159081a 0x369c4dc84970206 0x248c160809916fe 0x30c08b8559127e) (w 0xcc039802b017e 0x184095810701d2 0x1aa4026804b0032 0x8cc00040138002)))) (q (q (q (w 0x56402d80a6802b 0x54475807900b2 0x12bc0a38003008e 0x2fc09580610026) (w 0x12c00c80e90066 0x2402680070d52 0x422003c0050002 0x14003800982fe)) (q (w 0x12f2009c00f0002 0x4641f8811d0422 0x58401040158296 0x4640a58015125e) (w 0x746dc813c802b 0x64003855111ae 0x115a00dc005001a 0x18241fe864f039a))) (q (q (w 0x34f44ce834500ca 0x8c11e81c70c3e 0x14dc08e80190e2e 0x408c83f10016) (w 0x6c00183df001e 0x4009800702fe 0x36dc46a4003801e 0x6400188eb124e)) (q (w 0x15941384003801e 0x136c03c8559025a 0x35401980730126 0x34001804d020e) (w 0x4c2a880150096 0xe52001c001000e 0x40028951095a 0xe52003c005004e))))) (q (q (q (q (w 0x4001800b823e 0x34712802e8027 0xc0098139000e 0x5f2003c00f000a) (w 0xe5447c4013800a 0x4009801909a6 0x1e0018007129a 0x4008817f1ced)) (q (w 0x41a009c0070006 0x8200ac0050216 0x58406a80a30aba 0x1c5c026811900e6) (w 0x1c00980150096 0x6e00280268027 0x4e400c8e250279 0xc0098005001e))) (q (q (w 0x4c73b817c8027 0x14001800702fe 0x44c00840038002 0x1400082db028e) (w 0x25412b8090800f 0xdcc0708b1b013e 0x1aa4026804b0d8e 0x6e42bd8015001a)) (q (w 0x400780030c66 0x416d85a1005a 0x4ac08080708023 0x340268047024a) (w 0x5c15881bc8027 0x134025800302ea 0x14007800105b6 0x51c0088013010a)))) (q (q (q (w 0x14003801505b6 0x1400480078002 0x8e2004c00f0002 0x14540234011801e) (w 0xc00086330022 0x5d2001c009000e 0x2003c005001e 0x3ea004c0030016)) (q (w 0x11c6b2800f032e 0x1c0bf8db48017 0x2a003c0090002 0x1c00180091802) (w 0x1c4c03b8a728007 0x14540004007808e 0xc0048015000e 0x1a3c6ab81468007))) (q (w 0x4e400d800d0052 0x158400780050006 0x400181390d1e 0x1e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h59 h60 h64 h74 h76 h92 h106 h108 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2740175 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3903,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1077 21),Z1854,Z2796⟩,⟨⟨Z308,Z4003,Z308,Z308⟩,Z1288,Z2054,(R u121 Z2941 121)⟩,⟨⟨Z697,Z4080,Z697,Z697⟩,Z1529,(R u106 Z2356 106),Z3247⟩,⟨Z927,Z1642,(R Z2562 u52 52),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1132 21),(R u101 Z1898 101),Z2841⟩,⟨⟨Z429,Z4024,Z429,Z429⟩,(R (R Z1340 u74 74) u92 92),(R u106 Z2160 106),(R u121 Z2981 121)⟩,⟨⟨Z777,Z4102,Z777,Z777⟩,Z1550,Z2385,Z3306⟩,⟨Z970,(R u101 (R u65 Z1698 65) 101),Z2594,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,Z1958,Z2889⟩,⟨⟨(R u76 Z547 76),Z4042,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1389 u92 92),Z2213,(R u57 Z3112 57)⟩,⟨⟨(R u76 Z810 76),Z4131,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1585,Z2424,Z3385⟩,⟨(R Z1012 u52 52),Z1761,Z2676,Z3791⟩⟩,⟨⟨⟨Z183,Z3984,Z183,Z183⟩,Z1226,Z2025,(R u57 Z2925 57)⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3198⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4150,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1604,Z2471,Z3568⟩,⟨(R Z1039 u92 92),Z1810,(R u101 (R u85 Z2736 85) 101),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R Z1868 u108 108),Z2804⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1299,Z2058,(R u121 Z2945 121)⟩,⟨⟨(R Z720 u74 74),Z4086,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1536,(R u106 Z2362 106),Z3260⟩,⟨Z932,Z1652,Z2566,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R u37 Z1911 37),Z2851⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1347,(R (R u106 (R Z2167 u74 74) 106) u108 108),(R u121 Z3038 121)⟩,⟨⟨Z785,Z4107,Z785,Z785⟩,Z1559,Z2401,(R Z3315 u124 124)⟩,⟨Z980,Z1728,Z2624,Z3762⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,Z1213,(R u101 Z1987 101),Z2906⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,Z1393,(R Z2218 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z815 76),Z4135,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1589,Z2428,Z3467⟩,⟨Z1016,Z1774,Z2683,Z3826⟩⟩,⟨⟨⟨Z190,Z3988,Z190,Z190⟩,Z1231,Z2030,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z647,Z4066,Z647,Z647⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3205⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4159,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1611,(R Z2482 u108 108),Z3575⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1814,Z2753,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R Z352 u69 69),Z4015,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1313,(R u57 Z2076 57),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z749,Z4090,Z749,Z749⟩,Z1540,Z2369,Z3292⟩,⟨Z945,(R Z1657 u92 92),Z2583,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3956,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u101 Z1933 101),Z2858⟩,⟨⟨Z531,Z4033,Z531,Z531⟩,(R Z1365 u59 59),Z2172,(R (R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z792,Z4112,Z792,Z792⟩,Z1566,Z2413,Z3325⟩,⟨Z984,Z1751,Z2639,Z3776⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3974,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1217,(R u101 Z1998 101),Z2910⟩,⟨⟨Z564,Z4051,Z564,Z564⟩,Z1399,Z2222,Z3155⟩,⟨⟨(R u76 Z820 76),Z4140,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1596,Z2435,Z3510⟩,⟨Z1022,Z1796,Z2692,Z3833⟩⟩,⟨⟨⟨Z285,Z3993,Z285,Z285⟩,(R u57 Z1245 57),Z2044,(R u121 Z2933 121)⟩,⟨⟨(R Z665 u69 69),Z4071,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1500,(R u101 Z2322 101),Z3209⟩,⟨⟨Z903,Z4167,Z903,Z903⟩,(R Z1629 u64 64),(R Z2486 u108 108),Z3614⟩,⟨(R u85 Z1064 85),Z1822,Z2770,Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z1128,(R u101 Z1892 101),Z2837⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,(R Z1336 u92 92),(R u121 (R u106 Z2100 106) 121),(R u121 Z2977 121)⟩,⟨⟨Z761,Z4096,Z761,Z761⟩,Z1544,(R u106 Z2373 106),Z3299⟩,⟨Z959,(R u37 (R u1 Z1672 1) 37),Z2590,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3961,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u76 Z543 76),Z4037,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1384,(R Z2193 u59 59),(R (R (R u60 (R (R Z3077 u52 52) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z805,Z4126,Z805,Z805⟩,Z1580,Z2417,Z3335⟩,⟨Z989,(R u106 Z1755 106),Z2644,Z3784⟩⟩,⟨⟨⟨Z179,Z3980,Z179,Z179⟩,Z1222,Z2011,(R u57 Z2917 57)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4056,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,(R u60 Z1409 60),(R u60 Z2240 60),(R Z3181 u64 64)⟩,⟨⟨Z827,Z4144,Z827,Z827⟩,Z1600,(R Z2460 u64 64),Z3524⟩,⟨Z1034,Z1800,(R Z2698 u124 124),Z3868⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1274 121),Z2048,(R u121 Z2937 121)⟩,⟨⟨(R Z670 u69 69),Z4075,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,Z2339,(R (R Z3233 u59 59) u64 64)⟩,⟨Z923,Z1634,(R u121 Z2516 121),Z3619⟩,⟨(R u85 Z1069 85),(R Z1844 u52 52),Z2792,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z1860,Z2797⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,Z1289,Z2055,(R u121 Z2942 121)⟩,⟨⟨Z713,Z4083,Z713,Z713⟩,Z1530,Z2358,Z3257⟩,⟨Z928,Z1646,(R Z2563 u52 52),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u101 Z1901 101),Z2842⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R (R u106 Z2164 106) u108 108),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z779,Z4104,Z779,Z779⟩,Z1551,Z2388,Z3310⟩,⟨Z971,(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3966,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,(R u37 Z1974 37),Z2898⟩,⟨⟨(R u76 Z548 76),Z4043,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1390 u92 92),Z2214,(R u57 Z3117 57)⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1586,Z2425,Z3410⟩,⟨(R Z1013 u52 52),Z1765,Z2677,Z3792⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3985,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1227,Z2027,(R u57 Z2926 57)⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,(R u85 Z1478 85),(R u101 Z2307 101),Z3200⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4152,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1605,Z2476,Z3570⟩,⟨(R Z1040 u92 92),Z1811,(R u101 (R u85 Z2742 85) 101),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R Z1869 u108 108),Z2806⟩,⟨⟨Z335,Z4010,Z335,Z335⟩,Z1302,Z2060,Z2946⟩,⟨⟨(R Z723 u74 74),Z4087,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1537,(R u106 Z2366 106),Z3261⟩,⟨Z933,(R Z1653 u92 92),(R Z2567 u52 52),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u37 Z1912 37),Z2852⟩,⟨⟨(R Z455 u74 74),Z4029,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1349,(R u106 (R Z2168 u74 74) 106),(R u121 Z3039 121)⟩,⟨⟨Z786,Z4108,Z786,Z786⟩,Z1560,Z2409,(R Z3316 u124 124)⟩,⟨Z981,(R Z1734 u42 42),Z2626,Z3763⟩⟩,⟨⟨⟨Z160,Z3971,Z160,Z160⟩,Z1214,(R u101 Z1988 101),Z2907⟩,⟨⟨Z555,Z4048,Z555,Z555⟩,Z1395,(R Z2219 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z816 76),Z4136,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1591,Z2430,Z3501⟩,⟨Z1018,Z1782,Z2685,Z3827⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,Z1232,Z2031,(R u121 Z2930 121)⟩,⟨⟨Z650,Z4067,Z650,Z650⟩,(R u85 Z1488 85),(R u101 Z2316 101),Z3206⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4161,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1617,(R Z2483 u108 108),Z3577⟩,⟨(R u85 Z1060 85),Z1817,Z2764,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1110 85),(R u101 Z1889 101),Z2814⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,Z1319,(R u57 Z2080 57),(R u57 Z2951 57)⟩,⟨⟨Z750,Z4092,Z750,Z750⟩,Z1541,Z2370,Z3293⟩,⟨Z954,(R Z1658 u92 92),Z2586,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3957,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u101 Z1934 101),Z2859⟩,⟨⟨(R u76 Z539 76),Z4034,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1366 u59 59),Z2175,(R (R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z793,Z4113,Z793,Z793⟩,Z1569,Z2414,Z3328⟩,⟨Z985,(R u106 Z1752 106),Z2641,Z3778⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3976,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1218,(R u101 Z1999 101),Z2911⟩,⟨⟨(R u76 Z596 76),Z4052,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u60 Z1401 60),Z2228,Z3158⟩,⟨⟨(R u76 Z821 76),Z4141,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1597,Z2457,Z3512⟩,⟨Z1027,Z1797,(R Z2694 u124 124),Z3835⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,(R u121 Z1265 121),Z2045,(R u121 Z2934 121)⟩,⟨⟨(R Z666 u69 69),Z4072,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,Z2325,Z3210⟩,⟨Z920,(R Z1630 u64 64),(R Z2487 u108 108),Z3615⟩,⟨(R u85 Z1065 85),(R Z1839 u52 52),Z2771,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u101 Z1894 101),Z2838⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,(R (R Z1337 u74 74) u92 92),(R u121 Z2102 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z772,Z4099,Z772,Z772⟩,Z1545,(R u106 Z2374 106),Z3300⟩,⟨Z967,(R u37 (R u1 Z1677 1) 37),Z2591,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R u101 Z1939 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u76 Z544 76),Z4038,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1386,(R Z2194 u59 59),Z3105⟩,⟨⟨Z806,Z4127,Z806,Z806⟩,Z1582,Z2418,Z3337⟩,⟨Z990,(R u106 Z1756 106),Z2645,Z3786⟩⟩,⟨⟨⟨Z180,Z3981,Z180,Z180⟩,Z1223,Z2016,(R u57 Z2918 57)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4057,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,(R u60 Z1412 60),Z2276,(R Z3182 u64 64)⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,Z1601,(R Z2461 u64 64),Z3525⟩,⟨(R Z1036 u92 92),Z1801,(R Z2699 u124 124),Z3873⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4000,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1277 121),Z2049,(R u121 Z2938 121)⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,Z1516,Z2343,(R (R Z3234 u59 59) u64 64)⟩,⟨Z924,Z1635,Z2537,Z3620⟩,⟨(R u85 Z1073 85),Z1845,Z2793,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R Z1865 u108 108),Z2802⟩,⟨⟨(R Z323 u5 5),Z4006,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1290,Z2056,(R u121 Z2943 121)⟩,⟨⟨(R Z718 u74 74),Z4084,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1532,Z2359,Z3258⟩,⟨Z929,Z1647,(R Z2564 u52 52),Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1342,(R (R u106 (R Z2165 u74 74) 106) u108 108),(R u121 Z3036 121)⟩,⟨⟨Z780,Z4105,Z780,Z780⟩,Z1553,Z2389,(R Z3311 u124 124)⟩,⟨Z972,(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u52 52) u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3967,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R u101 Z1985 101),Z2903⟩,⟨⟨Z550,Z4044,Z550,Z550⟩,(R Z1391 u92 92),Z2216,(R u57 Z3118 57)⟩,⟨⟨Z813,Z4133,Z813,Z813⟩,Z1587,Z2426,Z3458⟩,⟨(R Z1014 u52 52),Z1770,Z2679,Z3820⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3986,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1229,Z2028,(R u57 Z2927 57)⟩,⟨⟨Z621,Z4064,Z621,Z621⟩,(R u85 Z1481 85),(R u101 Z2310 101),Z3203⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4153,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1606,Z2477,Z3572⟩,⟨(R Z1041 u92 92),Z1812,(R u101 (R u85 Z2745 85) 101),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R Z1870 u108 108),Z2811⟩,⟨⟨Z343,Z4013,Z343,Z343⟩,Z1310,Z2061,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,Z1538,(R u106 Z2367 106),Z3262⟩,⟨Z934,(R Z1654 u92 92),Z2577,Z3665⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3952,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1158 85),(R u37 Z1913 37),Z2855⟩,⟨⟨Z465,Z4030,Z465,Z465⟩,(R Z1363 u59 59),(R (R u106 (R Z2169 u74 74) 106) u108 108),(R u121 Z3040 121)⟩,⟨⟨Z787,Z4109,Z787,Z787⟩,Z1562,Z2411,Z3321⟩,⟨Z982,(R u106 Z1749 106),Z2627,Z3764⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3972,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1215,(R u101 Z1995 101),Z2908⟩,⟨⟨Z556,Z4049,Z556,Z556⟩,Z1396,(R Z2220 u108 108),(R u121 Z3143 121)⟩,⟨⟨Z818,Z4137,Z818,Z818⟩,Z1592,Z2432,Z3508⟩,⟨Z1019,Z1785,Z2686,Z3829⟩⟩,⟨⟨⟨Z262,Z3991,Z262,Z262⟩,Z1235,Z2042,(R u121 Z2931 121)⟩,⟨⟨Z651,Z4069,Z651,Z651⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3207⟩,⟨⟨Z883,Z4163,Z883,Z883⟩,Z1627,(R Z2484 u108 108),Z3578⟩,⟨(R u85 Z1061 85),Z1818,Z2765,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u101 Z1890 101),Z2815⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,Z1332,(R u121 (R u106 Z2093 106) 121),(R u57 Z2953 57)⟩,⟨⟨Z756,Z4094,Z756,Z756⟩,Z1542,Z2371,Z3294⟩,⟨Z956,Z1659,Z2588,Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),(R u101 Z1936 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u76 Z541 76),Z4035,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1367 u59 59),Z2179,(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z797,Z4124,Z797,Z797⟩,Z1572,Z2415,Z3331⟩,⟨Z986,(R u106 Z1753 106),Z2642,Z3780⟩⟩,⟨⟨⟨Z177,Z3977,Z177,Z177⟩,Z1219,(R u101 Z2000 101),(R u57 Z2915 57)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4053,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,(R u60 Z1403 60),(R u60 Z2229 60),(R Z3179 u64 64)⟩,⟨⟨(R u76 Z822 76),Z4142,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1598,(R Z2458 u64 64),Z3515⟩,⟨Z1028,Z1798,(R Z2695 u124 124),Z3854⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,(R u121 Z1268 121),Z2046,(R u121 Z2935 121)⟩,⟨⟨(R Z668 u69 69),Z4073,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1510,Z2329,Z3211⟩,⟨Z921,(R Z1631 u64 64),Z2488,Z3616⟩,⟨(R u85 Z1066 85),(R Z1842 u52 52),Z2790,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2839⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,(R (R Z1338 u74 74) u92 92),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,Z1546,Z2379,Z3304⟩,⟨Z968,(R u37 (R u1 Z1678 1) 37),Z2592,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3963,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R u101 Z1940 101),Z2886⟩,⟨⟨(R u76 Z545 76),Z4040,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1387,(R Z2195 u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z808 76),Z4128,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1583,Z2420,Z3339⟩,⟨Z997,Z1757,Z2646,Z3787⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3982,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1224,Z2019,(R u57 Z2923 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4058,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1447,(R u37 Z2281 37),(R Z3184 u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4147,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1602,Z2465,Z3563⟩,⟨(R Z1037 u92 92),Z1808,(R u37 (R u21 Z2710 21) 37),Z3874⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),Z2051,(R u121 Z2939 121)⟩,⟨⟨Z681,Z4078,Z681,Z681⟩,Z1519,Z2345,(R (R Z3236 u59 59) u64 64)⟩,⟨Z925,Z1640,Z2541,Z3635⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1847,Z2794,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R Z1866 u108 108),Z2803⟩,⟨⟨Z333,Z4008,Z333,Z333⟩,Z1294,Z2057,(R u121 Z2944 121)⟩,⟨⟨(R Z719 u74 74),Z4085,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1533,(R u106 Z2361 106),Z3259⟩,⟨Z930,Z1648,(R Z2565 u52 52),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u37 Z1907 37),Z2850⟩,⟨⟨(R u65 Z447 65),Z4027,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1346,(R (R u106 (R Z2166 u74 74) 106) u108 108),(R u121 Z3037 121)⟩,⟨⟨Z781,Z4106,Z781,Z781⟩,Z1557,Z2392,(R Z3313 u124 124)⟩,⟨Z979,Z1712,(R (R Z2618 u52 52) u59 59),Z3761⟩⟩,⟨⟨⟨Z139,Z3968,Z139,Z139⟩,Z1202,(R u101 Z1986 101),Z2904⟩,⟨⟨Z551,Z4045,Z551,Z551⟩,(R Z1392 u92 92),(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z814 76),Z4134,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1588,Z2427,Z3462⟩,⟨(R Z1015 u52 52),Z1773,Z2680,Z3821⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3987,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1230,Z2029,(R u57 Z2928 57)⟩,⟨⟨Z622,Z4065,Z622,Z622⟩,(R u85 Z1482 85),(R u101 Z2311 101),Z3204⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4155,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1607,Z2481,Z3574⟩,⟨(R u21 Z1044 21),Z1813,(R u101 (R u85 Z2746 85) 101),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R u37 Z1878 37),Z2812⟩,⟨⟨(R Z348 u69 69),Z4014,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1312,Z2064,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z747,Z4089,Z747,Z747⟩,Z1539,(R u106 Z2368 106),Z3263⟩,⟨Z936,(R Z1655 u92 92),Z2579,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u101 Z1932 101),Z2856⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R Z1364 u59 59),Z2170,(R u121 Z3041 121)⟩,⟨⟨Z791,Z4110,Z791,Z791⟩,Z1563,Z2412,Z3322⟩,⟨Z983,Z1750,Z2630,Z3775⟩⟩,⟨⟨⟨Z174,Z3973,Z174,Z174⟩,Z1216,(R u101 Z1996 101),Z2909⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,(R u60 Z1398 60),(R Z2221 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z819,Z4139,Z819,Z819⟩,Z1595,Z2434,Z3509⟩,⟨Z1021,Z1787,Z2689,Z3830⟩⟩,⟨⟨⟨Z284,Z3992,Z284,Z284⟩,(R u57 Z1239 57),Z2043,(R u121 Z2932 121)⟩,⟨⟨Z654,Z4070,Z654,Z654⟩,Z1496,(R u101 Z2320 101),Z3208⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,(R Z1628 u64 64),Z2485,Z3579⟩,⟨(R u85 Z1062 85),Z1820,Z2766,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),(R u101 Z1891 101),Z2830⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R (R Z1335 u74 74) u92 92),(R u121 (R u106 Z2096 106) 121),(R u57 Z2955 57)⟩,⟨⟨Z760,Z4095,Z760,Z760⟩,Z1543,(R u106 Z2372 106),Z3298⟩,⟨Z957,(R u37 (R u1 Z1666 1) 37),Z2589,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4036,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1379,(R Z2191 u59 59),(R (R u60 (R (R Z3076 u52 52) u59 59) 60) u188 188)⟩,⟨⟨(R u76 Z804 76),Z4125,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1573,Z2416,Z3333⟩,⟨Z988,Z1754,Z2643,Z3783⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3979,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1221,Z2009,(R u57 Z2916 57)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4055,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R u60 Z1407 60),(R u60 Z2231 60),(R Z3180 u64 64)⟩,⟨⟨Z823,Z4143,Z823,Z823⟩,Z1599,(R Z2459 u64 64),Z3521⟩,⟨Z1031,Z1799,(R Z2697 u124 124),Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3998,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1271 121),Z2047,(R u121 Z2936 121)⟩,⟨⟨(R Z669 u69 69),Z4074,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,Z2333,(R (R Z3232 u59 59) u64 64)⟩,⟨Z922,(R Z1632 u64 64),(R u57 Z2490 57),Z3617⟩,⟨(R u85 Z1068 85),(R Z1843 u52 52),Z2791,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u101 Z1896 101),Z2840⟩,⟨⟨(R u1 Z408 1),Z4022,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u74 74),(R u121 Z2109 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z776,Z4101,Z776,Z776⟩,Z1547,Z2382,Z3305⟩,⟨Z969,(R u101 (R u65 Z1692 65) 101),Z2593,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1198,(R u101 Z1941 101),Z2888⟩,⟨⟨(R u76 Z546 76),Z4041,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1388 u92 92),(R Z2196 u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z809 76),Z4129,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1584,Z2421,Z3341⟩,⟨(R Z1011 u52 52),(R u106 Z1758 106),Z2674,Z3789⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3983,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1225,Z2021,(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z4060,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R u21 Z1449 21),(R u37 Z2284 37),Z3187⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1603,Z2470,Z3564⟩,⟨Z1038,Z1809,(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩,⟨⟨⟨Z305,Z4002,Z305,Z305⟩,Z1282,Z2052,(R u121 Z2940 121)⟩,⟨⟨Z694,Z4079,Z694,Z694⟩,Z1527,Z2349,(R Z3237 u59 59)⟩,⟨Z926,Z1641,Z2560,Z3639⟩,⟨Z1076,Z1848,Z2795,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
