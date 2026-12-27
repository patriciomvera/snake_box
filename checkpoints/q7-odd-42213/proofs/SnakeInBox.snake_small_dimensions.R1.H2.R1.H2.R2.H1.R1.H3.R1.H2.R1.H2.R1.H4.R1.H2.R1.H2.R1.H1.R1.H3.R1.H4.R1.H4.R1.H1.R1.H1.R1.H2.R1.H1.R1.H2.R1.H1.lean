import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2604076 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1107989974220062870) (lf 1108016365720617126) (lf 139648446742556)) (node (lf 117108525670547) (lf 9371810785588751483038) (lf 1024117) (lf 1925192)) (node (lf 86441664369572614550798350) (lf 14966989007) (lf 141304359002337) (lf 86441664369572614550798350)) (node (lf 7315365933) (lf 105181121517887267174711324) (lf 3391835) (lf 7315365933))) (node (node (lf 13221666949) (lf 94905178124558541550665754) (lf 1925347) (lf 11274879016)) (node (lf 1237015) (lf 1153027620231053472) (lf 8523800663) (lf 126458870415456)) (node (lf 106113677910173) (lf 14295916691) (lf 3449251) (lf 106113677910173)) (node (lf 8781505959783715618958) (lf 53332690001951) (lf 3506547) (lf 8781505959783715618958))) (node (node (lf 84122371432581) (lf 139100906021045) (lf 140203773452463) (lf 105565330604086)) (node (lf 100615985488019) (lf 1630279) (lf 16980599003) (lf 100615985488019)) (node (lf 95119098552453) (lf 12618104422856248672326) (lf 3195179) (lf 95119098552453)) (node (lf 12550840499) (lf 9371950412022486253726) (lf 3539327) (lf 12550840499))) (node (node (lf 10403111059) (lf 69823216672815) (lf 679987) (lf 138551351017536)) (node (lf 972865490711134344) (lf 1695939) (lf 9445872513900345000124) (lf 972865490711134344)) (node (lf 127004935774343) (lf 123709622493337) (lf 3547567) (lf 127004935774343)) (node (lf 9002857884217955877012) (lf 9445746397715736690848) (lf 123155503644696) (lf 9002857884217955877012)))) (node (node (node (lf 1204359) (lf 35737953558553) (lf 7584145449) (lf 116558836432926)) (node (lf 117108525703317) (lf 11806208974138999439392) (lf 8389566517) (lf 117661971955796)) (node (lf 8191210140627843104910) (lf 16040845519) (lf 141304291885280) (lf 8191210140627843104910)) (node (lf 12684992677) (lf 139103053766813) (lf 3318163) (lf 12684992677))) (node (node (lf 4764917767) (lf 16845889723) (lf 68727060930605) (lf 126455112319016)) (node (lf 47832446984211) (lf 811075) (lf 17114783959) (lf 139653010145376)) (node (lf 123708011454623) (lf 1744981) (lf 3211529) (lf 123708011454623)) (node (lf 106114751783081) (lf 69825364353055) (lf 3219847) (lf 106114751783081))) (node (node (lf 24740957921293) (lf 139101174472885) (lf 7584211025) (lf 117659958689846)) (node (lf 118209782145159) (lf 98531217785703672605851654) (lf 9372081034554964132026) (lf 118209782145159)) (node (lf 11342749829) (lf 12618104422856248573974) (lf 3375413) (lf 11342749829)) (node (lf 837769598330101906) (lf 12986944728738600452128) (lf 123154966773776) (lf 837769598330101906))) (node (node (lf 7748434236364146507923) (lf 140200686117051) (lf 2007267) (lf 14228676692)) (node (lf 102815008792731) (lf 1053962173398220994) (lf 2089087) (lf 102815008792731)) (node (lf 1035923583082487942) (lf 14967087323) (lf 3260747) (lf 1035923583082487942)) (node (lf 93696104730989123407855654) (lf 15906414757) (lf 138548666662936) (lf 93696104730989123407855654)))) (node (node (node (lf 1409359877) (lf 35737953542169) (lf 925737) (lf 15771877406)) (node (lf 117108525670533) (lf 106115691323553) (lf 16980549813) (lf 14227996756)) (node (lf 53330676293663) (lf 53331750395921) (lf 3195139) (lf 53330676293663)) (node (lf 1433647) (lf 139103322218653) (lf 3539297) (lf 1433647))) (node (node (lf 10134610055) (lf 68723570860085) (lf 1135037413930401964) (lf 105565196386356)) (node (lf 100615582834835) (lf 1859779) (lf 16577650871) (lf 917611)) (node (lf 106113677861009) (lf 117112149942421) (lf 3375385) (lf 106113677861009)) (node (lf 106114751766673) (lf 140202833862871) (lf 3441021) (lf 106114751766673))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 1007733) (lf 139650191573046)) (node (lf 10330428900450345598996) (lf 963883583311200390) (lf 14020088513050675216444) (lf 10330428900450345598996)) (node (lf 810742502202318980) (lf 8191327264458147414166) (lf 3522869) (lf 810742502202318980)) (node (lf 93089501971846011145191444) (lf 123710025179297) (lf 92369177608216) (lf 93089501971846011145191444))) (node (node (lf 46731190542357) (lf 106115691307167) (lf 2023651) (lf 1925315)) (node (lf 981871590655615122) (lf 14832738501) (lf 14093884496544365527102) (lf 981871590655615122)) (node (lf 96768366002340) (lf 9224371956933029675162) (lf 3391829) (lf 96768366002340)) (node (lf 105015642742935) (lf 134155586797732) (lf 10469572636) (lf 105015642742935)))) (node (node (node (lf 11074084997) (lf 4362543145) (lf 876643) (lf 917539)) (node (lf 7822122132367603810436) (lf 141300197728417) (lf 1040503) (lf 126458199326806)) (node (lf 53330676293657) (lf 5839167571) (lf 3293443) (lf 53330676293657)) (node (lf 16040468655) (lf 9298167940976811278492) (lf 3285391) (lf 16040468655))) (node (node (lf 13356032135) (lf 68723570810909) (lf 69826438291535) (lf 123157382692916)) (node (lf 118208171548823) (lf 14295867589) (lf 8389615675) (lf 17047576702)) (node (lf 319523) (lf 9002984002601856041108) (lf 3522845) (lf 319523)) (node (lf 3691421747) (lf 140202699579599) (lf 3383707) (lf 3691421747))) (node (node (lf 7674566190327676371080) (lf 1564735) (lf 974931) (lf 117660629778496)) (node (lf 119307280507017) (lf 44535120453641) (lf 141304224653533) (lf 119307280507017)) (node (lf 96218610196615) (lf 9076798001593970114710) (lf 3359035) (lf 96218610196615)) (node (lf 846776247694688404) (lf 9445746397716005191888) (lf 13087473688) (lf 846776247694688404))) (node (node (lf 83418980840616371454885892) (lf 140200551866551) (lf 2056371) (lf 14362001480)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 9445881521099734106302) (lf 8117414157133615939732)) (node (lf 96768365985928) (lf 53332555767837) (lf 3408215) (lf 96768365985928)) (node (lf 855784546461073558) (lf 1108016365720846534) (lf 126454307012636) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 100066161770526)) (node (lf 117110136283283) (lf 1581121) (lf 958549) (lf 917576)) (node (lf 88521357615255) (lf 16040730831) (lf 141304359002305) (lf 88521357615255)) (node (lf 11879686309) (lf 123709890978005) (lf 3440987) (lf 11879686309))) (node (node (lf 13221798021) (lf 12819341499) (lf 2056427) (lf 116559507521576)) (node (lf 30238650343447) (lf 1153027620096835744) (lf 8523800631) (lf 15033262176)) (node (lf 106113677910169) (lf 14698602707) (lf 3514795) (lf 106113677910169)) (node (lf 1450033) (lf 69825498701855) (lf 3252619) (lf 1450033))) (node (node (lf 92919001325701) (lf 139100906021021) (lf 131407143362735) (lf 13087719478)) (node (lf 118209782145171) (lf 47834058006599) (lf 16980598971) (lf 118209782145171)) (node (lf 11611218085) (lf 12617996332616565440534) (lf 3244331) (lf 11611218085)) (node (lf 12148170899) (lf 1843297) (lf 100065222246416) (lf 12148170899))) (node (node (lf 14161207443) (lf 69823216672799) (lf 111830139851395718072385586) (lf 139650862661696)) (node (lf 972865490711117960) (lf 1794255) (lf 9445872513899808129212) (lf 972865490711117960)) (node (lf 127005875364007) (lf 123159866687700) (lf 3227975) (lf 127005875364007)) (node (lf 1098981675319459988) (lf 9445746396616225063072) (lf 126454038577176) (lf 1098981675319459988)))) (node (node (node (lf 1597575) (lf 4362543159) (lf 843849) (lf 117658348077086)) (node (lf 99516071190661) (lf 106115691421873) (lf 7852433461) (lf 123159530176596)) (node (lf 1318945) (lf 14966972559) (lf 141304291655872) (lf 1318945)) (node (lf 15906218149) (lf 123709890928845) (lf 3375457) (lf 15906218149))) (node (node (lf 10134560903) (lf 12550824091) (lf 13429734148749316948012) (lf 11275206696)) (node (lf 47832447049751) (lf 1614019) (lf 17114783927) (lf 15772467302)) (node (lf 106113677893785) (lf 12544308438262509879364) (lf 3178773) (lf 106113677893785)) (node (lf 97318524493969) (lf 123710025195735) (lf 3375485) (lf 97318524493969))) (node (node (lf 42333143965709) (lf 106115557073053) (lf 7584210993) (lf 123157516910646)) (node (lf 7895918115861830975622) (lf 127008023109831) (lf 2072701) (lf 7895918115861830975622)) (node (lf 99517413499013) (lf 118211661586583) (lf 3391797) (lf 99517413499013)) (node (lf 1482805) (lf 1585320401457250336) (lf 9664593936) (lf 1482805))) (node (node (lf 1220629) (lf 106115691372719) (lf 2007251) (lf 14362894422)) (node (lf 102815008776339) (lf 6241787981) (lf 14093884496544902529118) (lf 102815008776339)) (node (lf 1035927981531652230) (lf 14832853147) (lf 3293515) (lf 1035927981531652230)) (node (lf 93696104730989123407855638) (lf 134156258132164) (lf 139648178307096) (lf 93696104730989123407855638)))) (node (node (node (lf 4630683653) (lf 4362543157) (lf 598057) (lf 10604118046)) (node (lf 117110136348821) (lf 141300197744817) (lf 2007253) (lf 138552693194836)) (node (lf 35736342732825) (lf 62128917192777) (lf 3227907) (lf 35736342732825)) (node (lf 7449600047) (lf 139103053717709) (lf 3228003) (lf 7449600047))) (node (node (lf 11208351879) (lf 35738221977645) (lf 1957999) (lf 12080185396)) (node (lf 118207768879251) (lf 1613893) (lf 7919796280) (lf 1925232)) (node (lf 123705863905425) (lf 9003002018649834406084) (lf 3408153) (lf 123705863905425)) (node (lf 106114751733905) (lf 140202833862863) (lf 3506557) (lf 106114751733905))) (node (node (lf 43432789811215) (lf 139100905971869) (lf 958547) (lf 13087801408)) (node (lf 10330428900450345598984) (lf 1035941177349128326) (lf 14020088509751603462204) (lf 10330428900450345598984)) (node (lf 1368103) (lf 9076798002144061571222) (lf 3359031) (lf 1368103)) (node (lf 93091568025198314593337364) (lf 141302345490593) (lf 98966247473176) (lf 93091568025198314593337364))) (node (node (lf 46732801155093) (lf 140200686117039) (lf 2023635) (lf 917571)) (node (lf 981886983952629915) (lf 15906480325) (lf 14093884494345342271550) (lf 981886983952629915)) (node (lf 792726454291169416) (lf 1810525) (lf 3424597) (lf 792726454291169416)) (node (lf 135802505322663) (lf 134156257886372) (lf 116558702215196) (lf 135802505322663)))) (node (node (node (lf 13221568645) (lf 4362543129) (lf 1007723) (lf 98967321215016)) (node (lf 7822230220957885309074) (lf 869299194305052832) (lf 974951) (lf 15772336214)) (node (lf 53330676293649) (lf 5839151123) (lf 3326211) (lf 53330676293649)) (node (lf 12819226791) (lf 53332690034775) (lf 3342703) (lf 12819226791))) (node (node (lf 79791760605864921497911300) (lf 106115557187765) (lf 69826438291503) (lf 126455917625396)) (node (lf 100615582834823) (lf 13758931077) (lf 8523833435) (lf 16912449648)) (node (lf 811043) (lf 9003002017000365523092) (lf 3522847) (lf 811043)) (node (lf 3959873587) (lf 122609976598687) (lf 3408255) (lf 3959873587))) (node (node (lf 1812111379) (lf 69823350956087) (lf 974899) (lf 123158187999296)) (node (lf 720660063086346376) (lf 12175328519692063703106) (lf 141304224653501) (lf 720660063086346376)) (node (lf 127005338443943) (lf 123709622509781) (lf 3375425) (lf 127005338443943)) (node (lf 1098981675319574692) (lf 8302034753247350751392) (lf 10201137176) (lf 1098981675319574692))) (node (node (lf 86321931657363) (lf 105015642808479) (lf 1859763) (lf 15033172040)) (node (lf 8117414157133615939724) (lf 5436465223) (lf 9445881521099733975230) (lf 8117414157133615939724)) (node (lf 10994736881380318609442) (lf 53332555702301) (lf 3424599) (lf 10994736881380318609442)) (node (lf 1107989974220161190) (lf 1108016365720846502) (lf 15771861020) (lf 1107989974220161190))))) (node (node (node (node (lf 1204357) (lf 35737953558581) (lf 925799) (lf 105563719991326)) (node (lf 86321931657349) (lf 11806208975238779568176) (lf 958517) (lf 16912449608)) (node (lf 7010483411371519295630) (lf 14966972615) (lf 141304358772929) (lf 7010483411371519295630)) (node (lf 12685025453) (lf 139103322218715) (lf 3490139) (lf 12685025453))) (node (node (lf 4764803079) (lf 12685107355) (lf 1941613) (lf 117659019165736)) (node (lf 47830836387863) (lf 581699) (lf 7986667575) (lf 15033303136)) (node (lf 123705863954585) (lf 14430134419) (lf 3547567) (lf 123705863954585)) (node (lf 62126769446959) (lf 69825364451415) (lf 3449251) (lf 62126769446959))) (node (node (lf 684626317392527492) (lf 106115557138605) (lf 1144045712696787118) (lf 12214403126)) (node (lf 100615985488007) (lf 56630687899719) (lf 17114816731) (lf 100615985488007)) (node (lf 99517145063557) (lf 12618104422856248672278) (lf 3309867) (lf 99517145063557)) (node (lf 12550856883) (lf 1585320401457348688) (lf 9664266256) (lf 12550856883))) (node (node (lf 12013756563) (lf 106115691405495) (lf 2023669) (lf 589891)) (node (lf 1269787) (lf 1794243) (lf 9335178535360133824700) (lf 1269787)) (node (lf 127005875298439) (lf 1794139) (lf 3342663) (lf 127005875298439)) (node (lf 1499191) (lf 13060772241828601151522) (lf 15771828248) (lf 1499191)))) (node (node (node (lf 1597587) (lf 3825655849) (lf 843817) (lf 123155906297886)) (node (lf 117108257235077) (lf 106115691421857) (lf 2072821) (lf 126458065109076)) (node (lf 53328528793629) (lf 53331750395977) (lf 3162371) (lf 53328528793629)) (node (lf 15906349229) (lf 139103322218709) (lf 3408225) (lf 15906349229))) (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 16980484301) (lf 139649252048936)) (node (lf 47832446984199) (lf 1630403) (lf 16577781975) (lf 15435956326)) (node (lf 123705863938201) (lf 12544308438262509879316) (lf 3227925) (lf 123705863938201)) (node (lf 106114751783057) (lf 140202833862875) (lf 3391869) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 7584194609) (lf 126456051843126)) (node (lf 7896026205551422750854) (lf 127007486173319) (lf 14020088513050675347548) (lf 7896026205551422750854)) (node (lf 12148121765) (lf 122609976533143) (lf 3424565) (lf 12148121765)) (node (lf 33538661834773) (lf 1585320401323032608) (lf 139647641436176) (lf 33538661834773))) (node (node (lf 15944596496403) (lf 106115691372703) (lf 2007219) (lf 15033983072)) (node (lf 120409073868947) (lf 14027432133) (lf 14093884496544902529086) (lf 120409073868947)) (node (lf 1384489) (lf 14967070875) (lf 3342667) (lf 1384489)) (node (lf 93696104703966975552176150) (lf 134156258132132) (lf 92369446043676) (lf 93696104703966975552176150)))) (node (node (node (lf 9463472261) (lf 3825639465) (lf 893035) (lf 139648580960286)) (node (lf 117110136283269) (lf 106115557105825) (lf 2007221) (lf 139652204838996)) (node (lf 53328528777233) (lf 62128917192721) (lf 3252619) (lf 53328528777233)) (node (lf 11879702695) (lf 139103053717661) (lf 3342691) (lf 11879702695))) (node (node (lf 11208417415) (lf 35738221977629) (lf 69826572574823) (lf 116560312827956)) (node (lf 87421443301511) (lf 46734412161093) (lf 8523849851) (lf 16913358972)) (node (lf 123708011454617) (lf 8117540287063797563540) (lf 3424537) (lf 123708011454617)) (node (lf 797232803100295312) (lf 140202699612375) (lf 3539325) (lf 797232803100295312))) (node (node (lf 96217938927759) (lf 139100905906333) (lf 958515) (lf 12885491776)) (node (lf 88520954929301) (lf 1035945575395639430) (lf 139105067180253) (lf 88520954929301)) (node (lf 88859811084653856798556166) (lf 9076770979996205891734) (lf 3506487) (lf 88859811084653856798556166)) (node (lf 93091568007182266614972436) (lf 123709890961569) (lf 100065759117336) (lf 93091568007182266614972436))) (node (node (lf 46732801187861) (lf 140200686117023) (lf 2023603) (lf 1597552)) (node (lf 33537051025429) (lf 13758931085) (lf 140204578824383) (lf 33537051025429)) (node (lf 92919873962120) (lf 53332555816989) (lf 3490133) (lf 92919873962120)) (node (lf 135802505322647) (lf 1892455) (lf 117658213859356) (lf 135802505322647)))) (node (node (node (lf 11074117765) (lf 3825541145) (lf 1941739) (lf 100066832859176)) (node (lf 7822230220957683957892) (lf 1153027620231151792) (lf 974935) (lf 14362214486)) (node (lf 88521357631641) (lf 14430150867) (lf 3350935) (lf 88521357631641)) (node (lf 16040452263) (lf 53332690001999) (lf 3359091) (lf 16040452263))) (node (node (lf 84122371432583) (lf 106115557187741) (lf 110620845065368920025317422) (lf 12080513076)) (node (lf 118207768879239) (lf 14295801989) (lf 8523833403) (lf 17046683760)) (node (lf 1351717) (lf 9003002018649834291348) (lf 3211559) (lf 1351717)) (node (lf 3691405331) (lf 9371954918371161194702) (lf 3441023) (lf 3691405331))) (node (node (lf 10134659219) (lf 69823350956063) (lf 1007699) (lf 126456722931776)) (node (lf 972865490711134356) (lf 1679555) (lf 9445872513900345131228) (lf 972865490711134356)) (node (lf 100616656707719) (lf 119311441764505) (lf 3408193) (lf 100616656707719)) (node (lf 1098981675319574676) (lf 9445746397716005191840) (lf 116558433779736) (lf 1098981675319574676))) (node (node (lf 99516071190675) (lf 140200551833775) (lf 1728691) (lf 15435874376)) (node (lf 8117414157133615890572) (lf 7449747535) (lf 9445881521099197104318) (lf 8117414157133615890572)) (node (lf 1433773) (lf 68725987057693) (lf 3490135) (lf 1433773)) (node (lf 1107989974220161174) (lf 1071983720075411622) (lf 10469900316) (lf 1107989974220161174))))) (node (node (node (node (lf 1597573) (lf 3825655861) (lf 7584145481) (lf 10603790366)) (node (lf 99516339658901) (lf 11806208975238779568160) (lf 8389566549) (lf 17046683720)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 141304224555201) (lf 8191210140627843104918)) (node (lf 15906250925) (lf 139103053766869) (lf 3277149) (lf 15906250925))) (node (node (lf 2617434119) (lf 16845873339) (lf 68727060930637) (lf 123156577386536)) (node (lf 47832447000599) (lf 680003) (lf 17114783975) (lf 138553498501216)) (node (lf 106113677910161) (lf 8043744303020015894674) (lf 3383707) (lf 106113677910161)) (node (lf 62126769446957) (lf 69825364418591) (lf 3187075) (lf 62126769446957))) (node (node (lf 756683911430455428) (lf 106115557138589) (lf 62129856946257) (lf 116560447045686)) (node (lf 118208171532423) (lf 47833655336967) (lf 17114816699) (lf 118208171532423)) (node (lf 12148088997) (lf 12618104419007622332438) (lf 3326251) (lf 12148088997)) (node (lf 12282388627) (lf 1585320401457348640) (lf 116557896908816) (lf 12282388627))) (node (node (lf 14161240211) (lf 106115691405471) (lf 2056437) (lf 1597512)) (node (lf 10404224882845128286226) (lf 1925339) (lf 9445872510601273245884) (lf 10404224882845128286226)) (node (lf 819750800968704134) (lf 104576584825608357357961242) (lf 3244363) (lf 819750800968704134)) (node (lf 34638307680279) (lf 1892579) (lf 10201464856) (lf 34638307680279)))) (node (node (node (lf 106662426886276) (lf 3825655833) (lf 925769) (lf 126454441230366)) (node (lf 117110136316053) (lf 141300197744829) (lf 16980549845) (lf 15772319828)) (node (lf 53328528793617) (lf 62128917192781) (lf 3187075) (lf 53328528793617)) (node (lf 8707709976289488437388) (lf 139103322218701) (lf 3514795) (lf 8707709976289488437388))) (node (node (lf 13355786375) (lf 1548349) (lf 16980484269) (lf 100067638165556)) (node (lf 87421443301523) (lf 1728707) (lf 16577781943) (lf 139653412798566)) (node (lf 123708011454621) (lf 12544308434414017740820) (lf 3277077) (lf 123708011454621)) (node (lf 106114751766697) (lf 123710025162959) (lf 3416479) (lf 106114751766697))) (node (node (lf 918828891648401540) (lf 139101174472861) (lf 974965) (lf 12214730806)) (node (lf 1253401) (lf 127008023044231) (lf 14020088513050675347516) (lf 1253401)) (node (lf 12148056197) (lf 9076798002144061571270) (lf 3506485) (lf 12148056197)) (node (lf 33538930286613) (lf 123710025212065) (lf 86871619387416) (lf 33538930286613))) (node (node (lf 46730922074131) (lf 140200686117047) (lf 2056439) (lf 15436636262)) (node (lf 837756402579759250) (lf 15906513101) (lf 14093884496544902398014) (lf 837756402579759250)) (node (lf 792726454291169416) (lf 14698569883) (lf 3375445) (lf 792726454291169416)) (node (lf 105015642841239) (lf 129757540286628) (lf 100066027552796) (lf 105015642841239)))) (node (node (node (lf 10000343173) (lf 3825639449) (lf 909419) (lf 589859)) (node (lf 6641530511650192507012) (lf 141300197728433) (lf 16443416757) (lf 123159664394326)) (node (lf 53330676293661) (lf 114912791199888) (lf 3260675) (lf 53330676293661)) (node (lf 12819243183) (lf 139103053652125) (lf 3178861) (lf 12819243183))) (node (node (lf 13355901063) (lf 68723839311925) (lf 69826572574799) (lf 117659824472116)) (node (lf 100615985504407) (lf 46734143692805) (lf 8389615707) (lf 17046683755)) (node (lf 123708011454609) (lf 9003002018649834406036) (lf 3293467) (lf 123708011454609)) (node (lf 1466419) (lf 122610245099679) (lf 3359103) (lf 1466419))) (node (node (lf 1187857) (lf 7084401006900703232156) (lf 1007735) (lf 116561118134336)) (node (lf 119307280507029) (lf 5436416071) (lf 139105067180221) (lf 119307280507029)) (node (lf 100617059377319) (lf 9076798002144061472918) (lf 3522871) (lf 100617059377319)) (node (lf 93091568025198314593222676) (lf 141302345441489) (lf 105563317338136) (lf 93091568025198314593222676))) (node (node (lf 83417800140907063963435012) (lf 105015911309471) (lf 2056403) (lf 14227767368)) (node (lf 85837127663781805736280076) (lf 15906611405) (lf 9445881521099734106334) (lf 85837127663781805736280076)) (node (lf 96768366002312) (lf 68725987057749) (lf 3359063) (lf 96768366002312)) (node (lf 135801968320663) (lf 131407143526599) (lf 123155772080156) (lf 135801968320663)))) (node (node (node (lf 11074183301) (lf 4228358203) (lf 1958123) (lf 13087604776)) (node (lf 7822230220957885309060) (lf 1153027620231151776) (lf 974903) (lf 139652339056726)) (node (lf 88521357631633) (lf 14698586323) (lf 3416479) (lf 88521357631633)) (node (lf 16040583343) (lf 69825498701911) (lf 3391859) (lf 16040583343))) (node (node (lf 92919001325703) (lf 139101174472891) (lf 140203773452495) (lf 139650057355316)) (node (lf 118209782161559) (lf 954875284410613892) (lf 17114833147) (lf 118209782161559)) (node (lf 99517413531813) (lf 1761367) (lf 3162411) (lf 99517413531813)) (node (lf 12282405043) (lf 8265145767599913156766) (lf 3506559) (lf 12282405043))) (node (node (lf 14161191059) (lf 69823216705591) (lf 1007667) (lf 12885819456)) (node (lf 972861642219094152) (lf 1794253) (lf 9445872513900345131196) (lf 972861642219094152)) (node (lf 127005875314855) (lf 123709622509721) (lf 3440961) (lf 127005875314855)) (node (lf 1098977826827436180) (lf 9445746397716005126304) (lf 117657945423896) (lf 1098977826827436180))) (node (node (lf 117108257235091) (lf 140200551768223) (lf 9224480056518695862450) (lf 876616)) (node (lf 1302559) (lf 14027448519) (lf 9445881518900173848766) (lf 1302559)) (node (lf 128655344124076) (lf 68725718556701) (lf 3539287) (lf 128655344124076)) (node (lf 1107986125593821334) (lf 1108012517094375590) (lf 138548935098396) (lf 1107986125593821334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afe32684050c9d 0x3a360c4830965 0x80201ec03d0082 0x78a020c1f908ea) (w 0x7f20ecc1d908da 0x12d427741f9837e 0x1b0e25182630403 0x5fa362c3190689)) (q (w 0x13ba134c26904e6 0xd0a363c45908ba 0x138a1a1c34908b2 0x7721a4c4e708ce) (w 0x16e42bb44e3848e 0x154e2dc855289cf 0x1634364c5af0b59 0xfbc23483f28d97))) (q (q (w 0xfce23d83fa87df 0x51c0f046cd88ea 0x13da367c47d0662 0x7aa27bc47308ee) (w 0x1554368c4ef08be 0x15f429085230b7a 0x11841a245558af6 0x11ac19a46d388b6)) (q (w 0x6e40f54335867a 0x123c25f84dc867b 0x1f4045800e8dab 0x1b662dc85b68daf) (w 0xe9c26884ef0b56 0xd5a36dc4b50942 0x7721a8c35108e6 0x9c40bf435788ca)))) (q (q (q (w 0x1204259426784ce 0x12fc28184e084e3 0x1b7e04783368dbb 0x1b862bb85b90add) (w 0x1832371c5af0ab9 0x384372c1350246 0x1ba625f84e08dcf 0x1bae12484910db9)) (q (w 0x16dc376c5b90b15 0x149c2ce84628ddf 0x1bc62d2854c8b3b 0x1bce33d835f0cf1) (w 0x1812373c6e70cb5 0x3843738135024a 0x1bd624284b28dcf 0x163437bc5af0ae1))) (q (q (w 0x1bb637685768df3 0x15ca371c6e30a95 0x117427546fb8b4a 0x1bfe25f84de8dfb) (w 0x12ca36fc4970dbd 0x1404374470188aa 0x41608e81048dd3 0x5fa08ec47503b9)) (q (w 0x81c2594703835e 0x75c22a81d08e0b 0x15142c4856a83a3 0x13820ebc17b05b6) (w 0xa82383c4910492 0x151a13ac12304ea 0xcda2a3c17b0a3a 0x12ac0fe4709863a))))) (q (q (q (q (w 0x1c360ae80408e17 0x127c382470f84da 0x1c4e261817e8e23 0xcda388c4850e21) (w 0x77238ac395091e 0x60c0bf4717837e 0x152e2d7854a8e33 0x7542ba858f0a9d)) (q (w 0x121410984b283ab 0x1c760ab80408e37 0x15d213cc27902fd 0x4d4318471f8b1e) (w 0x4d432b47218c72 0x4ac32d47238d16 0xf4c2704725825a 0x1c9e260837087a7))) (q (q (w 0x7fa394c49d0d81 0x15140bd472b8956 0x6bc09f81788a8b 0x1cbe36383448e5b) (w 0x162c29385770b6e 0x12c40ff45278796 0x2ec058800e8b6f 0x149e1cf85268e63)) (q (w 0x1342378c6f10b61 0x4541e4473386fa 0x66c0ca829a8793 0x1cde04280e28e6b) (w 0x15ea39cc05d001d 0x1cf62de873b8b4a 0xfac1f8818b0861 0x1326264847e8e7f)))) (q (q (q (w 0x1d06120825102fd 0x1d0e28f85ad09a1 0xf343a2c6cb09a1 0x1d261cf83408e8f) (w 0x10b41f6474b8942 0x7a60dc81e88e9b 0x5fa3a7c4a3040a 0x13ba121c24304aa)) (q (w 0x147428d42558dde 0x9dc0c4817e8a37 0x6fc0fc81df03ba 0x1bbe0e2847e8a3b) (w 0x1d4619582b307d5 0x5fa3a9c58f0af9 0x96c3a74755838a 0x1d5e260847e8e9f))) (q (q (w 0x122c1bc80750659 0x1b2e36583cc8eb3 0xf1a3adc6f9078d 0x131c0bf475d8e8a) (w 0xa841258266898f 0x16c23afc1210546 0x117419647618df6 0x148c2d8857509a2)) (q (w 0x148e2a6854f0a42 0x144e28a85130001 0xcb228ac4870a45 0x16c423085210ae6) (w 0x121c28a84d103a6 0xcb4370874888c3 0xa72290c3190942 0x1182291c19b032a)))))) (q (q (q (q (q (w 0x151c2cd4461846e 0x58c3aa81fc8a9b 0x15d60df81da8ae7 0x1186039821108c1) (w 0x5fa2abc5250aad 0x14942a8459b82b6 0x15460a685748a4b 0x8dc22f851503a5)) (q (w 0x1cc24384610422 0x117e2a1817a8423 0x118626687610659 0x1456310815f0c89) (w 0x5fa2a1c56705b5 0x117426845678476 0x147c2b885ad0656 0x6260c481dc8a3f))) (q (q (w 0xfb20e4c0650391 0x14340004571885e 0x108c263450d8a1e 0x157c2d28534898f) (w 0x12fc27c450f81a2 0x157e18c874a8a6b 0xcd22d6c2bd07e1 0xde42904749857a)) (q (w 0xcda3a5c0750916 0x4ec2a64761872a 0xbf40c98463087a 0x6042238231039a) (w 0xf142758201082a 0x16f42d084cd09a2 0x16942c785ab0b16 0x15dc2bd857d0b72)))) (q (q (q (w 0x128418c855f0a42 0xe7c1bb84b50912 0xbf612285668463 0x18c193443d83ba) (w 0xa2628782888a43 0x9761d3825d09dd 0x1084338852108fd 0xbf2287c42305ce)) (q (w 0x1486150829f035a 0x137c14f842f04d1 0x76a2a6c4bf0492 0x61c26f84790306) (w 0x15d400f83568acf 0x7622bbc465037e 0xd522bdc2a30306 0xcb21e8c35907a2))) (q (q (w 0xbf22bec6c50dc2 0x5fa2d2c2490d6a 0x7fa11ec23d0496 0x1112125c0370072) (w 0x10ec0eb45bd860e 0xf9c1fd44398872 0x1b8601680e08877 0x22c071801903bd)) (q (w 0x1b0e1d386c28ec7 0xa84151826b0479 0x65405d81688ecb 0x1b6a3b3c1fb03fa) (w 0xb04201476986fe 0x5c06e476b8866 0x1f401e476d81c2 0xf609980e101ba))))) (q (q (q (q (w 0xbf413381950541 0x6c41334133848a 0x6823b7c29f0546 0x4cc13381ad00aa) (w 0x4ce3b7824505fa 0x58c3b8c40d0bc5 0x1dc23b9c1bf03f6 0x9ac3b98775895e)) (q (w 0x17542f282fd0ee7 0x1dde10a85d3041a 0x174c10687730ba9 0xe4404c4773842a) (w 0x2428384e1071a 0x9940bf47798006 0x1df639e86c48ef7 0x125c2f485dd0402))) (q (q (w 0x15443bfc4990922 0x173c0bf85df074e 0x9b413280a10192 0x12bc0fd81ff04b2) (w 0x6fc2f2840d0bc6 0x8542e9820d0baa 0x9bc0fd47818ee6 0x1ce41ab47838956)) (q (w 0x6fc0fd80410aee 0x1dfc02e81dc86af 0x173c19f83a70196 0x12542ba45778142) (w 0x177c061800f0296 0x5fc3ba81ff0aee 0xd5c12c826d04ca 0x17643c185eb0f02)))) (q (q (q (w 0x8342ea81bf0bca 0x52e3b982150ba6 0x9940bf84950aa1 0x1dcc2f2820d0baa) (w 0xd4a1abc2150ba6 0x1ddc1ab455187aa 0x5c00c81d886af 0x85424a85d2802f)) (q (w 0x12bc02e81f88aef 0x1dd60b4800f0e73 0x7c3ba81650ee1 0xd5c2bb857503ba) (w 0x6fc3bb87730296 0x85410685d30baa 0x8740b685d90bae 0xbd417c83ea8297))) (q (q (w 0xf41eb805900a2 0x2ec019802d08e2 0x6fc0b487670016 0x104433a4033836a) (w 0x22c01981650dae 0x15d40ee8183010e 0x193a019c16d037e 0x146106803d8822)) (q (w 0x1cd414d829f0066 0xb942644033826a 0x19f202cc2af0562 0x58c0b4c413081a) (w 0x1cc41b087628563 0xac417e86710a1e 0x6fc09a81f7017e 0xac6257816883ef))))))) (q (q (q (q (q (q (w 0x83401e81f703f2 0xb40b340338066 0x7de0ee80db037e 0x66c0f8803502cd) (w 0x107426f86b482cf 0xa8c0c1817f0846 0x38217ac5a50aea 0x1b5c193802d06be)) (q (w 0xb9c210867108fe 0x60c0bf82f98846 0x15d4151807d011e 0xd5e0df813503ee) (w 0xd7c34787690d35 0xb436b43d786c2 0x18441eb80dd01c2 0xbf433885fb0d72))) (q (q (w 0x12041ab822f048e 0xbe21abc13505ea 0x5a217cc08f00fa 0xbe402c86d702ca) (w 0xd5c283828f03ee 0x9b4137826503e6 0x59c106803d037e 0x5b401982590336)) (q (w 0x143c21e4033826a 0x7ec0ff826b01ae 0xcc0df8169095e 0x1c6201ec35f06c2) (w 0x1df436140d7832e 0x59e25280ab074e 0x35a0f9c02f07fd 0xa8c0ee81e30382)))) (q (q (q (w 0xf601e805083c7 0x994265850705e9 0xac40ff41f784d6 0x19c402c428f837e) (w 0x7dc147873103ea 0x6fc3b1878304ca 0x23c19c4059826a 0x12bc206866e83eb)) (q (w 0x16402081fb0e62 0x16609a81bf0ec6 0x7de234847b03b5 0xa3e234847b03bd) (w 0x7d2158c1990541 0x13e20fac497063a 0xbbc1f142f58332 0xd5e13186da85f3))) (q (q (w 0xffa1ebc51b0001 0x162206c3e7095a 0xce24a80510066 0xce01984950079) (w 0x184a01ec16503fd 0x972028c64f0156 0x88c14040598942 0x9e613e827884bb)) (q (w 0x77a13ec37f09a1 0x7ea210c495029e 0x66c0ff4423833a 0x7e221ec1bf03f2) (w 0x10f412e4469895e 0x104c32a425d83f2 0x77a019c0330432 0xc06641898312))))) (q (q (q (q (w 0x8343204003800a 0x65402044c98432 0x10f428e825c8a1f 0x52a12ec1bf03ba) (w 0x99c15040338066 0x864019414b8252 0x10f61c683368067 0xcc10a84130c65)) (q (w 0x93411f817e8067 0x146c0cc85348a37 0x9ac28782a08a3b 0x15de18c857c8a1f) (w 0x1022bec01b0671 0x158429d45a584da 0x854106862e8a77 0x104c20886828bf7))) (q (q (w 0x11e420e84de8c23 0x92414f81dd03c6 0x13f423784fe83c7 0x6fc0e180cc89fb) (w 0x19c61d3820089ff 0xb42169c2ad05a5 0xabc19342d1855a 0xafe15582be864f)) (q (w 0x111216ac2ad05a9 0x10742184445883e 0x72611581c8883b 0x16f20fac35d03e9) (w 0x21c271422b883e 0x10ae20a842a8863 0xb2209cc13902a9 0x10641f24155854a)))) (q (q (q (w 0xf96062870e8593 0x15c220cc48d0e99 0x124c2d644e3891a 0x94612885668ae3) (w 0x15522b3c4a10ce1 0x12bc2b945558946 0x16b6093876e8ae7 0x1182293c49d0a4d)) (q (w 0x8642594461890e 0x147614b851c8b7b 0x10e2338c4990965 0x49c0994439882e) (w 0x1536246854c8267 0x228cc5190001 0x145c00045118a22 0x145e29f817a8003))) (q (q (w 0x8820bdc54102f5 0x15a416d42218ab2 0x15062b582da8a7f 0xd9a16dc56d05b5) (w 0x16141b345598b02 0xd9e2c183668ad3 0xb222b5c5930591 0x167c23142c98b2a)) (q (w 0x118e2d084628adb 0x1562110c5b90441 0x16bc2b645598b5e 0x15a62c785688adb) (w 0x145a29cc5610a71 0x16a428845178b4e 0x5ee2d4817a8a23 0x158a296c5a30a59)))))) (q (q (q (q (q (w 0x168c2b545618b46 0x62cc80008ac7 0x14da29fc5990a7d 0x162428c45378b12) (w 0x15062c485408a33 0x3a170c2e1001d 0xaac00742af855e 0xab6156800e8557)) (q (w 0x3a16ec2dd001d 0x187c00742e585ca 0x1606333800e8ad7 0x3a2c1c669001d) (w 0x19d400745858ca6 0x163e335800e8b13 0x3a2c9c643001d 0x176400745958cde))) (q (q (w 0x3e336800e8b33 0xba2006c00d05d1 0x2c1744007800e 0xb2609d82c88017) (w 0x94209dc13b0ac5 0x15cc02042518922 0x158e23586ce85d3 0x1532145c28b0a39)) (q (w 0x2c42c2451d8a06 0x12bc1ff454d8176 0x7aa2c2c15f0ae7 0x16862e0859f8aae) (w 0x168e0a381c303bd 0x18ba2d3c2790e15 0x77a2d4c20b0426 0x127436245af828a)))) (q (q (q (w 0x17660af83fa8b73 0x146c14582730541 0x6b40d8877a8517 0xa820d8c2a3053e) (w 0x146c0d6861f84d6 0xa2c14f41ad8362 0x13840c387128363 0x12fc27d41878692)) (q (w 0x1b64363832c8517 0xf1c2c6858b0dee 0x190e26184e08c5f 0x1b42000c0010a5d) (w 0x16442c585570db2 0x162e20d84cc8a5f 0x162a2c8c5030dfd 0x403c458b882a))) (q (q (w 0x124412487168003 0x1244124857480f3 0x1bc03683808ca7 0x150c29f85130b0e) (w 0x106c20b84ea80df 0x1af4281865e8703 0x125c349441b8d76 0x8e01182aa8a7f)) (q (w 0x14fa2c3c1630405 0x12c40fc453f8922 0x12f625e84ec83f3 0xce619c82f10731) (w 0x13b6279845709e1 0xbf2278c2610a89 0x16b40998521033e 0x11e40ef4127824e))))) (q (q (q (q (w 0x182409385c68267 0x2c2c444f38d1e 0x14ba2a2c6b3001a 0x1be4196452f8946) (w 0xc9415745ad878e 0x133e11b84ce8ccf 0xdc182834d05a1 0x9a4122857a869b)) (q (w 0x12440f1457b8a0a 0xf4a334c50703c7 0x103c31543d3879e 0x22c210466b8c42) (w 0x19be1c683348cdb 0x38404e8009008d 0x9bc25581b0808f 0xf6257803c813b))) (q (q (w 0xfba0d8c0bf01b9 0xb40f94675884a 0xf1c376834483e7 0x1a6e21784de8d1f) (w 0xd2235ac7430b75 0x140c04e46b9885e 0x1b0e2818534813b 0x38a218c4950861)) (q (w 0x1a3a367c0dd0056 0x134a368c75d08ba 0x121430d44d38d96 0x13941f4833a8d97) (w 0x1b5e0ee847908fa 0x80236dc3e707d9 0x67c21142018942 0x1bb618e83548847)))) (q (q (q (w 0x13aa12ac255078d 0x12842bb46f9886e 0x4de09b81ac8e17 0x12ca0d6c4810ce1) (w 0x1c4e24e870f841e 0x1c6a38cc2170965 0xf9c23f4731893e 0xccc01083368e6b)) (q (w 0x1d3602187368e87 0x7640ee81c30045 0x1d8e24f84b28ebb 0x9c23b3c2070de9) (w 0x1a3a3b4c49f040e 0x1dbe05583a1021a 0x1996332840f0ce5 0x1382339c3610dbd))) (q (q (w 0x127c13846df891a 0x1d8e10587628ee3 0x12ca3b9c14703b1 0x120c3b147758416) (w 0x1dde03a81d28ec7 0xd522d1c4950b45 0x48c06e477b895a 0x12fc12684de8efb)) (q (w 0x15fa3bfc42f091a 0x123c21e457f8b3e 0xd4c18283548b3f 0xce619c8336860b) (w 0xd4a19ac38b0669 0xd623c0c34f006e 0xfc0bb40c7818e 0x1c0638081ea8f0b)))))))) (q (q (q (q (q (q (q (w 0x1d8624780890ec1 0x1c4a3c3c2670535 0x89436f47138906 0xbe617c83488f13) (w 0x1e2e283813507b9 0x1a23c6c113050d 0x2cc03e81c3064a 0x5c40cd82a08f1f)) (q (w 0x1e461f383f08337 0xdc2393c3ab0e4d 0x13f21b8c3ad098a 0xab21d6c3010606) (w 0x11dc26e44fd8f02 0xf8609a83e08f27 0x138a3cac18d0839 0x96c2aa41838306))) (q (q (w 0xd743844797873e 0x71c0ff4709811e 0x1e6e24e871a8f33 0x12143cec49d0965) (w 0x1e8613780408f3f 0x1e8e1c6848f0665 0x1b561c685010da9 0x77a3d2c15f03fd)) (q (w 0x37a3d3c08f092e 0x77a3d4c01b0042 0x77a3d5c1bf092a 0x1eb624a814700fa) (w 0x1eaa075c0eb0459 0x85c37a47af828e 0x7b636981ec8f63 0x1ece03e808b0b05)))) (q (q (q (w 0xd441a982cf0ccd 0x6642224667895a 0x51c0e081da8f6b 0x1c0e0d487028f6f) (w 0x1d6a3dcc4af03f5 0x1d6e1bc8759021a 0x1bba3ddc4a707f1 0xf9c2c246ef895e)) (q (w 0x115422781ea8f7b 0x11561bb851e889f 0x1c005800d0b31 0xc8c393451f8bca) (w 0x103c3564727870a 0x1c2a247bf8816 0x540b745458d66 0x8e43994015803a))) (q (q (w 0xd8c06e401d896a 0x12cc22880588e67 0x16624c87530b7e 0x1641a284530965) (w 0x1661d384990436 0x114e24b80950b5d 0x57401f814702e9 0x16605280588b5f)) (q (w 0x2960ae80610195 0xd12065c1630875 0x11f40ef443b8dfa 0x186420786168dfb) (w 0x18660a684e28c2f 0xd623e0c123053d 0xafa1fbc47f07ee 0xe7c27547c385e6))))) (q (q (q (q (w 0x48c3c347c5896a 0x125411d87b68f0f 0xfec18382d08f8f 0xc041f147c98b0a) (w 0x32e25780ca8603 0xbe23e5c04301c5 0xd6c21e42f9871e 0x1c6a1c7c31d091e)) (q (w 0x1214338443d8932 0x4ea3e7c2170f9b 0xaa4164413b8552 0xb26281877e8553) (w 0x1c223bfc08f0f65 0x12543db4709892e 0x76244801c8f67 0x4da0cdc1a90335))) (q (q (w 0x12940f641378a0e 0x10ee250843a83db 0x27a1fbc4ad07ed 0x100204dc09b000a) (w 0x19aa04fc3fd08e2 0x70c3d643fd8432 0x11c625087c48803 0x4ea3d6c13f0ca5)) (q (w 0x64c10f845f0872 0x133410084eb0302 0x15b42ac85bf0b16 0x1b142bc87530d92) (w 0x19940de80a900b6 0x185c18c84870946 0x64c10f845e80b7 0x133410084eb0302)))) (q (q (q (w 0x1d4c36485bf0b16 0xb1c05683470af2 0x1994295852d0a1a 0x13c209dc6170946) (w 0x13341008181043e 0x1d4c36485bf0b16 0x117a0c9c6170af2 0x16ac1c084cd0302)) (q (w 0x9842b6859d0b76 0x185c25181e7043e 0x1dc07a8568837b 0x15b42c581cd05b6) (w 0x13bc2dd85bf0d92 0xb0c16282a9037a 0x14641eb81930682 0x199405680a70a26))) (q (q (w 0x1de30b813b0946 0x15041b380f501cd 0x145c2cb842b086e 0x13ac0c0821f04c2) (w 0x14dc2c584cd0402 0x1cec0c986c90b7e 0x1dc36285790ea6 0x121c251866500b6)) (q (w 0xad415b81670632 0xaa42ce405b8c2e 0xb1405481e707ae 0xd041a28201058e) (w 0x128c33284e70db2 0x16c19640778c2e 0x1dc2d5856f09a2 0x16e18c8487056e)))))) (q (q (q (q (q (w 0x60423185470551 0xb140f3821f04c2 0x8041c084cd09a2 0x1b642d98341068a) (w 0xcac2b7871f09ce 0xc6424384a300b6 0xbcc1a4405b8c2e 0x154c27381ec80ef)) (q (w 0x12fc255847e81cf 0xfc0ae817481eb 0x2cc03e80dc8277 0xd8409a80e28303) (w 0x6f614a81788327 0xbf4381819d02dd 0xa3c2b841cd883e 0x7b6047814503cf))) (q (q (w 0xb9415583990675 0xe8434f421f85ba 0xe7c30a42618746 0x1aca130c2610c16) (w 0x1c0c154c681081e 0x126424f8650856b 0x1aec2078684856f 0x1a0420586aa8587)) (q (w 0xdc0b784030e06 0x11f40e6821f006a 0x51c0ef828f08ea 0x23c24b80d90802) (w 0x91c11d824903da 0xfc0de80da839b 0x51c0ef847d043e 0x7b404784970802)))) (q (q (q (w 0x1dcc0e682470492 0x5640b741bd811e 0xb9c01f870302fe 0x11f40e18339043e) (w 0x914124823b048e 0x23c24b81d903be 0x6f60a381bd03da 0x1be20e6c30107b9)) (q (w 0x1e8a0f6c45d08b2 0x20c2d1421f86b6 0xac0178350858b 0x12ec1d284ea858f) (w 0xb762b2815485b7 0xb961e582eb078d 0xf5a173c6170a21 0x185c28942eb8c2e))) (q (q (w 0xce630b845e8603 0x75a0bdc61702f5 0x185c03741d78c2e 0x630b800080df) (w 0x5da1a3c369077d 0x17621a4c03f02ba 0xe7c317435187ce 0x5c0e1859886cf)) (q (w 0xda428f438183b6 0x129c361828b087e 0x164437582f70a06 0x178a1d2c2490922) (w 0xe962f383a5080a 0x17941d282c904d1 0x12c40618352874b 0xbc403b43d7864a))))) (q (q (q (q (w 0x5dc00c817080ef 0x10ae16783fe883f 0xe6e1ce839b0a85 0x1042d381570ea9) (w 0x122c11a87768873 0x117e25787a488bb 0xb42231c4af06a1 0x15840aa44bb805e)) (q (w 0xb3c06341558a86 0x12d41cf805a818f 0x38402e80e280b7 0x13ae21481d6899b) (w 0x38a278c08d0325 0x29c1a1450d811a 0xb7617582dc8a23 0xd12042c08501b5))) (q (q (w 0x129c36142eb8152 0xce019866a8a27 0x87a01ac0350dc1 0xc743a1421f863a) (w 0xa1228bc38d091e 0x11b40fd45198dc6 0x119423a81da8a3f 0xe601c82d28a57)) (q (w 0x13b2108c3770421 0x96c3cb86d30b42 0x5c2296c39f014e 0xe7c1e24537827a) (w 0x150e04480dc8a83 0x14422a3c6d30b41 0x12643874511873e 0xbec0f683408ab3)))) (q (q (q (w 0x158601b82d083db 0x4e609c817b0a79 0x1d220bdc26d0541 0x10c04240918122) (w 0x2b60568300810b 0x150a00dc01b057d 0x7c04c426d8256 0xa8a04cc0790ca6)) (q (w 0x17aa29ec2490a0e 0xe962e985e9074a 0x5fa2a1c16507fd 0xaa40fe826504d6) (w 0x15a60df872a8acb 0x80a29ec1350a79 0xe442f8456d8956 0x10bc0a8458b8cf6))) (q (q (w 0x9a6154826882a3 0x99a0bfc2a902fd 0xaa417442678552 0x1646154875e85d3) (w 0x1cfa121c2a90485 0xaa417e45978552 0x8f6154823c85fb 0x1d9228ec2a90a39)) (q (w 0xaa406b45998552 0x9e6154827881af 0x146a0a5c2a90295 0xaa43a0451b8552) (w 0x976154825c8b3b 0x169a290c2a90a41 0xaa400345a18552 0x61e1548186800f))))))) (q (q (q (q (q (q (w 0x32005c2a90015 0xaa42bd400d8552 0x49e15481268af7 0x4da04ec2a90139) (w 0xaa43c341378552 0x166e154859a8b4f 0xf32154c2a90871 0x4a42e74439822a)) (q (w 0x17da2d9c6e50bc2 0x1022dfc12b026a 0x91413440c5818a 0xa7a2e7c2a10546) (w 0x6a40d782fd04d2 0x6bc13445cf8b9e 0xa6a2ecc29f0546 0xad214dc267056a))) (q (q (w 0xad415045e1847e 0x93411f82690bcb 0x4d42f4c5030bb2 0x169c0a181788c17) (w 0xa7c13282b48c2f 0xad430f462f8546 0x187e317823f0a36 0x29208ec4650239)) (q (w 0x71411681fb0206 0x29625582a902fe 0x40e10d820b0ba9 0xaa624a81470f21) (w 0x5fa255c0bb0e19 0x3f407c804d01d2 0x51c2ba404d8486 0x9dc0bf40fd892a)))) (q (q (q (w 0x17840bd424384f6 0x9de129877282f7 0x29213dc3a50bad 0x9bc14e81a9035e) (w 0x14d418483be814b 0xc542e143a58516 0x14d60e3845e877f 0x117a2bac26502fd)) (q (w 0x11ec2c245e1837e 0xc4083458588be 0x3a414d40318212 0x3a4133803081d3) (w 0x3160ae80c48063 0x5fa083c17b0c5d 0x4a40834109845a 0x2d406d41078a0e))) (q (q (w 0x6bc13340db807e 0x52a0bdc7c10546 0x5ec126823f056a 0x9ac2ba414b8a0e) (w 0x56401f816e84d7 0x1ef411583508537 0x52c3204351895e 0x52e092814a8aeb)) (q (w 0x16022bac1250ae9 0x6a411e4681807e 0x4ac2ccc62f0b32 0x2dc09280dc8d57) (w 0x1b0e11583fa8d67 0x1b34020819f0455 0x16160af858508be 0x5fa369c14309c5))))) (q (q (q (q (w 0x16743d981f709c6 0x138e0ba8179032a 0x16a2c9c0af0b25 0x1f0c1f6405b86ee) (w 0x1b8e252876e8dc3 0x1f0a271c14709c5 0x1be61f883ed0042 0x1662213c42709d5)) (q (w 0xe9c38544eb825e 0xe00187a88b33 0x1be22ccc3730b31 0x1622381c77303ee) (w 0x10cc04f470d807e 0x19d61598674813f 0x164a387c43f05a1 0x92c1564593816a))) (q (q (w 0x5ae0ca816a8497 0xc60d782970061 0x6bc14b80e901f5 0x656035873281f7) (w 0x12d4238844708c1 0x16341e283770632 0xcb42b786f70db2 0x111e1cf83770632)) (q (w 0x1602230c3070975 0x176225dc0b10176 0xa822ecc12b047a 0x4ac2ec82730352) (w 0x27e160809e84e7 0xd2625582930691 0xb7c1c4804f01f5 0x3a4082830b077a)))) (q (q (q (w 0x6bc0d982930062 0x4ac042824f0c2e 0x13e2bf86c48063 0x8fc042c2670bc9) (w 0x3a6091817b049a 0x29630f84bf0149 0x61a07dc267053d 0xb241344105832e)) (q (w 0x13e4184828a82f7 0x7543ac4293897e 0x13a0eac48b00ea 0x3ea027c3a704c6) (w 0x2ac02742c98252 0x60e0c1826a809f 0xc26095808703c5 0xa8a027c1b9009d))) (q (q (w 0x32a0c1c29f0306 0x93428d826b0562 0x5520c1c3e70306 0xc3c0f6844905b6) (w 0x5441f84155878a 0x16340aa415187d6 0x1bdc01484e70db2 0x1d643a585770ade)) (q (w 0x1284245831900ea 0x12340a84155873e 0x5561bc815482a3 0x13a0f6c2070e51) (w 0xa72027c49d040e 0xac61a8826b0352 0x1ca416dc2150cd5 0xc3e30886208617)))))) (q (q (q (q (q (w 0xe262f684110bf9 0xef62f7875b0c05 0x149c1b380a10329 0x61c18a810f06e6) (w 0x6cc0d4848d0b86 0xa8c327860304b2 0xcfc194862f053e 0x43e07483c30906)) (q (w 0xad414881c50f71 0x4ac1de815f02ee 0xe7c18c80e9021e 0x71c2578422821f) (w 0x1604322835108c6 0x81c087803f0086 0x1912087c4e90e52 0x4d4303862f009e))) (q (q (w 0xc2c087867b01d2 0x60c322410f8bb6 0x19ec3038135009e 0x1a0c2f880e902aa) (w 0x1994185810f049e 0xb6c360410f8bb6 0x17e43ad86a0832b 0x193430f86ab026a)) (q (w 0x3a430783a7009e 0x127418c810f032a 0x104435e410f8bb6 0xaac0a841958c5a) (w 0xda4005800d000e 0xbdc0bd828b0526 0x65425386dd0dfe 0x144a0a8c48d07ce)))) (q (q (q (w 0x6ce0bd851b0882 0x1d6a0a8c151032a 0xda41d242f78742 0x129c0bd86dd0516) (w 0x182c352430b891a 0x4d418543678d7a 0x1a1c185c0e90bd2 0x11041fd43a5867e)) (q (w 0xf9c34384a7077b 0x93411f851b0b36 0xe960e58151074a 0x1a82211c4110d59) (w 0x17e409a860f05ee 0x18a413985e901d2 0x43c1d286af0846 0x179a087c3190bb6))) (q (q (w 0x186a139c5d10822 0x1c2a17bc63d0822 0x60c035826700a2 0xf9c30c81e3053e) (w 0x144035807883c7 0x42c091868f0b5a 0x78e1cf831903c6 0x78c1d2c4110cd5)) (q (w 0xe24241849d06f2 0x16640c341e38612 0x65c309806b00a2 0xb24334829f0306) (w 0x123435281350a7a 0x78c1d283e70c32 0x43c13982f70906 0x14412482f680a3))))) (q (q (q (q (w 0x166c0b84051821e 0x1f1c0a386d3056a 0x43c319818387ce 0x924319405180a2) (w 0x146028867c830f 0xa4c09a8123068d 0x129c375851d0516 0x5460a8819502f6)) (q (w 0x5460a884230c51 0xcfc0c1830b0c7d 0x9ec0a8867d030e 0x132c19f810f00a2) (w 0x13c158864e80a3 0xf9c07486d30c26 0x18f2087c4e90bce 0x1af2087c10f0306))) (q (q (w 0xcfc08785e70616 0x104c207862b0f7e 0x9ac05882e8821f 0x13c0ea836682a3) (w 0x54432782070372 0x184c3c28589027a 0x3a415a841f02e2 0x166c2f385fd0c7a)) (q (w 0x93c11f824d0632 0x18ac08787bf0492 0x1460288413081e 0x3a61a481510b11) (w 0x1d42018c0b50061 0x15e41b984d90dee 0x28403085b901f2 0xcfc194807b0e66)))) (q (q (q (w 0x3e624684830632 0x3e432283490b01 0x17c4095874d03da 0xd8c33d839f02aa) (w 0xcfc19483e70d06 0x140c34386330a0e 0x14433285db0306 0x5542f8410f861e)) (q (w 0x1a0c33d86870c66 0x19f4087824f0492 0x14428185070cca 0x13c0188612821f) (w 0x3a42c4864f007e 0xcfc095874d01f2 0x141c352839f0a06 0xf9c36984cb0836))) (q (q (w 0xf12018c1830c7a 0xde437b82d70b1a 0xe7c18c87590e96 0x17f41278030809f) (w 0x1a940c1863d009e 0xd8c20d862b0bce 0x43c209840f0f7e 0xcfc19480510a0e)) (q (w 0x13e33f80318996 0xc4027840f0d61 0xc420286828063 0x48c05b850e809f) (w 0xc4205804e80a3 0x13e0cc80ca8063 0x1ee2074c6c307fd 0x6fc0af87ad04d6))))))))) (q (q (q (q (q (q (q (q (w 0x43e10e872881f3 0x4f6241849d0e31 0x2c2c041518c7a 0x1afa0aac00d000e) (w 0x1c4c31080fd0306 0xc409e863282f7 0x4f4087817a827b 0x43e09e82490062)) (q (w 0x43c018840f02a1 0x4f60a387028063 0x92424883290c56 0x43c018840f0826) (w 0x5fc2cd83bc8063 0x102c32a410f894e 0x103c32a41518cba 0xc6018817b8cbe))) (q (q (w 0x137204fc153013d 0x95a0a9c42d072e 0x6e422e41878446 0x75622080ca832b) (w 0x19e033836f064d 0x6e412d851903a5 0x7b616683fe83c7 0x19b211fc1bf08a5)) (q (w 0xd6c28b424f837e 0x9ee05b859284e7 0xb720a9c48d02a5 0x1224267428b854a) (w 0xac624384548527 0x109a164c5750c39 0x125409e42cd882a 0x826104852c827b)))) (q (q (q (w 0x78a052c5030149 0xe5436b41e3840a 0x94c04981d90922 0x9c624e827085bb) (w 0xfe2104c4a30411 0x10d414542f785fe 0x44c068428b886e 0xc41fe872885ff)) (q (w 0x189c20886a48613 0xc3e308866a8617 0x5fa1a3c21b0ba5 0xd26248859d0c86) (w 0xd1a1a8c19f06a1 0x103c31943478426 0x84c1b7c63d06cf 0x138a018c0310e52))) (q (q (w 0xf9c15484190036 0xc2401881470652 0x1a0c202867c8037 0x6e00d80318f7e) (w 0x20604083210e29 0x18ca0d9c1b30db9 0x1b2c20984b3090a 0x41415143098966)) (q (w 0x65c0bf4105853e 0x57c25787c886e7 0xf9c0a485708713 0xd461a88462872f) (w 0xef62ed840f0bcd 0x964201847b0f71 0x10ec36382c10866 0x139c36c83450686))))) (q (q (q (q (w 0x154c38042c1895e 0xff610780a7094a 0x1444073809f0875 0xe7c05384e70db2) (w 0x155c2e084ee813f 0x8cc0d381e281cf 0xc1c00582d0834f 0x166c15c83ff07f6)) (q (w 0x11dc26184c10676 0x8ce1f3848f08de 0xae4005800d0555 0x12843974403857a) (w 0x106610b879e882b 0x6ac02a827f0341 0x47c026844102b6 0x15620c836e809b))) (q (q (w 0x1c6a08fc22504ad 0x1541de41a18942 0x6ae18d82ea80ab 0xd02026c3950099) (w 0x2c429a42258ed6 0x1b1c11284ec84af 0x9fe3cf836e844b 0x3542a685070c3d)) (q (w 0xd443dc40d5811a 0x84c06a859f08fa 0xd84019815f0b0a 0x3a06ac27f00aa) (w 0x95c2c280bb072e 0x9fc02a80d505b6 0x141c08240d586de 0x1e8c1f4819a820b)))) (q (q (q (w 0xf04260831f09ba 0x1e2c08281cd0a36 0xb2409a8507020b 0x123c2d482070c82) (w 0x17ec1b0838d0cd6 0x66c103864a8337 0x141c0a581048337 0xd842d486310e42)) (q (w 0x19ac0cd8639071a 0xcfc06a827f0bf6 0x1e8a06ac48f00aa 0xba2082c2af0556) (w 0x71c101414b84d6 0x128438d86348337 0x95e00d80d50d2a 0x6c30f87670c8d))) (q (q (w 0x1b6a13fc5070942 0xb6c18442c9891a 0x1a2c12b865704fe 0x35431a86950942) (w 0x10f439142578036 0x1a5431a805504ae 0x7ea12bc01b01aa 0xcea13fc47308fa)) (q (w 0x1c00582af012e 0x123c2168403001a 0x19cc3b0811e801b 0xe34374831f06e2) (w 0x61a04bc361091e 0xc0c1d684f70ce6 0xd840e683d9025a 0x6cc018411f8766)))))) (q (q (q (q (q (w 0x76a0c3c38d091e 0x924383814708f2 0xb6e18183f88367 0x100c00687930f45) (w 0xaba006c38d091e 0x24423b81530016 0x100c00687a30102 0xdec1e6400d871a)) (q (w 0x1052048c30d0103 0x98c05585550a8e 0xa94153834082a7 0xa9e05b85a4854b) (w 0x9de2fe82770c79 0xbae31981bd0ca9 0x2b2184c7af0c89 0xb641a140a98152))) (q (q (w 0x246048839b0796 0xd0c17d837500dd 0x1be1e583c705ca 0x1bc1cd83110101) (w 0xb9c29480910076 0xee008806d0602 0x9401d831b0001 0x3441a283430022)) (q (w 0x194a000c2a501a6 0x1d9c3274011828e 0xbaa012c49d0c7a 0xc3c1e1849d0ece) (w 0x942078645081e 0x103c343402580aa 0x1e6c012403b8d7a 0x193c2078644804b)))) (q (q (q (w 0xbbc17683ea80db 0x96012836e80df 0x155429884170001 0x96c04f82090a5e) (w 0x197a000c0a7073e 0x60c32a40818306 0xc3c0188081081e 0x10142f34081804a)) (q (w 0x1c3427140918bc6 0x138a04fc5e70802 0x103c2ed84010d02 0x158c23f409f813e) (w 0x129c08782410382 0x123c35e80ad897e 0x103c056868681a7 0x186404f800101a6))) (q (q (w 0xc415483e7072e 0x123c00d84cb0416 0x72c187816d093a 0x6012808100da) (w 0x962f8840f0bf9 0x34e2e5804d0c25 0x103c2e2804d0c0d 0xd9c13b404d81a6)) (q (w 0x224026803b0342 0x45c1cb809f004a 0x46401881110236 0x13618780010102) (w 0x13402a8397013d 0x404081190062 0x9e41a84001861e 0xdc2f080550956))))) (q (q (q (q (w 0xf9c18386d305a2 0x401884630f7a 0x342000c33f061e 0x1602026c0a7041e) (w 0xd24062871d0182 0x90c3228607047e 0x19ba040c6450c0e 0xd8408f80970806)) (q (w 0xe3424786e90a02 0x412044c6d5085e 0x25c03f808d0016 0x14041b08089023e) (w 0x10b41c6848f0dd2 0x6ca044c6d5085e 0x102c33d40978a0e 0x31618486328183))) (q (q (w 0x782069c25b07f9 0x1a92082c4e507d2 0x446000810f881e 0x2b208bc03f001d) (w 0x44433d40ad891e 0x22406a41118002 0x61c018800100aa 0x444018800101aa)) (q (w 0x100c0b081ec8003 0x11cc190831f055e 0xe5c1f3859f0cde 0x5ca044c361011e) (w 0x5fc0f986cd0332 0x103c32f40d58b36 0x4247838d012e 0x1af208cc111061e)))) (q (q (q (w 0x44c012411b881e 0x96c069855b050e 0x94c117809f0236 0x5b6207864e823f) (w 0xaaa08fc103023e 0x11d40e181c101aa 0x8cc08f810481ab 0x2241c6833f0f5e)) (q (w 0x44424780ad0232 0x40a382a901aa 0xf9c18783970da6 0x12bc23f41738062) (w 0x3541f684d7023e 0xf9c36981470552 0x14c417f85fc823f 0x29c08d80d3081e))) (q (q (w 0x40c0b6806b013e 0x24c198811f01fa 0x1b4c1cb80ad02e6 0x22424783e70552) (w 0xc4088830f0002 0x1e342f8409f8232 0x34c11782530ab6 0x8cc062810504b6)) (q (w 0x86c1cb80d5067e 0x72c32a80890bb6 0x2b4343838d012e 0x1b4c088848f028e) (w 0xf9c18780010552 0xa22062c09f0062 0x2040b880a70346 0x44c035822f09b6))))))) (q (q (q (q (q (q (w 0x132040c0930be2 0x3f432280d30a62 0x17c40b081130102 0x1ac04180930b02) (w 0x86c3438059018a 0x27c2ed8655015a 0xaa404b83ed0112 0xe5c3698001028e)) (q (w 0x123c088838d061e 0x54a000c03107ce 0x254210404d874e 0xc741ad834e80b3) (w 0xb7c171831680d7 0x226202868c8103 0x24e34e840f0cf1 0x25e33b840f0d21))) (q (q (w 0x190204fc40f0d39 0x3ba053c21b041e 0x5fa056c4c10f12 0x1b7a062c26b0b0e) (w 0xd6416980c5049a 0x2403080ed00ca 0xb8c094812f015a 0x13042588727070a)) (q (w 0x18628383ab0646 0xe141ef81370101 0x18603085070756 0x147a032c2170bbd) (w 0x184049408188ca 0x6c000809680c3 0x6c2c1406180c2 0x104434840ad8002)))) (q (q (q (w 0xa7a069c623018b 0x194c124814d04d6 0x3b6283805501ab 0x152077c2b50539) (w 0x4348808901f2 0x1a44204868c8113 0x194c02e814d0296 0x188c02a80790132)) (q (w 0x3b409780010112 0x1743bc858e80ab 0x7ec020846f0962 0x9ac14e81b50a46) (w 0x6fc1248507029a 0x4dc03c8653003e 0x7e02a84cb0a7e 0xebc03583d709f9))) (q (q (w 0xc741ad8273001a 0x104434e400d8962 0x184006806b8c4a 0x15400f80d30a0e) (w 0x440068092803f 0x7c02a80610a0e 0x2640618564801b 0x25a00fc1bf0f5a)) (q (w 0x12c400f400d801a 0x1a413280f2803f 0x71c19280c303fa 0xf5435c40558962) (w 0xf4401c83af06a6 0xe6283861f0962 0xe423b846b0d35 0x7f42b281ff051a))))) (q (q (q (q (w 0x141c30f84b108be 0xa3438e851a8073 0xf4c2a884e080d3 0x11e4236847d00d2) (w 0x141c30f84b10072 0x7140f780ee8073 0xa7411682b48113 0x7c40c581708133)) (q (w 0x137c04c826b0522 0x41c27580f10c3e 0x226283808900c2 0xab40a08015031d) (w 0xf3c1ea84d5069e 0x9ac0f886b908ee 0x22426182b5053a 0x324283861f0962))) (q (q (w 0x141c2758055091a 0x5601c8061020e 0x55c20f804502ed 0x32400a82950a36) (w 0x4dc00f809b0072 0xca428384eb0c3e 0x19437a4015801a 0x18dc052869f0932)) (q (w 0x54006801b0022 0x152c29b81d0803f 0x28410b80d10a66 0xa5428d806902ae) (w 0x4431b801f045e 0x187c2fa810b00e2 0x141c00a85df09d6 0x1a7a006c00d0036)))) (q (q (q (w 0x3418740118932 0x143c05f83c0801b 0xc5c17c851b00a2 0x141c1ee81cd07c6) (w 0x4dc09a809d00c2 0x103c3794015801a 0xd7c069801b0d3a 0x141c1e1861f002a)) (q (w 0x5200fc00d026a 0x56006801f06c2 0x141c30f801b00d5 0x35200fc00d026a) (w 0xe600681350a0e 0x1a4412b84070d19 0x1a22022c01b0cee 0xe3401c8045003e))) (q (q (w 0x3409a809d002a 0x1db4023401f8786 0x7c1af80bf01ba 0xe4430f81370072) (w 0x3409a8015071a 0x103c2a2400d8a0e 0xb2c3dd401582aa 0x4ec2c0401f887e)) (q (w 0xe62008147049e 0x65c0e282b50501 0x79a022c04103fe 0xabc1a74047829e) (w 0x12dc1664051855a 0x10c08b40558972 0x6c000868a80c3 0x1a611b828480cb)))))) (q (q (q (q (q (w 0xcf2038c25f0979 0x103c2c04089840e 0xfe40ce84448133 0xebc3c0409b87fe) (w 0x2961d58780813b 0x9c2068c3e70ae5 0xedc20140d3842a 0xc84041833681ab)) (q (w 0x9243ca40ed892e 0x3c6059835481df 0xf1207cc2b90669 0x41624383770e8a) (w 0x882083c3150791 0xb3c3bd41118376 0x71c06181fe8227 0x1e8402241178962))) (q (q (w 0x1ef40f9803702ee 0x15f2022c4af07ce 0x48c3994119811a 0x88c0c283728237) (w 0x4624e8010823f 0x58c065819f0405 0x88c0ee4129895e 0x18c234412f837e)) (q (w 0x17e24a805f025e 0x1c5a031c0c305a1 0x11fc11382290e72 0x6fc1f384af00be) (w 0x20c37c405f892a 0x5341f6818d03c2 0x6fc1f3816302fe 0x7fa097c05f092a)))) (q (q (q (w 0x12bc09781bf00ba 0xfb40c681e080bb 0x4a209bc495029a 0x17409b817f00c6) (w 0x4bc2b983fb060e 0xf9c257800900be 0x1be42104009837e 0xb8202ec495029e)) (q (w 0x92c1ff809b02ca 0x6fc1f384af00ba 0x9040bf405d8012 0xaec09b81e1083a) (w 0x53c1f883ed0df2 0xfe40658165055a 0x6fc1f384af07f6 0x42202fc009092a))) (q (q (w 0x110413c80670b3a 0x186402e80f5097e 0x17c24a81bf07ce 0xfb40a782be80c7) (w 0xc9c16f841d0b2e 0xf9c25784c708fe 0x18c0048495037e 0x53437c813680c7)) (q (w 0x19e24a81bf07ce 0x176033806300b9 0x110c09485610ae5 0x6fc1f3805d02c6) (w 0x104c2b5405d80be 0xaaa02fc14f0b02 0x53c031c3f10ae2 0xfec1fc8165055a))))) (q (q (q (q (w 0x174004849507ce 0x2642c440f5895e 0x1254031814f0133 0x4dc19883f080c7) (w 0x13d413c847f029a 0xdc09482030456 0xf9c03181650ae6 0x1740048495037e)) (q (w 0x18a02ec0f5095e 0x150a07ac3e70012 0x1072084c4af059e 0xaec0f083ed0482) (w 0xf9c15580210046 0x17c1f84021892a 0x58c033817f0042 0x6fc25783ff0f7a))) (q (q (w 0x42407a8009092a 0x1072010c3e700ba 0x1c191847f09ae 0xfb437c82bb03c2) (w 0x19c156814f07e2 0x2424a81bf095e 0xb2c1f3810901ea 0x1af2003c05d0042)) (q (w 0xc8c3ab40098ce2 0x8e05d803c8043 0x6fc0c485a104b9 0x1760e280d6807b) (w 0x36a02fc4930e69 0x12940d540678246 0x11e04a804681b7 0x3c204ac3230149)))) (q (q (q (w 0x128c03840a5864a 0x3c624881b280e3 0xb02026c4a10099 0xe431940f58942) (w 0x51c09d85948073 0x1ef431d8401049e 0x4a603680390816 0x176c20580070bc5)) (q (w 0x86c097c3470206 0x4ee003863c826f 0x4ec16a85af0c75 0x1b401c840b081e) (w 0x84c10581370252 0x16e201cc033067e 0x4a61d385670e7a 0x11201cc03902f5))) (q (q (w 0x1b40af838907ca 0xc41f3836f040e 0x56c01840458066 0x4f415a82fd02e2) (w 0xcc02281470f8e 0x1ca4194833f0072 0x181c20786128073 0xaa40a386e0808b)) (q (w 0x1f2a09bc3e7092a 0x2f4007413b8116 0xad40b841538166 0x19c20aac1470f8e) (w 0x6437e41578906 0x46624b808f0232 0x4ca0b2c4830ee9 0x6fc2db413388ce)))))))) (q (q (q (q (q (q (q (w 0x5ce24986da82db 0x60e0bf84c70ddd 0xdba0c2c2fd06dd 0x9241b741878f8e) (w 0x25404e800a8313 0x25626284fa8017 0x19e204ec3790d25 0x100c3c8418b8002)) (q (w 0x44e05e8112831b 0x2620c7c1bf0f4d 0xddc1964197815e 0x400d86908333) (w 0x67e1068270833b 0xe8c22880e7089d 0x83c24f855904c6 0x30c04c40a38146))) (q (q (w 0x126c34c40c38192 0xac02040e7893a 0xdf42f9402b805a 0x19434b402d86ee) (w 0x1b14014828a80cb 0xe7c250855f08e2 0x68624384468053 0xb0c24383190331)) (q (w 0x20c0f041998036 0x4c01441a38386 0x1b6437d80db0656 0x121c2d585b109ce) (w 0xe7c0d0831906ee 0x2f404c402980b6 0x6c000860880b7 0x16e02d866681b7)))) (q (q (q (w 0x16e02d80b30ccd 0xe8c131810d04a9 0x6c32c41a18946 0x91c1b741ab8cae) (w 0x6d620183328367 0xdba05cc0b90ef9 0x70c1b74087810e 0x4fe09f836e8377)) (q (w 0xdba0e1c1db06dd 0x7741b741c583be 0x74611d836e839b 0xdba0edc24506dd) (w 0x7641b7408f811e 0x1f603e836e83b3 0xdba041c08306dd 0x12441b7408b8116))) (q (q (w 0x77e24b836e83bb 0xdba0f0c49506dd 0x6fc1b74145828a 0x7060e0836e837f) (w 0xdba0a3c14706dd 0x53c1b7414d829a 0x79e396836e829f 0xdba0e4c1cb0391)) (q (w 0x7d41b74017802e 0x7b6128836e8397 0xdba0f7c59d06dd 0x14841b741f18842) (w 0x7de0fb836e83eb 0xdba0fec28f06dd 0x168c1b7420989fe 0x7e60fc836e8437))))) (q (q (q (q (w 0xdba03cc07906dd 0x13cc1b742218e2e 0x89e2bd836e8447 0xdba093c12706dd) (w 0x1d741b742298ee6 0x8b6383836e8457 0xdba119c78f06dd 0x1ebc1b7423b8efe)) (q (w 0x9063d5836e847f 0xdba121c70906dd 0x6041b741bd837a 0x916162836e8303) (w 0xdba123c38106dd 0x93c1b742498a56 0x9362b4836e8497 0xdba127c43106dd))) (q (q (w 0x173c1b740fd81fa 0x94e334836e84a3 0xdba08ec11d06dd 0x4f41b7425785ba) (w 0x3c6078836e827b 0xdba023c04706dd 0x3bc1b740ed81da 0x1e003836e81df)) (q (w 0xdba01ec03d06dd 0x4dc1b7406380c6 0x16602c836e826f 0xdba09dc13b06dd) (w 0x5541b7416d82da 0x4ce099836e82ab 0xdba08cc11906dd 0x68c1b7418f831e)))) (q (q (q (w 0x6e60dc87768347 0x6d212ec36b01e5 0x6d61ad831d0926 0xb0a12fc1fd07e1) (w 0x11d40e242658036 0x8e413e427788ca 0x4437a427d890e 0x7a401380888503)) (q (w 0x1c9c0e48020804f 0x104c09e866a8043 0x1c440c480898cee 0x7a618182f68393) (w 0x3c2035c00100d5 0x7242838711071a 0xaaa035c1c900d6 0xd6c03b80ed0016))) (q (q (w 0x11dc035821f04e6 0x7241c6822d08de 0x2e38881890a0e 0x1ae0ee81890399) (w 0xc3a03bc14503b1 0x1c441948189027a 0x104c335400b8016 0x6ec0a280ac81db)) (q (w 0x77411d81cd03b2 0x1c04840ad8036 0x4be09785d681e3 0x19aa0e4c4630cd5) (w 0x166c0aa40fd81fa 0xd2c2b64155830e 0xb404e85fe830f 0xfec38783fe813b)))))) (q (q (q (q (q (w 0x87e18a843883bb 0x192c32380390c91 0xcbc33a8292845b 0x153c292871f0b6a) (w 0x116c22b845903a6 0x84c24280730e36 0x4d43e5423b846e 0x14c080428586be)) (q (w 0x97411940538752 0x8ac15581b303a2 0x2e40e5824303be 0xe62080c08f06ba) (w 0x1bb41b4811d0312 0x9b409a802f058e 0x23c05e86cf01be 0x90c0e582f106ba))) (q (q (w 0x8ac15e81008457 0x19aa080c0930396 0xa54209822b82f2 0x38c0a7867b03b2) (w 0x184185425d8116 0x762002c00504ba 0x5e2030c08b029e 0x19ac0a780430352)) (q (w 0x1bcc03081850826 0x89c27d4005800a 0x7c2030c3b10a0a 0x16d42ab81eb036e) (w 0x98c1bf84b509a2 0x181c2f886870946 0xcc24380ed0c8a 0x18400b81b3045e)))) (q (q (q (w 0x31400c813304ee 0x38c16180b90142 0xd7c33581b101ba 0x14142813504a6) (w 0x1608080930116 0xd7c09a81810131 0x104c10d866a802f 0xce0d981d88033)) (q (w 0x1f40c080190de5 0x24c0028017001e 0x18625480948033 0x12c024811103ad) (w 0x14ec29c805301ee 0x98c26885b50b56 0x192c03086a9096a 0x6440fc836506da))) (q (q (w 0x614146829901e6 0x394351822f03a2 0x7840e640498216 0x17241bf80490097) (w 0x48c37281310b7e 0x199424180190e4a 0x8cc34581530506 0x1f40dd806b0586)) (q (w 0x24c0808017001e 0x3043504005800a 0x66087867a802f 0x5a2024c1470cd5) (w 0x19ac0178035081a 0xd7c05e80e1007e 0x24c0028019026a 0xbe0438032800b))))) (q (q (q (q (w 0xce03e81bb0389 0x1af201ac4130d05 0x193c2fe86130342 0x76c0aa803080a7) (w 0xc3c1e181bd027a 0xfc04c4005800a 0xa7c0e080d680c3 0x4ac017824f0546)) (q (w 0x119c23c81cc805f 0x5fc17a829c80d7 0x67c327408784d2 0x2e611483a4812b) (w 0x316114866b012a 0x35e34583a10c11 0x21c28180c50585 0x704002806b023a))) (q (q (w 0x7640a6804b037e 0x19dc1898526810f 0x17cc13180ab021a 0x36c000819d0c8e) (w 0xec002833f00ca 0x14161826500f2 0xdf402940c5810e 0x1af435285fd096a)) (q (w 0x36e0f0822080a7 0x14a071c1bd0749 0x21c06280db0172 0xbc04385088173) (w 0x2b4335402f8172 0x1341b1820d0d9e 0x95c01d86470c12 0x4ac017801b00f2)))) (q (q (q (w 0x21c002833f0172 0x1401c8088805f 0x824025407986c2 0x1419f86cf01ba) (w 0xbc03c802f026a 0xad40dd80ea805f 0x19c13385a70132 0x764035813f00ee)) (q (w 0x132017c30f005e 0x12e306864b041a 0x12d4130809d04a9 0x19ac0de868a80d7) (w 0x1834325804b02ce 0x182025c0050d52 0x64c1b082450232 0x18401c809680c3))) (q (q (w 0x262030c30f000a 0x86c12f80030536 0x1419f81e1028e 0x9440918295030a) (w 0xcfc0308363005e 0xe1878329000a 0x129405584810da1 0x191c06b8609005a)) (q (w 0x6cc11780050d16 0x25203bc1890586 0x62416180798822 0x42c03b81bd0cd6) (w 0x9d40ed82690542 0x14030802f0006 0xb0c03c80048007 0x74415a866b0312))))))) (q (q (q (q (q (q (w 0x1342001c02f0006 0x41c2c686c90902 0x171c01684b5073e 0x1407185f30d2a) (w 0x62416181b3045e 0xb4071868a805b 0xa8415a83a4805b 0xd5c30685b304ce)) (q (w 0x1aa432585f706fe 0x6cc1178005019e 0xb424381d103b6 0x62416180610006) (w 0xa41df4077805e 0x12d41cf84d1020a 0x1a3a014c377090e 0x4c19c839d0152))) (q (q (w 0x15425284290332 0x134c37b82b10972 0xc5408a858d0e8e 0x194430085cd043e) (w 0x1dc1bb80290d6e 0x19940168319090e 0xb0c0d9822f000a 0x64400180610312)) (q (w 0x1852009c02f030a 0xa632886010dc6 0xa425a86b50401 0xc6419f837704c2) (w 0xdfc1ab4029890e 0x1aa432585f70c1a 0x1aa014c4870052 0x1a54111810d094a)))) (q (q (q (w 0xe940de85f30c8e 0x7d412c80290096 0x4c02b8131024e 0x6cc1178005067e) (w 0x18401781890586 0x21433540138006 0xbc0e881db006a 0x6cc02981230026)) (q (w 0xb0c00180610026 0x332001c02f0312 0x1ccc0a3821b0536 0x184002833f037a) (w 0xc0c28299052e 0x1e43354013805e 0x140c482c30026 0x4ec0cb4013805e))) (q (q (w 0xbc00182990efa 0x5e2014c01300ce 0x2bc06c8099028a 0xbc00182970052) (w 0x6f4009811b00ce 0xc3c0308005067e 0xc2001c30f047e 0x22c209866b026e)) (q (w 0x552002c003011e 0x1044335803f03ce 0x22c04c86830062 0xe002800300fa) (w 0x8a002c03f0cd5 0x12d413e4013837e 0xa608980308047 0x19ea016c1750cd5))))) (q (q (q (q (w 0xc743c0805104e6 0xfe0ef81a2805f 0x992025c2050329 0x122c0dc40518462) (w 0x9e24f802680a7 0x77202ac12904c9 0x6bc3354057894e 0x19e0a0866a80c3)) (q (w 0x19aa035c1a90cd5 0x51433540438086 0x1e60ac866a80ef 0x19aa042c15b0cd5) (w 0x57c335408782c2 0x2760a1866a812b 0x19aa054c1490cd5 0x5c433540ab82ba))) (q (q (w 0x2be0b7866a815b 0xfc205cc1770cd5 0xffa062c1e10092 0x102066c4af012a) (w 0x45c04c40d7812a 0x2543c140d98086 0xb4401b82e881b7 0x112071c0cd04d6)) (q (w 0x1b41078045809a 0x39604985050076 0x3ae10380030779 0x3ac04980450075) (w 0x116036850501ca 0x13c2072c07f01b9 0x2ec04c40eb8086 0x392076c4cd01c2)))) (q (q (q (w 0x118405c40e58162 0x1844068804f0196 0x11ec112404f82c6 0x28402081ff04b2) (w 0x139c257809501ea 0xf9c07440cb8db2 0x262027c4af009e 0x145402740f3800a)) (q (w 0xcfc274840f0c8a 0x3b207ac215040e 0x25402740f381e6 0x1343228411009f) (w 0x13a407a840f0c0e 0x19da026c031067e 0x2a405640f58002 0x2be03380ae81ef))) (q (q (w 0x40605580c90081 0x65a082c2db07b5 0x1dc0c740b5816a 0x2ec05587a0820f) (w 0xf9c05485708217 0x43e00286e6821b 0x72a014c31d0051 0x14340764111857a)) (q (w 0x22c03b81d881db 0x36604a80d880ef 0x77c0dd80490389 0x8ac0b5802c822b) (w 0x7fc02e80b88233 0xc32d405d8082 0x12cc08dc20b040e 0x19413886a6823b)))))) (q (q (q (q (q (w 0x1241204123867e 0x3c054802c824f 0x1a8404a80bb0162 0x41c34541298182) (w 0x964007860d00aa 0x7ec05080b1016e 0x12bc0df801303fe 0x3e06086a1012a)) (q (w 0x4a40a580610171 0x1c6c32d86a1012a 0x3e24e80c1001e 0x10c04c80b10f31) (w 0x12bc04a800f000a 0x1a007c0c10d42 0x12040078671042a 0x1a8419f80650d4e))) (q (q (w 0x474325400f8182 0x1a9c240849d001e 0x932007c33f00ca 0x82c32580bb0156) (w 0x1f404c84b30432 0x1aa4240849d0116 0xcfc03286a7001e 0xc10a81228027)) (q (w 0x18402180ae80ab 0x11f40e381830132 0x42c04a846d08f6 0x1c44001407d81b6) (w 0x25422083f28117 0x1f6253807d01b6 0x1aa4045864b00aa 0x1dc2007c017001e)))) (q (q (q (w 0x34200bc64b0236 0x1e6c32d4055812a 0x90400b408b801e 0xcfc03286a70092) (w 0x22c007865b0026 0xb2007c6a50822 0x9bc080401380ba 0x2c0068644802f)) (q (w 0x361b083e08017 0x3ca029c23900a5 0xd8409a80e501d6 0x10bc04e83ec80bb) (w 0x10c04c4065891a 0x2be0e3808b800a 0x2c605580c902d9 0x1cda05bc0e70965))) (q (q (w 0x73c0cc40b98256 0x326388806c8183 0x25405f80d90025 0xef4072c3e70212) (w 0x32401880e7894e 0x60c23e818681e7 0xf9c246806504f2 0x19604a80d103aa)) (q (w 0xc403282110585 0x324079817b0032 0x7cc01b80128033 0x129c1f380d100ae) (w 0x32400c80d1812a 0x9e40cd40198062 0x2a404e80c30132 0x129c20786bb0476))))) (q (q (q (q (w 0x3ce04a83e70212 0x11b412c80c30405 0xfbc1f580690152 0xa4c1598425089a) (w 0x1c7c2ae85b5065e 0x74c2a7854b0a4a 0x1ec422d845708b2 0x3cc3418685046e)) (q (w 0xf9c03280e700e6 0xc404a8483094e 0x24c0bd82130192 0x2b200cc0190072) (w 0x11040c1806100ce 0x9fc23d80990d9a 0x36c00b81170102 0xc4036826f012a))) (q (q (w 0x33200bc7110032 0x15a032c0db08f6 0x9bc0208065006e 0x1b406d847b012a) (w 0x1c4400b80190062 0xbcc3ca81d8802f 0x7841f683f10df2 0x1b200cc3e70092)) (q (w 0x10600b8031000e 0x5ea02bc1c10385 0x762020c0410ec6 0xfc437c82f301de) (w 0xf9c02481e107da 0x25c01880170082 0x1061798794802f 0x5a032c411002d)))) (q (q (q (w 0x1be200bc065006a 0xc2ea403583ee 0x81c32040658c82 0xe1c00a40678426) (w 0x16e1ae805a80d3 0x15b416781c70131 0x25425480c306b2 0x13d40e383f680e7)) (q (w 0x1cc08483fb0132 0x43424983e70186 0xc7425480c9012a 0x10aa039c0170062) (w 0x6ec04c8081810e 0xfc420184c500be 0x43402483e7003e 0x12a4018807303be))) (q (q (w 0x7e3088017063a 0x262039c00702d1 0x29c097408d811a 0xfc404e8182814f) (w 0x75424983e70806 0xed418e8031002e 0x5c00f80c90772 0x1240c6409d8c22)) (q (w 0xee41da81df0062 0x184400b801f013a 0x2763e7803b003f 0xef425880e50061) (w 0x276388809d00da 0x1982054c3bb01a9 0x30e32b865b06ee 0x12b4063810d0131)))))))))) (q (q (q (w 0xebc0da40c7863a 0x1ed407b40c98756 0x45c1fd82cb0132 0xf9c04a80cd0212) (w 0x1fc04540cd8962 0x37403d808a81ab 0xebc082407b81c2 0x3ea06dc4ad0596)) (q (w 0x39e2c8812100c2 0xebc064838b0029 0xb8405e830481e7 0x8c378805281ef) (w 0x5f422180e28047 0x12bc04a80e907f6 0x1ac11e405387ce 0x4a035c59101ce))) (w 0x12bc04a81ff015e 0x1fe03f808c8027 0x46c10f01ba 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980287575),(1,12953264180),(2,84121834545192),(3,15503646772),(4,139645762273336),(5,139103321989192),(6,77379554490085665704255641),(7,123155570753623),(8,17047404663),(9,1040432129505411112),(10,14631420108),(11,2089172),(12,1135034113917878312),(13,16979255381),(14,14020097521897922011165),(15,2089175),(16,5132058769976014962597928430387253),(17,38388006841619662028316701),(18,1277980),(19,11437260579666835972103),(20,972895731307454599),(21,104465886683271),(22,91270472073256),(23,5132058763326553974796694338666568),(24,230),(25,1098968479300739124),(26,9002965974456363819060),(28,15100207189),(29,2080894),(30,74357940782199408342237236),(31,959370085729984564),(32,138554371514557),(33,84121834528808),(34,9482639881463565566110),(35,14295277620),(36,11073388584),(37,11363577191111229612061),(38,711638567696916533),(39,1144041313307910184),(40,38387158345452511361024053),(41,9371986438619072487464),(42,127006882062376),(43,1098981675722113076),(44,117109934825524),(45,8523395679382884524164),(46,8301994206005082398760),(47,9224480049370997866674),(48,106114751766568),(49,1017930623573082164),(50,819690320177823768),(51,105565330546741),(52,1139532216055480524),(53,1153027618150522920),(54,1490998),(55,134155586904269),(56,1720444884026351671),(57,12281348137),(59,846760851511083048),(60,96218475716648),(61,7969714102104837242920),(62,9408879915220948164648),(63,117108257235078),(64,9076838540038265430056),(65,117107988783156),(66,127005338427432),(67,127004801294376),(68,116560849698868),(69,84122438541352),(70,4381527885208174547434160374743070),(71,117108257234996),(72,15436283928),(73,1753174),(74,127005875298344),(75,1736788),(76,9798992004),(77,9372054001961546662086),(78,14428839976),(79,14362001481),(81,572010482681241625),(82,9076770979995400216723),(83,105565331324985),(84,1004420928699408543),(85,100616522227752),(86,96768164659240),(88,968374534258720808),(90,87421443301508),(91,126458199441464),(92,7969862720892540354693),(96,102762273727453680422559797),(97,9298167936027263213632),(98,124257967702056),(99,69823657405504590424719400),(100,1013432526470570197),(101,1022608294667887204909382819880),(102,1144041313375019048),(104,1148544912935280680),(105,68725315641385),(106,959350843269783592),(107,1040435979809374248),(108,69823399006939383589814312),(109,571996610760679657400771928224),(114,9076838533988804141096),(117,8301994206003068969000),(118,7969952807179208827016),(119,1067465274826399796),(120,100615514914840),(121,1013432526336352469),(122,139094060073032),(123,609131789255712106652380577924),(124,1013428677710028948),(126,103366374359080),(129,100065759207481),(134,127007888285736),(136,968391028141760564),(137,8523368657784918974599),(138,959348094355800104),(140,8486322019207656554536),(143,12819341489),(147,100615246479400),(156,262474118076930293647676858374),(168,15436611648),(171,8523522104),(178,64876890824759),(180,1884201),(185,129757875970212),(189,1572928),(191,12483674284),(196,139101174472756),(197,139102583955528),(199,959367336950964276),(201,8301994206003069091976),(211,314471832996512338944708681748),(213,1139528367697559616),(214,8523849784),(221,12013690932),(223,12282388532),(226,1098976176620339252),(228,130857387352104),(236,103365100077108),(240,2007092),(241,314471831225602389870454898708),(244,1108012517094465743),(246,1153060604707446836),(247,139100905914420),(249,1108012517093875847),(254,124805576818740),(256,14093884498192559169598),(277,96768030212136),(278,963886880704430134),(289,990910129816936500),(291,604171564736004140367616573464),(292,135802303840308),(293,100615582687284),(312,8389320760),(315,135800693096500),(317,716156463525953590),(320,139652338483253),(339,869295344537821337),(347,17047142519),(353,2064508),(356,139104060498084),(360,117661570228358),(422,14966907031),(455,1139534415213011092),(478,1245208),(524,5838905369),(526,138554371571884),(542,8523358261),(605,824242854582845512),(612,105565330546729),(672,12987079838376689066064),(678,7084373967159050666048),(681,3383607),(709,1139532208202645532),(732,1540282755446382614),(734,64878971199529),(776,41),(824,8523776056),(857,8302007711304795758740),(864,7919542328),(868,3416445),(876,3383679),(889,977365238222078024),(890,7919304757),(891,3416405),(898,64878971117621),(904,450613),(909,7919378485),(920,4362526773),(935,11437553318590417379366),(948,8389058613),(952,8389066807),(973,5839003701),(974,7785340984),(991,1884233),(998,8523284533),(999,8523259929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2604076,get4 s2604076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2604076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x49435980d501d9 0x18420e40af86c2 0x4e2030c22b07da 0x3340294027804e) (w 0x1bc0f4801480a7 0x8624683e70042 0x85c242801f0011 0x1e7434e4009881e)) (q (w 0x103c10b84850012 0x7c3284009877a 0x7c32c406f8c92 0xe4c03440cd8cc6) (w 0x96c013874e80d3 0x1a7400f86bc804f 0x39e02a864681c7 0x2400f87cf0d0d))) (q (q (w 0x3a620c80090cf2 0x2e32a800b0cf5 0x1a1a076c0f50cf1 0x1a5207ac679003e) (w 0x55c33b40fb802e 0x2407485da8203 0x4c05d82d08013 0x15407283070177)) (q (w 0x2402ac4af0392 0x39433c40e98d5a 0x103c0188009095e 0xeac07940e581d2) (w 0x193a02dc10d00b6 0x9a074c0e50e22 0x1b640d2844b00e2 0x15240d381e30aa6)))) (q (q (q (w 0x12140258075046a 0x26c1a6807a804f 0x842c583db01b6 0x9409687690d0a) (w 0xec25683e7004e 0x1b4103867f003e 0x2433d805b0cee 0x2e404c4021881e)) (q (w 0x1ec05980bd0116 0xb0c09a8023004a 0x19dc010800b0caa 0x1b433d820700b6) (w 0x394049801f0076 0x24074840f0de6 0x2bc302400b8062 0x23200fc00900ba))) (q (q (w 0x180c09a80eb04f6 0x241b0801f0c82 0x8607f804c803f 0x193a011c79b0015) (w 0x24007801f0042 0x13a4011804f0e22 0x13a00fc00b067e 0x354070402181a2)) (q (w 0xffa012c00901ba 0x5ea013c087006e 0xea01bc009026a 0x9e03f8027094e) (w 0x129c1d981e90019 0xcdc1c180150076 0x3e40c9808b0642 0x9405a8045004e))))) (q (q (q (q (w 0x8c010803702f6 0x124c0868361003e 0x2c004800f067e 0x2ec004400d87ce) (w 0x8b407381c9060e 0xcfc242800d0e0a 0x240078039093a 0x37a005c0310016)) (q (w 0x1ba006c0bf01b2 0x1e7421e800900aa 0x3e3988213090a 0x1f401d401582f6) (w 0x24388801500da 0x4342a68012802b 0x1c4400786410012 0x193c035804c801f))) (q (q (w 0xf0c28480530bde 0x2c00a800109d2 0x3e007871107ea 0x742d580cb00d9) (w 0x541cf8499001e 0xb0c38883f50016 0x1b2007c0930002 0xd74014807f001a)) (q (w 0x360048711001e 0x5c008871b0cc5 0x4e38d8658801f 0x3a00ec71b0355) (w 0x304268400f801a 0x32c2d5856f003f 0x1c6c03386570186 0x44242839f04e2)))) (q (q (q (w 0xfd400583c3002e 0x3c00682c3096a 0x3400b80110026 0x3400b8011003a) (w 0x3400b8280801f 0xa9c02686908027 0x1c440068647012a 0x2600a8009001e)) (q (w 0x121437b86c9003d 0x35c322400d86ee 0x80405082d704b2 0x16342dd85b90a82) (w 0x4c1bb800d0af2 0xe7c38882c3096a 0xfd4005801500a2 0x24c004801b0012))) (q (q (w 0x3d2004c031013a 0xcfc10a84850ce2 0x1f32005c0090826 0x3607a8009042a) (w 0x24209800b01d9 0x104c006400f8652 0x34c342400d8012 0x340048413001e)) (q (w 0x2410a86f4801b 0x2c00680170022 0x45413b80f68013 0xc741ae808f0092) (w 0x262005c0090222 0x12b408982cb014a 0x340b4800a801b 0x444161824300d2)))))) (q (q (q (q (q (w 0x2e004835d063a 0x2c16180010125 0x12b4018400b877a 0xfc26b805e801b) (w 0x2a4063800f8376 0x12b41f3817307e2 0x19ec05186070062 0x3d418e804903c2)) (q (w 0xba008c0090002 0xd6c04180c9001a 0x441e1838f071a 0x2e00582c30012) (w 0x18a006c009001d 0xf9c0b9800d0102 0xc7402487bf095a 0x2e161800b0012))) (q (q (w 0x49c02c80830131 0x3600481bf0162 0x62c005c00b00da 0xb0c000809f0586) (w 0x1dc4000c6110016 0x9240f982468017 0x31417980ef00c2 0xfc2007c3e702e6)) (q (w 0x132c0f081730082 0x4600480490002 0x764008820b02a1 0xc264804903fa) (w 0x4600481e5011e 0x426581e1001d 0x29c04880090092 0x7940058011041a)))) (q (q (q (w 0x6ec04181c4801f 0x83c00540118012 0x63c036400b801e 0x1752007c0090092) (w 0x3e004800f01e2 0x12ec33c84b10079 0x176c04780030496 0x104c00481e10c8a)) (q (w 0x192009c00b001e 0x3c00084810b7a 0x24009849d0016 0x3c00480728027) (w 0x2007c00b0026 0x1e74005806f035a 0xaa009c0010902 0x2ac056802d023e))) (q (q (w 0x1c00680b6802b 0x5a400480010902 0x60048013000e 0x264036801501f9) (w 0x8740248011008e 0x2c0f0800f0002 0x10c08c40018012 0x15c0bf400b8132)) (q (w 0xb40f6807903de 0x1600480050456 0x1dc016808503dd 0x1404c800b0086) (w 0xb0c002c0090066 0xa0c285804903c2 0xc2005c0090786 0x2400084cb0032))))) (q (q (q (q (w 0x400b800b001b 0x3e15b86c08017 0x2c2ee80170206 0x17aa005c6110002) (w 0x4600480cd0006 0x2c004800302f5 0x404b400b877a 0x2c06781030d82)) (q (w 0x4e0008017056e 0x22200ac7710d25 0x540c480090002 0x195c0048001041e) (w 0x1b0400580130002 0x5c15b800b041e 0x762005c06d0002 0x2400081e1006a))) (q (q (w 0x5600086908027 0x1a00cc00903c1 0x2402440078012 0xe00480028037) (w 0x2600b82b702c9 0xb2400284db0025 0x197a002c0190036 0x542f380030012)) (q (w 0x55c35440038002 0x1a2c0018017041e 0x55a004c00b0002 0x43488003041e) (w 0x1a72001c33f01c6 0x2434880030072 0xef2001c64f0002 0x341618031000a)))) (q (q (w 0x41078100800b 0x160018005081e 0xe00284110005 0x1600b80390d51) (w 0x407d8017001d 0x82c00840098006 0x40018017041e 0x407d80050012)) (q (w 0x603680030016 0x80070061 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h52 h60 h64 h81 h92 h100 h114 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2604076 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1392 u92 92),(R Z2645 u116 116),Z3960⟩,⟨Z492,Z1603,(R u60 (R u57 Z2947 57) 60),(R Z4109 u100 100)⟩,⟨Z748,(R u101 Z1986 101),Z3293,Z748⟩,⟨(R u21 Z1085 21),Z2354,Z3735,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1470,(R u101 (R u85 Z2745 85) 101),(R Z4022 u100 100)⟩,⟨Z512,(R Z1657 u92 92),(R u57 Z3011 57),Z4134⟩,⟨Z806,(R u121 Z2100 121),Z3333,Z806⟩,⟨Z1180,Z2389,Z3840,Z1180⟩⟩,⟨⟨Z178,Z1533,Z2850,Z4050⟩,⟨Z550,Z1765,(R u121 Z3137 121),Z550⟩,⟨Z921,(R Z2191 u44 44),Z3519,Z921⟩,⟨(R u121 Z1268 121),Z2434,Z3886,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z443 65),Z1571,(R u57 Z2928 57),Z4077⟩,⟨(R Z616 u92 92),(R u101 Z1894 101),Z3207,(R Z616 u92 92)⟩,⟨Z972,Z2262,Z3620,Z972⟩,⟨Z1339,Z2486,Z3931,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1400,(R u52 Z2654 52),Z3970⟩,⟨Z498,(R Z1632 u64 64),(R u57 Z2953 57),Z4114⟩,⟨Z774,(R u101 Z1998 101),(R (R Z3311 u120 120) u124 124),Z774⟩,⟨(R u85 Z1107 85),Z2365,Z3756,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1488 85),Z2768,Z4027⟩,⟨Z528,(R u37 (R u1 Z1678 1) 37),(R u121 Z3037 121),Z4140⟩,⟨Z813,Z2117,Z3352,Z813⟩,⟨Z1213,Z2402,Z3868,Z1213⟩⟩,⟨⟨Z261,Z1539,(R u52 Z2865 52),Z4055⟩,⟨Z558,Z1788,Z3155,Z558⟩,⟨(R u114 Z925 114),(R Z2195 u44 44),Z3563,(R u114 Z925 114)⟩,⟨(R Z1282 u81 81),(R Z2459 u64 64),Z3909,(R Z1282 u81 81)⟩⟩,⟨⟨Z455,Z1583,(R u121 Z2932 121),Z4082⟩,⟨Z647,(R u101 (R Z1904 u69 69) 101),Z3211,Z647⟩,⟨(R Z985 u81 81),(R u101 Z2304 101),Z3666,(R Z985 u81 81)⟩,⟨Z1363,(R u114 Z2586 114),Z3938,Z1363⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1406,(R u60 (R u52 Z2665 52) 60),Z3976⟩,⟨Z503,Z1640,(R u121 Z2979 121),(R Z4120 u120 120)⟩,⟨Z787,Z2026,Z3319,Z787⟩,⟨Z1129,Z2371,Z3764,Z1129⟩⟩,⟨⟨(R u65 Z125 65),Z1507,(R Z2803 u120 120),Z4035⟩,⟨Z541,(R u101 (R u65 Z1704 65) 101),(R u121 Z3041 121),(R Z4154 u120 120)⟩,⟨Z820,Z2152,Z3432,Z820⟩,⟨Z1222,Z2414,Z3876,Z1222⟩⟩,⟨⟨(R Z298 u69 69),Z1544,(R u57 Z2915 57),Z4064⟩,⟨(R Z588 u44 44),(R Z1813 u100 100),(R Z3181 u64 64),(R Z588 u44 44)⟩,⟨(R Z930 u81 81),Z2218,Z3570,(R Z930 u81 81)⟩,⟨Z1309,Z2468,Z3922,Z1309⟩⟩,⟨⟨Z472,Z1587,(R u121 Z2936 121),Z4094⟩,⟨(R Z666 u69 69),(R u101 Z1936 101),(R Z3235 u64 64),(R Z666 u69 69)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2325,Z3708,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1384,(R (R u114 Z2591 114) u116 116),(R Z3949 u100 100),Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z1412 60),(R u37 (R u21 Z2719 21) 37),(R Z4009 u120 120)⟩,⟨Z507,Z1648,(R u60 (R u57 Z3000 57) 60),Z4126⟩,⟨Z796,(R u57 Z2067 57),Z3325,Z796⟩,⟨(R u85 Z1159 85),Z2379,Z3823,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1519,Z2823,Z4041⟩,⟨Z545,(R u114 Z1755 114),(R u57 Z3112 57),Z4161⟩,⟨(R u21 (R u1 Z842 1) 21),Z2167,Z3458,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1239 57),Z2425,Z3881,(R u57 Z1239 57)⟩⟩,⟨⟨Z401,Z1553,(R u57 Z2921 57),Z4069⟩,⟨Z600,Z1825,Z3198,Z600⟩,⟨Z968,Z2222,Z3589,Z968⟩,⟨(R Z1335 u92 92),Z2482,Z3927,(R Z1335 u92 92)⟩⟩,⟨⟨Z484,Z1592,(R u121 Z2941 121),(R Z4104 u100 100)⟩,⟨Z720,(R u101 Z1941 101),Z3259,Z720⟩,⟨(R (R Z1041 u92 92) u116 116),Z2342,Z3718,(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1388 u92 92),(R Z2641 u116 116),Z3954,(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1393,Z2646,Z3965⟩,⟨Z495,Z1606,(R u60 (R u57 Z2949 57) 60),(R (R Z4110 u100 100) u120 120)⟩,⟨Z751,(R u101 Z1987 101),Z3294,Z751⟩,⟨(R u85 Z1103 85),Z2356,Z3737,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z4023⟩,⟨Z518,(R Z1658 u92 92),(R u57 Z3012 57),Z4135⟩,⟨Z809,(R u121 Z2102 121),Z3337,Z809⟩,⟨Z1182,Z2392,Z3854,Z1182⟩⟩,⟨⟨Z181,Z1536,Z2851,Z4052⟩,⟨Z554,Z1770,(R u121 Z3138 121),Z554⟩,⟨(R u114 Z922 114),(R Z2192 u44 44),Z3521,(R u114 Z922 114)⟩,⟨(R u121 Z1271 121),Z2435,Z3902,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z447 65),Z1572,(R u57 Z2929 57),Z4078⟩,⟨(R Z617 u92 92),(R u101 Z1895 101),Z3208,(R Z617 u92 92)⟩,⟨Z980,(R (R Z2270 u100 100) u124 124),Z3645,Z980⟩,⟨(R Z1340 u92 92),Z2487,Z3933,(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 Z1401 60),(R u60 (R u52 Z2655 52) 60),Z3971⟩,⟨Z499,Z1634,(R u57 Z2956 57),Z4115⟩,⟨Z777,(R u101 Z1999 101),(R (R Z3315 u120 120) u124 124),Z777⟩,⟨(R u85 Z1109 85),Z2366,Z3758,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1490 85),(R Z2776 u50 50),(R Z4030 u120 120)⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),(R u121 Z3038 121),Z4149⟩,⟨Z815,(R Z2138 u44 44),Z3412,Z815⟩,⟨Z1214,Z2409,Z3873,Z1214⟩⟩,⟨⟨Z262,Z1540,(R u52 Z2866 52),Z4056⟩,⟨Z560,Z1808,Z3158,Z560⟩,⟨Z926,Z2211,Z3564,Z926⟩,⟨Z1288,(R (R Z2460 u44 44) u64 64),(R Z3914 u120 120),Z1288⟩⟩,⟨⟨Z459,Z1584,(R u121 Z2933 121),Z4084⟩,⟨Z656,(R u37 Z1907 37),(R Z3232 u64 64),Z656⟩,⟨(R Z988 u81 81),(R u101 Z2311 101),Z3668,(R Z988 u81 81)⟩,⟨Z1364,(R (R u114 Z2588 114) u116 116),Z3939,Z1364⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z1407 60),(R u60 (R u52 Z2667 52) 60),(R Z3977 u120 120)⟩,⟨Z504,Z1641,(R u121 (R u114 Z2980 114) 121),Z4122⟩,⟨Z789,Z2028,Z3321,Z789⟩,⟨(R u21 Z1144 21),Z2372,Z3769,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1511,Z2806,(R Z4038 u100 100)⟩,⟨Z542,Z1712,(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188),(R Z4155 u120 120)⟩,⟨Z821,Z2164,Z3433,Z821⟩,⟨Z1225,Z2416,Z3878,Z1225⟩⟩,⟨⟨Z309,Z1545,(R u57 Z2917 57),Z4066⟩,⟨(R Z590 u44 44),(R Z1814 u100 100),(R Z3184 u64 64),(R Z590 u44 44)⟩,⟨Z936,Z2219,Z3572,Z936⟩,⟨Z1311,Z2471,Z3923,Z1311⟩⟩,⟨⟨Z475,Z1588,(R u121 Z2937 121),(R Z4095 u120 120)⟩,⟨(R Z668 u69 69),(R u101 Z1937 101),(R Z3236 u64 64),(R Z668 u69 69)⟩,⟨(R Z1038 u116 116),Z2329,Z3710,(R Z1038 u116 116)⟩,⟨Z1385,(R (R u114 Z2593 114) u116 116),Z3950,Z1385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z1413 60),(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨Z508,(R Z1653 u92 92),(R u60 (R u57 Z3001 57) 60),Z4128⟩,⟨Z797,(R u57 Z2080 57),Z3327,Z797⟩,⟨(R u85 Z1166 85),Z2383,Z3825,(R u85 Z1166 85)⟩⟩,⟨⟨Z164,Z1527,Z2824,Z4043⟩,⟨Z546,(R u114 Z1757 114),(R u57 Z3117 57),(R Z4163 u120 120)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2168,Z3467,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1248 57),Z2426,Z3882,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z411 1),Z1560,(R u57 Z2922 57),Z4070⟩,⟨(R Z612 u92 92),(R u37 (R Z1888 u5 5) 37),Z3199,(R Z612 u92 92)⟩,⟨Z969,Z2250,Z3614,Z969⟩,⟨(R Z1336 u92 92),Z2483,(R Z3928 u100 100),(R Z1336 u92 92)⟩⟩,⟨⟨Z486,Z1596,(R u121 Z2943 121),(R Z4105 u100 100)⟩,⟨Z721,(R u37 Z1959 37),Z3260,Z721⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2344,Z3719,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1389 u92 92),(R Z2642 u116 116),Z3956,(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1395,(R u60 (R u52 Z2652 52) 60),Z3966⟩,⟨Z496,(R Z1628 u64 64),(R u60 (R u57 Z2950 57) 60),(R Z4112 u100 100)⟩,⟨Z771,(R u101 Z1995 101),Z3300,Z771⟩,⟨(R u85 Z1104 85),Z2358,Z3739,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1481 85),Z2753,Z4024⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),(R u57 Z3015 57),(R Z4137 u120 120)⟩,⟨Z810,(R u121 Z2106 121),Z3339,Z810⟩,⟨Z1191,Z2394,Z3861,Z1191⟩⟩,⟨⟨(R Z189 u100 100),Z1537,(R Z2856 u120 120),(R Z4053 u100 100)⟩,⟨Z555,Z1773,(R u121 Z3143 121),Z555⟩,⟨Z923,(R Z2193 u44 44),Z3524,Z923⟩,⟨(R u121 Z1274 121),(R (R Z2456 u44 44) u64 64),(R Z3906 u100 100),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z449 65),Z1580,(R u121 Z2930 121),(R Z4079 u100 100)⟩,⟨Z618,(R u101 Z1898 101),Z3209,Z618⟩,⟨Z982,Z2276,Z3651,Z982⟩,⟨Z1341,(R Z2511 u50 50),Z3935,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z1403 60),(R u60 (R u52 Z2656 52) 60),Z3972⟩,⟨Z500,Z1635,(R u121 (R u114 Z2977 114) 121),Z4117⟩,⟨Z781,Z2022,Z3317,Z781⟩,⟨(R u85 Z1111 85),Z2367,Z3759,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1496,(R u114 Z2796 114),Z4033⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),(R u121 Z3039 121),(R Z4150 u120 120)⟩,⟨Z816,(R Z2140 u44 44),Z3415,Z816⟩,⟨Z1216,Z2411,Z3874,Z1216⟩⟩,⟨⟨Z287,Z1541,(R u52 Z2872 52),Z4058⟩,⟨Z564,Z1810,(R Z3179 u64 64),Z564⟩,⟨(R u114 Z927 114),Z2214,Z3566,(R u114 Z927 114)⟩,⟨Z1294,(R (R Z2461 u44 44) u64 64),Z3917,Z1294⟩⟩,⟨⟨Z460,Z1585,(R u121 Z2934 121),Z4086⟩,⟨Z663,(R u101 Z1932 101),(R Z3233 u64 64),Z663⟩,⟨Z989,(R u101 Z2317 101),Z3670,Z989⟩,⟨Z1365,(R (R u114 Z2589 114) u116 116),Z3943,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z1409 60),(R u37 (R u21 Z2710 21) 37),Z3980⟩,⟨Z505,Z1646,(R u121 (R u114 Z2981 114) 121),Z4123⟩,⟨Z792,Z2031,Z3322,Z792⟩,⟨(R u85 Z1156 85),Z2374,Z3774,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1512,Z2811,Z4039⟩,⟨Z543,Z1723,(R u57 Z3106 57),Z4159⟩,⟨Z822,Z2165,Z3434,Z822⟩,⟨(R Z1231 u120 120),Z2420,Z3879,(R Z1231 u120 120)⟩⟩,⟨⟨Z334,Z1546,(R u57 Z2918 57),(R Z4067 u100 100)⟩,⟨Z592,(R Z1815 u100 100),Z3192,Z592⟩,⟨Z959,Z2220,Z3578,Z959⟩,⟨Z1312,Z2474,Z3924,Z1312⟩⟩,⟨⟨Z478,Z1589,(R u121 Z2938 121),(R Z4096 u120 120)⟩,⟨Z677,(R u101 Z1938 101),Z3252,Z677⟩,⟨(R (R Z1039 u92 92) u116 116),Z2333,Z3713,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1386,Z2594,Z3951,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z1414 60),(R u101 (R u85 Z2736 85) 101),Z4018⟩,⟨Z510,(R Z1654 u92 92),(R u60 (R u57 Z3002 57) 60),(R Z4129 u120 120)⟩,⟨Z804,(R u121 Z2093 121),Z3328,Z804⟩,⟨(R u85 Z1168 85),Z2387,Z3833,(R u85 Z1168 85)⟩⟩,⟨⟨Z172,Z1529,Z2829,(R Z4046 u120 120)⟩,⟨Z547,(R u114 Z1758 114),(R u57 Z3118 57),(R Z4164 u120 120)⟩,⟨Z883,Z2169,Z3500,Z883⟩,⟨(R u57 Z1251 57),Z2429,Z3883,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z434 65),Z1563,(R u57 Z2924 57),Z4072⟩,⟨(R Z614 u92 92),(R u101 Z1890 101),Z3205,(R Z614 u92 92)⟩,⟨Z970,Z2253,Z3615,Z970⟩,⟨(R Z1337 u92 92),Z2484,Z3929,(R Z1337 u92 92)⟩⟩,⟨⟨Z488,Z1597,(R u121 Z2944 121),(R Z4107 u100 100)⟩,⟨Z723,(R u37 Z1961 37),Z3261,Z723⟩,⟨(R u85 Z1060 85),Z2345,Z3722,(R u85 Z1060 85)⟩,⟨(R Z1390 u92 92),(R Z2643 u116 116),(R Z3957 u120 120),(R Z1390 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z1398 60),(R u52 Z2653 52),(R Z3969 u100 100)⟩,⟨Z497,(R Z1629 u64 64),(R u57 Z2952 57),(R Z4113 u100 100)⟩,⟨Z773,(R u101 Z1996 101),Z3306,Z773⟩,⟨(R u85 Z1106 85),Z2361,Z3746,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1482 85),Z2767,Z4025⟩,⟨Z522,(R u37 (R u1 Z1677 1) 37),(R u121 Z3036 121),Z4139⟩,⟨Z811,Z2112,Z3341,Z811⟩,⟨Z1197,Z2401,Z3866,Z1197⟩⟩,⟨⟨(R Z190 u100 100),Z1538,Z2862,Z4054⟩,⟨Z556,Z1774,(R u121 Z3144 121),Z556⟩,⟨(R u114 Z924 114),(R Z2194 u44 44),Z3525,(R u114 Z924 114)⟩,⟨(R u121 Z1277 121),(R (R Z2458 u44 44) u64 64),Z3907,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z450 65),Z1582,(R u121 Z2931 121),(R Z4080 u100 100)⟩,⟨(R Z639 u5 5),(R u101 Z1901 101),Z3210,(R Z639 u5 5)⟩,⟨(R Z983 u81 81),Z2299,Z3665,(R Z983 u81 81)⟩,⟨Z1353,(R u121 (R u114 Z2516 114) 121),(R Z3936 u120 120),Z1353⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u60 Z1404 60),(R u60 (R u52 Z2664 52) 60),Z3974⟩,⟨Z501,Z1636,(R u121 Z2978 121),Z4119⟩,⟨Z786,Z2025,Z3318,Z786⟩,⟨Z1128,Z2369,Z3763,Z1128⟩⟩,⟨⟨(R u65 Z118 65),Z1500,(R u114 Z2797 114),Z4034⟩,⟨Z539,(R u101 (R u65 Z1703 65) 101),(R u121 Z3040 121),Z4153⟩,⟨Z819,(R Z2141 u44 44),Z3417,Z819⟩,⟨Z1219,Z2413,Z3875,Z1219⟩⟩,⟨⟨(R Z296 u69 69),Z1542,(R u57 Z2914 57),(R Z4061 u120 120)⟩,⟨Z565,Z1811,(R Z3180 u64 64),Z565⟩,⟨(R u114 Z929 114),Z2217,Z3569,(R u114 Z929 114)⟩,⟨Z1300,Z2465,Z3919,Z1300⟩⟩,⟨⟨Z463,Z1586,(R u121 Z2935 121),Z4090⟩,⟨(R Z665 u69 69),(R u101 Z1934 101),(R Z3234 u64 64),(R Z665 u69 69)⟩,⟨(R Z1036 u92 92),(R u101 Z2320 101),Z3707,(R Z1036 u92 92)⟩,⟨Z1379,(R (R u114 Z2590 114) u116 116),Z3945,Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z1410 60),(R u37 (R u21 Z2716 21) 37),(R Z3993 u100 100)⟩,⟨Z506,Z1647,(R u121 Z2982 121),Z4124⟩,⟨Z793,(R (R Z2060 u100 100) u120 120),Z3323,Z793⟩,⟨(R u85 Z1157 85),Z2375,Z3810,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1513,Z2814,Z4040⟩,⟨Z544,Z1727,(R u57 Z3111 57),Z4160⟩,⟨Z823,Z2166,Z3447,Z823⟩,⟨Z1235,Z2421,Z3880,Z1235⟩⟩,⟨⟨Z353,Z1547,(R u57 Z2919 57),Z4068⟩,⟨Z595,(R u52 Z1824 52),Z3193,Z595⟩,⟨Z967,Z2221,Z3579,Z967⟩,⟨Z1314,Z2478,Z3925,Z1314⟩⟩,⟨⟨Z480,Z1591,(R u121 Z2940 121),(R Z4103 u100 100)⟩,⟨Z695,(R u101 Z1939 101),Z3258,Z695⟩,⟨(R (R Z1040 u92 92) u116 116),Z2341,Z3716,(R (R Z1040 u92 92) u116 116)⟩,⟨Z1387,Z2632,Z3952,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z511,(R Z1655 u92 92),(R u60 (R u57 Z3003 57) 60),Z4132⟩,⟨Z805,(R u121 Z2096 121),Z3331,Z805⟩,⟨(R u85 Z1170 85),Z2388,Z3835,(R u85 Z1170 85)⟩⟩,⟨⟨Z175,Z1530,Z2849,Z4049⟩,⟨Z548,(R Z1760 u100 100),(R u121 Z3132 121),Z548⟩,⟨Z920,Z2170,Z3517,Z920⟩,⟨(R u121 Z1265 121),Z2430,Z3885,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z441 65),Z1566,(R u57 Z2925 57),(R Z4075 u120 120)⟩,⟨(R Z615 u92 92),(R u101 Z1891 101),Z3206,(R Z615 u92 92)⟩,⟨Z971,Z2256,Z3616,Z971⟩,⟨(R Z1338 u92 92),Z2485,Z3930,(R Z1338 u92 92)⟩⟩,⟨⟨Z489,Z1599,(R u121 Z2945 121),(R Z4108 u100 100)⟩,⟨Z724,(R u101 Z1985 101),Z3262,Z724⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2348,Z3724,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R Z1391 u92 92),(R Z2644 u116 116),Z3959,(R Z1391 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
