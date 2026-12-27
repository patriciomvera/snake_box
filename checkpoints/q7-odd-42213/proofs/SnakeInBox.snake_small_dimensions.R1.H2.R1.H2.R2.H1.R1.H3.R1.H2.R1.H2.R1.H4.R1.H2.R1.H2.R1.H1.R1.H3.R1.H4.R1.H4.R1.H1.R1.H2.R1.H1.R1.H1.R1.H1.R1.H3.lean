import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2111830 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 14966907031) (lf 3244331)) (node (lf 112710479126669) (lf 12819325083) (lf 15101321423) (lf 131951596797976)) (node (lf 18143619751945) (lf 55530236715013) (lf 13429734148748914294828) (lf 18143619751945)) (node (lf 125906229469349) (lf 13758931085) (lf 8389492828) (lf 125906229469349))) (node (node (lf 13221666949) (lf 132503030833321) (lf 6376104027) (lf 3195205)) (node (lf 1812127763) (lf 68723570810925) (lf 1876069) (lf 1835104)) (node (lf 119859250954395) (lf 954875284611965060) (lf 16175194319) (lf 119859250954395)) (node (lf 26940786663433) (lf 1712209) (lf 16846282943) (lf 26940786663433))) (node (node (lf 13356032135) (lf 4026966036) (lf 68725987057741) (lf 3244381)) (node (lf 46732801155093) (lf 103915996946589) (lf 16040648871) (lf 123158724870216)) (node (lf 1318945) (lf 468418346611163204) (lf 141303419347153) (lf 1318945)) (node (lf 1532077) (lf 132505178579145) (lf 1157563658807279808) (lf 1532077))) (node (node (lf 84122371432581) (lf 104465954128022) (lf 139103322218701) (lf 83572547584016)) (node (lf 99516339626117) (lf 1581121) (lf 7047028777) (lf 99516339626117)) (node (lf 106113677861009) (lf 1794253) (lf 1728691) (lf 106113677861009)) (node (lf 8707709976289488437388) (lf 1744981) (lf 3178773) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 62126769446957) (lf 122060287819926) (lf 3178801)) (node (lf 918828891648401540) (lf 9224227824150620029082) (lf 53332555735073) (lf 105563585773596)) (node (lf 17593863929864) (lf 11953940561512800755716) (lf 139104396091597) (lf 17593863929864)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 139105067180253) (lf 125906229436549))) (node (node (lf 2617319431) (lf 106114751733905) (lf 14832853147) (lf 3162439)) (node (lf 10403111059) (lf 106115557187765) (lf 57181383196708) (lf 105564391079976)) (node (lf 51131384569877) (lf 179225630400518) (lf 1958095) (lf 51131384569877)) (node (lf 468400752277372936) (lf 53331750395977) (lf 140754267521214) (lf 468400752277372936))) (node (node (lf 40133852209157) (lf 103916265447573) (lf 68725718556701) (lf 3211615)) (node (lf 86321931657363) (lf 9298023808194401632412) (lf 130857454583974) (lf 125358553464916)) (node (lf 53328528777233) (lf 114912455614661) (lf 9445818464107209818288) (lf 53328528777233)) (node (lf 3288703013) (lf 132506252353737) (lf 3227907) (lf 3288703013))) (node (node (lf 110511187370117) (lf 12953526453) (lf 121510330736797) (lf 109960827043856)) (node (lf 6641530511650192507012) (lf 35738289045536) (lf 16175145161) (lf 6641530511650192507012)) (node (lf 1008894837687255184) (lf 5436448837) (lf 16980549813) (lf 1008894837687255184)) (node (lf 7449468967) (lf 5704810516) (lf 3162391) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 62126769446929) (lf 14564368537) (lf 3178813)) (node (lf 97317584773257) (lf 68723570860085) (lf 53332488618016) (lf 125354795368476)) (node (lf 7969822186296669536392) (lf 112713432342661) (lf 139104127590573) (lf 7969822186296669536392)) (node (lf 161631296610310) (lf 6375989319) (lf 9445872513900345000124) (lf 161631296610310))) (node (node (lf 4765048839) (lf 8855301943827497320616) (lf 1810525) (lf 3260747)) (node (lf 29138736029715) (lf 139100906021045) (lf 8707908163813707907236) (lf 138549740404776)) (node (lf 3394471143134332141580) (lf 1646791) (lf 62129722499121) (lf 3394471143134332141580)) (node (lf 8560081976655523119240) (lf 53331750363153) (lf 17249050865) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 9002857885867424759956) (lf 139103322218715) (lf 3309933)) (node (lf 117108525670547) (lf 174826577149998) (lf 62129454227529) (lf 138553498501216)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 2007267) (lf 53330676293657)) (node (lf 11879686309) (lf 8855446076609906966728) (lf 3318163) (lf 11879686309))) (node (node (lf 7379454317793767399558) (lf 12953526425) (lf 8265136760400524181660) (lf 85772107743256)) (node (lf 10268893331) (lf 9445602264933595545776) (lf 128108474212521) (lf 10268893331)) (node (lf 55528894308389) (lf 6241755205) (lf 2072827) (lf 55528894308389)) (node (lf 11879702671) (lf 9003002018649834406036) (lf 3293463) (lf 11879702671)))) (node (node (node (lf 13221568645) (lf 132504104607919) (lf 123709622493385) (lf 3211583)) (node (lf 7674638256168252850316) (lf 68723839311925) (lf 9445746397716005191840) (lf 1474612)) (node (lf 120407060603027) (lf 125908377247941) (lf 1135039063399170220) (lf 120407060603027)) (node (lf 11342766215) (lf 14966989007) (lf 17249034431) (lf 11342766215))) (node (node (lf 13355786375) (lf 1466515) (lf 68725718605909) (lf 3244369)) (node (lf 29139004497941) (lf 139101174472885) (lf 16040927431) (lf 125357211287616)) (node (lf 8117414157133615939732) (lf 1630343) (lf 508966138500743216) (lf 8117414157133615939732)) (node (lf 483373) (lf 101553901350691461298487312) (lf 17248952513) (lf 483373))) (node (node (lf 92918464454791) (lf 12819308695) (lf 139103053766813) (lf 3342703)) (node (lf 117108525703317) (lf 1581247) (lf 57731139051561) (lf 117108525703317)) (node (lf 123705863938201) (lf 745549) (lf 2056403) (lf 123705863938201)) (node (lf 11611185293) (lf 14295916691) (lf 3211529) (lf 11611185293))) (node (node (lf 86321394720901) (lf 4228358203) (lf 15101321435) (lf 109961363914776)) (node (lf 1253527) (lf 9445602263833815416992) (lf 62129722662957) (lf 1253527)) (node (lf 99517413531813) (lf 14832771277) (lf 2056379) (lf 99517413531813)) (node (lf 16040452263) (lf 14967054535) (lf 3260711) (lf 16040452263))))) (node (node (node (node (lf 141838207991812) (lf 35737416622121) (lf 122060287918278) (lf 3260715)) (node (lf 112710479093893) (lf 16845889723) (lf 1827035) (lf 138548666662936)) (node (lf 17593863946260) (lf 55531042086981) (lf 13429788193594314162220) (lf 17593863946260)) (node (lf 125905424130181) (lf 15906611405) (lf 8389492796) (lf 125905424130181))) (node (node (lf 13221798021) (lf 106114751766673) (lf 6376087579) (lf 3227973)) (node (lf 10134659219) (lf 68723570810909) (lf 59930162274341) (lf 1867876)) (node (lf 119859250946194) (lf 1026932878649892996) (lf 16175194287) (lf 119859250946194)) (node (lf 26940786647049) (lf 53331750412361) (lf 16846151871) (lf 26940786647049))) (node (node (lf 1122313) (lf 3557064724) (lf 53332555702301) (lf 3277149)) (node (lf 46732801187861) (lf 139100905971885) (lf 130857454813382) (lf 125357748158536)) (node (lf 18143888220177) (lf 468414498119122952) (lf 132507057660081) (lf 18143888220177)) (node (lf 1532079) (lf 114912724066449) (lf 3162371) (lf 1532079))) (node (node (lf 92918464454789) (lf 101167016493206) (lf 123709890863261) (lf 1179664)) (node (lf 117108525670533) (lf 35738221944865) (lf 16175145189) (lf 117108525670533)) (node (lf 123705863905425) (lf 1794255) (lf 1126034062429536434) (lf 123705863905425)) (node (lf 3288719399) (lf 51132995510293) (lf 3195157) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 35737416572945) (lf 122059885166742) (lf 3211569)) (node (lf 113261375774854) (lf 1548349) (lf 53332622934096) (lf 109961632350236)) (node (lf 6789122479188201341064) (lf 11953940565911115702276) (lf 139104396091565) (lf 6789122479188201341064)) (node (lf 810742502202318980) (lf 5436465223) (lf 139105067180221) (lf 810742502202318980))) (node (node (lf 4764803079) (lf 132504104607913) (lf 14967070875) (lf 3162443)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 486445941139210276) (lf 109962437656616)) (node (lf 51131384569869) (lf 13893181639) (lf 1958063) (lf 51131384569869)) (node (lf 468400752277356552) (lf 62127843418185) (lf 140754267390142) (lf 468400752277356552))) (node (node (lf 22541666230281) (lf 101716973625493) (lf 105181121531399715726917660) (lf 3318163)) (node (lf 99516071190675) (lf 1564735) (lf 130857051930790) (lf 131955623329876)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 9445818464106941382832) (lf 53330676293661)) (node (lf 4094042157) (lf 123709085524113) (lf 3252619) (lf 4094042157))) (node (node (lf 110512261111941) (lf 12416622761) (lf 139103053717661) (lf 123154966773776)) (node (lf 7822122132367603810436) (lf 35738154827808) (lf 16175145129) (lf 7822122132367603810436)) (node (lf 1008911880453062808) (lf 6241787981) (lf 16443547861) (lf 1008911880453062808)) (node (lf 7449600047) (lf 121510330671253) (lf 3211543) (lf 7449600047)))) (node (node (node (lf 2508919334607006007301) (lf 91882494582086001678942224) (lf 15101272265) (lf 3195197)) (node (lf 6493974569610265067656) (lf 68723570860061) (lf 141302345474257) (lf 131951865233436)) (node (lf 7969822190145161576584) (lf 125908377215173) (lf 130307497500845) (lf 7969822190145161576584)) (node (lf 11745435815) (lf 7449731143) (lf 9445872513899808129212) (lf 11745435815))) (node (node (lf 9597689991) (lf 1482931) (lf 53332555817045) (lf 3293515)) (node (lf 46730922074131) (lf 139100906021021) (lf 9003056068993060733092) (lf 109964048269376)) (node (lf 103914654638235) (lf 13490512007) (lf 508967238281003088) (lf 103914654638235)) (node (lf 8560118005452542083208) (lf 62127843385361) (lf 17249050849) (lf 8560118005452542083208))) (node (node (lf 79790579942186610048679940) (lf 9002839869819446395028) (lf 123709890977949) (lf 3342701)) (node (lf 117110136283283) (lf 12953575611) (lf 62129454227497) (lf 131956697071716)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 2007251) (lf 53330676293649)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 3326211) (lf 12685025453))) (node (node (lf 7379454317793767399556) (lf 12416524441) (lf 9298167940976811278492) (lf 1245208)) (node (lf 10268893331) (lf 9445602264933595545760) (lf 1080992018976014504) (lf 10268893331)) (node (lf 55528088969221) (lf 7315497029) (lf 16980599003) (lf 55528088969221)) (node (lf 16040468655) (lf 9002984002601856041108) (lf 3277083) (lf 16040468655)))) (node (node (node (lf 11074117765) (lf 132503030849681) (lf 119311307448473) (lf 3277119)) (node (lf 7674638256168252833928) (lf 35738221912093) (lf 9445746397716005126304) (lf 1572928)) (node (lf 120409073885339) (lf 117111747289221) (lf 1957999) (lf 120409073885339)) (node (lf 1433767) (lf 16040730831) (lf 17248936159) (lf 1433767))) (node (node (lf 11208351879) (lf 1482805) (lf 53332555767885) (lf 3260753)) (node (lf 46731190542357) (lf 106115557073053) (lf 16040927399) (lf 131954281152576)) (node (lf 8117414157133615939724) (lf 1646665) (lf 132507192107241) (lf 8117414157133615939724)) (node (lf 483375) (lf 123709085573321) (lf 17248821441) (lf 483375))) (node (node (lf 92919001325703) (lf 12416508055) (lf 123709890928845) (lf 3252619)) (node (lf 99516071190661) (lf 12953575599) (lf 7584161865) (lf 99516071190661)) (node (lf 106113677893777) (lf 745551) (lf 2056371) (lf 106113677893777)) (node (lf 15906218149) (lf 1794259) (lf 3195149) (lf 15906218149))) (node (node (lf 95117487743109) (lf 12819341499) (lf 15101321435) (lf 116558433779736)) (node (lf 1237139) (lf 1613893) (lf 68727060930605) (lf 1237139)) (node (lf 95119098552453) (lf 15906513101) (lf 16846119099) (lf 95119098552453)) (node (lf 16040583343) (lf 14967054487) (lf 3309863) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 62125695688745) (lf 122060287918230) (lf 3309867)) (node (lf 112711552835717) (lf 12550824091) (lf 1827023) (lf 1277980)) (node (lf 13745371906056) (lf 55531042021381) (lf 139104396091621) (lf 13745371906056)) (node (lf 99517413499013) (lf 14832738445) (lf 8389361724) (lf 99517413499013))) (node (node (lf 7231862348606289805445) (lf 132504104607917) (lf 14967087323) (lf 3293509)) (node (lf 10403094675) (lf 95507501207548606221221916) (lf 59380608049220) (lf 1966192)) (node (lf 1286173) (lf 1026937276964839556) (lf 16175194319) (lf 1286173)) (node (lf 468400752277372964) (lf 62127843434569) (lf 16040845503) (lf 468400752277372964))) (node (node (lf 22541666164743) (lf 32988905898004) (lf 68725987057693) (lf 3293533)) (node (lf 46732801122309) (lf 139100905971869) (lf 130857454813350) (lf 131954818023496)) (node (lf 35736342732825) (lf 468418346611163144) (lf 9445818464107210014928) (lf 35736342732825)) (node (lf 12483674284) (lf 132506252353741) (lf 3187075) (lf 12483674284))) (node (node (lf 110510650499205) (lf 104465954029718) (lf 139103322218653) (lf 92368640737296)) (node (lf 117110136348821) (lf 35738289143856) (lf 15638241481) (lf 117110136348821)) (node (lf 123708011454617) (lf 14631420108) (lf 16980549861) (lf 123708011454617)) (node (lf 4228259887) (lf 6174711876) (lf 3277077) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 62126769446953) (lf 15101272277) (lf 3309873)) (node (lf 44533509398541) (lf 35738222026805) (lf 53332622934048) (lf 116558702215196)) (node (lf 7969714099905612644488) (lf 117111747322053) (lf 132507057627309) (lf 7969714099905612644488)) (node (lf 1026915284316102788) (lf 6376005711) (lf 9445872513900345131228) (lf 1026915284316102788))) (node (node (lf 2617434119) (lf 132503030800529) (lf 16846119067) (lf 3195211)) (node (lf 1220629) (lf 139101174472891) (lf 9003074085041039229124) (lf 116559507521576)) (node (lf 2213753419977885646860) (lf 13893181639) (lf 16040714415) (lf 2213753419977885646860)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 140753462083774) (lf 6789194545579406164104))) (node (node (lf 40133852274697) (lf 6936804533563976614036) (lf 105181121517887267174711324) (lf 3178861)) (node (lf 117108257235091) (lf 174826644299834) (lf 1908841) (lf 138552693194836)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 9445818463007429755056) (lf 35736342700049)) (node (lf 7315267629) (lf 132505178546321) (lf 3260675) (lf 7315267629))) (node (node (lf 110511187435657) (lf 12416622745) (lf 139103053652125) (lf 131951059927056)) (node (lf 1237015) (lf 106115691421873) (lf 15638012073) (lf 1237015)) (node (lf 1351717) (lf 7315529805) (lf 16443547829) (lf 1351717)) (node (lf 11879702695) (lf 9003002018649834406084) (lf 3227927) (lf 11879702695)))) (node (node (node (lf 10000343173) (lf 91882494649641645491191824) (lf 15101272217) (lf 3277117)) (node (lf 7674566190327676371080) (lf 35738221977645) (lf 9445746397716005191888) (lf 138548935098396)) (node (lf 1270064576834265106) (lf 117111478853765) (lf 139104127393965) (lf 1270064576834265106)) (node (lf 11342766215) (lf 7449862223) (lf 9335178535360133824700) (lf 11342766215))) (node (node (lf 10134560903) (lf 12148170899) (lf 68725987057755) (lf 3342667)) (node (lf 46731190509587) (lf 106115557138605) (lf 9003074083391570215076) (lf 116561118134336)) (node (lf 6936696433977169445004) (lf 13490512007) (lf 508967238281003056) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 17249050817) (lf 8560118009301034123400))) (node (node (lf 79791760533807327459983364) (lf 9002857884217955877012) (lf 139103053766869) (lf 3211631)) (node (lf 86321931657349) (lf 12953575611) (lf 7047258185) (lf 138553766936676)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 2007219) (lf 88521223381137)) (node (lf 15906250925) (lf 1745107) (lf 3350935) (lf 15906250925))) (node (node (lf 1155085) (lf 106115288703145) (lf 1826911) (lf 92369177608216)) (node (lf 10268893319) (lf 9445602264933595480224) (lf 1941613) (lf 10268893319)) (node (lf 55528894275589) (lf 7315628109) (lf 16980598971) (lf 55528894275589)) (node (lf 12819226791) (lf 9003002017000365523092) (lf 3195173) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 106114751766697) (lf 1008925627771322520) (lf 3350935)) (node (lf 1204243) (lf 68723839311917) (lf 9445746397715736690848) (lf 1638472)) (node (lf 102265051635858) (lf 125907840311429) (lf 201218077605934) (lf 102265051635858)) (node (lf 1368199) (lf 16040845519) (lf 17248805055) (lf 1368199))) (node (node (lf 11208417415) (lf 33538661720085) (lf 68725987057749) (lf 3293521)) (node (lf 29138736029701) (lf 139101174472877) (lf 15637995687) (lf 138551351017536)) (node (lf 8117414155484147122316) (lf 44535120453641) (lf 132507192107217) (lf 8117414155484147122316)) (node (lf 163831125229612) (lf 132505178595529) (lf 141304224686305) (lf 163831125229612))) (node (node (lf 110511187370119) (lf 12819161239) (lf 139103322218709) (lf 3187075)) (node (lf 117108257235077) (lf 1564859) (lf 7584161833) (lf 117108257235077)) (node (lf 123705863938193) (lf 181425459019852) (lf 1859795) (lf 123705863938193)) (node (lf 15906349229) (lf 1728659) (lf 3244301) (lf 15906349229))) (node (node (lf 112709673787525) (lf 12685107355) (lf 15101321423) (lf 123155503644696)) (node (lf 1237127) (lf 55530505183301) (lf 68726792429645) (lf 1237127)) (node (lf 125905692598437) (lf 14832738501) (lf 2072701) (lf 125905692598437)) (node (lf 16040452239) (lf 14564253847) (lf 3162411) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 118761350283414) (lf 3326251)) (node (lf 112711552966797) (lf 16845856923) (lf 1843297) (lf 92369446043676)) (node (lf 17593863946248) (lf 11953868503918762827780) (lf 132507057823949) (lf 17593863946248)) (node (lf 125906229502117) (lf 15906480269) (lf 68726725247036) (lf 125906229502117))) (node (node (lf 1543577607) (lf 132503030833297) (lf 16846135515) (lf 3342661)) (node (lf 14161191059) (lf 95509714816837451367415836) (lf 59380608049188) (lf 2064508)) (node (lf 51131384569883) (lf 1630279) (lf 16175194287) (lf 51131384569883)) (node (lf 468396903785332744) (lf 62128917192783) (lf 140754267521246) (lf 468396903785332744))) (node (node (lf 22541666164741) (lf 103916265447589) (lf 68725718556749) (lf 3162463)) (node (lf 83418980840616371454885892) (lf 139100905906333) (lf 127558517047462) (lf 138551887888456)) (node (lf 53328528777241) (lf 468418346611146760) (lf 9445818464107210014896) (lf 53328528777241)) (node (lf 1417261) (lf 132505178579089) (lf 3195139) (lf 1417261))) (node (node (lf 92919001325701) (lf 104465551376534) (lf 139103053717709) (lf 105562780467216)) (node (lf 117110136283269) (lf 35738289143840) (lf 15638241449) (lf 117110136283269)) (node (lf 864779649611399312) (lf 1679437) (lf 16980549845) (lf 864779649611399312)) (node (lf 4228243495) (lf 6174711828) (lf 3293461) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 62125695639569) (lf 14564368585) (lf 3326257)) (node (lf 88520417992841) (lf 68723839311931) (lf 53332622835744) (lf 123155772080156)) (node (lf 7969822190145161576596) (lf 125907840344261) (lf 139104127590605) (lf 7969822190145161576596)) (node (lf 1368103) (lf 7449747535) (lf 9445872513900345131196) (lf 1368103))) (node (node (lf 4764917767) (lf 132504104607889) (lf 9224371956933029675162) (lf 3244363)) (node (lf 15944596496403) (lf 103916399665309) (lf 9003074085041039229092) (lf 123156577386536)) (node (lf 3394345040695296950284) (lf 113812943986823) (lf 1974385) (lf 3394345040695296950284)) (node (lf 8560118009301034123428) (lf 62128917192777) (lf 137454927200446) (lf 8560118009301034123428))) (node (node (lf 40134926016521) (lf 9002857885867424759972) (lf 123709890978005) (lf 3195245)) (node (lf 99516339626131) (lf 174826644299822) (lf 7584161893) (lf 131956428636256)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 2056437) (lf 53328528744465)) (node (lf 7315365933) (lf 132506252353681) (lf 3293443) (lf 7315365933))) (node (node (lf 7379454317793297612932) (lf 12953526441) (lf 9298167940976811344076) (lf 138548129792016)) (node (lf 152833659912198) (lf 7121298999747529801888) (lf 132506789388489) (lf 152833659912198)) (node (lf 55528357437477) (lf 5436448781) (lf 16443416757) (lf 55528357437477)) (node (lf 12819243183) (lf 8117540287063797563540) (lf 3277079) (lf 12819243183)))) (node (node (node (lf 11074084997) (lf 106114751783057) (lf 14564270233) (lf 3309885)) (node (lf 7674638247921714299016) (lf 35738221977629) (lf 8302034753247350751392) (lf 1376296)) (node (lf 102814874558611) (lf 125907571875973) (lf 1080994217999302828) (lf 102814874558611)) (node (lf 1384615) (lf 14027448519) (lf 9445872510601273245884) (lf 1384615))) (node (node (lf 11208302727) (lf 1532083) (lf 53332555816989) (lf 3211601)) (node (lf 15944596496389) (lf 106115557138589) (lf 9003074085041038983332) (lf 123158187999296)) (node (lf 8117288054694580748428) (lf 1695943) (lf 508967238012370992) (lf 8117288054694580748428)) (node (lf 385069) (lf 101553901283135817486237712) (lf 17248952545) (lf 385069))) (node (node (lf 79791760605864921497911300) (lf 9002857885867424645268) (lf 121510733455517) (lf 3285391)) (node (lf 99516339658901) (lf 12953575599) (lf 7047258153) (lf 138554572243056)) (node (lf 106113677893785) (lf 647245) (lf 2056419) (lf 106113677893785)) (node (lf 12684992677) (lf 14698586323) (lf 3178761) (lf 12684992677))) (node (node (lf 9887797121270329483268) (lf 106115288604825) (lf 192420910940238) (lf 105563317338136)) (node (lf 10268893319) (lf 9445602264933327044768) (lf 68727060930661) (lf 10268893319)) (node (lf 10773348923201055662084) (lf 14027432133) (lf 2056411) (lf 10773348923201055662084)) (node (lf 11745419407) (lf 9003002018649834291348) (lf 3211559) (lf 11745419407)))) (node (node (node (lf 11074183301) (lf 97318390276241) (lf 1794139) (lf 3178821)) (node (lf 1543675923) (lf 68723839311901) (lf 1876195) (lf 1736788)) (node (lf 119857237680274) (lf 125908377182341) (lf 1974511) (lf 119857237680274)) (node (lf 1384489) (lf 16040714383) (lf 16846282975) (lf 1384489))) (node (node (lf 13355901063) (lf 4026966052) (lf 53332555767837) (lf 3342673)) (node (lf 46730922074117) (lf 139101174472861) (lf 16040878279) (lf 116561655005256)) (node (lf 8117414157133615890572) (lf 44535120437257) (lf 132507057856721) (lf 8117414157133615890572)) (node (lf 1433773) (lf 123709085556937) (lf 141304224686273) (lf 1433773))) (node (node (lf 110512261111943) (lf 104465954128038) (lf 123709890928797) (lf 3219847)) (node (lf 117110136316053) (lf 1564847) (lf 62129453998121) (lf 117110136316053)) (node (lf 123708011454621) (lf 1695949) (lf 1859763) (lf 123708011454621)) (node (lf 15906218125) (lf 14698569875) (lf 3326221) (lf 15906218125))) (node (node (lf 95118293082253) (lf 16845873339) (lf 1843423) (lf 125354526933016)) (node (lf 1253401) (lf 55531042054213) (lf 68726792429613) (lf 1253401)) (node (lf 99517145063557) (lf 15906480325) (lf 68726792364093) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 14161600663) (lf 3195179) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc6c36cc48306c9 0x40a36dc3d507ea 0x155412b46dd8182 0x614160824d849a) (w 0x8cc130418581c2 0x75c0ec813484af 0xb5416d81c48dbf 0x2261c0808885ab)) (q (w 0x164e2cb854f0b25 0x100a2cbc0c10481 0x154425b46e1890a 0x157c26244b18962) (w 0x1b8e2ac85a6896f 0x4dc09f827d0245 0xfdc2a983ee826f 0x159c2b8858c87df))) (q (q (w 0x11f4195840887ef 0x39c18a83f28dcb 0x17e632b85f88dcf 0x1ba62b885b50b21) (w 0x1642375c65f0c59 0x15a437446ed8ae2 0x9cc35446ef8572 0xb6413046f184e2)) (q (w 0x101a37ac69b0de7 0xc341f646f78662 0x1bee2b8858e8df3 0x1bf623f83330811) (w 0x1a5a144c5750511 0xc341f7427784ee 0x1c0616582e88dff 0x1c0e21884f50b29)))) (q (q (q (w 0x17c2382c5050b25 0x192c31945d18ba2 0x17c60de835d0c0a 0x9420cac19504c5) (w 0x2a383c0d3046a 0x5e412647098666 0x10c414585908e17 0x181a386c12f025a)) (q (w 0xfc2303c1bd0baa 0x15a42c8470f87aa 0x196c2f64711858a 0x7460e881c48bdb) (w 0x11b4389c5090b25 0x11a406883ee8e2b 0x8e40054717861a 0x1c6e16282508e33))) (q (q (w 0x164a38ec2dd0389 0x1584131471f89ea 0x1c8e2b9842e8e43 0x1c42302c6050379) (w 0x464217472588ca 0x3cc005411987be 0x15a438d43df81ee 0x5c4122471b8466)) (q (w 0x1ca627b85868e4f 0x11a437f472b888a 0xe8402183548e5b 0x1cc610882ea8e5f) (w 0x158a399c3130965 0x1bac32a457b8af6 0x15c42d3465586ba 0x1cde02786608e6b))))) (q (q (q (q (w 0xc300865b0b91 0x1cee16181c48e73 0x1cea39ec43107e9 0x143c256473b8562) (w 0x1d0628784ae8e7f 0xace15982c70389 0x2aa2e9c5d50ba5 0x8dc2b145d5846a)) (q (w 0x1d16067871a8e87 0x134c3a3c1710349 0x1d2e11b81c48e93 0x158a3a6c0e10e35) (w 0x1364254474f8ae6 0xbfc359475182e2 0xebc24847538d72 0xe5c28683648eab))) (q (q (w 0x15121cbc54b0a8e 0x7123abc54b03aa 0x137c0d447598af2 0x1d7607681068eb7) (w 0xa3afc2ff07c9 0xd0a2e4c5cb0b92 0xa2c2c245cb89b2 0x15ee1ed857a8ec3)) (q (w 0x16122e5c0510b95 0x181c32c47638532 0x1d9607681028cb3 0x1d2e0cd874b04c1) (w 0xd123b3c233049d 0x1da602883af09be 0x1d9a39cc7390379 0x18040de476b830e)))) (q (q (q (w 0x18be317835c8c03 0x7123b6c2a90389 0xd02157c2c1055e 0x1d223b7c2ff09a2) (w 0x2ec3454749841a 0x75e0eb82508ee3 0x1dce1d783b50cd1 0x1dd6028804d0cc9)) (q (w 0x1a223bbc2fb07d1 0xa3bcc151028e 0xf9a2e1c5c50b86 0x51c24645c5887e) (w 0x1df623a848c8ef7 0x3b43bfc0ad0205 0x1e0e2b885a88f03 0xb223c2c31f0965))) (q (q (w 0x160213fc1dd04fe 0x2f408442c989ee 0x5c426c81a68f0f 0x1e2e03f80988f13) (w 0x1a5a3c6c31f07dd 0x1e223c7c69d00a2 0x11ac1f8479180a2 0x1e561ea84048f27)) (q (w 0xa1614382850ac5 0xa1e27d82a10b05 0x11dc1ae86eb0c91 0x15e416e85ae8543) (w 0x192615a876c89f7 0x151a375c3d507e5 0x22a3b6c54b06f6 0x1443ad41f783ee)))))) (q (q (q (q (q (w 0x89429d81e08eb7 0x1e5e29581c48a77 0x100a3ccc47d0805 0x101a3cdc3db08f2) (w 0x16aa3cec0fb07ba 0x19a23cfc2d908fe 0x7123d0c0510096 0x1882155c2ab0576)) (q (w 0x1e8e31b86218cbe 0x1e9601f804104c5 0x13123d3c16d0499 0x13dc2c147a9893e) (w 0x1eb627b84aa8f57 0x1ebe0c780ed04c5 0x1ec60898015021d 0xb4c16b82250389))) (q (q (w 0x97a179c2f305f2 0xb6412f47b38336 0x1ede20687948f6b 0x1ee600a80170499) (w 0x1e7a3d3c0ad0f4d 0x14142c7479f8b76 0x7460f781d08f77 0x16a23dec2fb068d)) (q (w 0x174c00147bf83e6 0x1f0623f84088ba7 0x19223e1c04f068d 0x67413147c58432) (w 0xbdc16b86488f8f 0xb7c38e47c985f2 0x15b40c482528e3b 0x1f360fc825e8f97)))) (q (q (q (w 0x1f3e2b882df0b52 0x8cc12b81f504c5 0x75e0eb825283eb 0x95a3e8c47f0809) (w 0xb6412b47d38e3a 0x8cc3e7873a8fab 0x1f5e3ac85a88f9f 0x1f66337820f0dad)) (q (w 0x1f6e01b803b0125 0x7123eec45d07e1 0x1d62156c2bd055a 0x1f7e2d685ab0a4e) (w 0x1f8627084dd0d89 0xbce3e487c505e5 0x76600d81d90319 0x7da044c01d0111))) (q (q (w 0x104c372403b8076 0x9fe2c5827e83ef 0x1bf2372c2690fa9 0x15943a046fd8826) (w 0x1cce2b587328e83 0xa3c2c56b0f09 0x171c00145cf8b9e 0xe2e680028b8f)) (q (w 0x6f22e6c5fd0379 0x180c0de45fd8bfe 0x17fe315835c837b 0xd72301c62d06b9) (w 0x18cc1ae462b8c62 0xd7631a835c8c5b 0x18a22f4c65d0bd1 0x197432346298cba))))) (q (q (q (q (w 0x173632e85cc8c63 0x176a2ffc65d0bfd 0x197c2f145db8cbe 0x17d632f85f48bc7) (w 0x193a309c65f0c25 0x197c2e346338cbe 0x17f632f85fc8b8f 0x188a301c65f0c05)) (q (w 0x195c31d46238cb6 0xe32b80028c6b 0x18aa0dec6570379 0x192c2f3462b8cae) (w 0x189632586248bcf 0x191231dc64b0c79 0x192c2e7463d8c96 0x18b6325862c8b9f))) (q (q (w 0x183a2efc61d0bbd 0x1d2c132460f8c3a 0x19160b882428c3b 0x191e2c384f50969) (w 0xd92325c171047d 0xa6434a464f8902 0x135c3614657852e 0xc4c1aa465b89c2)) (q (w 0x193a32ec3c909de 0x7742c8464f88f6 0x9823a5c5170cbf 0x84417447c58e3a) (w 0x8cc0bf82528f93 0x136c36147d58ad2 0x1d2c2c644cf899e 0x6aa3a5c3ed06fe)))) (q (q (q (w 0xbda3f1c20f0096 0x1f6c13147e585b6 0x5443aa47db81fa 0x1f9e00f824e8eab) (w 0x1fa612681d9027d 0x12423f5c3af068d 0x15c42d547ed875a 0x13d428d85348fdf)) (q (w 0x6923f8c6fb0f06 0x1d9c12f816d031e 0x85c0e247f38466 0x33c00542178446) (w 0x145c2ad85948447 0x76403f808104aa 0x3ba3fac569027e 0x14e23fbc0030bde))) (q (q (w 0xb42381c4910e06 0x9e43fcc5fd0c32 0x13e40b784a68ff7 0x146c23a85a689f3) (w 0x13d42188535091a 0x1ff62b886fb0b22 0x17ba3ffc20d05d5 0xb43fb45ef8006)) (q (w 0x6a405f80b31003 0xf9a401c109020e 0x201e21f88058176 0x1fca404c26905dd) (w 0x10cc1f247f384d2 0x6943d781029017 0xb340dd82ce8f5f 0xb642b487f0859b))))))) (q (q (q (q (q (q (w 0x1fc61348766859f 0xb3e26e85b5059d 0x642406c1510d35 0x173c0d285fb03ce) (w 0xf9c1f280b30946 0x14d427a85950862 0xbac27c87fa8b9f 0x1142e781eb0d36)) (q (w 0x15a42b88803008e 0x95227cc80d0d46 0xba434d45cf82da 0x1a7c167880d09f2) (w 0x15d42c842cf89ba 0xa9c0de861489f3 0x10ee21d87ec837b 0xfd43fa81df0111))) (q (q (w 0x11ac0728595027e 0x76412a40898ad2 0x15a423580e5027e 0x11ac07287f48bf7) (w 0x53c3f6c6850cc6 0x67c2978141028e 0x17ec2ad80888feb 0x179600185e48113)) (q (w 0x17ee19980d30015 0x6a405780b71001 0xc1a05bc109020e 0x200625284a702e6) (w 0x9440b680ad0f5d 0x1ebe11982690ece 0x1fd42b485b50ff9 0x4ba3fec4dd059e)))) (q (q (q (w 0x224342480f815e 0x8c191408987aa 0x156c207837f04aa 0x16442c983f107ea) (w 0xf542b4846b01ca 0x67c29780889023 0x204e073800a8113 0x2c21880ad0db5)) (q (w 0x3b407e848d0206 0x101c370879d08ea 0x1acc20783310806 0xcc41a646db87aa) (w 0x103c12a859507d6 0x5b402184f50466 0x6940d485350d3a 0xe843fd81e703d6))) (q (q (w 0xfae2b48703075e 0x1b6c175829b05d2 0x1c0c1d787fd0112 0x137416787f50ae2) (w 0x73c0de40898ad2 0xdfc0e38516902b 0xbac2ca83f507d6 0x1b6c23580e505d2)) (q (w 0x14bc24380ff02d6 0x15c438183af07aa 0x1ff4044856909ba 0xd32044c2cf0fea) (w 0x16420b5c365065e 0xcac37041c78706 0xfae23386f8859f 0xd1c0d584a30a71))))) (q (q (q (q (w 0x1a6a36dc051075e 0xb143bc828b05d6 0xd1a044c0890572 0x1a12370c05105fe) (w 0x9a413047f5828e 0x7643ed800a8ffb 0x9a43b3874d0e8a 0x1a1434d86630466)) (q (w 0x51c10682010ad2 0x2240cf8141041e 0x1d1621886e883b3 0x11c05f83050025) (w 0x56c331401382e6 0xf9a3a6c685060b 0x83434d47db815a 0x20660288106902f))) (q (q (w 0xbec39ec0ad0e79 0xebc1a381090922 0x1e04202481b80a2 0x123c218847507e2) (w 0x1a7420783d50922 0x207616c85aa8f03 0x123240fc5710b6a 0x205c40f84750e8a)) (q (w 0x76604481d90ad2 0x2240ec82b9102d 0x76640386848113 0x1d160a082d91011) (w 0x1a5240bc2d905dd 0x16023ecc7d902b6 0x1f6421e84910a62 0x1f6629781030176)))) (q (q (q (w 0x8343ec80ed0de9 0x9a440b82690466 0x1bd604482010e8a 0x50408381a3094d) (w 0x9a4372881701da 0x1bd436686c909ee 0x1bd6044820109ba 0x192405d876503e9)) (q (w 0x1d1613482b70d2a 0x10f424885310b0d 0xadc3fa828b0e8a 0x1b24395868c8a63) (w 0xa2c15b85310d9a 0xb22298c0890dea 0x1ae435a82c9887a 0x22410685310d7a))) (q (q (w 0x1a9c16486a28a63 0x187c40042c98112 0x160421a861f8bfe 0x1b6c29c83a7075a) (w 0xb2436686c909ee 0xb2626e85310112 0x3941fa82fb0949 0x13dc1ea856f0fea)) (q (w 0xe0400e83228a63 0x39409f83f50d1b 0x10c429846c98ade 0x137435384f70b02) (w 0x15bc40d87808a63 0xf8430f46db87aa 0xfc230fc3a709ee 0x1cae07286f5881e)))))) (q (q (q (q (q (w 0xf542b786890d66 0x110430f86da8e8b 0x1a9c27b8581086a 0xf542b785311036) (w 0xb2404486a309ba 0x12ac02383068113 0xa4e14985848593 0x1bea298c56f0dcd)) (q (w 0x15a427a861f8b6a 0x1fd40a8869b058a 0x69c01685c28db7 0x2fc05984a3020e) (w 0xedc1f383e50096 0x140c32686510c76 0x1244246836d071a 0x1b9c36d86a68dcf))) (q (q (w 0x42236dc33b039a 0x180c31b46e7815a 0x173e11985ce8f03 0x69a3ecc23304a9) (w 0x206e0228107005a 0x2b43ec816d094d 0x15a436d82c507ce 0x76635381d90112)) (q (w 0x7641f282ff0d39 0x1b6e02381a683b3 0x1a7c3f685bf1021 0x5042dfc7f50572) (w 0x1d123f6c14f028e 0x51c35a877908d6 0x1a9c19d87ed02a2 0x5040cf85be8fdb)))) (q (q (q (w 0x1b222dfc14f028e 0x1de41ea846b058a 0x5440a085bf0d6a 0x8542e686088b7f) (w 0x1fb42df86a68d93 0x100a2dfc1d9033e 0x73428147798662 0x5b416481088fdb)) (q (w 0x9443b387ed015a 0x8cc13486210c66 0x15a41c683b70c6e 0x1292164c2b90676) (w 0xb24408c36906da 0x208619583648593 0x4418385d30c4d 0x8cc13482508c4f))) (q (q (w 0x209608480ad1047 0x123415c82c90096 0x1012164c5690922 0x1cd2413c3d5081e) (w 0x1fb440048298b62 0xedc31b86210c66 0x2006408833b071a 0x209a408c0110211)) (q (w 0x82c08386b501da 0x22416488010096 0x123423a849103b2 0x1e3c37341d98b7e) (w 0xae42b4819f1046 0x16c428f87348593 0x172a3c7c6c50dcf 0x3bc40d802f0946))))) (q (q (q (q (w 0x734281864d0bd2 0x1440838109013e 0x172e2d887ee8a07 0x17ba373c6e70d75) (w 0x206c25580ef0602 0x1440838109013e 0x7e60fc873a8603 0x99c0fc85710b5d)) (q (w 0xa2c17382cb0466 0x1b9c180816d0fb2 0x41c05680ed0a06 0x1e3c02883a90212) (w 0xb242b484750112 0x16fc248848d03b2 0xbc415a87de83b3 0xb262dc826905b2))) (q (q (w 0xc0607e80fb0015 0xf5420788270a62 0x7660ec86a68a07 0x20222dfc60f06b9) (w 0x1fd434d82d9056e 0x8042f7c1510282 0x13f43af83b68c1f 0x854306863b0b02)) (q (w 0x72c2c346e7871a 0xeda400c4ff0f1f 0xf9430a82ff0c6a 0xe342c28807054a) (w 0xc0c1f248078922 0x1b9c0dd88068607 0x1b9e18184911002 0x181417f863b076d)))) (q (q (q (w 0xe342c2828f07ca 0xa3e1478584900f 0x1b9c10188070921 0x1fda181c3031002) (w 0x16041f284a31036 0x42408380130166 0x1244181804b011a 0x31c00080ee8027)) (q (w 0x424083809f0003 0x160427e83b700a2 0xa4c2f185e90c76 0x1b2430586090c1a) (w 0x12441c68801042a 0x9542b786b4811b 0x5b4126823304d2 0x85608481a7015a))) (q (q (w 0x171c03b880f0549 0xedc31b85db0c26 0x8540288047008a 0xa842c284230516) (w 0x856248838d0476 0x852149c4fd0b01 0x8ec04681bb03c6 0x23630782931002)) (q (w 0x27c2c2829f0001 0xedc0288109020e 0x18142f385d10c76 0xa3c2488293071a) (w 0x6ee3d183b68003 0x8ec04682030001 0x31a000c60f1002 0x209c34e408d8bca)))))))) (q (q (q (q (q (q (q (w 0x3b423a82158d3e 0x402583b1020e 0x8ec30784910026 0x1232000c1d90112) (w 0x610080010bde 0x4e02380bf0211 0x174a0ecc0471021 0x5cc0848107013e)) (q (w 0xadc34a42a58346 0xae441143038572 0xda418344fd8ad2 0x152e28f854a8ba3) (w 0x194c2e182a50db5 0xd641db42a58c9a 0x12141b2435986b6 0xdc41ba84aa8bb7))) (q (q (w 0x2cc057844c86e3 0x18ac2e486430bcb 0x1fc0e245e78c5e 0x97c134869a8bd3) (w 0xf5437a46098466 0x9542ad85908c17 0x10cc21b80c68c1b 0x16c42da86ba8c27)) (q (w 0x1b6e21082a08d93 0x1af2313c3e30c4d 0x1b2636486d70b72 0x932373c7450d69) (w 0x129237ac2690606 0x15a430644a586ea 0x1d1628f85ac8c1b 0x11323d1c56f0d99)))) (q (q (q (w 0xc1c05786230c82 0x182a057c3e30c4e 0x1b1c36683e38ade 0x10c437786a68c17) (w 0x130a313c0010d36 0x147c27486418662 0x201e2d886a49003 0x18dc2f186130c05)) (q (w 0xf541fa45e3876e 0x99c0fc87828c07 0x7e614582e70596 0x3b435382330c1a) (w 0x201e40386a68c27 0x421880890c26 0x41c08480ad02da 0x184e31381510346))) (q (q (w 0x12aa36dc3710db5 0x188431983070fda 0x178c1db80b30c6e 0x40c1b886db091e) (w 0xc1e083804700a2 0x1944152863d0bc9 0xd6c05784ab0fda 0x14402381a1060e)) (q (w 0xdc440d81070206 0x15c40fc8590815f 0x8cc40386a70ad2 0x82c05780ed0862) (w 0x12a2057c23b02a2 0x184c05741a183b2 0x2be31380010112 0x160a0ecc0510689))))) (q (q (q (q (w 0x1caa0e5c4ff0396 0x1ff20fcc56f07aa 0x1b9437342a58466 0xe8c1a243078862) (w 0x178401785ff060e 0x3b404f80c7011a 0x8ec30781070212 0x10f422284350882)) (q (w 0x1a7a183c1730346 0x10c421e869d07c6 0xd141d185fe86b7 0x2342f0802f06b6) (w 0x424056809f018e 0x5cc1838151020e 0x10d4220823b0346 0x232063c43d088a))) (q (q (w 0x8c005408d813e 0x1a7c0fc86848347 0x14408441f98d3a 0xd6e02881f8860f) (w 0x68411d808d0212 0x6841ad81068343 0x68610085ef1036 0x6821b8c3b1068d)) (q (w 0x2bc21e8445018e 0xfc2000c0010862 0x2be20385310bf6 0x1a8a063c0ad04a9) (w 0x2cc1f340018002 0xf8e0e6878e8343 0x13fe17587fb05d1 0x13fc0f3835b0351)))) (q (q (q (w 0x1114175829d05d2 0x206c0c844ff8862 0x17f42fc816f034a 0x9e416886190c36) (w 0x6aa168c2e905d6 0x123a0b9c173008e 0x123a2f0c42106b2 0x11341ab836b08ee)) (q (w 0x18c431a863d0bc2 0xa9c30886150c2e 0x1b3428186c686af 0x15c42d8870c8a07) (w 0xf5420786f68bc3 0x1a9c2b485e08bc7 0x4ac3528129024e 0x6a4028804b06ae))) (q (q (w 0x9e411d81b703ce 0x13fc16882eb05d2 0x5bc0e784a6824f 0x10fc21e8279037a) (w 0x13a41a741298476 0x1b1c3378331079a 0x384005412b8dae 0x16442d88693033a)) (q (w 0x4ac2b485710fb2 0xfa407682fb04ce 0x8cc04e80b30206 0x114025816d0b86) (w 0x694308804300a2 0x6dc0f382a71006 0xa2c218823b0252 0xbac17482790596)))))) (q (q (q (q (q (w 0x49c21f843d02e6 0x23204ec0890002 0x6a40838109005a 0x11140b9835b011b) (w 0x1e8a093c4310476 0x103c05741298ad2 0x2be35a86b307aa 0x180a095c129054a)) (q (w 0x2c35a86b3062a 0x182c07e80fb09fa 0x204c35a41b78252 0x3b43bf81b6837b) (w 0x6da095c0510256 0x2bc07e80fb037a 0x63c0d440af8252 0x6de3ae823304ce))) (q (q (w 0x4a437383030f5d 0xb460b681aa837b 0x1a2416280e50fb2 0xd5e09486bd0d6a) (w 0x1441ab83031049 0x1ef20dec129037a 0x2b42f386030746 0x10c40838109005a)) (q (w 0x2bc02881730352 0x49c09484310d6a 0xb5c32487ae815f 0x2092095c1290256) (w 0x4ac0db82d70c92 0x49c0948431015e 0x49c0de84370886 0x2be04e84310002)))) (q (q (q (w 0x4240d580ad0b9d 0xb5c16985e8824f 0xf3411782ef0136 0x1a54363866f02b6) (w 0x15a43d7412b8dae 0x14402582690256 0x1bd2095c3030086 0x4ac08480ad05a2)) (q (w 0x27400080890d36 0x276057843f087a 0x2be1ea80e507e9 0x7e41a382fb0d3e) (w 0x51c244835b0fea 0x15bc34f412b8862 0x4ae04e812b036f 0x51c18186e90d4d))) (q (q (w 0x10f440686a70ad2 0x276218809d0256 0x177421180770261 0xec42e485d306ba) (w 0x27c0b783a90746 0x6a4248848d005a 0x41c08481730356 0x18e2095c28b00a2)) (q (w 0xf9c1db80b30b92 0x49a098c0450096 0xda41f241bd8ec2 0x54416c860883f3) (w 0xf9a168c1a9031e 0x1f62080c2d10202 0x3b408180ad036e 0x79c0d2816d042a))))) (q (q (q (q (w 0xa3c145829d0bfa 0x123423a82eb05d2 0xedc31b80010d36 0x1244246838d0526) (w 0x8560258089013a 0x79c30085ed01dd 0x6a401682e9051e 0x27e0838109013e)) (q (w 0x27c35a856f0379 0x85204fc1ab02de 0x274000809f00a2 0x17441b481ba813f) (w 0x12ac0f388148377 0x11da0dec279034a 0x1854318863506b2 0x6f40b782a70c22))) (q (q (w 0x18fa0b7c279071a 0xdbc03b83b70bbe 0x45400185f280ef 0x1dc09780a10846) (w 0x5b43ec80ad0206 0x6ec0b7829b0952 0x9e409380450096 0x8ec17582e90516)) (q (w 0x1244246838d02e6 0x4044869b0252 0x232001c09f013a 0xc02881270256) (w 0x27411d809f0252 0x1eba001c00102e6 0x16141458077836e 0x1dc15c8502813f)))) (q (q (q (w 0x1de246809f08ea 0x1440468051016d 0x8ec0b9800300ee 0x1bea001c09d0002) (w 0x1de2b482c30a16 0x7e41c681311005 0x1d7c0098491091a 0xc04e80010112)) (q (w 0x4e1c183648007 0xa044c21b0389 0x6dc3f9408d901a 0x4043fa82d9056e) (w 0x40468003013a 0x15a42d886ec8003 0x600086a28007 0x102a046c36d0b01))) (q (q (w 0x1a8a04ec5af04ba 0x10f4246409f89ae 0x604f8000816f 0x27e10182070c09) (w 0x406291819b0989 0x1f7a08ac5b100ed 0x16e416c82c9044a 0x25e0458096824f)) (q (w 0x101a094c5570b5d 0x16aa095c33301fa 0x15c42d880770e3a 0x4be1ea840a80ef) (w 0x1f7a098c5750b29 0x1f5a0b7c5b905aa 0x16e4112821905aa 0x13a428f876c82e7))))))) (q (q (q (q (q (q (w 0x6de2dc851f02e6 0x6ee20783d50ef1 0x18320dec4450919 0xec424741f9858a) (w 0x866193840a842b 0x1574263421b81da 0x10f41f242258816 0xa9e1ea85308537)) (q (w 0x1022164c29d05d5 0x34c40942d18662 0xd4c00c834a8607 0xd6606983f286af) (w 0xd321adc7e704a1 0xf0c1a64369806a 0x10221b7c0650622 0x2a211c33301fa))) (q (q (w 0x20409f443787ba 0x110e29385a8887f 0x11de284846707ed 0x94607282af04a1) (w 0xdc2109c5bf0425 0xe442474371809a 0x31a1a0c3a30682 0xdfc19140c78516)) (q (w 0xc2431286508723 0x120c20143098a02 0x12a614c85828913 0x2a10ac14f0429) (w 0x14142c644ab80ba 0x13fe07c810e89fb 0xd0a0b9c51f02e5 0x3e4202450385fe)))) (q (q (q (w 0x16fe2da87828aeb 0x101a2e4c3af091d 0x1df22e7c0f90e42 0xebc24545d18282) (w 0x32406a800a8bbb 0x178624f84ae8bbf 0x101a2f2c1fb0f99 0x11ac37445e787aa)) (q (w 0x75417842bf857e 0x17b61ea83ec8bd3 0x16b42d585e50eb1 0xc4c1f645ef8e3a) (w 0xb4c0e845f38832 0x11742c945fb8ece 0x1806160876a8bfb 0x179a304c0e10f95))) (q (q (w 0x384111460b81fa 0xa741f182ea8447 0x183e21083e68c1b 0xfc2308c2990f55) (w 0x40a309c3ed0042 0xfba30ac1470172 0x126a30bc0e3062a 0x18862de8619879e)) (q (w 0xcb6294832d0985 0x4da312c51f0b4d 0xa5c12040838106 0xd0a318c0c30c4f) (w 0x76c0c5434389c2 0x18ce18983f28317 0x15942b882bd0b1d 0xa8c12046358a22))))) (q (q (q (q (w 0xfca31cc0b90c6f 0x101231ec3f106fa 0x145a01fc403007e 0x1424191463f86fe) (w 0x15ac31943238a0a 0x103c2b383ea8c67 0x3643c943eb87aa 0x19461ea84110ace)) (q (w 0x4da337c3bd06a9 0x159427e46bd8102 0x1b36025810889fb 0x152236dc3d907e1) (w 0x77c28c46e783de 0x1bb61ec863283bf 0x1eea37ac4790e45 0x159c15f470d8aca))) (q (q (w 0x1c8e0ee8518857f 0x1bda395c20d0a6d 0x20404d476b87ba 0x1c1616287048ef3) (w 0x1df62b882c50e19 0x1cbe084872f0921 0xef427783130695 0xe641a6477f8656)) (q (w 0xe6607b840900ba 0x1c3e06f84110e1d 0x10122f6c3130bd9 0x54c3e4478f87b6) (w 0x1e8e2ae84ac8f27 0x1574259818b0959 0x334376418b8aa6 0x1ebe02e81128ddb)))) (q (q (q (w 0x15c428285b10b19 0xb6413247bb8aca 0x11742b383ec8f7b 0x1f360cb82628f93) (w 0xde01b80390b9d 0x94a2e7c5e90df5 0xb9a2f4c2330ada 0x36c00547d78532)) (q (w 0xce421b47d98196 0x198a21bc409080a 0x54433947e782a6 0x71415981308fdb) (w 0xf6406985d48263 0x11441ed86f48bab 0xeec1df83648deb 0x1fce38e87828777))) (q (q (w 0x16340ee827b0389 0x11ac36547f58b22 0x11ae05c80c10d26 0x1fee234845706c9) (w 0x12222f6c56b0bd9 0x1054204448987b6 0x144c25a47fd81f2 0x1be622d86f89007)) (q (w 0xa9a0cac0fd0329 0x11fc3fe42a7881e 0x20263808260900f 0x20023d4c19b0f51) (w 0xdc089480f893e 0xf542078632806f 0x204e28f87829023 0x10c427a828b0b29)))))) (q (q (q (q (q (w 0x54c248853905d6 0x102a0a9c211076a 0x190225fc563097e 0xdfc1904641893e) (w 0x206e0a18108902b 0xfd2412c28b0e3d 0x149c156482b8ab2 0x20be0a882ea905b)) (q (w 0xc823b5c0f30ed5 0x105c37b48318046 0x159c20687dc8def 0x15ac34647dd87aa) (w 0x1a361f8813f07de 0x18d20efc38703bd 0x16c440943878b6a 0x17b620785ec8c6b))) (q (q (w 0x1c3a376c41b0dd9 0x105c3b5470f8ade 0x197620c865c8ed7 0x2ba3eac26b0fa9) (w 0x15b430040af8ade 0x17ce2b585f28c03 0x1dfa3bec5b10ef9 0x111c149477f881e)) (q (w 0x20ce13482f29027 0x942370c4d90dc1 0x16e417942518ade 0x82610482c885e7) (w 0x1c6038800500e5 0x232039c36b0525 0x1194382408d888e 0x1e8439b86788527)))) (q (q (q (w 0x5d60ba82428593 0x18621b5c5b30e69 0x116438846198b6e 0xdfc2c947058ae6) (w 0x1cde1be88308e23 0x164a3d0c5710ac5 0xd92418c50b0586 0x20de228883588c2)) (q (w 0x1b1241cc3db0815 0x133e26786d309aa 0x1a12369c5c90d49 0x132a41dc6630292) (w 0xec436247978f2e 0x10f4245483d876a 0x15fe2bf83e6907f 0x1f22420c47f0815))) (q (q (w 0x10420447c9881a 0xcc43cd4843807a 0x2116068800a8f37 0x1902315c62b0c85) (w 0x294217464189ca 0x6c091813c8c87 0x175a00dc007003e 0xebc29b413d8b86)) (q (w 0x14241e085448b87 0x11b422c8364908f 0xf7407d84049093 0x1c461be87109097) (w 0x1a12416c82d0b7d 0x9b40fa41438286 0x3e41388260909b 0x3e43ca484f8ac2))))) (q (q (q (q (w 0x85c03d80928f2b 0x30c120406180c2 0x36c13687ca80f7 0x85e21e83e68127) (w 0x98a428c1710355 0x304082485381f2 0x336066800a90ab 0x2a27fc27109fd)) (q (w 0x2a052c021014a 0xc9c3b740c98192 0x1f261ea87c890af 0x11742b383d50c25) (w 0x1016390840488bb 0x97a42cc23304bd 0x4f402a485b8aaa 0x4f60a882e880ab))) (q (q (w 0x9922c0c4390b01 0x8f4175485d81f2 0x1d8e21e876290bf 0xfa200dc01b0319) (w 0x10f43af418d85fe 0x72e0e5873890c3 0xbfc39cc43907c9 0x219604f82ea90c7)) (q (w 0x12421dcc7810771 0xbf61d482fd094a 0xb92252c0510209 0xa442c14781841a) (w 0x1f5e0a887d690cf 0x1e323bdc4450ef5 0x374088478d81c6 0x1d4617f875090d3)))) (q (q (q (w 0xe561ca838d0a6d 0x7e2435c5b30fdd 0x112a0fcc5bd08ca 0x78c0c8444b8c56) (w 0xd920d3c1a70356 0xa4a229c45308c6 0x57c35042938b7a 0x21be060869890db)) (q (w 0x1f4a438c71d0b51 0xb043f447d384da 0x35c136871a90e7 0x21d613682628e37) (w 0x1bca3dec2710f79 0x67426346f384e2 0x21d6119887490ef 0x14ca0d3c5f7034d))) (q (q (w 0x8fa2fbc38b0726 0x14ac1b5423f8522 0x21e627184ac8523 0x21e243dc20d0a71) (w 0x1bbc34c4879893e 0x55c0b2868e8ddf 0x21b6436868482cb 0x191a437c86f0ce5)) (q (w 0x1c743ef464785f6 0x9d613a86988fbf 0x14ac29488350fe9 0x16cc2b8836b0fde) (w 0x21f62878364906b 0x21fe34281550cc5 0x1c2a300c60110e5 0x1c2e16f871d055e))))))))) (q (q (q (q (q (q (q (q (w 0x1cea437c23b10dd 0x211c2c7854d03e6 0x7ce2b485090782 0x19c22a6c5270a91) (w 0x804380458f8446 0x1f3611987cc908f 0x174a439c73b0ecd 0xbaa059c0b3017e)) (q (w 0xb7c3fa41c98392 0xefc188834c8ba7 0x1a1405d86728623 0xefe29184c48177) (w 0x932177c15b05dd 0x2052291c0d7055e 0x205625984af0042 0xaca440c2c104a9))) (q (q (w 0x14a41b5488383f6 0x141c18784b0910b 0xe0c2128470910f 0x1e963d2800a9113) (w 0xbe2398c14d0e61 0x14da17cc1570556 0xa540bb4537876a 0xd920bbc2410486)) (q (w 0xeac225488b878a 0xa4422887f48757 0x112e2b887ef106a 0x16ac1c3c38705a9) (w 0x16a41ce87ee906b 0x142c38e439d8ae2 0x62425947ef8c6a 0x14ac2df4317862e)))) (q (q (q (w 0x222644486fa8b7f 0xab415e82d50b7d 0x16fe025881a855b 0xd9239fc30f0e7d) (w 0x149c3f9481b8a12 0x1652163c2b3058e 0x178222cc57308b2 0x52c17545e189c6)) (q (w 0x2540f882308fe7 0x53408442318136 0x14542c9488d8096 0x1ea2447c2b3038a) (w 0x2041c447a98a56 0x143c187846d0786 0x10ae21581229123 0x20e23cdc4130f35))) (q (q (w 0x10443ca48398906 0x24e11980928f2b 0x1f3222ec40d08b9 0x13bc44347cd84d6) (w 0xc5e2b68316910f 0xb1a176c2ed0bf5 0x9ac38542c78b62 0xbb613482ec8bf7)) (q (w 0x1ea030c16100c1 0x134084407b8546 0x156c133470b829a 0x71e0e386fa9127) (w 0x16b232cc6590a39 0x151c23881ef084a 0x13f428284ef03e6 0x1c3439d85270efa))))) (q (q (q (q (w 0x19e20f9c5b10ae2 0xddc19044fd8ee2 0x149c2a243498692 0x7cc38683c90e76) (w 0x7ce28285710b62 0x15a439d84f90389 0x155c2a8859089f3 0x64601481908a8b)) (q (w 0x1dc622a846706c9 0xfba374c2ad0dd1 0x1df618f8785003e 0x159c2b8865f07ed) (w 0x22560cd81c48cbf 0x9120f7c1ef0389 0x18820e4c2950392 0xc641b2462182ba))) (q (q (w 0x22660a882e6912f 0x6aa0d3c5c7034d 0xb1c38a45c790be 0x7400c809490bf) (w 0xddc1cd83649137 0x187616a861c8737 0x18ca2f0c5650bc1 0x141418984ef0f46)) (q (w 0xf5c1f647a38ace 0x97a44ec56708aa 0xae434c489f8ac2 0xaf416a882c8573) (w 0x228623d8624905b 0x2212451c0a301d1 0x20c427c44818902 0x20c60a5868489f3)))) (q (q (q (w 0x52633881490cc1 0xbda014c02900a9 0xfb202ac16104e2 0x97a0b0c3130836) (w 0x106c31942f7833a 0x1136315844c910b 0x1e1a06fc0df0d31 0x127c25a462b808e)) (q (w 0x6ac17d84f502da 0x83c02787c30a72 0x83e27284ac809f 0x1a1229cc5c90d39) (w 0xc4c1a74787857e 0x22741b247c389e2 0x229605c8626913b 0x229e1aa80390695))) (q (q (w 0x22a61de83c106c9 0x1a720c0c1810d31 0x70c27c48ab80a2 0x65c135885889f3) (w 0x62418f84b490b3 0x224c260840a915b 0x224e2d585ad0ab2 0x100a37bc0f90ded)) (q (w 0x712457c47f0826 0x15e408084c3072e 0x5cc2d485570aee 0xe5e16c85b90a3e) (w 0x89611285a50991 0x22c61ea840d0805 0x170a459c5530805 0xdcc28044df89be)))))) (q (q (q (q (q (w 0x13dc2698534916b 0x9f4099811c89a7 0x18941e9427d8152 0xd8c24a849902c6) (w 0x1e6c1b084510ae6 0x14fc08081c482c7 0x4cc2a285930a16 0x125424c86f50236)) (q (w 0x58c24c816708a2 0x4062288495079e 0x14f4178825b0989 0x164c16985430a7e) (w 0x2a413e811d0a8a 0x57c24a86f50f1e 0x40608084510932 0x164c0e085650a2d))) (q (q (w 0x2a413e811d0b22 0xf4c0ae86f50f1e 0xd841b1879b0202 0x114424c84950ae6) (w 0x41c10d83448203 0x4760a686628237 0xcac201414d8d36 0x1e240f181aa82bf)) (q (w 0x9020b1c17100a2 0x104c0af41e38516 0x2254265415f88fa 0xb24355421b893e) (w 0x22ac082427d8eea 0x157426542d381da 0x11e408043cf8806 0x14a419b84c287a7)))) (q (q (q (w 0x145e23f886a8933 0x18f229fc5710b29 0x2aa2a2c5550ac2 0x2ae1ee823901f6) (w 0x13a2c8c5610805 0x121436c404f8766 0x1e2614c82e48db3 0xdaa2f0c5050bc1)) (q (w 0x834269436b88fe 0x225628784b490d7 0x1c362b885b10e19 0x21523dbc47f0f6d) (w 0x15bc1f6485580a2 0x130c0cb84f29157 0x10b41b244f38996 0x22de24f83370ac6))) (q (q (w 0x91e123827f0969 0x9fe2ea83d90509 0xfca080c5b30201 0x110424840dd81ba) (w 0xc4c0c543a98752 0x8343c444418c66 0x46e028811a8f13 0xd623ccc3370f31)) (q (w 0x73417543598ade 0x127c26341cd839e 0x28c0548134839f 0x2e415182448153) (w 0x48e21481229173 0xeda1acc3d906b1 0xede248848d071a 0xeaa01bc271006d))))) (q (q (q (q (w 0x11e43c743a5874a 0x37618a80dc8757 0x152a45dc45707e1 0x234248454b8b6e) (w 0x118c041408d887a 0x7f4045408386c2 0x2ce059870a83fb 0x182a385c00501d1)) (q (w 0x1f9417c460b8672 0xe7c0fe42f982ae 0xe7e3cd836483fb 0xe723f2c5b90c49) (w 0x16d441a4387870e 0xe1e2da8386873b 0x20a2255c0690955 0x101a292c525090a))) (q (q (w 0x3ec13144078672 0xcbc3e148298472 0x38c42247c380be 0x26004870a906b) (w 0x2961f680a5085d 0x1c2e2b5831f0c05 0x4da45ec5b90e89 0x16c423b48bf800e)) (q (w 0x1fd40fd873488ef 0x16c43fac5710b56 0x35404148c18ace 0x17a206ac159000e) (w 0x9b43e980cb030e 0x741c083208bd3 0x16bc2ad825e8643 0x9ec0e981ee8703)))) (q (q (q (w 0x4120f7c1ad03a7 0x13c340427b84fa 0x21da13ec67509c2 0x7ec1334335866a) (w 0xf743ac856283f7 0x70c2b6849f0466 0x15dc1b248c38382 0x29c40a8563065a)) (q (w 0xdfc0ee825501a6 0x7140c384b3095e 0x15b4119849f0336 0x16842b1432d9186) (w 0x8cc05180a704ce 0x127c19684c50ada 0x12bc0ee8254814f 0x7120eec56d030e))) (q (q (w 0x230c05381dd0f52 0x2a053c233093e 0x12cc0108815066a 0x8cc24f818703ba) (w 0x2a0eec0a70ada 0x1e14005432d8312 0x127c053800b0312 0xd0e0288342866b)) (q (w 0x146243bc33910ed 0x12bc1b282b10a42 0x840d1831d04aa 0x68e2b6849f0016) (w 0x15ec0d1832d0965 0x130c0cd81dd038a 0x29c2b68233098e 0x68e24f8877066a))))))) (q (q (q (q (q (q (w 0x66c1df858b0a31 0x15ec1ed81c50ac6 0x205418e825506ca 0x2c0c484b3095e) (w 0x29c2b6823303ba 0xcc424f8877066a 0x1c72053c1a3066e 0x138c35241a38a26)) (q (w 0xf6c3a741dd814e 0xd9418e88948563 0x1982196c56d0312 0x1e82027c675009e) (w 0xac4196800b07ba 0xce42b68233093e 0x31c3984335866e 0xadc3f840c7911a))) (q (q (w 0x1f8c0b680c70d66 0x31e11986790d56 0xade1d982c90689 0xadc33a87750689) (w 0x1e92063c0c70766 0xade11988290c12 0x99a012c0e10049 0x9400580fb0346)) (q (w 0x6ac0b684b503be 0xb24106834305f6 0x19a433286670cc2 0x8cc24f8071018e) (w 0x139c27284cd0ada 0xadc1348339064e 0x1c605384e3097a 0x99c38e81871101)))) (q (q (q (w 0x15b411980fb019e 0x23c04881fe818f 0xabc1c1871d026e 0x9412a84b50582) (w 0x2c0c4831d01c2 0x127c0388081018e 0x12f425c856d0466 0x961b08339014e)) (q (w 0x50408185830d05 0xa7c2c7407189ea 0x1c408186830cee 0x19e2038c0ad0282) (w 0x1c4118827b009e 0xdec12a80ad002a 0x12d412381df0a26 0x2c2b18189063a))) (q (q (w 0x9a407680fb07fe 0x8cc24f825f04ce 0x139c27284cd0ada 0xce405384bd09c6) (w 0x13e0ee8335004a 0x1c633c827d0cc1 0x12d2047c1a3009d 0x2462b68189063a)) (q (w 0x19dc35483430d65 0x126c100814105d2 0x2ac20e824903c2 0xb2c12c8121086e) (w 0xd241be88290e3a 0x61c25a82fb0642 0xa0c2cc871d0b46 0x24400583dd0ac6))))) (q (q (q (q (w 0x15b4119849f011e 0x12f419384e709ca 0x941b08339014e 0x9602781dd066a) (w 0x61c289808503c1 0xbb441487a50c92 0x8cc13482d705aa 0x12f402780250ada)) (q (w 0x15dc2b14025814e 0x8cc24f836507b6 0x9601283370ada 0x9b4027c8290015) (w 0x12f419c80250126 0x109c0094025814e 0x4e2b6870b115a 0xc641fa84690241))) (q (q (w 0x9fc45b842d010b 0x4c00580fb0baa 0xcdc1ea83030ac6 0x8cc24f80250672) (w 0xf5404240138ada 0x102c21685db085a 0x4c07d85d504fe 0x127c11983d50ac6)) (q (w 0xe0c39140258ada 0x62445682550b12 0x132a042c56d0e16 0x3f40ce840b0b3e) (w 0x2160738084811f 0x21400580d30049 0x127c1ea8563011e 0x29c271856d0466)))) (q (q (q (w 0xb0c12a40258026 0x7ea042c56d030e 0x8cc0e2821b0336 0x179410d408f8026) (w 0x75c15486490123 0x15b411982691046 0x15e43cb40ab8026 0x15b40c38802818f)) (q (w 0x19240c387f0819f 0x1f1a090c56d05aa 0x179409041a381ea 0x132c119826905ee) (w 0x77e009849f033a 0x9a412b81f50241 0x192415a80908243 0x28c005835b0552))) (q (q (w 0x9a405581df0242 0x246009856d0466 0xf743ce88410839 0x3c42f440ab81f6) (w 0x4c05384e50156 0x68c00540ab804a 0x24e119809304da 0x8cc3e580fd0015)) (q (w 0x226c0a680708243 0xa2c3ff814103fa 0x2c0c48255096a 0x14d41d084f501fa) (w 0x96c265851b0e56 0x1394119849f0242 0x15b410680910026 0x139c0ee84e3099a)))))) (q (q (q (q (q (w 0x1c60558093014e 0x19c4224864707c9 0x66c3ad82af0d06 0xb941658267031e) (w 0x8cc24f82550516 0x99a090c20d0ada 0x61c0d2818f0e3a 0x29c266823302da)) (q (w 0x2ac04980710242 0x1a72038c1dd041a 0x1c603880a709ca 0x48611981d70f89) (w 0x13ec2d4847f0b81 0x1c742bc82670976 0x29c2718233011e 0x1c434b408f8122))) (q (q (w 0x1a7a038c0a709ce 0x1a9a038c071004a 0xb2c29a82e50afe 0x63c26582670a36) (w 0x53610682330eb6 0xb920c3c44907cd 0x146c16585350afe 0x163c0ce84cb04ce)) (q (w 0x8cc0a68683030e 0x1a7c34e820d015a 0x63e0658092829b 0x14a41b28777019d) (w 0x6742658839011e 0x1ac40c386870446 0x133424f814d0d5a 0x774012801309ca)))) (q (q (q (w 0x63c05680a709ce 0x61c2c7408f80e2 0x2b4169868301fa 0x1afc252867a819f) (w 0x23c0768697019e 0x139403880ad031e 0x1c601280a709ce 0x2012047c0910d35)) (q (w 0x1c404740918892 0x23e2f4809280e3 0x24e0cd825b10e5 0x12d428882890389) (w 0x88c0108259023e 0x14b439d8255049e 0x62419680930996 0x127c15880fd0016))) (q (q (w 0x1c4009856d0466 0x23e047809381f6 0x33e26585a504cd 0x1214196800b033a) (w 0x1c400980930562 0x2ac24f82330ada 0xcb40758084823f 0x12042d987250e3a)) (q (w 0x47c204841d0a2e 0x23c15880ab0ae2 0x4c01280710126 0x8cc2b680a709ca) (w 0x9c440b4013893e 0x1c641d86a0804b 0xfcc1f684570011 0x8dc0e8408587ae))))) (q (q (q (q (w 0xc341e08354811f 0x7941b685f08127 0xa3c17582e70b0e 0x1cdc2f040a78c1a) (w 0x1862055c50510f2 0x15bc38340eb82ba 0x40623d8100823f 0x1cfa030c1c100c1)) (q (w 0x1194310414d8aca 0x5862b5816082bb 0x223a0c3c4190df1 0x1354281418988da) (w 0x20e0038082831f 0x31a01bc0f5006d 0x13bc0f940c78aae 0x75e058824281eb))) (q (q (w 0x26c04a81f10115 0x7761e4854a812b 0x77e2db85771141 0x155c3ac81ed0989) (w 0x1b1c26d86d683c3 0x7c6210858483db 0x1b6a0f9c5bd0bf9 0x136442841f581a2)) (q (w 0xf5c22785f283f7 0x7fe20b82d083fb 0x1e9210dc3bb06ad 0x32e11980db0196) (w 0x91e07b84170f5d 0x1f42127c23304c5 0x3ce20a80f307ba 0xee213dc2bd0b9d)))) (q (q (q (w 0xd0a13ec439088e 0xf7c21b427f85f6 0x22611380888507 0x89e1af836308dd) (w 0x15740c580170e65 0xd7428085808513 0x13840ec429f8ca6 0xcdc23e87fc83b3)) (q (w 0x13cc2d2840a8553 0x89619882248563 0x1d0a15ac4e3072d 0x16ba15bc1c50eb2) (w 0x170215ec40b0982 0x29c24842c38ae2 0x23042928770814f 0xb461bb83ee8593))) (q (q (w 0x482169c6490d31 0x20fa16bc55304da 0x14241c442ed875e 0x108c032800a85ef) (w 0xf2c209879d069a 0x101c00540658662 0x120c08c8708863b 0xdcc18441198aee)) (q (w 0x120c3c743098946 0xcb622d86fe8643 0x2a197c32f0695 0x91c3d883358ed6) (w 0x1a62123c0f9082e 0x11fc3ef426984d2 0xd260608242868b 0x20821a5c8330d31)))))))) (q (q (q (q (q (q (q (w 0x104c07d879d0756 0xcb620c832c86bf 0x4fa093c1270d31 0xaec1b1c1350246) (w 0xdce43385f086db 0x165a1bbc56b0c05 0x1d8c3654389851a 0x5c425343ab8dae)) (q (w 0x1ad43a886b28767 0xb7c3d943b98d72 0xc76180831c877f 0x1a6213dc2d904f5) (w 0x48c09a40018002 0x13241cd83528797 0xa1c1b9439b86a2 0xdce1eb88ba850f))) (q (q (w 0xe6a1edc46d026d 0x1e9a01ec035007a 0x1eac0c687ad0516 0x1cd21cdc4d105fe) (w 0x19b21efc529090a 0x1dc437443f5907a 0x424026874c880f 0x2941f8404d8282)) (q (w 0x2962b984550ace 0x1cb220cc89707d9 0x8bc3bc442781b2 0xd6c34c442d82b6) (w 0x153c2ac83f286b7 0x12405e8104886f 0x2f62a7882a8093 0x772195c32b0731)))) (q (q (q (w 0x39434c41dd89d2 0x149c37385a881cb 0x35e06b86988733 0x123211ac2350d31) (w 0x7342544439886a 0x6c412581b4839b 0xb0616086988497 0x1a620bcc1790d31)) (q (w 0x61434c425384a6 0x95e12b8698830b 0x1a6212ac2550d31 0x8ec074424d849a) (w 0x386070869881d3 0x1a62069c0d30d31 0x92434c40db81b6 0x39e07386988493))) (q (q (w 0x1a62223c5690d31 0x15b434c447b8ade 0x5fe0bf86988937 0x1a62135c26b0d31) (w 0x8cc34c426d84da 0xb1616286988467 0x1a62252c7670d31 0x1b9434c42af855e)) (q (w 0x12ce3dc86988953 0x1a6225cc73b0d31 0x1f2c34c44bd8f9e 0x130e3ea86988983) (w 0x1a62152c2a50d31 0x45434c407780ee 0xe0018698822b 0x1a62057c0af0d31))))) (q (q (q (q (w 0xc0c34c44d18a62 0x94612886988607 0x1a6227dc7e90d31 0x88c34c42f385e6) (w 0x140e30486988447 0x62a289c7d90d31 0xa9c34c418b8476 0x14663878698854f)) (q (w 0x1a62149c2930d31 0x1c6c34c45218e0a 0x14c63e986988a5b 0x1a620fcc1f90d31) (w 0x1f3434c456390ea 0x15b642686988ad3 0x1a622b7c6010d31 0x148c34c45738bf6))) (q (q (w 0xc5e18b86988a47 0x1a6207ac0f50d31 0x13e434c457b90b2 0x15fe11d88a289f3) (w 0x1a622c4c8ab0d31 0x47c34c435986b2 0x4860908698823f 0x22042c23b0109)) (q (w 0x4c34c40098476 0x93e12786988027 0x1a62144c23b0511 0xb5c34c40cb8196) (w 0x8ee11d844085af 0x1a621cdc39b0d31 0x3c1f4424b8496 0x16bc16185ac801f)))) (q (q (q (w 0x157404e84c88587 0x121424c85290aae 0x1cc2f8409d866e 0x21ac43d81eb071e) (w 0x15cc2bd407389ee 0x12743cd83ba871f 0x15ac20c444188fe 0xf3c12e85ae8833)) (q (w 0x100c2ac84090a52 0x12ec1ab43cf8662 0x210c12e800b0b5e 0x100c1ee85590812) (w 0x103c16743578662 0x185c42242cf87aa 0x13262a7879e8977 0x184a0c3c3d5030e))) (q (q (w 0xf54095800b0992 0x61c1af412b8826 0x75404b412b8256 0xfac3534187837e) (w 0xa64056824083ab 0x7541ea830d0b12 0x104c196812b0d36 0x4ae1ea815f073e)) (q (w 0xd920afc3690bcd 0x113c1ea84130f32 0x2082095c12b08b6 0x169a196c45108c2) (w 0x1f221afc5770906 0x4ac0f9845d0646 0x224229816683e7 0xf142a48495093a)))))) (q (q (q (q (q (w 0xff419b83650a1a 0x9740e085570996 0x77c1a286250b5a 0x22623f851f0b6e) (w 0xb5a0b3c0130001 0xdb212ec57501f2 0x16d413d42d78382 0x141c27784ac84f7)) (q (w 0x3dc086430f861e 0x1402191c05d082e 0x604258434586ea 0x22a41aa436989e2) (w 0x74c2a3436d89de 0x5c41a243758f06 0x6e60dc823f10ce 0x11ca1a2c0d91109))) (q (q (w 0xeec0b5439f86f2 0x58418981fd08b6 0x374376800b00ba 0x5ae2b5841b07aa) (w 0xd343b88425073d 0x3dc199832b0812 0x2c0b5805d0836 0x15ac20d80dd0dda)) (q (w 0xc4c1ea834502c2 0x3de41d849081bb 0x18da0a4c1490921 0xfac44e4161815a) (w 0x1cba0b5c77f0626 0x5840b58683028e 0xc4c40880ad0d0a 0x58621884ef01ba)))) (q (q (q (w 0x18ca195c16d1171 0xc4c03580150512 0x11cc19588868513 0xa242bf8827084a) (w 0x5ac368881109de 0x4ac06e867d0d1e 0x28c413416182c2 0x15041af40a39022)) (q (w 0x2c00f84b10a7a 0xd541cf84250146 0x2044095816b02c2 0x11ca051c4ef0626) (w 0x157402f830f0cba 0x21431987a30476 0x15ac05180050012 0x2627780dd0626))) (q (q (w 0x15741ec877d01d1 0x15ac00483ed07de 0x2627780dd0626 0xc3c02f866f06c9) (w 0x15741eb818b0016 0x15ac1f6878d03ea 0x17e00484ef0626 0x62c00583bd0f85)) (q (w 0x13bc18983d906ca 0xd941de832e810b 0x21442286328147 0x17c23484570146) (w 0x21618984ef0012 0x115c042828906d9 0x13bc189800900be 0x28c18b800a8013))))) (q (q (q (q (w 0x1cb431983730aba 0xd64277856b01ca 0x2a02fc3130012 0x216189800906b2) (w 0x28e05183c1114d 0x58618b855d09a1 0x58418980a30109 0x19f2042c4ef0012)) (q (w 0x16fc35740a38292 0x28c07b868f0cd6 0x7f402f80dd0742 0xf342188633015a) (w 0x13bc0b0800b114e 0xc4c004858906b2 0x92a07bc08507ae 0x10407b83690a86))) (q (q (w 0x58400588a70072 0x2141eb863306b2 0xe618984ef0012 0x4240a1883b0cd5) (w 0x7f402f80dd0146 0xf341d08431015a 0xf5c31988a70b12 0x2c01c83510086)) (q (w 0xd642778161010a 0x2620783130012 0x19c201cc5b90885 0xc0415240418c6e) (w 0x15c42ce85d280bf 0x28e1dd8494810b 0x4fa07bc2990b2d 0xd5a0a1c07901c2)))) (q (q (q (w 0x1e6c23f84130776 0x58620a85748293 0xf9a0b5c33706c9 0x3ec205418b8186) (w 0x2b412a41f587ba 0x8ee1d783a483fb 0xdac28b88830b25 0x5d2125c4650b66)) (q (w 0xe2c0c740c5818a 0xb142c94175868e 0x40405142898b7a 0x28e209847f0b66) (w 0x1c4a080c4610e25 0x104c1e98821065a 0x1a0c14c87fe854b 0x97a187c6770d02))) (q (q (w 0x5437541ef83de 0xc5e1ff82668627 0x187a195c331115d 0xae615c86ef0706) (w 0xcb61bf837b0699 0x1a5a15cc4470571 0x3e425441818302 0x1a402e8334865f)) (q (w 0x1a606d800a80bb 0xbc206dc77307e9 0xd1616a81c50f7e 0x163202dc05b0d2d) (w 0x6cc34b43518e96 0x12642ab87e48367 0x211c3b64355890a 0x9c442e43578b52))))))) (q (q (q (q (q (q (w 0xdb607c853086d3 0xf541f580a51041 0x64c0f740a58666 0x130c1ad80150972) (w 0x5fc1358233088e 0x1fc054836283df 0x19ca054c1c10582 0x8c20a2c685028a)) (q (w 0x16dc27d84b30926 0x8cc1df85ef055e 0x8c603c838f0026 0x48c29485790b5d) (w 0x1e40a1813508a6 0x15dc0b580c68583 0xb04157852b0b5e 0x2a438e823104b6))) (q (q (w 0x2c08e80e10106 0x3ec07e81450ce6 0x50417080f908fe 0x2a63f686a08107) (w 0x1a82041c08301f2 0x52434e40c79062 0x10c422f869f0ebe 0x50c08b800a81c3)) (q (w 0x4e409f807f038a 0x66c11182af01c2 0x38600986a3033a 0x1d7c19280650d39) (w 0x117c091869f000e 0x4d409f843108c6 0x1a72003c0130d46 0x39434f818d0dfa)))) (q (q (q (w 0x1fc00380ad0446 0xb7c38e847f055e 0x8cc070826705ba 0x50404186a3023a) (w 0x2a40a286730026 0x1963f386a0800f 0xec23783790f16 0x74436f82270852)) (q (w 0x35c12885230ade 0x50411980c70a5a 0x95c2b1856d0ad2 0x1c29881c104da) (w 0x1054087407f8106 0x20c003807f04da 0x9b40d185130282 0xa22003c233000e))) (q (q (w 0xd9203fc4650a16 0x16f423c847d0e2a 0x1c0428b408382ba 0x1c1358697041a) (w 0x76c25240c78d4e 0x145c38e84bd0df6 0x31c06bc4470b66 0xc042b440c78d4e)) (q (w 0x59c070c69703de 0x31e35380c70d42 0x2b405d87dd0d3d 0x35e06b86a68177) (w 0xc1c34e800901e9 0x1a8434b8001000e 0x1a9c06386a501ae 0x484260830081eb))))) (q (q (q (q (w 0x1a8400080f5015a 0x1a9c223823301ae 0x13e400d40d78d2e 0xa4c03f852103f2) (w 0x16f405d82c508ca 0x59c350401b815a 0x6e34b80ff0036 0x224417d8821069d)) (q (w 0x1a141f482c508b2 0xf34277869f0b8a 0x12c34e86630012 0x141408483070086) (w 0x198a025c4470002 0x1fe16280830d9a 0xc94011802104a9 0xd4c1a684ef0e22))) (q (q (w 0x1a741e48413054a 0x16f4223804300a2 0xbec03a82f68043 0xfa4096843106ca) (w 0x104c05081a107a6 0x7dc3fb828b0792 0x11402380210d3a 0x40c084830701da)) (q (w 0x1fc34285bd0d3e 0x7cc12487dc8043 0x6c02586a10042 0x1c119869701ae) (w 0x6e35380c70d4a 0x7bc00580fb0ad1 0x1a9c00d826b032a 0x120c40d401b8466)))) (q (q (q (w 0x1c742d885cb0df6 0x8622381150a4a 0x71a011c5bd0201 0xd841ed40458ae2) (w 0x9f4059835c808f 0x10e2025c3e50e72 0xf1c216407583e2 0x20e24283ce80ff)) (q (w 0xe2050c4130881 0x13640b1403985b6 0x2ae2b280aa8167 0x32a05dc5710739) (w 0x16c41ba40c784da 0x35e26a81748197 0x3a07ac56706a1 0x87434b400f817e))) (q (q (w 0x3ee10f8696817f 0x1a5a080c2210d2d 0x5e434b410f82f6 0x4761148696822f) (w 0x1a5a090c22b0d2d 0x13ac34b412389ce 0x4e62768696825b 0x1a5a09fc26f0d2d)) (q (w 0x8b434b414384ea 0x19e03386968293 0x1a5a031c0630d2d 0x5fc34b405980b2) (w 0x58e139869682bb 0x1a5a0b5c26b0d2d 0x66434b41758326 0x5ee0cb869682f3)))))) (q (q (q (q (q (w 0x1a5a0bec17d0d2d 0x1ac34b417f8306 0x60e0d7869680d7 0x1a5a0c9c1ad0d2d) (w 0x6c434b4195836a 0x1be0cf806e832f 0x131a0ccc16d03f9 0x9dc17c419f82f6)) (q (w 0x161439e82448343 0x12d427a85828347 0x68e2b581a302da 0x7ec11f802d0395) (w 0x1440b887910166 0xe340f880a6805b 0x19c02740a78922 0x43c0d9404f82c6))) (q (q (w 0x1ac112871d04b2 0x2ce0b1885280d7 0xaf20bbc5f502ed 0x213c3de86f30ab6) (w 0x6be0a182f0835b 0xe4c2e182e30481 0x175c31483290682 0xebc1a3802b00a6)) (q (w 0x14e2d8885e8057 0x6c60bd813f0f69 0xce04d80330131 0x32204dc01500dd) (w 0x55c27f87b1006e 0xeca01bc0f904e2 0x3f413240c989ee 0x5f409841b582f2)))) (q (q (q (w 0x4c62b2850f0e82 0x4620e0c7fb0c2d 0xb3c0e0848908ae 0x71e14c864a8233) (w 0x4420e5c4d70191 0x102202ec0f900ba 0xcc42b0855d019e 0x2ca067c0f90dee)) (q (w 0xc641f7411182f6 0x8040cb41d188d2 0x76e0338868832f 0x48c24f817f0f09) (w 0x17e16c805e82ff 0x1c820a4c14900c9 0x58c07c86f702f6 0x7c600c831283df))) (q (q (w 0x652027c17b009d 0x23e1328263011e 0x81426981e90e8d 0x7ce11c86f2832b) (w 0x7ca0fbc6230615 0x23c0d940f181e2 0x97c0e98182811f 0x12e41bc83988367)) (q (w 0x15c428480450b1a 0x149c1af41d3888e 0x14940e984b906ca 0x62e0c586b483e7) (w 0x2124344843108aa 0x7cc41685250f76 0x11dc0c541f98e1a 0x1a2421881f906ca))))) (q (q (q (q (w 0x20b429287bb1092 0x90a0c5c70d03e6 0x30e35181710186 0x6d20fcc11705a9) (w 0xd920dac2d9027e 0x7e412641fb86be 0xfda0d7c143035e 0x2ec3b8848310fa)) (q (w 0xf7c20341f9870e 0x31c12e41fd8ace 0x1fd42a98160818f 0x81623f83df106e) (w 0x147c2a5875703c1 0xf14286854883c3 0x8e40748544843b 0x15dc1c2836481d3))) (q (q (w 0x87e2d685ab0a76 0x1594288817d095d 0x16c033800a82fb 0x19e0ae825280b7) (w 0x5ac0bc80fd049d 0xb2c32b82e682f3 0x44c130814102b2 0x5840b180f90ac2)) (q (w 0x3cc02d841508fe 0x142c41b85928443 0x1bd2111c5b70a4a 0x149c1b281c50502) (w 0xdac29280230446 0x8e14586a70a2e 0x1a120e2c8370fe9 0xcb429f422380f6)))) (q (q (q (w 0x8461088536844f 0x164c241850b0fbd 0x16c4292884906ca 0x932029c053058e) (w 0x17bc14581170fb6 0x10f42468475014e 0x29e003816b0466 0x201a08bc0910d1d)) (q (w 0xbba063c47f018e 0x13c0474229823a 0x21dc0bd80f902c6 0x19cc027c123093e) (w 0x1dbc056802a811f 0x31417f83af0216 0x1e4c351869d10fe 0x16c16586a50c62))) (q (q (w 0x3e40b1882904ca 0x5ec0478673099e 0x215c158402b8d42 0x994390855f0d72) (w 0xebc07c80b3009e 0x1aec35b86770de2 0xae0bd802b0d66 0x75c2e1816d032d)) (q (w 0x10c10880ef00ae 0x4c2013c00f004e 0x9c1d586931092 0xd940bb85d90bd6) (w 0x3b419088a5001e 0x128406081090206 0x131428d809d0f52 0x54424f817b0246)))))))))) (q (q (q (q (q (w 0xadc2b08316801f 0x127c2b2817d0e3a 0x5ec09181cf0f52 0x1d8c0f6800e804f) (w 0x3dc368400f804e 0x3fc20e8027001e 0x3040c686a2801f 0x1a6c007869d009f)) (q (w 0x16cc102400f8056 0x1a4430886948057 0x23c07b86a680af 0xac110408f804e) (w 0x1d7c11d8532813b 0x92c1b284f5083e 0xb7428d86710312 0xdac24082910c62))) (q (q (w 0x19fc34185b30a2e 0x44a04ec47f013a 0x105407c816300b6 0x15c33f815901e6) (w 0x15f403d82990f56 0x58c2024057813a 0x1a0202dc41501f2 0x11fc02d867900ae)) (q (w 0x23c02784cf02f6 0x3e34d869d001e 0x3043b2822504cd 0x67c2af80a90ce6) (w 0x7bc198813902f6 0x2a027c00f0d36 0x1f0410d83dd007a 0x104c3cd83310656)))) (q (q (q (w 0x13c007803d8272 0x13e05587ba801f 0x2ca02bc7630d41 0xd5a02dc17b096e) (w 0xd7c1b2876d0292 0x1a9c2b885250b62 0x19ca047c12d0a3e 0x16e096851f00b6)) (q (w 0x16c43f780cb0df5 0x15c047409d8a3e 0x222a047c69b001e 0x18942ab81e10932) (w 0x2ae0ef85b708fe 0x21c432781010439 0x5ec26285570b4e 0x2ce2db812d0a3e))) (q (q (w 0x3c09680ab011d 0xab413d8344801f 0x156c11b86a70b6a 0x4fc0bd81b110b6) (w 0x19fa047c00f05b2 0x85a062c67910c2 0x48c06280c18182 0x2fc0878182818b)) (q (w 0x31425b852b056e 0x216c44f855f0016 0x6c40da882906d2 0x3c16c813f02f6) (w 0x11c2047c6a1011e 0x1ba402284831092 0xf7c15685650176 0x157c0cf40bb8b6a))))) (q (q (w 0x23c09c83310362 0xd541b2408f801e 0x31628f85b906be 0x32e0d8855b0f3d) (w 0x1a9a007c00f011e 0x442047c00f01c2 0x218435c40e18466 0x45c05380ef8d66)) (q (w 0x2c38e8673030a 0x4c414817904be 0x384119816b02f6 0x23c2be85c1001e) (w 0x14f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026874044844417049),(1,1139543211641372724),(3,4362502177),(4,132506520821961),(7,116553937231912),(9,1876020),(13,68174083424281),(16,139104395690036),(17,132506251657277),(18,869298093987987609),(19,16980418600),(20,21762103707197362225094660),(21,16980385945),(22,2535551286409246197309061845893124),(25,7674638256168252833927),(27,118760209096857),(28,137455128289455),(29,13825794191),(30,15101141032),(31,122060287918215),(32,5756068766863774122004),(34,1153060609204003004),(35,76472121976357778191696012),(36,328791911534084101),(37,1393949037361004681582778072644361432978366470),(38,7121168332125947240468),(39,1139543212245549256),(41,16980517021),(42,9445602264932789985425),(43,1008875041712513077),(44,79723788034088),(45,16173563928),(46,972888032779903124),(47,12953092148),(48,7121222419309793493125),(49,79723788017704),(50,123154966519841),(51,73751264200033611230380072),(52,689132666402947124),(53,8560194578740835033128),(55,7379382251952721133609),(56,123155772473377),(57,20771479603946580021890959803962196009),(58,563003285842657312),(59,139104395968564),(61,68725181423645),(63,8892253987565024190600),(65,14497210569),(66,1139544861110403263),(68,1085491218140561559),(70,563003285440143392),(71,116556554739752),(72,68725181227033),(73,72846340893926240267346056),(74,62871743399174749788635270),(75,515045322516465967765447049350),(77,7379382258549992243241),(78,139104597450984),(79,1819489987478298665),(80,140752589496480),(81,139103322210505),(82,9335052419175861002439),(83,72543814273095857412415528),(84,123155503390753),(85,16175136993),(87,990909029164490804),(89,16175079464),(91,563003286044188704),(93,1139536614840238273),(94,1130524467044843668),(95,106114751766568),(96,563003285439946777),(97,1026867447841759261),(98,132506722074817),(99,123709554892852),(100,4612194982366663843881),(101,15101075496),(102,959350843269759108),(103,118760746041497),(105,117107988783156),(106,1013422626637553797),(107,3726625152293264719880),(109,1080973871396167761),(110,125908377215129),(111,117108257234996),(112,10268082216),(114,117108525670452),(115,117107988668468),(116,534854479835150058086298845237),(117,8892344075504718160017),(119,68916151280423201221025856),(120,12953264275),(122,5192923331761425220960975106777298),(125,97318390079528),(135,95118829854760),(138,139104395567156),(140,986407079945773213),(141,549708849885521705523585744921),(142,106114751537192),(143,959370087072161844),(144,132504104607784),(147,132506050895924),(148,130857119236286),(149,15101239497),(150,16175145000),(151,122060086493334),(155,66498963579883003948712076),(156,15638011944),(158,436884902143983641),(159,12953526312),(161,106115287646248),(162,85772108046369),(166,9335097462319832735945),(169,626473226744648405331644784657),(174,90718635196456),(175,65289853509024612403937415),(176,123709958013081),(177,12416393256),(178,869283249036984348),(179,53329803943961),(181,12415565864),(183,132506050896044),(185,16174817457),(186,11745419304),(188,9060122664),(189,1368104),(191,125908376657960),(192,125905154768936),(194,828757449729155124),(195,586846450364727971847129333894),(197,1153060609002872896),(199,454910296508121096),(200,161631296610313),(201,6789194543930004275240),(202,37783101295547710209122345),(204,9002857882560231677973),(208,9445602257234933522472),(209,567044850160771231534715207733),(211,31433584105133885452500996),(214,999905232900268182),(215,77378373745322215969554472),(216,12953468968),(217,70124671235668553455927336),(218,12953116712),(219,132504910110913),(220,110016861775403971802210345),(221,14899912905),(222,563003286043754525),(224,7969952819826344042629),(226,9445872510600535064782),(227,563005483121025065),(228,292763115857379348),(229,563012082606710825),(230,562985691106353184),(232,8449581680390233628820),(233,1153060609002676276),(234,117111747321980),(236,360328107062009881),(237,65289853400911829846237224),(238,132506252288176),(241,12684009492),(248,1098997070629511301),(249,1153060609002545204),(250,14899789971),(251,14647165200672710238212),(252,1153060608197435585),(253,140753461952716),(254,140754468643009),(255,122059280818326),(260,563012080190726176),(263,9003074083391570256068),(265,2271852728392916064217720206721040),(266,436900845800595473),(267,68725986992148),(268,122059884773447),(271,348489191446765157006201204385410897518756),(273,85770296270901),(275,5132053810961933878425690301759624),(276,58337681405931762861875240),(281,1466420),(282,12013690932),(291,110513267933337),(295,101166211055668),(297,9002839868169239298100),(298,9002857882567748780084),(308,12953526324),(310,12416393268),(319,887249263464357913),(321,122060287451268),(322,1099002567986733211),(323,309519165960651268772747190318),(327,68725651284027),(333,68725986992196),(335,1010196855121254340687550840876),(336,52232842756172),(339,117111478329396),(340,15101190297),(341,106115557081245),(342,16980123837),(345,139100905914525),(346,16175112385),(347,1099002567986626732),(348,139101979811892),(350,9224371951433525026966),(351,139102516682909),(353,8855509135252101005502),(356,139104395968725),(358,21341143103),(359,14295883977),(360,8117540287063730528404),(361,106115557081140),(363,58337054090517623159799948),(374,4612194978517903646793),(377,1085473625417711668),(382,3837377684225433083936),(384,1237124),(385,117107988676660),(386,106113677893648),(387,328785314934104084),(388,33853944663714794848952324),(391,623994322433242836887278977048),(392,68010047270111171421732997),(398,118761349857412),(400,14698610838),(401,905311496300560519),(405,15101214921),(407,12953264180),(410,110511187345540),(416,3837359659931050475552),(417,328801260268757017),(420,46732801245209),(421,1153054008711315508),(428,972894630654926900),(437,16980492513),(438,11543978036),(439,7969916788280344584325),(440,3837359656632179695633),(443,1031445275242692756),(448,1071978769857052838),(452,382841706414252057),(456,1067478469435760772),(458,508963938873499696),(459,16175136961),(460,9445858998153123594415),(461,55615199897253658359308340),(463,9298167940976811319452),(468,563003284903239712),(475,831929559901807477600748306448),(476,68916594038346598693904425),(477,123709689569481),(485,547226323740569426758552666252),(497,68725651152941),(501,139102516781257),(503,990910679573102740),(524,69219120722233432773116110),(529,122060287844487),(531,7969952819276588228761),(533,122608030015634),(539,1130522268021588116),(540,563003286044237856),(541,508960089911697440),(543,66498484090639526938181777),(547,16980549684),(549,1153060609204166878),(550,37480131907821365579317276),(565,76473413523137769741950997),(571,139104395894989),(573,16443416628),(576,16980385999),(580,14698610886),(589,16443547700),(594,1098981675520786484),(597,110511187443849),(605,66498890031621679220957318),(607,75566866813504664506876054),(615,131956697792617),(623,4169459609948582707241),(633,8855509137451392762054),(638,7379400274594278998037),(641,8449437545957482864692),(651,16980385982),(652,120960574496820),(658,16980517071),(668,900782054391398432),(671,1139544861982818492),(678,9445818463005818880175),(704,68726725238869),(708,8117540287063797563444),(712,122060287819955),(715,46733271146521),(739,257511175171498902040569094152),(740,508960090515644448),(742,213858904293420),(744,122606351818844),(750,508960090515800137),(751,86321931657350),(753,14295834774),(758,125908847075529),(763,508966138500735047),(764,3285287),(767,213861052039244),(769,1098999269653250196),(770,222105241501740),(771,224854020571180),(773,14497259655),(774,563000535318634528),(775,52232909922324),(776,563012082606809141),(777,9003002018649834406021),(778,436878302859436054),(782,106115221520534),(787,35737684910100),(789,238713322386694149),(790,222657145061452),(791,217709342736460),(792,46733606690845),(794,16980517054),(795,68723033743380),(796,68723033743385),(797,3318097),(798,9002984002601856114836),(799,1080994217999245484),(800,15973785801),(801,75566055071195379098886291),(802,55528894308372),(805,55529364168745),(808,139102516387993),(810,201766424133708),(812,499942443484299308),(813,125357748199465),(815,1153060607593455789),(838,4462664967283387205360403575185556),(862,544759511306622050728527675537),(868,141295566585920),(873,1080917243191697440),(876,1827020),(878,382835107532316694),(880,3726625152843020312601),(881,140753462083795),(889,106114818711702),(891,14094508185),(897,42041906573270440252408935167459459104),(900,110514274451588),(901,1031445275242299525),(907,7969952819276588228755),(908,12013584516),(910,1564844),(911,1153060607593250925),(915,454896551270359060),(916,563012082607030332),(917,4169459613797343305769),(918,7969952819276588228756),(924,68725584339012),(930,140753663410366),(931,3837377660034230853670),(932,4169419059958408093734),(936,454910296507981865),(937,8412616123095850721344),(938,4169401060404647960601),(942,83015275585544),(943,55531511914569),(944,12684599388),(945,563003285440045109),(948,4169401049959085973529),(949,13490135187),(950,9445818464106941358256),(952,139103053717710),(957,563003286043729945),(960,508942496182009897),(963,139102516682780),(964,4612194960923569856553),(968,3726571094801937383449),(970,14899912857),(971,1017922379920539814),(972,123709555359951),(973,15101288649),(975,16779059393),(981,68727060865084),(987,15101239446),(990,106114013405334),(992,123709555261590),(1003,4612122903329531928601),(1008,131954817966121),(1011,79171347292193),(1013,4169432588350818648072),(1017,436884902009765917),(1020,34638508965932),(1021,121510330744989),(1023,508942496047636512),(1024,16175087817),(1028,6789203542326521495584),(1029,53332421550148),(1030,105559626096665),(1031,16175112393),(1032,125908377215124),(1033,68726255427661),(1035,869298094524989600),(1036,328785314934104086),(1038,140754267390145),(1039,16980361409),(1040,119860459282631),(1042,1153060607592603709),(1043,122060086517910),(1044,12349390995),(1047,436884902009765913),(1048,85768417058849),(1050,117108525670534),(1051,139103322218702),(1053,85771571437601),(1060,139103053660317),(1061,14899937427),(1066,3136275284443231625238),(1069,134702926594214),(1072,563005485268770889),(1073,563005484866117705),(1074,14905261978522338271264),(1078,106113677393948),(1079,83568588398613),(1083,15571107975),(1085,4169450606598088564777),(1092,5192923329947446173211223989387420),(1097,140752388079766),(1099,1031444175731146949),(1100,436884902144081945),(1106,35737684910105),(1112,123709958037702),(1113,134705074340038),(1114,13429734148748914237484),(1118,132506050896062),(1119,66498963579883003948662917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2111830,get4 s2111830 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2111830 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5e412f806b0015 0x8cc0b5817b1052 0x1ae00780a70272 0x14942d881d303f5) (w 0x5740d984a4814f 0x5e4262800b0aa2 0x8cc0b5817b1052 0x1ac079c51f025a)) (q (w 0x195428e406b801e 0x29e05386a681ef 0x3c03582330361 0x4b43b680c480d7) (w 0x31609085b90a3e 0x40623f85b30389 0x11fc2d984470895 0x42e00780128213))) (q (q (w 0x1a2c348839b0d25 0x1c7433981850122 0x5e4070825f0016 0x8cc0b5817b1052) (w 0x1ac007810b007a 0x1a7c03580b3011e 0x1a9c176869c801f 0x7a432c403d88ea)) (q (w 0x1ae26f8395034a 0x154c2aa82bd04cd 0x146c29a84f50a7e 0x23e40f85710586) (w 0xb0c28d84df0d41 0x24610687810596 0x14fc2b287510d45 0x1ac11e83e681c3)))) (q (q (q (w 0x13d407084310916 0x83426e83af10f6 0xa3414a828b001e 0x3c40f80910d42) (w 0x1ae40f869b0d3a 0xb0c04785291091 0x7fc035408f903e 0xacc38f406b81f2)) (q (w 0x146c295859b0a6a 0x90405680468123 0x55421f40478472 0x66c0ce82b30bbe) (w 0xb2c040804704ce 0x1ffc3c081410fce 0x21ec27a80e0808f 0x38626e86a1075e))) (q (q (w 0x1bdc2a984ab044d 0x1a7419884170ed6 0x2124023828b01c2 0x3c35086310d0a) (w 0x1214241836501f2 0x1554022404780d6 0x1a6c15685b50de6 0x12142418365008e)) (q (w 0x6b2022c0f900d6 0x114353404785b2 0x17041658892808b 0x1ae2be82e10f12) (w 0x1ac34d80f9008d 0x67404a404781f2 0x20420b806d019e 0x1ae34486b30cce))))) (q (q (q (q (w 0xec06d80610015 0x1ef430e8247033a 0x504035827101e2 0x122c24683a1076a) (w 0x18607c843d05da 0x21c2ef842b0269 0x18740ce82370576 0x9c407887bd0de6)) (q (w 0x18435b868f02ca 0x1214241836500ae 0x11403d804708ea 0x1a8a022c00f01f2) (w 0x19ca023c69b0176 0xb8416182cb027a 0x11d405485c880af 0x83426f851b00ae))) (q (q (w 0x3b40474057801e 0x4f436e828b0596 0x19cc0548685105e 0x1d2435140618c62) (w 0x2443fc864103ce 0x11b409e83890392 0x19cc054886f0d0a 0x1214241869d06ca)) (q (w 0x18c4106805700c2 0x1a9c007804509ba 0x21bc322804680af 0x11400780570d4e) (w 0x11c0608672808f 0x11635286a1008a 0xc841b280d50445 0x1a9c20a82a901f2)))) (q (q (q (w 0x11fc01584150506 0x209429a402b808a 0xee2023c20d0f02 0x28c2b280470f3e) (w 0x20dc080851b0596 0x15c4240836b0a2e 0x3c26e80450b66 0x165c33940478d4e)) (q (w 0x215434e40578532 0x121c03d886d0142 0x224c33980ed0b76 0x15c34d85bb05b2) (w 0x3c022847f008e 0x532015c6a50056 0x2022022c49f09ca 0x8cc136800701f2))) (q (q (w 0x1a6c015800f041a 0xd92023c02b065e 0xa0c041848906de 0x6aa02bc331082e) (w 0x128c05a81a50052 0x114000867f0ce2 0x183c1b2801109fa 0x1234150841f1016)) (q (w 0x13d42ca84311092 0xe9c28d85290a6a 0xb2c38182c3075e 0x1ffc21d82e90516) (w 0x54c10682e1008e 0xac223800f09ba 0x4602380a90ae2 0x19cc00080bb0d35)))))) (q (q (q (q (q (w 0x11c015800f0022 0x14d40f580f68023 0x10c4219853f09ea 0x1c0c174848d074e) (w 0x83405487ff0516 0x1a6c1b3844709ba 0x4423a86d90572 0x15c4023802b001e)) (q (w 0x183a008c6a70d42 0x1fe40f381a50332 0x16ac2a7855b0542 0xa2c1658475071a) (w 0x1ffc174848d0922 0xa3c1068209011a 0x1a2014c43d09ba 0x9b402e884b0846))) (q (q (w 0x140c02f4045882e 0x51c342823304d2 0x19cc015800f0002 0x4c02280ee80bb) (w 0x15c3334045865e 0x12441d783b50d66 0xac19785c10052 0x4421e857d001e)) (q (w 0x127c24d820e8053 0xbec27a84f70cfe 0x19e415087390b02 0x12441c683af075a) (w 0x44014843d091a 0x3c01581670056 0xac00380448053 0x19da022c0290022)))) (q (q (q (w 0x114003805d02ce 0xa6007802b0052 0x105c191836f0669 0x19401e80458662) (w 0x114333403d8282 0x85c056803d0d66 0x504176848b076a 0x10f42be832f016e)) (q (w 0x19ca01ec6d908ea 0xa401e804582ce 0x1a84007802b0022 0xa603780948023) (w 0x1ca01ec415018d 0x6c351829d10c6 0xba413c86730d3a 0x9a434d820d000e))) (q (q (w 0x1a9c351839b0f56 0x3c26e80130d3a 0xac0088109008e 0xa2c00387fe8037) (w 0x2c00a801704aa 0x125c1be834d006a 0xf741dd83650d36 0x16ec2c887c11166)) (q (w 0xcc4195879b0106 0x3c00d84130142 0x5e008847f0056 0xc02015c0470ce5) (w 0x3b408380430622 0x1e6c041840906ca 0x5c0a0847f0662 0x44015801b0826))))) (q (q (q (q (w 0xbc02540118d4a 0x1b84083818f01ae 0x1a7a00bc05105fe 0x17dc14340118022) (w 0x15200dc19509ee 0x1dc008402b85b2 0xd60298684805f 0x1fcc35040478d4e)) (q (w 0x12e0088047052e 0xbac14588890005 0x4942d88447005e 0x1a8402386a70296) (w 0xdb2001c04b0022 0xbe3538673022a 0x1b24000818b0d4d 0x3c008852f005e))) (q (q (w 0x1b440f98020805f 0x4429786c9005e 0x62c06180348043 0x843538011001e) (w 0x4429780030d92 0x8635087630007 0xbe400855d0ded 0x44009865b0cfe)) (q (w 0xc22009c00f09ae 0x202c2c0800d067e 0x79c15081a50352 0x23424687f9071a) (w 0xa3c00384910c1a 0x10f400780110a5e 0x4a006c0030042 0x84007800d02ce)))) (q (q (q (w 0x1d8417a400d8d42 0x203c359401382e6 0xd2a010c3970d72 0x442dc81270ba2) (w 0x1a6c15a86a2806b 0x6ac0f381908097 0x4402581710e8e 0x34166861b0bf2)) (q (w 0x135c010404b801e 0x3c02584cd09c2 0x1a6a025c00d0022 0x340258035806a) (w 0x363508003087a 0x10f414d88b50b0d 0x16dc23f87448097 0xb2c008800d00a7))) (q (q (w 0xba40a58046801b 0x1a02ac0110d42 0xb9402a80578532 0x1a9a02ac00d05d2) (w 0x1a6a02ec0110c6a 0x22f4008405580aa 0x504009405f80aa 0x442dc8475091a)) (q (w 0x17c02a86a1087a 0xb6434d401380ba 0xba402b82e480ab 0x34001805500af) (w 0x15402e40038026 0xd621e80348027 0x34008802305c9 0x3600680570006))))))) (q (q (q (q (q (q (w 0xe00180530021 0xc16c800d0d35 0x203c02786c68007 0x20042a8809c801b) (w 0x44006865b0daa 0x3c26b84e1099a 0x13340108010801b 0x8600784d709c2)) (q (w 0x42011c3970d35 0xa7a023c631008e 0x23424883b70746 0x18ec326804b05c6) (w 0xa3c30285cd0c0e 0x1c1db404b887a 0x204c430809f0c76 0x10f4025828f0ec6))) (q (q (w 0x13e10382030416 0xf8c10582030095 0x11c053404b887a 0x4e00980110a3e) (w 0xc009804f0045 0x44271852f001e 0x1acc01786768047 0x19e40ab8024805f)) (q (w 0x16e42a384e90d16 0x129c1a484f5005e 0x218432581710516 0x147c100807b0d46) (w 0x3c0018013009e 0xd401180110a5e 0x44297800f009e 0x8e35080130006)))) (q (q (q (w 0x14bc025400d801a 0xc01184d70022 0x8c010800d001e 0x3ac338400d8d42) (w 0x5c21884490cc2 0x121c008852f0ebe 0x4c40980030416 0x1c34e800f001a)) (q (w 0x4c35181c7007a 0xc10081dd001e 0x3405584e308fe 0xb642d640078022) (w 0x4e2db847f0a3e 0x22433982190685 0x147c371800f02c2 0x1d4c359847f0b6e))) (q (q (w 0xc10081dd0026 0x4400680ab09c6 0x1a8a001c69f000e 0x1d74097400783a2) (w 0x2ba006c327067a 0x2a007c34105f6 0x1a12008c05900c6 0xea422282a1001e)) (q (w 0x3e21084310d4e 0xfac36c80a50805 0x19ca009c40f07aa 0x14e200bc0030f2a) (w 0x86352815108ea 0xc04119816b00cd 0x9640f86a68047 0x604017c7ab0d45))))) (q (q (q (q (w 0x8d408f82530516 0x1a0a01ac47b01a6 0x7f201ec6950c2a 0xc6c05e40478b6a) (w 0x13e2b381008097 0x1c62029c2fd0899 0xc0420582670672 0x190c1b2405582f6)) (q (w 0x14fc1c885150c06 0xce444c800b0516 0x15420582cb0e3a 0x15c40dd83d50602) (w 0xc3b880270ace 0xd0402986a280af 0x54400183e10eaa 0x6fc07d809680a7))) (q (q (w 0x254099853f0c7e 0x107c21780530cd2 0x7400c836507a2 0x38c30182fb0636) (w 0x54c45280270376 0x5c02b80050ae2 0xc3b883d50ace 0x1a6c00b88a50d0a)) (q (w 0x18fa029c6a70d42 0x254099853f030e 0xd941e8866d085e 0xc6c00e801906e2) (w 0x14071860305f6 0x159c01387710d26 0x1b5c45280570ae2 0x14c36786bb0d8a)))) (q (q (q (w 0xc00b81bb07aa 0x1540bf802e800b 0xf543eb82990596 0x1a9434d8003002e) (w 0x10c0c9401d8d42 0x54409e81070402 0xc0408786a10d36 0xb2c38e825901da)) (q (w 0x14a419b82c30816 0xf5400b801d000a 0x19fa002c00302f6 0x41c34086830e52) (w 0x5a403888170516 0x6430184310ff6 0x64c0218011002a 0x3b415b80bf021e))) (q (q (w 0x157c0bf85290a56 0x20a41c0826510b6 0x4fc02381b100aa 0x5ec1ea800505b2) (w 0x1a9a002c0030f2a 0xba008c003009e 0x5fc00886a50532 0x1edc18080cb0d36)) (q (w 0xf54002840d0f32 0x8e425f40058006 0x21dc262800b0b42 0x15ac24f830100aa) (w 0x1426684cf02fe 0xc0dd83d502f6 0x1d5400785c8800b 0x1a8434e86a50006)))))) (q (q (q (q (q (w 0x8a007c0ff0152 0x20a4127800b01ce 0x11ec0bd816b02f2 0x1600180050023) (w 0x46438487171041 0x56167840f0382 0x1b4200cc2c90d4d 0x1f5c34d401d807a)) (q (w 0xb2c35386730d42 0x3140bd84c50252 0x14164851f025a 0xc00880030f2a) (w 0xba2002c0050166 0x146c2d782cb0152 0x15c41d7820d0e56 0x1e5434186790cee))) (q (q (w 0x46a008c0050006 0x8e34e83af101a 0x1f8400183d50022 0x180a008c025000a) (w 0x2b4235800d04fe 0x1aec0a883070236 0x1b14340881f0ace 0xc3ca83d50dae)) (q (w 0x4600880050fc2 0x100c07680150039 0xf542078013104e 0xc1a009c0030f2a) (w 0x83405480510b8e 0x1b4433e881f0d6e 0x1f8400886cf0d82 0xc3ca80050026)))) (q (q (q (w 0xf5401186728023 0x1400187950fc2 0xa2c0e183ca8027 0x1c2c18f81a3056e) (w 0x8e1ea856b093e 0x5c43c88031034d 0x2c416b80230d46 0x124082883500f2)) (q (w 0x3f418086850cc6 0x53c0fa840b01da 0x1da408d83270282 0x1a741ea83af00a2) (w 0x4400980170c72 0x1a9400287e10006 0x4635080030376 0x7da009c0030032))) (q (q (w 0xe8c1a1862f005a 0x341d480750162 0x2064183862b0236 0xf541f0829902a2) (w 0x1a6c00284e10006 0xc3ca80130ce6 0xb6445e400d8d3a 0x1a22006c011001a)) (q (w 0x19fa009c691038e 0x18e433b8019838e 0x78c10f40238026 0x2084056801f0126) (w 0x15dc21b861303e2 0x5bc16c881d0a9e 0xc5400e80230b72 0x212c076800b002a))))) (q (q (q (q (w 0x24413803f0806 0x1e54006840f059e 0x44164800507aa 0x112005c6a10006) (w 0x2c00280030f2a 0x2e4344400b8d42 0x16ec22f847b028a 0xe8424e849707e6)) (q (w 0x4140ec8141015a 0xd0c02882fb020e 0x103400283d5002e 0x22c419387b701da) (w 0x1a7400580030f2a 0x16001800b0256 0x119c2da81f901e9 0x1a9c1ea857108ee))) (q (q (w 0x1a8405486d28017 0x4623b86a6801b 0x58c07c817b04c9 0x1e5c2cd865e802f) (w 0x99c2af823709e6 0x21423b83f907f6 0x1214241836508ce 0x3a4133401d8ace)) (q (w 0x184c30588350602 0x5ec013801d07e2 0x159c2338085002e 0x120c1b2800307aa) (w 0x5e19d8005090a 0x1a9a00ec89706ed 0x11d40064017802e 0x120c1b2847708fe)))) (q (q (q (w 0x1a6c0018005090a 0xd9415c84670a32 0xc00284850906 0x19ca006c0170d4e) (w 0x5e2dc81210342 0x5ec0ed88290639 0x19cc208816301f2 0x20a200fc00307aa)) (q (w 0x8a409b82ab02ea 0x8434d40238102 0x86002801f0676 0x26409b803b1051) (w 0xe8408e808102b6 0x20d410a848f0cda 0x11d42e486930ff6 0x14242848306ca))) (q (q (w 0x960da813f0006 0x198c3fd88350045 0x940a0814f0d0a 0x8409f81b505b2) (w 0x120c1b280030c72 0x7c0068005090a 0x86002847f0d42 0xe8c109402380b6)) (q (w 0x734247843903ca 0xa64054889905d6 0xd941b3847f0d36 0x14bc00684850906) (w 0x11d410a80ff0042 0x11fc3508023000a 0x8601080c5000a 0xf5420880df0c79)))))))) (q (q (q (q (q (q (w 0x3c34d402388f6 0x11fc33986a509b6 0x8c006857d0676 0x121424183650042) (w 0x19ca007c003000a 0xd9401080258046 0xc00284850906 0x84079800e804f)) (q (w 0x3943fd86bc801f 0x53c01a86850cc6 0x1a942e48141028e 0x120c1b28475004e) (w 0xc0068005090a 0x9e010800f0286 0xb4a00bc0170ce1 0x180c0d7837f0a9a))) (q (q (w 0x111400b804d015a 0x123c24683a10862 0x4842dc82f30282 0x11ec0068475004e) (w 0x121424183650046 0x3c0a18003000a 0x1423f86a10042 0x1a4c0568626801b)) (q (w 0x10c42b3865107e2 0x172424686d70d76 0x1044002847507aa 0x1944418400f8006) (w 0xc007869b0d4e 0x184406c8006801f 0x1b4c34d86a51062 0x11d40018411001e)))) (q (q (q (w 0x14242848306ca 0x19cc40686d2800f 0x1423a8007001f 0x1c011800e800f) (w 0x120c1b284750006 0x2a003c005090a 0x120c1b2800b8822 0x140018673090a)) (q (w 0xdc003400f800e 0x106200bc0030822 0x32424586910862 0x1a92010c693075e) (w 0x82013c4450bba 0xc1ea8411002e 0x3c0138483090a 0x1423a800d09c2))) (q (q (w 0xafc349400f8ce6 0xc1c2e480b90dae 0x1e1c35340178006 0x5e0018017028e) (w 0xa2c09d82850855 0x74068849f0346 0x1a8a010c3d50ad6 0xbec21a80210036)) (q (w 0x2043fd83050916 0x1a141d787690fd6 0x5c31c86a50cc6 0xc0078051042a) (w 0x120c1b2836708ea 0x342708005090a 0xd94012800f800e 0xc00284850906))))) (q (q (q (q (w 0x1a143fd80ae802f 0x444b86a70ef6 0x1c00782b9002e 0x120c1b284750006) (w 0x1e0068005090a 0x1214241801106c9 0x1a007c003000a 0x121424183650022)) (q (w 0x2192008c003000a 0x19340dc869b0532 0x14bc1b385ff0c5a 0x12142418365000e) (w 0x123421a848f0746 0x440028475001a 0x153c1cc82aa802f 0xfbc31e868d06fe))) (q (q (w 0x6e2dc80d902ae 0xc1ea84110d0a 0xcec242848306ca 0x10c424783a1037a) (w 0x1c0028475091a 0x26c02580388043 0x264019808b00de 0x8bc03f815b0102)) (q (w 0x5c01086710cc2 0x6f41d083b10862 0x11d4001848f091a 0x14242848306ca) (w 0x4400680070676 0x36400e86a2802f 0xa64418864b08d2 0x19da010c3650d36)))) (q (q (q (w 0x6a010c0210152 0x6e23480d905a2 0x6c41d822f0055 0xd9400183d50822) (w 0xcec00284850906 0x8433980070b72 0x3423f8011002e 0xc00284850906)) (q (w 0x120c1b28003004a 0x1a8a008c005090a 0x10c400e800f005a 0x18ac24680ad0162) (w 0x11d400183071032 0x1c0028483090a 0x22fa007c00d0022 0x11a401980290136))) (q (q (w 0xf1c117807f0102 0x51c40686630d0a 0x5e07f83650282 0x2b4218801d0001) (w 0x5c183848d001e 0xc0038011042a 0x14241848508ea 0x11fc350800d0676)) (q (w 0xfac33c4001800a 0x109c36340078d06 0x434e400d8ca2 0x1c9c18c86c2801f) (w 0xa5c31e83ed015a 0x1b1c345856708ce 0xf5400681d50d66 0x14242848306ca)))))) (q (q (q (q (q (w 0x3600184110002 0x3640e881c70d85 0x5e0de868a8023 0x120c1b284750022) (w 0x10440008005090a 0x3400086b30006 0x11d40de80128023 0x4421380dd001a)) (q (w 0x121424183650822 0xc3a006c003000a 0x7c006867907d6 0x121424183650002) (w 0x62008c003000a 0x433c80070012 0x14242848306ca 0x3433b80110006))) (q (q (w 0xd940058009803e 0xc00284850906 0x36431b868a8017 0x1b0c2b5863d015a) (w 0x120c1b283d50396 0xc2088005090a 0x1a42006c0010d4a 0x109c23a87ab037a)) (q (w 0x121424183650822 0x4600180dd000a 0x4415181cb0d21 0x1a9400680dd084e) (w 0x121424183650822 0x5a006c003000a 0xd9423a83d50036 0x400284850906)))) (q (q (q (w 0x6dc00680030822 0x2400f800b001a 0x14242848306ca 0x11a405680408017) (w 0x72c33f85ed1022 0x120c1b28007003e 0x2c33c8005090a 0x6dc35280030002)) (q (w 0x400586790012 0x14242848306ca 0x43403e80cc800f 0xd341998401012a) (w 0x109c41d806d0786 0xc208800f061a 0x14242848306ca 0x1e00386730282))) (q (q (w 0xc0c384839f02bd 0x18f41ac858901ca 0x103c15383eb061a 0x1c23d80230cf2) (w 0xd9423f800307aa 0x400284850906 0x40c07685e2800f 0x123421883ef015a)) (q (w 0xc34207800708ea 0x14242848306ca 0x57a004c00f0006 0x5439684bb0786) (w 0x198c207830d08d2 0x51c0a7869d0d0a 0x24242848306ca 0x40028003000e))))) (w 0x2847f0d42 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h44 h58 h59 h60 h64 h79 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u91 := (R (R (R Z3965 u15 15) u27 27) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u107 := (R (R (R Z3971 u15 15) u43 43) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u127 := (R (R (R Z3980 u15 15) u63 63) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2111830 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,(R u107 Z2214 107),Z3521⟩,⟨Z288,(R u85 Z1487 85),(R u127 Z2416 127),Z3936⟩,⟨Z576,Z1728,(R Z2776 u53 53),Z576⟩,⟨Z924,(R u101 Z1938 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z924⟩⟩,⟨⟨(R u65 Z70 65),Z1221,(R u37 Z2278 37),Z3633⟩,⟨(R u1 Z417 1),Z1518,Z2541,(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1760 u97 97),(R u115 Z2838 115),(R (R Z668 u69 69) u79 79)⟩,⟨Z995,Z2011,(R u127 Z3252 127),Z995⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2343,Z3745⟩,⟨Z475,Z1543,(R u115 Z2639 115),Z4105⟩,⟨Z777,(R (R Z1839 u44 44) u164 164),Z2899,Z777⟩,⟨(R u85 Z1062 85),Z2049,(R Z3316 u124 124),(R u85 Z1062 85)⟩⟩,⟨⟨Z178,(R (R u91 Z1390 91) u123 123),Z2369,Z3895⟩,⟨Z502,Z1606,(R u60 Z2667 60),Z502⟩,⟨Z820,(R u101 Z1891 101),(R u121 Z2944 121),Z820⟩,⟨Z1128,Z2117,Z3412,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1197,(R (R u107 Z2221 107) u123 123),Z3545⟩,⟨(R Z296 u69 69),Z1496,Z2450,Z3946⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1735 u33 33),Z2793,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z929,Z1957,Z3192,Z929⟩⟩,⟨⟨(R u1 Z91 1),Z1225,(R u101 Z2311 101),Z3642⟩,⟨(R u65 Z443 65),Z1527,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4019⟩,⟨Z690,(R (R (R Z1791 u33 33) u43 43) u51 51),(R u127 (R u115 Z2849 115) 127),Z690⟩,⟨(R (R Z1014 u28 28) u148 148),Z2022,(R u127 (R Z3259 u123 123) 127),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z156,Z1326,Z2348,Z3752⟩,⟨Z486,Z1550,(R (R u115 Z2645 115) u123 123),Z4116⟩,⟨Z792,Z1845,Z2909,Z792⟩,⟨(R u21 Z1077 21),Z2054,Z3321,(R u21 Z1077 21)⟩⟩,⟨⟨Z182,(R u91 Z1421 91),Z2373,Z3906⟩,⟨Z506,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u115 Z2679 115),Z506⟩,⟨(R Z825 u79 79),(R u37 Z1906 37),(R u121 Z2979 121),(R Z825 u79 79)⟩,⟨(R u21 Z1142 21),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3422,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1202,(R u107 Z2253 107),Z3598⟩,⟨Z396,Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3953⟩,⟨Z615,Z1751,Z2797,Z615⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R u37 Z1969 37),Z3207,(R (R (R Z962 u17 17) u27 27) u51 51)⟩⟩,⟨⟨(R u1 Z104 1),Z1230,Z2329,Z3666⟩,⟨Z462,Z1533,Z2590,Z4032⟩,⟨(R Z695 u142 142),(R u115 (R u107 Z1799 107) 115),Z2875,(R Z695 u142 142)⟩,⟨Z1038,Z2029,(R u127 Z3292 127),Z1038⟩⟩,⟨⟨Z161,Z1337,Z2358,Z3816⟩,⟨Z492,(R (R (R Z1579 u15 15) u27 27) u63 63),Z2659,Z4139⟩,⟨Z796,Z1868,(R u121 Z2932 121),Z796⟩,⟨(R u85 Z1103 85),Z2058,Z3326,(R u85 Z1103 85)⟩⟩,⟨⟨Z192,(R u91 Z1426 91),Z2377,Z3918⟩,⟨(R u91 Z541 91),Z1654,Z2689,(R u91 Z541 91)⟩,⟨Z898,(R u37 Z1910 37),(R u127 (R u121 Z3132 121) 127),Z898⟩,⟨(R u85 Z1158 85),Z2166,Z3428,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1217,Z2260,Z3608⟩,⟨Z403,Z1513,Z2484,(R (R Z3964 u15 15) u79 79)⟩,⟨Z651,Z1755,(R Z2803 u117 117),Z651⟩,⟨(R u115 Z972 115),(R u101 Z1986 101),(R u127 Z3241 127),(R u115 Z972 115)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 (R u91 Z1277 91) 121),Z2335,Z3691⟩,⟨Z471,Z1539,(R u115 Z2626 115),Z4071⟩,⟨Z720,(R u115 (R u107 Z1811 107) 115),(R (R Z2885 u64 64) u184 184),Z720⟩,⟨(R u21 Z1046 21),Z2035,(R u127 Z3299 127),(R u21 Z1046 21)⟩⟩,⟨⟨Z173,(R u91 Z1373 91),Z2365,Z3825⟩,⟨Z498,(R u127 (R u91 Z1586 91) 127),Z2663,Z498⟩,⟨Z816,(R u37 Z1875 37),(R u121 Z2940 121),Z816⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z3352,(R u85 Z1108 85)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),(R u107 Z2409 107),Z3928⟩,⟨(R u107 (R u91 Z548 91) 107),Z1658,Z2766,(R u107 (R u91 Z548 91) 107)⟩,⟨Z920,(R u101 Z1933 101),(R u127 (R u121 Z3144 121) 127),Z920⟩,⟨(R u85 Z1168 85),(R u107 Z2201 107),Z3503,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1187,(R (R u107 Z2217 107) u123 123),Z3522⟩,⟨Z291,(R u85 Z1488 85),(R u127 (R u107 Z2420 107) 127),Z3938⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1729,(R Z2777 u53 53),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z925,(R u101 Z1939 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z925⟩⟩,⟨⟨(R u65 Z71 65),Z1222,(R u37 Z2291 37),Z3635⟩,⟨(R u65 Z434 65),Z1519,Z2560,(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1761 u97 97),(R u115 Z2839 115),(R (R Z670 u69 69) u79 79)⟩,⟨Z1001,Z2016,(R u127 Z3253 127),Z1001⟩⟩,⟨⟨Z141,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2344,Z3746⟩,⟨Z478,Z1544,(R (R u115 Z2641 115) u123 123),Z4106⟩,⟨Z788,(R (R Z1842 u44 44) u164 164),Z2901,Z788⟩,⟨(R u85 Z1066 85),Z2050,Z3317,(R u85 Z1066 85)⟩⟩,⟨⟨Z179,(R (R u91 Z1391 91) u123 123),Z2370,(R (R Z3897 u15 15) u79 79)⟩,⟨Z503,Z1620,(R u115 Z2674 115),Z503⟩,⟨Z821,(R u101 Z1895 101),(R (R u121 Z2945 121) u123 123),Z821⟩,⟨(R u21 Z1130 21),Z2135,Z3413,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1199,(R (R u107 Z2222 107) u123 123),Z3546⟩,⟨(R (R Z352 u69 69) u79 79),Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3949⟩,⟨Z612,(R Z1737 u33 33),Z2794,Z612⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3193,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),Z1226,(R u101 Z2317 101),Z3661⟩,⟨Z455,Z1529,(R (R Z2567 u58 58) u178 178),Z4022⟩,⟨Z691,(R u107 Z1796 107),(R u127 (R u115 Z2850 115) 127),Z691⟩,⟨(R (R Z1015 u28 28) u148 148),Z2023,(R u127 (R Z3260 u123 123) 127),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z158,Z1328,Z2353,Z3756⟩,⟨Z488,Z1553,(R (R u115 Z2646 115) u123 123),Z4120⟩,⟨Z793,Z1865,Z2910,Z793⟩,⟨(R u21 Z1078 21),Z2055,Z3322,(R u21 Z1078 21)⟩⟩,⟨⟨Z183,(R u91 Z1422 91),Z2374,Z3909⟩,⟨Z507,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u115 Z2680 115),Z507⟩,⟨(R Z826 u79 79),(R u37 Z1907 37),(R u121 Z2980 121),(R Z826 u79 79)⟩,⟨(R u21 Z1144 21),Z2161,Z3424,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1205,(R u107 Z2254 107),Z3599⟩,⟨Z400,Z1510,Z2475,Z3957⟩,⟨Z616,Z1752,Z2798,Z616⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),Z3208,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 (R u91 Z1265 91) 121),Z2330,Z3668⟩,⟨Z463,Z1536,Z2591,Z4067⟩,⟨Z700,(R u107 Z1800 107),(R (R Z2880 u64 64) u184 184),Z700⟩,⟨Z1039,Z2030,(R u127 Z3293 127),Z1039⟩⟩,⟨⟨Z162,Z1338,Z2359,Z3817⟩,⟨Z495,(R u91 Z1580 91),Z2660,Z4144⟩,⟨Z797,Z1869,(R u121 Z2933 121),Z797⟩,⟨(R u85 Z1104 85),Z2060,Z3327,(R u85 Z1104 85)⟩⟩,⟨⟨Z193,(R u91 Z1428 91),Z2379,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u107 Z542 107),Z1655,(R Z2699 u124 124),(R u107 Z542 107)⟩,⟨Z899,(R u37 Z1911 37),(R u121 Z3137 121),Z899⟩,⟨(R u85 Z1159 85),Z2167,Z3446,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1218,Z2264,Z3610⟩,⟨Z405,Z1514,Z2485,(R (R Z3966 u15 15) u79 79)⟩,⟨Z654,Z1756,Z2806,Z654⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z1987 101),(R u127 Z3245 127),(R u115 (R u91 Z980 91) 115)⟩⟩,⟨⟨(R u65 Z126 65),Z1288,Z2340,Z3692⟩,⟨Z472,Z1540,(R u115 Z2627 115),Z4075⟩,⟨Z721,Z1818,Z2886,Z721⟩,⟨(R u21 Z1050 21),Z2042,(R u127 Z3300 127),(R u21 Z1050 21)⟩⟩,⟨⟨Z175,(R u91 Z1375 91),Z2366,Z3854⟩,⟨Z499,(R u127 Z1588 127),(R u60 Z2664 60),Z499⟩,⟨Z817,(R u37 Z1879 37),(R u121 Z2941 121),Z817⟩,⟨(R u85 Z1109 85),(R u121 (R u107 Z2102 107) 121),Z3373,(R u85 Z1109 85)⟩⟩,⟨⟨Z285,(R u85 Z1475 85),(R u127 Z2411 127),Z3929⟩,⟨(R u107 (R u91 Z554 91) 107),Z1712,Z2768,(R u107 (R u91 Z554 91) 107)⟩,⟨Z921,(R u101 Z1934 101),(R u121 Z3150 121),Z921⟩,⟨(R u85 Z1170 85),(R u107 Z2203 107),Z3505,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1189,(R (R u107 Z2219 107) u123 123),Z3524⟩,⟨Z292,(R u85 Z1490 85),(R u127 (R u107 Z2425 107) 127),(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1732,Z2790,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z926,(R u101 Z1940 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z926⟩⟩,⟨⟨Z87,Z1223,(R u101 Z2304 101),Z3639⟩,⟨(R u65 Z437 65),Z1521,(R (R (R Z2562 u49 49) u58 58) u178 178),(R (R Z3977 u15 15) u79 79)⟩,⟨Z671,(R Z1763 u97 97),(R u127 Z2840 127),Z671⟩,⟨(R (R Z1011 u28 28) u148 148),Z2017,(R u127 Z3257 127),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z149,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2345,Z3747⟩,⟨Z479,Z1545,(R (R u115 Z2642 115) u123 123),Z4110⟩,⟨Z789,(R (R Z1843 u44 44) u164 164),Z2906,Z789⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2051,Z3318,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z180,(R (R u91 Z1392 91) u123 123),Z2371,Z3900⟩,⟨Z504,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u115 Z2676 115),Z504⟩,⟨Z822,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2977 121),Z822⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3417,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1200,(R u107 Z2250 107),Z3550⟩,⟨Z369,Z1501,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3950⟩,⟨Z613,Z1749,Z2795,Z613⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z3205,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1227,(R u101 Z2322 101),Z3663⟩,⟨Z459,Z1530,Z2588,Z4023⟩,⟨(R Z692 u142 142),(R u115 Z1797 115),(R u115 Z2851 115),(R Z692 u142 142)⟩,⟨Z1036,Z2025,(R u127 (R Z3262 u123 123) 127),Z1036⟩⟩,⟨⟨Z159,Z1335,Z2354,Z3810⟩,⟨Z489,(R (R (R Z1576 u15 15) u27 27) u63 63),Z2647,Z4122⟩,⟨Z794,Z1866,Z2911,Z794⟩,⟨(R u21 Z1080 21),Z2056,Z3323,(R u21 Z1080 21)⟩⟩,⟨⟨Z185,(R u91 Z1423 91),Z2375,Z3914⟩,⟨Z512,Z1634,(R u115 Z2683 115),Z512⟩,⟨Z883,(R u37 Z1908 37),(R u121 Z2981 121),Z883⟩,⟨(R u85 Z1156 85),Z2164,Z3425,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1206,(R u107 Z2256 107),Z3602⟩,⟨Z401,Z1511,Z2482,Z3959⟩,⟨(R (R Z644 u5 5) u15 15),Z1753,Z2799,(R (R Z644 u5 5) u15 15)⟩,⟨(R u91 Z970 91),(R u37 Z1972 37),Z3209,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2332,Z3670⟩,⟨Z466,Z1537,Z2592,Z4068⟩,⟨Z718,(R u115 Z1801 115),(R (R Z2881 u64 64) u184 184),Z718⟩,⟨Z1040,Z2031,(R u127 Z3294 127),Z1040⟩⟩,⟨⟨Z163,Z1339,Z2361,Z3820⟩,⟨Z496,(R u127 Z1583 127),(R u60 Z2661 60),Z4146⟩,⟨Z814,Z1870,(R u121 Z2934 121),Z814⟩,⟨(R u85 Z1106 85),(R u121 (R u107 Z2093 107) 121),Z3328,(R u85 Z1106 85)⟩⟩,⟨⟨Z247,Z1431,Z2382,Z3922⟩,⟨(R u91 Z546 91),Z1656,Z2753,(R u91 Z546 91)⟩,⟨Z903,(R u37 Z1913 37),(R u121 Z3138 121),Z903⟩,⟨(R u85 Z1166 85),Z2168,Z3489,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1219,(R Z2275 u124 124),Z3613⟩,⟨Z406,Z1515,Z2486,(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R Z665 u69 69) u79 79),Z1757,(R (R (R Z2832 u51 51) u53 53) u63 63),(R (R Z665 u69 69) u79 79)⟩,⟨(R u115 (R u91 Z982 91) 115),(R u101 Z1998 101),(R u127 Z3247 127),(R u115 (R u91 Z982 91) 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1305,Z2341,Z3694⟩,⟨Z473,Z1541,(R u115 Z2630 115),Z4077⟩,⟨Z722,Z1825,Z2888,Z722⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2043,Z3304,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z176,(R u91 Z1384 91),Z2367,Z3866⟩,⟨Z500,(R u127 (R u91 Z1592 91) 127),(R u60 Z2665 60),Z500⟩,⟨Z818,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),Z818⟩,⟨(R u85 Z1111 85),(R u121 (R u107 Z2106 107) 121),Z3375,(R u85 Z1111 85)⟩⟩,⟨⟨Z286,(R u85 Z1481 85),(R u107 Z2413 107),Z3931⟩,⟨(R u107 (R u91 Z558 91) 107),Z1724,Z2770,(R u107 (R u91 Z558 91) 107)⟩,⟨Z922,(R u101 Z1936 101),Z3158,Z922⟩,⟨(R u85 Z1171 85),(R u107 Z2205 107),Z3517,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,(R (R u107 Z2220 107) u123 123),Z3525⟩,⟨Z293,(R u85 Z1493 85),Z2435,Z3943⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1734 u33 33),Z2791,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z927,(R u101 Z1941 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z927⟩⟩,⟨⟨(R u1 Z90 1),Z1224,(R u101 Z2310 101),Z3641⟩,⟨(R u65 Z441 65),Z1525,(R (R (R Z2563 u49 49) u58 58) u178 178),(R (R Z3979 u15 15) u79 79)⟩,⟨Z681,Z1765,(R u127 Z2841 127),Z681⟩,⟨(R (R Z1013 u28 28) u148 148),Z2019,(R u127 (R Z3258 u123 123) 127),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z155,Z1325,Z2346,Z3750⟩,⟨Z484,Z1546,(R (R u115 Z2644 115) u123 123),Z4112⟩,⟨Z790,(R (R Z1844 u44 44) u164 164),Z2907,Z790⟩,⟨Z1076,Z2053,Z3319,Z1076⟩⟩,⟨⟨Z181,(R (R u91 Z1393 91) u123 123),Z2372,Z3903⟩,⟨Z505,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u115 Z2677 115),Z505⟩,⟨(R Z824 u79 79),Z1905,(R u121 Z2978 121),(R Z824 u79 79)⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3418,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1201,(R u107 Z2251 107),Z3551⟩,⟨Z384,Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3952⟩,⟨Z614,Z1750,Z2796,Z614⟩,⟨Z936,(R u37 Z1961 37),Z3206,Z936⟩⟩,⟨⟨(R u1 Z103 1),Z1228,Z2325,Z3665⟩,⟨Z460,Z1532,Z2589,Z4025⟩,⟨(R Z693 u142 142),Z1798,Z2859,(R Z693 u142 142)⟩,⟨Z1037,Z2028,(R u127 (R Z3263 u123 123) 127),Z1037⟩⟩,⟨⟨Z160,Z1336,Z2356,Z3811⟩,⟨Z491,(R (R (R Z1578 u15 15) u27 27) u63 63),(R u60 Z2658 60),Z4137⟩,⟨Z795,Z1867,(R u121 Z2931 121),Z795⟩,⟨(R u21 Z1085 21),Z2057,Z3325,(R u21 Z1085 21)⟩⟩,⟨⟨Z191,(R u91 Z1425 91),Z2376,Z3916⟩,⟨(R (R (R Z538 u15 15) u27 27) u43 43),Z1653,Z2685,(R (R (R Z538 u15 15) u27 27) u43 43)⟩,⟨Z896,(R u37 Z1909 37),(R u121 Z2982 121),Z896⟩,⟨(R u85 Z1157 85),Z2165,Z3427,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1216,(R u107 Z2258 107),Z3603⟩,⟨Z402,Z1512,Z2483,(R (R Z3963 u15 15) u79 79)⟩,⟨Z650,Z1754,(R Z2802 u117 117),Z650⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z1985 101),Z3210,(R u115 (R u91 Z971 91) 115)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u91 Z1274 91) 121),Z2333,Z3690⟩,⟨Z470,Z1538,Z2593,Z4070⟩,⟨Z719,(R u115 (R u107 Z1808 107) 115),(R (R Z2884 u64 64) u184 184),Z719⟩,⟨(R u21 Z1044 21),Z2034,(R u127 Z3298 127),(R u21 Z1044 21)⟩⟩,⟨⟨Z164,Z1340,Z2362,Z3823⟩,⟨Z497,(R u91 Z1584 91),(R u60 Z2662 60),Z4163⟩,⟨Z815,(R u37 Z1873 37),(R u121 Z2939 121),Z815⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z3351,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1437,(R (R (R Z2408 u15 15) u43 43) u63 63),Z3925⟩,⟨(R u107 Z547 107),Z1657,Z2764,(R u107 Z547 107)⟩,⟨(R Z906 u17 17),(R u101 Z1932 101),(R u127 (R u121 Z3143 121) 127),(R Z906 u17 17)⟩,⟨(R u85 Z1167 85),Z2169,Z3500,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1220,Z2276,Z3632⟩,⟨(R u1 Z408 1),Z1516,(R u121 (R u115 Z2516 115) 121),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R Z666 u69 69) u79 79),Z1758,(R u127 (R u115 Z2837 115) 127),(R (R Z666 u69 69) u79 79)⟩,⟨Z989,(R u101 Z2000 101),(R u127 Z3251 127),Z989⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2342,Z3696⟩,⟨Z474,Z1542,(R u115 Z2632 115),Z4103⟩,⟨Z723,Z1831,Z2897,Z723⟩,⟨(R u85 Z1060 85),Z2048,Z3305,(R u85 Z1060 85)⟩⟩,⟨⟨Z177,(R (R u91 Z1389 91) u123 123),Z2368,Z3868⟩,⟨Z501,(R u127 (R u91 Z1597 91) 127),Z2666,Z501⟩,⟨Z819,(R u101 Z1889 101),(R u121 Z2943 121),Z819⟩,⟨(R u85 Z1112 85),(R u121 Z2109 121),Z3380,(R u85 Z1112 85)⟩⟩,⟨⟨Z287,(R u85 Z1482 85),(R u127 (R u107 Z2414 107) 127),Z3932⟩,⟨Z565,Z1726,Z2771,Z565⟩,⟨Z923,(R u101 Z1937 101),Z3178,Z923⟩,⟨Z1180,(R u107 Z2211 107),Z3519,Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
