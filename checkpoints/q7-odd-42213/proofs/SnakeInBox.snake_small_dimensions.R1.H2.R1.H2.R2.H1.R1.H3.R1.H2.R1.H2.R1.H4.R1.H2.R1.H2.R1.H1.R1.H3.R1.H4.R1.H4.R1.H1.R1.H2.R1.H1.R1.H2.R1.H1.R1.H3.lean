import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2705605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (lf 57727649128487) (lf 11953868503918762827780) (lf 140202833862875)) (node (node (lf 86321394720901) (lf 3342667) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 647245) (lf 57731273498697)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 101553901350691461298487368) (lf 62129856897071)) (node (node (lf 4362346513) (lf 138553901154406) (lf 4362346513) (lf 4362346513)) (lf 1564735) (lf 1794139) (lf 974935))) (node (node (node (lf 10000343173) (lf 3326235) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 56630151028807) (lf 436900847076114464)) (node (node (lf 26940249612297) (lf 3342691) (lf 26940249612297) (lf 26940249612297)) (lf 91882494582086001678942224) (lf 6241755149) (lf 7047028777)) (node (node (lf 10404369013426366930962) (lf 105565330604086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 132506252353737) (lf 140203773452463)) (node (lf 55528357437477) (lf 8523341871) (lf 53332555816989) (lf 68727732019293))) (node (node (node (lf 4765048839) (lf 3260715) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 1812111379) (lf 1179664) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 7449747535) (lf 1080992018976014504)) (node (node (lf 33537050976269) (lf 131954281152576) (lf 33537050976269) (lf 33537050976269)) (lf 68723570860085) (lf 46734814781461) (lf 132507192107241)) (node (lf 99517413499013) (lf 292768064666468384) (lf 105181121517887267174711324) (lf 572022031244836926))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243495) (lf 468418346611146760) (lf 61029808136231)) (node (node (lf 46732801187861) (lf 1867876) (lf 46732801187861) (lf 46732801187861)) (lf 32988906012708) (lf 16040714383) (lf 132507057823949)) (node (node (lf 6375612439) (lf 139652204838996) (lf 6375612439) (lf 6375612439)) (lf 106115557187741) (lf 122610110881943) (lf 1007715)) (node (lf 10847144912193109417990) (lf 106115288670369) (lf 69825498701915) (lf 141304224686305)))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1106053) (lf 1106053)) (lf 468396903785332744) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 1140973575) (lf 3342673) (lf 1140973575) (lf 1140973575)) (lf 35737416622097) (lf 1695949) (lf 62129454243881)) (node (node (lf 3691175943) (lf 109962437656616) (lf 3691175943) (lf 3691175943)) (lf 104465954168982) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 6241869851) (lf 8523800631))) (node (node (node (lf 11074117765) (lf 3195173) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 56629748359175) (lf 141302345490649)) (node (node (lf 2951623176328392572936) (lf 3309933) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132503030849705) (lf 15906513101) (lf 128108608659625)) (node (node (lf 102265051635858) (lf 123157516910646) (lf 102265051635858) (lf 102265051635858)) (lf 8254906427) (lf 8855446076609906966728) (lf 1144045712428351662)) (node (lf 29140078338053) (lf 106115691372719) (lf 53332555767885) (lf 68727664902236))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 1035941177416278150) (lf 59930162274341)) (node (node (lf 5570224147) (lf 123154966773776) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 5302181903) (lf 62129722662957)) (node (node (lf 103914654638235) (lf 117661166649416) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 46734747664404) (lf 141303419363537)) (node (lf 1026919682631049348) (lf 35738289045536) (lf 121510733455517) (lf 140203773386943))) (node (node (node (lf 110512261111943) (lf 3293509) (lf 110512261111943) (lf 110512261111943)) (lf 7449600047) (lf 119311039013063) (lf 4353927054535982366758)) (node (node (lf 99516339626131) (lf 2080894) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 62127843434569) (lf 132507057627309)) (node (node (lf 4228079639) (lf 131955757547606) (lf 4228079639) (lf 4228079639)) (lf 106115557138605) (lf 999917878962077846) (lf 811059)) (node (lf 127005875314855) (lf 9445602264933595480224) (lf 6510338135) (lf 1157564759124345056)))) (node (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 125907571875973) (lf 1144036915530088654)) (node (node (lf 95667176464518) (lf 3244381) (lf 95667176464518) (lf 95667176464518)) (lf 62125695672361) (lf 1679437) (lf 62129454227529)) (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974313) (lf 123709085573265) (lf 13503584176538181550126)) (node (lf 106113677893777) (lf 69823350956079) (lf 4501428942933745877018) (lf 8523849851))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 12027664488512367419398) (lf 8302034753247350751392)) (node (node (lf 6493974569610265067656) (lf 3309935) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 13758931085) (lf 132506789388489)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 5704933395) (lf 62129856716849)) (node (lf 10773348923201055662084) (lf 140200551833775) (lf 53332555702301) (lf 68726725247036))) (node (node (node (lf 11208417415) (lf 3309875) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 57729259987013) (lf 486445941139210276)) (node (node (lf 10403111059) (lf 1376296) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 4058707078566841466894) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 131954818023496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 52232641470487) (lf 9445818464107210014896)) (node (lf 56628003282983) (lf 141300197744829) (lf 139103322218701) (lf 1153061708313116862))) (node (node (node (lf 110512261177481) (lf 3227975) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 119310502109321) (lf 130857454854310)) (node (node (lf 117108525670533) (lf 109961632350236) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 62127843418185) (lf 1135039063399366860)) (node (node (lf 6375858199) (lf 131956428636256) (lf 6375858199) (lf 6375858199)) (lf 139101174472877) (lf 123709622509781) (lf 2072789)) (node (lf 127005875298439) (lf 46734412161093) (lf 69825364451415) (lf 3162371)))) (node (node (node (node (lf 2483200005) (lf 3293461) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 1026932878649892996) (lf 53332555735073)) (node (node (lf 26939175854089) (lf 3162467) (lf 26939175854089) (lf 26939175854089)) (lf 62126769446953) (lf 6241755205) (lf 57731139051561)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 101717040857256) (lf 114912724066449) (lf 140203907735759)) (node (lf 105563922071696) (lf 8523341883) (lf 122060556427418) (lf 8523833403))) (node (node (node (lf 4764803079) (lf 3326247) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 127007486189767) (lf 9445746396616225063072)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 8707854109071898083468) (lf 1080992019110461640)) (node (node (lf 33537319477269) (lf 117660629778496) (lf 33537319477269) (lf 33537319477269)) (lf 35738222026805) (lf 12470404365078758055954) (lf 508967238281003056)) (node (lf 125905692598437) (lf 1581121) (lf 68725718556701) (lf 572024230805094494))) (node (node (node (lf 22541129293831) (lf 3277117) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 44535120437257) (lf 57731273252903)) (node (node (lf 46731190509587) (lf 1638472) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834789) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 4228128795) (lf 123159530176596) (lf 4228128795) (lf 4228128795)) (lf 95507501207548606221221916) (lf 531476438915366934) (lf 9445818463007429755056)) (node (lf 56628540203047) (lf 141300197744801) (lf 139103053652125) (lf 141304359002305))) (node (node (node (lf 900812294115631238) (lf 3195211) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040452263) (lf 8560226109437932765320) (lf 130857387475110)) (node (node (lf 954848892909928580) (lf 125354795368476) (lf 954848892909928580) (lf 954848892909928580)) (lf 531454995955236886) (lf 62128917192777) (lf 1135037413527748780)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 123159866687700) (lf 1745077)) (node (lf 1384489) (lf 46734143692805) (lf 6376054863) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 11953940561512800755716) (lf 123710025162959)) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 745549) (lf 57731273498665)) (node (node (lf 3691175955) (lf 98967321215016) (lf 3691175955) (lf 3691175955)) (lf 105015642742935) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 6509830161) (lf 139653412798566) (lf 6509830161) (lf 6509830161)) (lf 35738356244535) (lf 6376104027) (lf 974903))) (node (node (node (lf 11074084997) (lf 3244321) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 43435608825863) (lf 53332622835744)) (node (node (lf 44532435656713) (lf 3211625) (lf 44532435656713) (lf 44532435656713)) (lf 91882494649641645491191824) (lf 3984911095072614285324) (lf 108807456308923179341512744)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 4094124083) (lf 123709085524113) (lf 1144046262788341966)) (node (lf 29139809902597) (lf 96114251527134608856891438) (lf 68725718605909) (lf 68727732019261))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (lf 3984766962290204639244) (lf 127007486173319) (lf 59930162520101)) (node (node (lf 3422724115) (lf 85771570872336) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 5436465167) (lf 1941613)) (node (node (lf 51129237020685) (lf 138551351017536) (lf 51129237020685) (lf 51129237020685)) (lf 68723570860061) (lf 51132995510293) (lf 132507192107217)) (node (lf 810742502202318980) (lf 35738289143856) (lf 123709890978005) (lf 141304358887647))) (node (node (node (lf 9740205138888510980100) (lf 3178821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154436111) (lf 114912455614661) (lf 4353927054535982596166)) (node (node (lf 46732801122309) (lf 1884262) (lf 46732801122309) (lf 46732801122309)) (lf 32988906012692) (lf 8781650092566125265038) (lf 132507057823917)) (node (node (lf 6375612431) (lf 123159664394326) (lf 6375612431) (lf 6375612431)) (lf 139101174472891) (lf 119311441649815) (lf 1007699)) (node (lf 100617059377319) (lf 7121298999747529801888) (lf 6510338139) (lf 141304224686273)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (lf 468400752277372936) (lf 112713432342661) (lf 140202699579599)) (node (node (lf 3154255887) (lf 3162451) (lf 3154255887) (lf 3154255887)) (lf 62126769446959) (lf 1794253) (lf 7047274569)) (node (node (lf 5838659591) (lf 125355600674856) (lf 5838659591) (lf 5838659591)) (lf 101167352037526) (lf 132505178595529) (lf 13503584177088541540430)) (node (lf 53330676293661) (lf 4362592311) (lf 6376087635) (lf 7986798679))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13221601413) (lf 13221601413)) (lf 163831125229612) (lf 56630687948871) (lf 123709890961569)) (node (node (lf 2951695233922430500872) (lf 3342701) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751783057) (lf 14027432077) (lf 132506789404873)) (node (node (lf 119857237680274) (lf 125356540198966) (lf 119857237680274) (lf 119857237680274)) (lf 8254873627) (lf 8855378520966094717072) (lf 1974385)) (node (lf 55528894341157) (lf 140200686117047) (lf 68725987057749) (lf 68727664902204))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 1035945575865442438) (lf 486445941139456068)) (node (node (lf 3025491222364862709779) (lf 125353990062096) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959857203) (lf 7449862223) (lf 68727060930637)) (node (node (lf 121506840682651) (lf 123158724870216) (lf 121506840682651) (lf 121506840682651)) (lf 35738221912093) (lf 50583239688212) (lf 132507057856721)) (node (lf 1368103) (lf 35738154827808) (lf 139103053766813) (lf 140754603065566))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (lf 7449468943) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 6375563287) (lf 139652339056726) (lf 6375563287) (lf 6375563287)) (lf 106115557138589) (lf 122060287959190) (lf 679987)) (node (lf 127004935774343) (lf 9445602264933327044768) (lf 69825498701903) (lf 1157564759124345024)))) (node (node (node (node (lf 1409359877) (lf 3326223) (lf 1409359877) (lf 1409359877)) (lf 101716705222821) (lf 117111747289221) (lf 1843297)) (node (node (lf 113261375774854) (lf 3277149) (lf 113261375774854) (lf 113261375774854)) (lf 35737416605713) (lf 5436448837) (lf 62129454227497)) (node (node (lf 118209782145159) (lf 139649252048936) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719529) (lf 132505178595473) (lf 140203907735783)) (node (lf 123705863938193) (lf 8523358271) (lf 14967087323) (lf 8389615707))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (lf 12483674284) (lf 12027736546106405347334) (lf 9445746397716005191840)) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 15906611405) (lf 132506789388457)) (node (node (lf 33537051025429) (lf 139650191573046) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 6107619411) (lf 62129722695729)) (node (lf 10773348927599370608644) (lf 864796144299327662) (lf 68725987057693) (lf 1153060608667254972))) (node (node (node (lf 13355901063) (lf 3326259) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 84672462880915) (lf 1474612) (lf 84672462880915) (lf 84672462880915)) (lf 3959840787) (lf 14027448519) (lf 68726792429613)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810925) (lf 47834326425623) (lf 8892402629997261095088)) (node (lf 30239321546759) (lf 106115691389089) (lf 123709890863261) (lf 140203706269886))) (node (node (node (lf 756683911430455428) (lf 3293511) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 128107668906121) (lf 1071984270166769830)) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (lf 279253416822489110) (lf 44535388905489) (lf 1135039063399366828)) (node (node (lf 279240770828025870) (lf 138553498501216) (lf 279240770828025870) (lf 279240770828025870)) (lf 139101174472861) (lf 119311441764553) (lf 2072757)) (node (lf 819750800968704134) (lf 55530505183301) (lf 6376087639) (lf 3187075)))) (node (node (node (node (lf 4630683653) (lf 3326229) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 1026937276964839556) (lf 53332622934096)) (node (node (lf 44531361898505) (lf 3195235) (lf 44531361898505) (lf 44531361898505)) (lf 62125695639569) (lf 7315497029) (lf 7584161865)) (node (node (lf 3959660571) (lf 126455917625396) (lf 3959660571) (lf 3959660571)) (lf 105565532897448) (lf 132506252353741) (lf 140203907735727)) (node (lf 123156108116112) (lf 4228309039) (lf 1810525) (lf 8255135803))) (node (node (node (lf 4764852231) (lf 3162411) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 127008023060679) (lf 6913040483)) (node (node (lf 7674638256168252833928) (lf 3277179) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 1695823) (lf 1080992019110461608)) (node (node (lf 51129505521685) (lf 123158187999296) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026781) (lf 1744981) (lf 4169459615997977296944)) (node (lf 99517145063557) (lf 35738356260913) (lf 68725718491165) (lf 572024230805094462))) (node (node (node (lf 40134925950983) (lf 3326269) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 468418346611163204) (lf 61029808365639)) (node (node (lf 46732801122323) (lf 1736788) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 16040714439) (lf 13429788193594314162220)) (node (node (lf 6375612443) (lf 126458065109076) (lf 6375612443) (lf 6375612443)) (lf 95509714830349899919622172) (lf 531472590289027094) (lf 1007735)) (node (lf 56628540137479) (lf 106115557171361) (lf 9298154428528259072156) (lf 141304358904033))) (node (node (node (lf 900812294115631236) (lf 3244363) (lf 900812294115631236) (lf 900812294115631236)) (lf 12819226767) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 954862087519248530) (lf 126454307012636) (lf 954862087519248530) (lf 954862087519248530)) (lf 531458844581478422) (lf 53331750363153) (lf 1957999)) (node (node (lf 2214830097) (lf 138553766936676) (lf 2214830097) (lf 2214830097)) (lf 7084401006900703232156) (lf 119311374647496) (lf 138553767657652)) (node (lf 26940786663461) (lf 55530236715013) (lf 8523604055) (lf 3260675))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (lf 216195324652584968) (lf 11953940565911115702276) (lf 140202833862871)) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 745551) (lf 7584161895)) (node (node (lf 5838659603) (lf 100066832859176) (lf 5838659603) (lf 5838659603)) (lf 855785096552431766) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 6510092321) (lf 138554572243056) (lf 6510092321) (lf 6510092321)) (lf 4362592315) (lf 6241869907) (lf 8523800679))) (node (node (node (lf 13221568645) (lf 3326241) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 56630687899719) (lf 53332488618016)) (node (node (lf 44533509398537) (lf 3178861) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783081) (lf 14027432133) (lf 132506789404901)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 4094124059) (lf 132505178546321) (lf 1080995317645164718)) (node (lf 55528894308389) (lf 106115691405495) (lf 51133398294557) (lf 68727731888189))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 127008023044231) (lf 55531981545509)) (node (node (lf 5570207763) (lf 109960827043856) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320616) (lf 6375989319) (lf 68727060930661)) (node (node (lf 51131384569877) (lf 139650862661696) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977645) (lf 50583239802948) (lf 132507192107185)) (node (lf 1026919682631073957) (lf 35738289143840) (lf 139103322218715) (lf 141304358887615))) (node (node (node (lf 92918464454791) (lf 3227973) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 128106595147973) (lf 4353927054535982596134)) (node (node (lf 10182836931262867980292) (lf 1966192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 29140413874196) (lf 1712209) (lf 139104396091597)) (node (node (lf 6375858209) (lf 125358687682646) (lf 6375858209) (lf 6375858209)) (lf 103916399665309) (lf 122609976533143) (lf 1007667)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 53332690001999) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (lf 468400752277356552) (lf 125908377215173) (lf 1008928926708973774)) (node (node (lf 3154239495) (lf 3227987) (lf 3154239495) (lf 3154239495)) (lf 35737416605737) (lf 1794255) (lf 7047274537)) (node (node (lf 5838921751) (lf 126455112319016) (lf 5838921751) (lf 5838921751)) (lf 104465886920854) (lf 114912858284177) (lf 13503521126143398363182)) (node (lf 53330676293649) (lf 69823350956087) (lf 8255168603) (lf 7986798647))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 56630151012359) (lf 123709890896033)) (node (node (lf 2951695242168969052172) (lf 3211631) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132504104607919) (lf 14832738501) (lf 132506789404841)) (node (node (lf 119859250954395) (lf 126456051843126) (lf 119859250954395) (lf 119859250954395)) (lf 4501284810151336230938) (lf 5839167571) (lf 62129856946257)) (node (lf 55528894275589) (lf 140200686117039) (lf 53332555767837) (lf 68727664771132))) (node (node (node (lf 11208351879) (lf 3326257) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1646665) (lf 486445941139456036)) (node (node (lf 10134659219) (lf 126453501706256) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 6375989263) (lf 68727060930605)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 990910679573102740) (lf 141303419314353)) (node (lf 30239724216359) (lf 106115691421873) (lf 123709890928845) (lf 140754603065534))) (node (node (node (lf 110510650499205) (lf 3162439) (lf 110510650499205) (lf 110510650499205)) (lf 4058562945784431820814) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680295) (lf 53331750412305) (lf 139104127590573)) (node (node (lf 6375858203) (lf 125359358771296) (lf 6375858203) (lf 6375858203)) (lf 139101174472885) (lf 118761685827734) (lf 549504032302579762)) (node (lf 100617059360903) (lf 9445602263833815416992) (lf 6510338127) (lf 1157564758318907584)))) (node (node (node (node (lf 2483101701) (lf 3178773) (lf 2483101701) (lf 2483101701)) (lf 101716168319113) (lf 1026937276964864197) (lf 53332690051153)) (node (node (lf 1187857) (lf 3342685) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 6241787981) (lf 7047258185)) (node (node (lf 100065692762246) (lf 100067638165556) (lf 100065692762246) (lf 100065692762246)) (lf 106115288703145) (lf 123709085556937) (lf 132507192058063)) (node (lf 123708011454621) (lf 4228341815) (lf 14832853147) (lf 8389615675))) (node (node (node (lf 1543577607) (lf 3227943) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 12027736550504854511622) (lf 9445746397716005126304)) (node (node (lf 7674638247921714299016) (lf 3252619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 14832738445) (lf 128108474212521)) (node (node (lf 51129237069845) (lf 109964048269376) (lf 51129237069845) (lf 51129237069845)) (lf 104466222637210) (lf 5839151123) (lf 62129722499121)) (node (lf 99517413531813) (lf 1144019871287689390) (lf 68725718556749) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 44535120453641) (lf 1892455)) (node (node (lf 1220629) (lf 1490998) (lf 1220629) (lf 1220629)) (lf 11289668611578937106450) (lf 16040730831) (lf 68726792233005)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810909) (lf 531476438915366982) (lf 9445818464107209818288)) (node (lf 56628540153895) (lf 106115691323553) (lf 139103322218653) (lf 141304359002353))) (node (node (node (lf 900799099506311300) (lf 3342663) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819226791) (lf 8560262142083443769540) (lf 127558852591782)) (node (node (lf 117110136283269) (lf 117658213859356) (lf 117110136283269) (lf 117110136283269)) (lf 531458844581576742) (lf 62128917192781) (lf 1080994217999302828)) (node (node (lf 423355958903881742) (lf 139653010145376) (lf 423355958903881742) (lf 423355958903881742)) (lf 103915996946589) (lf 123709622509769) (lf 1876181)) (node (lf 1035923583082487942) (lf 42336097181701) (lf 8523604059) (lf 3195139)))) (node (node (node (node (lf 4630814725) (lf 3244315) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 1630279) (lf 436900847076114464)) (node (node (lf 44533509398543) (lf 3228003) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446929) (lf 5167947789) (lf 7584161833)) (node (node (lf 6107144219) (lf 138550545711156) (lf 6107144219) (lf 6107144219)) (lf 105565532881064) (lf 123709085556881) (lf 132507191861423)) (node (lf 1351717) (lf 69823216672815) (lf 53332555817045) (lf 13946306041455445753914))) (node (node (node (lf 2617434119) (lf 3195179) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 118210990497927) (lf 194620404039779)) (node (node (lf 1204243) (lf 3309947) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 5436465223) (lf 1049465172316979368)) (node (node (lf 33537319477261) (lf 125357211287616) (lf 33537319477261) (lf 33537319477261)) (lf 68723839311931) (lf 51132995625029) (lf 508967238012370992)) (node (lf 125906229469349) (lf 35738356260897) (lf 105180088500219139439820828) (lf 572024230804963390))) (node (node (node (lf 40134925950981) (lf 3244351) (lf 40134925950981) (lf 40134925950981)) (lf 3288719375) (lf 468414498119122952) (lf 61029808365607)) (node (node (lf 29139004465157) (lf 1753174) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 13893165199) (lf 13429788191944442740780)) (node (node (lf 2214780943) (lf 131955623329876) (lf 2214780943) (lf 2214780943)) (lf 95509714816837451367415836) (lf 531476438915268630) (lf 974931)) (node (lf 10846928735012546469894) (lf 106115557105825) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 42333143965709) (lf 3260747) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 954862087049461892) (lf 131951865233436) (lf 954862087049461892) (lf 954862087049461892)) (lf 105015777091751) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 4362346525) (lf 139653278580836) (lf 4362346525) (lf 4362346525)) (lf 9298023808194401697964) (lf 123159866687688) (lf 1040503)) (node (lf 22542605918217) (lf 55531042086981) (lf 8523604047) (lf 3293443))))) (node (node (node (node (node (lf 141838207991812) (lf 3227913) (lf 141838207991812) (lf 141838207991812)) (lf 468400752277372964) (lf 117111747322053) (lf 140202833862863)) (node (node (lf 918828892453732493) (lf 3293521) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688745) (lf 181425459019852) (lf 62129454243913)) (node (node (lf 47832446984211) (lf 105564391079976) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168998) (lf 101553901350691461298487312) (lf 69826438291535)) (node (node (lf 35736342732817) (lf 139654083887216) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 8255152219) (lf 8523800663))) (node (node (node (lf 10000375941) (lf 3178789) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 47833655336967) (lf 123710025212065)) (node (node (lf 44533509529617) (lf 3244397) (lf 44533509529617) (lf 44533509529617)) (lf 97318524493969) (lf 14832771277) (lf 128108608659657)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 8254890043) (lf 132506252353681) (lf 1144046262788145326)) (node (lf 55528088969221) (lf 140200686117051) (lf 68725718605853) (lf 68726792364093))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 963883583378350214) (lf 59930430971973)) (node (node (lf 3422740499) (lf 117657408552976) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 7449731143) (lf 62129722662989)) (node (node (lf 88521223397525) (lf 116561655005256) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 50583239802900) (lf 132507192074449)) (node (lf 1026915284316102788) (lf 292768064666468384) (lf 123709890977949) (lf 141304358756543))) (node (node (node (lf 110510650499207) (lf 3260741) (lf 110510650499207) (lf 110510650499207)) (lf 4228243471) (lf 110514274869385) (lf 4353900032388126785574)) (node (node (lf 10182981046450943836164) (lf 2064508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 32988905898004) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 1812127759) (lf 126458199326806) (lf 1812127759) (lf 1812127759)) (lf 139100906021021) (lf 122060287959238) (lf 811091)) (node (lf 100616656707719) (lf 9445602264933595545760) (lf 69825498701911) (lf 141303419248833)))) (node (node (node (node (lf 9798992004) (lf 3244303) (lf 9798992004) (lf 9798992004)) (lf 97318121824421) (lf 117111478853765) (lf 1144037465621479630)) (node (node (lf 9961593105863934074886) (lf 3178845) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941055115281) (lf 14631420108) (lf 7584161893)) (node (node (lf 47832446984199) (lf 131952670539816) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719541) (lf 132506252353743) (lf 13503584177088541343790)) (node (lf 10625756967207516209168) (lf 4362592303) (lf 8255135771) (lf 7986667575))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 56630687883271) (lf 9445746397716005191888)) (node (node (lf 2951695242168969035784) (lf 3285391) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132503030849681) (lf 15906480325) (lf 128108608430249)) (node (node (lf 119859250946194) (lf 131953610063926) (lf 119859250946194) (lf 119859250946194)) (lf 12819341499) (lf 6107603027) (lf 62129856946225)) (node (lf 10773132750418941878276) (lf 140200551866551) (lf 68725987057741) (lf 563017030879117372))) (node (node (node (lf 13355835527) (lf 3227955) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 44535120453701) (lf 468429893160960036)) (node (node (lf 10403094675) (lf 1277980) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 7449731087) (lf 62129722466349)) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 1761367) (lf 9445818464107210014928)) (node (lf 25841275035655) (lf 106115691421857) (lf 123709890928797) (lf 140754602934462))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 128106595147913) (lf 130857454854342)) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (lf 34638307680279) (lf 53331750395977) (lf 139104127393965)) (node (node (lf 4228046863) (lf 126458870415456) (lf 4228046863) (lf 4228046863)) (lf 106115557073053) (lf 122060220711062) (lf 2072805)) (node (lf 127005875364007) (lf 1613893) (lf 8523620447) (lf 1157563658807279808)))) (node (node (node (node (lf 4630585349) (lf 3227925) (lf 4630585349) (lf 4630585349)) (lf 128105521160329) (lf 954875284611965060) (lf 53332690051105)) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (lf 35737416572945) (lf 7315529805) (lf 7047258153)) (node (node (lf 117657878806662) (lf 109963242962996) (lf 117657878806662) (lf 117657878806662)) (lf 105565532897460) (lf 132505178579145) (lf 132507192058031)) (node (lf 123708011454609) (lf 69823216705591) (lf 14967070875) (lf 8523833435))) (node (node (node (lf 2617319431) (lf 3309863) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 15906480269) (lf 132506789159081)) (node (node (lf 51131384569883) (lf 116561118134336) (lf 51131384569883) (lf 51131384569883)) (lf 1548349) (lf 6107586579) (lf 508967238281003088)) (node (lf 95119098552453) (lf 1144019321196298414) (lf 51132995575837) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3244349) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 57729796874309) (lf 61029942616135)) (node (node (lf 29139004465171) (lf 1572928) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 14027448463) (lf 13429788193594314358860)) (node (node (lf 2214813719) (lf 117661971955796) (lf 2214813719) (lf 2214813719)) (lf 68723570745373) (lf 423386199232135190) (lf 9445818464106941382832)) (node (lf 56627600613383) (lf 141300197744817) (lf 121510330736797) (lf 141304359002337))) (node (node (node (lf 900812293645844612) (lf 3162443) (lf 900812293645844612) (lf 900812293645844612)) (lf 11745419407) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 810733704834072708) (lf 123155772080156) (lf 810733704834072708) (lf 810733704834072708)) (lf 531458844581576726) (lf 53331750395921) (lf 1135039063399170220)) (node (node (lf 423372451980984334) (lf 126459138850916) (lf 423372451980984334) (lf 423372451980984334)) (lf 139100905971869) (lf 123709622493385) (lf 1876149)) (node (lf 1035927981531652230) (lf 55531042054213) (lf 69825364418639) (lf 3227907)))) (node (node (node (node (lf 9463472261) (lf 3293467) (lf 9463472261) (lf 9463472261)) (lf 8560118005452542083208) (lf 47834058006599) (lf 53332622934048)) (node (node (lf 18143082815497) (lf 3309923) (lf 18143082815497) (lf 18143082815497)) (lf 91880723694654925561987088) (lf 7315628109) (lf 62129453998121)) (node (node (lf 6107389979) (lf 139650057355316) (lf 6107389979) (lf 6107389979)) (lf 1531963) (lf 132505178579089) (lf 140203773452495)) (node (lf 29140078370853) (lf 8523341879) (lf 68725987057755) (lf 2072701))) (node (node (node (lf 4764917767) (lf 3244331) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 127007083520135) (lf 1876069)) (node (node (lf 1543675923) (lf 3342715) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 6376005711) (lf 1080992019110232232)) (node (node (lf 51131384602653) (lf 126456722931776) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 51132995624981) (lf 508966138500743216)) (node (lf 125905424130181) (lf 35738221944865) (lf 105181121531399715726917660) (lf 572024230268092478))) (node (node (node (lf 40134926016521) (lf 3277119) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 468418346611163144) (lf 56631493189671)) (node (node (lf 46731190509573) (lf 1835104) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 16040845519) (lf 139104396091621)) (node (node (lf 4228128791) (lf 138552693194836) (lf 4228128791) (lf 4228128791)) (lf 106115557187765) (lf 122610110881991) (lf 974899)) (node (lf 10847144907794660253702) (lf 141300197728433) (lf 53332690034775) (lf 141304358772929))) (node (node (node (lf 9887797121271134789636) (lf 3293515) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452239) (lf 8560262142083443753096) (lf 7047274597)) (node (node (lf 954862087519248516) (lf 138548935098396) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015777091735) (lf 62128917192721) (lf 62129856897103)) (node (node (lf 6509830173) (lf 131956831289446) (lf 6509830173) (lf 6509830173)) (lf 9298010295745849426076) (lf 123159866671304) (lf 974951)) (node (lf 26940786663433) (lf 55531042021381) (lf 123710025195735) (lf 3326211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x262e0be838b0789 0x15524c6c4250aa9 0xba24c7c42b0bca 0x70607781c106ea) (w 0x264607781bb05d1 0xe7c4c9c7910f79 0x14b42ac49958f12 0x92c126814c932f)) (q (w 0x1ea43b185448497 0xe9c1d682329333 0x1d743b187bc9337 0x15743ae8556933b) (w 0x1ddc3bc841a8aaf 0x267e30585668abb 0x2686333876905f1 0x26524d1c4250aad))) (q (q (w 0x9e418649a58bde 0xde411983b10f9a 0xbd24d3c7b306ce 0x6c4115839d039a) (w 0x1fcc3fc8827107e 0x1e2400387f10fee 0x26ae37e87ba9353 0x33e0a380cf0251)) (q (w 0x53c0aa8331025d 0x26b63b282f6828f 0x26be3af876b0ab1 0x4344d8c2c905ed) (w 0x26d629685469367 0x15a24dbc7910f59 0x7da4dcc603086e 0x198a4ddc27505fa)))) (q (q (q (w 0x22e443c49bd8c76 0x2706342873c937f 0x23824e1c7670c9d 0xc4c46b49c58d6a) (w 0x19d24e3c8d511a2 0x272e21d89c983d2 0x23424e6c43b0ce9 0x238c46e88d91396)) (q (w 0x236446886af11aa 0x10ec2b649cb91c6 0x27463c887b8939f 0x1ee24e9c2c905c9) (w 0x275e2aa89d58ec6 0x235a4ecc5e70c45 0x1eea4edc8d1062a 0xe343de49dd8f22))) (q (q (w 0x278633f896c93bf 0x8ca4f1c77d0f75 0x4c4e949e58562 0x98c17a49e7802a) (w 0x101c2a6426784ce 0x27ae1c083c893d3 0x1ef24f6c6df0f65 0x225c43f49ef8efa)) (q (w 0x27c611584871086 0x275a4f9c1e70615 0xf92267c4c9099e 0x10f400749d7857e) (w 0x27de0da82e893eb 0x211611588011089 0x193a4fcc52d0a91 0x129423e49fb8ed2))))) (q (q (q (q (w 0x1b943d949fd88f6 0x1532500c5d913ff 0x280e20385d701d6 0x2816472868f11c1) (w 0xc12307c5970c1d 0xebc1194a0783c6 0x282e36288e09413 0x1eca506c63b0c9d)) (q (w 0x1e5c3de4a0f8d86 0x284e2e8862e9423 0x8aa50ac76b0a91 0x1bf43e048439086) (w 0x1abc0f58220942f 0x286e26d87289433 0xc2a50ec7e70ead 0x48c2cc4a1f83d2))) (q (q (w 0x18ec37e86628247 0x1b9c15a87589443 0x28964ce85589447 0x289e2d983550f59) (w 0x2c2514c5d713d1 0x166c3d64a2b8102 0x1e241c682f4945b 0x28c63b582e2945f)) (q (w 0x26fe24389bf1159 0xfbc22d4a338e1a 0x28de1c983c8946b 0x1fda51cc05f1181) (w 0x1c41f8a3b916a 0x1c51d887a947b 0x16bc30d4a3b890e 0x290616482e0947f)))) (q (q (q (w 0x1932521c8b510f5 0x179c2aa4a458ec2 0xb2417a4a478f0e 0x292e04280b29493) (w 0x8ca526c7891491 0x1ffa1b3c36706f2 0x1d9c32547ff9002 0x81a527c5451003)) (q (w 0x294e3498a51834a 0x293252ac7910f51 0x3842a34a4d871a 0x1a643274a578b5a) (w 0xe941f34a59834a 0x24f41fb893494b7 0x297e3c7855494bb 0x29860bc833707d1))) (q (q (w 0x1d3a52fc52d14bd 0x26ca531c7570492 0x298c37c49b38f1e 0xd241e54a658e9e) (w 0x29a636687aa94cf 0x1512535c4ff0c45 0x1fdc0034a6d87ee 0x9bc1f247f78ff2)) (q (w 0x1dac2a347f984ea 0x9bc1f44a6f85ca 0x12a437c4a7184ea 0x1eb2539c7510eae) (w 0x21144594a758692 0x24ac1fb892294ef 0x29ee24d87a894f3 0x117a53ec2810791)))))) (q (q (q (q (q (w 0x253253fc4f90d3e 0x8aa540c3ff07f2 0x1d941714a3d947a 0x8aa541ca750692) (w 0x1da417a483f907e 0x2a1e1c087d2950b 0x2a262a387630f51 0x121a545c7610c95)) (q (w 0xd7c119487b90f6 0xdd41b28232951b 0x2a3e3b187ac86cb 0x1a4422d4a918a8a) (w 0xa645294a9387ee 0x2a5650a82e494a7 0x151254bc7650f79 0x1fc40034a998b52))) (q (q (w 0x16b42a347f18fe6 0x2a6e2d6861e8fe7 0x155a54ec3ab0f99 0x177430f4a9f8202) (w 0x1e3c1c582fa9543 0xbec3af82f29547 0x1c341c38a7685e7 0xbee3dc87bd04d2)) (q (w 0x156a552c2c905f1 0x1b143d44aa78ed6 0x2aae04180b69553 0xb8c556c7650f59) (w 0x24840f48906955f 0x277e3c489de9563 0x2922559c0e105c5 0x5fc30f4ab58716)))) (q (q (q (w 0x1b341a987aa956f 0xdf6198837c9573 0x2a3255dc7630aa9 0xfbc2a64a8d86d2) (w 0x17ec1c987bc957b 0x2b062dc87ac957f 0x1da43264ac386aa 0x12a43a84ac585ca)) (q (w 0x9dc04944a98eae 0x2b263b38662958f 0xaac5464acb8ab6 0x266a566c3eb07ce) (w 0x2b3e1f383ed056e 0x151a568c6fd0f71 0x4744f84ad38b72 0x148435d411d8236))) (q (q (w 0x2b562ba847708f6 0x2b5e15c874104a9 0x2b661d283a90465 0x2b6e0058009022d) (w 0xf9c1398247058d 0x180c2b34add87d6 0x2b862ff856695bf 0x552571c1110ad9)) (q (w 0x18143e74ae5832a 0x8ca574c3ab15cf 0x1522575c36106de 0x18ec3324aed94ba) (w 0x2b063c88ac095df 0x2bc602980550615 0x18ba579c19d05d1 0x136c3934af58bb6))))) (q (q (q (q (w 0x1c1c38489f095ef 0x2bee3b3866695f3 0xfaa57ec5fb1329 0xea45754aff855a) (w 0x296a580c3eb07da 0xae4156823315d6 0x1d843314a5b9602 0x2c1628a86389607)) (q (w 0x1b4c3d74b078ba2 0x180c31b4b0986ae 0x171c3194b0b8a1e 0xd545604b0d8bfe) (w 0x2c4636287aa961f 0x1942589c41d0cf1 0x19ac1854b158d8a 0x13f4230466b8ada))) (q (q (w 0xfaa58cc05f162f 0xae41194b1b84de 0xf9c1f683a50752 0x2c7e0f78306963b) (w 0x2c8631d84250ccd 0x156a591c6fb0cc5 0xe941194b2595f6 0x2ca63be8992964f)) (q (w 0xeac1834b2b8bf6 0x2cbe2b8856a965b 0x2cc6010802305d1 0x2bca599c6fb0cdd) (w 0x1f7c5744b3581aa 0x109457d855495d3 0x2cde2dc89b495f7 0x2ce6350868d129d)))) (q (q (q (w 0x156a50bc77d142d 0x12433a4b3b884a 0x2cfe3c08996967b 0x27425a0c5dd1651) (w 0x19e435f4b438dfa 0x2d162fd8b3e8d7f 0x2d1e35885210ead 0x19d23ffc7ff000d)) (q (w 0x17c2304b498d4a 0xcdc1c083e69697 0x2d3e1568a8c969b 0xc1a5a8c4fd0e7d) (w 0x25e258dc3a91636 0xc2a5a9c69d0d2e 0xea45464b5583e2 0x19a25abc3ed07d6))) (q (q (w 0x1e1c55f4b59884a 0x28261d88a0896b7 0x15525aec279060d 0x10fc23e4b5f883a) (w 0x2d8e1c08b2896c3 0xc125b2c6050ad5 0x1ce25b3c1cb0702 0xcdc5794b698dfa)) (q (w 0x2dae37d87d295e7 0x2afa5b6c63b0ccd 0x2c8255fc7870f22 0xa6c4724b218f16) (w 0xeac1844b6f9182 0x1484355847c96e3 0x11c02680b096e7 0x3400480f896eb))))))) (q (q (q (q (q (q (w 0x2dde27e88c081f3 0x2de61b883630465 0x2b4a599c41d1665 0x8c41bf4b7b81c2) (w 0x9cc3e6437f845a 0x10fc5b94b7d96f2 0x24c41a788ec96e7 0x2e061c087ce96ff)) (q (w 0x21925c1c76505ee 0x100c521c4871486 0x2e1e36286cb170b 0x2e26350869d12a1) (w 0x2d3e5ab8b4f1639 0x2d5e1b482b907d9 0x2e2e4a983f712f5 0x71e014824d038d))) (q (q (w 0x26e2563c04d158d 0xc3c5b849b98aea 0x28660348a1896e3 0x2632590c6811641) (w 0x1e144d54b8d8f16 0x263e3c5898e9357 0x133a551c10d1545 0x1e243de44cf8bee)) (q (w 0x2e462d98ab6971f 0x2e0a1efc3df16f9 0x1e2c59d4b7d8eb6 0x1ff63fe80069677) (w 0x1a3fac7f5000d 0x20ec11540078ff6 0x20ee41e822a8ff7 0xb52115c8410455)))) (q (q (q (w 0x214416a483d909e 0xb5642982d49083 0x121a427c877090d 0x21f4243485190f2) (w 0x21de43f848690a7 0x14e2243c881090d 0x222c29c4879911a 0x21f644e863c8a73)) (q (w 0x18f243fc8a10c79 0x227c31e48819136 0x18f644c863c9117 0x1e72446c8bb0f39) (w 0x22f43ce4899917e 0x20c645b88308f3b 0x1fea436c8b710d9 0x22dc42747fb916e))) (q (q (w 0x14e645b8538909f 0x20a231ec8b70c79 0x22e43fa48299172 0x20ee45c883a8feb) (w 0x2202428c8b910a1 0x22d440348819172 0x205e45a8816900f 0x20d2415c8b51055)) (q (w 0x22d44324835916a 0x21c645a887090cb 0x21e241ec8b51079 0x22d443e4879916a) (w 0x219e457886690fb 0x8aa003c8af000d 0x22bc429422b915e 0x204644b881090a7))))) (q (q (q (q (w 0x207a40cc8971031 0x225c434481f912e 0x21ce44b887290d3 0x1ff2443c897110d) (w 0x225c43b47fd912e 0x204e430881290ef 0x2082417c861105d 0x218441c482190c2)) (q (w 0x202643088089073 0x216a40dc8611035 0x2184406485b90c2 0x20964308824901b) (w 0xb52426c8611099 0x1e1c26742d590c2 0x218634f8b18899f 0xb921efc3cd07bd))) (q (q (w 0x69456248978ed2 0x22761c589b29137 0xb8244fc1a50ca1 0x123a450c1a513f6) (w 0x103c00748af8c0e 0xd1c1a488fe916b 0x1a8434b894c916f 0xb341658a3c9173)) (q (w 0xb9c17181a31177 0x1484208847e917b 0xd1c1e548bf8d62 0x2b1608682f693f7) (w 0x146c3a74b198716 0x18044574b838dc2 0x87c12281c89727 0x28660f586af1432)))) (q (q (q (w 0xb8a5cac39f1365 0x28241844b978592 0x2e6e1c983c49733 0x9f41d94b9d868e) (w 0x1fda5cfc7cb0f9e 0x15642ab8535084e 0x1f427984a29743 0x13ce36885bb07e6)) (q (w 0x2e8e2fc85f310ed 0x25f25d2c29d0791 0x25325d3c9550d2a 0x248a5d4c68f0d36) (w 0x26125d5c92b0d2a 0x25fa5d6c97b0d1e 0x18ba5d7c67f0d1e 0x1a544a94bb18a1e))) (q (q (w 0xd3c4c54bb392f6 0x2d4634d8b50976b 0x2ede38981e90ce1 0x6941704bb98d66) (w 0xf7c1d683ea9777 0xadc59343df96f2 0x2c9e1f683e70556 0xaac5dec3a907d5)) (q (w 0xf9a5dfcb2716f2 0x1d945dd43df87be 0x218c2004bc19622 0xba40e381549787) (w 0x19343b087a8838f 0x14c42978a3a978b 0x2f2627c8460978f 0x193a5e5c4f50c49)))))) (q (q (q (q (q (w 0x3543b382e9033a 0xb8a5e6c54b0a8a 0x75c51e4bcf942a 0xaac1194bd183a2) (w 0x17845084bd3856e 0x13ac27a848697ab 0x2f66074800e97af 0x187a5edc1d515dd)) (q (w 0x16862d08bdd8bc6 0x1b725efc2990795 0x152a5f0c8771152 0x14bc2a34be38936) (w 0x2f9e16882f697cb 0x2f725f4c6410ed9 0x2fb65eb8beb8b3a 0x187a5f7c59d0a89))) (q (q (w 0x81a5f8c59d0bc2 0x166c5074bf383c2 0x2fde3b582f697eb 0x21625fcc77f0cc5) (w 0xd761ae8bfb8456 0xf225fec5a91795 0xd2c1e54bff8716 0x300e0ea86669803)) (q (w 0x30161cf85ef0f81 0x1892603c437133d 0x1d9417a4c0989d6 0x30360e982f89817) (w 0x303e040806d0175 0xc22608c7d90f9d 0xe643de4c13861e 0x305e3cc85ef182b)))) (q (q (q (w 0x3066478843b11f5 0x192a60dc6fd0e6d 0x16ac3124c1d8d8a 0x30863c88b10983f) (w 0x308e3fd885506b1 0x309636285ab1789 0x188a5f6cbed0c49 0x30a65eb8c278bda)) (q (w 0x1066258802b0831 0xf22615c2cf0ed9 0x1e543d64c2d871e 0x1eea618c343185f) (w 0x1f02619c25b04be 0x1b6a61ac25b04be 0x30ca61bc84f114a 0x302e12d82591816))) (q (q (w 0xa8c61cc7fb108d 0x30f600d86509877 0x141461fc84f1105 0x310e21d85669883) (w 0x21aa622c23b0db5 0x311e00d84010ffe 0x1f2a624c5730ad5 0x1f543e74c4b8faa)) (q (w 0x313e1d587ce989b 0x4440074c518fba 0xbca62ac11318a7 0x1db262bc25b04b2) (w 0x96c17a4c598646 0x317631d876c98b7 0x293a62fc2390f61 0x30ba630c6d107fa))))) (q (q (q (q (w 0x2a2c3d44c63867a 0x199a632c6d10926 0x9645774c67807e 0x1c4c4c04c6984be) (w 0x31b631d864c98d7 0x151c2a583fd178d 0x31c6265866298df 0xf46334c73898a)) (q (w 0x31d624b8c4498cf 0x273263bc38105e9 0x261c4aa89830d56 0x31ee389875698f3) (w 0x5da63ec63b0c95 0x69c61e4c7f8242 0x126424f8650987b 0x161406285389903))) (q (q (w 0x211445545398a7e 0x27ba641cc450b0b 0x2502642c3870f32 0x261a4a0c7d50fb2) (w 0x25064a089450fc6 0x26144a187dd1311 0x127c32549419282 0x322638987d0990f)) (q (w 0x1aac645c43b0cdd 0x319a647c713191b 0x324e3bf8c918c76 0x19425b6c77f16d9) (w 0x13043dc4c958da6 0x1eaa64bc5eb0c46 0xf1264cc6d30472 0x190c3b64c9b870e)))) (q (q (q (w 0x2a2c3d546438f42 0x327e273845e993b 0x1942261c4c30c45 0xe141e24ca18f4e) (w 0x97463f4ca3867a 0x96c12e817298ff 0x1b4c5228c98994b 0x329e0f7830c9933)) (q (w 0x317a654c0190411 0x1c4c3f74c5f8476 0x273a655c7cf0fa6 0x1dfc5774cad8ae6) (w 0x32c62f78b28995f 0xfa207ac0f5001d 0xe043de4cb38fba 0x32de0808568996b))) (q (q (w 0x32e618680550add 0x187a65dc5dd0ad1 0x125c5274cbd82e2 0x107465d4cbf8926) (w 0xf2a660c1011977 0x1e643dd4cc3869e 0x331e38c87ca998b 0x332624984971331)) (q (w 0x332e43b88a90db1 0x952666c8b30e19 0x21ea667c0830dce 0x1b0c3ac4cd190e2) (w 0x33562d5861e99a7 0x19c266bc7930f59 0x326a66cc6ab0e26 0xa344214c9b867a)))))))) (q (q (q (q (q (q (q (w 0x7bc3384cdb8506 0x1e0c5ed4cdd8e2e 0x338604980b499bf 0x1ef43df87850e19) (w 0x339621d856e99c7 0x552673c57f0ad5 0x44c2b64ce9895a 0x28243e74ceb887a)) (q (w 0xe1c3cc8ce299db 0x338e42889f1115a 0x1512677c1330b21 0x1d6c3df4cf18a5e) (w 0x266c3e747bf8f82 0x1f32679c7dd0f83 0x33d63ee82b91336 0x1ea267bc8b10e19))) (q (q (w 0x131c3334cf98da2 0x1e3431d868317b6 0x1c4c2544bdb83aa 0x1c4c67a8cfb8d56) (w 0x15cc6214cfd8fba 0x340621d847c99ff 0x21da681c5b30c3d 0x2fba682c5eb0bc2)) (q (w 0x1e243dd4bef8a5e 0x342637d87be9a0f 0x1cfa601c78d1805 0x13dc3124d0b8d8a) (w 0xae415682329a1b 0x344627d86229a1f 0x404689c41d0add 0x345e2d589309a2b)))) (q (q (q (w 0x2f365e683371521 0x34662d586c5149d 0x2da68dc437091d 0x124c3254d1d855e) (w 0x3486205847e9a3f 0xf2a691c7930f51 0x3b407a4d25869a 0x11f4012847481db)) (q (w 0x349e20d847481eb 0x1f3c3e5827d0e49 0x34ae02284769a53 0x34b62b4810105e5) (w 0x1b4205851908ed 0x10f408985689a5f 0x299638c8a649a63 0x1f32699c08502a9))) (q (q (w 0x13143114d358e36 0x20bc0d74d3788b6 0x34de2738d369a73 0xf22616c2891859) (w 0x10846384d3b98d2 0xfcc368864a98e3 0x34fe31d8c709a7b 0x188a6a0c4e7184d)) (q (w 0x1042184c7398e6 0x100c43488a89a87 0x90400d8d458db2 0xff44cc4d478a8e) (w 0x76417a4d498da2 0xbe26a5c78d0712 0x12f43314d4d83b6 0x31ce6398d4f8982))))) (q (q (q (q (w 0x1c3a6a8c41d08b5 0xe3c69d4d53915a 0x35560f183069a77 0x6ba6abc6090acd) (w 0x1ab45db4d59847e 0x1f4c37d8664976f 0x356e3bf87ad0ec2 0x123a6aec3490f55)) (q (w 0x35862e68d5f8b86 0x14c26c8565088d 0x359608083049ac7 0x2d0a6b3c5090c6d) (w 0x13642254b438f0a 0x35ae2fd89969ad3 0x2ef21efc3ab07bd 0x2c741b18b791a1e))) (q (q (w 0x2f361fb8bcc9adb 0xfdc6b7c6c51939 0x35ce3898cf49ae3 0x2cf26bac3f708b9) (w 0x1b843ac4b3d808e 0x35e61a48d6e9aef 0x35ee485868f121d 0x7d21efc7d907bd)) (q (w 0x35f602a82790cda 0x35b26bfc7d90f99 0x13e43114d6d8fc6 0x1bfc21086629b03) (w 0xe4c2f78a169b07 0x361e2ee8a9a9b0b 0x2d5c6c4c99b07cd 0x2a860bc8aa09b17)))) (q (q (q (w 0x2cfa6c6c5e9167d 0x1a2c4864d8f821a 0x109422d4d919212 0x36560808b3e9b27) (w 0x365e3f888630805 0x1ef26ccc68516d1 0x17bc6c04d9b8f32 0x367e2f4861a9b3b)) (q (w 0x243a6d0c36f07c5 0x13e430d490f8d36 0x36962f486229b47 0x1a545e64da7830a) (w 0x139c40d8486979b 0x36ae3c389929b53 0x7d25aec27d16b9 0x1c0c3dc4dad80a2))) (q (q (w 0x36c611f8c369b5f 0x107c267c4cf09a1 0x1e145684db38e06 0x6bc415887a95a3) (w 0x36de1fb864e9b6b 0xc146dcc26f03e9 0x36f629087589b77 0x152a5dfc197177d)) (q (w 0x19f43264dbf87ee 0x3bc5ec4dc18c76 0xd3462f83ca97b3 0x278e3c889e29b87) (w 0x37162ba85210c6d 0x371e2c1858b0a8d 0x3726164878305ed 0x1db26e5c3491781)))))) (q (q (q (q (q (w 0x60c5354dcd8592 0x16cc2f48ab694d7 0x14842ba862e9b9f 0x3c4207854c9ba3) (w 0x375629386349ba7 0x10e43374dd78fc2 0x1f2a6edc71f1bb3 0xc9c6154ddd8e26)) (q (w 0x37861a4898a9bbf 0x378e30185090c61 0xa5c6f2c181146d 0x37a630387d09bcf) (w 0xd1c1714deb8e32 0xb246f7c0e11bdb 0x37ce1b987b29be3 0x349a6fac71f0cf1))) (q (q (w 0x15d43728d2781ea 0x187a6fbcdbd0a42 0xa5c1e44df9830a 0x37f619987ce9bf7) (w 0x18d26ffc79113bd 0x14c2b54e01832a 0x6141e44e038ace 0x1d5a703c38b1c0b)) (q (w 0x1e0c4d64e098582 0x60414e8bfe935b 0x382e28a863097ff 0x2c62706c6fd13c5) (w 0x9c43aa4b198f06 0x1bde12986f69c1f 0x1662708c5ff0b31 0x10ec33b4e138c02)))) (q (q (q (w 0x29a61a68a689c2b 0x385e164838d05ed 0x386614e84fd0e79 0xb8270dc2990e79) (w 0x21405d4e1d8692 0x388628587569c3f 0x1d5a711c19d0ca5 0x11242b34e258e32)) (q (w 0x38a60f5821e9c4f 0xf12715c5ab0a89 0xe041864e2d830a 0x38c6290847e9c5f) (w 0x87a719c5e90aa9 0x1f844f64e3583d2 0x38e6132870e9c6f 0x2e7265accb50609))) (q (q (w 0x1e042aa4e3b82fa 0x38fe3038cc69c7b 0x70a720c83503c1 0x221c41b41c3849a) (w 0xd241e2424d8a0e 0x3d4257841a9c87 0x143c5324e4588ea 0xbe2532c7db0912)) (q (w 0x2140a74e47935e 0x2fc51e4e498ba6 0xbd46a582f90706 0x279615289e49c97) (w 0x112a726c52d0ab5 0x11d423f84db0092 0x127c2c184869c9f 0x19de38986769ca3))))) (q (q (q (q (w 0x394e1cb839d13e1 0x198c333826503b9 0x360e3438d829cab 0x395e1b987e30f65) (w 0x396606d80e30ffd 0x384272dc5ab1521 0x14542474e118b8a 0x1a6c4bf4e5d8a12)) (q (w 0x28243e64e5f8d16 0x1e3c4d782f69cc3 0x643ff8e50935f 0xb843d682e30f56) (w 0xa400f82189cc7 0xb401082189ccb 0x22ee45d82e2805b 0x1eb2513c791144d))) (q (q (w 0x60c3114e6786a6 0x1aa44e44e6989f6 0x43c60681b09cd7 0x210c41f87fd1056) (w 0x39be11f87b09cdb 0x39c613f84e10e49 0x39be1a98e6f05c1 0x43c17c80410ab5)) (q (w 0x39d625e84329ce7 0x27ca73bc8770f39 0x5f41e249f38226 0x340a73dc34f1cf3) (w 0x1b145e24e7d8316 0x79c06881169cff 0x1562740c307066a 0x16b455b4e838bba)))) (q (q (q (w 0x2ade2f78ab69d0b 0x27542ac4e878b5a 0xe7c4d68b8e93ab 0x3a2638987cc971f) (w 0x116a745c80900c5 0x6d410d4e8d8936 0x1bec2ee87d09d1f 0x1e442f387b89d23)) (q (w 0x3a5636c87aa9d27 0x29ca74bc7db1911 0x186a74cc7dd0e26 0x266c57f4e9b889e) (w 0x2bfe6c58b57151a 0x272433884db088d 0x362e38c8e2096af 0x283a710c1b70445))) (q (q (w 0x94c37a4e9d866e 0x219c42c4e9f896e 0x2af242cc35b0806 0x1c6c5bc4abd81aa) (w 0x3a8e3cb876c9d43 0x35fa752c4e50c45 0x1e0c55a4ea78756 0x2db633f8b6c9d53)) (q (w 0xbe25fac33717e9 0x1e0c5244eab8f06 0x1b9c3898e609d5b 0x3ac637387b29d5f) (w 0x3ace372851b0eb1 0x280275ac5270c6d 0x1dd420c4eb786e6 0x1bda20cc1550a9a))))))) (q (q (q (q (q (q (w 0x1cd463a46f7896e 0x3ae63ea8e8898eb 0x32ba75bc7e31d6d 0x19fc6494caf8cfe) (w 0x378e2ba8de29927 0x3012724c1931c91 0x19f45104c058f12 0x288633f8c6c8cfb)) (q (w 0x30b26a4c5b51a91 0xc3c5a74c2d8302 0x28660048a18969f 0x302a67cc49519f1) (w 0x1f7457f4c0b8f12 0x2efe3f28bbe95ff 0x3072565c78b1595 0x1e047264c1d8d1e))) (q (q (w 0x39ce3c78e729c9b 0x349264cc2371931 0x17dc6d94d25852a 0x391e3c78e469b67) (w 0x37da4eac78713a9 0x2403d4df78fc2 0x2c07f407980f2 0x1a0c66f407b81f6)) (q (w 0x3fe3c2867c81f7 0x286233ec7871d25 0x16d46304a1980d2 0x32fe24a8cbe98c3) (w 0x3322632c49518c9 0x13a46d94cc98b6a 0x1a3434b897699bf 0x3a4e066856c9b67)))) (q (q (q (w 0x121a75dc1a513a5 0x193a75ec59d0b52 0x364275fc63b034a 0x28e446c4d919672) (w 0x3b0633f8ebe9473 0x22845368bf5113d 0x3a7c0aa4bf58d2a 0x28f2761c7b31d3f)) (q (w 0x96c19080bf18ce 0xbe410382e505c2 0x7543c682c91492 0x81c11c82e09d8b) (w 0x3b160ea82c91d8a 0xb92763cc69040d 0x8241648ec50026 0x69431d81d50d06))) (q (q (w 0x1ffc43f876c9d8b 0x109c212810705de 0x1e242aa85591b56 0x3b260d682e485df) (w 0x3752765c7d70f95 0x75417c4dd58fb6 0x3b3e25787b29d9b 0x18cc31a85210af5)) (q (w 0xc8419182f49da3 0x2a1654286649da7 0x198a76ac25f04b6 0x3b6631d8ed7884a) (w 0x3b6e2e285d1091d 0x3b7629085770c5d 0x151a76fc7d91be5 0x65431c4ee18ece))))) (q (q (q (q (w 0x1f9c29085770b9e 0x47c0b7832c9dc7 0x1b1c325411f8f36 0x3b9e3b383f31dcb) (w 0x3ba624385a30a89 0xbe2775c7ff1b2e 0x1512776c10705a2 0x1c42777c5b514f6)) (q (w 0x20540724ef184ca 0x12fc22f4ef38fe2 0x6ca52fc41f14be 0x17a44b54ef5846e) (w 0x17a46c04ef78bde 0x25e434a89509df3 0x1c843394ba99752 0x1e043c189269df7))) (q (q (w 0x3bfe3628dc09dfb 0x2892780cef70c3d 0x289608685fb073e 0x230a781ca451621) (w 0x1b6a461c17f0306 0x1d9c327864b047e 0x3c1e2d5861a9e0b 0x3c26083810f1de5)) (q (w 0x18d2785c6050add 0x1cf2786c51b0ba6 0x36ba787c25904ca 0x18d26d7c7630eba) (w 0x2f82788c5090c0e 0x2f8639b873d0476 0x193424d86c913e1 0x10ec5704f138c9e)))) (q (q (q (w 0x1e5c2f887b89e2b 0x3c6643a84329e2f 0x3c6e2f885f713e1 0x147478ec511091d) (w 0x188c24a861e9e3f 0x3c8e27389f09e43 0x77a3afc75f152d 0x24b254bc7fd106e)) (q (w 0x224a792c92b0cfe 0xe4c7164f2790a6 0x3cae3538c8a9e53 0x3104796c29313e1) (w 0x3cc604781769e5f 0x19c2799c4f91291 0x121a79ac1e90d52 0x126c36d4f379cb2))) (q (q (w 0x69431d8ebf0c9a 0x93c12287529e73 0x3cf63f888029e77 0x6c479fc7fd1059) (w 0x210c40e8c7e9e83 0x77263fc7fd0fee 0x1efa0eec83f106a 0x13e439e4f438bee)) (q (w 0x31bc2c38e769e8b 0x179c3df4c6f8eda 0x36da446c76d111a 0x12f451d4e778c76) (w 0x3d262e5848e9e8f 0x6441f44f4b8bb2 0xbe43b486649e9b 0xeac4d988d49e9f)))))) (q (q (q (q (q (w 0xe745244f518702 0x4442b54f5383b2 0x3d5e36f87589eab 0xb92767c4ad1d9d) (w 0x3a846bf4f59834a 0x884011821a9d43 0x23945bb88d89eb7 0x1df43bf898296ef)) (q (w 0x94c12881549ebb 0x213c44785bc9ebf 0xb8c00c8f409ec3 0x1c4c2954f4185c2) (w 0xfa27b1c4d30892 0x1cda7b2c2510492 0x3d9e38187b9097e 0x1a542a482df0ca1))) (q (q (w 0x107c2aa4f6987ee 0x21fa7b5c77d0bee 0x3db621284271cb2 0x19d27b7c1ab05c1) (w 0x3bca7b8c1eb088a 0x177c43d4f73817e 0x97c3864f758bca 0x16e40708aae9eef)) (q (w 0x3dee50487d29ef3 0x37e27bec3f11475 0x8423b4f7f8b56 0x2c4a7c0c40f0a9a) (w 0x72c3384b138396 0x3e162d585469f07 0x8327c3c6a50ce1 0x1543374f89834a)))) (q (q (q (w 0x21c42194f8b8ce2 0x197417a4f8d90f6 0x3e3e0ea82f48cbb 0x3e3a7c8c1d50415) (w 0x3e4e3bf8f8f8592 0x2be27cac1830c49 0x1eec4c98f978bea 0x3e6e36689f09f33)) (q (w 0x36b61838dad0611 0x28927cec1970c71 0x1ffc78c4a258f02 0xc3420e8a9e9e33) (w 0x3e7e29a876c953f 0x15627d0c5dd1329 0xe4c1e14fa3820e 0x3e9e08685569f4b))) (q (q (w 0xbca7d4c75f05e9 0x6146c04fab82c2 0x3dbe1a28f6e9f5b 0x152a7d7c59b0a89) (w 0x4143ff4fb185be 0x9043264fb3890e 0xd144224fb5847a 0x9c0a84fb78672)) (q (w 0xb345e84fb982a6 0x380c7134fbb8596 0x17741c98b289f7b 0x3f063ff88749f7f) (w 0xd344f84fc38862 0xfdc75f4fc5867a 0x3f260d1820c9f8f 0x18a7e5c7db0e9d))))) (q (q (q (q (w 0x43c5924f3d9e7a 0x20ac41f4b25885e 0x1ea27e7c1af1f9b 0x3ea27e8c7930b46) (w 0x2f441034fd38bba 0x35961c08d649fab 0x7d27ebc1810795 0x27c2108c0470422)) (q (w 0x6946e04fd98e02 0x1e443d54fdb8d8a 0x3f7e3fe88369fbb 0x186a7f0c59f15f1) (w 0x27c27f1c4f90bce 0x11227f2c6c90d8e 0x16ac5e6404f809e 0x193c6ac864a9fcf))) (q (q (w 0x3fa616582e09ab3 0x3fae2f587070f71 0xfdc7f6c5a319e1 0x3fc633082089fdf) (w 0x141a7f9ccdb0795 0xffc3274c3f987e 0x10bc5b64ff5834e 0xe1c6624ff783ae)) (q (w 0x3fee19089e29ff3 0x18c27fec5b50f51 0x74c3fb4fff8a46 0xa641e15001907e) (w 0x1e4c2c187a8a007 0x1e541a087aaa00b 0x402632482e0a00f 0xc22805c705107d)))) (q (q (q (w 0x8e44f8500d8622 0x404600987f6a01f 0x3072809ca1f0891 0xf0a80ac63b07ee) (w 0x40661a69017852a 0x406e39e823b0e6d 0x189280ec2cb0659 0x20ec419501f8b52)) (q (w 0x408e24a873ea043 0x1b2c3d484950e6d 0x12fc262845aa04b 0x408681081dea04f) (w 0x40a61c883871085 0x40ae37e8b031355 0x121a816c52d1ddd 0x17546f9502f898e))) (q (q (w 0x119c3294df38fca 0x5841e2446788de 0x1d52819c1712063 0x6041e250358a4e) (w 0x40e611b82e0a06f 0x199281dc3f71141 0x1bf4568903d8ec2 0x410626089f0a07f)) (q (w 0x3432821c59f13e1 0x4346c64d0d8b5e 0x411608787f69b1b 0x2c92823c10d1c8d) (w 0x9a43324b2583b6 0x7ec170504984c2 0xb241e1904b9492 0xfdc44b8a58a09b))))))))) (q (q (q (q (q (q (q (q (w 0x13b44f84897834a 0x90439f504f985a 0x270e1fb89c2a0a3 0x295a829c18d1bf5) (w 0x15ba82acdef0ed6 0x38c3fb5013a026 0x4166263873ca0af 0x10cc01c80410415)) (q (w 0x417625e9058a0b7 0x417e26584bf0e79 0x2ca43df870506b9 0x41861e188e9190a) (w 0x278c19e87051e35 0x213c44788e90b7e 0x12648308dc720be 0xf0c29685470a92))) (q (q (w 0xd2c81450618532 0xfc7b9434b8796 0x1e0459f855520c7 0x1b2478d50658a5a) (w 0x1edc39e8739197e 0x3932833c3870722 0x21c4072905b017e 0x41a6243887b1036)) (q (w 0x1fd2835c1a70419 0xfc82d886f020a 0xffc59f855520ba 0x41763c0852d0a92) (w 0x23a4833901920c1 0x417c427888f0b7e 0x371c2a484990532 0x1c42830c52d0a8e)))) (q (q (q (w 0x140c83087b5185a 0x16fc36287390e7e 0x21dc441888f1162 0x41746e3905f109e) (w 0x15242a384990532 0x74106505d8a5a 0x416c73a9058a0c3 0x155401f87ff10ea)) (q (w 0x41662968781167e 0x419e1e481390785 0x3d0a836c7d70f9d 0x100c5c288692052) (w 0xff464385449e87 0x2db4263870e990f 0x311451081fb15de 0x311663488ab1166))) (q (q (w 0x3ba643584031dd1 0x2742837c5870ed9 0x41c62fb8555098e 0x16fa839c2d30ed9) (w 0x15e2429c8531126 0x11ee23d84790a42 0x155283ac4850b7d 0x168c66b50779cea)) (q (w 0x12f42ce887aa0f3 0x188c2aa8f210c3e 0x189283dc52d0f02 0x10ca83ecebd197e) (w 0x41fe43a84871fde 0x782840c6d30f55 0x420e104820d04b2 0x822842c4c5109d))))) (q (q (q (q (w 0x3b4476150878082 0x42260ca87e50baa 0x3d5a845c7811e2d 0x24aa7abc6b10fc2) (w 0x1e5474a508d8ede 0x213c4f8908f914a 0x1e543d550918b46 0x82c11281e0a127)) (q (w 0x42568418ef50366 0x121c84bc8392105 0x426e14083e8a133 0xe141e2832502e5) (w 0x42761418cdb011e 0x42523cec79d0ed9 0x1fd43fe8833105a 0x3e4477a8208a13f))) (q (q (w 0x1ff478c882d03aa 0x82477a820a905b 0x5c2298d969deb 0x336c1a583c8a143) (w 0xd1c173434b990a 0x2fec1ad50a3834a 0x274426389f097f7 0x21063fe8840a14b)) (q (w 0x121a844c3732111 0x17c42fb8791205a 0x20cc3319082a14f 0x9644f8883b0996) (w 0xb9a854c209041a 0x40ba855c3450356 0x40a44f787bf0b0e 0x1aac23d502f8ffa)))) (q (q (q (w 0x2ca413490a488f7 0x2d6c46b50a593a2 0x1dcc47350ad8b0e 0x42c61a69080a15f) (w 0x32148578791214a 0x1e042aa88d311ae 0x14b42a385490932 0x31c62e8432a167)) (q (w 0x121c43d87ff10e2 0xfc4e88791098e 0x151c85690b2a16b 0x42bc46950ad8a5a) (w 0x235285bc5a32167 0xfc7d950b99b1e 0x42f6389866ea177 0x236482e88e50d56))) (q (q (w 0x238c296854907ee 0x239c59b90bb0856 0x234c46b88e90ee6 0x155420e8499167e) (w 0x42b485b83ff0f02 0x417629685470a92 0x42b6355852108e9 0x210a0e3c375038d)) (q (w 0x2dc485c50b7859e 0x42d446990b991d2 0x40482e90b30b46 0x12643c08555167e) (w 0x15241fb83ff0a8e 0x196c3b6505d8a5a 0x12142c38f170866 0x42540c380629e2f)))))) (q (q (q (q (q (w 0x2e142df842b0696 0x20bc40488911e2e 0x21a4432883110da 0x100c063886310d6) (w 0x155401f84991b2e 0x161c5ad434b8f02 0x209c41a90949063 0x1094418884f10f6)) (q (w 0x12641a5841f08a6 0xd2e3c08555007e 0x365c2c38a5f10f5 0x41c4ef87f72142) (w 0x155401f84990696 0xd2e59f852d0f02 0x20c636f86b10eb1 0x230447285231ead))) (q (q (w 0x83414082970532 0xfe400b801d11b2 0x238446f88e70696 0x81c33081e08697) (w 0x1eac243823f1072 0x894146834d098e 0x42944e88dff0f22 0x1264642834b0b46)) (q (w 0x14b43c08555007e 0x4146cb434b967e 0x41c84a486d807e 0x121c41788390ffe) (w 0x21b420f8453084a 0x1804247486d807e 0x3c446ea86e11123 0x64c3ed86b10eb2)))) (q (q (q (w 0xa6446088e50a46 0x23641068281052e 0x21b41fc8017003a 0x42cc59b85a3119e) (w 0x155459f834b11d2 0x152424c859b0f02 0x238446f852d0a8e 0x109417790948697)) (q (w 0x20bc3c88b8508a6 0x3e32177c4871072 0xfe400b801d1fe2 0x168c4e884c705de) (w 0xfc24c877311ce 0x2cfc29687810aaa 0xd2c46b90b911a6 0x152459f810111a6))) (q (q (w 0x19ca177c52d0a8e 0x1dbc48c434b9a12 0x425c43f486d923a 0x424a48cc2090cbe) (w 0x107c51d4a5f867a 0xa6c2814d0987f2 0xa4436e87369e23 0x3d5e08287f09e2f)) (q (w 0xbba7f8c6a70ce9 0x1ffc81742efa0ba 0x41762d590b2a05f 0x425621581d113e1) (w 0x369a720ce41107d 0xc9c3b65097897a 0x42e63bb88e0a16b 0x5c83050bb91a6))))) (q (q (q (q (w 0xa5c14c8504a0c3 0x5c00e8da7041a 0x12644278b851106 0x3fc44bf50bf8b3a) (w 0xbba7f8c97912a2 0xbbe296854720ba 0x430681f8b67142d 0xc22861c1f10ce9)) (q (w 0x16dc51d50c595b2 0x1cf2863c0df0b4a 0x32a278bc4c71e2e 0x641064ca98026) (w 0x3d7c3aa50c98026 0x1f6c18687c91412 0x239429381931baa 0x23a446a88cf1182))) (q (q (w 0x30fc23050cb91be 0x72c86550cd883e 0x82414082970532 0x419400980192192) (w 0x2cfc080859b01aa 0x82c0568062a197 0xe3c1c281e119b6 0x132420f842b02ee)) (q (w 0x201441990c7097a 0x50c09a87f50ffa 0x2fc86580df0276 0x14b43c08555007e) (w 0xbc484c4135967e 0x274459484c70cc2 0xfc47385b50b46 0x419400980190412)))) (q (q (q (w 0x14b42aa82d705de 0x50e3b98781167e 0x426625e84c70e6d 0x50e0a185b9215d) (w 0x30c41ab8269107d 0x2b0656089d11652 0x239a865c285107d 0x1fdc3b987811582)) (q (w 0x155400d803f1ee6 0x1e0459f80bf0a8a 0x50c16b82ef0a5a 0x67c1a282e68287) (w 0x433e082902e9583 0xb9c10683bb0ebd 0x434600b801d05ca 0x152424c8ac1219e))) (q (q (w 0x14b43c08555007e 0x20fa867c8d3167e 0xb7c1a2820704ca 0x336c1c983c30f7e) (w 0x38c06d87f70ffa 0x434c8678546a1a7 0x14b43c08555007e 0x433e64288d3167e)) (q (w 0x2b0424c90d1205d 0x433c46b502f8a92 0x8e417350cf8286 0x1e6460a50d1833e) (w 0x434461a883e982b 0x131c3cb8486a1a7 0x428286ac7bf0f7a 0xb9c10687691f6a))))))) (q (q (q (q (q (q (w 0xe8441f819f05ca 0x434e60a90d321aa 0x434a86bc23b0419 0x1fdc2a385490932) (w 0x1e042aa803f0ffe 0x4352869cb3f0a5a 0x436614183bb108a 0x1efc3cb84c710a5)) (q (w 0x78410550db93de 0x20d42018453084a 0xe44814883f10d2 0x32146f790d921b6) (w 0x34241cb8a10a1b3 0x6940cf8d971352 0xfc164810713a6 0x126459f87810aaa))) (q (q (w 0x437629685470a92 0xd6a86fcad12105 0x438632888a10482 0xfc46848f6d1d45) (w 0x3a8e06d852d07ee 0x427a63acc750419 0x234a84fc01b07ee 0x90436d41438286)) (q (w 0x438e0d2889b05ce 0x20ec472883321bd 0xcdc11c82591c6e 0x82447087650596) (w 0x5c17282e7041a 0x41486981a307fe 0x2cfc3c08555007e 0x14b42a3859b0a92)))) (q (q (q (w 0x274c0d190dc9c6f 0x11ea71bce3721bb 0x2364471908300ae 0x6945368a211d86) (w 0xfbc2a1853b0c7e 0x1dbc47081a50ca2 0xdcc0ca80d50fca 0x38c3fa88330baa)) (q (w 0x233c6f986c301b6 0x153c71b8d8f01c2 0x1e042aa803f083a 0x434a23dcb3f0a5a) (w 0x1efa71bcb3f020a 0x109484150df8e0a 0x2b479e50e588a6 0x2fd61fb8bf4a1cf))) (q (q (w 0x26a26cdc3971b35 0x433a4d4c2c9033e 0x434a23dc14308f6 0x6941ff82e5059a) (w 0x26a2867c52d0a92 0x11ec46f49a9834a 0xfc86c894288f7 0x152424c8b3f0aaa)) (q (w 0xb8c3c0852d0a8e 0x168c1a090a4a1b3 0x434c16682e321b2 0x15540d181a5033e) (w 0x14b42a385490932 0xd4c85250d98f02 0xb2c81789430b46 0x436417282e7059a))))) (q (q (q (q (w 0x2cfc3c08555007e 0x14b42a385490932 0x27442d2835aa14b 0x21548418661212a) (w 0x434441f87fb106a 0x82410682cb04b2 0x68c00b82e505ce 0x2cfc3c08555007e)) (q (w 0x14b42a385490932 0x42941dc8e3721b3 0x21ec2d185909c6f 0x27447778169098e) (w 0x1fdc47387911652 0xfc71b80e301b6 0x1e0459f852d0aaa 0xd4c1ce883e9c6f))) (q (q (w 0x363c71b50a59652 0x234a23dc47b0286 0x20d48414e378ee6 0x43a6104883f212a) (w 0x435425e815f0c45 0x263c5c68b84a1d7 0x1e6419087bca1db 0x40a413287bea1df)) (q (w 0x114c61a835b0416 0x3e3443b89f110b6 0x16ac2d4859d1d7a 0x3d0c42c50f1a1de) (w 0x43bc87884c7083e 0x434c16682e321da 0x155401f81a3033e 0x16742a48a57167e)))) (q (q (q (w 0x151c2d590cf0b52 0x434a42cc7810a5a 0xb94166902f21b2 0x155401f854710b2) (w 0x216659f852d0f02 0x3d0e2d490eb1d79 0x186c0af849321a9 0x39647a185450c3e)) (q (w 0x1e042aa803f10b2 0x81a42ccb3f0a5a 0xe34178835b0472 0x16a47f18f18a05f) (w 0x43540e684c70e1a 0x40bc7c78a490f7e 0x366c4d482e1214a 0x39643fb88b310ae))) (q (q (w 0xb2408390dd01c6 0xfc0a18a5710b2 0x2cfc29687810aaa 0x1dbc53c414388f6) (w 0x25e475789a688f7 0x1dbc4be88f912ee 0x99439d447b88f6 0x42f239dc2870416)) (q (w 0xe3c1e148598d4a 0xb2c16c883f19b6 0x342444585870eda 0x1fdc3fe8d97084a) (w 0x126429681a3034a 0x3cf410649a9807e 0x20cc66d8c2d21ca 0x1fdc3fa87fd107e)))))) (q (q (q (q (q (w 0x16247984eaf807e 0xefc8748811090a 0x96466d82970776 0x3abc00b8209041a) (w 0x26a417282e70596 0x204601f84991582 0x1cec4a0847b11cd 0x1db436e82cb107e)) (q (w 0x222c2c385a50b46 0x11342128d09089e 0x1ff48508d971156 0x6940cf87ff0fee) (w 0x12642cd852d0346 0x81c84a905888f7 0x20fc1ad82870b4a 0x226c7da87a70db6))) (q (q (w 0x215c41990e51b2e 0x1ffc3fb87f51156 0xfc2a385490932 0x2cfc29687810aaa) (w 0xb94165876905ce 0x16942d1835a8e77 0x9643fd90e910aa 0x5c104820d21a2)) (q (w 0xb9417382cb0e76 0x1264080881108f6 0x155401f85470a92 0x11ee59f852d0f02) (w 0x213c433841f0805 0x12642df888f1126 0x215643b888a8e77 0x18f2449c41f084a)))) (q (q (q (w 0x100c5c288630856 0x1cec3d2876d1126 0x140405649a98932 0x2b06105873900c6) (w 0x107c44988770f39 0x2cfc082847a8f3b 0xf0223dc14305de 0x82c1c78f3d0302)) (q (w 0x1ff43fb8cdb107e 0x3f8c1c2832c9fc7 0x1db47b6888b0cbe 0x1ff429685870b12) (w 0x67c0d280e301b6 0x3f8a817c2df05ba 0x1dbc4704fe397a2 0xce42c38898a14b))) (q (q (w 0x20fa85ec2e10eda 0x1b72867c291050e 0x168c43d50d3893e 0x282418650d98b6a) (w 0xa3e14790caa1bb 0xb6c66d82431fc5 0x3cc2865c7fd0596 0xeac18e50eb831e)) (q (w 0x40416b830d0616 0x43c610381cb167e 0xa3c12c8f3d0411 0x3fa2879c7f7107e) (w 0x31740f04fe98682 0x420a62ec229064e 0xe3c41f50f59e7a 0x3cf410550f7870a))))) (q (q (q (q (w 0x20fc0bb808b04c6 0x5f41e0833b0266 0x234a1e0c7f721ee 0x114c84f50f996e2) (w 0xd0c3d7509f884a 0x2dc446a50fb8f2a 0x118287ec8d711a6 0x16fc1e184950406)) (q (w 0x67c16f902f21ee 0x150c72c889501c2 0xf0c1c781e0a1ff 0xb2c16d8cdb040e) (w 0x14b487f90bd2203 0x42f67b684251cb2 0x43fe387903d0659 0xa0c66d81571e32))) (q (q (w 0xf0c1e2848103f6 0xb7c81790f70b7e 0x1ff43fb819f05ba 0x225445980bf01c6) (w 0x40be070803f1cb2 0xf2a83ac48120e9 0x197c0c0876d05b6 0x440e10682071e7a)) (q (w 0x336c87b83392039 0x161c2c49103051a 0x3f52882c7fd0fee 0xb841a2833919b6) (w 0x16fc250849f2196 0x41d478c87fd220a 0x40bc87b90029fab 0x42f47ea819f05be)))) (q (q (q (w 0x1fdc07087810a5a 0x20cc72c88950ffa 0x2fc01f80e30fea 0xf0c8498cdaa05f) (w 0xb8285ed0f70db2 0x386c85e819f2202 0x121c25e84c70856 0x40bc1a490790b6a)) (q (w 0x396445587fd0fee 0xfc07187f51066 0x3c3c529502f817e 0x3f5436d883f08aa) (w 0x420c1a483450672 0x227c75f88a11902 0x14b42a1902f034a 0x22543fb80e10f02))) (q (q (w 0x1fd44198e591156 0x294e05f803f01c6 0x43dc3cd8cdb0785 0xb7416f876d1a12) (w 0x3db41f890e5033e 0x20cc3fe87f70a5a 0x43fa7eac0e30fea 0x8a40fd829902ae)) (q (w 0x43dc7f183c3078a 0x1fdc0cf82dd05be 0xce47574fe3817e 0x432c1708eaf868a) (w 0x126c24e8f191fc6 0x38c7ea8d970902 0xfc72c88b3017e 0x440466d91029fab)))))))) (q (q (q (q (q (q (q (w 0x3abc17087650596 0x15147ea81a514da 0x1ff43c0852d14a6 0xfc07187f51066) (w 0x17c8754a53817e 0x8a4194849508c2 0x161c44c832b0b7e 0x98c0bb4eaf912a)) (q (w 0x96c0bb4fd584c2 0x3f8e7ea820704ba 0x3cc67f183a31e61 0x63c79885890241) (w 0xb2c16e908300be 0x3db486c8eaf0eda 0x14b42aa841f084a 0x2074407885d1cb2))) (q (q (w 0x1fd441987f71046 0x3abe2a180e101c6 0x22c560815f04d9 0x1fd4402820b1e7a) (w 0x96c0c78176a05f 0x40bc12ec28f04ba 0x202c03f8823107e 0x2a4151502f8fee)) (q (w 0x3c4439b50bd8a02 0x57c5608203217a 0x40bc114811f065a 0x16243b6865f0cb6) (w 0x16fc36e807f0b0e 0x20143fb884b1016 0xfc83a8f190fea 0x9b40af80ac823f)))) (q (q (q (w 0x22e1058f3d0116 0x4843b6865b04ba 0x207444c8bd1107e 0x2b0601f87f71046) (w 0x55c817d0e70415 0x1db4196865f02ce 0x57405550bd807e 0x2bc04740ab831e)) (q (w 0x19940fe80ab02ee 0x203c85e87610656 0xfc78c87f71046 0x197c10540af8452) (w 0xca4056876d1e7a 0x1c3c057815f02de 0x8a401f8f190e7e 0x1c3c14d90ea815f))) (q (q (w 0x1db4332832b0652 0x55c19650bd8452 0x59c19650cb82be 0xa8c86580a902de) (w 0x42f43b0865b0e6e 0x8a405781fb0406 0x127c24a80a99582 0xb7c08f84830942)) (q (w 0x22ac444819f05ba 0x212c411880f1166 0x225483a8f190fee 0x81a057c0bf007e) (w 0x90a08fcbd121e6 0x27c0b3c73d0dae 0x26c0b3409f8146 0x198404f8177012e))))) (q (q (q (q (w 0x25e10682071e7a 0x26e147818f1e61 0x47c11283a3012e 0x203c42e82cb05b6) (w 0x25e78c87f71046 0x264147832102ed 0x197c79e82070142 0x25c170876d1232)) (q (w 0x1fdc2df85870b12 0x90a04bd0751e32 0xb6c090811f0136 0x2074407885d0596) (w 0x81a04dc7f71046 0x226411c876d0cbe 0x2640bb409f86b6 0x3cf410380998142))) (q (q (w 0xc943b689190cbe 0x27c051c3270642 0x128424f809b05c2 0x3c6405780970906) (w 0x215c455889520ea 0x25e01f80bf0fee 0x7f4055c0ab1fa9 0x22e3fb88230116)) (q (w 0xa3c12d818f18fd 0x1e54090883f0116 0x67c16e807f0eda 0x1fdc411881d1016) (w 0x19dc471408b817e 0x72c7f888d90d62 0x1074147820720b2 0x3cf447488e10fee)))) (q (q (q (w 0xfc3fa88332106 0x2cfc29687810aaa 0x10ac445808b1fd2 0x168c86c84bd098e) (w 0x396475780970b6a 0x2fc07187fd0fee 0x1e042aa8a53007e 0x22e0708b3f0a5a)) (q (w 0x20fc12e80ab0415 0x1fc3b6858f0f36 0x4394684819f05ba 0x114c2278f6d07e2) (w 0x208c40580e10a5a 0x38c3fa88330fee 0x2a204bc0bf007e 0x67c16e82df0f62))) (q (q (w 0x212c411880f1166 0x2fc01f8f190fee 0x47c1a9809e8153 0xb8405187f710ae) (w 0x127478c80a90136 0x120424184930936 0x22c2a280971b2e 0x2fc01f80e31cb2)) (q (w 0x14b43c0855514a6 0x43aa045c0e1167e 0x17c2c482290642 0x420c64085bf21c2) (w 0xfdc536903b21b2 0x203c296841f084a 0x25e0d288571046 0x3cf446a828f21e1)))))) (q (q (q (q (q (w 0x25c47481a52106 0x22543fa883314a6 0x38407187f71cb2 0x155401f81430116) (w 0x1e0423d8b3f017e 0x43c446a409b8a5a 0x694510811f0476 0x20cc529809711d2)) (q (w 0x1fdc72c88950fea 0x50c04580e101c6 0x2cfc05f8555007e 0x26c296878108f6) (w 0x82404c8f3c8137 0x3174190832514a2 0x25c04d82cb05c2 0x20cc529808b034a))) (q (q (w 0x39643fb87f5112a 0x2fc0a180e101c6 0x1e042aa803f08f6 0x932045cb3f0a5a) (w 0x420c14b8299092a 0x4c00c90c908c2 0x427c2a290c720ca 0x25e296841f084a)) (q (w 0x43dc66d833b0789 0x5f43fe87f70782 0x2641468c008133 0xfc05f906502fa) (w 0x2cfc29687810aaa 0x6c09a85448133 0x2fc0a180970132 0x1e042aa803f08f6)))) (q (q (q (w 0x25e0458b3f0a5a 0x23a204cc7370545 0x26e59f810121fa 0x1094243883903c1) (w 0x50c04d409f883e 0x41ba045c0970116 0x69424c8d091116 0xb244e985470a92)) (q (w 0x25e21287810a5a 0x20fa04dc1fd08c1 0x9b2051c207039a 0x12646cb40a984ce) (w 0x2262055c5470a92 0x274a057c587064e 0x2aa09ac0e30346 0x1ff42968ebb012e))) (q (q (w 0x126c3d84097826a 0x5be12d883e82cf 0x90e17a83290ed9 0x14b483c879319dd) (w 0x1d943d4424d8b72 0x22a192c2f504bb 0x3a6c2a2408b9b1e 0x1e7485a82e28677)) (q (w 0x14b44498d09059a 0x16a475e8e590a92 0xcec20f852d0b3a 0x2cfc3c08555007e) (w 0x16ac19d43c18a5a 0x14b43c085550782 0xef431e888c8677 0x188c43188670672))))) (q (q (q (q (w 0x12f4263840305c6 0x42fc00182cd131e 0x14b43c085551022 0x150c2d4859d167e) (w 0xfc0838096877b 0x1e042aa8b3f077a 0x25e2a1833b0a5a 0xef66cb90a11f91)) (q (w 0xc9c3b690ed1115 0x21a40cf885b06b6 0x100c17182e510d6 0x43a2193c003059a) (w 0xb9410482cb04b2 0xef40d1813521a2 0x25c1938d972142 0x155401f8a570a86))) (q (q (w 0xcec59f852d0f02 0x41ea04bc5a90b3a 0x2fc07187f7030a 0x14b43c08555007e) (w 0x14b404b8549167e 0x81c7f181e0864f 0xef616582dd0242 0x2264195832902ed)) (q (w 0x22321dec3bd0eda 0x8340f082dd0452 0x57c0c18f3d0416 0x1fdc40e8007077a) (w 0x43405f87f51066 0x263c26384c91116 0x155401f80bf0ffa 0xa3c87a40078f02)))) (q (q (q (w 0x20cc3fb82cb05ba 0x60c04c428f8fea 0x89c114817721a6 0x1db444c832b0652) (w 0x1fdc42588ab051e 0x26605f87fd1116 0x226405783292095 0x222c04c82c90eda)) (q (w 0x12f426384c9000e 0x1ff41938ebd131e 0x152405f80e31cb2 0xfc52b859d012e) (w 0x2cfc29687810aaa 0x124c30d40078676 0x151405f80e31b2e 0x155401f80070a8e))) (q (q (w 0xcec59f852d0f02 0x3ba2003c1430116 0x38c72c84bd0926 0x16ac2a385450c36) (w 0x155401f833b000e 0x50c2968781167e 0x42bc43640078116 0x25e003808b0b56)) (q (w 0x365c0bf84930c39 0xfc00d80bf213e 0x18740c48f3c8133 0x365c2408493105a) (w 0xfc83280991d36 0x2fc2a285550036 0x22c2968781167e 0x1e04b800705de))))))) (q (q (q (q (q (q (w 0x15142aa801b20c5 0x25e2968781167e 0x3c3c87140999d0a 0x21d44558a511cea) (w 0x1ff408f884321e6 0x90416682cb0ffe 0x16a42d583ff07ee 0x152444d82e505ce)) (q (w 0x420a0c4c1a50a8e 0x1cf414d8f3d021a 0x131c20f82410db6 0x227c75f88a1097a) (w 0x22ac2d485431d7a 0x36c3fa88331cb2 0x2cfc01f818901c6 0x69429687810aaa))) (q (q (w 0x8346229082851f 0x23a486e88d4864f 0x3ce452882350396 0x60c30e8e75014a) (w 0x69408083271e7a 0x1fd441988ab10ea 0x39640a1810d007e 0xfc0c480e301b6)) (q (w 0x29b43c08555167e 0x22c147854507fa 0x2882052c0070a5a 0x13fc73a8f3d18ea) (w 0xa3c53680a50c36 0x21d406d80e3034a 0x1c0c48e591156 0x1e042aa803f0116)))) (q (q (q (w 0x41e2052cb3f0a5a 0x39d408f84870682 0x29b430d86d3097a 0x2942d58d49178a) (w 0x38c72c80db10ea 0x2cfc2aa803f0312 0x22c2968781034a 0x50e85980a5800e)) (q (w 0x186c1ff824d1e8d 0x16ac6a48545012e 0x2fc2aa803f0286 0x22c2968781167e) (w 0x1e05282ef000e 0x22e3eb87d512e1 0x3422052c76f12f9 0x39620a1c3f1084e))) (q (q (w 0x50c243855b0216 0x17cc06d852d07e2 0x429447341898bf2 0x156c01c9086849b) (w 0x121c72c828f8216 0xbbe29685f90be6 0x1b7c72b432787fa 0x124c24d873e8653)) (q (w 0x38c82f8189170a 0x127c811432b8be6 0xa40e1433b90a6 0x417c2c1833a8053) (w 0xcee1d58c108387 0x156a1dec92b127a 0x15c10543c18216 0x67c1a882e688a7))))) (q (q (q (q (w 0x394416687fe88f7 0x152444d82e507fe 0x14b42fc81a50a8e 0x69414783270943) (w 0x16fa193c7810a5a 0x151464085831eea 0x39643fb8895064e 0x128407080e301b6)) (q (w 0x1e0412681a5051e 0x32a193c0070a5a 0x41c2ad44c9820e 0xbe40ea8f188b1f) (w 0x4342fc81890ab6 0x151406d82c90a5a 0x1b5e2fc84868c3b 0x19a23cdc2cd0ffe))) (q (q (w 0x7f422f479d95f2 0x21ac43f84030cd2 0x80c0fe826c9017 0x156c2fc8fb2901f) (w 0x1e043cd82e31352 0x151c2da85ab16f6 0x1e6e29685491b8e 0x82c14382850a0d)) (q (w 0x16c44281cf08be 0x2e1442889f1084e 0x22a48678e949023 0x82c201886910ca) (w 0x156c01a803d08be 0xb6440884c5097e 0xa3c0cf87650596 0x21a4445481d8f02)))) (q (q (q (w 0xf422f86690806 0x156c25f84cb006a 0x1e944d488110eda 0x67c40e82e30682) (w 0x2dec3c0879b051e 0x371c2a385b50b56 0x42a23cdc52d0a92 0xb2c1a9825921d2)) (q (w 0xb9c104820d0ed2 0x40d1801705ca 0x15246e385b50f36 0x1e6e29687810a8e) (w 0x150c3d7849b05dd 0x204616e82db0eca 0x151440ec5b505dd 0x14b43c082dd1022))) (q (q (w 0x1c4c7c348118f36 0x20b616f87b09047 0x156c13181610159 0x420c219820700c6) (w 0xd4c421811f21e6 0x1e0441682e10682 0x20cc3f888030ffa 0x124c24d849d0fea)) (q (w 0x21d40c484030902 0x36c0718e5910d6 0x150c3c0852d1022 0x6245c2411f8f36) (w 0x1b643d8418981c6 0x22a43b68795219e 0x218c43488650c7a 0x117c10586690806)))))) (q (q (q (q (q (w 0x132c2ad8035007a 0x38c0c484c5097e 0xa3c16f819f0a86 0xb7c83c81670a5a) (w 0x20442a1811f051e 0xc9c3cd87810a5a 0x396436b411f800e 0xa0c14c9090893b)) (q (w 0x5941e5463d8b6a 0x18f62fc863d0786 0xa1412d818f02e5 0x1db43ca89f10242) (w 0x10bc01d820b10fa 0x42c2ad80390082 0x436424388251042 0x160c2d587810a5a))) (q (q (w 0x127431e85f90b6a 0x16d440e819f05be 0x204408f85450b06 0x1c3c0879b01b6) (w 0xee296832716f6 0x318414782ef0941 0x14b43c0803b034a 0x202a01dc327000e)) (q (w 0x41c25f84cb0ffe 0x26a43b6855b1f66 0xb8c2d585b50f4a 0x151c2a489d31b8e) (w 0x39cc3c0813516f6 0x19a208fc52d0592 0x17e486c42ef83aa 0x36c31ec7f70943)))) (q (q (q (w 0x14b41648e73023e 0x1c08f861d026a 0x39cc3c08135064e 0x47e01d852d0592) (w 0x734528825b1491 0xd041a987fd1086 0x6944e982e101b6 0xb2409a8e73023e)) (q (w 0x14b43c083270076 0x237c76888e48077 0xc9e01d90b2823f 0x2e141e0c4270781) (w 0x364863461d8002 0x1e6e3908eca8daf 0x1cfa405c10717cd 0x4ec1e248118532))) (q (q (w 0xb3c121481d828a 0x208611f81b28487 0x4ce099813902e5 0xba4416c30f11a9) (w 0xa1c39f4857951a 0x238a42ec7370e22 0x1e5461548679046 0x235462888e490db)) (q (w 0x2c6c6d6488d91d2 0x223446b49198756 0x26a63f38b4e911b 0x294e0fc803b2175) (w 0x3dca560c5ab1369 0xe244214b1b8216 0x82c01a855a97cf 0x2f1457987b09803))))) (q (q (q (q (w 0x416a615c6c515e7 0x42c099855b04b6 0x21c43fb808d1fee 0x2363c0887b13e2) (w 0x190414788410ed9 0x4ce2c690050c92 0x684324808d0f61 0x30c443d87f7051e)) (q (w 0xec09985f90f02 0x37c06c81f9000e 0x15145298a6d18c2 0x2363c08c310a5a) (w 0x27c2099cfb506b1 0x3b1a420d0951d8e 0x21047c64c45a12a 0xa3c7b9855b098a))) (q (q (w 0x1ec43ca86490da6 0xec00390790f5a 0xffc5368c6103f2 0x294c29687810a8a) (w 0x1db43ca81329083 0x140618f8d0c76 0x205c42d855b01ca 0x31d643d84871636)) (q (w 0xa3c3b680c31de5 0x163480286490c82 0x16342fc8c748b1b 0x7e4003803b1082) (w 0xffc5368c61011a 0x294c29687810a8a 0x9840b9408d936a 0x98e652820704c6)))) (q (q (q (w 0x63c13182a317e5 0x18ec8418f8d00be 0x30c060876d0c86 0x21342ad80e5000a) (w 0x2c6c40b8835104a 0x1e842c1887b090e 0x98e2fc86c50da6 0x18ec8418ba3106d)) (q (w 0x400980191fea 0x1e042968c9d04c6 0x16ac2dc85b5000e 0x150c0fc803b14a6) (w 0x23c0b94263811a 0x29c0b9408f831e 0x2d2c02f820b013a 0x8a41908c5d011e))) (q (q (w 0x20e442d882506b2 0x131483f8f8d1026 0x1405f80c10ab6 0x1c2c187810a5a) (w 0x192c31d87690b6a 0x150c3d386510342 0xec04685ab0b72 0x213a047ca5303f2)) (q (w 0x23c07288150bf2 0x160c13187a7187a 0x294c2dc85b5000e 0x23e04681f90076) (w 0x276132826113c5 0x29e3c88c33040e 0x5ce10584550e7d 0x647fa863b2105)))))))))) (q (q (q (q (w 0x63e07280010026 0x1db41698c451085 0x18ec32687a10da6 0x32c0ad80ac84c7) (w 0x1c0413587650a02 0x82c57787ab00c6 0x8a463481d10266 0x424a056c63b000a)) (q (w 0x2b44f8879518b2 0x98c0d0864900fe 0x220c2ad8f8d0c76 0x414403885b101a) (w 0x21ec2438877109e 0x2fa203fc0050b06 0x17e403f40ad8f42 0xffc2da80070f02))) (q (q (w 0x14b4047854907ee 0xec04685ab0b72 0x235203fca5303f2 0x140646b826b98a2) (w 0x416c4468f1110b9 0xa3c08586490ab6 0x1fdc45888831fee 0x21ec43b884f10e2)) (q (w 0x1c2ee87810a5a 0x294c1fb83ff03f2 0x1c2c1807f0bf2 0x14b404785490b6a) (w 0x1fe0fc808d0b56 0x156c3d5864904c5 0x1db416980c70266 0x3fec42141338c76)))) (q (w 0x81c14d8c991eee 0x29c84181e100c6 0x2b43b687ab0c8a 0x4cc7c6855b018e) (w 0x22c43c88781000a 0xa790ee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6198574434810541547561),(20,98967322140813),(22,6789194545579406041221),(29,6198574430962116370473),(39,1035941177416278159),(60,109962438246537),(61,116560313417877),(63,311998672669093413668996431913),(69,1157565308946219104),(70,309516445287247818547001737257),(71,309516445102771359065108193301),(75,28413151353713248478396437),(76,29319919527919615060901909),(77,31435023117832311015792677),(78,69827377356839),(79,1825632288867770111421064421892102),(81,980479945325401194999694303268),(82,139654956302436),(83,4796508573378843500642981797254305206126308447472519862362278489123947007176136089604),(84,292187097019033137788999819302),(85,247613700556333164107648778244),(87,15053110685878018875453),(103,102265387180181),(118,117110136283270),(122,8560262142083443769477),(124,116558702747783),(125,495452590638030889),(127,572019281996062790),(142,2878034374362090676251),(143,633892403614634591978978672736),(145,999920078253432979),(154,382836208453361669),(161,27204041057644087159070738),(163,66498963579883003948712076),(179,563000536124137532),(183,1783460090947706924),(185,279807093712877106255188271142),(196,160629894463682034054377045453790995980309),(199,400217923974498900989919239969935930335250),(224,828761848849604741),(225,307043285734533586578026397724),(227,4624934138867132626823659052572820),(238,17531416839961858464342022),(264,1035925232752582793),(277,220455974060076),(289,4353872999242873102374),(293,6383316631413488566420),(294,1015908),(302,68726725247027),(305,2476606340923799927172705007220109135118557047373030522899),(307,531454995955310607),(309,1148550411030372406),(327,35667148993257142550298631),(362,15089697890763104739346),(375,35667370430758767548620841),(377,34088551759894),(381,2576168112700791985351292166348844),(402,37783285780997898615840806),(403,6198664512300647096361),(404,9335137994716076318877),(405,160632054641741632194246713288188410331157),(413,1148557008100139191),(421,70126220825214540153864254),(430,37478951172067865758367772),(434,103915996954781),(435,139100905914525),(446,9298023808193998979227),(447,1135011022027219100),(478,77078356079876674463203382),(480,531472590289051655),(495,9408978994412817670304),(524,544758907139040309621623595156),(553,617050326775963686),(563,8707894637619850805385),(573,238715522013962260),(579,224306412503116),(590,235235811505279897966051762182),(592,14610384308564430348373),(596,9445818464106941358256),(609,436900846203305999),(612,26297162090371741957390355),(615,38387453479846891496267846),(633,4612140924325849178129),(640,1148550411029315638),(668,1751951388109856789),(683,51682885550102),(686,112163407962244),(706,200664764760108),(710,93546884523529342360314408614740602948814543555567620),(711,4353823459647710224403),(720,53332421115933),(775,1144037465621381275),(782,2393571948442795230216792868167687),(798,309513725241047173775690350596),(801,309520677154868823049275588645),(814,35667407319741115780227122),(821,70428452361209932601024662),(827,9408924972660920205478),(830,572025879535558743),(863,72544330876505513857974438),(875,3431477246561202905094),(891,138554573168781),(925,20605062413339159585956242541011763204),(943,69825297104947),(973,9408979015306290380975),(974,21103888014941431711428382064067837990),(991,69826371108926),(992,1153061707239137452),(1016,213856219611140),(1017,436895898602283028),(1018,216055242866692),(1019,218254266122244),(1020,9445602263833815408807),(1021,213858904293420),(1022,222652312633348),(1023,224851335888900),(1024,486445941139333188),(1027,3252489),(1028,3350793),(1029,531472588946726931),(1031,33247747647359167246745609),(1032,4169450606598088564777),(1033,3350799),(1035,3252501),(1036,3318037),(1037,3350805),(1038,418870503634346005),(1039,3318043),(1040,10773389486384832880644),(1041,1148550411634647206),(1044,3219749),(1045,3252517),(1046,106115288703030),(1047,3350821),(1048,77380587593330982452273328),(1050,3252519),(1052,3350823),(1053,216057927548972),(1054,14646976032994075500562),(1055,217707194990636),(1056,2535558719793134129534838335832085),(1057,222105241501740),(1058,224854020571180),(1063,213861052039244),(1064,216060075294796),(1065,37480242601799905253621788),(1066,3763586205431351590988),(1067,7121258459652959666230),(1068,1148550411634647238),(1069,3350845),(1070,7423673909982550660257605707481129),(1072,508946894631018513),(1074,3252549),(1075,1148550411499913318),(1076,3318085),(1078,4612217497064990793783),(1080,3252551),(1081,3318087),(1083,222657145061452),(1084,14647120165776485146642),(1085,217709342736460),(1086,218259904036963),(1087,224307217989731),(1088,216060880781411),(1091,3318097),(1093,222108194734179),(1096,1148541615004565708),(1097,30226798351064124178899015),(1099,3726625148993387438100),(1100,15053110685878018850874),(1101,3984965149811403989012),(1102,47833118335029),(1103,3984965149812410720297),(1104,3837377668281373466665),(1111,1148541615004664012),(1114,959377234770149510),(1115,1134992872366907445),(1116,125357748199465),(1117,18135842856281024290144260),(1118,18135842856281025699545094),(1119,72846230253995843654844549),(1121,85771571437601),(1159,1080956276592681000),(1164,633902377621486703160067424416),(1184,1157494381789184064),(1221,35738154885149),(1222,4353895523839958990921),(1223,463924093772251215),(1224,6936804533563372576901),(1225,572025880072405054),(1226,69827377741879),(1227,531476438915391510),(1228,563009333223923780),(1229,140200686117036),(1230,69825297276990),(1231,1148536666665377990),(1232,35667149065308140458000406),(1233,463922444504735766),(1234,69827377766455),(1235,633902378470230605125892939926),(1236,8892344059559316725920),(1237,572024230469492798),(1238,67624126308374),(1239,423386197889835030),(1240,531458844581601302),(1241,47832917008437),(1242,50583374045204),(1243,69827377725500),(1244,1013428127551529110),(1245,1035932930072174726),(1246,4353927054535982620742),(1247,201766424133708),(1248,508967237945262128),(1249,3837377677628765970468),(1250,128106594902116),(1251,101709120978984),(1252,1044962120432017577),(1253,459414445824065576),(1254,1044962121573015718),(1255,1040450275608436886),(1256,572025880072536158),(1257,30240126828564),(1258,572017632124526614),(1259,77380144655278989490192553),(1260,572010484829126688),(1261,101716972797992),(1262,572025880072536126),(1263,572024229194113079),(1264,1026943867390058592),(1265,69827377872958),(1266,106115355779241),(1267,30240126607365),(1268,8117540287063462060180),(1269,105007722922016),(1270,9445872508951536042172),(1271,69827176415294),(1272,3320765255823988736044),(1273,968375087236718727),(1274,968384434159108228),(1275,6936804533563641110676),(1276,47834460618772),(1277,292763116058705949),(1278,8560262140434176327816),(1279,9445872508950931939516),(1280,9445872508949925167261),(1281,7969952819276588228755),(1282,16107995241),(1283,7010591510958125162646),(1284,140200551833772),(1285,125352715100269),(1286,468430992873914404),(1287,1153060607593250925),(1288,572022030171070526),(1289,77380587521269540660576461),(1290,46733808001044),(1291,572019281996005438),(1292,69823878703367138647023751),(1293,1144045712428294318),(1294,72846562326919316090921136),(1295,1040432681274646678),(1296,59380540940324),(1297,77380587593332631719485609),(1298,8523538487),(1299,572025878662783005),(1300,7969952819276588228756),(1301,53198639728292136364343429),(1302,121504424476732),(1303,571992890495352870),(1304,45633759518740),(1305,33854018585810625662386222),(1306,887266306565939270),(1307,69823350833184),(1308,109960826789897),(1309,3320765255821304053764),(1310,2140029502323630850052),(1311,563003286044147789),(1312,32989040255012),(1313,178676679950412),(1314,554002134774620196),(1315,572010484829143110),(1316,531458844581601318),(1317,62871706505693199774892168),(1318,571992890495377446),(1319,3984965149814021595204),(1320,3837377660034230853670),(1321,468429342667087913),(1322,69827377856604),(1323,436895898602479645),(1324,3726683695789549985833),(1325,77380144655275690619568285),(1326,8412616123095850721344),(1327,68726725025851),(1328,9445602264932789231649),(1329,9445818464106941382829),(1330,77078319244940828349309135),(1331,562985691106377760),(1332,563017031214440493),(1333,62128917299217),(1334,454914145604223049),(1335,414377898519330836),(1336,9445602263833211363488),(1337,633901471333153050184327233708),(1338,563017029805154357),(1339,201764276387884),(1340,8412616117598292582454),(1341,563017029805252677),(1342,97311141642272),(1343,4169401049959085973512),(1344,1026930671908069381),(1345,563000535318700052),(1346,35667370430758767011749926),(1347,140203706269759),(1348,563009333223923732),(1349,554002134774620228),(1350,106115557138606),(1351,68725651431484),(1352,563000536661000252),(1353,4169419070955336572998),(1354,382843355278901268),(1355,30829305680793252013326340),(1356,436895898602676292),(1357,436900846605959197),(1358,1153061708312879287),(1359,7342659925882056720471),(1360,122606351818844),(1361,47833118335014),(1362,531454996156563478),(1363,531472589483565078),(1364,563017031214735452),(1365,62870636653085369849487502),(1366,68725651243059),(1367,563000534983155732),(1368,8523260544995784310824),(1369,382838957232504861),(1370,531460493849042982),(1371,69825498677277),(1372,563017031214342189),(1373,554007631661555782),(1374,990910679572062229),(1375,69827377684545),(1376,563003285574426644),(1377,563017029335293981),(1378,531472588946726962),(1379,13825794191),(1380,4353927054535982473286),(1381,4058752127208035762198),(1382,77378373754333815486283921),(1383,77380661164111953577377937),(1384,572024230469492830),(1385,562996688168656916),(1386,4665518777507808689520197888180360),(1387,596759340850327303037004316812),(1388,106115691372716),(1389,14362534021),(1390,5192891141994123632034088530215056),(1391,1013428677844263110),(1392,1013430327178879174),(1393,972895730301067411),(1394,68010194790013415992754316),(1395,1153061707440644286),(1396,1148541614467588279),(1397,106115557081245),(1398,68916151280401209981665300),(1399,4353927054535982620710),(1400,109413756493959),(1401,455616643811156758285089808476),(1402,42540407589477549259031706479166587036),(1403,1144046262788087982),(1404,38387490413869084560539692),(1405,35667149065321336745304102),(1406,69827377684535),(1407,9408924951217289207968),(1408,77378373727311667630702749),(1409,4538430527368699109446),(1410,77379554481080115515695264),(1411,77380587521266241387438240),(1412,4612235513113438691357),(1413,77380144799408473029337248),(1414,77379554476576516559077533),(1415,572025877857476637),(1416,563017031214735420),(1417,130857386434599),(1418,4612194982366663966756),(1419,4169432575156343152648),(1420,47833118335026),(1422,77380144655277889710121120),(1423,1040435979876753583),(1424,463926292795432998),(1425,8818075149170713051206),(1426,4353900032387388465159),(1427,77378373745326616365760657),(1428,69827377741886),(1429,69827377684542),(1430,1148524020201087142),(1431,1013431976379195542),(1432,846777897163235461),(1433,127558851878983),(1434,846777897162416149),(1435,562997787881611284),(1436,126457259827241),(1437,463918595878494230),(1438,127558852092039),(1439,51682885672982),(1440,122604070346814),(1441,572025879736934494),(1442,69824827531286),(1443,77380144857962415681773744),(1444,1085494519158849702),(1445,3837283095438514528273),(1446,9445602261633180622909),(1447,9445818439364641202336),(1448,508966136420106257),(1449,131956697014313),(1450,1040432681274491015),(1451,574474001590606476477851811974),(1452,35667370430758768689618982),(1453,69827176357953),(1454,131403989049519),(1455,896281203341713490),(1456,70126220906302428157116551),(1457,105011884302430),(1458,1148541614534877334),(1459,828762946816958503),(1460,4685981960860727042096),(1461,140202632265839),(1462,56631627399206),(1463,131951059410985),(1464,1148524020133961878),(1465,72846304040972138493051015),(1466,6494006103054195196039),(1467,131954818285649),(1468,139101174472878),(1469,562996688168853533),(1470,9445881505698315427862),(1471,9297978754048064987190),(1472,140754602934335),(1473,77380144857964065217847501),(1474,30226466255621554296102916),(1475,309519165997544756919897989124),(1476,131954817966121),(1477,9298185943824139460677),(1478,463922444504809545),(1479,69825297047574),(1480,68725987065885),(1481,140202833862860),(1482,69824827285557),(1483,32989040254996),(1484,1148519072331563158),(1485,69823350931488),(1486,571992890360987677),(1487,9445881505702947012790),(1488,119990241451739539671531524),(1489,222657480679500),(1490,508942496181780497),(1491,1144039663100477545),(1492,131956697792617),(1493,1026930678417924150),(1494,1135039062794535017),(1495,131956831232101),(1496,77380144799411771899838671),(1497,1135032463845720169),(1498,68723839262749),(1499,1148550411634270377),(1500,9408924972111030050985),(1501,454896551270432809),(1502,77378373727311667630825632),(1503,9335065917328413089937),(1504,4612194980714644938793),(1505,14315051745353585434628),(1506,4612172464368527310884),(1507,3136320334185749331972),(1508,4169432588350818648072),(1509,508960090381459488),(1510,55617265986633109827395657),(1511,382843355748802580),(1512,31131979875570177766735876),(1513,106115355779217),(1514,572022030372397118),(1515,1837530776884428881),(1516,99516339626118),(1517,463926292258414633),(1518,53332488708128),(1519,508942496047636512),(1520,2515298598550983041090666382344268),(1521,490942942623146004),(1522,50583642480660),(1523,14905261980171605827628),(1525,53332421550112),(1526,15053052124237375643680),(1527,53332421550148),(1528,572010485097603104),(1530,633901768398830479986183807017),(1531,531470389923471382),(1532,495453140528414790),(1533,37479061866046405432672284),(1534,508960089911697440),(1535,62126769496081),(1536,2393581851056230627047592532688903),(1537,3837386691973973729321),(1538,69826371133495),(1539,1148536666665377993),(1540,508960090381475872),(1541,69822679752751),(1542,4353679326865501896711),(1543,62871559003799854209179781),(1544,1148557008100139198),(1545,869299193969549462),(1546,69826907979835),(1547,69826908004411),(1548,7932996253789706584092),(1549,4685981960860727042128),(1550,563012082607079492),(1551,563003285440167968),(1552,572025879736918076),(1553,19345063877848428137775132),(1554,37783101295547713162223652),(1555,53331683303456),(1556,15053052124237241376800),(1557,455616643811156761033868877916),(1558,4362461201),(1559,68725651243067),(1560,68725651234845),(1561,572024230804594735),(1562,572022030170726447),(1563,37480832969667857997201452),(1564,167679415926828),(1565,33852284393686771224117264),(1566,3984965149810598518789),(1567,33853465129440271045066768),(1568,33853243727977340482420752),(1569,1040453574210543817),(1571,25390246441303524251942918),(1572,999917329072070806),(1573,1148557009375576286),(1574,1148557009375445182),(1575,1153061707239137463),(1576,1148550411030372535),(1577,968374535333134468),(1578,118209782145156),(1579,30239858483222),(1581,4353679326866038972454),(1583,68725651152941),(1584,563007134804648013),(1585,68725651284027),(1586,563007134804615245),(1587,4353900032388126400519),(1588,4353900032388327940143),(1589,9408974517205159870566),(1590,486445941273698340),(1591,94295721581061980631082175202766118293959445428879364),(1592,35667149065323536305479753),(1593,35667149065323536439697440),(1595,860252403705200678),(1596,76774722393147462594117704),(1597,77380661380308928101482672),(1598,486445941273698372),(1600,468429892825489444),(1601,307042983687456031321362907180),(1602,69825297129531),(1603,3837377684775725842509),(1604,9445881516150925017278),(1605,1071984270166909129),(1606,1085498367583903945),(1607,1148550411634532553),(1608,4353900032388327727111),(1609,56631627014151),(1610,4612154448318535409700),(1611,4686022498754461556768),(1612,563007134804353069),(1613,572025876515348512),(1614,4612172464368527114300),(1615,3837359659931050491912),(1616,37782769240639187515318308),(1617,68723839295520),(1619,1040435979809579158),(1620,468396903785209861),(1621,77078319199900433626169534),(1622,1040449725718405270),(1623,60480052568102),(1624,69827377766462),(1625,77077913200375332196450464),(1626,455617248938261952690473844830),(1627,999917878962077719),(1628,8191322747112812363911),(1629,972895727079120967),(1630,436899745617936407),(1631,468429892288651341),(1632,972895723387936791),(1633,562985690770702365),(1634,572022031244574779),(1635,1153061708514443471),(1636,68725181653069),(1637,33853944789827131569438764),(1638,15053047628335000698926),(1639,626470504595802700874704461969),(1640,179776191578188),(1641,9445818460806795624557),(1642,563003286044188704),(1643,68725651497020),(1644,1148550411634417830),(1645,1819489987478298665),(1646,1085495069048758447),(1647,572019280922140745),(1648,515045322516465967765447049350),(1649,2576143346645639595222488381243436),(1650,1040453574143320214),(1651,8265141262350884077718),(1652,61964717119179488180207756),(1653,972895730502393991),(1654,1153061707239055532),(1656,50583642480708),(1657,1148550411030372524),(1658,1148550412104114353),(1659,14905473675745324285998),(1660,563017030409265229),(1661,77380661380308376600780976),(1662,9408924972109419585729),(1663,1040453574143418569),(1664,70126220906306276918108296),(1665,563003286043754525),(1666,1824027674583752780),(1667,572024230267830327),(1669,4612194982366664065072),(1670,563003284902903825),(1671,132504104681649),(1672,436900845800652817),(1673,122060220317767),(1674,122060219670551),(1675,9297978721614351212598),(1676,37783101295547713162223684),(1677,981902929958609095),(1678,72845455265533976401526924),(1679,3984965149814424215629),(1680,70125667467949770584162437),(1681,68726725247067),(1682,563012080190726176),(1683,574473094970082798742581878982),(1684,9445881515601102094542),(1685,65289669010057028514799751),(1686,67103352950434537419497510),(1687,7969916788280344584325),(1688,8191327264457543311495),(1689,66498484090639526938181777),(1690,1153061708514181295),(1691,3837359659931050475552),(1692,15089670863666976956420),(1693,35667149065325183559393312),(1694,4612154448320548937801),(1695,35667149065325185572921417),(1696,53331616145440),(1697,12027664488512367419431),(1698,277331515718200808123054522372),(1699,18611402971251436539972530031500501053),(1700,68726255427661),(1701,463906499438460975),(1702,4353895502396998729735),(1703,4353900032388126875727),(1704,896273505820680260),(1705,14462814868921438027822),(1706,855785096552505513),(1707,1148538315999994054),(1708,722988418740655753939327975428),(1709,5172564151737207253092909745405990),(1710,563017030878896181),(1711,1013431426489106636),(1712,123709890928846),(1713,122608969900183),(1714,828762947890700311),(1715,77379554490087314904653984),(1716,1035950524204638342),(1717,572022029701259286),(1718,9335137974922451017888),(1719,4612194982366663966780),(1720,37783101295547712356819004),(1721,1148550411634352305),(1722,3837377677628094857224),(1723,77380144830940816776732848),(1724,37783101295547711215902773),(1725,1080989266169634856),(1726,131404995559591),(1727,1148557009173881022),(1728,508960090515644448),(1729,4353940564784773193801),(1730,572019281996030017),(1731,1004356048922083357),(1732,77380661164111953577476256),(1733,77380661380308926490812592),(1734,53332153114679),(1735,51682885673015),(1736,126457260343401),(1737,3837386685927331012676),(1738,83019436843093),(1739,30225949719762040749342724),(1740,572019282331623472),(1741,572022030170808375),(1742,572019281593180192),(1743,53332488675408),(1744,58337681387912967379746973),(1745,508960090515800137),(1746,53332153073696),(1747,53332153073729),(1748,10219933115482406223945),(1749,572025878461734974),(1750,8486358059002946240680),(1751,572019281391935567),(1752,37480832969667857997201445),(1753,126459138875433),(1754,222852783928990245327164710916),(1755,3837377684775725768740),(1756,1035925232349929606),(1757,569509848836932696514374058118),(1758,77380144848956865694474416),(1759,454914145604149268),(1760,508966138433806372),(1761,563000535318634528),(1762,77380144799411771564171424),(1763,52232909922324),(1764,34088551882774),(1765,4612194980714980483113),(1766,4501537032622733451317),(1767,68725987008541),(1768,77380144799411771899830473),(1769,8117540287063193264261),(1770,77077913344508114605703313),(1771,76473450434700800018350225),(1772,1071984270166843593),(1773,1148545463832142025),(1774,1153061708514517214),(1775,4353872999243007352887),(1776,562985691240636445),(1777,8302025743298712903840),(1778,69823350833169),(1779,69823350775825),(1780,9445881514501254799550),(1781,9445881516150522241214),(1782,292763116192899092),(1783,382841706011574301),(1784,382841706145816605),(1785,1139540463197888669),(1786,1148544912465641638),(1787,42041724001885539835292774635983650992),(1788,53332622934081),(1789,292768063391268881),(1790,1153061707239088283),(1791,572025878461554743),(1792,77379554490089513994952861),(1793,122060287959175),(1794,53330676531248),(1795,53330676473904),(1796,77380144857964063808102545),(1797,68010268698602297154412704),(1798,572025879736934462),(1799,77380144857966262831538351),(1800,1139534415481462938),(1801,1148541614803345562),(1802,8781695141207319584934),(1803,4686004455216075153430),(1804,4169459613796873543697),(1805,4169459613797343305769),(1806,562985691106394148),(1807,62871706577752443885592712),(1808,70124486732196270763475077),(1809,1062977070777794597),(1810,77380661380308926557970608),(1811,69521425955105635424600198),(1812,70126220762165797121491079),(1813,563003285440184388),(1814,53330676531260),(1815,100616455241791),(1816,72846340934460285912645768),(1817,531478088182808646),(1818,70126220762173494038659208),(1819,2072628),(1820,13503584177088541343783),(1821,69823350874141),(1822,51682885648454),(1823,1153061708514468047),(1824,30829748465705265861550086),(1825,562985691710398496),(1826,586853704731496090487578239174),(1827,423386197419933718),(1828,8301958157414907936913),(1829,19608202186965514929376544240745627652),(1830,47834460635158),(1831,591805464962424588981524570308),(1832,1837528577726980174),(1833,38386715538020300621275180),(1834,5963320608758734235036160794886150),(1835,9335137998564367016093),(1836,1842018980395655174),(1837,563003285440069692),(1838,123709689569481),(1839,131956831232073),(1840,1153061708312797356),(1841,2535603286540910613948541442342918),(1842,6789194545579405975685),(1843,563017029805056045),(1844,53332622778385),(1845,1040457421293019305),(1846,160629894301343519389951444589643965808644),(1847,563000534513369133),(1848,131957436235919),(1849,391858251249369095),(1850,12027736547755672788998),(1851,3837386693624247951396),(1852,35738289143837),(1853,68723839320093),(1854,563003286044024861),(1855,4612194982366664163364),(1856,529895767727392498555085463703),(1857,1004367593928802326),(1858,53332622876701),(1859,69825498619933),(1860,1153061708514517182),(1861,15089760920264280948740),(1862,4021858626415561875526),(1863,70124486754715918436475046),(1864,1153061705090981983),(1865,972895730300788883),(1867,9408924972110761935038),(1868,5172638443557316751253578446143660),(1870,1153060607592603709),(1871,594282856124500891624589729940),(1872,9408979020801700774077),(1873,172883050273554674338409429662584996536326),(1874,114905475432480),(1875,1148557009173881015),(1876,35737819324454),(1877,30239925518358),(1878,34088551882790),(1880,9445872508950931800237),(1881,77380587593332632860598448),(1882,77380144799411771630944401),(1883,1139543210634780829),(1884,1148557009375518910),(1885,454893802491289620),(1886,1837521980522930254),(1888,463926291520200745),(1889,5192923328738667914020240177209492),(1890,463926290647785513),(1892,454892702778163205),(1893,1148557009174143198),(1894,4353895502396998885398),(1895,1153060606586691772),(1897,531458295094239270),(1898,35667149065299893718212646),(1899,35667370430758769427931209),(1900,35667370430758769629257801),(1901,139103322218702),(1902,77380144799411771899814089),(1903,9408979018054733668509),(1904,54432000286740),(1905,8892344070555641061533),(1906,4169432590551519699012),(1907,4169432590550513066057),(1909,20771215885574268217015515326938398724),(1910,531472588476825619),(1911,563017029335531597),(1912,13503584176538181550119),(1913,1918587496001439842308),(1914,722988418703555085364703068164),(1915,139652338819167),(1916,508960090045882400),(1917,9408884439712303276198),(1918,14362787959),(1919,563012082741321764),(1920,1144031959606591520),(1921,37783101313563761207377956),(1922,901257829432703996034072281156),(1923,563003286044188752),(1924,26296165952668867930267652),(1925,1148541614467629206),(1926,77380144799411770892746909),(1927,508963937866604583),(1929,2292169807269803029477903456124964),(1930,8523409192380991725769),(1931,60482389106810409663770859335569694761),(1932,30830486416546749686530052),(1933,38386900045993434027507756),(1934,1013429776953213073),(1935,123709689569425),(1936,53332622811168),(1937,240187571441019956135555612716),(1938,1035953270835454006),(1939,191870819483724),(1940,69825498456124),(1941,1071983720276877513),(1942,222852783929048799819505975313),(1943,18611017558423014092934938014148599854),(1945,7896107245602079424593),(1946,1071983720276615337),(1947,27203967239144242988359686),(1949,8892402627796626940069),(1950,2656412220204165152772),(1951,161079661477892),(1952,247606143699950350403966746630),(1953,8275537590726750789931661177446423),(1954,4169459613798484222000),(1956,1139532215585702045),(1957,139103053660317),(1958,77378373754336014173970577),(1959,35667370430758766541848598),(1960,1148524020670062645),(1961,4686004476106796081199),(1962,999917878961954963),(1963,1751948085346484228),(1964,454892702778335252),(1965,8560118009301034123397),(1966,17047535735),(1967,8744747577974843482260),(1968,29017651170518961356374044),(1969,631421661064923781390836826246),(1970,9445800424966601416864),(1971,38387896309805347112812623),(1972,32644723754748930249170997),(1973,572004986935435337),(1975,454899300049502253),(1976,1044962121572753543),(1977,1918587497101152796676),(1978,1783478785128718412),(1979,13503521126143398363185),(1980,562996686692458525),(1981,1148548761762848940),(1982,222854899623056136557652131844),(1983,563003286044188737),(1984,66498890031625530464845957),(1985,130857454854183),(1986,563003285440184340),(1988,3837377660034230853640),(1989,130857454854279),(1990,30830929165428868883472390),(1991,4353895506245625225257),(1992,3837386668332997222408),(1993,463904850171043881),(1994,53332488618001),(1995,38387490413871833339609132),(1996,2576175541550174882670158199341100),(1997,309519165997544756920166334510),(1998,77379554481080115716956305),(1999,4501537032623068954643),(2000,122604070346807),(2001,4353854987594686193683),(2002,69823350931504),(2003,51682885550135),(2004,4686004471159463534630),(2005,427876053151957025),(2006,508960090515644481),(2007,121501739794500),(2008,3394583752918373408805),(2010,468429893160902701),(2011,1842007985816510510),(2012,8117414157133615939717),(2013,31131795439656287464644612),(2014,8486502191785355886792),(2015,122604070346817),(2016,179771359150084),(2017,25994783138088232987705348),(2018,37782252628212986168188974),(2019,31435871794169839217975337),(2021,77077913403062607148753104),(2022,161082346160172),(2023,17531343052985563626119172),(2024,68726725238869),(2025,8227819878902483312678),(2027,35738154827793),(2028,279808000370424894123485380652),(2029,4612194981816908029993),(2030,69827377856572),(2031,162179173105668),(2032,2576175538225075449395465706487852),(2034,34156176249234388490338350),(2035,55617265986633110162939977),(2036,68723436593188),(2037,4686022498754864357455),(2038,68725584339012),(2039,563005484866117705),(2041,14905261978522338271264),(2042,3837377684775725506565),(2043,463926292795170823),(2044,572022031244599355),(2046,563017030879060045),(2047,68010268698602296885641361),(2048,143617668984422448746939432964),(2049,508942496182009897),(2050,68726725271643),(2051,68726724976693),(2052,4021845109568224796722),(2053,14610393325660497461292),(2054,855784546662424726),(2055,27203708975711765798461486),(2056,1787940598146211846),(2057,4503227308494622784180330819666054),(2058,4612194981816908292169),(2059,508942496182009901),(2060,563012080190865453),(2061,508967238012370989),(2062,4501284810151336255514),(2063,436895898468458528),(2064,30829748429675369062522886),(2066,4612235519711716900941),(2067,468426593351049284),(2068,1819524072808636460),(2069,38387748713329811161399358),(2070,563017029469773901),(2071,1159747652645032722915952963726920701702094852),(2072,427877702889340951),(2073,52231164887063),(2074,77380144857966263972266129),(2075,35738289143825),(2076,270245118056210477),(2078,4538430527368699109414),(2079,38387748713329811161595942),(2080,33551012273072582468943916),(2081,309514329703916443748513726508),(2082,14647106637931078631428),(2083,51682885427238),(2084,4353900032388126728239),(2086,35665710034617308832768041),(2087,240187571441019951737509085201),(2088,4169432579004164341805),(2089,436884902143926289),(2090,436895897461628957),(2091,14647097629632178044934),(2093,807168341448865030987638505513),(2094,53332555767860),(2095,508963938873499696),(2096,468412297619251205),(2099,292768063861006357),(2100,77831357261185869416809557770142315871913926390358020),(2101,3837377657284981751813),(2102,1148557008301703358),(2104,4686036009552672604239),(2105,4501537032622733484051),(2106,12839492374438441771036),(2107,6612357715470792687868834457649158),(2108,68725584339004),(2109,14610258207224705490976),(2110,1010190507854859483463891394592),(2112,563017030409093165),(2113,727940178934492589958258294790),(2114,1751952487889862727),(2116,5132014198392055422242508137275540),(2117,69826371084375),(2118,139100435546166),(2119,960679253549839124742575448108),(2122,2089311044680134223620899460161575),(2123,436896997912928321),(2124,508966138500735047),(2125,9445602264933595349041),(2126,67131490230869530513710367312277798918),(2128,30225949715258441121996806),(2129,3726535066004918345748),(2130,2072676),(2131,15053115190025522962517),(2133,454899300049461268),(2134,72846304040972138493558980),(2135,1482876),(2136,563017030409134125),(2137,1015860),(2139,1819484489450373164),(2140,1482852),(2141,819252),(2144,3732416498465690047217109010538590),(2145,1044962120432017543),(2146,869295895434592406),(2148,468400752277233669),(2150,152463782291859812992512113288832195100680),(2151,1783487578738401321),(2154,123315119605163336223219774),(2155,4021858607171692167176),(2156,1783494178157273166),(2157,2576173057811192995662985037332508),(2159,572019281391763503),(2167,572022030170824763),(2169,17281424422311224789912552945005674500),(2171,217707664891948),(2172,1148524020133707828),(2173,563009333223710749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2705605,get4 s2705605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2705605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db43d5832305a9 0x1ffc14786450c92 0x20e4404885b014e 0x1fc2fb8791214e) (w 0x23c2a483ff07ee 0x2342c185b90b6a 0xec00387810a5a 0x18a03fca5303f2)) (q (w 0x2bbc105826920a6 0x41a4422800503a2 0x205c66d834d01ca 0x318c1ff8841100e) (w 0x3dd4243887714da 0x177c2d58e2b1582 0x1c3c0852d0bca 0x7e45298c610076))) (q (q (w 0x30b4031820a811b 0x21dc4f8880719b6 0x23e7c6909510f6 0x1405f855b098a) (w 0x13140e78c00814f 0x206442787fb19b6 0x29c0728ef3102a 0x21041ff834d0b1a)) (q (w 0x26d4536854518c6 0xec00387810a5a 0x29e0fc8a5318c2 0x23a056cb5d1ef5) (w 0x98c0d0864914be 0x21dc082855b1f1a 0x47a047c0050b06 0x47e47488e50fb6)))) (q (q (q (w 0x1e0429685f9011d 0x29c0fc8c61000e 0x294c1fb83ff00fe 0x416c52f8cda811f) (w 0x3fdc147855b0c92 0x21dc43887f70216 0x23c2fc878110f6 0x318429683ff07ee)) (q (w 0x1fc053858314a6 0x192a047c1f9000e 0x4ce31d82630c86 0x81c1e18261013d) (w 0x336c0b2832c813f 0x1e9c02f809f213a 0x21dc32890830f42 0x121c409887b106a))) (q (q (w 0x27e2c184c51f1a 0x7f440781730e15 0x4334778873882e7 0xf240b181730416) (w 0x27c466d838f185a 0x6843218c9d067a 0x22c40998f8d013e 0x3042ad84c510ee)) (q (w 0x1e0400280bf0186 0x20d40c7409f8b06 0x152404f84a1102e 0x318401d852d011e) (w 0x1fc053808d14a6 0x1c2fd81f9000e 0x98441f408d83f2 0x43cc3fb9067040e))))) (q (q (q (q (w 0x37c32486d3051e 0x29b42a287b101b2 0x16e41a78c31166e 0x294c3c0852d011a) (w 0x17cc7c6407f80fe 0x1e040028eed03aa 0x294c03f8a6d18c2 0x7e400384c50a5a)) (q (w 0x6840b7820a811b 0xa3c01c82cf05e6 0x3bcc40b8e7303a6 0x3c242ad808d01ca) (w 0x14b42a3854507fe 0x1fc0fc803b0f02 0xe544f8408d94a6 0x23c0d08c94811f))) (q (q (w 0x7542628f8d07ee 0x3bb4405855b039a 0x1e042968005020e 0x160c529807f18c2) (w 0x18f204fc1f9000e 0x1c3c0852d051e 0xffc046809f03f2 0x1d943d540a794a6)) (q (w 0x7e431e80068183 0x294c1ff808d013e 0x13141cd808e8267 0x43c0e9855b05e6) (w 0x14b405381a10266 0x294c03f8c610f02 0x7e4003808d0b06 0x1e040478ac4814f)))) (q (q (q (w 0x17e4529807f18c2 0x1da47798ca9039a 0x1944327828f0da6 0x1c2c1803b0f02) (w 0x1524046809f03f2 0x294c03f852d014e 0x156c84288148267 0x4cc00c8f0901ca)) (q (w 0x160c04f80a70a92 0x1c3c0852d011a 0x1fc63081f90076 0x43cc051403b94a6) (w 0x1904369886d011b 0x1fdc046409f8fee 0x1d841ab87ae811b 0x27c87d864d011a))) (q (q (w 0x21ea046c781051e 0x1c6308649200a 0x36406f808d0fee 0x16e4536854515a6) (w 0x294c29681f90076 0x16e43d8409f80fe 0x40bc12d83248147 0x133405181390282)) (q (w 0x20fc0e6809f097e 0x21b40d080070fee 0x23432487810c8a 0x29b456980d901be) (w 0x16e4296854503f2 0x1e529807f0076 0x1924003825d1ce5 0x151406c80df011a)))))) (q (q (q (q (q (w 0xec2dc8ad314da 0x1e529807f0a5a 0x1e00381f9064d 0x234201dc6d70a91) (w 0x1abc23a407f800e 0x1f7c3ee8970811b 0x36421787f6813f 0x151c43d855b01be)) (q (w 0x4343c0852d18c2 0x29c6ee88e2814f 0x239c57f8195119e 0x29e3ef8c4f11aa) (w 0x1b144da80d515e5 0x239c46f80a711ca 0x29e00389db11ae 0x3ad2099c4af0df1))) (q (q (w 0x1ab433b4141832e 0x17a42ee80a682c7 0x29e47485f30bf2 0x3c3438c85c7091d) (w 0x5be46f88e5023e 0x5ce3ef8c4f11a9 0x39cc6308f370a8d 0x237c46981730592)) (q (w 0x17cc29688d711ce 0x29c47485e90bf2 0xb2473940a78bba 0x266a0c7ce5902e7) (w 0xfac1f681cf86d2 0xac45468d8884c7 0x42e2131c263054a 0x126c7cd42d3814e)))) (q (q (q (w 0x1eb43d882570f2a 0x266a16ac33715d6 0x1acc3e887510dc6 0x1f7c472816f057e) (w 0xfa20b7c8df032a 0xcac16a82811ea2 0x5bc2a285f90be6 0x1f7c07088cf032a)) (q (w 0x239c47088df11a6 0x1fc2ee854f0a76 0x14b43c088e90bd2 0x266a053c0a705a6) (w 0x5be1f383ed0562 0x194a053c0a71369 0xb4e35981b90dc6 0x235a16ac03508bd))) (q (q (w 0x422446740a7814e 0x35471b80e111be 0x18fc2ee854f0a76 0x29c29685e90a8e) (w 0x1f603e84a2864b 0x29e19290a5014d 0xc964cd89e507d5 0xfb41f383a513c9)) (q (w 0x2de44f28bbc864f 0x235a195c32706c6 0x1d0c76140a7814e 0x18d43d9876f1d96) (w 0x2e64740823286c7 0x63e296818e87cf 0x6c2250cc671ca9 0xd243d844cd8c92))))) (q (q (q (q (w 0x18f648a89310b1b 0xb82320c0d90ffd 0xc4403f46778eca 0x239c53a88d28daf) (w 0x3945da88e68e17 0x206c46a838b1016 0x6c2fc8781090e 0x14b405382d70a8a)) (q (w 0x2c623d0c5f3136a 0x24aa3d7d02d0eca 0x1e841fe87af0eee 0x239c2968545014e) (w 0x198c354892c8f43 0x24ac26284cb0ca6 0xb840ce86490312 0x1eb483c87650ec2))) (q (q (w 0x245431e83490d86 0xfbc2a38007120a 0x1e0405387a10a8a 0x19247a048078a5a) (w 0x16341a48e6f05c2 0x151c06d81730592 0x201c469852d0a8a 0x201e05387a1000e)) (q (w 0x201c24d87af0c79 0x14b405387a10a8a 0x3d0411b83c28c7b 0x197c0ef47af85c2) (w 0xce41a28842900f 0x24c444e891c901b 0x18f605387a10c7a 0xad417482511b79)))) (q (q (q (w 0x1adc3ed8ced036a 0x29b461588d911ca 0x1ddc46f88e911c2 0x3542f485dd00fe) (w 0x18f436b852d136a 0x16341a490088c7b 0x1e8638588d30eca 0x14b431e80a70a8a)) (q (w 0x194c35488e2901f 0x1314265819d0cc6 0xd240c486c305c2 0x23843b287610b1a) (w 0xfbc4da870b11a6 0x14b43c080a70a8a 0x626407807f0c7a 0x62424d858d11a5))) (q (q (w 0x18f4053852d0a8a 0x19dc3d641898be6 0x6260c488e68c7b 0x384469470b8ee6) (w 0x26cc469480f919e 0x29c38588d50716 0x206637d87d09027 0x175450483671d61)) (q (w 0x151c40788df11ca 0x14b404587cf0762 0x64c5d288c08117 0xd9c1b1882582f2) (w 0x1f5c3e783810762 0x35440788df0baa 0x36f2045c08b136a 0x17a404548398d6e))))))) (q (q (q (q (q (q (w 0x1c2c0c480a70bba 0x27c2053c8e91026 0xf141448293067a 0x235c460838b0792) (w 0x6260bc81950326 0x276c1b587df02dd 0x1e9c39c470b91ae 0x27c462b82650786)) (q (w 0x2c645519019059e 0x62408f870b0716 0x14ec46a810d11be 0x166c2ee80070a9e) (w 0x160c2da85f900fe 0x62647388cf014e 0x29c0c485b911cd 0x8820c4c5e90ee6))) (q (q (w 0x237a385c2c10d6e 0x1ddc0e348138bd2 0x282405683e6838f 0x3552056c2e9036a) (w 0x2b41ba83651412 0x210641590d8815b 0x2136409819511ad 0x28240da8a7d0431)) (q (w 0x79c02283070702 0x79c1858883822e 0x3a4077884d001e 0x1b5c2ee807f015a) (w 0x2b60bc854f0312 0x62446b87df189d 0x27da426c5dd1026 0x22361d88a0906ca)))) (q (q (q (w 0x45c1b280d102a1 0x403418381e703c6 0x6044604905911a 0x8641598883122b) (w 0xc1c0228a09036a 0x3bc00781e70616 0x2b4426890501d2 0x1fc36b854f119e)) (q (w 0x29c2cd81890b72 0xc92056c8d32166 0x1f7c0b7836106de 0x1f5c1b3836281d3) (w 0x62618980e882df 0x2e5c1cd8353011d 0x23e243818f1366 0xc9615482b50465))) (q (q (w 0xb34171833918dd 0x15241ff863b0fee 0x8dc1c789f086c3 0xb9c1e583c50596) (w 0x5f41a380e11bde 0x213663489f086c7 0x622441c8270361 0x235446b8189832a)) (q (w 0xe3c7964905919e 0x328c1e283cb1182 0x238a4edc1790326 0x156c20e842f1cd6) (w 0x12746bc810b11c2 0x160c3c0852d0a86 0x10be2da88d500fe 0x74588861d0fed))))) (q (q (q (q (w 0xb8c1738765059a 0x276c08f842f0a92 0x14ec2da90d90692 0x17743c0852d0a9e) (w 0x184c05385830b36 0x1fc48288cf0bf2 0x239208fc0ad1026 0x64c37388c1174a)) (q (w 0xd9c0b787b302f2 0xe041d88a0901aa 0x12643eb87cf0a92 0x241408f885311ce) (w 0x14b42fc88cf11aa 0x29c2c1859b0bba 0x47e03f88130c26 0x2354473833b11ad))) (q (q (w 0x16e42db85f906c6 0x29c2c185dd023e 0x39ac49f411f815a 0x160c2fc808e82df) (w 0x2b408f80a70b6a 0x20cc403876c811f 0x36c0c787f51132 0xe5424c854901c6)) (q (w 0x214c17c855b0736 0x23c2fc810d1366 0x29c2c180070f02 0x14b40b988130c26) (w 0x23e056811f0592 0x209c3b686450361 0x13243ff87f11132 0x7419f813706a2)))) (q (q (q (w 0x16e44e982e30a92 0x5cc164808f01c2 0x1e0429680ad023e 0x23a40538583000e) (w 0x6541b98326811f 0x26456040a78626 0x266047905d2166 0xeac5cc82b11b41)) (q (w 0x23540bc8101138e 0x2b0466a8b3f101e 0x2b616b807f000e 0xf9415282b107cd) (w 0x36545cc411f8756 0x239c3ec811f06e2 0x2b44e3854f11aa 0x26403f800711ae))) (q (q (w 0xd844e240ad811e 0x113c46c8f8d08ea 0x3af472c89f907de 0x188c83d84e5097a) (w 0x184c29d854f0af2 0x14b43c08555083a 0x37e40c285a90b3a 0x1e042aa803f00fe)) (q (w 0x2b47bf8b3f0a5a 0x23c6c7808f0132 0x2b626d87ca8133 0x1db209bc6e7134d) (w 0x3b243ff8645015e 0x2be2a482e505c6 0x237a09bc7d5026d 0x298c504418f920a)))))) (q (q (q (q (q (w 0x4045b888d686c3 0x23c59f88d511a6 0x26d21b1c08f1b1e 0x31a41e34097812e) (w 0xd3c47088e302fa 0x8d404b8381107e 0x2e643bb8309143e 0x1fc1b18c6311aa)) (q (w 0x2fc2aa803f0fee 0x26d429685450036 0x23c59f81010f02 0x2f644674097a15e) (w 0x79c467888d06c7 0x16e446a83090616 0x42bc59f810100fe 0x25e469808f012e))) (q (q (w 0x23521e3c7930b21 0x363c04b88d30dae 0xa044f54097811e 0x148435b875687cf) (w 0x107c0a1803a885f 0x237a01dc5a50a5a 0x43dc1e2449d8132 0x1eac32480aa8993)) (q (w 0x1d94166801d0286 0x14b417182e70a92 0xce442145b7a0f2 0x2dec0c745f99e82) (w 0x25c03f852d0132 0x1f7c1b8811e831f 0x23545cc88d711ce 0x63c4e381010a9e)))) (q (q (q (w 0x1fc0478b3f000e 0x47e0478d8f093a 0x16340a1849b0805 0xb5c29685450f42) (w 0x63e1a490790f3e 0x236447186af1391 0x63c86c841f0856 0x38c72c87f710d6)) (q (w 0xd242db88d5017e 0x63e01f841d00fe 0x426439b829d0a05 0x238437d873914da) (w 0x1b943758e6111ca 0x180424784910dde 0x1f5c296808b0c0e 0x2094472408b8d86))) (q (q (w 0x8d409b8f5f21ee 0x16de2ea87d7134e 0xb7487b832d1085 0x194414a828b05be) (w 0x23842c385890e72 0x1b9437585bf11ca 0x181c300848f0922 0x282473087cf0df6)) (q (w 0x1b0c04585430b6e 0x22542ea87d7134e 0x239c3fe87f71112 0x38c72c88d5101e) (w 0xb5c06a80bf01c2 0x63c01f8101093a 0x2cfc29687810aaa 0x26404b811f011e))))) (q (q (q (q (w 0x7a433288e28117 0x398418686fb0396 0xf0a04cc7691412 0xb6442190f70516) (w 0xffc32687fd0fee 0x4dc37688e511c2 0x1da41658099046a 0x429209bc9a70d86)) (q (w 0x2be4738547015e 0xb9c00e87f70991 0x8d4467834702fa 0x4140578099026e) (w 0x127446a88e70fae 0x63c01f810100fe 0x23c59f87810aaa 0x22c2a485470b36))) (q (q (w 0x363c04b811f0a5a 0xa4c87b408b811e 0x20340c083cb078a 0x22c474408f985a) (w 0x25e2d689008117 0x327204cc3ff1475 0xa2c1e440af9ed2 0x9840ef411f8712)) (q (w 0x63e776880b026f 0xc1a149c5fb0115 0x403446a449d83d2 0x2cfc0808b290702) (w 0x2d12264cd8f0116 0x13248594589821a 0x2382264c07f0526 0x1f9405340998132)))) (q (q (q (w 0x132626488d2814f 0x3df22dbc8930ed9 0x8dc1e545bf87f2 0x238c73588e08c3b) (w 0x1e8638287ba8daf 0x14b43c885a30b6d 0x18ec64345b78f02 0x39ac57b8f34900f)) (q (w 0x209611f82e09027 0xf0a449d02913c5 0x18d244cc7bb1eee 0x296a482c7e10a1e) (w 0x30cc1e149a78fce 0x50c16685b6938b 0x74266414387ee 0xd243d582e7047e))) (q (q (w 0x16de3828738899b 0x36c07187f721b1 0x2c724e4c5490a8a 0x281c0ca8aeb0fce) (w 0x237c46a88cf11ca 0x13345a189c711ae 0x50c41588710866 0x150c2d190d90b56)) (q (w 0x1e4481681010702 0x274426389c916f6 0x14b43c08555007e 0x36c0718a3c8287) (w 0x26dc2a38e6721de 0x274401f82690286 0x1e445948b3f0aaa 0x22c00387810a5a)))))))) (q (q (q (q (q (q (q (w 0x26020a1c2930992 0x7a447d893f014e 0xd1438485f8899b 0x321c23087af0866) (w 0x1efc86a8061092a 0xe4c04787650ec2 0x223c46b907516b6 0x1ffc053880510de)) (q (w 0x1fd43f887fd0fee 0x38c407803f11ce 0x15242aa80db01c2 0x1c3c0852d167e) (w 0xa4c26482d70116 0x235a2fcc6130286 0xb5c40788e7014e 0xfc3ff8f429393))) (q (q (w 0x15242aa80db01c6 0x22c3c0852d167e 0x23524edc2930992 0x17e64ed88df0bf2) (w 0x126471d839321b5 0x1e5c65a49db8c26 0x1336309873b099a 0xee26681050075)) (q (w 0x155426489db0115 0x1336149852d0f02 0xea0b7c16f15d9 0xfdc212816f0626) (w 0x4042a1844d07f2 0x1e042aa803f083a 0x29c467403b8a5a 0x5be46b80a791ce)))) (q (q (q (w 0x41436f842b0131 0x287c35b8dbd11c6 0x239446c87e5057e 0xc4c01f810111ce) (w 0x14b43c0855511ae 0xc140f488e28133 0x3e3426387bf0702 0x26446b83132182)) (q (w 0x133401d816f0b4a 0x2cfc0808555007e 0xa4c04587810a5a 0xee2fc84990286) (w 0x2668148af90f7d 0x21dc04c83451e51 0x266215849910a6 0x155420e84250dad))) (q (q (w 0x5be1fb87810a5a 0x167404c90971f19 0x12646428e3b11be 0x14b43c08555007e) (w 0x5e47524099967e 0x1adc6b686df1c8a 0x239c46788e51cae 0x16b446c88d70b36)) (q (w 0x14b42aa841d11be 0x22c0b781430132 0x14ec2a785790f02 0x132414985f90076) (w 0x5bc04c88d70626 0x50c01d84c90bf2 0x1fa2266c08b0526 0x281c1f583e316f2))))) (q (q (q (q (w 0x1cf40bc83810502 0x12f426386230f7e 0x235c18990c11f1a 0x237c2ce84cd0e56) (w 0x12640a187b50132 0x14b42aa803f0202 0x1e04264816f167e 0x22c14985f90076)) (q (w 0x5a42c8403b91aa 0x3a8c2df90d50eca 0x36c2a283f11ed6 0x1e042aa803f1cb2) (w 0x1ca204cc52d0a8e 0x1ad423c41698a16 0xff4291807111c2 0xe4c04790d51182))) (q (q (w 0x23e20e83ef1392 0x124c73a90c10a09 0x186c4e38183097a 0x23c46f8df90c3e) (w 0x21d4444809911b2 0xfc72c87f70ffa 0x36c07185450aaa 0x1c59f89b50202)) (q (w 0xec0a182930116 0x235429687810992 0x125422d400780fe 0x1fe11c90388077) (w 0x1c2648b950115 0x22e68783e8800f 0xc9c58082a515d5 0x26657b8670811f)))) (q (q (q (w 0x194c0a1c6f70061 0x1454205847682df 0x9a41208c228527 0x125624c8852864f) (w 0x1c2a264c5dd16d5 0x1c5c33844cd80e2 0x16962f48df88af3 0x116a2fcc10d1ad5)) (q (w 0x1bf458146d7892e 0x1cee3578e288e17 0x2aa2444c19107c5 0x30cc2db49b59516) (w 0x276e0208f189393 0x1cea4fbc2370e71 0x764332473b80d2 0x3e6a52dc70114a7))) (q (q (w 0x174c2474a758d96 0x3c4a545c5c714fb 0x1bec5f04ac58ec2 0x2bce7878a9695db) (w 0x2bde39f84c10e71 0x23a581c27d06cd 0x1c7c765408f832a 0x1b8420486529637)) (q (w 0xdbc38d8a72968b 0xe444e24b5b95d6 0x16de14585b6938b 0x194a5d2c6fb0ce5) (w 0x50c35a81bf0822 0x2f3a0a1c1bf0822 0x13144ed4bb5803a 0x14b42ad899705f2)))))) (q (q (q (q (q (w 0x276e578800e932f 0x2ef622e80370ccd 0x2f8627282810e79 0x2fa62da85a313e1) (w 0x186a2c2c5850db1 0x146c31c4bf3a0ee 0x311628b87589803 0x3a2047c313011d)) (q (w 0x16e446740e9832a 0x31660d589f098af 0x28f262ec8351ee9 0x10745d24a3d83b6) (w 0x31be3b087bc974b 0x3cd4409827d0609 0x13fc39e4c7583d2 0x2ac00e854898ff))) (q (q (w 0x13c424340ab85ca 0xb941a281b0992b 0xa9c1194ca585c6 0x20a440242a78566) (w 0x152424a85469053 0x32d63578e34892b 0x285a5f3c38317cd 0xcdc0aa4cef8726)) (q (w 0x143c28d848e9a13 0x365611e8bfa9ad7 0xafc3738ad907c9 0x13c44294da18626) (w 0x26363c3898c9bdf 0x2d2a6fcc0e11201 0x1da43314b4b89f6 0x18ec0d2864c9c53)))) (q (q (q (w 0x1f3426f87ce9c6b 0xc1c3fc8dac9ceb 0xb9c74e889a8ff3 0x3a563c58ed69d03) (w 0x11e274dc7150ce5 0x1b9c4cd441b8836 0x3a9638a87569d47 0x1ef438287031589)) (q (w 0x1d42562cc150f7e 0x35cc3898eb91d46 0x3abe38a848e9d47 0x3ac646886972149) (w 0x7e43c085f9138d 0x17e62fc88d49d6b 0x288a75fc7811ada 0xc1c56c89d909ca))) (q (q (w 0x5e42c488d503d2 0x36842fc49d99d7e 0x36f4217871716f2 0xafc75a89d911be) (w 0x2b6418345f98f02 0x239434790a48e2f 0x3ac433d85f913b3 0x17e600388e311b2)) (q (w 0x17e44748ea313b1 0x17e6003867b11c6 0x151c5f98e5910e9 0x35ea511c7810a5a) (w 0x2e244844bf396a6 0x3ac64f282209af7 0x238275ac7211afd 0x1a744724ebf8d2e))))) (q (q (q (q (w 0xdb44694ec791a2 0x3b4634a90a486db 0x1a2fcc0070bf2 0x1f8c4ec4ed79d8e) (w 0x30122fcc0070bf2 0x3ba633989d98df6 0x4292778c2730e49 0x17e62fc80070cfe)) (q (w 0x2ace1648ab3119d 0x19ca04cc0990ce9 0x266c75a4f118872 0x20c275acb7906e2) (w 0x1a144bb48318a42 0x17e446b4f1392f2 0x3a6e21c8e9a8bf3 0x1662752c50b1d49))) (q (q (w 0x1c546ec4f19824a 0xde438d8e609bb3 0x1a0c6364e6186ce 0x3cb60e58ba498db) (w 0x1ef43dc838715f1 0x3ce639287cc9e63 0x7827a1c7fd1019 0x64c05c4f479fbe)) (q (w 0x3ce673a8f389ed3 0x1eca1bdc32f06f5 0x1bbe1b382330dde 0x20327b6c05b14fd) (w 0x1bfc7ec4f758516 0x3e1e0cf82e09efb 0x8427cdc05b0415 0x15d478a421184de)))) (q (q (q (w 0x3ece304856e9e2b 0x2d127e4c311143d 0x1aac74d4b458d62 0x38fe3eb8e3e9d37) (w 0x3aca773c6911dcd 0x1e3c7764eb38fc2 0x3f563be89d09ddb 0x385a405c78f1015)) (q (w 0x1f844184e178f12 0x37663558dd89063 0x3b62641c23b1905 0x1a347c84ed98f16) (w 0x3f1e34c8fc69f23 0x3faa177c78d05dd 0xc541314fd98f0a 0x269e0ca89a684c7))) (q (q (w 0x50a52dc78d14b5 0xc4c195414380de 0x3a8e3ee8ea28657 0x39827efc5ef14d5) (w 0x1e2c57d4e618faa 0x3d4e3c48f5295f7 0x2c927d4c7891f51 0xc3c48c4b258f1e)) (q (w 0x2236188888c9233 0x40fa6d0c7e31b41 0x20c46fb4fe38f0a 0x37de0ec8ed49063) (w 0x38d20c7c005031d 0x1f745ad4e358d06 0x3b563c48f8e96b7 0x392a798c7851e61))))))) (q (q (q (q (q (q (w 0x1e3c7364e4b8f1a 0x3bae5e38eea9cdb 0x428276cc6811db1 0xd547bc4f8f8072) (w 0x37de3c68df69ef3 0x2d6a0c7c78f031d 0x1a3c6154b5b86e6 0x265e3c789969857)) (q (w 0x28ea7f5c3f70a91 0x1ce27f8c4f100ba 0x3fc422e4ff78482 0x81a7f8c69f08b6) (w 0x29dc3884ffb8d12 0x402659987be8e23 0x21126fccdf9123d 0x2422806c2950516))) (q (q (w 0x19fc48649099172 0x238a486cdb31216 0x40be46890238d1a 0x242a75fcebf11a1) (w 0x242645c89090d2a 0x242e489868d1305 0x243e5c4890f1af5 0x288c2d4859d1f19)) (q (w 0x1e042968559007e 0x35ee1c987be9447 0x2d7e2ee8b5f0cdd 0xe4c2fd90090aa9) (w 0x288a804c67b0a5a 0x1a546d38555097a 0x153c4be891f1dee 0x25d400387810a5a)))) (q (q (q (w 0x1c4c5af8ddc9447 0x14b451187d516bf 0x1954003867b0bf2 0x2d7c4744a238f02) (w 0x1e042968a230fc2 0x25ba511c0070cf6 0x19fc47149e193c2 0x3bde470800716bf)) (q (w 0x107433a4a239446 0x1a81dca472073 0x288c2fc87812012 0x15522fcc76f1dee) (w 0x1dcc2fc4a238cae 0x2d7e5af88e08bf3 0x3bde34a867f129d 0x3bdc4a6868b12ed))) (q (q (w 0x2ebe5d78f129def 0x17e600385f91409 0x3c4e47c868f11f9 0x239213ec27d1025) (w 0x38ca409c8e30d0a 0x1dbc2fc4e33883a 0x40260808e168bf3 0x40fe4a88685129d)) (q (w 0x782740c1a51d01 0xeac73a504b806e 0x23041b98b26a0a7 0x5e40bf8183119e) (w 0x416e19c8cdaa0b3 0x25f282ec89b11f1 0x1dc446d50639136 0x233a833c5f920cb))))) (q (q (q (q (w 0x3dd41e4506982fe 0x1a5c44d4f75878a 0x41d60d19082a0df 0x41de04080f102a9) (w 0x69483dc77511c1 0x9c61388232a0ff 0x1d625abc1e916ad 0x1932841c2bf1b42)) (q (w 0x2a7c33950859906 0x26743dc83810df6 0x2a7e2f3903b0ec6 0x128a13ec27d1e69) (w 0x128e36383f309e2 0x40ee19f83511085 0xb8a843c17d119d 0x1bec33c50898596))) (q (q (w 0x17ec2ab89d5083a 0x275679689d4a123 0xb9a796c0eb001d 0x235a30ec3450c3a) (w 0x2c1c2475093913a 0xbe40208556a12b 0x375a84bc78f021e 0x218c202509d8326)) (q (w 0x2d9e0808b66a13f 0xb240d2819f1cd9 0x4286091848e9cdb 0xc1a853ce611401) (w 0x122c30650a98396 0x14cc2ac460d8912 0x42d640a80e6a15f 0x39ac46850b98fe2)))) (q (q (q (w 0x1cf4367900aa17b 0x21ec86784f10e7e 0x1fdc0858ba08d9f 0x42e400c82e08217) (w 0x3e8e29a8fa2a017 0x42fe1ce81cd1491 0xb9a606c10f1819 0x2af60d288a1157a)) (q (w 0x1ff2666c8451999 0x430681d80d701ba 0x2eea863c2c91775 0x37476450cb866e) (w 0xb9c1668c46a19b 0x43461cd9020988f 0xb247665097a12e 0x136626c84469d9b))) (q (q (w 0x123a869c0d51d01 0xc541f250d59b16 0x8bc1db50db857e 0x266c75043b7845a) (w 0x8bc1d94ea186e2 0x96461d50dd845a 0x438e1f7889ea1c3 0x193a872c6011bb9)) (q (w 0x439e34c81a707f6 0x2352874c51b0ea9 0x1d9c74a50eb944a 0x177437d90ed971a) (w 0x3a467488acaa1e3 0x18ba72fce5f207d 0x33407b503f8a12 0x15dc28a862ea1e7)))))) (q (q (q (q (q (w 0x114e1408452a1eb 0x2c6a87dc7290ea9 0xe5c4214b1b8c0e 0x43fe43b8cdaa1fb) (w 0x13bc2d8c5b10c49 0x31b40fd8caea203 0x3a963558ea4a207 0x2402882c407091d)) (q (w 0xabc119510782fe 0x8348258206855f 0x366437e9102a213 0x442e7b286f4a207) (w 0x2632886c0371e79 0xc1a4c6cad10ec6 0x5fc476510f83e2 0x444e0ea8fe2a223))) (q (q (w 0x217a88ac1cb1fc5 0x5f44fd422b8456 0x16c627a85b090bf 0x4165d081050215) (w 0x2282085cf270b81 0x17060d28bbb188e 0x81a4fdc1ef1df5 0x10ac4de4ba1834e)) (q (w 0x9a43864c478dfe 0xfc7c6470d8f72 0x239277dc5550ab2 0x2e32793c62309f2) (w 0x4ec5cb5117933a 0xe843df5119827e 0x447600c90b8a237 0x4112805d00b172d)))) (q (q (q (w 0xe0c8105045820e 0x447e6e482f90712 0x2c8442882651aa5 0x5c2024d539db2) (w 0x163a890c45f08b6 0x18440287f50a6a 0x2c9422d845f002e 0x35c5cb458f884a)) (q (w 0x402e164900aa247 0x2552892c873106d 0x1a6c49151278d36 0x1a6c46c5129925e) (w 0x24f2896c8e52257 0x261a897c93f0cfe 0x1a2c4aa5127a24e 0x1a2c48b51319306))) (q (q (w 0x1a2c46c491b9236 0xe94183513391c6 0x12423a4eb19d62 0x2fdc59d513588fe) (w 0x39e61a38e7897ef 0x20fc3fe90451a99 0x123a822c38317ce 0x3ffa89bc50b0a2e)) (q (w 0xbc43344fff8326 0x1d8474a51399596 0x44f62ee8b8ca277 0xcd289fc98b1259) (w 0x1542235141874a 0x23a28a1c66f0ce2 0xc441835145944a 0x2fc85c514783d2))))) (q (q (q (q (w 0x6360c68d10a293 0xb82508ca111589 0x20cc0d6883b0672 0x43c7b781df152e) (w 0xb24524880b05ee 0x18142ba8566958b 0x452e3ee8e889a23 0x1abc33a514d8756)) (q (w 0x1a345fc514f8876 0x45462d587ac97f3 0x19ba8a9c5710acd 0x1f9c70051558e2a) (w 0x28c65188546a2af 0x3572800c1cd2001 0x169c85c51598d86 0x456e3fb887b21b2))) (q (q (w 0x3d1208dc11b0659 0x126c36c515d8d3e 0x12fc3b38554a2bf 0x1a4c39c51619a9e) (w 0x1f5c69446938d8a 0xcc40a48128a2c7 0x33c018414981a2 0x3c1178253049e)) (q (w 0x380c37a846308d6 0x5243d9876f0ace 0x17e446e40cf81a2 0x18cc067856a88c7) (w 0x118c708862f0a42 0x1122067c5c50916 0xd1c5e751659c06 0x35442b3516781c2)))) (q (q (q (w 0x2374470869507ee 0x17e431784e511b2 0x33e2e2876f019e 0x41928b4c76f0de9) (w 0x24c05840cf819e 0x45b61898a06a2d7 0x45be3d9876f2215 0xf3c5bc8149140d)) (q (w 0x4a406890128293 0x1dbc4f986f5045e 0xc4c0a487b31b42 0x3c0898cb88293) (w 0x1dbc20a81c50062 0x4a41178333010e 0x329c11940878916 0xfdc43041c595b2))) (q (q (w 0x230447288e111a2 0x1dbc373906511b2 0x11240e283710f66 0x3406881270ade) (w 0x1ec0a48079010e 0x122c2468197032a 0x15c470885c50ee6 0x1f942ff80cf0aea)) (q (w 0x1b9c1b887b28293 0x15bc22481c5082b 0x21c00680d1024e 0x122c246852b00f2) (w 0x112203cc77300f6 0x3417e86c10ce2 0x1c9c09483e90ede 0x8b41178371056e))))))))) (q (q (q (q (q (q (q (q (w 0x49c0e28448810f 0x45ba093c48d001a 0x49c0e2c1290662 0x12342b1808715b2) (w 0x375c5df8ae90916 0x15d431a832b00f2 0x1f9470880cf0ae2 0x712043c5ff0b8a)) (q (w 0x21c2b7811105fe 0x122c03c8bbf1bae 0x33c2ba85711c22 0xcac2ff85c50c6a) (w 0x2b641f440798fca 0x45aa043cd0f0dce 0x3f401083a90012 0x442c37a808317a6))) (q (q (w 0x1dbc043852b1d3e 0x48c1b98df3024a 0x1dcc245848d00f2 0x33c2ba85711c22) (w 0x17fc2e287e50c6a 0x1e683388dd0292 0x313a043d06711b9 0x10dc2b340fd8c02)) (q (w 0x5263018904824f 0x43120e2c603207d 0xe9409643318222 0x4b6088830901a6) (w 0x31f21b8c3f7162d 0xf7419a452b87ee 0x238237ac3d513ca 0x1bc37688d906e2)))) (q (q (q (w 0x86433d825500ae 0xdc60db8f5b1cca 0x1bf4503d03d0f75 0x72c0f488e31026) (w 0xf941c08ad906e2 0x329e472877d0626 0x239265cc31313e5 0x399412a8da106e2)) (q (w 0x23a21b8c1b70626 0x136c3aa4ca7994e 0x18ac316848f0ad2 0x36843d985d10c4e) (w 0x1ec096812b0dea 0xc4c832853b0ee6 0x1e43cf80a70262 0xc0c65387e50656))) (q (q (w 0x2ba41f28ad906e2 0x4ac37a8bbf1182 0x32e400787e50656 0x14ec3b9807b025a) (w 0x1e7c053813120ca 0x2de2053c0790626 0xcac05383cf1aaa 0x17e446e83130fca)) (q (w 0x1df44b540a7a0ca 0x180c2ba8126825b 0x107437d86be824f 0xf3e1ee87b286e3) (w 0x3d54315c0f5001d 0x15d428484371a62 0x69453745098c06 0x234c40788d111c2))))) (q (q (q (q (w 0x166c05390650ee6 0x3a04469462d8baa 0x1bd646886bf91c2 0x242483287e5101e) (w 0x25ae053862d0ee6 0x1dcc48487e50de9 0x123a37ac0a70c5a 0x55476184b70292)) (q (w 0x37cc0ca86f501aa 0x1f94316896b06e6 0x1e820a4c08700f2 0x1dbc0a4462d8742) (w 0x15d43018d668293 0x1b941e78eb28deb 0x1744583876f17e6 0x1f9433d8509091e))) (q (q (w 0x5242ba80a700f2 0x1dbc35f43cf810e 0x174446887e5101e 0x1f9458381950ee6) (w 0x5242ba9065014e 0x123a053c087079e 0x52405383cf824e 0x3aaa03cc079010e)) (q (w 0x17fc06740a78592 0x1afe0708b968293 0x1efa4b5c39f1361 0x364a583c5eb0e06) (w 0x110433746878d0e 0x1b147a04bbf8e3e 0x13643e84ca78d9a 0x155226cc7db10b2)))) (q (q (q (w 0x3c6a5d2c9d1174a 0x20fa65cc34d067a 0x41b26aacdc318c6 0x1544114d678c0a) (w 0xd4c7c3405590b2 0xa241458c409b27 0x34e08880d28513 0x24e26d0c38b1c59)) (q (w 0x22ac36e4dd7800e 0x179c4c646dd908a 0x3a061a48f28931b 0x3aae3ca879314e9) (w 0x1cda794c1b70431 0x33408b4f5b9efa 0x14cc2f88b8c9f0f 0x1d948ac8652a027))) (q (q (w 0xd2417382e3033a 0x41b63b38feaa07f 0x182c885c609091d 0x21bc121883aa2b3) (w 0x81a121c431178e 0x31b60d08c6d0476 0x22b417c82cf1075 0x1e0c121870f18ce)) (q (w 0x31c7e14243800e 0x3e4417982f50072 0x7543c18df72092 0x45ae1a483c29f87) (w 0x38f28b7c3812061 0xea8b8c5330b06 0x1cd4890403b8932 0x127c7b051738d8a)))))) (q (q (q (q (q (w 0x45de3028ecaa2eb 0x1ec28bcc2990d25 0xfbc324854d0b36 0x353c210845aa2f7) (w 0x382e2e98e0a9a9f 0xa828bec4c513e1 0x36c82b484b9096 0x76c2148668a0af)) (q (w 0x14c42a3517f8f1a 0x460e2249152a303 0x461630d81650c49 0x11228c3c4490add) (w 0x1734582444989a6 0x38346b28aca960b 0x2a3c2a34acb8dfa 0x46262f6861a9acb))) (q (q (w 0x331261ccc39053d 0x1b2c4cc518b872e 0x3344218518d87e2 0x19946a1866299a3) (w 0x348e2cf8d229a87 0x2cba8c7c5ab1511 0xe7c76a51918c0a 0x12342ff91829dab)) (q (w 0x464e3618a54a307 0x46562dc8a8f15a5 0x192a8cbc2df1629 0x152c3b3859b141e) (w 0x1eaa507cfeb066e 0x466636186f71a12 0x2aa28c6c5b52319 0x21c46a1519b8f22)))) (q (q (q (w 0x1a24889519d90f6 0xd4c0d58676a227 0xfdc057519f9572 0xd5c4e489f0815f) (w 0xd0e2dd85a70686 0x19e433781e90d81 0x14cc8028554a343 0x13e42ef861aa347)) (q (w 0x469e3018e02a34b 0x37728d4c5ff1c05 0x1d8c2ad51ab8fb6 0x79c10c51ad8eb6) (w 0x1f5c06751af8622 0x46c628c8478819f 0x211453a83570f55 0x1f9c2938f9ca367))) (q (q (w 0x46d63b18a6c9f3b 0xc3c5b880511659 0x3d9c1a18b10a36f 0xd0e362879114aa) (w 0x1ec28dcc5b91799 0x2ab45dd51bb869e 0x3f5e14b8fd6955b 0x63e0c78c5d1f45)) (q (w 0x21da4e1c9c30a89 0x16bc3124c5d883e 0x11048aa51bd89de 0x2ec26b80b0a2ab) (w 0xaae1558aea89af 0x45aa7fdc2991ff5 0x1d9458851bf8532 0x470e4328400a383))))) (q (q (q (q (w 0x159a8e2c2c91c39 0x123a8e3c66f09be 0x2b7a8e4c5d70b92 0x5fc3124adf8882) (w 0x173460051cb9202 0x90411d83ca9803 0x473e1c089b0a39b 0x53224ec3130939)) (q (w 0x4ba8e8c0cd01a2 0x16560aa812f8b2a 0x11e28e9c3412001 0x1ec28eac43f00ce) (w 0x14128ebc3570d9a 0x1416312861f097e 0xdf60a7837d02a9 0x37ba8ecc4930809))) (q (q (w 0x17fc2b54def89d2 0x477621d90aca3b7 0x477e11c823705cd 0x31ea6fdc1811bf5) (w 0x332431251e18fb6 0x1ba462251e38b56 0x1b843598758a3cb 0x47a624c8f60a3cf)) (q (w 0x1f3213fc27f0125 0x1c0c5f44add95ba 0x2ff4639919ca3d7 0x3de00480f698e7) (w 0x35aa8cec1930c71 0x47b631986390bfe 0x2b2a8f7c41d1379 0x357a565c6690396)))) (q (q (q (w 0x15c48f68b0b1802 0x1d3c15687289803 0x366411b8dc09abf 0x3bc41f24dc18d92) (w 0x2bac1f44ef18f9a 0x47c61679000a3db 0x1d628dad1b50f51 0xa4439f4d5f9abe)) (q (w 0x1bec4e851f38d3e 0x2c041558b26a3eb 0x3f5459985548557 0x90a580c5fb0f02) (w 0x145c6bb4b279f86 0x35de8b28d569667 0x111a13fc4e104fd 0x123a223c85900aa))) (q (q (w 0x400417c44e19e2a 0x37727e1c76b0a62 0x2f4c05851658fba 0x267e269899ea3ef) (w 0x4482683c38d1a0d 0x18ec60e51f990ca 0x319e6338d4ca3f7 0x2e126a6c5ef1af5)) (q (w 0x1bec6a14d7b8036 0x15146bd85469a87 0x47f620e86629af7 0x10ec35382790ce9) (w 0x458a391c7230e4e 0xb3c19647278c0a 0x31ce5f88c72a2c7 0x382629286b71c11))))))) (q (q (q (q (q (q (w 0x3d328ffceb31a35 0x182c6254f4d8586 0x642a44c4b8e32 0x2a620d9c1b307f2) (w 0x1a948aa4a9987e2 0x1c3638687bca2ab 0x1ee4900c4c708b5 0x10d2901c5eb09ce)) (q (w 0x481622d84610072 0x481e2f584e70c35 0xc843d483271fa9 0xc9e3c88b29136e) (w 0x15b27b8c6a91ee1 0x4441855209888a 0xb0c3f39034a417 0x48362f189f0a06b))) (q (q (w 0x15a27e7cfb51f9d 0x3c479651fda3fa 0x484611e8650a41f 0x3da909c1cb16d9) (w 0x180c24740f7801a 0x30d41e452158bfe 0x8e41e45217a052 0x32263ee8c88a433)) (q (w 0x486e2078c551959 0x105a90ec6911c31 0x3faa015c02b0962 0x20061fb86c51002) (w 0x329a90fc045001d 0x1eb43d8876118ce 0x1e0c3428b9701ae 0x4582910c3550592)))) (q (q (q (w 0x91c1385161897a 0x14d47f84247865e 0x1d946c942718a66 0x358c186522394d2) (w 0x358e35681e90ce6 0x2352096c7810259 0x9a453b522595fa 0x422c6d5870d21de)) (q (w 0x29de3c387910be2 0x1282845c0170801 0x12862ab85550ece 0x489e1c783850ff5) (w 0x48a648986a112a9 0x430a915cabf11ad 0x14747b450c3888a 0x48b600388dc9ed3))) (q (q (w 0x234447282990e71 0x2d560898b54a45f 0x2322918c46311b5 0x18a43e652338302) (w 0xa425c46298fa6 0x7c42218df48053 0x293e1fb8a4e8887 0xf1e29785a3078d)) (q (w 0x195c47181e91749 0x14b433d85551faa 0x28ca32bc781000e 0x97c39784cb0b06) (w 0x1df41e189ef0f76 0x26dc3c88d5d093e 0x145c23f4df58692 0x27c291bc407246b))))) (q (q (q (q (w 0xf143d8825b092e 0x48e66e18c630796 0x4de2199125026d 0x1eac44c849f137d) (w 0x160c3c8877d136e 0x2ca426587910f5a 0x38e44de489993c6 0x37524dfc77f16da)) (q (w 0x167c7914dd58326 0x38e6790861f0c46 0x2c8e3b08b230fa5 0x1ff452a83f50dad) (w 0x1c2457c88430076 0xf0c11d87aa87eb 0x197443646d7869a 0x17c41fa8551059e))) (q (q (w 0x1094594880b17ee 0xfd22a8c77d164a 0x1edc7d18b8d0a66 0x10945928551072e) (w 0xfec22d43f58efa 0x21dc66f84c10db2 0x295424b8e8c8aa3 0xb543fb465d8076)) (q (w 0x14d44f885510982 0x27442ab85550a66 0x211441f8f1b1156 0x9a44e842d59086) (w 0x1f6482945519b56 0x33e30080ce8f6f 0x43d25fbc3a922d9 0x175484e4dab8b9a)))) (q (q (q (w 0x3c8e3c78fa29d1b 0x366a0e2c5750389 0x1ac45994d9b8f12 0x3e8e2ba91dc9667) (w 0x1bba829c7892315 0x1e3c60646ef8bb2 0x311e3c58c46981b 0x471a6bac6951ae9)) (q (w 0x10409b509d8882 0x1a0e3418c6c826f 0x4582636c68f1ae1 0xfdc4e150f58f16) (w 0x40ae3c2902a9387 0x420a7a7c78d1e9d 0x1e3489c50838fc6 0x136602a84d8a24b))) (q (q (w 0x2a7a633c78d18cd 0x1a3c1a14a9f8f0e 0xa261448f2e8687 0x1b3a399c73322e5) (w 0x1e3c562469f8d3e 0x163e3c5858e8d9f 0x27a2562c78b2089 0x1a2c4c04f2f81d6)) (q (w 0x19fc4bd504592a6 0x279474751399302 0x7a48a383a515b2 0x458629091e09d1f) (w 0x45b6491868b1259 0x1ddc8b9ca05000d 0x5cc08380aaa317 0x40463a88d50592)))))) (q (q (q (q (q (w 0x1c409863f0a5a 0x2e140008f8c98eb 0x31d47268b3f098a 0x204c46985a30caa) (w 0x1264502863f11ce 0x1c07489f90a8e 0x354226852d0bf2 0x1ee8c5853b00f6)) (q (w 0x32c405816d1e45 0xb2473980ab020e 0x281446989c70c7e 0x35403d80070a5a) (w 0x11341dc81f92316 0x2ae2fc88e680f7 0x6743d291990ca5 0x23540ca89d3172e))) (q (q (w 0x2cdc50288cf11a6 0x151c1f7859b0156 0x1c33d85f90a92 0x5b6296918b00f6) (w 0x38c164810d132d 0x239434288d301b6 0x11340b688d5000e 0x9f4183416da316)) (q (w 0x23844718c7583d2 0x23940c4868f0d0a 0x31d20c4c313101e 0x204c18981e9165a) (w 0x54263ac00702da 0xc1c0ca808f07a2 0x7a4789800f01a2 0x2ebc59b8a19143e)))) (q (q (q (w 0x166c1898c75175a 0x1ec0b681890a8e 0x14b400385f92316 0x12740db8ad8811f) (w 0x1bc0a18baf196a 0x17e40b68313011e 0x1c763807b000e 0x18f43618e2280f7)) (q (w 0xd241f785430b1a 0x1bdc7af837c811f 0x4048b7830c8287 0x7a420e855b0aaa) (w 0x227446a416d9cd6 0x235c1a4816d0313 0x1ec76b80ab0a5a 0x281400388130f02))) (q (q (w 0x1ddc469407b800e 0x1ee8b9807b02db 0x235446987911b99 0x14b42fc878111ce) (w 0x1bde2fb8850893b 0x123c32b902d0b02 0x39ac47384390f22 0x228c44085f9093a)) (q (w 0x18fc39581f90d46 0x1c22687770caa 0x224250cc07b168a 0x286447491ab1bb6) (w 0x1c33d807b168a 0x195c81686f69123 0x239c4748791093a 0x17c432b46f78bf2))))) (q (q (q (q (w 0x239c47486f7093a 0x83c411449d8bf2 0x19ec448849d23c2 0x1a8c45188810a42) (w 0x1c03d872b03f2 0x1ddc32a863f089a 0xe04080830c893b 0x2d1232bc9e31c9a)) (q (w 0x4502014c6e10052 0x2aa351caeb024a 0x1c33d852d1602 0x22062fd8efa8def) (w 0x41e47e88d4719e1 0x120e29684830b46 0x3f2a448cdf90a8d 0x166c2e988910e26))) (q (q (w 0x123c20486e10052 0x19ec29687771bb2 0x127403d8521000e 0x1f6c87240298dee) (w 0x1ec01488e9093b 0x41c46bd40298dee 0x233c3c885b9205a 0x14b42fc878111ce)) (q (w 0x224687588e88def 0x5b2451c5c722ad 0x148445188cf16f6 0x19647264a198c02) (w 0x238c003810d1546 0xa44488a1911ae 0x17e4473852d00f6 0x3ebc31a489191aa)))) (q (q (q (w 0x241a50cc3c902f2 0xfbc50c893f0d1a 0xa0415a82450ca6 0xe0450486e31b7a) (w 0x1f6c07e86010f9e 0x23a2483c5210cf6 0x160431f844d0dee 0x1ec0148891120e)) (q (w 0x48aa37bc0070a5a 0x2afc4e34a19934e 0x1c34682eb1432 0x14b448386f711d2) (w 0x1ec014889111ce 0x220237bc0070bf2 0x28663c8902d20e2 0x241c47386f71306))) (q (q (w 0x14b42fc80070f02 0x1604014807b089a 0x32e484746f79122 0x224c384884f15f2) (w 0x1b0c7ee489190ee 0x241e51189d09127 0x104423c4a238bf6 0x2cde504830688f3)) (q (w 0x235446991c511ad 0x2d140de819d057e 0x31d63ed88e8975b 0x43544744cb580f6) (w 0x1ec003867b1666 0xf2265cccb50dee 0x181c3e883810302 0x123c46b88c10e32)))))))) (q (q (q (q (q (q (q (w 0xafc1608bad11d2 0x1bdc03d8cb90502 0x2eb64688cb50156 0xafc2fd91f5085d) (w 0x1b5c4484cb58fce 0x32d446b8dff071a 0x41c446a88e311a2 0x2eb43c88483205a)) (q (w 0x1cac226852d0f02 0x2ac014863f00f6 0x224601480072046 0x123a014c02911c5) (w 0x36f438c8245168a 0x91629086e314c6 0xc1a5d6c67b19da 0x2d14599820f0426))) (q (q (w 0x28244688bad115e 0x1ec33d88e9048a 0xa434688910dee 0xa603d8c75000e) (w 0x41c42fd89071df5 0xa43c88483205a 0x113429680070f02 0x2ac31f807b0e56)) (q (w 0x120c3238cf08053 0x83e00385a31fa2 0x84e003802916bd 0x235c0c089eb0f99) (w 0x38241408d731182 0x148438987db23c2 0x83c32a8880848b 0x1cac01488e11a92)))) (q (q (q (w 0x84c12288e920e2 0x14b42fc88e700f6 0x1c33d844d0f02 0xa601480071d7e) (w 0x298a03dcd7323c1 0x19ec389849d1ad6 0x26ec3e742138fb6 0x94300821d0446)) (q (w 0x146c20b8009091e 0xb4c0dc87590a1e 0x364477b82b50dc6 0x84e3ed867b0426) (w 0xd24122c7771235 0x24fc46681810796 0x479c14082bf0582 0x3bdc4c0848f0a36))) (q (q (w 0x136448444179b22 0x245a26cc7131ac6 0xf2c1a486f78eee 0xb0449a88c50302) (w 0x146c8f38281057e 0x105c3458953091e 0x180426c8d911dee 0x153c6768a090c0e)) (q (w 0xa410987db0bf2 0x45b220bc53b000e 0x136601480071b1e 0x13642238d8f1755) (w 0xa42a785dd0c0e 0x1f2a26cc417000e 0x23ea448c4d90fb6 0x250a457c8f10d16))))) (q (q (q (q (w 0x1c457889d16f6 0x3c6244ec52d0bf2 0x227412248c58b8e 0x105c8b68ef7118a) (w 0x13648d58719091e 0x224438d82331336 0x1c014853b0426 0x22462bd862e848b)) (q (w 0x13643ed82450f9d 0x146c2a78890848b 0x14ec26c82450fb6 0x3844e948918052) (w 0x194c0ce81bd1236 0x22442e984ad115e 0x3bdc8b682450dc2 0x105c26c91ab1b22))) (q (q (w 0x91601480070cf6 0x105e4a9869b1309 0xa4895824511c9 0x1f7c7004245800e) (w 0x2d5c57e912889b3 0x397c33d890f0a9e 0x224600385f9082e 0x2e9242ac8550ed9)) (q (w 0x22be0f5889d8bf6 0x397c20b91271122 0x14b42fc8781121e 0x195a20bc0070cf6) (w 0x39ac79a841d0df6 0x16fc72c89f89123 0x17c44488923090e 0x14b45d2902d20e2)))) (q (q (q (w 0xb343b280070cf6 0xcc2fc88e70f02 0x195c473489183d6 0x39ac79a841d0df6) (w 0x17c443b46578bf2 0x1db44458f6b174a 0x248c4988791205a 0x1e0447488910cae)) (q (w 0x1c33d852d0bf2 0x16240f5863f0caa 0x9144748029048a 0x247c44e891c8caf) (w 0x1e040f587770cae 0x1c33d852d0bf2 0x1a844884657848a 0x1ddc481489192a6))) (q (q (w 0x2c0237bc6f70d42 0x14b42fc88910cf6 0x48a40148657000e 0x91401480070cae) (w 0x2ecc4578ba68caf 0x17e43c086571212 0xa4003867b0a5a 0x83c4404657848a)) (q (w 0x40b432a84170e56 0x9145d390710f22 0xa42fc80071766 0x1b62440c7810a5a) (w 0x456c4558a551cce 0x1e4407180db1cb2 0x215406385be913b 0x151c22885a31c9a)))))) (q (q (q (q (q (w 0x40b4296878113f2 0x2382457c0070d2a 0x220600388810d2a 0xf063c0852d0781) (w 0x120e4aa84831431 0x1cac29687810782 0x19540148245082e 0x22ba1e0c8810c7e)) (q (w 0x1e0429690710f22 0x231612288e8915f 0x227437b8b5711a9 0x19ec2a78afd115e) (w 0x1c31f86550e56 0x1e44816852d20e2 0xf0432b88c50f02 0xa412284171102))) (q (q (w 0x1cac29687810906 0x19540148245082e 0x26221e0c8810c7e 0x2d5c49882450b12) (w 0x19ec014854f1122 0x17e41e08657000e 0x1c34588e28783 0x288c4a744838782)) (q (w 0xf0489890450906 0x17e42968029048a 0x2902122c781000e 0xf061a98fdd047e) (w 0x29d48d985bd14a9 0x213c44784870f22 0x3c54204848e8907 0x1eb22c4cfa322aa)))) (q (q (q (w 0x123a32bc7930b06 0x13bc80f46f78a1e 0x8c43928f7a9103 0x4448c3488f845e) (w 0xc3c38b4891801a 0x24dc12289388e2f 0x22be62d8206913b 0x9a439684c11999)) (q (w 0x2ca47ea861b15f2 0xc8c19082f6918b 0x240e35389cc8647 0x265a484c6051c05) (w 0x149c68e490f8cb2 0x17e43b8895a922f 0x4ec4db491b92ce 0x12fc7ea413b8272))) (q (q (w 0xd2481b491d8982 0x265e089830c923f 0x26ee13082690cd1 0x273622f91d908b9) (w 0xb8a4f5c59b1a11 0x27e616482f7169a 0x2bc4185866b03e9 0x1a647c4466b8aca)) (q (w 0x11d42568d269433 0x1a263448b68895b 0x15b4862822d0cd5 0x288e2e78dd28cd7) (w 0x3882578ce0b1a35 0x2a640c74b0180de 0x202c7268659026e 0x1e0429681071dda))))) (q (q (q (q (w 0x6fc1114137800e 0x19667198858831f 0x824103829b1e79 0x2b166a58ac4968b) (w 0x2b725a6c4092361 0x43044e94add8756 0x1f7463d4b579482 0x2bec5b3855696d3)) (q (w 0x2bee21285e7222e 0x16fa5b3c5ed10ed 0x152c2a3852f0a62 0x754411898096f7) (w 0x19fc63e4ba58396 0x3fac24f8bc6974f 0x2f1a5d6c3f70a96 0x16d461f4bb39fea))) (q (q (w 0x34f45d94c5b8b46 0x29b25d9c6990ece 0x31d669e85b50ece 0x3ca263dc1e91d61) (w 0x31f61d28ad913ca 0x94e12984b70df1 0x12de3698fb51fb9 0x3e5265ac5e70aa1)) (q (w 0x132439e4cb989fe 0x1f6c76e4d098c36 0x2f0e4278bc29a3b 0x155269ec78720e1) (w 0x348c5eb4d47a132 0x107c64f4d638d8a 0x1e3c55382f6993f 0x104e209854c954f)))) (q (q (q (w 0xaba5aecb5d1b59 0x2fa43d442af8576 0x1044037847e9ad7 0x34860378d209b1f) (w 0x1f4a6c8c5ed13e1 0x1b647e84ddb8e4a 0x27c26fcc8ab090e 0x14c40724e019ff2)) (q (w 0x38863b3864c9c13 0x1f4a711c7df01f9 0x952336c56f0cda 0x40f43d44e338056) (w 0xf2436c825904be 0x370c4f8838f1a76 0x21dc454877f1946 0x370e2d585a49a77))) (q (q (w 0x121a758c59b2325 0x48e43124ed7a1ea 0x3ca62d9834f1def 0x19a612c825f0cd1) (w 0x16bc30d84970f51 0x22e3f1808a9ebf 0x14647b5c085016d 0x63e037818e9f13)) (q (w 0x1f7c07482ab15b9 0x39340c58f0881d3 0xbe468a86668557 0x1fea56ec76b0ece) (w 0x6c2014f8d8712 0x21945eb8cf11b8e 0x18946928d55108a 0x33c608f8bfd0c3e))))))) (q (q (q (q (q (q (w 0x34963cc839722c5 0xa7a6aac6cd23e5 0x1b843a9429f8142 0x3ca60c58f289b8f) (w 0x2bc27cac48d1a51 0x8ec61c4af18aea 0x13a61cc7370e7a 0x1304729404f89ba)) (q (w 0x2e5c4ce87b906a2 0x152c3b1852f0926 0x186c3be80e114ae 0x8e482044938b5a) (w 0x2f5460a8f210c46 0xf245cd8d4d186a 0x22ba26ec393030a 0xd545cb48af839a))) (q (q (w 0x234a7d7c0e11a9b 0x3ae44b34fcb951a 0x1484355807aa03f 0x29ee24c8a7a80f7) (w 0x123a81bc77111cd 0x2f0a820d1a9234e 0x7547a750458036 0xda415b83e89e9f)) (q (w 0x257e2d6895ea11f 0x332a509c7e11425 0x1eec26589f10f42 0xa2c66550c19326) (w 0x13e478350d593e2 0x4396904800e9e0f 0x104a385c70b15a1 0xb448f84ad18b9a)))) (q (q (q (w 0x179c8388efaa1d7 0x445e3048f94a0e3 0x7da893d15f0a95 0x5a43a8512984ea) (w 0x3d7c72941698eb2 0x44ae3c883c11652 0x27d2136cc0b04d9 0x30ba091c6090246)) (q (w 0x173c3194c2f8682 0x9846ca45cf832a 0x44c617c82f70646 0x35128b1c59b1559) (w 0x1ec4324916d8936 0x38c2a28e6f0c7a 0x16ac8a88aaf0ec6 0x438c2a6516f8592))) (q (q (w 0x3512871c59b0f4e 0x2a242a5801d0c92 0x98451e4d4593a6 0xb243c189b105f2) (w 0x45ce080896a947b 0x382a8c3c6090ad5 0x17344f4518b9f42 0x15742588ce893d3)) (q (w 0xcd2017c2e9005e 0x2eba2aec2331336 0xc3c33d8bf31d1e 0x33a6299859097e7) (w 0x3e7a747c30f11a5 0x1aec23f4f9f859a 0x2b447c080210876 0x103c2ba85150b9a))))) (q (q (q (q (w 0xc4c3578c7a8d77 0x348458086f8a327 0xafc35b8dbd031e 0x14843f380790626) (w 0x2c063028cec831f 0x23a2690c37f1b59 0x1b0c8ccc8e71fba 0x34844d486270972)) (q (w 0x1aac00f87f9066e 0x123c07a840b0526 0x148430185ff0aca 0x2c0456c8575031e) (w 0x1e43f389a7218a 0x26a625986f88c4f 0x36f43aa86ab16b9 0x2d7629087e707ba))) (q (q (w 0x469e355843b01e9 0x148428487290ead 0x7148a985daa357 0x122424681c58c06) (w 0x138a2edc7291436 0x236a271c4370c06 0xc406a88e71512 0x1194237859b0b86)) (q (w 0x123c2ff8ae10c5e 0x1ba4129824f09c6 0x46ac2ed87550d86 0x2b641d583a90122) (w 0x2c743fc819707aa 0x1e44d387e70012 0x15d40c78521234e 0x9442ed87548063)))) (q (q (q (w 0x1e456c83a9079a 0x36b2048c5210fce 0x2d741f543cd855a 0x189c6e8446f8fce) (w 0x1e43f382511352 0x2441e6846e84a3 0x1ddc69043cd934e 0x1e43fc83cd04a2)) (q (w 0x14848d38ae9134e 0x9463f38575031e 0x343c8d586b10061 0x9441d283a90122) (w 0x469c3f389a715d2 0x233a018c5210aea 0x4664473809186aa 0xf361aa8fdc84a3))) (q (q (w 0x2c2c237ca7d0c71 0x138e3f38195161a 0x239c4678f7911b5 0xd544db88e88bb7) (w 0x239c4698627919e 0x15d4271859b00f2 0x418c48947778a42 0x226c4bd4a1b921a)) (q (w 0x417447549119222 0x286e50d88eb879a 0x2b544c191ef12f9 0x12e437d801f1faa) (w 0x37442ee8f5d0eaa 0x469c599890d0816 0x288200fc5210aea 0x23ac47d88f905be)))))) (q (q (w 0x1b0c47483cd1fba 0x469c599890d003e 0x123c47385210aea 0x63c3bb8dd10bfe) (w 0x14842ba84e311a6 0xc43f3830f00f2 0x123421b81c4803f 0x189c47341c58912)) (w 0x7c1f086390b36 0x714018830f11a6 0x1f9c290857509c6 0x1f80f2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,6980034645),(15,628946386039608178659586138245),(20,123708547719253),(21,116561655931021),(22,6789194545579406041221),(23,59546533420554049622876308),(24,596755108945911896727885373573),(29,468425493705203782),(39,126457260597391),(42,1148550411634647175),(60,139103321989303),(61,9408924972110761763009),(62,32644391690834856225513489),(63,29140413980717),(67,2072790),(69,76473450290568017609179296),(70,69823436013043914066395305),(71,574473393843658247406673633301),(72,85770296074293),(75,9371648620262064889941),(76,9372026980913873535142),(77,31435023117832311015792677),(78,69827377356839),(79,1157565304919687264),(81,563009332753956893),(82,139654956302436),(83,30240126844950),(84,292187097019033137788999819302),(85,8322211925),(86,1153061707239252167),(87,309517654655852341341196984373),(96,68726724984883),(103,1148557008301678808),(105,968374535534575763),(116,631421963886624947013768446109),(118,117110136283270),(122,8560262142083443769477),(123,98966516703367),(124,116558702747783),(125,495452590638030889),(126,9445881507354026451127),(127,572019281996062790),(130,14647246270964299276292),(133,37480131907821365579317276),(141,4501284810151336230941),(142,2878034374362090676251),(143,508942495712141344),(145,631415919036265033522105000068),(147,123709488226505),(150,17047404663),(151,121508518387858),(153,1135037413527691436),(154,382836208453361669),(155,29319661241972435919896595),(157,572025874367619093),(160,77380144799411771631214737),(161,5111761502976050173715964948095124),(163,66498963579883003948712076),(164,9445872500154771898583),(177,9408924972108949561510),(179,563000536124137532),(180,5192925804921273141655914646208686),(182,1876020),(183,5111761501465224958596606862622853),(185,391858251249393671),(196,100061397131317),(198,436900845800923153),(199,596755108982805384875237253253),(217,722987209224468274106188791845),(224,828761848849604741),(225,307043285734533586578026397724),(226,77380550627777544346738844),(227,544749234551770163685759361172),(231,1148524020670898357),(238,17531416839961858464342022),(263,4612190471619271630920),(264,126455716831369),(265,77077913344502615705493609),(277,175375997321260),(289,6328005190341644090209328331171402469522257495628826456408068),(290,15100207189),(291,12819341489),(293,6383316631413488566420),(294,1015908),(296,1144052854287073333),(297,138554371768461),(302,68726725247027),(305,9445881489759290073248),(307,531454995955310607),(309,1148550411030372406),(310,38387453335714109019439118),(312,2292127711867563191954186176897030),(318,76775645023141754001875113),(319,16040190086),(324,2271852729299684337516471925555249),(327,35667148993257142550298631),(329,68010047270111171421732997),(335,752686888506613150203798364169),(339,102266461036689),(341,16118654228998587932967902911433711620),(343,132503634845841),(361,1085493417432424617),(362,1416267480898479016711382067193867056277995564),(375,4058752127206894788649),(377,34088551759894),(381,2576168112700791985351292166348844),(401,531458295094239254),(402,132503634845865),(403,38388006882171850487922716),(404,9335137994716076318877),(405,9445872482560169549984),(408,7932969247590541787283),(413,1148557008100139191),(417,4686036009554417590301),(421,70126220825214540153864254),(430,37478951172067865758367772),(432,633902378027517761154866208951),(433,99515802632220),(434,103915996954781),(435,139100905914525),(438,139101174472756),(440,72544146260428394725236807),(445,7084410015749225414812),(446,5111711971772587458231506138464396),(447,1135011022027219100),(475,139650796011693),(478,77078356079876674463203382),(480,572025875844210733),(483,563001636575420442),(486,572025879400980509),(487,1013429777355866313),(495,9408978994412817670304),(499,105015239254048),(506,2576175538225112369901912153579564),(521,8117540287063461625989),(522,9445872508950931841197),(523,1144046260169924693),(524,544758907139040309621623595156),(525,4706083592785844875715963922743428),(535,77380144857960215047700649),(545,1148544912465518727),(547,77077913371533560258347208),(548,1035942826683719814),(553,797212457570738214),(561,16980295765),(563,8707894637619850805385),(567,633893310235221331659340382365),(572,70126147083293487807922309),(573,238715522013962260),(577,21104030014089462360109902238228889646),(579,224306412503116),(585,38386973864499873858363421),(586,307038147283241843596432998420),(590,1148550411634614491),(592,5963320608758734217031109208096808),(593,4169419074803425943564),(596,9445818464106941358256),(598,574473095154568256077478568134),(603,4686036001857030864941),(609,436900846203305999),(612,140200484135007),(614,8892235968219517862033),(615,38387453479846891496267846),(619,7637744768020833730696),(620,77077323035185856701276317),(622,572022030372421697),(624,8523409190181297291465),(625,72846082639510308046512285),(633,4612140924325849178129),(640,1148550411029315638),(642,831929559901807477600748306448),(644,8560302678328783478967),(661,3984965150914137202761),(668,1751951388109856789),(680,4686036009553142407215),(683,51682885550102),(686,9408708775685725192346),(700,1085495069048692902),(706,33853944789819433645621292),(708,8892371100951109099721),(710,563009333223759925),(711,257522661221307970811783872528),(714,465521675725580317569332691084),(720,53332421115933),(722,53332488675393),(728,508960089374457885),(731,4685981960860726730799),(735,27203967239142594794635270),(736,2109620688057955812204622354128902),(743,77379554490087315307241629),(749,138552693456949),(764,16979255381),(774,123160269340877),(775,1144037465621381275),(782,292763115857379348),(788,1148548761964454078),(789,70125667467947571359662214),(790,572024230805119023),(798,563000534983155748),(800,15089819474207067652100),(801,309520677154868823049275588645),(811,68725852823612),(812,631422266339602872852506402898),(814,4686036001855420047430),(820,4353900032386247565359),(821,4726353624198287716819880534933654),(822,77077544396111991228653718),(827,67623992074276),(830,572025879535558743),(833,463926289976598566),(835,4169428079254102941764),(836,4685981960860659482665),(841,4612194985665198686249),(847,980486898678163469707078221865),(849,8080543201829485658269),(861,4868342873544325447806714555728005),(863,382838957366747165),(871,2069055869756940962659333069717544),(875,563017027993190445),(878,37480722248663321169739820),(887,9445872489157440684189),(890,9445746393866841956512),(891,1085491219885859020),(901,38387748713329811161595974),(902,906210496653208166023113195598),(904,38085258954455229361668140),(907,869295345544560806),(913,76775645059170552631640265),(915,77078356133924276428005582),(921,6571810230749138735093132105924657),(925,8523301086745326813319),(943,69825297104947),(973,9408979015306290380975),(974,21103888014941431711428382064067837990),(976,4686022498755535159343),(983,2028401911310838193864330094723078),(987,1148557007093506231),(991,69826371108926),(992,1153061707239137452),(1016,213856219611140),(1017,436895898602283028),(1018,216055242866692),(1019,218254266122244),(1020,633894820470041541673427067048),(1021,213858904293420),(1022,222652312633348),(1023,224851335888900),(1024,37783101295547712356818964),(1027,3837386693624248025165),(1028,3350793),(1029,47832917008403),(1030,1819489987679658030),(1031,98966516178965),(1032,4169450606598088564777),(1033,16108011625),(1035,3252501),(1036,1153061707239112815),(1037,3350805),(1038,418870503634346005),(1039,3318043),(1040,10773389486384832880644),(1041,1148550411634647206),(1042,490925348289396781),(1044,2400521),(1045,3252517),(1046,106115288703030),(1047,3350821),(1048,5132046386948807711423298992128176),(1050,3252519),(1052,77380144848953015792959657),(1053,216057927548972),(1054,14646976032994075500562),(1055,217707194990636),(1056,1319623416538112078),(1057,222105241501740),(1058,224854020571180),(1061,119687788433222472697184272),(1062,19608222563472465689554106493138509868),(1063,213861052039244),(1064,216060075294796),(1065,37480242601799905253621788),(1066,2474746156326073295823278390738994),(1067,7121258459652959666230),(1068,1148550411634647238),(1069,3350845),(1070,7423673909982550660257605707481129),(1071,35737685065757),(1072,508946894631018513),(1074,3252549),(1075,1148550411499913318),(1076,3318085),(1078,4612217497064990793783),(1080,3252551),(1081,3318087),(1083,222657145061452),(1084,14647120165776485146642),(1085,217709342736460),(1086,218259904036963),(1087,224307217989731),(1088,436895898267099168),(1089,14315123785353289572356),(1091,3318097),(1092,58337681405931764137042065),(1093,222108194734179),(1094,77076068480927015890034836),(1095,77077876473537964384149687),(1096,69521425950597087592112275),(1097,130300651741244),(1099,3726625148993387438100),(1100,38388006963242141405921340),(1101,3984965149811403989012),(1102,1013427578131185728),(1103,3984965149812410720297),(1104,3837377668281373466665),(1105,72846082666534104833990813),(1111,35667148849124362691092516),(1114,959377234770149510),(1115,1134992872366907445),(1116,125357748199465),(1117,18135842856281024290144260),(1118,18135842856281025699545094),(1119,72846230253995843654844549),(1121,85771571437601),(1122,21104030004186244424891751680094715948),(1141,4624805384638573745406933467570196),(1153,1040457422434017446),(1154,76473450434700800018735264),(1155,314474553264254082973572980818),(1156,1148541614534877319),(1157,1144040760464621673),(1158,126459139391593),(1159,142933051185431416751246910027424254279684),(1160,623990694770214206912927801364),(1162,9664208929),(1163,72846082454832482526281868),(1164,633902377621486702610177392800),(1165,139103657705574),(1166,69827377635407),(1167,562985691710398481),(1184,1157494381789184064),(1199,9298113844446847803421),(1205,572022027553513494),(1221,35738154885149),(1222,4685981958111478079561),(1223,463924093772251215),(1224,6936804533563372576901),(1225,572025880072405054),(1226,69827377741879),(1227,968378385771577479),(1228,563009333223923780),(1229,140200686117036),(1230,69825297276990),(1231,1148536666665394383),(1232,35667149065308140458000406),(1233,463922444504735766),(1234,69827377766455),(1235,8892344059559383851165),(1236,1135037413527888044),(1237,572024230469492798),(1238,67624126308374),(1239,423386197889835030),(1240,531458844581601302),(1241,47832917008437),(1242,37783101313563761207640132),(1243,69827377725500),(1244,1013428127551529110),(1245,4353900032386247680047),(1246,4353927054535982620742),(1247,906210194052755325548975734854),(1248,508967237945262128),(1249,3837377681477190885412),(1250,4686022498752313917487),(1251,101709120978984),(1252,38387896309805347112812591),(1253,459414445824065576),(1254,802216581217963555740656402436),(1255,1040450275608436886),(1256,572025880072536158),(1257,30240126828564),(1258,574473998380395573308752715798),(1259,77380144655278989490192553),(1260,131400163139639),(1261,896317493198602372),(1262,572025880072536126),(1263,572024229194113079),(1264,1035953273654026336),(1265,69827377872958),(1266,106115355779241),(1267,30240126607365),(1268,8302007727800557576340),(1269,5903665250101810143293),(1270,9445872508951536042172),(1271,69827176415294),(1272,3320765255823988736044),(1273,968375087236718727),(1274,968384434159108228),(1275,4169459615997977010213),(1276,5192774759006482977148132640604180),(1277,9408884439712303341743),(1278,8560262140434176327816),(1279,9445872508950931939516),(1280,9445872508949925167261),(1281,7969952819276588228755),(1282,16107995241),(1283,38387748699819012279222310),(1284,140200551833772),(1285,125352715100269),(1286,468430992873914404),(1287,5192923287630503966078948222672916),(1288,314472437459597811936282525732),(1289,76473450434700799750308045),(1290,46733808001044),(1291,572019281996005438),(1292,3726571094802407170056),(1293,42207654384931357403397762142444101652),(1294,72846562326919316090921136),(1295,1040432681274646678),(1296,59380540940324),(1297,8302007727800288780421),(1298,8523538487),(1299,572025878662783005),(1300,7969952819276588228756),(1301,53198639728292136364343429),(1302,121504424476732),(1303,571992890495352870),(1304,414377898989232148),(1305,33854018585810625662386222),(1306,887266306565939270),(1307,69823350833184),(1308,109960826789897),(1309,3320765255821304053764),(1310,255033179546553311831286497284),(1311,563003286044147789),(1312,32989040255012),(1313,178676679950412),(1314,554002134774620196),(1315,572010484829143110),(1316,531458844581601318),(1317,62871706505693199774892168),(1318,571992890495377446),(1319,3984965149814021595209),(1320,3837377660034230853670),(1321,35667370430758769427669039),(1322,69827377856604),(1323,436895898602479645),(1324,3726683695789549985833),(1325,4169432591651031146543),(1326,8412616123095850721344),(1327,68726725025851),(1328,9445602264932789231649),(1329,9445818464106941382829),(1330,77078319244940828349309135),(1331,562985691106377760),(1332,563017031214440493),(1333,62128917299217),(1334,454914145604223049),(1335,414377898519330836),(1336,9445602263833211363488),(1337,633901471333153050184327233708),(1338,37783101318059662709833774),(1339,2576175538527269983786079416197164),(1340,8412616117598292582454),(1341,68727664648261),(1343,4169401049959085973512),(1344,1026930671908069381),(1345,563000535318700052),(1346,35667370430758767011749926),(1347,140203706269759),(1348,563009333223923732),(1349,123709890871453),(1350,106115557138606),(1351,68725651431484),(1352,563000536661000252),(1353,4169419070955336572998),(1354,382843355278901268),(1355,30829305680793252013326340),(1356,436895898602676297),(1357,436900846605959197),(1358,1153061708312879287),(1359,70126220757660545743331415),(1360,122606351818844),(1361,47833118335014),(1362,531454996156563478),(1363,391851654649405462),(1364,563017031214735452),(1365,62870636653085369849487502),(1366,4612140932571314167849),(1367,563000534983155732),(1368,8523260544995784310824),(1369,702608275140960309),(1370,531460493849042982),(1371,69825498677277),(1372,563017031214342189),(1373,554007631661555782),(1374,544758907138607916221928480809),(1375,69827377684545),(1376,563003285574426644),(1377,563017029335293981),(1378,2089303610390326816050881071562756),(1379,13825794191),(1380,4353927054535982473286),(1381,250478230720389829400701012811670551715910),(1382,77378373754333815486283921),(1383,77380661164111953577377937),(1384,8302007727800557142149),(1385,562996688168656916),(1387,596759340850327303037004316812),(1388,106115691372716),(1389,14362534021),(1390,549710361559413160760471642150),(1391,1040455223477985487),(1392,1013430327178879174),(1393,972895730301067411),(1394,68010194790013415992754316),(1395,1153061707440644286),(1396,1148541614467588279),(1397,106115557081245),(1398,4847802938558483782921619941998668),(1399,4353927054535982620710),(1400,557140121105158536195325821085),(1401,2292169807571370176393482675994628),(1402,42540407589477549259031706479166587036),(1403,508966138500735024),(1404,38387490413869084560539692),(1405,455617247499208736162452267081),(1406,69827377684535),(1407,9408924951217289207968),(1408,9445881507353757933740),(1409,1139542110183596189),(1410,77379554463064067738771616),(1411,572019281593229374),(1412,4612235513113438691357),(1415,572025877857476637),(1416,563017031214735420),(1417,130857386434599),(1418,4612194982366663966756),(1419,4169432575156343152648),(1420,47833118335026),(1421,1148557008704381135),(1423,1040435979876753583),(1424,463926292795432998),(1425,631416522428849307759711936582),(1426,468430991934283783),(1427,51839018519278748386994819051248711785115019085895743742255874052),(1428,69827377741886),(1429,69827377684542),(1430,1148524020201087142),(1431,1013431976379195542),(1432,846777897163235461),(1433,9445818459157327061168),(1434,846777897162416149),(1435,1148519072331563174),(1436,126457259827241),(1437,463918595878494230),(1438,127558852092039),(1439,51682885672982),(1440,122604070346814),(1441,572025879736934494),(1442,2292169798502987674237165998489604),(1443,77380144857962415681773744),(1444,1085494519158849702),(1445,3837359656632179826705),(1446,70126147069782688925884552),(1447,9445818439364641202336),(1448,508966136420106257),(1449,131956697014313),(1450,1040449723772100743),(1451,2029380564179484909574),(1452,35667370430758768689618982),(1453,631422266376491898638158921885),(1455,15436906601),(1456,70126220906302428157116551),(1457,105011884302430),(1458,1148541614534877334),(1459,1824011181775077452),(1460,77077913376038258994585776),(1461,140202632265839),(1462,56631627399206),(1463,131951059410985),(1464,1148524020133961878),(1465,72846304040972138493051015),(1466,6494006103054195196039),(1467,131954818285649),(1468,139101174472878),(1469,3394583758416736583686),(1470,9445881505698315427862),(1471,9297978754048064987190),(1472,140754602934335),(1473,77380144857964065217847501),(1474,30226466255621554296102916),(1475,309519165997544756919897989124),(1476,131954817966121),(1477,9298185943824139460677),(1478,463922444504809545),(1479,69825297047574),(1480,68725987065885),(1481,140202833862860),(1482,69824827285557),(1483,32989040254996),(1484,1148519072331563158),(1485,69823350931488),(1486,571992890360987677),(1487,9445881505702947012790),(1488,3837377657284981997573),(1489,222657480679500),(1490,631425591254541697852643811367),(1491,59380540940356),(1492,131956697792617),(1493,1026930678417924150),(1494,269901457077455982749745725444),(1495,131956832239721),(1496,77380144799411771899838671),(1497,309515538334610672296990679046),(1498,3136216737647807332357),(1499,1148550411634270377),(1500,9408924972111030050985),(1501,454896551270432809),(1502,292185285143130397319258210311),(1503,1148545463832207567),(1504,4612194980714644938793),(1505,27203930345656096844718084),(1506,4612172464368527310884),(1507,3136320334185749331972),(1508,4169432588350818648072),(1509,508960090381459488),(1510,55617265986633109827395657),(1511,382843355748802580),(1512,31131979875570177766735876),(1513,106115355779217),(1514,572022030372397118),(1515,1837530776884428881),(1516,99516339626118),(1517,463926292258414633),(1518,53332488708128),(1519,508942496047636512),(1520,941349636483694696),(1521,490942942623146004),(1522,50583642480660),(1523,1819489987813892140),(1524,37782363340203724858834988),(1525,53332421550112),(1526,15053052124237375643680),(1527,53332421550148),(1528,572010485097603104),(1529,8855464082210779734121),(1530,633901768398830479986183807017),(1531,869295345141883030),(1532,495452590436827177),(1533,37479061866046405432672284),(1534,508960089911697440),(1535,62126769496081),(1536,9445818456958974992544),(1537,3837386691973973729321),(1538,69826371133495),(1539,1148536666665377993),(1540,508960090381475872),(1541,69822679752751),(1542,391843407506776071),(1543,62871559003799854209179781),(1544,1148557008100139198),(1545,869299193969549462),(1546,69826907979835),(1547,69826908004411),(1548,7932996253789706584092),(1549,4685981960860727042128),(1550,563012082607079492),(1551,563003285440167968),(1552,572025879736918076),(1553,19345063877848428137775132),(1554,37783101295547713162223652),(1555,53331683303456),(1556,15053052124237241376800),(1557,55617266090229096805867612),(1558,4362461201),(1559,68725651234869),(1560,68725651234845),(1561,572024230804594735),(1562,572022030170726447),(1563,37480832969667857997201452),(1564,2292184663456304618860934349520912),(1565,33852284393686771224117264),(1566,3984965149810598518789),(1567,33853465129440271045066768),(1568,33853243727977340482420752),(1569,1040453574210543817),(1570,77380144848956864352297136),(1571,4169432591651232735311),(1572,999917329072070806),(1573,1148557009375387855),(1574,1148557009375445182),(1575,1153061707239137463),(1576,1148550411030372535),(1577,968374535333134468),(1578,118209782145156),(1579,85770296336469),(1580,250091091644622525645818544165),(1581,309518863286488021993932832784),(1582,14942268071505056833607),(1583,68725651152941),(1584,563007134804648013),(1585,68725651284027),(1586,563007134804615245),(1587,3837386691972967055367),(1588,4353900032388327940143),(1589,9408974517205159870566),(1590,4612194980716322824252),(1591,572022030506639422),(1592,35667149065323536305479753),(1593,1416257952161458015483272838853696450225307680),(1594,4612154448319676522569),(1595,860252403705200678),(1596,76774722393147462594117704),(1597,70126220802706441380372616),(1598,477902588161269455430951698565),(1599,4169459613798484017169),(1600,468429892825489444),(1601,37480832969660160073408558),(1602,69825297129531),(1603,3837377684775725842509),(1604,9408924972110560370878),(1605,1071984270166909129),(1606,1085498367583903945),(1607,1148550411634532553),(1608,4353900032388327727111),(1609,56631627014151),(1610,15053052120388346691657),(1611,4686022498754461556768),(1612,563007134804353069),(1613,572025876515348512),(1614,4612172464368527114300),(1615,3837359664329499680776),(1616,37782769240639187515318308),(1617,68723839295520),(1618,722987208486467894123423760388),(1619,2535581007850779731441294495596550),(1620,468396903785209861),(1621,77078319199900433626169534),(1622,1040449725718405270),(1623,60480052568102),(1624,69827377766462),(1625,77077913200375332196450464),(1626,4686036009553343733807),(1627,999917878962077719),(1628,62128917282833),(1629,972895727079120967),(1630,436899745617936407),(1631,468429892288651341),(1632,972895723387936791),(1633,562985690770702365),(1634,572022031244574779),(1635,1153061708514443471),(1636,68725181653069),(1637,33853944789827131569438764),(1638,33854018585804027250196524),(1639,626470504595802700874704461969),(1640,27204004132632391682940934),(1641,9445818460806795624557),(1642,563003286044188704),(1643,68725651497020),(1644,1148550411634417830),(1645,1819489987478298665),(1646,1085495069048758447),(1647,572019280922140745),(1648,515045322516465967765447049350),(1649,2576143346645639595222488381243436),(1650,1040453574143320214),(1651,8265141262350884077718),(1652,4501428942933745917978),(1653,972895730502393991),(1654,1153061707239055532),(1655,572019281996005441),(1656,170159960834390842209610598082578957656096),(1657,1148550411030372524),(1658,1148550412104114353),(1659,14905473675745324285998),(1660,563017030409265229),(1661,77380661380308376600780976),(1662,9408924972109419585729),(1663,1040453574143418569),(1664,70126220906306276918108296),(1665,563003286043754525),(1666,1824027674583752780),(1667,572024230267854903),(1668,631406848181408223436445712432),(1669,4612194982366664065072),(1670,563003284902903825),(1671,132504104681649),(1672,1148541614467653830),(1673,122060220317767),(1674,122060219670551),(1675,9297978721614351212598),(1676,37783101295547713162223684),(1677,981902929958609095),(1678,77077913344508114606137545),(1679,3984965149814424215629),(1681,68726725288027),(1682,571990141984759834),(1683,574473094970082798742581878982),(1684,9445881515601102094542),(1685,65289669010057028514799751),(1686,67103352950434537419497510),(1687,7969916788280344584325),(1688,8191327264457543311495),(1689,66498484090639526938181777),(1690,1153061708514181295),(1691,3837359659931050475552),(1692,15089670863666976956420),(1693,20771459321537580907029917704366071840),(1694,572025877991931983),(1695,35667149065325185572921417),(1696,53331616145440),(1697,6612657301796372035301741402112072),(1698,20771459291821579207615637477575196692),(1699,292188005410719004115774095439),(1700,68726255427661),(1701,463906499438460975),(1702,562980193548083220),(1703,35667149065323535231688772),(1704,896273505820680260),(1705,2555860939762476901350322098241609),(1706,4612194969170645196841),(1707,1148538315999994054),(1708,722988418740655753939327975428),(1709,5172564151737207253092909745405990),(1710,563017030878896181),(1711,5192925804921273141655915116216513),(1712,123709890928846),(1713,15053106176229601189969),(1714,563000536660934676),(1715,1148557008301646014),(1716,1035950524204638342),(1717,309521886043722883689045409836),(1718,9335137974922451017888),(1719,4612194982366663966780),(1720,37783101295547712356819004),(1721,1148550411634352305),(1722,454910296508121096),(1723,631418941461512557183219908808),(1724,37783101295547711215902773),(1725,247615816471723975772100722760),(1726,131404995559591),(1727,1148557009173881022),(1728,508960090515644448),(1729,4353940564784773193801),(1730,572019281996030017),(1731,1004356048922083357),(1732,77380661164111953577476256),(1733,77380661380308926490812592),(1734,53332153114679),(1735,70126147119326133319180421),(1736,29319956412394514099322924),(1737,562979093835259945),(1738,37479061866046405432614940),(1739,30225949719762040749342724),(1740,572019282331623472),(1741,69825297080375),(1742,572019281593180192),(1743,53332488675408),(1744,53330676514871),(1745,508960090515800137),(1746,53332153073696),(1747,53332153073729),(1748,10219933115482406223945),(1749,9445746397715535339721),(1750,8486358059002946240680),(1751,572019281391935567),(1752,37480832969667857997201445),(1753,126459138875433),(1754,222852783928990245327164710916),(1755,3837377684775725768740),(1756,1035925232349929606),(1757,569509848836932696514374058118),(1758,77380144848956865694474416),(1759,454914145604149268),(1760,572019281996062765),(1761,563003285574426689),(1762,77380144799411771564171424),(1763,72846562326921515114274992),(1764,34088551882774),(1765,4612194980714980483113),(1766,4501537032622733451317),(1767,68725987008541),(1768,77380144799411771899830473),(1769,8117540287063193264261),(1770,77077913344508114605678737),(1771,963875880353570880),(1772,132506654990537),(1773,77077876473537964384174254),(1774,1153061708514517214),(1775,4353872999243007352887),(1776,562985691240636445),(1777,8302025743298712903840),(1778,69823350833169),(1779,69823350775825),(1780,9445881514501254799550),(1781,9445881516150522241214),(1782,292763116192899092),(1783,307043285439372167850207289372),(1784,382841706145816605),(1785,1139540463197888669),(1786,4686036000755103023157),(1787,468430989786751023),(1788,1010196855121254340687550840876),(1789,35738288988177),(1790,1153061707239088283),(1791,572025878461554743),(1792,2576158206761814298244303869558828),(1793,122060287959175),(1794,53330676531248),(1795,53330676473904),(1796,83419017873729301931794436),(1797,68010268680581851062206621),(1798,572025879736934462),(1799,77380144857966262831538351),(1800,1139534415481462938),(1801,1148541614803345562),(1802,8781695141207319584934),(1803,571992890495377430),(1804,4169459613796873543697),(1805,4169459613797343305769),(1806,562985691106394148),(1807,62871706577752443885592712),(1808,486445941139333156),(1809,1148541614736023735),(1810,77380661380308926557970608),(1811,69521425955105635424600198),(1812,4353927054535982366771),(1813,563003285440184388),(1814,53330676531260),(1815,100616455241791),(1816,72846340934460285912645768),(1817,584371778990724007074964283556),(1818,486445391383273513),(1819,2072628),(1820,309514329740787404001386004512),(1821,69823350874141),(1822,51682885648454),(1823,1148557009375469775),(1824,30829748465705265861550086),(1825,562985691710398496),(1826,586853704731496090487578239174),(1827,423386197419933718),(1828,8301958157414907936913),(1829,2089249138005804045390101610545156),(1830,47834460635158),(1831,591805464962424588981524570308),(1832,1837528577726980174),(1833,38386715538020300621275180),(1834,5963320608758734235036160794886150),(1835,9335137998564367016093),(1836,1842018980395655174),(1837,563003285440069692),(1838,123709689569481),(1839,131956832010345),(1840,9408979020801432281245),(1841,2535603286540910613948541442342918),(1842,6789194545579405975685),(1843,563017029805056045),(1844,53332622778385),(1845,1040457421293019305),(1846,1764713253186938012756388855562244),(1847,563000534513369133),(1848,131957436235919),(1849,391858251249369095),(1850,140754602811582),(1851,3837386693624247951396),(1852,35738289086493),(1853,68723839320093),(1854,563003286044024861),(1855,4612194982366664163364),(1856,572025878662881333),(1857,1004367593928802326),(1858,53332622876701),(1859,69825498619933),(1860,1153061708514517182),(1861,15089760920264280948740),(1862,9335137992517186986129),(1863,106115288719412),(1864,5192928265382676990855906528378902),(1865,972895730300788883),(1866,4058752127208774099017),(1867,9408924972110761935038),(1868,5172638443557316751253578446143660),(1869,1085494517682479270),(1870,1153060607592603709),(1871,594282856124500891624589729940),(1872,1148557009375207613),(1873,9408979020804318355649),(1874,9445818460256972906672),(1875,1148557009173881015),(1876,35737819324454),(1877,4612240023311276949550),(1878,34088551882790),(1879,1085498917339742412),(1880,130306959990909),(1881,9335137996365679403184),(1882,1148557008704118973),(1883,1139543210634780829),(1884,1148557009375518910),(1885,454893802491289620),(1886,1837521980522930254),(1887,15302197353),(1888,463926291520200745),(1889,5192923328738667914020240177209492),(1890,463926290647785513),(1891,16107503721),(1892,454892702778163205),(1893,1148557009174143198),(1894,4353895502397200211990),(1895,1153060606586691772),(1896,16979402825),(1897,531458295094239270),(1898,572013781216305193),(1899,123314270987379752888311884),(1900,495452590638293065),(1901,139103322218702),(1902,77380144799411771899814089),(1903,9408979018054733668509),(1904,54432000286740),(1905,8892344070555641061533),(1906,4169432590551519699012),(1907,508962288800735305),(1908,70126220825214540153888823),(1909,2535548814156867580247910194921476),(1910,47832447107091),(1911,563017029335531597),(1912,5192928280498898779469990621315256),(1913,1918587496001439842308),(1914,722988418703555085364703068164),(1915,309514329667076999896604573728),(1916,508960090045882400),(1917,2393576901411988894337161191063624),(1918,14362787959),(1919,563012082741321764),(1920,1144031959606591520),(1921,37783101313563761207377956),(1922,901257829432703996034072281156),(1923,4612194978517903646793),(1924,26296165952668867930267652),(1925,1148541614467629206),(1926,77380144799411770892746909),(1927,508963937866604583),(1928,8781695141206782714022),(1929,1080989265364328476),(1930,1040455223679312073),(1931,60482389106810409663770859335569694761),(1932,999920078253678749),(1933,38386900045993434027507756),(1934,1013429776953213073),(1935,123709689569425),(1936,53332622811168),(1937,51682885427219),(1938,1035953270835454006),(1939,1080917243191697440),(1940,4612122917074501115933),(1941,1071983720276877513),(1942,959353042293014660),(1943,66498890031623881197068435),(1944,314473646016437503046470606892),(1945,7896107245602079424593),(1946,1071983720276615337),(1947,27203967239144242988359686),(1948,9445881515601101832366),(1949,8892402627796626940069),(1950,2656412220204165152772),(1951,161079661477892),(1952,247606143699950350403966746630),(1953,19647295310230786880356356),(1954,4169459613798484222000),(1955,30829600855720029130375172),(1956,1139532215585702045),(1957,139103053660317),(1958,77380144655278989489971345),(1959,4058752127205888040982),(1960,1148524020670062645),(1961,572013781216305199),(1962,999917878961954963),(1963,1751948085346484228),(1964,454892702778335252),(1965,2292179711696996144672912345350188),(1966,17047535735),(1967,563017030140936269),(1968,29017651170518961356374044),(1969,631421661064923781390836826246),(1970,9445800424966601416864),(1971,38387896309805347112812623),(1972,68009641311112967805321352),(1973,62871706577752443885592718),(1974,4169401049959085973511),(1975,454899300049502253),(1976,1040457422433755271),(1977,1918587497101152796676),(1978,14905478154053499658272),(1979,13503521126143398363185),(1980,68725181423645),(1981,1148548761762848940),(1982,34156250045217882449068076),(1983,563003286044188737),(1984,66498890031625530464845957),(1985,130857454854183),(1986,563003285440184340),(1987,117657878831238),(1988,61964864639088882328150158),(1989,130857454854279),(1990,14351859657960319279148),(1991,3689691127350883926025),(1992,463901001410486280),(1993,463904850171043881),(1994,9445881515601102094555),(1995,38387490413871833339609132),(1996,2576175541550174882670158199341100),(1997,3837251556495415623687),(1998,8892344074404938391697),(1999,4501537032623068979219),(2000,122604070346807),(2001,8892371098751414640836),(2002,69823350931504),(2003,51682885550135),(2004,572008833883758630),(2005,427876053151957025),(2006,508960090515644481),(2007,562996686356914205),(2008,3394583752918373408805),(2009,1148538315932745878),(2010,468429893160902701),(2011,1842007985816510510),(2012,8117414157133615939717),(2013,31131795439656287464644612),(2014,8486502191785355886792),(2015,122604070346817),(2016,179771359150084),(2017,2393534808124926451710785698840580),(2018,37782252628212986168188974),(2019,3800484189480675614761),(2020,1040432131384615062),(2021,106115557081140),(2022,161082346160172),(2023,17282012711228561125202492453550333956),(2024,68726725238869),(2025,8227819878902483312678),(2026,69827377872990),(2027,35738154770449),(2028,572024229798355023),(2029,4612194981816908029993),(2030,69827377856572),(2031,69826572460049),(2032,2576175538225075449395465706487852),(2033,4685981958661636603942),(2034,34156176249234388490338350),(2035,55617265986633110162939977),(2036,68723436593188),(2037,454910297112125460),(2038,68725584339012),(2039,563005484866117705),(2040,2292135137996457148764911801876486),(2041,14905261978522338271264),(2042,3837377684775725506565),(2043,4169459613796068098093),(2044,572022031244599355),(2045,4169428067156857503780),(2046,563017030879060045),(2047,68010268698602296885616785),(2048,17531453724441157293981700),(2049,508942496182009897),(2050,68726725271643),(2051,68726724976693),(2052,680113367083835445),(2053,25389656068923176257732614),(2054,1842034374364053553),(2055,27203708975711765798461486),(2056,1787940598146211846),(2057,572013783632502857),(2058,4612194981816908292169),(2059,508942496182009901),(2060,563012080190865453),(2061,508967238012370989),(2062,4501284810151336255514),(2063,77078356138419077612617814),(2064,30829748429675369062522886),(2065,15435898921),(2066,4612235519711716900941),(2067,468426593351049284),(2068,1819524072808636460),(2069,4685981958661636407358),(2070,563017029469773901),(2071,15436415081),(2072,427877702889340951),(2073,52231164887063),(2074,8892402629996791210129),(2075,1745020),(2076,127558852329543),(2077,1819487788119474205),(2078,4538430527368699109414),(2079,70126147029208501911461908),(2080,1013428677844238471),(2081,309514329703916443748513726508),(2082,27203930345656096844718101),(2083,51682885427238),(2084,4353900032388126728239),(2085,10847144912193109417993),(2086,35665710034617308832768041),(2087,240187571441019951737509085201),(2088,4169432579004164341805),(2089,69826370822199),(2090,436895897461628957),(2091,1787975784867209222),(2092,77380587377133459648290849),(2093,14905261979071758606377),(2095,508963938873499696),(2096,468412297619251205),(2098,2072660),(2099,2072663),(2100,10469777441),(2101,3837377657284981751813),(2102,454917993894846484),(2103,486444288650321940),(2104,21104030026470676399974570508885262408),(2105,4501537032622733484051),(2106,5963285945831363350983996258435077),(2107,66498779238544706290983045),(2108,68725584339004),(2109,1744996),(2110,1010190507854859483463891394592),(2111,117101545463845),(2112,563017030409093165),(2113,626470506219260305545947963561),(2114,20605305822063862181305002000046735396),(2115,10469515297),(2116,32989308690452),(2117,11953868503918762827785),(2118,139100435546166),(2119,77378373754332165681971345),(2120,1040422781911228438),(2121,105558955188277),(2122,633901772974222062692798636192),(2123,16949563708181030193928527322701692967),(2124,508966138500735047),(2125,9445602264933595349041),(2126,1044962121640239311),(2127,14315123807345938309124),(2128,8191345273908451582099),(2129,3726535066004918345748),(2130,2072676),(2131,77380661434357069687218333),(2132,104465954168871),(2133,454899300049461268),(2134,72846304040972138493558980),(2135,531476439183843350),(2136,563017030409134125),(2137,1015860),(2138,14315051718961883398148),(2139,1819484489450373164),(2140,3099179116718851145732),(2141,819252),(2142,1040457421293019176),(2143,4686004449718382747689),(2144,172884214058017037191601902706234969505836),(2145,1044962121572868231),(2146,869295895434592406),(2147,454896551404675113),(2148,468400752277233669),(2149,851235858467405865),(2150,454892702778236933),(2151,1783487578738401321),(2152,252558810735946541210676813830),(2153,633901772789443812001715757097),(2154,2211030262009598127979195036737580),(2155,4021858607171692167176),(2156,1783494178157273166),(2157,77380144655278989490167977),(2158,105565935550637),(2159,572019281391763503),(2160,33852284393686771089858576),(2161,35893476405906340771916291949279485993),(2162,8523368657780892385412),(2163,454917443333464069),(2164,77380144857966263972503728),(2165,2029371555881054167044),(2166,4058752127208505663561),(2167,572022030170824763),(2168,8818548027131586863177),(2169,810733704968315012),(2170,468430991934496847),(2171,217707664891948),(2172,1148524020133707828),(2173,5192925804921273132636621099106478),(2174,14905541203348301398060),(2175,27203708975713964821717033),(2176,436891499951816733),(2177,4685981960860659916841),(2178,981901830581199045),(2179,1144000075715584033),(2180,727940178934492593807220351012),(2181,1148540514956067020),(2182,2656506796896321347588),(2183,1040435979876753543),(2184,819740900598399009),(2185,4685981958111276490793),(2186,6161784539901053427806),(2187,9445881515601102069975),(2188,418865005472260125),(2189,69826371108911),(2190,3099219652963989602310),(2191,19608181904555911388413609633325957126),(2192,802216581217963559589350285382),(2193,270246217769000979),(2194,33249297426088228964261943),(2195,901254202544546668358113001492),(2196,1035932929870848134),(2197,314474552489441285133971152949),(2198,16107765865),(2199,1035953271506542656),(2200,2515310964047142346650864492707862),(2201,15436677225),(2202,8560262142083443753095),(2203,132505782591689),(2204,1135033565236396137),(2205,4538394495273078022217),(2206,1004359347591594057),(2207,8486321985118030757917),(2208,869298094726373530),(2209,8781695141207252517064),(2210,17046364215),(2211,1040435979809628329),(2212,3099179117818564100100),(2213,1148550411634352318),(2214,1148550411634352311),(2215,1040449724912836774),(2216,563017030140862524),(2217,1013431976379195590),(2218,1085494519158989007),(2219,72846082666534654589804701),(2220,140202699579596),(2221,309513120224685469469543284740),(2222,4169459609948582707241),(2223,13429734148748914237484),(2224,77077913376038260135502000),(2225,8154023886062407295017),(2226,1148550411634589889),(2227,382843356084346909),(2228,1139542663026540716),(2229,562985691710398512),(2230,33853944789817235360546820),(2231,309518863323345474196097916981),(2232,51133398310982),(2233,680113370640605237),(2234,32946770778245046251143196),(2235,1148557009174143191),(2236,4612194985665198825513),(2237,534854477731978009061391564837),(2238,28715308972093318854197292),(2239,4058752127207096115207),(2240,50583239294995),(2241,69521536649080877033783430),(2242,53332488618047),(2243,1148538315999994006),(2244,53332488618063),(2245,4564077012883461696696524970369079),(2246,563012081533165641),(2247,563009333559468052),(2248,1148541614467752086),(2249,8523301091694068703368),(2250,562996686692261908),(2251,309519165813126850280407080981),(2253,572025879736918108),(2254,77379554481080115716661393),(2255,563012082606710829),(2256,72544330867513707900485815),(2257,4612217502563153141830),(2258,4169401060405856100425),(2260,1013430327178879111),(2262,67625804152854),(2263,55315034761450421757214855),(2266,4612172462718655832137),(2267,1148524020133961863),(2268,55617265986633109357535261),(2269,563009333223759901),(2270,563003284903239712),(2271,4612194960923569856553),(2272,563012082606768179),(2273,14647093138680357363716),(2274,562985691240636452),(2276,121510330744989),(2277,9371648620262064881744),(2278,59927746158624),(2279,860252403705225238),(2280,6936696433976968110220),(2281,2535452245765937192140834678652932),(2282,70126220870269782511984775),(2283,563012082002665501),(2284,11953940565911451246596),(2285,1013430327178879126),(2287,29140346839060),(2289,563003285440143392),(2290,77380144830927622167199917),(2292,29017651170518961356316700),(2293,2576175538829833489089161882615852),(2294,77378373754329416970010781),(2297,4169450593403479105577),(2299,58337533705856942135672968),(2300,982955826953629079724622422086),(2301,563012082741321796),(2302,4503229787092939477388713362514018),(2303,5132046386948807724935747141689520),(2304,4095645602710534299716),(2305,314473646569884865102522949700),(2306,807168341448901064183173947460),(2307,572010485164662857),(2309,968375087236694163),(2310,29319956358351318570876972),(2311,117108525670534),(2312,3984965149812410785837),(2313,91816133959750),(2314,123710025162956),(2315,1000293939491215002092498681888),(2316,292768064733552672),(2317,8523364153085176357047),(2318,4169459612147606102033),(2319,83022926913668),(2320,309519165776192822588979085341),(2321,4612194960922965811241),(2322,100064081977431),(2323,213859374194732),(2325,105561640116311),(2326,14362148949),(2327,8855193820598371156033),(2328,16980295892),(2329,1008885487811174433),(2330,72846340893921841952358536),(2331,72846340893926240267346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2705605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c1aa880f05cd 0x67447388d3119e 0x47946d584b515ae 0x18bc24782b907b6) (w 0x3f43e88b011b8a 0x71400f83ab0c0a 0x15d4018830f09c6 0x7e29087e700f2)) (q (w 0x2372018c2b923c9 0x7c014c8db0052 0x184467e844a87b7 0x15dc6d585cd1f02) (w 0x1f9c244848b07b6 0xf6e00f80090a42 0xeac07e8deb091d 0x1aac71840fd8fce))) (q (q (w 0x3e042a6844b0042 0x24290848f0b86 0x42b2205c40f0aee 0xf846dd44398872) (w 0x295447443d587aa 0xf543aa86c311ce 0x18dc76e859b15b6 0x14843f38d6909b6)) (q (w 0x63c03c80fd0012 0x15dc207840b0872 0x27c408e8ce8831f 0x2c241cc83a10da2) (w 0x17ec3c88b2914aa 0x237446788e111d2 0x1ac42cd807911ce 0x12ec0c780f51f02)))) (q (q (q (w 0x14842bb8a230816 0x164c31c40f581fa 0x3d4014411d8c6e 0x7e472801f07b6) (w 0x3d647a824511e5 0x234a0c7c6b11b79 0x1ac447043db969e 0x1bec4f8874f0da6)) (q (w 0x1eb47ea85bb0b4e 0x2ca436183a10732 0x1fe21f0c7911fba 0x3f541878ccd0caa) (w 0xcdc1ab835511a6 0xf841c083a10642 0x239c46785fb1652 0x3b8c29087e700f2))) (q (q (w 0x23821f0c8e90976 0x238c1f7840d174e 0x20e47528e4f0d86 0xf8415f86b7085e) (w 0x3f429087e7091e 0x234a1f0c0290aee 0x3b8c361877904a2 0x4504687425180f2)) (q (w 0x3f41288dbd07ba 0x165c2908577023a 0x9463f385c31dba 0x29ec3688cf900f9) (w 0x12dc7ea8af90b76 0x1e44594863b0732 0x233c47088c111c6 0x19ec35588e711d2))))) (q (q (q (q (w 0x3b747ce85dd04a2 0xf842c085c30eea 0x15dc3f3807901fa 0x239446e80291dc6) (w 0x2b8c8ed8d1a80fb 0x123a07ec5750222 0x15d408991a91372 0x94407e800e84a3)) (q (w 0x286a03ec01f00fa 0xc346be87550d86 0x38c433583d507a6 0x334469890d15c6) (w 0x1dd4007807301aa 0x18147ce854d0ef2 0x1734582840719d6 0x14843f38ee31b56))) (q (q (w 0x33aa039c6550aea 0x1ba487d42518aea 0xe9456c83a91a1e 0x243448843d58912) (w 0x153406a80730caa 0x119436184b30ef6 0x35f459984a90eaa 0xc3457180791b72)) (q (w 0x2d941ea8c1311a6 0x4443f385210aea 0xc4c32a8251001e 0x4445b283d50612) (w 0x1f9c32a8251001e 0x1ca2039c5750a42 0x1ba4355875515d2 0x431411682b923ca)))) (q (q (q (w 0xf8624485210fce 0x3062205c6ab11c5 0x2b8c1e68639032a 0x357c00786c30966) (w 0x1e412889811306 0x234c2ba84890a42 0x1f9c20580311602 0x15d44e783e1061e)) (q (w 0x27a2039c07318aa 0x9144ad42518aee 0x46dc08b43e192ce 0x94406690f30c22) (w 0x12243f38ee31b56 0x1ca2205c0290916 0x2fdc21780311732 0xc4c15f86b7143e))) (q (q (w 0x2a72206c4890fce 0x33f418681f504f2 0xeac5b880f7081a 0x3b8c6d582510c22) (w 0x122c039840b0052 0x1f9c00f807d0912 0x359200fc8d911ca 0x17bc4c9407d86aa)) (q (w 0x23140ac83c681ef 0x2ca4877861f1ebe 0x295412087910bde 0x532205c5ab0efa) (w 0x401c4f8440d8b2a 0x234a21ccccb085f 0xc4c4eb44658ef2 0x3f7411f82e68917)))))) (q (q (q (q (q (w 0xe844f844b386a6 0x17bc19344b58732 0x1de446d85ab0772 0x1de446d432791a6) (w 0xc9c2f7817f1536 0x16cc479432791a6 0xc9c47344e38b56 0x36e2193c01f11be)) (q (w 0x16561f290db1ae6 0x2d4306806d18a5 0x1d5435882530df2 0x25622cbc5250eae) (w 0x66a306c963000e 0x1c6c13b85978b2e 0xdac1b48a8d07ba 0x2dc48db8b2d0b2a))) (q (q (w 0xeac04f8aff18a2 0x2dc204fc30f12ea 0x1f7457f8c510b2e 0x343c1b4836b061e) (w 0x9e413b81ed06be 0x1b5441d435f951a 0x131c38788ad10a2 0x1d843c986650cce)) (q (w 0x16cc3d887ad1862 0x262448089831eba 0x2c7c0f1835f1216 0x72c5468ad904ae) (w 0xdac19b809f061e 0x27e1b4871706d2 0x1f748db85951659 0xc9c04f88e90756)))) (q (q (q (w 0xc3c46c801f11ca 0x1aac1ea409f91a6 0xc3e1d5851723ca 0x27e4698773013d) (w 0x15ba193c5250335 0x32fc620435f9a36 0x186c3df81830982 0x3afc5ea85ef0c3e)) (q (w 0x237c46d88e911c2 0x166c3b78381003e 0x3abc2c9856e87ab 0x1aac645843b0606) (w 0x1dfc7ae812d18f2 0xc3c3b883d50efa 0x1ecc46c83a51a1e 0x23943f18ad90dce))) (q (q (w 0x7a42358674825b 0x1adc841816918f6 0x343c373812d0626 0x23943f188d915b2) (w 0xea45bc83a9074a 0x234471a88e0825b 0x166c3d986c302d3 0x2302187c8e50fc6)) (q (w 0x5e40c183e90586 0x27c18785ef0c3e 0x1dbc3f1812d0916 0x7c46f88e311ca) (w 0x1d14337430f91d2 0x45c0a5843b0f66 0x4504068910f0336 0xf941618d0f0612))))) (q (q (q (q (w 0x52e35587e31ada 0x19d4180860f0add 0x1dc46ec92310876 0x52e8a0814b0d56) (w 0x1d642928f490335 0x3a9437380310f66 0x52c687808b0466 0x7c18786ab0fc6)) (q (w 0x52e47288d9025a 0x238a180c6ab19b9 0x2adc467416982d2 0x3d342cd88df11d2) (w 0x23943f1812d003e 0xf563618168861f 0x3d2c285871d0eaa 0x239415687e30336))) (q (q (w 0xc0404f801f061e 0x122c0a582310116 0x23643b787e3025a 0xf543d9408b91ca) (w 0x1dbc0a583010116 0x1f8c04f88d90916 0x5a2045c12d11ca 0x81a096cb790602)) (q (w 0x3842e08c8303ae 0x2eec173849b0596 0x233c47181a51142 0x4b448688d111c2) (w 0xcdc3cf88d90602 0x22c5bc825706e6 0x4b63b7809f11ca 0xcac0f184cd0335)))) (q (q (q (w 0xdcc5bc812d0626 0x1f8c46c801f0116 0x126c845412d91ca 0x3f820a5ca21141a) (w 0x135429441698b5e 0xc3e3b28d5c8603 0x46d2195c6010f9d 0x35487143d58d8a)) (q (w 0x11ae0d28bc51136 0x2112180c4ab0601 0xc3c171448b869a 0x3a60ca80e8861f) (w 0x133647985f911e9 0x2c7a285d1631579 0x315487245298752 0x165636491f28b27))) (q (q (w 0x3c0a2cbc1791b49 0x4bc0a6460f8d8a 0x47608e846e8c23 0x1a64230805b1765) (w 0x107c16a446f87ee 0x110433942fb85f6 0x2f6447946278e2a 0x19ae66489f08c73)) (q (w 0x19be2fc8ac111cd 0x42ba38ac5d52339 0x1b144da471d8bbe 0x123c8e484128e8b) (w 0x43c21385568827 0x1b3e12c86ce884f 0x2f9c08780190ff9 0x3bb417082e31ede))))))) (q (q (q (q (q (q (w 0x1e3c1648a4905f2 0x10be55c842e821f 0x1dce70b81010add 0x1d14400853f015d) (w 0xbca057c6910d8a 0x37a23bbc2f721d6 0x1e2482647798e3e 0xd4c8e9477b8692)) (q (w 0x2b3c0e78acc8f1f 0x32748bd860e839f 0xe343bd460f8d8a 0x1fe659e8b608ef7) (w 0x23d244dca451ab9 0x24e2462c939069e 0x2cd247ac9370bf2 0x35c44008b15066e))) (q (q (w 0x1f2a485c69107ee 0x1eb2486c71f0c16 0x216c1ac49118b3e 0x256e19c902092b3) (w 0x3f0a4b3c3412041 0xd245cb49758eba 0x26e61c58e42936b 0x18d24ebc84f213d)) (q (w 0x20943d549e98a3a 0x2b47de482586a6 0x135457a40ad8ace 0x3e5469487cb0912) (w 0xb8c2a187b09437 0x287e36291c1193a 0x1882510c38d1c85 0x1e144834a458306)))) (q (q (q (w 0x29f629789f0920f 0x3fea546c52d1c55 0xe0c7c64a9d83aa 0x2b068b487b2957b) (w 0x34a21b5c36b11a5 0x2b3e6038acd8c0a 0x2b5636286cb2241 0x21ea56bd1cf0f9d)) (q (w 0x39cc3fb8f410da2 0x1d8c3c980d701ba 0x39bc3d68b970f62 0x2aea57ac2c906aa) (w 0xd5457a87ad097a 0x17747424abb8f06 0x134621084d09613 0x2c2e0c882c31c3d))) (q (q (w 0x2c362eb85731e5d 0x18948c281611361 0x1ea43238d7a963b 0xbe258fc52d205a) (w 0x6c58f8765121e 0x2a3433781371c9a 0x4de3c185ab000e 0x243e2d5840b136d)) (q (w 0x385258fc5331b99 0x27dc3264b358d56 0x30d439e49f78d92 0x1242244b3d8e0a) (w 0x13c0418aab0162 0x2144456870c809f 0x137230ac4e70c2a 0x458226ec77d0bde))))) (q (q (q (q (w 0x3cc4694b4f8d56 0x1c6c70787cc81e7 0x12343048d7696bb 0x2dc62cf861e96c3) (w 0x1cf25d9c76b1049 0x426a5fbc7051866 0x1f8c20a4c1982f2 0x23ce0bf88f2882b)) (q (w 0x19da61ac23f1b31 0x47341e58d5d046e 0x13e46aa4677868a 0x1182620c9f10906) (w 0x156a629ca7b09e2 0x26ec1388855018e 0x1a4c22a84590fee 0x1e845fb869f204a))) (q (q (w 0x1e4435087051866 0x17402d877d19be 0x227c43f8f9e818f 0x47cc4088c23108a) (w 0x409427885bb0dfa 0x1a7c62087f714f6 0x31c53a8fdd14aa 0x1df466f87910d42)) (q (w 0x20fa063c05d00b6 0x154422a8d55020a 0x31c29985f11c7a 0x2d92063c05d0efa) (w 0xdd44694271819a 0x6d60da88d286eb 0x234a0e0c1c111a5 0xba4469436986d2)))) (q (q (q (w 0x156e4c888d285d3 0x234a077c0ef11a5 0x6ec4694315862a 0xc4618888d28377) (w 0xc720dec1bd11a5 0xb5c18c431d85ae 0xc5e16b83168633 0x234a0e4c2d70391)) (q (w 0xd94469437786ee 0x16ee59888d286cb 0x234a1bfc2d706fd 0x3b446945f19826) (w 0x1a7e57f88d281db 0x234a4c8cbcd11a5 0x30ac4694aff9fce 0x20b641688d29663))) (q (q (w 0x203a48cc91911a5 0xd8c469480f85ae 0x2f367e488d286c7 0x234a42bc85711a5) (w 0x71c469426384c6 0x223644688d2838f 0x234a1bdc2d706f5 0xb5c1be4c13a28e)) (q (w 0x30ae8d788d286fb 0x234a620d1b711a5 0xb5c0a14bd997b2 0xb5e38b88d28287) (w 0x234a38bd1b911a5 0x423c4694bf397e6 0xbe01788d298f3 0x234a31cc63911a5)))))) (q (q (q (q (q (w 0x242c46941cf839e 0xffc50a8ec891a7 0x14e406290b487ff 0x1a7414d820c8a73) (w 0x28446438c589217 0x1ef43b0899d0d1e 0x1ef63df87050e06 0x3d9c7e889c9085d)) (q (w 0x1f24e4c7910d8a 0x17d425a407d8b72 0x35244e444b58bfa 0x41845c34c598d1e) (w 0xe541cd884298f7 0x2ed41734c838ffa 0xdc43294bb581c6 0x1b0c39e845f0396))) (q (q (w 0x13f410583ef033a 0x17c58b890b16a2 0x1a6c226872b0536 0x2c4c22f437183f2) (w 0x67c17344fd8416 0x2c4e3b386649217 0x1b843ac84a50ca5 0xc84619900e894b)) (q (w 0x3f747b38739200a 0x1df481289d113c6 0xe8424146e18f22 0x120e2fa85fd0732) (w 0x2bd258bc4a9091d 0x2aec30d4af58b66 0x2aee2d98af50bca 0x23844728a051add)))) (q (q (q (w 0x1f5c2ba8ace95eb 0x27c41fe8744990f 0x1d163628fd117d2 0x2e266fc5751a01) (w 0xd940c9826f04ee 0x397478a8f9499d3 0x33e630286371b8a 0x122a680c75b2079)) (q (w 0x3f34410448b867a 0x3bfa410c6c50d9a 0x171c6ea4d218356 0xd3c3d64d558c02) (w 0x301e2b98c069abf 0x3cb26b4c6051a39 0x169c25c88ef004e 0x3547ee8aaf0d86))) (q (q (w 0x35be6e98f2c8b4f 0x664153822d19c1 0x18c444786bb0de6 0xf344a286051ad2) (w 0x9c21d84b90d86 0x49c3ba8f810042 0x250c20384650a2a 0x9446b788ef0ee2)) (q (w 0x1e72153c57519d6 0x1b4c18685a70396 0x2ca41e683810732 0x25147ae893f0cfe) (w 0x9c42ee841d0876 0x3c7aa8e93019a 0x35bc4778355054e 0x33ac3ba893d1286))))) (q (q (q (q (w 0x9443b885150922 0x9c62ba840708ca 0x1b14186911512ed 0x2ebc59483cd0702) (w 0x1dd4226801f00e6 0x1774066800b08ca 0x15d4749843b1eaa 0x3fc00f407384a2)) (q (w 0x1134039897b1302 0x10ec20e87710eea 0x1ce12885751d26 0x244c18992130615) (w 0x260c00f83551782 0x1134039898912fa 0x2ba423287710eea 0x3a4c21d841d019a))) (q (q (w 0x1b82039c2510aea 0x19fc37e82a78d8a 0x23e447d8901003e 0x3a4c21d807311fe) (w 0x1dc43ba844d161a 0x1ce574857504a2 0x1b848c986fd11f5 0x1b1406a802111d6)) (q (w 0x103c47c8f130a9a 0x7c395800f1446 0x2ba448045a7889a 0x3c51188ff0b4e) (w 0x15d4675877508ca 0x2ba447445a780f2 0x3e045708e5c8d77 0x3fc4c0479d8aea)))) (q (q (q (w 0x7c3ce841d0876 0x1dd4226800f12f6 0x1aec03c857519d6 0x2d0c2418e0c91d7) (w 0xf3436286cb12ee 0x3c3ce84650876 0x14ec2268613003e 0x169c2ba8ceb0eea)) (q (w 0x3f2241c8eb0d76 0xc32039c48300e6 0x5f41e283812426 0x120e480897d1306) (w 0x22dc2418fbf11cd 0x10ec3b88271161a 0x44407e8605083a 0x15d42328f5515c6))) (q (q (w 0x338207ec0730eea 0x1bcc0cc822d0492 0x26243028d690c62 0x23fc25c817d173a) (w 0x3c6b78021004e 0x3f40938ceb0eea 0x119412887710a2a 0x1cc1388575080e)) (q (w 0x12e4361830e8493 0xd2406a800f004e 0x9c4124840708ca 0x3f428a825100e6) (w 0x1faa124c57519d6 0x66405a874d111e 0x2d6317863108fe 0x223c0cc87eb0c65)))))))) (q (q (q (q (q (q (q (w 0x24c05a85210a46 0x8401381290462 0x123c2a685ff0b32 0x33ac511840f0ee2) (w 0x3f403981270aea 0x15d4675800f0492 0x49c12484e101fa 0x5e4510893e804f)) (q (w 0x3b7431889830fce 0x17fc2ba85211ad2 0x1ce0138f15125a 0x16340d684990801) (w 0x2d63628e1d1af2 0xe7c4c187df1f29 0x210c43480b5127e 0xbe48cf900704c2))) (q (q (w 0x2ebc4bf86c51362 0x404164898100e6 0x11342b584650ee2 0x1dd44bb853b0aea) (w 0x3c5449685ff0f06 0x1e0c4b54073804e 0x4047d08b2e816b 0x2604013892d016a)) (q (w 0x24fa05ac4650ee2 0x1f7c47d8b97069e 0x24246b48acf1ade 0x119406a80b51306) (w 0x15d43b882511302 0x123a05ac027125a 0x2d4039c12700e6 0x3f690f8476816b)))) (q (q (q (w 0x32b421d879d019a 0x14542038251016a 0x15b2039c57500e6 0x45205ac43d1a56) (w 0x9440138129819a 0x15d428a8407016a 0x26246a689008463 0x2ebc3bf870b1266)) (q (w 0x26544c242498caa 0x10741248987125e 0x4644597856d0bba 0x9c3ba8d6f0462) (w 0x354232877100e6 0x145420380b504a2 0x265447340738aea 0x1dc401388d511d2))) (q (q (w 0x2cba039c0731ad2 0x2d403985dd0252 0x15d428a840704a2 0x346c2b64073804e) (w 0x15d4820811523b6 0x1662013c073004e 0x123c2ff856b01a2 0x15d40398127004e)) (q (w 0x1ce3c88f98804f 0x2d63f382bf1071 0xf3a094c9b711cd 0x9e01385c30b9a) (w 0x8c62e285d11a35 0x92672389d50aad 0x94617a87691805 0x2d92138c57515bd))))) (q (q (q (q (w 0xf643e9443d8aea 0x394c4f143d98f96 0x12e630487ca8907 0xd4c103823b1fb9) (w 0x3e5c4f144e1833e 0x1c8c79545999652 0x10743308d2c8b4f 0x1bce3be862c8d77)) (q (w 0x1d365448be31a89 0x14c417a8c671905 0x1e34128479d8ed6 0x2064177425183aa) (w 0x270a3f5c2510702 0x56417b48198d32 0x42417c415782ae 0x67c86b483983a6))) (q (q (w 0x244e65089c291d7 0x24be34c805d20d5 0x1b62489c3f71225 0xab41f24933893e) (w 0x178c43b42ad8fba 0x25ae312861f09de 0x2904441cabd1105 0x1d424c2c0e31c5a)) (q (w 0x396a4eac7cd048e 0x16ac5418349011e 0x28863b3879c811f 0x1e0c13282691491) (w 0x1a74143873d1447 0x2b3e2028bc89513 0x24ca570cf330c49 0x89c7f49007034a)))) (q (q (q (w 0x2d960c188c09267 0x233a5cec7dd1a69 0x179c5a14be39a06 0x17c662a85f09943) (w 0x1bfc2158ac90aa9 0x1f6c6f54ac98bca 0x338601c87fe995b 0x27c427684eb0541)) (q (w 0x328c913825b108e 0x299c1e28f2116e2 0xd240c28da70cee 0x9a47ea4d2b8bd2) (w 0x332c3fd8d0517aa 0x1b6490388a51152 0x1eea134c77d0f4e 0x175c6994d2d9446))) (q (q (w 0x3ca425f8e7c9a67 0x16cc3d687930c4a 0x351672e862e9a6b 0xa54170823f0e71) (w 0x1040ee4d69868a 0xc8412082689adf 0x45442d58a551ebe 0x357a134c7911326)) (q (w 0x2fa466b4d718b72 0xe4486f4cd793e2 0x20407781549aef 0x35f61c08dc89af7) (w 0x366630285751885 0x34026d2c4e90e6d 0x1bf43c28bf71e1e 0xfc4277845a9b57)))))) (q (q (q (q (q (w 0x371690c83c49b77 0x14c423084292021 0x152c2a28cc90cba 0x1a2c52a915f0db2) (w 0x16142658ff89bab 0xe4c36b4dd99996 0x17d42fe84869bd3 0x30cc12c8d009bd7)) (q (w 0x61469d4e0f8f0a 0x2dea70ac5e31a77 0x4442b74e1f8066 0x292401e89b09c57) (w 0xb2473789849c6b 0x417a4c2c3491506 0x139c36c861b0516 0x20bc3fd884f1156))) (q (q (w 0x163433d81b1104e 0x1e54047863d1532 0x18fc8a887630f26 0x1b6654180e30692) (w 0x454436c87651cdd 0x17b469d46d98692 0x38c7e04a838bc6 0x2f2490285310072)) (q (w 0xfc454c8dbb0a96 0x415c5bd4dbb89f2 0x396c324863c9c7b 0x391e2d583490b1a) (w 0x1b945008b5d06cd 0x1bf46394b5d8a2e 0x3d9c3a24c738f0a 0x1e445348a5f0b6e)))) (q (q (q (w 0x13e46f745b78d8a 0x409c0c680608e8b 0x415c3fa887b100a 0xefc39e480581b6) (w 0x2eb45e784c71a6e 0x201434884f908b6 0x2016363869117de 0x45dc6b38b030f65)) (q (w 0x2012581c5d50fae 0x1a4427c845b0072 0xffe07183fe8d23 0x270a402c2412421) (w 0x1d849014bad9f62 0x193e328864f186e 0x21bc3b086152409 0x30dc428852b0c96))) (q (q (w 0x415c45346158b52 0x116c32584230db6 0x185490184e70ec2 0x14bc61b46158b52) (w 0x1b6e5e785490692 0x14bc29f8a8f186d 0x1db42c38c36914f 0xb7445385450c86)) (q (w 0xb7611f86db05be 0x5421ac4351ae9 0x20bc4378d590002 0x36dc297848710a2) (w 0x12f46ba45878ece 0x179409b44bd88c2 0x2ac3378f09167e 0x1f5c0678d44826f))))) (q (q (q (q (w 0x36ba067c5750c0a 0xfdc85246dba04e 0x35163508f9a914f 0x123a4ffc5d113fd) (w 0x45dc64385d10e3e 0x284c24740cf819e 0x52406785211896 0x21c3f285750c0a)) (q (w 0x1bd484a40cf91d2 0x32da509c5750292 0x1d9431782f70462 0x1e2450b87bb0bba) (w 0x39741cf86fd0aea 0x15d40a480cf11ca 0x3912118c7e5010e 0x1adc05a82bf23fe))) (q (q (w 0x1f942ba8149004e 0x38da05ac76f0a42 0x8c405a88d11f26 0x2d60678087073e) (w 0x1b946de83dd1d9d 0x33e3f286ab1f46 0x1ecc19b86bf06d9 0x8340d28e368463)) (q (w 0x11dc468805716de 0x12bc50288e1011a 0x174406782310dd6 0x10ec138848f0a2a) (w 0x65c46780b511c6 0x236c0a48a13032a 0x1f9404380270aea 0x203c50786be811b)))) (q (q (q (w 0x41b205ac3f7119e 0x1b0c74f864b01aa 0x6546f98373120a 0x18fc1fb80b50baa) (w 0x23446c87e5214a 0x1dc4918860311b6 0x238c8aa88e4819f 0x1a54345869b11c2)) (q (w 0x23446c9231019e 0x23446c40cf8ee2 0x203c46d42319da2 0x1ecc19b8b9704e3) (w 0x1f942e886e51d6e 0x29c42bc88e287bb 0x1b0c3a582330a56 0x37cc1b99157024a))) (q (q (w 0x1dbc47080b5032a 0x17142ff8e11082a 0x2343f288d9091e 0x236c2318231019e) (w 0x2aca1eec77107ba 0x3faa231c33706e6 0x1d9c0ca8e9f01aa 0x23841fb80b50c96)) (q (w 0x1ecc36186eb095f 0x23641ee87e50ba2 0x2343b888db08c6 0x1bb425745158462) (w 0x17143d98ac10d86 0x236c2318515091e 0xf7406787e511b2 0x38dc118808d0ee2))))))) (q (q (q (q (q (q (w 0x33e372848e811b 0x8c62a583f711c1 0x118e01b80411ae9 0xb2400280bf223d) (w 0x14d459d40058f06 0x1eba178cac505e2 0xe544d944af8592 0xe743c48d2c8a2b)) (q (w 0x239c1a48bde8b8b 0x2b8a2e8c8d711ca 0xc1a233c46708e2 0x5b45024471911a) (w 0x3fe41c88f1a8dd7 0x1bf47068b43204a 0x239a376c79114d2 0x3764798474ba456))) (q (q (w 0x21ec61f91f88fcb 0x1c1c2fb84ce920b 0x1d2c47444cf923a 0x2d7a043c54f010e) (w 0x34044d545f78eea 0x1ef471b474b8dfa 0x236c507cc1717aa 0x1f8c472877d0ee2)) (q (w 0x1e446f85ef0702 0x1dbc47083ab11d2 0x17bc50788e49427 0x1e446f877d11c2) (w 0xf6c52c89c6941f 0x27bc0bc90590ec2 0x22c2cd83f70c3e 0xbac507872b082a)))) (q (q (q (w 0x1e446f85ef0772 0x1dc447088db11d2 0xe045bc876f1426 0x22e56c83a90756) (w 0x17bc46e8b2f11bd 0xbfc59485dd0bf6 0x239c1d588e90702 0x2d045974a0f8116)) (q (w 0xeac5b188e89427 0x1532538c08b11ce 0xb40128355145a 0xe944f28c7d08ca) (w 0xeac4748a0f0f22 0x27962b8808b11ce 0x18be3178eb10ea9 0x19547bb8a1908c9))) (q (q (w 0x21dc458862f0892 0x5044608a3909e6 0xd0c37d88e51a1e 0x233c4f288d113c6) (w 0x17f42fa91530b9e 0xc0c0078a710bba 0x236450981110226 0xe941c080270ae2)) (q (w 0xeac474877d11c2 0x23720a0c08b11ce 0x23a41c081411656 0x50604588e70756) (w 0x1df40a080f711bd 0x239c1d588e90702 0x2cac47440f78116 0x3834472414191ce))))) (q (q (q (q (w 0x238c65888df0fce 0x22c47380f70702 0x952224c3ab11d2 0xb47328ad10de2) (w 0x7a49058593036e 0x11ac232402d8ae2 0x1b1401688d11fba 0x237c3f3857111ca)) (q (w 0x239c47086951962 0x2cd43a48474805b 0x10ec3f483030d56 0x9c2b989cf2436) (w 0x2374224802d11b2 0x3dc1e883d70282 0x23a456c8381141e 0xb63ba808b0756))) (q (q (w 0xb407bc90f11b5 0xeac474808b11ce 0x236c78388d88283 0x1bf479588e2836f) (w 0x1e4447287bb0df6 0x7a181c77d11ce 0x113401483030e56 0x117c17f8d128607)) (q (w 0x17c2ee88cf134e 0x230459488d11ef2 0x40d433d86b309ca 0x278c37d87510eaa) (w 0x23643f38d0f0dc6 0x22c0b6830311ce 0xe9456c83ab11d2 0x236c12288dd0702)))) (q (q (q (w 0xe960a088df005a 0x48143b6853d0f59 0x222c43882cb0682 0x21dc43d89f10e5a) (w 0x38343d087bb085e 0x2ca42fe85f5231a 0x9141d288e50d36 0x236c3c882350efa)) (q (w 0xc0c46c863f11ce 0xb40b6814111be 0x2b641d588e90116 0x2b0c38b41418702) (w 0x1cac00f89a7119e 0xe9648988a08607 0xc0c74789c7034a 0x1cac00f83f70d2a))) (q (q (w 0xc0e46d83b905d6 0xf4652a85b51391 0xf5e362877d1d1e 0xf46362877d07a1) (w 0x215c1b185b91551 0x1e4417581b513e6 0x71c5aa8bd8885f 0x166c46788e3032a)) (q (w 0x234452a83432206 0x1b141eb83d1085e 0x237418188e5140a 0x236c3c8877d048a) (w 0x243c46f41c791c2 0x236c0a081c70607 0x23a404588e7005a 0xb61d583a915b2)))))) (q (q (q (q (q (w 0xbac34b86951395 0xfdc902408b8caa 0x30b42838c8d11b2 0x21445198871110a) (w 0x17d437d86d110f6 0x2ca44f18a550bfa 0x237c12288dd0116 0x50632a88e509ba)) (q (w 0x71e01688d70702 0x1db441e80c30a8d 0xcf441f8af90b16 0x1c2436886d30692) (w 0x2ca44f18a55136e 0xe040e388e30c76 0x1e4401688d705d6 0x11cc35e40c38efa))) (q (q (w 0x7e43a986310172 0x9ec46082a10a4e 0x5e40c086c30502 0x326c52f83c3076a) (w 0x2fa4424848b063e 0x1c2425b8851090e 0x278c2ee86fb0e0e 0x238c5af863b1652)) (q (w 0x23943da88d70702 0x168c2da859b0c7e 0x48120e3c5ab11be 0x21c461683f718b6) (w 0x323486c8a3311b2 0x2ca44f186fb0996 0x23740e386550116 0x16d42d188df048a)))) (q (q (q (w 0x235c1c080c30b56 0x5b2045c8e5005a 0x2302061c6551bea 0x363c03688d11bf6) (w 0x3d54698800f117e 0x71e35885750a42 0x375213dca5f1ad5 0x1e9c245883f1156)) (q (w 0x16d466543a9867a 0x9ec1d489b70cae 0x1c1c38481c711b2 0x1b5c4f787bb0bba) (w 0x1df43c8824511ba 0x239447080c311c6 0x235c1c0808b0606 0xd24232408b805a))) (q (q (w 0xb446b87ad0187 0x71e04588db0f22 0x235a13dc6550bed 0x5f47b040c38186) (w 0xf147ee849f0c2e 0x1c1c0e385830186 0x235c1c08b2913c6 0x30e04588db005a)) (q (w 0x71e46b8df508c9 0xc0e470869511b1 0x22c46d80c3038d 0x3b1a045c02d0702) (w 0x30e502881304fa 0x23842db846511b5 0x278c37e8df502da 0x1df4045872b0186))))) (q (q (q (q (w 0xb446b83810f6a 0x211444a85bc8117 0xa2c3c984990187 0x45ac6ae858d14be) (w 0xd2457a83c5030a 0x282411a88db08ca 0x23843628e7b0e56 0xb446b808b11d2)) (q (w 0xd2450f41c78702 0x2f340898bd884fb 0xbf433843a9911a 0x140c22688d30d82) (w 0x31940c28851110a 0x204437d83c915ee 0x234491782991bf6 0x1cac7e8827d0752))) (q (q (w 0x23843628e7b119e 0xb446b808b11d2 0x71c00388dd0702 0x3de455588ce838f) (w 0x107402b845f09ca 0x6e47b8821d04fe 0x7a43548f351cd6 0x46fc14088d11396)) (q (w 0x5e40c088c122d6 0xbac00388dd078a 0x15e0b683490caa 0x15c1d4c77511b5) (w 0xb446b8381038e 0x15e04588e91412 0x47a20e3c0070751 0x35742c68d2b0f26)))) (q (q (q (w 0x39ec23283491782 0x238436291fb188e 0xe0400388db038e 0xb446b805711c6) (w 0x12640c280c2838f 0x16341e2828b0f26 0x11941a4916b1aba 0x1b1452f81310a76)) (q (w 0x35ba061c8d711c2 0x1ce433286630516 0x3f441fe8f7d22f2 0x47ec52f80c311b6) (w 0xbac470863b0d8a 0x3ffa061c8d70efe 0x236430283d18aea 0x12ec27488df1516))) (q (q (w 0x230442289f117ae 0x1ce439b829d0516 0x16340b643d79efa 0x297c7e883d70b6a) (w 0x1da40d882e0885f 0xdd446c8d8307f2 0x194c12a86b5066e 0x20fc0dc80831056)) (q (w 0xa2c86a88d11182 0x1cf470d8281053a 0x3df436183ef0c7e 0x45ac0b64449846a) (w 0x238c06188d708e7 0x23a4504823500ae 0x122e1c0802d0116 0xcf463185432111))))))))) (q (q (q (q (q (q (q (q (w 0x11242428cd689e7 0x9541ba84f3066e 0x234446081b90106 0xa6414e828b0e6a) (w 0x1b0c365848b0502 0x237446b877f085e 0x15c47180c3038e 0x22c4748a09046a)) (q (w 0x198a12ac381005a 0x1d8468090570082 0x318c3d68aaf107e 0x38a417044498692) (w 0x38c82b81b1085a 0x10848ad448b9056 0xf4446c845b0852 0x166c5da8bcf01b6))) (q (q (w 0x230446f86050892 0xa74145872f030a 0x1dfc1a4916b078a 0x5b414ec6cb11b6) (w 0x1cd42394449846a 0x71c46e88d70892 0x8d402b88e30186 0xb404588e91412)) (q (w 0x10bc46d82550702 0x71c46e88d711b6 0x8d402b88e30186 0xb404588e91412) (w 0xe0406187750702 0x22c4748a09046a 0x15e016805711c6 0xe0402b8e7b119d)))) (q (q (q (w 0x237a02bc02d11ae 0x1dd446d8029011e 0x1a6c0f488d9229e 0x281437588131d8e) (w 0x235c39580570cf6 0x370c46f4057805a 0x323c01480c391ba 0x2ee446886a111b2)) (q (w 0x10ec06141c791b6 0xc940b188d9169e 0x238475f869503d2 0x237a061c8db038e) (w 0xc9446c8b4f1c5a 0x1dd44708ebf0d2a 0x3afa061c3490186 0x30e061816d176e))) (q (q (w 0x88c0b1c467001d 0x58a0e3c41113e6 0x71c17e821d00d2 0x23c0b641638822) (w 0x23640b1802911be 0x6e416986e311b6 0x2d7c13d868b064a 0x19ec06188e3205e)) (q (w 0xebc01688d70702 0x239404588e91412 0x181c3e540c380ae 0x2ec021809304fe) (w 0x1f6c04181639556 0xa0446f88c10a4e 0xf0c0bc81850302 0x71e73d88cf078a))))) (q (q (q (q (w 0x149c0b1c7db02c5 0x20c0bc818511be 0x64c0b14255919e 0x58e46780830a4e) (w 0x4832169cd4112d5 0x48b217ece391a82 0x11941b188db13e6 0xc964678311111a)) (q (w 0x478c2d582d30a09 0x3cea169c88711b6 0xb4a217c6ab0a4a 0xf2446f8cdb08ca) (w 0x2304157825502c6 0xc9419e88d11bf6 0x235c1c08e7b038e 0x28241d783b1005a))) (q (q (w 0x239404588e90186 0xd240e340c380ae 0x282402b88e50186 0xe0404588e90762) (w 0x14aa045c02d11ae 0x4c67040c38d02 0x3bca0b1c46108b6 0x118422d80130072)) (q (w 0x237c1408d088073 0x23941d580e907c6 0x2dbc63f42558322 0x233a157c8e51182) (w 0x64431282d38b5a 0x2694474432582f2 0x290444188d68893 0x8d419b836f176a)))) (q (q (q (w 0x118630288de86df 0x322a233cafd11d1 0x37d2239d09d0e46 0xf0487e4503871a) (w 0x345c4924507873a 0x138c4af88fe8a57 0x16f680388428b17 0x24a44928245124d)) (q (w 0x17de2ff8f188b9f 0x142a2ffc0d5207d 0x44dc23b462f8d32 0x88e11188d08d03) (w 0x210a095c12b0ab9 0x3643fe8c3123ae 0x6f60de88d08abb 0x1af64a385ad11e1))) (q (q (w 0x2aa36bc0190409 0x1a7400346eb951a 0x23dc0bd88c88de3 0x98c48c417b9186) (w 0x109456542638fbe 0x1a1400347498dfa 0xd542d987b08f43 0x87e10f88d08fd3)) (q (w 0x13a48ec85531fe1 0x1e3c5448863154a 0x68c0d28e6d0fe2 0x14d41648783181a) (w 0x11722a9c3410a66 0x17400d8c5318ba 0x274c45790b91086 0x14cc80583410aa6)))))) (q (q (q (q (q (w 0x303435087630a6a 0x117616487831b26 0x111c6b984d30ead 0x1a943ee88590e26) (w 0x154e5df848e89a7 0x190a3c7c4a70e9d 0x1b3c52446438a7e 0x1f341f384a88d9f)) (q (w 0x20460d2889a87cf 0x3ed241ec3211989 0x36545fd82e50ed2 0x14fc5d688a090af) (w 0x22165fa83f7112e 0x341c44ac4cb1999 0x259244dc7650ebe 0x412c10648c98ede))) (q (q (w 0x306a48cc1a514a2 0x648a4495f8d96 0x1e0c6e48e3512d7 0x239c8ca83629393) (w 0x78c1b249e581aa 0x236a4f9c311060e 0x14747b54a0f848a 0x3dec3008607091e)) (q (w 0x7d4116827904ee 0x233c045830d1b72 0x1c945c987d284f3 0x2cc15d85110a3a) (w 0x134023808316ea 0x149c525848e8577 0x3c7405c4725995a 0x49439282c51ed2)))) (q (q (q (w 0xd9415d8233066a 0xc34023804d03da 0x233c1dc82790116 0x23742328a0e808f) (w 0x23040238113009b 0x237c0be90b30302 0x1032092c179030a 0x8bc1ba808323a2)) (q (w 0x123c3008f7a83db 0x2cc13985110a3a 0x149c162422f8162 0x8be05880b3045e) (w 0x20400781110099 0x1194014404d845e 0x237c00780770222 0x1f6c80a88e480ef))) (q (q (w 0x236c0b687cf11c2 0x1b4232860511b2 0x238c026807715b6 0x1360f68a0911be) (w 0x1de56d86051ef5 0x392413ccb931ef5 0x9fc03b800f01a2 0x4941b181ed009a)) (q (w 0x237c1dc8179008e 0x5f446781852166 0xcd2023c1811182 0x156c119800f01a2) (w 0xc244f981e303da 0x233c1b1888d08e2 0x6d4615404d8622 0x1941838a090566))))) (q (q (q (q (w 0x11c188804d03ce 0x5e40be81811182 0x1365ec8154808f 0x7b4117808504f1) (w 0x1bec48a80450096 0x91446d80f322f2 0x238446e88e52166 0x5b40bc83b9022e)) (q (w 0x14c33c404b91a2 0x12c389811700a2 0x2a2c319404b808e 0x15ec22187c90f8a) (w 0x6d44ed873b2342 0x282423280ef17b2 0xc446098bb7111a 0x11c0b681790096))) (q (q (w 0xd9412582e88097 0x14e17f83b11412 0x2a2c38f86070fa5 0x392448a406582a2) (w 0x1f4c3008607091e 0x14c03283650e42 0x5e402580cd01a2 0x1f4a025d087008e)) (q (w 0x14e6bd8a8b0e3e 0x14c1b287210fa5 0x3c85988c10116 0x181402381790302) (w 0x12c84381130222 0x1960c288de8097 0xebc308404b8096 0x3c02980811af6)))) (q (q (q (w 0x3514779405397b2 0xa6440080bd125e 0x238475f88e500a6 0x366446c86050396) (w 0x119446d824511ba 0xc340f881ef06ca 0x42cc468816d0116 0x181474b8bcd0262)) (q (w 0x119446d824511ba 0x42cc0c0808b1182 0x421c023804b02f2 0x614919404780ca) (w 0x9dc48b88e48097 0xcdc1b288d918da 0x14e04085bb00da 0x23946bd852719d1))) (q (q (w 0x1a544c885b70b36 0x236c029877d11b2 0x36b464682c480ef 0x33a4137827f0ab6) (w 0x1dc2918c0f0166 0x5b404088e100a6 0x7b40888113001e 0x239c0458309060e)) (q (w 0x230447481791c6e 0x237423288db0302 0x1941dc8047010e 0xc2404590b280a7) (w 0x237402983630226 0x4c402383b9010e 0x1de04388dc80a7 0x2e9a029c053210d))))))) (q (q (q (q (q (q (w 0x3afa066c6d114f6 0x45e029831102da 0x119446d85b72165 0x11c474877d022e) (w 0x4852092c16d11c2 0xddc74687e11402 0x1b4403988e283df 0x1df452a8c630282)) (q (w 0x5063c890b10726 0x18ec03990730071 0xfdc23792051fd6 0x43641e8887111b2) (w 0x5042cd8c5b0b6a 0x2ca485885dd0bfa 0x23940f788e70f22 0x23040b688e1024a))) (q (q (w 0xe4c232818111b6 0x23a403b80870efa 0xc4446880470772 0x5f48438065030a) (w 0x27fa023c11700a6 0x30a44f840538fc2 0x1ce0c283451f6e 0x234203bc65716e1)) (q (w 0xb7c2a440878d6e 0x2f9c3288f05078a 0x34dc43b8c371152 0x3dbc1fb8bef1102) (w 0x3b431c41178592 0x4963c490be81db 0x2c12078c0f10825 0x147c58541418aee)))) (q (q (q (w 0x7be3058c4282fb 0xab2117c57519f1 0xeb45ce424b875a 0x9de66a80aa84df) (w 0x154213cc0272305 0x1e1c65a42ad8f0e 0xaee1bc8cce8567 0x38d2162c7db1601)) (q (w 0x9c41842ff8f06 0xd9634a8a4e866b 0x2682107c20f0155 0x38c76443758f1a) (w 0xde63c58ac886ef 0xc3a1d8c25f1c1d 0x1df41a1430f8692 0x10363ad8b228687))) (q (q (w 0x316a209c67f137d 0x1e444e244438b56 0x11c63c2870a88df 0x12f2288c7d513a9) (w 0x10ac26744bd8d2a 0x133e3478e7e8857 0x1cca28ec1a31cd9 0x1a2c1fa45518d96)) (q (w 0x12863c584a087eb 0x29da11dc23b21a9 0x1d7456e4485890a 0x11ae235850a8ab7) (w 0x2342158c2b111a1 0x6d446842b5856a 0xa9615288d0836b 0x234215ec2bd11a1))))) (q (q (q (q (w 0x1acc46842bf857e 0x16de35488d08af7 0x2342303c6b511a1 0x1abc46846118d5a) (w 0xc4e18988d08c73 0x234218ac31511a1 0xaa446842c18582 0x1c603888d08553)) (q (w 0x2342035c06b11a1 0x6ec468406980d2 0xc4618888d08377 0x234210bc21711a1) (w 0x79446841e383c6 0x7ae0f588d083cb 0x23420f4c1e911a1 0x6fc46841b98372))) (q (q (w 0x1be03788d0837f 0x234210ac21511a1 0x86c46841e783ce 0x86610c88d08437) (w 0x2342110c22111a1 0x7e40f9421d843a 0x7d60fc81f483e7 0xb1a18dc1f90635)) (q (w 0x7e436042c783f2 0xc760fc831c8d53 0x1bb20fcc1f90631 0x1e1c83843198f0a) (w 0xb563c382d48d5b 0xe540b8839b1c71 0x23ac7ee46af82be 0x167c5ee46b386a6)))) (q (q (q (w 0x15d472e84748d6b 0x1b0615f82208d6f 0x7ca376ca2314a5 0x36a401c427584ea) (w 0x69c062834f01ca 0x3fbc6df8a6d1cb6 0x35242d583f71386 0xe961fb83a48e17)) (q (w 0x270c72d82df1b7d 0x194a392c3f70b56 0x1e9c32647339126 0xb9417387690e77) (w 0x82464c90e08eb7 0x78c575475d841a 0x1e2e18983ea8f0f 0xb842e0876b051d))) (q (q (w 0xb3c132889a851f 0x3bda2e0c2f705e6 0x1f1631284bf0cae 0x42c42e048318c3e) (w 0x17063c8838d1a0e 0x22360f486110439 0x2232250c4250941 0x6e410e488d8582)) (q (w 0x482c0074893856a 0x1b02011c023042a 0x17f424a42158626 0x226e18a83e48d83) (w 0x151a468cbf713e1 0x150453748eb9c42 0x15060d28ec10a7a 0x245e15a82a90465)))))) (q (q (q (q (q (w 0xfdc40c89eb1141 0x163234cc699034a 0x10440b7492f8b56 0x1f54853416f837e) (w 0x7a41898b2c9323 0xe343c482f69343 0x1f9c2bd87588f13 0x1bfc6d249bf857e)) (q (w 0x2ec02180b6938b 0x1f7c8a288dc8087 0xd0473149d591aa 0x4063907493d7) (w 0xc140809090818f 0x414063831303d2 0x235446c88e30d36 0xe0441f883511ae))) (q (q (w 0x2cac5a182ad1572 0x1cac20b8791157e 0x17ec60a87b5172a 0x419447340c78efa) (w 0x1ed420b80c7055b 0x17483a40c78e56 0x641a81050002 0x238420bc6c508d5)) (q (w 0x27fe1c98df493e7 0x4042ee876123f9 0xe7c6e48a170f76 0xc12507c6fd0efa) (w 0x405a182c1e70226 0x38c54b4a13868a 0x28b603c88d49433 0x18aa525c1011b91)))) (q (q (q (w 0x1a9c39184d50ff2 0x1532315c43b1e56 0x1c8e2b98ceb1e5a 0x374a3c5c3ab0f15) (w 0x172409147f9a392 0x48e60387f91aae 0x142a2e4c1791371 0x105a4dcc6970692)) (q (w 0x1dbc7614a4f8d2e 0x294e1b98e751e96 0x1bec3b48c770fa5 0x7543c682ef1806) (w 0x10fc0f586728f1b 0x10fe160822283d7 0x19ce5cb80d50c1d 0x2aa2538c3ab0be1))) (q (q (w 0x25b253bc685081a 0x1b141e64a8d8eea 0x12e160804a954b 0x102620486b12469) (w 0x1ac650b8cbb2055 0x21ea555c1031e85 0x17ec2504aaf938a 0x352c36787ae8943)) (q (w 0x413417f83c31016 0xe263c083890592 0x1b3e0f486110441 0x29423d7c69714a1) (w 0x1a4e143869304ca 0x2ace00e801b13a5 0x1ea2560c3412111 0xbc2561c6cb0076))))) (q (q (q (q (w 0x40cc5c642ed85da 0x91c10d42f19676 0x1ac21f4247860e 0xe4438489dc887f) (w 0x2744824917c8723 0x18ec57c87bb137a 0x19323c2c7910f0a 0x27824e8c6d30356)) (q (w 0x16461d49dd8eea 0x35c8008a510412 0x22bc1a8833f16ae 0x433486381a51eb2) (w 0x32a44e949e18592 0x3e4c6c98c830346 0x40c08482c903aa 0x431402881f4958b))) (q (q (w 0x92c15f82b9166e 0xb5a028c3ab07ca 0x7d61b48fcb03c6 0x18242e58f19173d) (w 0x1b9428887b28573 0x1c4c30884b9091e 0x16b453742d79896 0x142288c1a501c2)) (q (w 0x11a47d940518626 0x353c6d84469a30e 0x172e31d80c3141a 0x14443088917162d) (w 0x1c4c1d7899111de 0x1dc449b8e371d72 0x1ecc308878e941b 0x1b94477837b0a22)))) (q (q (q (w 0x280486582d686f7 0x2484164837b0bb2 0x24f449b8a0d21ba 0x1c4c25c8eb91896) (w 0xef216bce370ee2 0x20fa1bdc9771f26 0x460419f87f70dda 0x274c1bb81ab1462)) (q (w 0x38431d877f0592 0xef60da899a86ef 0x33cc02286e30835 0x27d424786091f66) (w 0x1d0c3a0800d0012 0xeac1898304808b 0x199c24084308837 0x1d9c5e88d9710de))) (q (q (w 0x295c2a591810fea 0xd4419f8a6f0346 0x1a343bf80e11462 0x21c0f3821486a3) (w 0x12e424745d980d2 0x1c644cf87568e83 0x1c6430583d88e87 0xc1a1ecc3150d3e)) (q (w 0x1dd489c478f83c6 0x226c1de82e88feb 0x1afc480486f862a 0x29235fc33706e6) (w 0x7942bc40a58a22 0x21c62241e58c22 0x267e0ea8a848af3 0x267a301c6031761)))))))) (q (q (q (q (q (q (w 0x1aee1cf82510d76 0x15ec37182b50eb1 0x15ec0de8652941b 0x18144848e26950b) (w 0x171c68d8d109213 0x18142e9cdd10ba6 0x8601080749593 0x31e203ac197039d)) (q (w 0x136c48441cf832e 0x18142b891530fa2 0x1de4195848e9597 0x2b460ca8f0c8657) (w 0x1244de889311c1 0x3d8c3a386fb083a 0x355445184b91f66 0x1b0c06140498c0a))) (q (q (w 0x404785474791c2 0x7543f582f3083a 0x6548f648938c0a 0x2da425486f69147) (w 0x1c4c24e8611057e 0x26f63028ddc8def 0x1f256cc6e90ea9 0x123a03ec8cf101e)) (q (w 0x7944514adb894a 0x170c72e4add857e 0x2e4c2bb86370c66 0xf4c10d41418282) (w 0x93c0228ae703ee 0x1ec3028cf30062 0x1d5c38d8d8b1b7a 0x1160438521057e)))) (q (q (q (w 0xa0405c83010161 0x2c637d8e711382 0x21dc2ee8a871ee9 0x22045f58d411b02) (w 0x1dfc471424f830a 0x35045f58aec8603 0x239427c8881049e 0x2f22127c18511b2)) (q (w 0x238c1fb80c30d22 0xf4e72f88d911ca 0x93e31f879f049d 0xf4e47083ff07a5) (w 0x235c72f88db049e 0x170e3f788df049f 0xc440f381130615 0x1fbc2e18e368227))) (q (q (w 0x170e2d586d883cf 0x122c41587691949 0x3df44f8883f1b06 0x18ce6eb89368917) (w 0x1a464928007124d 0x1c2d58ae112d1 0x257477c89568db3 0xf4a36cc6d9128e)) (q (w 0x236c47388d90b86 0x93e46f824f11ae 0x16ac30f85dd0159 0x121a1e9c04711ce) (w 0xf4c46d45c3a01a 0x15fc46f88d71c6e 0x79e0f388d5049e 0x11c3068e5f0db1))))) (q (q (q (q (w 0x38dc0f388e70c66 0x79e72f88d5049e 0x1cdc08586610075 0xd1c7db8e510bc6) (w 0x36846a08d810c4a 0x352c3c18ab5030a 0x58a085c4f90592 0x2f221e9c0db0a86)) (q (w 0x18363ff85bf002a 0x274c89881090206 0x16b475e83d3172e 0x1e0c3128beb1a82) (w 0x121a36cc4f90592 0x16a41e9901b0dfe 0xe548c28a3d0b3a 0x36c5da84f902be))) (q (q (w 0x1bfc2684925972e 0x396430d8ebd09a3 0x372417f815d02c2 0x249627c8b97124a) (w 0x2fea49bc23920a1 0x3af24a3c3950736 0x2a52306c59d0c1a 0x3af42df860d07a6)) (q (w 0x40c30d859d09a2 0x372417f815d02c2 0x5fc4928937128e 0x26120aec4f90db2) (w 0x3682268ce470b56 0x1e0c58e460d8692 0x16ac27c8f07124b 0x13e4541897e92af)))) (q (q (q (w 0x6147bf88810c4a 0x16fc6a8495d8b56 0x76c08081030ad2 0xa541ae8ed30646) (w 0x381c6d08d4111c6 0x160c2ee811f0f06 0x13e431285ad1b02 0x397c0f3824f0afe)) (q (w 0x19472f800711ba 0x236472f895d11ca 0x79e46f88d711b6 0x24ac53c8bef0b95) (w 0x1e7c395892d0ede 0xd242d58830849f 0x1b0c1f78a84852b 0x93c4c888ce86bb))) (q (q (w 0x2644478424f8922 0xc0412745699246 0x312c5b0848f0ad2 0x2382127c00711ba) (w 0x1e7c395876f022e 0x415412788d9030a 0x45e71b857f03ce 0x93e032829511cd)) (q (w 0x93a180c4d111cd 0x11c46a424f822e 0x3f441ae88e08b97 0x238c69d8fef1fda) (w 0x12fc8f185ab0e56 0x23642d586250c3e 0x20c600c8db486bb 0x93c473806506b9)))))) (q (q (q (q (q (w 0x45e89981e7022e 0xf1412d8ca305f9 0x38e469f89f083cf 0x46f403b83831106) (w 0x352c1a48e430cee 0x26d48e280190592 0x236a03bc77f0d16 0x139c8c44117822e)) (q (w 0xd762f183c6849f 0x235a1e3c9250c35 0x76c2574117822e 0x12be3bf8ab50716) (w 0x12ba08bc11711bd 0x239a441c9b501b6 0x135431a49258ede 0x1f5c39391770baa))) (q (q (w 0x1d1c58147278c0a 0x1d1e08b892511ce 0x421c1e28347119d 0x239c6b3838112bb) (w 0x237447181170e8e 0x122a3a3c117048a 0xb8c36687692092 0xd2483c8ac1061e)) (q (w 0x2714214915a92ff 0x2ae4366840d0f62 0xd241c2848a8d9b 0x1da42148ca6930b) (w 0x8a482489bb07ae 0x25fc06d86cd130a 0x8a68c6834920f2 0x297c27987350539)))) (q (q (q (w 0x45ac509828b0916 0x23548c680570452 0xd2483c8bb511ca 0xfdc57a42298efe) (w 0x8a61a482290c7e 0x36c4729015095d 0x8a61a48229136a 0x25fc245828b22d5)) (q (w 0x2004173918d047e 0x203c47e8ac1061e 0xa761a490791ef2 0x1dfc14e86050451) (w 0x238c46e8349176a 0x397c08b82450e8e 0x8ae11583a28453 0x360c4e287a71dc1))) (q (q (w 0x8a446b429d8efe 0xe8e21686628453 0x42cc114c22911b1 0x352c633855c885b) (w 0x122e06f87650ec2 0x42ea1ebcfd107ad 0x12be47288e3202a 0x236c46c842d0452)) (q (w 0x35746c18a748453 0xe143b187670a66 0x1dfc21289bb05e2 0x35743978e94885b) (w 0x10b43b1876722d6 0x2c0c4ae442d85e2 0x239c6b386e70702 0xe0473c44f3858a))))) (q (q (q (q (w 0x2c0c15c80ce8a67 0x37c447388cf1c7e 0x8a43ed84f311aa 0x48c447340cf822e) (w 0x1eca067c0cf0abb 0x1f6c62586e71db6 0x8cc1998e108d9b 0x14c366871b091e)) (q (w 0x1b366b391771896 0x1f6c397c08b15cd 0x45c06782290e8f 0x415c48f884a92bb) (w 0xe041e182ff046e 0x29044718d4b15ce 0x257446a82c9172e 0xd2411487db0e56))) (q (q (w 0x91446e80cf022e 0x38dc49840cf822e 0x25fe06790b292bb 0x261630287db0f9d) (w 0x384c38d8dfd0765 0x18143ed85c70972 0x123c2878e248767 0x1f6c2bd81bd094a)) (q (w 0x45c3a388d4894b 0x1d523a3c97f0452 0x123c29386f90e32 0xecc78688c1094a) (w 0x233c0bc81810502 0xe044c583c50786 0xbac30287db0f9e 0x8b41c581c68a4f)))) (q (q (q (w 0xf220e3c79f0a4e 0xa0437cc2c1122a 0x1e9c4188230922b 0x18ec06189131a9e) (w 0x23841fb8d491fde 0x26141d984a48463 0x1296175838b122a 0xd341a788cf0462)) (q (w 0x45c11488e3038e 0x25fc3a38783019e 0x71e663848e819f 0x237489980cf11b1) (w 0x235c46d8117048a 0x45e1588d88819f 0xdd2114c5ab1971 0x76e214810903b6))) (w 0x36c82b8ca7155d 0x8c61649079172e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65965332872682040338100460525812359209),(2,252559415088166876883751968787),(3,6980034645),(15,1013416031312281672),(16,900801848755167366),(17,64986515060305552884154408),(19,123709488275657),(20,123709421158601),(21,116561655931021),(22,12953575607),(23,59546533420542504549384244),(24,77380144830927622167339181),(28,257515709381282297887949234194),(29,468425493705203782),(33,7674638256168252833927),(34,348491517758024483265260529258380429369384),(35,100609676443681),(36,105325098433591461916714900946939131838502168052293714343415832616),(37,8892339547155676332065),(38,66497856775238580838645812),(39,569512871704852527901645709457),(40,633902378027481710916028260392),(41,1139543211977056444),(42,1148550411634647175),(43,105015642398833),(50,15032918049),(52,110510113611816),(53,79723788017704),(55,110510113595432),(56,110510650499112),(57,2292152472783895260875244884631598),(58,77380661308229890432180276),(59,2535556245423696234383770617446432),(60,139103321989303),(61,9408924972110761763009),(62,85770296270901),(63,29140413980717),(67,132506789158952),(69,12819292285),(70,139103321989175),(71,70126146709437536547643445),(72,85770296074293),(75,9371648620262064889941),(76,9372026980913873535142),(77,31435023117832311015792677),(78,69827377356839),(79,869295340913229876),(81,563009332753956893),(82,628950009164080207415518502941),(83,30240126844950),(84,292187097019033137788999819302),(85,8322211925),(86,77380661330763833635692744),(87,37783101282028116576337973),(88,326710787595983865716221264173212097110096),(90,5192923303346650373597761194352693),(96,68726724984883),(97,486445391383535689),(99,900789752046477365),(102,563017030543646797),(103,9408875422067822428200),(105,968374535534575763),(116,77077876451004021852266653),(118,671110017394835484),(119,86321663090740),(120,8043753310768690602117),(121,117108525670452),(122,1013427578130890780),(123,116556756394081),(124,116558702747783),(125,495452590638030889),(126,534852968530387177593239650436),(127,572019281996062790),(130,14647246270964299276292),(133,20605326104474070259027782158896259125),(135,30528586971505176942649382),(137,968374534258720808),(139,633902376256405123707021033512),(141,4501284810151336230941),(142,77379554463061319026475165),(143,508942495712141344),(145,77077101647232625978974365),(146,571987392802971689),(147,123709488226505),(148,138546988679228),(149,631415313614002922339463037074),(150,9372085506265330876488),(151,121508518387858),(153,1135037413527691436),(154,382836208453361669),(155,16118715081183692775198667744592756740),(157,572025874367619093),(160,9445881507353623863456),(161,5111761502976050173704969630416949),(163,66498963579883003948712076),(164,9445872500154771898583),(165,802216581328720587424027410441),(171,531454995955195931),(174,20605326104474070259032285758456520757),(177,123616502338691271628070930),(179,563000536124137532),(180,314474553005990655443782287404),(182,1876020),(183,5111761501465224981105808101122088),(185,391858251249393671),(189,123155772473377),(190,8892253987565024190600),(196,100061397131317),(198,436900845800923153),(199,77380144848955216427032752),(217,722987209224468274106188791845),(218,95118829191208),(219,7822320275905384816734),(220,125905692565544),(221,90718635196456),(222,125905154768936),(223,125905155432488),(224,828757449729155124),(225,307043285734533586578026397724),(226,77380550627777544346738844),(227,9445881516150321004748),(228,1026915284114505781),(231,77379554359468629777588276),(237,468430990994759687),(238,17531416839961858464342022),(241,100617059360808),(242,132506654728232),(243,2535541383796364256846417171415072),(244,127005875298344),(245,8781695141206379520040),(246,52291945363584463420923956),(247,9408879927867479810249),(249,819750800901324841),(250,869298644212678696),(252,101717039816745),(263,504453191883726920),(264,126455716831369),(265,77077913344502615705493609),(266,72846340790326953545629736),(267,128105520898088),(268,6789194543930004275240),(269,8560118009300832780328),(270,8560081975006121230376),(271,8560118003803140194344),(272,8560118009300832550952),(273,8560118009300698333224),(276,563012082338537489),(277,38083524784860919811653676),(279,9445881507353758081184),(280,1393950399820065454397329269748445770416455686),(285,269901155030468521481835331633),(289,6328005190341644090209328331171402469522257495628826456408068),(290,15100207189),(291,70124671235671302234996776),(292,70126220505419381507285014),(293,9408924951217557668015),(294,1015908),(295,53332488609865),(296,3837386676580274069545),(297,138554371768461),(298,347127895014201354785712826346176357564496),(302,68726725247027),(305,77077507516122547593936948),(307,531454995955310607),(308,2576175540341027688627392647700553),(309,1148550411030372406),(310,38387453335714109019439118),(311,140203907358895),(312,116558701961237),(314,860287595594170409),(315,436900846740611104),(316,8486515704233505497222),(317,14295048295),(318,37783101295547712356753461),(319,16040190086),(324,2271852729299684337516471925555249),(327,160630559199366955586961374484661665079332),(329,68010047270111171421732997),(330,4612122914324849532960),(334,2535581006341209021044480258056212),(335,752686888506613150203798364169),(338,106114751782952),(339,4686036006805437218917),(340,132503030849576),(341,16118654228998587932967902911433711620),(342,1015892),(343,8855085734207045771305),(344,106114751766568),(345,572025878663061551),(346,132503030833192),(348,633902378470154041184052756637),(349,76473450213997476484194449),(350,106114751537192),(351,132504104607784),(352,132503030603816),(354,9408924968811555643564),(355,8855234388183684874281),(361,85768417288277),(362,172884213794311043373052668386732539232300),(363,348491518001453017426631343840412144771136),(366,1315896431326467554383626808573303838030077989),(372,846777896022474804),(374,2089303612808252278287980057387012),(375,4058752127206894788649),(376,3800421137436625084476),(377,34088551759894),(381,6378301702225318698289288030914694638356386820085162539597868),(382,309514329076704617347842146336),(383,34088551882759),(384,76165905686913643805319208),(385,15302459497),(386,7932955736791659372584),(391,563009331411722260),(392,101717106917416),(393,106115288719400),(394,106115287646248),(395,105565532897333),(396,38388006967746843095261249),(397,105565532897321),(398,105565531840553),(401,531458295094239254),(402,7121168371712996843600),(403,8892339564756990173340),(404,9335137994716076318877),(405,9445881510652964077758),(408,7932969247590541787283),(410,626470506219336878835113705648),(413,1148557008100139191),(417,572025879736918045),(421,70126220825214540153864254),(424,140212952488995496911803569438977681498118),(430,563003285842862106),(431,8191336271656999526550),(432,633902378027517761154866208951),(433,81922609283100),(434,486444291267928137),(435,139100905914525),(436,106115557072948),(437,106115556941876),(438,139101174472756),(439,3833803789797786603230689241767976),(440,1031386441974095889),(443,2109625644956638041442301025427462),(444,4169432591650964299855),(445,42374274384795252355223832895877980201),(446,5111711971772292256281481385705525),(447,1135011021691519029),(452,3210026235790281318447),(456,4686036009553746206767),(465,35667370430758769427865607),(466,309516445619280198076710854692),(468,1876052),(472,572014334193311791),(473,5172611204040269507005712136847517),(475,139650796011693),(478,9408708777334387671080),(480,572025875844210733),(483,436899746758975541),(486,572025879400980509),(487,1013429777355866313),(488,68010268698601747129802897),(489,1012666387638228292889693560853),(490,4612194980716792684617),(491,23295079888788205206822148173639567929810082021420),(492,77077913299463870181965864),(493,9445818439364641030196),(494,9335137992515239993397),(495,9408978994412817670304),(496,1035951623716372582),(499,633902378027517761154663850016),(506,314474553005990649944881946668),(511,55531041890309),(516,8892362086603686486152),(517,572025878663045181),(518,77077212210552893074104390),(521,110621361578704934185582662),(522,1139543211641413805),(523,534854476883373740126638612521),(524,544758907139040309621623595156),(525,9408807857626910089256),(531,423386198628032519),(533,572025879065714767),(534,2535581006341209030048380441034805),(535,72846562322402519974977681),(538,6612318101087008943881802223779846),(540,2535578529251724983796536835424300),(542,1148541614467653782),(543,72846340749784110129520680),(545,37783064352511172675223568),(547,77077913371533560258347208),(548,139646366130231),(553,797212457570738214),(558,20771479561851480493236275650102632476),(560,140202699579488),(561,454910296507867143),(562,1744948),(563,139646366048311),(564,9408825884121792848022),(565,534854476883351222128501760041),(567,4686036009551196028975),(568,4685981958661636603974),(569,628946084066479765022970667209),(572,70126147083293487807922309),(573,238715522013962260),(577,314474552969038610054706028588),(578,314474553042879636692636508204),(579,224306412503116),(581,170161622633074232687277755580624280985621),(585,38386973864499873858363421),(586,307038147283241843596432998420),(590,1148550411634614491),(592,727947130331963052043843059752),(593,4169419074803425943564),(594,347128061897959190564071336087221596225576),(596,9445818464106941358256),(598,574473095154568256077478568134),(599,8855473052020061577268),(601,572025875709927444),(602,572009384579162156),(603,4686036001857030864941),(604,1153061708313092311),(606,3726625152293264719880),(609,436900846203305999),(612,140200484135007),(614,1139528367697264668),(615,563012082607030308),(616,37782510914149167508398120),(617,77077913371533560258298049),(619,7637744768020833730696),(620,77077323035185856701276317),(622,8523620417),(624,38388006927186405009727526),(625,954848891298914397),(633,631422266118178929309148258357),(638,589329278003206851123994763272),(640,1148550411029315638),(641,4686036000755102965813),(642,831929559901807477600748306448),(643,14905541237433698803765),(644,8560302678328783478967),(645,534854476883333206077973372969),(648,3726679198785985650717),(650,47832715681845),(654,215419098289421144135301373970),(659,2843688057486068204070639136467281864768782376),(660,1040437629144195247),(661,9298113876332685008950),(665,105007722962973),(668,28110698524368806665691140),(672,3800484189481346703401),(680,802222928558244474498472001585),(681,9408884439713645781196),(683,51682885550102),(685,67103315556994605969236006),(686,14363033724),(692,631425893485888556901463408668),(700,77380144848942020676681768),(701,132506789388328),(706,33853944789819433645621292),(707,1159777602312544090738322113390610054725926952),(708,8892371100951109099721),(709,1135023664799686749),(710,563009333223759925),(711,257522661221307970811783872528),(713,8523368657783106977924),(714,4169419068206087512105),(715,88517196308560),(716,38388006922695450907066412),(720,53332421115933),(722,53332488675393),(723,76775645023141755612676297),(728,508960089374457885),(731,128108608659496),(733,846777894210412596),(734,14905532220887924064300),(735,27203967239142594794635270),(736,2576175540341027697636788979294230),(737,34155475169369098644045873),(738,572024226576769071),(740,725148263845912629),(741,35737752207393),(743,963886880704430134),(744,9298239982616856305696),(745,633902378027459208862622097565),(748,8892235973168259457064),(749,138552693456949),(760,7932969250889076342836),(763,8302025745498272915613),(764,16979255381),(767,70126147029221700077625397),(769,77380144799410672119767247),(771,128108474212392),(774,563003284097785909),(775,534854477731978015660810477628),(776,132506789404712),(778,6378295569249451729152295339330102618874267515512106586046485),(782,292763115857379348),(787,8892375605649576943782),(788,1148548761964454078),(789,628946084029577262529404018834),(790,572024230805119023),(791,534854476883319679885928472617),(793,963886881375584320),(796,128108608430120),(798,563000534983155748),(800,15089819474207067652100),(801,2535593387252685398421314889621525),(807,11602052053148239300121159138633121481348237066276),(811,68725852823612),(812,631422266339602872852506402898),(814,4686036001855420047430),(820,4353900032386247565359),(821,309512213788597724866498904108),(822,77077544396111991228653718),(823,53332153114644),(825,4381527874628597679117423983648821),(827,562985691106353184),(830,572025879535558743),(832,72845824385085578860331144),(833,463926289976598566),(835,4169428079254102941764),(836,4685981960860659482665),(840,963886880704495670),(841,37783101295547710209122345),(844,3245574294492023746230093177331753),(847,9408924951217289035828),(849,8080543201829485658269),(852,1080992018976014377),(854,2576175535504770962805170025103432),(855,37782510860104872468250647),(856,534855082268683806469490794558),(857,38388006927186405009727496),(858,68725987041312),(859,70125999554384591188443332),(861,4503229787092090927158024120754217),(862,7822320292946741272648),(863,628950011636358267000452472885),(864,2576173057811229875645282114568212),(870,9408979020803848462524),(871,72846303856306410151280680),(875,1771072099552969424901),(876,20605326104472256427526957901730455584),(877,38387564205345130936868932),(878,37480722248663321169739820),(880,4686036006805437251688),(885,53332153114692),(886,35667149065323533620912175),(887,9445872489157440684189),(888,62128246136873),(889,69827176570927),(890,9445746393866841956512),(891,77380661380308377942892584),(892,8892127816400337502248),(901,2535558722513586158556376606343209),(902,906210496653208166023113195598),(904,38085258954455229361668140),(906,77380587521266241588404369),(907,55615199843201665932361757),(910,531478088451285014),(913,544758604907589913963547304068),(914,37782769240641387679522869),(915,631425893449107672498221351069),(919,9445881507353757933693),(921,70126147029229946549542972),(925,37782769240641937972109348),(928,9445881514500583702732),(929,633902378027490730761478856880),(930,37480869791098411579678748),(932,30575955898485086596765257054385004617),(933,4685981958661636341798),(934,2535578526833688850093398754164756),(941,37782769240639186508480532),(942,20771459321536975410958306730318102536),(943,69825297104947),(953,67103315980346163873636405),(955,35665599322618872151064580),(956,9445881510652964102334),(957,4686035980413466746921),(962,2576175536109455283082613892792364),(963,7121294493397982355496),(964,571992890495352854),(965,77380661164109204261437480),(966,77077211823232327721869353),(967,855785096552505384),(973,9408979015306290380975),(974,19608222563471558810744461236487110660),(976,62129319895125),(983,454892702644117542),(987,1148557007093506231),(990,21103888037223748103292430928730079285),(991,69826371108926),(992,1153061707239137452),(994,37782510959200007860224032),(1010,1416263397510136825062868443362391013231804460),(1012,563009333559205917),(1013,633902377325937933076073472041),(1016,213856219611140),(1017,436895898602283028),(1018,1135033564229763177),(1019,218254266122244),(1020,7969952819826344042629),(1021,213858904293420),(1022,222652312633348),(1023,224851335888900),(1024,37783101295547712356818964),(1026,468429891147636781),(1027,3837386693624248025165),(1028,3350793),(1029,47832917008403),(1030,1819489987679658030),(1031,85767611654165),(1032,37782916828106973918961705),(1033,16108011625),(1035,3252501),(1036,3726656680789190975524),(1037,3350805),(1038,418870503634346005),(1039,3318043),(1040,309519165997400627436425879556),(1041,1148550411634647206),(1042,563017027187785773),(1044,2400521),(1045,3252517),(1046,106115287662644),(1047,3350821),(1050,3252519),(1052,531454995955261447),(1053,216057927548972),(1054,572022031244566587),(1055,217707194990636),(1056,1319623416538112078),(1057,222105241501740),(1058,224854020571180),(1061,119687788433222472697184272),(1062,19608222563472465689554106493138509868),(1063,213861052039244),(1064,216060075294796),(1065,37480242601799905253621788),(1066,2474746156326073295823278390738994),(1067,20605143555348208803257764455995637780),(1068,1148550411634647238),(1069,3350845),(1070,7423673909982550660257605707481129),(1071,35737685065757),(1072,508946894631018513),(1074,3252549),(1075,1148550411499913318),(1076,3318085),(1078,4612217497064990793783),(1079,633902376256405119307027480616),(1080,3252551),(1081,3318087),(1083,222657145061452),(1084,14647120165776485146642),(1085,217709342736460),(1086,218259904036963),(1087,224307217989731),(1088,436895898267099168),(1089,2535556246330833320955260441108520),(1090,633901768509583003671746486313),(1091,3318097),(1092,58337681405931764137042065),(1093,222108194734179),(1094,72846303851792363083071528),(1095,77077876473537964384149687),(1096,69521425950597087592112275),(1097,5192928275964873094176271323553833),(1098,33854018585813373099032620),(1099,3726625148993387438100),(1100,38388006963242141405921340),(1101,77378373754336014173110312),(1102,1013427578131185728),(1103,3984965149812410720297),(1104,3837377668281373466665),(1105,77379554359468629979152541),(1107,139093925765189),(1111,35667148849124362691092516),(1114,959377234770149510),(1115,1134992872366907445),(1116,125357748199465),(1117,18135842856281024290144260),(1118,18135842856281025699545094),(1119,72846230253995843654844549),(1121,85771571437601),(1122,7896071240446439505981),(1124,139102583029846),(1128,172883715516376598521623773845392886022188),(1129,55615199897253658359308340),(1141,32644834507276464907649044),(1145,954848889419759649),(1146,1139528367697559616),(1153,1040457422434017446),(1154,152463782373004307594579754684818475499536),(1155,38388006931717495716503634),(1156,77077507516135194125517000),(1157,270245117720600596),(1158,1153061707843297487),(1159,69827377766485),(1160,563017030140911676),(1161,37782769240634789804351524),(1163,132503634845736),(1164,5963285945833097349437124338106409),(1165,139103657705574),(1166,69827377635407),(1167,562985691710398481),(1170,1876092),(1175,4612172460519162650677),(1177,110016861775403971802210345),(1179,508963937866719277),(1184,1157494381789184064),(1187,37479061875055254558834716),(1195,37783101264013718066749493),(1196,123615026513588734533140508),(1197,2068966730215651793863039443591174),(1198,100063880069172),(1199,38388006967746843095203917),(1203,2535553758662547331754168758362118),(1205,3099219652964123844614),(1210,210474894029341685010047090692),(1218,1148550411231879358),(1221,35738154885149),(1222,4685981958111478079561),(1223,463924093772251215),(1224,9408979020802506023069),(1225,572025880072405054),(1226,69827377741879),(1227,968378385771577479),(1228,563009333223923780),(1229,140200686117036),(1230,69825297276990),(1231,35667370430758767011749929),(1232,1148544911525994536),(1233,463922444504735766),(1234,69827377766455),(1235,8892344059559383851165),(1236,1135037413527888044),(1237,572024230469492798),(1238,67624126308374),(1239,423386197889835030),(1240,531458844581601302),(1241,47832917008437),(1242,562985691240636436),(1243,69827377725500),(1244,65289853135170858824146985),(1245,4353900032386247680047),(1246,9445881516150925041879),(1247,72846488526432222370603048),(1249,3837377681477190885412),(1251,101709120978984),(1252,25389729855899471700000789),(1253,459414445824065576),(1254,802216581217963555740656402436),(1255,1040450275608436886),(1256,4612154448320548741165),(1257,30240126828564),(1258,1157548813655220406),(1259,30226466282644251840389124),(1260,131400163139639),(1261,896317493198602372),(1262,1035951073892573280),(1263,572024229194113079),(1264,2393601663235494875751217205944349),(1265,69827377872958),(1266,9297830123167076024372),(1267,30240126607365),(1268,77379554490089513793355921),(1269,2535603286540910609444941814972422),(1270,9445872508951536042172),(1271,69827176415294),(1272,3320765255823988736044),(1273,564565947767268582812511805481),(1274,968384434159108228),(1275,4169459613798752862253),(1276,5192774759006482977148132640604180),(1277,9408884439712303341743),(1278,8560262140434176327816),(1279,572025878998425653),(1280,9445872508949925167261),(1281,7969952819276588228755),(1282,16107995241),(1283,38387748699819012279222310),(1284,140200551833772),(1285,125352715100269),(1286,9445818459157528158248),(1287,534855081420070523736198406197),(1288,314472437459597811936282525732),(1289,508942496181952557),(1290,46733808001044),(1291,572019281996005438),(1292,2069016245399113288403397306892294),(1293,42540468503560562944404174660529979548),(1294,72846562326919316090921136),(1295,37783101295547712356712501),(1296,2393581855892044644521195136663556),(1297,61026586763311),(1298,8523538487),(1299,572025878662783005),(1300,7969952819276588228756),(1301,53198639728292136364343429),(1302,139103321989174),(1303,571992890495352870),(1304,414377898989232148),(1305,33854018585810625662386222),(1306,887266306565939270),(1307,69823350833184),(1308,109960826789897),(1309,3320765255821304053764),(1310,255033179546553311831286497284),(1311,563003286044147789),(1312,32989040255012),(1313,178676679950412),(1314,436900847076114449),(1315,572010484829143110),(1316,531458844581601318),(1317,83017289097269),(1318,571992890495377446),(1319,65289853135177458309832745),(1320,3837377660034230853670),(1321,5192928284428276569550563193364628),(1322,69827377856604),(1323,436895898602479645),(1324,3726683695789549985833),(1325,4169432591651031146543),(1326,8412616123095850721344),(1327,68726725025851),(1328,9445602264932789231649),(1329,9445818464106941382829),(1330,77078319244940828349309135),(1331,562985691106377760),(1332,563017031214440493),(1333,62128917299217),(1334,454914145604223049),(1335,414377898519330836),(1336,9408807857626910064692),(1337,633901471333153050184327233708),(1338,37783101318059662709833774),(1339,5172564151737207293625306995982406),(1340,8412616117598292582454),(1341,68727664648261),(1342,25692736177649662017519660),(1343,4169401049959085973512),(1344,1026930671908069381),(1347,140203706269759),(1348,4169324478868675223593),(1349,123709890871453),(1350,123159597318240),(1351,68725651431484),(1352,563000536661000252),(1353,4169419070955336572998),(1354,382843355278901268),(1355,30829305680793252013326340),(1356,436895898602676297),(1357,436900846605959197),(1358,4169428067157797052452),(1359,70126220757660545743331415),(1360,122606351818844),(1361,47833118335014),(1362,4686036006804832821277),(1363,391851654649405462),(1364,563017031214735452),(1365,160950643255229123010412724228),(1366,4612140932571314167849),(1368,8523260544995784310824),(1369,37936842579973),(1370,531460493849042982),(1371,69825498677277),(1372,563017031214342189),(1373,37782510923150869070675997),(1374,1751935993403334700),(1375,69827377684545),(1376,68723436593172),(1377,37783433377475084505653318),(1378,37782769249625495042334743),(1379,13825794191),(1380,77380661380305078736986269),(1381,633902377621630835392587038910),(1382,77380661375804228559888590),(1383,53836025999096060387258249343827771396),(1384,77380144799411770893017245),(1385,562996688168656916),(1386,6571810230749138825169523169632326),(1387,77380661294677851206230038),(1388,77380144857950869467300013),(1389,633898146455067176532620738724),(1390,633898146418155660241722908712),(1391,1040455223477985487),(1393,972895730301067411),(1394,68010194790013415992754316),(1396,1148541614467588279),(1397,106115557081245),(1399,4353927054535982620710),(1400,557140121105158536195325821085),(1401,2292169807571370176393482675994628),(1402,1080989263283650620),(1403,508966138500735024),(1404,38387490413869084560539692),(1405,455617247499208736162452267081),(1406,69827377684535),(1407,55615199843208263807606836),(1409,9408979018055069393053),(1411,572019281593229374),(1412,122602056753181),(1414,7933059331129169125523),(1415,572025877857476637),(1416,563017031214735420),(1417,4353927054535982473254),(1418,4612194982366663966756),(1420,47833118335026),(1421,1148557008704381135),(1423,36876591371250382383013941),(1424,463926292795432998),(1426,468430991934283783),(1427,51839018519278748386994819051248711785115019085895743742255874052),(1428,69827377741886),(1429,69827377684542),(1430,1148524020201087142),(1432,55616048501530842670792756),(1433,9445818459157327061168),(1434,8892402627247341117606),(1435,1148519072331563174),(1436,126457259827241),(1438,38387748713329810557501487),(1439,51682885672982),(1441,572025879736934494),(1442,2292169798502987674237165998489604),(1443,77380144857962415681773744),(1444,1085494519158849702),(1445,3837359656632179826705),(1446,70126147069782688925884552),(1447,9408924972110761762992),(1448,508966136420106257),(1449,131956697014313),(1452,35667370430758768689618982),(1453,631422266376491898638158921885),(1454,77380661434357069687365789),(1455,15436906601),(1456,9408875425917187055816),(1458,9664471073),(1459,1824011181775077452),(1460,77077913376038258994585776),(1461,140202632265839),(1462,56631627399206),(1463,131951059410985),(1465,72846304040972138493051015),(1467,131954818285649),(1469,3394583758416736583686),(1470,9445881505698315427862),(1471,9297978754048064987190),(1472,140754602934335),(1473,77380144857964065217847501),(1474,30226466255621554296102916),(1475,309519165997544756919897989124),(1476,131954817966121),(1477,9298185943824139460677),(1478,463922444504809545),(1479,69825297047574),(1480,68725987065885),(1483,32989040254996),(1484,1148519072331563158),(1485,69823350931488),(1488,3837377657284981997573),(1489,222657480679500),(1490,631425591254541697852643811367),(1492,131956697792617),(1493,1026930678417924150),(1495,131956832239721),(1497,563017029201076269),(1498,46733271146501),(1501,454896551270432809),(1502,292185285143130397319258210311),(1503,1148545463832207567),(1504,4612194980714644938793),(1505,27203930345656096844718084),(1506,4612172464368527310884),(1507,3136320334185749331972),(1508,4169432588350818648072),(1509,508960090381459488),(1511,382843355748802580),(1512,31131979875570177766735876),(1513,106115355779217),(1514,572022030372397118),(1515,1837530776884428881),(1516,86321663098932),(1517,463926292258414633),(1519,508942496047636512),(1520,941349636483694696),(1521,702630267856863264),(1522,50583642480660),(1524,37782363340203724858834988),(1525,53332421550112),(1526,15053052124237375643680),(1527,53332421550148),(1528,572010485097603104),(1529,8855464082210779111476),(1532,495452590436827177),(1533,37479061866046405432672284),(1534,508960089911697440),(1535,62126769496081),(1536,9445818456958974992544),(1538,69826371133495),(1539,1148536116775346377),(1540,508960090381475872),(1541,69822679752751),(1542,391843407506776071),(1543,62871559003799854209179781),(1544,1148557008100139198),(1546,69826907979835),(1547,69826908004411),(1548,9445602264933594439713),(1550,563012082607079492),(1551,563003285440167968),(1552,572025879736918076),(1553,19345063877848428137775132),(1554,37783101295547713162223652),(1555,53331683303456),(1558,4362461201),(1559,68725651234869),(1560,68725651234845),(1561,572024230804594735),(1562,4685981958108189401125),(1564,2292184663456304618860934349520912),(1565,33852284393686771224117264),(1566,3984965149810598518789),(1568,1148524020133584948),(1572,999917329072070806),(1573,1148557009375387855),(1574,1148557009375445182),(1575,1153061707239137463),(1576,1148550411030372535),(1578,118209782145156),(1579,85770296336469),(1580,38388006990269788900204597),(1583,68725651152941),(1584,563007134804648013),(1585,68725651284027),(1587,3837386691972967055367),(1588,4353900032388327940143),(1589,9408974517205159870566),(1590,4612194980716322824252),(1591,572022030506639422),(1592,35667149065323536305479753),(1593,21103786602893413748318751897244205088),(1594,4612154448319676522569),(1597,20771479616326887109168025268530839593),(1600,468429892825489444),(1601,2324537475457372700676),(1602,69825297129531),(1603,77078356133924276428005577),(1604,9408924972110560370878),(1605,1071984270166909129),(1606,1085498367583903945),(1607,1148550411634532553),(1608,4353900032388327727111),(1609,56631627014151),(1610,15053052120388346691657),(1611,4686022498754461556768),(1612,563007134804353069),(1613,572025876515348512),(1614,4612172464368527114300),(1615,3837359664329499680776),(1616,4686036006804967399511),(1617,68723839295520),(1618,722987208486467894123423760388),(1620,468396903785209861),(1621,77078319199900433626169534),(1622,1148550411231813822),(1623,60480052568102),(1624,69827377766462),(1625,77077913200375332196450464),(1628,62128917282833),(1630,436899745617936407),(1631,468429892288651341),(1632,972895723387936791),(1633,562985690770702365),(1636,68725181653069),(1637,33853944789827131569438764),(1638,33854018585804027250196524),(1640,27204004132632391682940934),(1641,9445818460806795624557),(1643,309510702373046261654355296300),(1644,1148550411634417830),(1645,1819489987478298665),(1646,1085495069048758447),(1647,70126220946838673564442760),(1649,2576143346645639595222488381243436),(1650,1040453574143320214),(1651,8265141262350884077718),(1653,972895730502393991),(1654,1153061707239055532),(1655,572019281996005441),(1656,170159960834390842209610598082578957656096),(1657,1148550411030372524),(1658,1148550412104114353),(1659,14905473675745324285998),(1661,77380661380308376600780976),(1662,9408924972109419585729),(1663,1040453574143418569),(1664,554003234286264358),(1665,563003286043754525),(1666,1824027674583752780),(1667,572024230267854903),(1669,4612194982366664065072),(1670,563003284902903825),(1671,132504104681649),(1672,1148541614467653830),(1674,122060219670551),(1676,37783101295547713162223684),(1677,981902929958609095),(1678,77077913344508114606137545),(1679,3984965149814424215629),(1680,4612194981816908029997),(1681,68726725288027),(1682,571990141984759834),(1683,574473094970082798742581878982),(1684,9445881515601102094542),(1687,7969916788280344584325),(1688,8191327264457543311495),(1689,64382863906313925882445969),(1690,4612122903329397538845),(1692,15089670863666976956420),(1694,572025877991931983),(1696,53331616145440),(1697,6612657301796372035301741402112072),(1698,328789163828887559),(1699,292188005410719004115774095439),(1700,68726255427661),(1701,463906499438460975),(1702,562980193548083220),(1703,35667149065323535231688772),(1705,2555860939762476901350322098241609),(1709,5172564151737207253092909745405990),(1710,563017030878896181),(1711,563017029805154333),(1712,123709890928846),(1713,15053106176229601189969),(1714,563000536660934676),(1715,1148557008301646014),(1716,34156213156219589218418733),(1718,9335137974922451017888),(1719,21460573363691889757585447),(1720,563017029335392285),(1721,1148550411634352305),(1722,454910296508121096),(1723,572019281391788079),(1724,37783101295547711215902773),(1725,66497856775238581174181940),(1726,105007051874326),(1727,1148557009173881022),(1728,508960090515644448),(1729,4353940564784773193801),(1730,572019281996030017),(1731,1004356048922083357),(1733,77380661380308926490812592),(1734,53332153114679),(1736,29319956412394514099322924),(1737,562979093835259945),(1738,37479061866046405432614940),(1739,30225949719762040749342724),(1740,1148544913673740489),(1741,69825297080375),(1742,572019281593180192),(1743,53332488675408),(1744,53330676514871),(1745,508960090515800137),(1747,53332153073729),(1749,4685981958661636489263),(1753,126459138875433),(1755,3837377684775725768740),(1757,153824911881255357140351893032896446406709),(1758,77380144848956865694474416),(1759,454914145604149268),(1760,572019281996062765),(1761,563003285574426689),(1762,35738289020960),(1763,72846562326921515114274992),(1764,34088551882774),(1765,4612194980714980483113),(1766,4501537032622733451317),(1767,68725987008541),(1768,77380144799411771899830473),(1769,8117540287063193264261),(1772,172883050780674343712721709216983989731372),(1773,77077876473537964384174254),(1774,1153061708514517214),(1775,4353872999243007352887),(1776,562985691240636445),(1777,8302025743298712903840),(1778,69823350833169),(1779,69823350775825),(1780,572025880340602925),(1781,224308895670348),(1782,292763116192899092),(1784,382841706145816605),(1786,4686036000755103023157),(1787,468430989786751023),(1788,1010196855121254340687550840876),(1789,35738288988177),(1791,572025878461554743),(1792,2576158206761814298244303869558828),(1793,122060287959175),(1794,53330676531248),(1795,53330676473904),(1796,83419017873729301931794436),(1797,68010268680581851062206621),(1798,572025879736934462),(1802,20771459321537581091519884136314142785),(1803,571992890495377430),(1804,4169459613796873543697),(1805,4169459613797343305769),(1806,562985691106394148),(1807,4981035277801776291860),(1809,1148541614736023735),(1813,999917328065290387),(1814,53330676531260),(1815,100616455241791),(1816,72846340934460285912645768),(1817,584371778990724007074964283556),(1819,2072628),(1821,69823350874141),(1822,119989282180510362326441990),(1824,30829748465705265861550086),(1825,562985691710398496),(1827,4612140935321771057205),(1829,2089249138005804045390101610545156),(1833,38386715538020300621275180),(1834,5963320608758734235036160794886150),(1835,9335137998564367016093),(1836,1842018980395655174),(1837,563003285440069692),(1838,123709689569481),(1839,131956832010345),(1840,9408979020801432281245),(1843,563017029805056045),(1844,53332622778385),(1847,563000534513369133),(1848,131957436235919),(1851,3837386693624247951396),(1856,572025878662881333),(1857,1004367593928802326),(1858,53332622876701),(1859,69825498619933),(1860,1153061708514517182),(1861,15089760920264280948740),(1863,106115288719412),(1864,5192928265382676990855906528378902),(1866,4058752127208774099017),(1868,5172638443557316751253578446143660),(1869,1085494517682479270),(1870,1153060607592603709),(1872,1148557009375207613),(1873,9408979020804318355649),(1875,1148557009173881015),(1876,35737819324454),(1877,4612240023311276949550),(1878,34088551882790),(1881,9335137996365679403184),(1882,1148557008704118973),(1883,1139543210634780829),(1884,1148557009375518910),(1885,454893802491289620),(1886,1837521980522930254),(1888,463926291520200745),(1889,5192923328738667914020240177209492),(1890,463926290647785513),(1893,1148557009174143198),(1894,4353895502397200211990),(1897,531458295094239270),(1898,572013781216305193),(1899,123314270987379752888311884),(1900,495452590638293065),(1901,139103322218702),(1903,9408979018054733668509),(1905,8892344070555641061533),(1906,4169432590551519699012),(1907,508962288800735305),(1908,70126220825214540153888823),(1909,2535548814156867580247910194921476),(1911,563017029335531597),(1912,5192928280498898779469990621315256),(1914,722988418703555085364703068164),(1916,508960090045882400),(1917,2393576901411988894337161191063624),(1918,14362787959),(1920,1144031959606591520),(1923,4612194978517903646793),(1924,26296165952668867930267652),(1925,1148541614467629206),(1926,77380144799411770892746909),(1927,508963937866604583),(1928,8781695141206782714022),(1930,1040455223679312073),(1931,60482389106810409663770859335569694761),(1933,38386900045993434027507756),(1935,123709689569425),(1937,51682885427219),(1938,1035953270835454006),(1939,1080917243191697440),(1941,1071983720276877513),(1944,314473646016437503046470606892),(1947,27203967239144242988359686),(1948,9445881515601101832366),(1950,2656412220204165152772),(1951,161079661477892),(1952,247606143699950350403966746630),(1953,19647295310230786880356356),(1954,4169459613798484222000),(1955,30829600855720029130375172),(1957,139103053660317),(1958,77380144655278989489971345),(1959,4058752127205888040982),(1960,1148524020670062645),(1961,572013781216305199),(1962,999917878961954963),(1963,1751948085346484228),(1964,454892702778335252),(1965,2292179711696996144672912345350188),(1966,17047535735),(1967,563017030140936269),(1970,9445800424966601416864),(1971,38387896309805347112812623),(1974,4169401049959085973511),(1975,454899300049502253),(1977,1918587497101152796676),(1978,14905478154053499658272),(1980,68725181423645),(1981,1148548761762848940),(1982,34156250045217882449068076),(1983,563003286044188737),(1985,130857454854183),(1986,563003285440184340),(1987,117657878831238),(1988,61964864639088882328150158),(1989,130857454854279),(1991,3689691127350883926025),(1992,463901001410486280),(1993,463904850171043881),(2000,122604070346807),(2001,8892371098751414640836),(2002,69823350931504),(2003,51682885550135),(2004,572008833883758630),(2005,427876053151957025),(2006,508960090515644481),(2007,562996686356914205),(2009,1148538315932745878),(2010,468429893160902701),(2011,1842007985816510510),(2012,8117414157133615939717),(2013,31131795439656287464644612),(2018,37782252628212986168188974),(2019,3800484189480675614761),(2021,106115557081140),(2023,17282012711228561125202492453550333956),(2024,68726725238869),(2025,8227819878902483312678),(2026,69827377872990),(2027,35738154770449),(2028,572024229798355023),(2029,4612194981816908029993),(2030,69827377856572),(2031,69826572460049),(2033,4685981958661636603942),(2034,34156176249234388490338350),(2036,68723436593188),(2037,454910297112125460),(2038,68725584339012),(2041,14905261978522338271264),(2042,3837377684775725506565),(2043,4169459613796068098093),(2044,572022031244599355),(2046,563017030879060045),(2047,68010268698602296885616785),(2048,17531453724441157293981700),(2049,508942496182009897),(2051,68726724976693),(2052,680113367083835445),(2053,25389656068923176257732614),(2057,572013783632502857),(2060,563012080190865453),(2061,508967238012370989),(2062,4501284810151336255514),(2063,77078356138419077612617814),(2064,30829748429675369062522886),(2065,15435898921),(2066,4612235519711716900941),(2067,468426593351049284),(2068,1819524072808636460),(2069,4685981958661636407358),(2072,427877702889340951),(2075,1745020),(2076,127558852329543),(2077,1819487788119474205),(2081,309514329703916443748513726508),(2082,27203930345656096844718101),(2083,51682885427238),(2086,35665710034617308832768041),(2087,240187571441019951737509085201),(2089,69826370822199),(2090,436895897461628957),(2091,1787975784867209222),(2092,77380587377133459648290849),(2093,14905261979071758606377),(2096,468412297619251205),(2098,2072660),(2099,2072663),(2100,10469777441),(2103,486444288650321940),(2107,66498779238544706290983045),(2108,68725584339004),(2109,1744996),(2110,1010190507854859483463891394592),(2111,117101545463845),(2112,563017030409093165),(2114,20605305822063862181305002000046735396),(2115,10469515297),(2117,11953868503918762827785),(2118,139100435546166),(2121,105558955188277),(2123,16949563708181030193928527322701692967),(2124,508966138500735047),(2128,8191345273908451582099),(2129,3726535066004918345748),(2130,2072676),(2132,104465954168871),(2133,454899300049461268),(2136,563017030409134125),(2137,1015860),(2139,1819484489450373164),(2140,3099179116718851145732),(2141,819252),(2142,1040457421293019176),(2144,172884214058017037191601902706234969505836),(2145,1044962121572868231),(2147,454896551404675113),(2148,468400752277233669),(2150,454892702778236933),(2151,1783487578738401321),(2152,252558810735946541210676813830),(2153,633901772789443812001715757097),(2156,1783494178157273166),(2163,454917443333464069),(2164,77380144857966263972503728),(2166,4058752127208505663561),(2168,8818548027131586863177),(2170,468430991934496847),(2171,217707664891948),(2172,1148524020133707828),(2175,27203708975713964821717033),(2176,436891499951816733),(2177,4685981960860659916841),(2178,981901830581199045),(2179,1144000075715584033),(2180,727940178934492593807220351012),(2181,1148540514956067020),(2182,2656506796896321347588),(2184,819740900598399009),(2185,4685981958111276490793),(2187,9445881515601102069975),(2188,418865005472260125),(2189,69826371108911),(2190,3099219652963989602310),(2192,802216581217963559589350285382),(2193,270246217769000979),(2194,33249297426088228964261943),(2195,901254202544546668358113001492),(2196,1035932929870848134),(2197,314474552489441285133971152949),(2198,16107765865),(2199,1035953271506542656),(2201,15436677225),(2202,8560262142083443753095),(2205,4538394495273078022217),(2206,1004359347591594057),(2207,8486321985118030757917),(2209,8781695141207252517064),(2213,1148550411634352318),(2214,1148550411634352311),(2216,563017030140862524),(2217,1013431976379195590),(2218,1085494519158989007),(2220,140202699579596),(2221,309513120224685469469543284740),(2222,4169459609948582707241),(2223,13429734148748914237484),(2226,1148550411634589889),(2227,382843356084346909),(2229,562985691710398512),(2230,33853944789817235360546820),(2231,309518863323345474196097916981),(2232,51133398310982),(2233,680113370640605237),(2234,32946770778245046251143196),(2235,1148557009174143191),(2237,534854477731978009061391564837),(2239,4058752127207096115207),(2240,50583239294995),(2242,53332488618047),(2243,1148538315999994006),(2245,4564077012883461696696524970369079),(2246,563012081533165641),(2247,563009333559468052),(2248,1148541614467752086),(2250,562996686692261908),(2251,309519165813126850280407080981),(2253,572025879736918108),(2255,563012082606710829),(2257,4612217502563153141830),(2258,4169401060405856100425),(2262,67625804152854),(2269,563009333223759901),(2270,563003284903239712),(2271,4612194960923569856553),(2273,14647093138680357363716),(2274,562985691240636452),(2276,121510330744989),(2277,9371648620262064881744),(2282,70126220870269782511984775),(2287,29140346839060),(2289,563003285440143392),(2293,2576175538829833489089161882615852),(2299,58337533705856942135672968),(2301,563012082741321796),(2304,4095645602710534299716),(2305,314473646569884865102522949700),(2306,807168341448901064183173947460),(2307,572010485164662857),(2309,968375087236694163),(2311,117108525670534),(2314,123710025162956),(2315,1000293939491215002092498681888),(2318,4169459612147606102033),(2320,309519165776192822588979085341),(2321,4612194960922965811241),(2322,100064081977431),(2323,213859374194732),(2325,105561640116311),(2326,14362148949),(2331,72846340893926240267346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2705605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c54c81d91441 0x3d043fe8df90682 0x2dec06d80e31cb2 0x16ac392824f1cde) (w 0x3bc21bac2c912e2 0xeac3ec87b706e6 0x1d1c192819a8e8f 0x239427c88e707be)) (q (w 0x3a1447d43258626 0x177474288f087bf 0xc944a9833b0e8e 0x33c46a831311be) (w 0x237c0ae88e4864b 0x397c46c83b92166 0xc96067832511c6 0x6fc03581e30431))) (q (q (w 0xaf412a800f15d6 0x32e42ee88c11eaa 0x233c47081b709f2 0xc4c2d5872511ca) (w 0x15fc46f8f790836 0x4aa0dbc8d911aa 0xba41118bd90562 0x6ec2dd81e30d72)) (q (w 0x29c4596816d0222 0x106c18981f521f2 0x33c46a81b70257 0xc942bf8b611cbe) (w 0x76c4ab8374836f 0x95646c88df0f06 0xba406a8e1f17b1 0x18940bf88cf06d6)))) (q (q (q (w 0x239447084f9037a 0x16ac57f824f062a 0x95446c88df062a 0x397c19281b711c6) (w 0x1dbc47c41b7819e 0x3a84028425591fe 0xc963ee88e711aa 0x123c4708eb70169)) (q (w 0x1f744738c4b0ede 0x238c5b090b30d16 0x2baa05ac8d9064a 0x233c1d580510f1e) (w 0x1f741dc89c711aa 0x42ea35ccf7906eb 0x1e3e35c831515fe 0x396424784911bf1))) (q (q (w 0x76c2bd8b7b0e86 0x39bc39588e1049e 0x1a2c39285ab0592 0x1f745b082bf11c6) (w 0x6dc2bf80b50f1e 0x6f456d4743819e 0xafc47083d90af6 0xc5457f8b610fba)) (q (w 0x6dc2bf80b50e86 0x2d646f88d9019e 0x233a0dbca2d11cd 0xee44e388d501d2) (w 0xf6618980e8837b 0x6f60db8f790379 0x6541b5811707d9 0x4aa08bc3150fbe))))) (q (q (q (q (w 0x1f7c0de88d5222e 0x6f604688e68257 0x2acc14e8be90a95 0x76441f87f720ae) (w 0xe044d88a490206 0x8c41a983410f9e 0x23948c688e303b6 0x6f425787df0f06)) (q (w 0x2d43028e5f0256 0xc92095c8d9019e 0x3a8436642318d72 0x33c118812a853b) (w 0x72c02481c6864b 0xe046e48a490202 0x3ebc4678ad11146 0xafc3ef88e311ce))) (q (q (w 0xa743028cf3045a 0x33cc10983250f06 0x33c05a812b0c0a 0x44a401082188093) (w 0x1d41f2886f01f2 0x314408b8369036a 0x33c15f87df062a 0x18140958cf30092)) (q (w 0x2f22010c0cf016a 0x20fa024cab313ce 0x7643fb90b91582 0x372452482350206) (w 0x1d63bf83811336 0x167c2d787a71eb5 0x8601088da816b 0x8446e9133000d)))) (q (q (q (w 0x2d74247402191b6 0x33e3ea8c4b0572 0x3e61648e6f0e99 0xf2a095c4eb184d) (w 0xe3c1c280730b86 0x2ff409588771eea 0x84e472807397d6 0x86646f88d700ca)) (q (w 0x1ecc30486e719d9 0x1f546258f4b091e 0x239c116c9911cc2 0x233c14a82b991aa) (w 0x237c46b905500ca 0x61410942958432 0x233c06783008427 0x235c1098df105d6))) (q (q (w 0xa5614a88df0042 0x1bc0b784110bfd 0x3d54470800f0c0e 0x2354473827d1a62) (w 0x321c2ba860511ca 0x9f41a4888282df 0x321c47188e511ce 0x312c76d416f82de)) (q (w 0x3de454588ce84fb 0x21c46a88e70a12 0x18143ed8dd104fa 0x172456488fe8603) (w 0x9f418083259be2 0x14843ed8dd10c6e 0x5be2ba860502de 0x23545af8a0d0589)))))) (q (q (q (q (q (w 0x9f419287db0a42 0x14843ed8dd10c6e 0x15d4302816f1026 0x236c46b8021052a) (w 0x1ce0c2807282df 0x9f6003896312d2 0x25c44b4808f0155 0x246c0478980852b)) (q (w 0x2ebc14a868512de 0x249213ec27d0cf6 0x1f1214ac965011e 0xc0605582770b56) (w 0x239a14ac185052a 0xd2405583259192 0xfb4043829487db 0x23c4bb42958cfe))) (q (q (w 0xa5448d89811c8e 0x9f4043922d11be 0x237213ec16f0042 0x14c46e64295848a) (w 0x5bc14a827c8823 0x2e146648d9e84fb 0x1bac337898f0036 0x16ac296844d041e)) (q (w 0x24ec342867f11ce 0x227431988f51272 0x5bc010827d127e 0x9f671b816f91b6) (w 0xd8c17444af91ce 0x33b419b834f036a 0x16ac30f85dd0f8a 0x44c46f80470622)))) (q (q (q (w 0x12bc3cf87ef11aa 0x3852284c72b02de 0x189430f84bf1992 0x17fe2d580470aff) (w 0x237a2bfc5ab0afd 0x5bc25788d50bfe 0x142646b88e30a12 0x1942d58c6319e1)) (q (w 0x296c7e745ff889a 0x18ce31d8c1d003a 0x309436287b111c6 0x237c2d58c630bfe) (w 0x14240b78021095e 0x238c032857e895f 0x5bc25788df2166 0x14261fe8ee4895f))) (q (q (w 0x2aa43d887950c65 0x235a2bfcc250d8a 0x463a257d22d095e 0x321c01045ff81aa) (w 0x2db420e8d108c67 0xc4404583070396 0x239c85d88d511c6 0x11f42e38af08c6f)) (q (w 0x148c0388fff0326 0x2ffc460447d8aea 0x4652291c60708fa 0x16e46b8834f0916) (w 0x171e1c08b6a8917 0x297c1eb901913ee 0x23846a486c50c76 0x238c24588cf0a46))))) (q (q (q (q (w 0x8447386050c6e 0x5bc257872b0c66 0x2bdc335873e87af 0xf5c46b45239fa2) (w 0x2a2c21f819887af 0x21c53284ad13b6 0x3d540da8a0d0a42 0x235411782c50622)) (q (w 0x239429087db1ba2 0x233a162c5750c0a 0x2834293834f094a 0x357a21fc7db11ce) (w 0x2a2c08088cf16fa 0x239c21f8a65087a 0x37442cd8521010e 0xb1447286050fb6))) (q (q (w 0x235c010816f04fa 0x18143ed85d284fb 0x12bc1eb827c858b 0x3d446280a284fb) (w 0x1c13e88dc8147 0x3d40b68b5e81eb 0x2a3c7c240f582de 0x6c09b416f8b56)) (q (w 0x9f610786eb0cde 0x24c207ac0f511b5 0xf5e4768f790ede 0x8a647382291181) (w 0x266c3e9443d80e2 0x2e405d8e710106 0x64431285dd09ca 0x8a42d5861f057a)))) (q (q (q (w 0x1f4a21fc8e511ce 0x2ec73880852216 0x182c3e944a58172 0x266c05c8e71094a) (w 0xf1c27280bb0106 0x16ac05dc229057a 0x1dbc21f817911ce 0x10f407a88d511ca)) (q (w 0x237c01088e50ede 0x6c46338f3e887b 0x151c8c08ab30ece 0x8f43b7858b0a96) (w 0xf5c1648b9713a6 0x203c31f88e50d0a 0x25ca1ebc8e3087a 0xf5c47b8f790ede))) (q (q (w 0x21c46a143d7887a 0x2fac2ee887b0f96 0x10f60c18a6b0256 0x1bbc247807109ad) (w 0x266c1d383ad0106 0x1f6415e819107d2 0x142421e43a786e6 0xe9c47088c10c76)) (q (w 0x113447287d9222e 0xe9e3c18baf0a9e 0x16ac03881910175 0x2ee47288e70452) (w 0x1b1461282df231d 0x10f647388e1143e 0x237c47183a70175 0x18ec63383768177))))))) (q (q (q (q (q (q (w 0xb2446788e10b5a 0x237c4718baf06ef 0x3d41eb88d50176 0x2ee409922d0042) (w 0x65403ec07d11cd 0x91446e8c87045e 0x3d401080bb0fbe 0x72c0dc8b368177)) (q (w 0x3df436186650ca6 0x1d9c2978a7b0f52 0xd041a983ef0ec6 0x16ac0b7854b1f0a) (w 0x1bfc1d143a78efe 0x1b2c5c387611b2e 0x396c83c87b10f5a 0xaf444443a38b56))) (q (q (w 0xe8c19b822907af 0x1dfc1d380db01c6 0xeac47288e311ce 0xe8e3b7863f0626) (w 0x1c41eb87870441 0x237a1d3c313057a 0xe8e303844d0746 0x2ec1d1876f00f9)) (q (w 0xe8e409802101ea 0xc4c3a38baf0879 0x41646c3443f91be 0x233c03e87d90676) (w 0x23941d1843f11be 0x2ba405d80f50626 0x204c91680bb01ea 0x1dfc3c1892c8177)))) (q (q (q (w 0x10fe05d816c8747 0x238c47085ab0afd 0x2ec47290b311aa 0x10fe409843f11be) (w 0x2fb41ab8d3911d5 0x233c4f286c502fe 0x162c06a90b311c2 0x2fcc17480ef11be)) (q (w 0x29c40b680110376 0x10fc62081f51c6e 0x3d405d831511ca 0x15d43198a1a83eb) (w 0x7d43ef81170c0a 0x2ee07a80bb0042 0x236c05d88132459 0xcfc89187f68177))) (q (q (w 0x168408bc9f110f6 0x7d60bf812b0b62 0x2f2a1abc6c50fd1 0x1824679443f8b5e) (w 0xe045258468894b 0x182467987cf141a 0xafc6c58b33091e 0x1292257c7dd010e)) (q (w 0x3adc7a5848f082a 0x1394669864c894b 0x45bc07c83c705be 0x18ec25288e70b56) (w 0x12bc5af88e106ee 0x113446a88df11c6 0x21c15f8d8b0e56 0x3d405d87dd0042))))) (q (q (q (q (w 0x23546c688de86ef 0x7da1bbc37711ba 0x92c111821b00d2 0x8c20fbc2bf010e) (w 0x3d41bb80bb05d6 0x7c022822e8463 0x842268231052a 0x3d405d87dd0e56)) (q (w 0xef40fb404591b6 0xc543ee82bf1136 0x27e226872b013e 0x29cc3ab8b47064d) (w 0x1f7434f8fcb0e36 0x27c1b4836b06da 0x11404382bf062a 0x8601080f50176))) (q (q (w 0x3c3c03084e90869 0x1fc454b88751006 0x118c6e481030ffe 0x1e0c55a838b17fe) (w 0x37144ad404587fe 0x381c6d0825905fe 0x1e0c55a81850716 0x2ee10988de813f)) (q (w 0x8d41b782ff1e81 0x194c015837d02aa 0x35406d819d0286 0x17244da91c50692) (w 0x233c3b78a8b11ce 0x86446a82c91be2 0x2efc01085b70c7e 0x2382015c0210b6e)))) (q (q (q (w 0x195446c88d5008a 0x2a42022cba9048a 0x239207acc9d0c86 0x864010802b008a) (w 0xa5410c402b91ae 0x7a4186402b8056 0x18c45f0821c808b 0x31542b181bf00d6)) (q (w 0x38644608193008a 0x22c34d88cf1516 0x239c46c88e51ef2 0x2efc33a876f0c0a) (w 0x7a42db86710df6 0x11610c802b0042 0x16041b287450e6d 0x1bbc581848f0d86))) (q (q (w 0x459c1d786fb119e 0x359c8bb8b1b0f36 0x238447383f70fae 0x287c47041438c0a) (w 0x236447281430692 0xac01080451752 0x91446e88d70432 0x366446e402b8432)) (q (w 0x86412280210056 0x11675489308057 0x114754808f1251 0x208c0f481cb0c22) (w 0x116010802b0ede 0x123c254804b07cd 0x12e62587d50972 0x84308871311ce)))))) (q (q (q (q (q (w 0x29e42958a908287 0x3d20c9c79f1252 0x252c4b683f70d2a 0xb248e289b509a2) (w 0x19c207ac3490f06 0x3d40c981f783d2 0x1c4c02281430692 0x116010802b0c22)) (q (w 0x39bc05386af05e9 0x250c3c182c90b56 0x208c3b781cb1562 0x3d649a80210056) (w 0x250462582d70e81 0x1c4c39587b51286 0x24f434a87250287 0x11449a893b01ea))) (q (q (w 0x24c2022c0210056 0x72c3088ea90096 0x1c4c0228b3503d2 0x237a025c0210056) (w 0x12c1a488d522de 0x2cd40f4844d0e56 0x8401580450e26 0x144c8a1404591ae)) (q (w 0x63446382c10eae 0x25243ea87cb0bba 0x1c4c05588e712c6 0x23a025c0210c22) (w 0x1a54003408f8c22 0x23c46e88d911c2 0xac46f804b0042 0x7a466c404b808a)))) (q (q (q (w 0x29240e58cd881eb 0xe0407a8efd124e 0x8405588e71d72 0x23c72388e0831b) (w 0x84025818d11be 0x11646b80450056 0xa54025c7db1379 0xae010802b008a)) (q (w 0x84022c9a111a9 0x13e4579408f8056 0x57c36c418d8092 0xb243c182f91d5a) (w 0x3724081818c8327 0x6361c08ead05fe 0x17747a28c191b01 0x1a6c6bf8c110df6))) (q (q (w 0x195475a818d0fb2 0x239c34d802b0042 0x63646c88e5011e 0x634047895711c9) (w 0xfdc057418d91b2 0x6360c688de815f 0xe041f481911181 0x1ce417a84ff0502)) (q (w 0x19d437d81cb0e6e 0x3d2c76f86c31916 0x243416488e50876 0xe6c17f42138fb2) (w 0x30245f58bc713e2 0x1fcc2d8823d067e 0x23842d6817f219a 0x203c46789d3172e))))) (q (q (q (q (w 0x1e0c4728eb50426 0x24944738a050592 0x6340158639011e 0x57c65e42138042) (w 0x72c17c82f5043b 0xb243c185ab1206 0x8c4502843c8463 0x2394109879f011e)) (q (w 0x63646f8021031a 0x237c109cd8d11b9 0x154a0c6c18d011e 0x8c638987dd0972) (w 0x16ac30d85dd22c9 0x2da475184e511ce 0x63415f861111be 0x23820c6c02b0042))) (q (q (w 0x16dc47288d9015e 0x1bdc047808d11ce 0x63414a8d990fbe 0x3d02125c0210056) (w 0x13940818f0f12ce 0x3ab417f8dc9046a 0x2a2c1c0899b09b2 0x23640578bbf0f9e)) (q (w 0x239c16488e500fa 0x1f7c37b8605011a 0xa546cc808f0caa 0x92c010802b031a) (w 0xa5437b8d99225a 0x84015818d0fbe 0xc1a047d0b30057 0xc440c6c1e90116)))) (q (q (q (w 0x23c015802111aa 0x6bc41480608497 0x108c26386c9243a 0x13a400a8a932132) (w 0x3a030c3f7097a 0x2bda16bc06900de 0x209c42787fb0516 0x3f443d88fb5035e)) (q (w 0x34643628645003a 0x23845028c61184a 0x5b447285ab18c6 0x237c04788d70056) (w 0x17b41448624864f 0xd967bf8beb1c0e 0x161c1a784e70071 0x29b46df8e5b0a62))) (q (q (w 0x238434a83f718ea 0x153c32a85ab11b2 0x1941b2403982da 0x11344708d490b56) (w 0x1cac0b68c630072 0xac46b90b30b56 0x237c01083270496 0xba40348f868073)) (q (w 0x28240da8247043e 0xc440f4830b060e 0x1c7409b421f8c72 0x17fc59841379e12) (w 0xc02123c5ab0d8a 0x92e13e818b069e 0x5b40fb8bab0d21 0x8430887130056)))))))) (q (q (q (q (q (q (q (w 0x87c6e1892684fb 0xe4015802104fa 0x189210fc08f064e 0x1c22b84510556) (w 0x4dc32391ba84fb 0x19bc540827d129a 0x16ac3c180070dd6 0x237209bc16d11ba)) (q (w 0x87c09b844d0496 0xc9c39580390056 0xe646f88d7011e 0x4de0b6824711c1) (w 0xe418a88e5011e 0x12a4118421f8056 0xafc3ee87130c22 0x87e10f88de848f))) (q (q (w 0x5e447384e5183d 0x237c34f8e3716d2 0xc5410f82bf0c22 0xe601580210072) (w 0x18400c8841035d 0x200458a8999069a 0x23841fb8c6d0d8a 0x235c4728d991752)) (q (w 0x23c0b68d9911b2 0x18601c802b0042 0x18603082950071 0xf9c0bc81530145) (w 0x1d3c3618245113a 0xccc19787db0a36 0x245c4d48e8904a6 0x146c2548a630e9e)))) (q (q (q (w 0x239c0b68a65091e 0x12743ed804b1c6e 0x8403087130c22 0x2362030c0390056) (w 0x42cc47288e111a6 0x1bdc6cc808f82da 0x18418a87df052a 0x236c010802b0072)) (q (w 0x17b42d785c28043 0x18941e583850b06 0x61427c8e2d1b02 0x272455e88148057) (w 0x1401cc01901ce 0x109c7918a96800b 0x26cc2f490470736 0x5cc81040618092))) (q (q (w 0x2c4408790070ec6 0x28e1a486c5233e 0x328c8de834d05f9 0x43e0c28da1023e) (w 0x54e1e4905b0789 0x3e4a0b9c1d71a89 0x10a47b641af9702 0x92e7e390a4843f)) (q (w 0x2352129c02111b2 0x6447c4427d8676 0x39c413988cf1182 0x23541d58ea71e72) (w 0x182c7428a6b091e 0x1f6488b827d0bba 0x238c05d825311ae 0x4ac5f58cd084a7))))) (q (q (q (q (w 0xbbc01f815d02be 0x35fc24786fb0922 0x3b340d783810c16 0x1e0c34e879f1f26) (w 0x17e446e87d9222e 0x2374129821911c6 0x239401080bb0bf2 0x178c71e887a8177)) (q (w 0x3c1c8c6821f049e 0x236401088e70b56 0x11b405c421f8176 0x2e68c384691f66) (w 0x2e462a806d1455 0x223c3e98bd31ce2 0x1f4a05cc1910756 0x94e1d580b31ce2))) (q (q (w 0x3c715846d1ea9 0x94a033c06d00ce 0x2e424780850a32 0x12241af40b98322) (w 0x39c47bd4253891a 0x20460780b3056e 0x2e4286825318aa 0xc3205cc19100ce)) (q (w 0x2da059c0b3158e 0x2cc1868ac70422 0x158469740b38756 0x2140598c550aca) (w 0x182430d848f09ca 0x64405c85dd0c16 0x16ac65c85db1182 0x2ec10f88d511ce)))) (q (q (q (w 0x1bc446e40b38432 0x238c05980b98042 0x39640cf89d28167 0x2fac30f8ebd13e2) (w 0x57c0b8812b17fa 0x3e4c76683950736 0x238c3c182c91072 0x4602059c0b30042)) (q (w 0x2cc47240bb81b6 0x2c0c84340b391be 0xe0439c83c90d86 0x18147658d670df6) (w 0x84346829911ce 0x23620b8c0b311ae 0x386c54584e907a2 0x1b2c53a8f7d0976))) (q (q (w 0xe3c84385231182 0x2f7c14c8fd7070a 0xd2491191bf20f2 0x1a340b888d70c0a) (w 0x2ca0b8c0b30042 0x5c646a817115d2 0x1dfc766868d1589 0x5c40d787d711ce)) (q (w 0x5c601080b30c0a 0x84676681010ad5 0x5c6471817111c9 0x2ce0b882950165) (w 0x29d475583412039 0x29fc020820b050e 0x22c471e885d00b6 0x178c0ad887710f6)))))) (q (q (q (q (q (w 0x3c1c8c6824f230a 0x5c634e84f90c4a 0x5c210cc66d0619 0x415c45d41718b56) (w 0x16c211845e843f 0x150c04d425389d2 0x26e1648b9705c2 0x42847d98445001d)) (q (w 0x13e46cb4273891e 0x2ec1e38bfd0346 0x5fc28889d30a96 0xb2441c80e10b5a) (w 0x358c775427d8f06 0xf1c3ff84eb09ea 0xb243c1883912ae 0xaae2d580bb026a))) (q (q (w 0xade1a0879522a1 0x14fc41f887f10d9 0x1e0c5cb821f1cb2 0x21f420887f68603) (w 0xc041a087a5107e 0xe6c05443018f06 0x1e0c0e68a23050e 0x30bc41f40a98592)) (q (w 0x2c52185c0bb0fee 0xc0475d81a50a86 0x1e0c41c80a90616 0xb2434e8d93026a) (w 0x377c29e845a8603 0x40e2193c88b1e2e 0xc9c31f8a930d52 0x1fdc3fe88a510f6)))) (q (q (q (w 0x2fec19181030fe2 0x72c04d859d126e 0x113427c8193078e 0x1a7441c81350caa) (w 0x2a413e87830592 0x3d2c8698a528137 0x238415788cf0322 0xeac2ee86fb1d0a)) (q (w 0x2354486833b1d4e 0x239c46b876f0fb2 0x8434e80b300e6 0x20435191f68327) (w 0x38ac5a6800f091e 0x2d32191c19100ce 0x1f0c24783e908a6 0x2b1c57583230c12))) (q (q (w 0x1c7c39081cb03e2 0x10ec79589030d4e 0x2364045843d0322 0x5c411488d7119e) (w 0x19543da807311aa 0x3de43cf869d0166 0x5c646f81930042 0x64433c86fb055d)) (q (w 0x236476181cb0876 0x3d2c06a80db168a 0x243475d81a5110a 0x3ad43b787d911c2) (w 0x239c467807311ae 0x2cc41c827d0556 0x4d416487830d3a 0x1ce46f802102e2))))) (q (q (q (q (w 0x5c634c80d5112d 0x7346e48aab2099 0xb2441c8ab50716 0x1cc47241938f06) (w 0x400c74e873880e7 0x23446a427d8532 0xe0413e88d715d2 0x45dc6b38edb0df6)) (q (w 0x1cc05987d71636 0x9f647380210d3a 0x2a2c1e8825311b1 0x148c10f8a750976) (w 0xe1487b90871182 0x2f7c7eb9079071e 0x1a749118bb522d6 0x1cc30283490532))) (q (q (w 0x235a155c27d0042 0xaac03988d515d2 0x2cc32a827d0602 0x239405c88e50042) (w 0xbcc2e38f4e80e7 0x1cc71b40b383aa 0x443410640b991ce 0xe042ee87ce84fb)) (q (w 0x16ac14c83c90c3e 0xc067b98f848557 0x1c0400a88210a45 0xa644cf8a9d1f22) (w 0xaaa191c69d2032 0x841dc87ef030a 0x4da193c0b90f3e 0x1e547be4137905a)))) (q (q (q (w 0x2e145548caf0d06 0x2fc01f8f3c865f 0x1cd47a782ef1f22 0x32a41978fd10e5a) (w 0x7542ad8f850a8a 0x13d427c85ab0d3a 0x12fc471803f89fe 0x235c09b861f0c4a)) (q (w 0x4dc46b435f8b56 0x1cc05c832706cb 0x186c8c28faa86db 0xdbc275803e86df) (w 0xdb42d588e303aa 0x2e4039802106be 0x1cb4589403f864e 0xd7e3bf918f1f0a))) (q (q (w 0xcbc40d8e090a89 0x53408c835d17ae 0x2141af80d51952 0x5fc0ea88cf06d6) (w 0x12443cf8229026e 0x13ac2d5869d02f2 0x238c2d58f070c36 0x17748ac861f11ae)) (q (w 0x840398327007e 0x235a01fc0b90b56 0xaae3cf87ef0556 0x8403980b9026e) (w 0x152c39a8c7a826f 0x1a7427c85ab231e 0xcc0318ef4864f 0x1c840e581f31952))))))) (q (q (q (q (q (q (w 0xcbe31f8f2b1206 0x1e5441c864106b1 0x2aa43d8825d0342 0x238436284cf034e) (w 0x202442d8327065e 0xbac2f18bed105e 0x236427f861f097e 0x16ac3c1862509f2)) (q (w 0xaac1dc81370d3a 0x8403980b9007e 0x3e142978326826f 0x172c1b241a789d6) (w 0xaae03980b9026e 0xbdc1678a7504b9 0x178c2f681611e1e 0x1e0c30d836f230a))) (q (q (w 0x2f1c1f78544864f 0x32a40f9803323aa 0x3cac35381cb0e42 0x2562019c2eb1206) (w 0x358c3d881a10f2a 0x238436284cf1552 0x13d40d388d90066 0xc9c27284f909d6)) (q (w 0x1a743cf817f0452 0x8405c81850b56 0x1cc01f81370556 0x400c19e83228067) (w 0xcc46f403f8efe 0xe541cd883e8067 0xccc3e941378eee 0x534545812f0e3e)))) (q (q (q (w 0x2040048605009a 0x40430280b28013 0x2352026c6050ad6 0xe3c29140b384c6) (w 0xf2465186c5069a 0x5b402388e117be 0x3a2097c29911aa 0x3c2a074c8d5105a)) (q (w 0x3a446b414d8882 0x8434e88e7025e 0x3a603980331c6e 0x382c78a81ef091d) (w 0xa6466141a78aea 0x235446b88cf008e 0x2cc01080730172 0x2ce074803300e6))) (q (q (w 0x5b42dc83d511c1 0x2e647388d9119e 0x36640398e3701d2 0x238a059c0330166) (w 0xfe1c588e7007e 0x18144718b811125 0x3a63ef80210d3a 0x2cc039803f11ae)) (q (w 0xfe01987270042 0x233c859848b11ad 0x3a4010869d11c6 0xfc01980b300e6) (w 0x2a2c4f48272807f 0x23a074c605029a 0x2cc175831b00e6 0xdc4505408f8042))))) (q (q (q (q (w 0x220a6c29b16a2 0x2852004c00b01de 0x1ddc17b80d507f2 0x24074810103da) (w 0x23040e78381046a 0x1e0c46c90b3029a 0x1f7c3e0836b0fbe 0x840598605011e)) (q (w 0x69c0398033007e 0x2601f80330c0a 0x240398e370171 0x26019803f1b32) (w 0x359c473838b025d 0x235c14c83c90702 0x24039869d02f2 0x208201fc0210066))) (q (q (w 0x218439f8f0f003a 0x16e4618820b041a 0x233c5b788c116ee 0x65c51c88d92166) (w 0x1a74039803f032a 0x23e00480210066 0x38dc0e28d991599 0x6543ef808f00e6)) (q (w 0x23940198009007e 0x1a342ba804c8013 0x1bc400488dc8067 0x5b45a9403f8042) (w 0x2401f8969000e 0xbf2004c02100e6 0x2e048df403fa37a 0x25ac0fe80a6809b)))) (q (q (q (w 0x1e9c27e8b971482 0x1a748ae873f0df6 0x426453f407389f2 0x2b043d3820313e2) (w 0xb246c98b9713a6 0x23e2d7859f0d3a 0x4dc0ff8865159d 0x23c85c8103014e)) (q (w 0x1240fa863f00e6 0x2a41648d931072 0x1a7427c83c70b5e 0x2446d40738f06) (w 0x23e0c28a668013 0x10cc1e387a72131 0x11744388bd71482 0x156441f88450a3a))) (q (q (w 0x1c747668fa71e46 0x17a405485151b9e 0x364c606869d021a 0x2902059c2c90f02) (w 0x29c1f481fb066e 0xa044d9810d0702 0x1c4453a87388173 0x7340ea84c50be6)) (q (w 0x406455389af059e 0xe2c0868b191546 0xf22074c2990d3a 0x350443b40ef808e) (w 0x100a097cbeb1102 0xb342a48f590b52 0xc06d85310176 0x38c8308a948007)))))) (q (q (q (q (q (w 0x407c47341a78346 0x2ce475c8952838b 0x73e01086a10012 0x246d98eb912f5) (w 0x233a0f6c0210d2e 0x237c4738c4d1612 0xe0400488dd0572 0x3adc46741ef8156)) (q (w 0x1824742848f11ae 0x23746268c4b0bba 0x237c47380ab0012 0x323c3b7898083e7) (w 0x8434681cf03da 0x323c4a541cf8012 0x3dfc35a8b6683db 0xf2c1a6884323c6))) (q (q (w 0x323c4964203830a 0xe3c10142299246 0x80e46f81ef070a 0x67c8b6824f1995) (w 0x41e43d8863d0936 0x98e2d58bb51cb6 0x14bc1278d450b7d 0x463c7c2854b22da)) (q (w 0x98410381a305be 0x98c1a983410456 0x8aa139c5ab0176 0x2ab47f4826106a6) (w 0x16ac13981a514a2 0x453464789348457 0x1a84139c8e304c3 0x1ed446a822b0d1a)))) (q (q (q (w 0x8ae004872b0042 0x1f746288aa107b5 0x16ac46a88d70012 0x7bc101822b0537) (w 0x2cfc0af827683df 0x237c0f788dd0bd2 0x7be24d858482bf 0x16ac72d915f0f61)) (q (w 0x1a0c7fa82428407 0x3ec5ed863b16da 0xe2c0af40fb83aa 0x20e410f883e8457) (w 0x1e0c164839b072a 0x1ff2121c021026a 0x210c07085ad2302 0x1e0c1cd8839128e))) (q (q (w 0x90c19082c9026a 0x57c11582438042 0x28045d2897a84ef 0x1ed44a0802104aa) (w 0x3cf212ac0090e56 0x150c1fb861f0306 0x74c2478255100a 0x182406d80e1066e)) (q (w 0x81c10685dd0c16 0x67c3e789d31482 0x57c010813504ee 0x23740e787b51282) (w 0x8ac004872b0156 0x320a0e7d0b30702 0x364c05d8135006a 0xb7c07c42558592))))) (q (q (q (q (w 0x82c10286a122de 0x364c80080a704aa 0x4d416482b70176 0x6cc45740f98b56) (w 0x22ac8b687fb105e 0x43243b28795114a 0x396c10187b1151e 0x1e0c2d58d650f5a)) (q (w 0x151409784028367 0x25d4664886302fe 0x46143fd88431846 0xc842d5839b043a) (w 0x16ac893918e84ab 0x6ce12a81b284ef 0x95683090c90a95 0x461440184ed00c5))) (q (q (w 0x8343fd8cd703a6 0xfdc32488af040e 0x396c3d887650f2a 0x31842d582550f5a) (w 0x364454d40638f06 0xe6c611817f0d6a 0x2fc17c42ab8642 0xaac03142b985a2)) (q (w 0x95407c81b318c2 0x13b474540638b56 0x11642018b8510d6 0x74c0d9c5ab230a) (w 0x126c11f8207041a 0x95472d90790f62 0x33240d9423f8b56 0x26640e985ab230a)))) (q (q (q (w 0x904103820d1fa2 0x16ac12a823f047a 0x6843698bc48367 0x18e2d580630366) (w 0x396c3d8801b22d9 0x100a0b7c5ab02de 0x21940bf854523c6 0x87409b8c2312ea)) (q (w 0xc843c185ab0736 0x463c8b6854a826f 0x3e409b41b38b56 0x18c350869702de) (w 0x229406f8276826f 0x81206fc7fb1846 0x1b5a00ec01d002e 0x73400e854b0026))) (q (q (w 0x5bc190813701be 0x1a5c35080f90b56 0x2cd445c401380c6 0x72c47187131046) (w 0x1d9400ec21d05f2 0x1e0c2d580090f5a 0x2206fc0210d1a 0x1a343c185ab003a)) (q (w 0x37c120825d0042 0x1cac03180130b56 0x8ac0af80210012 0x4e0af8213039e) (w 0x1eb43d585b50b09 0x4e00988de803b 0x18e1c08d6711cd 0xe0400489850025))))))))) (q (q (q (q (q (q (q (q (w 0x37c14a801281bf 0x37e3ed8e888027 0x2446e83811309 0x261400440f9848a) (w 0x4dc06f83e0826f 0x37e00480210d1a 0x24a20afce0511bd 0x5be1a48047030a)) (q (w 0x199a0afc01302bd 0x1d8c3b38a7b1f1e 0x356c16f85470a96 0x2f443d782070416) (w 0x16ac05d81a7056e 0x8414d81cf8efe 0x74c655893e83a7 0x57c0f9879f1276))) (q (q (w 0x840e788e283a7 0x237c14d80091912 0x73e0af81f303a6 0xb7c2a584590365) (w 0x1ebc103820b04c6 0x2ec0d382b717a2 0x57c46b41a78b56 0x1cac0d388e28367)) (q (w 0x16ac30d80210012 0x243ee8e890bba 0x73c0d988df0536 0xc020d3c15f03e6) (w 0x3e440ea80350ab6 0x267a01ac5ab04aa 0x31ac3e841b396d6 0xf7a0e7cc4d0366)))) (q (q (q (w 0x74e4c0893f1d6e 0x74c102ceb911cd 0x177400480211f26 0x42cc304860b091e) (w 0x1ed446f8941039e 0x1e0c01080090e56 0xadc05d9000839f 0x32aa109c5ab1d5a)) (q (w 0x240d988e31912 0x73c3cf87830042 0x6ce00981a702be 0x8ae09a821311bd) (w 0x130432d8455164d 0x3e440ea899f04a2 0x235a11fc783000e 0x186c11f88e32296))) (q (q (w 0x1cac3da85ab04aa 0x177401080130012 0x1824305848f0922 0x57c0e781b311be) (w 0x10520d3c013034e 0xeac67988ed1e96 0x37741bd88d70a22 0x25040108c4b0ede)) (q (w 0x42cc004872b0f6a 0x24c41d589428367 0x3adc74288ec847f 0x182424788d70756) (w 0x8fc62581b30bba 0xaae46f81b38012 0xb460d3801302be 0x5be1e4816f0785))))) (q (q (q (q (w 0x16fa17cc08b1241 0xeac46a42fd80b6 0x4c168816f05f2 0x15413a416f834e) (w 0x129447d40559046 0x312c3b7837b13c2 0x243958981127e 0x37743c180211f26)) (q (w 0x2439587b51282 0x5c44a94275a166 0x230c20a817912f6 0x147c25584a70c46) (w 0x33d4374875509ca 0x15459a81431336 0x3e4c75681cb03a6 0x1ed44a0802105d6))) (q (q (w 0x123c85980090e56 0x177430586090f92 0x19247c7414384ea 0x1d9412e8eef0a8a) (w 0x81c2ad8ad301b2 0x754128803505ea 0xd62d587831f22 0x3fb41278d491475)) (q (w 0x24d449e81030212 0x339a06cc5ab14ba 0x50c01a88e319ca 0xd608080210026) (w 0x266c67a84e515b1 0x1f2446b861b091e 0x17743e3860b0c12 0x8ac12a8777006a)))) (q (q (q (w 0x4c00481430b56 0x5bc3c18021034e 0x1c46e88df02be 0x23740d981f282df) (w 0xd4c31e4171800e 0x840cf81710b56 0x237c00981710536 0x73a0b8c16f02be)) (q (w 0x50e00388dd0286 0x1ea20d3c2c91b25 0x3620d9c7ad0482 0x3a244118b350fba) (w 0x2446e88e30e26 0x15459a80d8839f 0xd4471899b0f92 0xbd40e581d5039e))) (q (q (w 0x69c0d98765135a 0x4c0a185ab04aa 0x57c46e816f046a 0x8417580070012) (w 0xd646f81710f06 0xcdc36684f31261 0xd400980090786 0x364077895c81b3)) (q (w 0x36600388dd0026 0x3c344c283b3038d 0xf0c0bc804716fe 0xee400487db0792) (w 0x238a0afc6050f3e 0x18143ed87d10e26 0x3648b5815e82df 0x173a0afc013006a)))))) (q (q (q (q (q (w 0x3648b5815f01de 0x36601a86130026 0x224c0afc04b11c5 0x36400487db02e3) (w 0x23740098021006a 0xa7446b40d9800e 0x6cc11f81368367 0x36446b41378012)) (q (w 0x2446e860504d6 0x140206cc035000e 0x5c406c41c78c0a 0x1c01a87db11ba) (w 0xd600980090042 0x1a340098e0512dd 0x254a06cc021006a 0x73e64781718ede))) (q (q (w 0x240e78c8f1171 0x42ea0e7c0210d42 0x3640f681cf011e 0xd434b86a10012) (w 0xfb41e1408f8042 0x8401a86970026 0x249c29585a481b3 0x42cc3cf80ef1252)) (q (w 0x23e009808f01b2 0x1a3400482730451 0x8206cc0210d42 0x452c49040efa046) (w 0x15542ee8caa83a7 0x453449e8859083a 0x74e2fc852d03a6 0x24f20f6c0551255)))) (q (q (q (w 0x7b48a6893b0cb2 0x1e04010869703a6 0x2406c88dd0a5a 0xd404780d981de) (w 0x9747778584811f 0x84811803483a7 0x4c7c18a488453 0x23c3c180350cf6)) (q (w 0x4e00482290e26 0x23e01086972175 0x22fa009c0350026 0x3d54007819900da) (w 0x15d4117801f1a62 0x2ce44968605058a 0x1a3439583e11b66 0x243ed80210d42))) (q (q (w 0xd82036c013006a 0x12740f689491cba 0x19ec03687130096 0x1f6c01086970d42) (w 0xd412280df0012 0x1544b2406d8026 0x1b417582290096 0x1a5c009824501be)) (q (w 0x4e0048021006a 0xd6010812f02a5 0x24bc72d8c6303dd 0x1cac46f83490b56) (w 0x249414682830c7e 0x1b601080130012 0x37e2f684c302ed 0x37e2036c06d2165))))) (q (q (q (q (w 0x478c312850509ce 0x221c4528203077e 0x318c42187fb108a 0xa3446f812f8b56) (w 0x24395863f0506 0x1b40098021052e 0x7cc1c082aa80db 0x2f4402c820882a7)) (q (w 0x38c16f905711c6 0x30ec45282770406 0x24395883f0ff6 0x30bc0098c5f0176) (w 0x238a02cc5ab0042 0x5de2d587ad1a02 0x151416f8f8f0411 0x19a43b38f851dde))) (q (q (w 0x2ec3bf86651a02 0x7b612f82590b56 0x23ec49f81911965 0x5dc19b81ed119a) (w 0x16412c825f050a 0x3de400982810012 0x13b443b41778042 0x60c8f1862517d6)) (q (w 0x98c0f688431876 0x317c004872b125a 0x16ac0108c2f0026 0x24fc0f6826283df) (w 0x5dc0f783ab00b2 0x4c004872b0042 0x54c31f829b00b3 0x248a036c8df00da)))) (q (q (q (w 0x24c44768fc7019e 0x23e2067c92d1256 0x42120bbc97b045a 0x22843b482cb07fa) (w 0x21da0f6c1a51776 0x2fac09080df20fa 0xe01a8003103e 0xce41dd9055030a)) (q (w 0x7b47db886b101a 0x8414180090e56 0x415406781770026 0x42cc01083b90012) (w 0x141201ac06d11be 0x336c443806d830a 0x318c7238d490e16 0xa0c14b85ab025e))) (q (q (w 0x150c17340cf851a 0xd406788de81bf 0x4c004872b0042 0x18ec2a0876c806b) (w 0x1e8c16d88e30efe 0x6945e2863d14de 0xa6c2d5802100b2 0xd601a815311be)) (q (w 0x237202cd0551c6d 0xd60778007006a 0x84090c1350325 0x7be01a90b30327) (w 0xb24009807f0485 0xd40a190b3006a 0x29a03fc8df03de 0x84c80081ef843a))))))) (q (q (q (q (q (q (w 0x317c09a82b70176 0x1c2c03641f38b56 0x336c09788871a92 0x317c14b828318c6) (w 0x4c0f9806d8b56 0x80e01080090e56 0x211427b84ed1bf1 0x317c1ca91851876)) (q (w 0xb3c0e942138b56 0xbd20e9c7650ed6 0x7546fb81d30426 0x74e3c185ab18be) (w 0x3ec7fa879d14d9 0x37dc0e98d490c76 0x317c10188e303aa 0x2439587b50b56))) (q (q (w 0x237c01087830026 0x4ba01ac03500fe 0x16ac62f82970506 0xd6077803480ff) (w 0x15a428f88851195 0x123c3728cfb0eaa 0x843ea8c4b0972 0x2438980130502)) (q (w 0xefc1dd800281df 0x20344348fb70672 0x4154077897b03da 0x1cac4928035052e) (w 0x4c01082830012 0x10bc4a44003a166 0x16426688850576 0x231c4b28a090faa)))) (q (q (q (w 0x1a440e288e72166 0x8414b89250006 0x1c4c32a80130502 0xe0038009006a) (w 0x166003815311b9 0xe02c800311bd 0xc47381211c6d 0xe0410240598042)) (q (w 0x2401a80590286 0x371a001c8df0006 0x182430d848f09ca 0x453465540598bba) (w 0x455402c879f11aa 0xd438985ab0d4a 0x16600480130502 0x117c22d85e305f9))) (q (q (w 0x1d4c12784e50c36 0x15450482610dc6 0x1c4c14080bb00b2 0xc06788dd0b56) (w 0x1c39580210026 0xd442c841d0d4a 0x98a02cc16d0012 0x32242ee861f14c2)) (q (w 0x24ac49e87dd0756 0x2362077c5ab0e56 0x235c3ee87510d56 0x1c940d28bc50d86) (w 0xd4389828101de 0x4c00180cf0b56 0x164004872b0042 0x1cac01080cf0536))))) (q (q (q (q (w 0x16600180130012 0xc02c81f302d9 0x30ea067c0210026 0x1dac76982f504b6) (w 0x29b472d8b4b03f6 0x3be2d583f71386 0x236467e86ab0461 0x33c47080ef11ae)) (q (w 0x7cc62f806d11ba 0x842d580590f06 0xd400980090e56 0x2282001c003000e) (w 0xd240d28aad01be 0xe00188de80b3 0x8434b81cf0649 0xc01a80ab00db))) (q (q (w 0x24395807e806b 0x8400980030d2e 0x1fe00180d9006a 0x23c3c181ef1491) (w 0x80401a85ab00fe 0x237c01080130006 0xd684689308007 0x25ec0bb85331acd)) (q (w 0x240018035124a 0xc12283252166 0xb147e38952806b 0xd1c36688ff1302) (w 0xa0c39581ed066e 0x4c01080092166 0x239a01ac003006a 0xc01a871322ee)))) (q (q (q (w 0x237201ac55d0012 0x1fe0018245026e 0x1b44c0876f12ed 0x1fc01a868d0d2e) (w 0xd600182450042 0x239c01a81931c6d 0x23740d988e6806b 0xc1228009006a)) (q (w 0x1b6371818e806b 0x1f6c01a872f11a9 0x356a03fc0030012 0xe0c1dd842117d2) (w 0x75444987eb0702 0x1814146828311c6 0x1fc01a80090fb6 0xd600180130042))) (q (q (w 0xd4471803311b1 0x12c010800300fe 0x57a019c0030012 0xc00480330d1a) (w 0xce00182950042 0x2401981c711b9 0x224a01ac003048a 0xd43ed88e301f2)) (q (w 0x91400488dd0042 0x12c46e40358006 0x1fe00182450012 0x2ce449f806d19e5) (w 0x1fc01a868d1b66 0x1f6c01988dd0c0a 0x4c1408003048a 0xfa001c0090042)))))) (q (q (q (q (q (w 0xe141e5867704b6 0x4e1a481851c5a 0xa3a001c00311b5 0x4046be4021834a) (w 0x2392019c7cf0ad6 0xa01ac09f0216 0x43c473406d8ee2 0x1fe47288d500da)) (q (w 0x2362047c8692241 0x1fe46b88df00fe 0x167c7038ca30b85 0x1774311861f09d6) (w 0x239446a88e71a52 0x19488b848f0922 0x301c3b887ef11be 0x1fe03f88d70006))) (q (q (w 0xac1a6833d0169 0x19447384f90c4a 0x1b447288e311b2 0x33e46b88df1cbe) (w 0x301c3b887ef1a51 0x374c39140d98006 0x340c30f88cf0b36 0x235c46f88e700ca)) (q (w 0x101c06c85dd0ae6 0x1dc43f79117091e 0xc03f80cf180e 0x37146fb803e80ff) (w 0x33e1c58e071946 0x239a06cc34f1a69 0x1940018771019e 0x235446c88e32266)))) (q (q (q (w 0x37e6f088f6819f 0x33e46b80cf11bd 0x40446a8a871b91 0xc8a984db2322) (w 0x239c02b87d281df 0x136c76580ef11ca 0x15c4484800322a6 0xc03f84650006)) (q (w 0x1b603688e681df 0x3e65cb8ac10169 0x1dd43b6863b11c1 0x103455c80f90a72) (w 0xb24001853b0a9e 0x3ee2d984f90092 0x19841ca901b1089 0x4040538dc903b2))) (q (q (w 0x1074210856f090e 0x167c2d9807501f6 0x14ec0ed83c70b5e 0x238c27c80490006) (w 0x235446c88e511be 0x1b472f83a301de 0x1f7c01988d480eb 0x3bc00180750ae2)) (q (w 0x360c803884c8067 0x18ec3628d0b13a2 0x16bc2cf877511c2 0x2c43e9407589f2) (w 0x32e40bc88c100d6 0x224400780750c4a 0xcec473841b0756 0x397c471877f01de))))) (q (q (q (q (w 0x236447288df09f2 0x1f4a058c0030066 0x20426b40fb89b6 0x230446782bd00d6) (w 0x189465c817902fe 0x3ec715800f00ea 0xeac46f84f90162 0x239c47288d90836)) (q (w 0x238c3bf80ef0676 0x1ae72f80030066 0xeac03587df1595 0xce07780030066) (w 0xac4152899b1bb5 0xc019846480d7 0x454501848e8067 0xc60385730246))) (q (q (w 0x233c2d9922080eb 0x1d447288d511c6 0x31242b98e0300da 0x2a32058c0330006) (w 0x25cc47b83550ce6 0x1d405889dd1252 0x15cc7018c490ee2 0xcc001802711ca)) (q (w 0x2384303822080eb 0x16cc6ad8a770396 0x239c47188cf06aa 0x159c20e806b0ee2) (w 0x1bc46f83130756 0x1fe4013807f11ca 0x301c624807518aa 0x204c00180330ae6)))) (q (q (q (w 0x1f4a019c00308ca 0x2382035c8e70116 0xd446b407586ae 0x14ec46f88d911aa) (w 0xcc67f80030f3e 0xd2401540358006 0x1fe0c580d88057 0x239446a810f11ad)) (q (w 0x33fc47388df11b2 0xd601a80030066 0x2ea4058c7750005 0xc0198cff006a) (w 0x366362907a806b 0x3ab417f82352041 0x288c3e983811336 0x36480387370df6))) (q (q (w 0x33fc46c84f90caa 0xa7c22f40ef8006 0x132c84c88491b02 0x1cdc51187111076) (w 0x13e43628d0b200e 0x1dc407788e681f7 0x235447280030066 0x33fc89688df006a)) (q (w 0x238201ac0030066 0x235c1a480b10ce6 0x15c43b888e711ca 0x3be46a8003006a) (w 0x3bc085c7df0f9d 0x40446a8dc90702 0xd600180352322 0x33fc01a87751751)))))))) (q (q (q (q (w 0x239201ac0030066 0xae46f88d70056 0x33fc077c8d900da 0xcc4d080030066) (w 0x354187410f806a 0x2bd41f7854d022b 0x4be47083490d8a 0x1dd44728d6111ce)) (q (w 0x268446b87710006 0xd4087857115be 0xc23280030066 0x27d45018d1a8067) (w 0x301c2b987f90246 0x23fc45b898a806b 0x23b2087c9311286 0x44fa091c8ef0c1a))) (q (q (w 0xf141c087ad081a 0x4de2d98355030a 0x35c7378c311479 0x24fc1648b9701ba) (w 0xd542d981371242 0x37c49d41238246 0xd408781231252 0x31242b38101083a)) (q (w 0xc3b880cf0ae6 0x44842728a0c819f 0x22c4432841311c2 0x350435a887710f6) (w 0xc29d87b5237a 0x13c46040df8e56 0x238c06f81790306 0x13e3ee82bf083a)))) (q (q (q (w 0x15bc0808b811b91 0x235446c804f021f 0x1f74001877111ce 0x37a027c03319e6) (w 0x43a06fc8cf02fe 0x236447180df083a 0x1dc402788e711aa 0xcc67987dd0006)) (q (w 0xe044d888d4809f 0x13c62481010f9e 0xe8c06787dd11be 0x250a027c0030066) (w 0x2482067c931013e 0x235a009c9230026 0x1dc40678013013e 0x33fc01982470caa))) (q (q (w 0x13e02788df0006 0x471403f80051369 0x13c232400591ae 0x1194001404f8006) (w 0x44bc3068f24813f 0x27743b887f50eea 0x2b5a067c003009e 0x1dd46248f250202)) (w 0xe8c06787dd2266 0x119402780330006 0xcf8006 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,65965332872682040338100460525812359209),(1,2089172),(2,3894532159742129513322549462007848),(3,6980034645),(4,17114726612),(9,60453375350179621371297845),(14,2535603291679657116643798167175212),(15,1013416031312281672),(16,19608222558516474070673995908772175913),(17,64986515060305552884154408),(19,123709488275657),(20,123709421158601),(21,8855446067258621239349),(22,12953575607),(23,59546533420542504549384244),(24,77380144830927622167339181),(25,1148549861274738728),(26,9408807868623234850973),(28,1703883355536532987798996807491602),(29,468425493705203782),(31,37782510860102123085201440),(33,7674638256168252833927),(34,1148544911524937768),(35,100609676443681),(36,34155991763769905492959237),(37,1148550411634614487),(38,633902377326032514165470830633),(39,77077286141694958757543976),(40,633902378027481710916028260392),(41,1139543211977056444),(42,77077913371533558714646569),(43,105015642398833),(44,37782769240634789267415081),(48,2292169807571997577379865468248104),(49,1148541614467022911),(50,15032918049),(51,8191322753160126275721),(52,110510113611816),(53,1148556459418304695),(54,2089084),(55,110510113595432),(56,110510650499112),(57,38386103359607847617420387589323923497),(58,8412278309693893812253),(59,2535556245423696234383770617446432),(60,139103321989303),(61,9408924972110761763009),(62,138548934778933),(63,68725986828317),(67,132506789158952),(69,12819292285),(70,139103321989175),(71,1002762867582195164123008409670),(72,85770296074293),(75,9371648620262064889941),(76,9372026980913873535142),(77,2676403865336035811261995118886467173391704105),(78,69827377356839),(79,2089012),(81,20771479598994819754068969863726350376),(82,628950009164080207415518502941),(83,30240126844950),(84,508936998019784745),(85,8322211925),(86,77380661330763833635692744),(87,4612194980716322824245),(88,2089189),(89,309519165554809391649380540457),(90,20771479603947184743181294286099922988),(92,633883636688261053600795861033),(93,50583239565331),(96,68726724984883),(97,486445391383535689),(99,900789752046477365),(102,563017030543646797),(103,77077507511634893032833064),(105,968374535534575763),(108,117106377891949),(116,38085775512833837402349609),(118,671110017394835484),(119,9408920464661165899829),(120,8043753310768690602117),(121,117108525670452),(122,9408924972109151002664),(123,116556756394081),(124,170159960915535337416141162788431698690068),(125,11510719344380680526065626211376509961612082642984),(126,534852968530387177593239650436),(127,572019281996062790),(130,14647246270964299276292),(133,1148541614937350334),(137,968374534258720808),(138,671105071203229749),(139,14955397168712899057420461836846809092),(141,4501284810151336230941),(142,77379554463061319026475165),(143,508942495712141344),(144,382841706145816617),(146,571987392802971689),(147,123709488226505),(148,138546988679228),(149,62128917176352),(150,9372085506265330876488),(151,4868342872033205066732589134913589),(153,1135037413527691436),(154,382836208453361669),(157,572025874367619093),(160,9445881507353623863456),(163,66498963579883003948712076),(164,9445872500154771898583),(165,802216581328720587424027410441),(166,563012080727564305),(171,531454995955195931),(174,20605326104474070259032285758456520757),(177,123616502338691271628070930),(179,563000536124137532),(180,314474553005990655443782287404),(182,1876020),(183,9408924968811555700838),(184,125907504169032),(185,463910897015136263),(189,123155772473377),(190,8892253987565024190600),(196,100061397131317),(198,1040432681274286120),(211,562980193548214313),(215,77380661294669604869021737),(218,95118829191208),(219,123708011151414),(220,125905692565544),(221,90718635196456),(222,123708011151415),(223,125905155432488),(224,828757449729155124),(225,307043285734533586578026397724),(228,1026915284114505781),(237,468430990994759687),(238,17531416839961858464342022),(241,100617059360808),(242,132506654728232),(243,2535541383796364256846417171415072),(244,127005875298344),(245,8781695141206379520040),(250,2292152462204945703442108251160580),(251,1071984270166646824),(252,101717039816745),(263,504453191883726920),(264,549710667369599465110322454569),(266,72846340790326953545629736),(267,128105520898088),(268,77077544396111991228784790),(269,8560118009300832780328),(271,982950083080106754056984248324),(273,8560118009300698333224),(285,269901155030468521481835331633),(290,15100207189),(291,9408924972110090608680),(292,70126220505419381507285014),(293,9334516418792795840553),(294,1015908),(297,4169432578455213776903),(307,531454995955310607),(308,2576175540341027688627392647700553),(310,38387453335714109019439118),(311,140203907358895),(312,116558701961237),(316,8486515704233505497222),(317,14295048295),(318,2109548876654053462899871772180484),(319,16040190086),(324,2271852729299684337516471925555249),(329,68010047270111171421732997),(339,4686036006805437218917),(340,132503030849576),(342,1015892),(343,8855085734207045771305),(345,572025878663061551),(346,132503030833192),(348,531454995149791251),(351,132504104607784),(352,132503030603816),(355,8855234388183684874281),(361,85768417288277),(362,172884213794311043373052668386732539232300),(363,110510717607976),(366,1315896431326467554383626808573303838030077989),(372,846777896022474804),(374,2089303612808252278287980057387012),(375,4058752127206894788649),(376,3800421137436625084476),(377,34088551759894),(381,6378301702225318698289288030914694638356386820085162539597868),(383,34088551882759),(385,15302459497),(386,7932955736791659372584),(389,309512818251381413798393987076),(391,563009331411722260),(392,101717106917416),(393,106115288719400),(394,106115287646248),(395,105565532897333),(396,38388006967746843095261249),(398,105565531840553),(403,309519165813108849077312217121),(404,9335137994716076318877),(405,9445881510652964077758),(408,7932969247590541787283),(410,626470506219336878835113705648),(417,572025879736918045),(421,70126220825214540153864254),(424,140212952488995496911803569438977681498118),(432,633902378027517761154866208951),(433,81922609283100),(435,139100905914525),(436,106115557072948),(437,106115556941876),(442,77077913367010158682898460),(444,4169432591650964299855),(447,1135011021691519029),(452,3210026235790281318447),(456,4686036009553746206767),(465,15436529783),(466,309516445619280198076710854692),(467,574464933872151079666161164328),(468,1876052),(472,572014334193311791),(475,139650796011693),(480,572025875844210733),(483,436899746758975541),(486,572025879400980509),(487,1013429777355866313),(488,68010268698601747129802897),(489,1012666387638228292889693560853),(491,58337681405931762861875240),(492,77077876451004021784944680),(494,9335137992515239993397),(506,314474553005990649944881946668),(511,55531041890309),(516,8892362086603686486152),(517,572025878663045181),(523,534854476883373740126638612521),(524,544758907139040309621623595156),(525,9408807857626910089256),(531,423386198628032519),(533,572025879065714767),(534,2535581006341209030048380441034805),(540,2535578529251724983796536835424300),(543,563012082338471968),(545,37783064352511172675223568),(547,77077913371533560258347208),(548,139646366130231),(560,140202699579488),(562,1744948),(563,139646366048311),(565,534854476883351222128501760041),(567,4686036009551196028975),(568,4685981958661636603974),(569,628946084066479765022970667209),(572,70126147083293487807922309),(573,238715522013962260),(574,574472188497092523602652307496),(577,314474552969038610054706028588),(578,314474553042879636692636508204),(579,224306412503116),(585,38386973864499873858363421),(586,307038147283241843596432998420),(590,1148550411634614491),(592,727947130331963052043843059752),(593,4169419074803425943564),(598,574473095154568256077478568134),(601,572025875709927444),(602,572009384579162156),(603,4686036001857030864941),(612,140200484135007),(615,563012082607030308),(617,77077913371533560258298049),(622,8523620417),(624,38388006927186405009727526),(625,954848891298914397),(641,4686036000755102965813),(643,14905541237433698803765),(645,534854476883333206077973372969),(648,3726679198785985650717),(650,47832715681845),(660,1040437629144195247),(680,802222928558244474498472001585),(683,51682885550102),(700,77380144848942020676681768),(701,132506789388328),(706,33853944789819433645621292),(708,8892371100951109099721),(710,563009333223759925),(711,257522661221307970811783872528),(713,8523368657783106977924),(714,4169419068206087512105),(715,88517196308560),(716,38388006922695450907066412),(722,53332488675393),(723,76775645023141755612676297),(731,128108608659496),(733,846777894210412596),(734,14905532220887924064300),(736,2576175540341027697636788979294230),(737,34155475169369098644045873),(738,572024226576769071),(744,9298239982616856305696),(748,8892235973168259457064),(749,138552693456949),(760,7932969250889076342836),(763,8302025745498272915613),(769,77380144799410672119767247),(771,128108474212392),(775,534854477731978015660810477628),(776,132506789404712),(778,6378295569249451729152295339330102618874267515512106586046485),(782,292763115857379348),(787,8892375605649576943782),(788,1148548761964454078),(789,628946084029577262529404018834),(790,572024230805119023),(791,534854476883319679885928472617),(796,128108608430120),(807,11602052053148239300121159138633121481348237066276),(811,68725852823612),(814,4686036001855420047430),(825,4381527874628597679117423983648821),(827,562985691106353184),(830,572025879535558743),(832,72845824385085578860331144),(835,4169428079254102941764),(836,4685981960860659482665),(841,37783101295547710209122345),(849,8080543201829485658269),(852,1080992018976014377),(854,2576175535504770962805170025103432),(856,534855082268683806469490794558),(857,38388006927186405009727496),(858,68725987041312),(859,70125999554384591188443332),(861,4503229787092090927158024120754217),(862,7822320292946741272648),(863,628950011636358267000452472885),(864,2576173057811229875645282114568212),(871,72846303856306410151280680),(877,38387564205345130936868932),(878,37480722248663321169739820),(880,4686036006805437251688),(886,35667149065323533620912175),(888,62128246136873),(889,69827176570927),(890,9445746393866841956512),(891,77380661380308377942892584),(892,8892127816400337502248),(902,906210496653208166023113195598),(906,77380587521266241588404369),(907,55615199843201665932361757),(913,544758604907589913963547304068),(914,37782769240641387679522869),(921,70126147029229946549542972),(925,37782769240641937972109348),(932,30575955898485086596765257054385004617),(933,4685981958661636341798),(941,37782769240639186508480532),(942,20771459321536975410958306730318102536),(943,69825297104947),(953,67103315980346163873636405),(955,35665599322618872151064580),(956,9445881510652964102334),(957,4686035980413466746921),(962,2576175536109455283082613892792364),(964,571992890495352854),(965,77380661164109204261437480),(966,77077211823232327721869353),(976,62129319895125),(983,454892702644117542),(990,21103888037223748103292430928730079285),(991,69826371108926),(1010,1416263397510136825062868443362391013231804460),(1012,563009333559205917),(1019,218254266122244),(1020,7969952819826344042629),(1021,213858904293420),(1022,222652312633348),(1023,224851335888900),(1024,37783101295547712356818964),(1026,468429891147636781),(1027,3837386693624248025165),(1029,47832917008403),(1031,85767611654165),(1032,37782916828106973918961705),(1033,16108011625),(1035,3252501),(1036,3726656680789190975524),(1038,418870503634346005),(1042,563017027187785773),(1045,3252517),(1046,106115287662644),(1050,3252519),(1052,531454995955261447),(1053,216057927548972),(1054,572022031244566587),(1055,217707194990636),(1057,222105241501740),(1058,224854020571180),(1061,119687788433222472697184272),(1063,213861052039244),(1064,216060075294796),(1065,37480242601799905253621788),(1066,2474746156326073295823278390738994),(1067,20605143555348208803257764455995637780),(1069,3350845),(1070,7423673909982550660257605707481129),(1071,35737685065757),(1074,3252549),(1075,1148550411499913318),(1076,3318085),(1078,4612217497064990793783),(1081,3318087),(1083,222657145061452),(1084,14647120165776485146642),(1085,217709342736460),(1086,218259904036963),(1088,436895898267099168),(1090,633901768509583003671746486313),(1094,72846303851792363083071528),(1098,33854018585813373099032620),(1099,3726625148993387438100),(1100,38388006963242141405921340),(1101,77378373754336014173110312),(1103,3984965149812410720297),(1104,3837377668281373466665),(1105,77379554359468629979152541),(1107,139093925765189),(1114,959377234770149510),(1118,18135842856281025699545094),(1128,172883715516376598521623773845392886022188),(1129,55615199897253658359308340),(1145,954848889419759649),(1153,1040457422434017446),(1154,152463782373004307594579754684818475499536),(1155,38388006931717495716503634),(1156,77077507516135194125517000),(1157,270245117720600596),(1159,69827377766485),(1160,563017030140911676),(1161,37782769240634789804351524),(1164,5963285945833097349437124338106409),(1166,69827377635407),(1167,562985691710398481),(1170,1876092),(1177,110016861775403971802210345),(1179,508963937866719277),(1184,1157494381789184064),(1199,38388006967746843095203917),(1222,4685981958111478079561),(1225,572025880072405054),(1226,69827377741879),(1227,968378385771577479),(1229,140200686117036),(1230,69825297276990),(1232,1148544911525994536),(1233,463922444504735766),(1234,69827377766455),(1235,8892344059559383851165),(1236,1135037413527888044),(1237,572024230469492798),(1241,47832917008437),(1242,562985691240636436),(1243,69827377725500),(1244,65289853135170858824146985),(1245,4353900032386247680047),(1247,72846488526432222370603048),(1249,3837377681477190885412),(1251,101709120978984),(1253,459414445824065576),(1254,802216581217963555740656402436),(1255,1040450275608436886),(1256,4612154448320548741165),(1257,30240126828564),(1258,1157548813655220406),(1259,30226466282644251840389124),(1260,131400163139639),(1263,572024229194113079),(1265,69827377872958),(1269,2535603286540910609444941814972422),(1270,9445872508951536042172),(1271,69827176415294),(1272,3320765255823988736044),(1273,564565947767268582812511805481),(1276,5192774759006482977148132640604180),(1277,9408884439712303341743),(1278,8560262140434176327816),(1279,572025878998425653),(1281,7969952819276588228755),(1282,16107995241),(1283,38387748699819012279222310),(1286,9445818459157528158248),(1287,534855081420070523736198406197),(1288,314472437459597811936282525732),(1289,508942496181952557),(1291,572019281996005438),(1292,2069016245399113288403397306892294),(1294,72846562326919316090921136),(1297,61026586763311),(1298,8523538487),(1299,572025878662783005),(1300,7969952819276588228756),(1303,571992890495352870),(1304,414377898989232148),(1305,33854018585810625662386222),(1306,887266306565939270),(1307,69823350833184),(1308,109960826789897),(1310,255033179546553311831286497284),(1311,563003286044147789),(1312,32989040255012),(1313,178676679950412),(1314,436900847076114449),(1315,572010484829143110),(1316,531458844581601318),(1318,571992890495377446),(1319,65289853135177458309832745),(1322,69827377856604),(1323,436895898602479645),(1324,3726683695789549985833),(1325,4169432591651031146543),(1327,68726725025851),(1330,77078319244940828349309135),(1331,562985691106377760),(1332,563017031214440493),(1337,633901471333153050184327233708),(1342,25692736177649662017519660),(1348,4169324478868675223593),(1355,30829305680793252013326340),(1357,436900846605959197),(1359,70126220757660545743331415),(1362,4686036006804832821277),(1366,4612140932571314167849),(1371,69825498677277),(1372,563017031214342189),(1373,37782510923150869070675997),(1374,1751935993403334700),(1375,69827377684545),(1376,68723436593172),(1377,37783433377475084505653318),(1384,77380144799411770893017245),(1386,6571810230749138825169523169632326),(1390,633898146418155660241722908712),(1391,1040455223477985487),(1393,972895730301067411),(1394,68010194790013415992754316),(1396,1148541614467588279),(1397,106115557081245),(1399,4353927054535982620710),(1402,1080989263283650620),(1404,38387490413869084560539692),(1405,455617247499208736162452267081),(1406,69827377684535),(1411,572019281593229374),(1414,7933059331129169125523),(1415,572025877857476637),(1416,563017031214735420),(1418,4612194982366663966756),(1423,36876591371250382383013941),(1424,463926292795432998),(1426,468430991934283783),(1428,69827377741886),(1429,69827377684542),(1436,126457259827241),(1438,38387748713329810557501487),(1441,572025879736934494),(1444,1085494519158849702),(1447,9408924972110761762992),(1452,35667370430758768689618982),(1453,631422266376491898638158921885),(1455,15436906601),(1458,9664471073),(1460,77077913376038258994585776),(1465,72846304040972138493051015),(1473,77380144857964065217847501),(1476,131954817966121),(1477,9298185943824139460677),(1478,463922444504809545),(1479,69825297047574),(1480,68725987065885),(1483,32989040254996),(1484,1148519072331563158),(1485,69823350931488),(1488,3837377657284981997573),(1489,222657480679500),(1497,563017029201076269),(1498,46733271146501),(1501,454896551270432809),(1502,292185285143130397319258210311),(1503,1148545463832207567),(1504,4612194980714644938793),(1505,27203930345656096844718084),(1507,3136320334185749331972),(1511,382843355748802580),(1512,31131979875570177766735876),(1514,572022030372397118),(1515,1837530776884428881),(1516,86321663098932),(1521,702630267856863264),(1522,50583642480660),(1524,37782363340203724858834988),(1527,53332421550148),(1528,572010485097603104),(1532,495452590436827177),(1533,37479061866046405432672284),(1536,9445818456958974992544),(1538,69826371133495),(1541,69822679752751),(1546,69826907979835),(1547,69826908004411),(1552,572025879736918076),(1558,4362461201),(1559,68725651234869),(1561,572024230804594735),(1562,4685981958108189401125),(1564,2292184663456304618860934349520912),(1565,33852284393686771224117264),(1566,3984965149810598518789),(1575,1153061707239137463),(1576,1148550411030372535),(1578,118209782145156),(1579,85770296336469),(1580,38388006990269788900204597),(1583,68725651152941),(1588,4353900032388327940143),(1591,572022030506639422),(1592,35667149065323536305479753),(1593,21103786602893413748318751897244205088),(1600,468429892825489444),(1602,69825297129531),(1606,1085498367583903945),(1608,4353900032388327727111),(1609,56631627014151),(1610,15053052120388346691657),(1611,4686022498754461556768),(1612,563007134804353069),(1613,572025876515348512),(1615,3837359664329499680776),(1616,4686036006804967399511),(1617,68723839295520),(1618,722987208486467894123423760388),(1621,77078319199900433626169534),(1622,1148550411231813822),(1624,69827377766462),(1631,468429892288651341),(1632,972895723387936791),(1637,33853944789827131569438764),(1638,33854018585804027250196524),(1646,1085495069048758447),(1647,70126220946838673564442760),(1649,2576143346645639595222488381243436),(1653,972895730502393991),(1654,1153061707239055532),(1655,572019281996005441),(1659,14905473675745324285998),(1662,9408924972109419585729),(1663,1040453574143418569),(1665,563003286043754525),(1666,1824027674583752780),(1667,572024230267854903),(1670,563003284902903825),(1671,132504104681649),(1674,122060219670551),(1677,981902929958609095),(1678,77077913344508114606137545),(1679,3984965149814424215629),(1680,4612194981816908029997),(1681,68726725288027),(1682,571990141984759834),(1683,574473094970082798742581878982),(1689,64382863906313925882445969),(1694,572025877991931983),(1696,53331616145440),(1699,292188005410719004115774095439),(1701,463906499438460975),(1702,562980193548083220),(1703,35667149065323535231688772),(1705,2555860939762476901350322098241609),(1710,563017030878896181),(1712,123709890928846),(1716,34156213156219589218418733),(1718,9335137974922451017888),(1719,21460573363691889757585447),(1721,1148550411634352305),(1722,454910296508121096),(1723,572019281391788079),(1724,37783101295547711215902773),(1725,66497856775238581174181940),(1728,508960090515644448),(1729,4353940564784773193801),(1730,572019281996030017),(1737,562979093835259945),(1738,37479061866046405432614940),(1741,69825297080375),(1742,572019281593180192),(1745,508960090515800137),(1747,53332153073729),(1749,4685981958661636489263),(1755,3837377684775725768740),(1757,153824911881255357140351893032896446406709),(1758,77380144848956865694474416),(1760,572019281996062765),(1764,34088551882774),(1765,4612194980714980483113),(1772,172883050780674343712721709216983989731372),(1777,8302025743298712903840),(1778,69823350833169),(1779,69823350775825),(1780,572025880340602925),(1781,224308895670348),(1782,292763116192899092),(1786,4686036000755103023157),(1787,468430989786751023),(1788,1010196855121254340687550840876),(1789,35738288988177),(1791,572025878461554743),(1792,2576158206761814298244303869558828),(1793,122060287959175),(1798,572025879736934462),(1803,571992890495377430),(1805,4169459613797343305769),(1806,562985691106394148),(1809,1148541614736023735),(1813,999917328065290387),(1815,100616455241791),(1816,72846340934460285912645768),(1817,584371778990724007074964283556),(1819,2072628),(1821,69823350874141),(1822,119989282180510362326441990),(1824,30829748465705265861550086),(1825,562985691710398496),(1829,2089249138005804045390101610545156),(1833,38386715538020300621275180),(1834,5963320608758734235036160794886150),(1835,9335137998564367016093),(1836,1842018980395655174),(1838,123709689569481),(1843,563017029805056045),(1844,53332622778385),(1847,563000534513369133),(1851,3837386693624247951396),(1856,572025878662881333),(1857,1004367593928802326),(1858,53332622876701),(1859,69825498619933),(1860,1153061708514517182),(1863,106115288719412),(1864,5192928265382676990855906528378902),(1866,4058752127208774099017),(1868,5172638443557316751253578446143660),(1869,1085494517682479270),(1870,1153060607592603709),(1878,34088551882790),(1881,9335137996365679403184),(1885,454893802491289620),(1886,1837521980522930254),(1888,463926291520200745),(1890,463926290647785513),(1894,4353895502397200211990),(1898,572013781216305193),(1899,123314270987379752888311884),(1900,495452590638293065),(1901,139103322218702),(1905,8892344070555641061533),(1907,508962288800735305),(1908,70126220825214540153888823),(1911,563017029335531597),(1916,508960090045882400),(1917,2393576901411988894337161191063624),(1920,1144031959606591520),(1927,508963937866604583),(1928,8781695141206782714022),(1930,1040455223679312073),(1933,38386900045993434027507756),(1935,123709689569425),(1939,1080917243191697440),(1941,1071983720276877513),(1944,314473646016437503046470606892),(1947,27203967239144242988359686),(1950,2656412220204165152772),(1953,19647295310230786880356356),(1954,4169459613798484222000),(1955,30829600855720029130375172),(1958,77380144655278989489971345),(1960,1148524020670062645),(1961,572013781216305199),(1962,999917878961954963),(1963,1751948085346484228),(1964,454892702778335252),(1966,17047535735),(1967,563017030140936269),(1970,9445800424966601416864),(1971,38387896309805347112812623),(1975,454899300049502253),(1980,68725181423645),(1985,130857454854183),(1987,117657878831238),(1989,130857454854279),(1993,463904850171043881),(2000,122604070346807),(2001,8892371098751414640836),(2002,69823350931504),(2004,572008833883758630),(2006,508960090515644481),(2012,8117414157133615939717),(2013,31131795439656287464644612),(2018,37782252628212986168188974),(2019,3800484189480675614761),(2024,68726725238869),(2025,8227819878902483312678),(2026,69827377872990),(2028,572024229798355023),(2029,4612194981816908029993),(2030,69827377856572),(2031,69826572460049),(2033,4685981958661636603942),(2034,34156176249234388490338350),(2036,68723436593188),(2037,454910297112125460),(2041,14905261978522338271264),(2043,4169459613796068098093),(2044,572022031244599355),(2046,563017030879060045),(2049,508942496182009897),(2051,68726724976693),(2052,680113367083835445),(2053,25389656068923176257732614),(2057,572013783632502857),(2061,508967238012370989),(2064,30829748429675369062522886),(2066,4612235519711716900941),(2067,468426593351049284),(2068,1819524072808636460),(2069,4685981958661636407358),(2072,427877702889340951),(2075,1745020),(2077,1819487788119474205),(2081,309514329703916443748513726508),(2082,27203930345656096844718101),(2083,51682885427238),(2086,35665710034617308832768041),(2087,240187571441019951737509085201),(2089,69826370822199),(2091,1787975784867209222),(2098,2072660),(2099,2072663),(2100,10469777441),(2103,486444288650321940),(2107,66498779238544706290983045),(2108,68725584339004),(2109,1744996),(2111,117101545463845),(2112,563017030409093165),(2115,10469515297),(2117,11953868503918762827785),(2121,105558955188277),(2123,16949563708181030193928527322701692967),(2129,3726535066004918345748),(2130,2072676),(2132,104465954168871),(2133,454899300049461268),(2136,563017030409134125),(2137,1015860),(2139,1819484489450373164),(2140,3099179116718851145732),(2142,1040457421293019176),(2144,172884214058017037191601902706234969505836),(2145,1044962121572868231),(2147,454896551404675113),(2148,468400752277233669),(2151,1783487578738401321),(2152,252558810735946541210676813830),(2156,1783494178157273166),(2163,454917443333464069),(2164,77380144857966263972503728),(2166,4058752127208505663561),(2168,8818548027131586863177),(2170,468430991934496847),(2171,217707664891948),(2175,27203708975713964821717033),(2176,436891499951816733),(2177,4685981960860659916841),(2178,981901830581199045),(2179,1144000075715584033),(2180,727940178934492593807220351012),(2184,819740900598399009),(2185,4685981958111276490793),(2188,418865005472260125),(2189,69826371108911),(2190,3099219652963989602310),(2192,802216581217963559589350285382),(2194,33249297426088228964261943),(2197,314474552489441285133971152949),(2198,16107765865),(2201,15436677225),(2202,8560262142083443753095),(2205,4538394495273078022217),(2206,1004359347591594057),(2217,1013431976379195590),(2218,1085494519158989007),(2221,309513120224685469469543284740),(2222,4169459609948582707241),(2226,1148550411634589889),(2227,382843356084346909),(2229,562985691710398512),(2232,51133398310982),(2233,680113370640605237),(2234,32946770778245046251143196),(2237,534854477731978009061391564837),(2239,4058752127207096115207),(2242,53332488618047),(2245,4564077012883461696696524970369079),(2246,563012081533165641),(2248,1148541614467752086),(2251,309519165813126850280407080981),(2253,572025879736918108),(2255,563012082606710829),(2257,4612217502563153141830),(2258,4169401060405856100425),(2262,67625804152854),(2270,563003284903239712),(2271,4612194960923569856553),(2273,14647093138680357363716),(2274,562985691240636452),(2276,121510330744989),(2277,9371648620262064881744),(2287,29140346839060),(2293,2576175538829833489089161882615852),(2301,563012082741321796),(2304,4095645602710534299716),(2305,314473646569884865102522949700),(2306,807168341448901064183173947460),(2307,572010485164662857),(2309,968375087236694163),(2311,117108525670534),(2314,123710025162956),(2315,1000293939491215002092498681888),(2321,4612194960922965811241),(2322,100064081977431),(2323,213859374194732),(2325,105561640116311),(2331,72846340893926240267346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2705605 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x471453382370009 0x14ec03280df91aa 0xc01982470caa 0x24f2087c0cf00da) (w 0x43c49a86950162 0x33fc0198247009e 0x27c46f8003019e 0x19dc0f383ca809f)) (q (w 0x23648de809f8692 0x235a067c06d00ca 0x332c803410f98a2 0x33c0874123844e) (w 0x33e46f804f0066 0x139431285b3119d 0x4de3ee878a821f 0x5ec473810f11bd))) (q (q (w 0x103c037847f0a4a 0x159c7aa800f006a 0x33c04385731c06 0x13c00180330ee2) (w 0x1c4c30881f6809f 0xc0278464819f 0x15c402580ac809f 0xcc02787db004e)) (q (w 0x34543c640338006 0x2ce446a88e31d9a 0x235a025c0330746 0x238a026c8e5009a) (w 0x12c2b988d50422 0x12e01980030746 0x1b43cf87ef0099 0x3e2c007404d8066)))) (q (q (q (w 0x1cdc83b80bd0df6 0x1b140c883372172 0x23844678bc11d76 0x1cc0fa859b0d52) (w 0xb2429d8839078e 0x13e45448049034e 0x1e0c0a688c11712 0x2364019800319fe)) (q (w 0x33fc46a806d009a 0x237c472804b0006 0xae01588d88097 0xc4718fdb20f5) (w 0x36442e404d8066 0x1ad40958851115a 0x13e32a84f9087e 0x41da039c77513e5))) (q (q (w 0x27ec5df8aeb2392 0x1cc2b187750d52 0x233c460821918aa 0x13c0bc817f0306) (w 0x23640198b890f6a 0x3bc1d5804d0006 0x12e472804b00da 0x33fc409807311c9)) (q (w 0xc019804b0ae6 0x218c4e6404b80da 0x12e02588de809b 0xae40e581d510cd) (w 0x1fc863803911c2 0x14ec1a491c5136a 0xe60d387830006 0x1f740d7916511c5))))) (q (q (q (q (w 0xcc46a803911ae 0x43fa01cc06d0096 0x1ad465183cb237a 0x13e1a480651a82) (w 0x2364019806d11ae 0x2b601c804b18a2 0x235c077c9b911c1 0x15cc3ba88e718a2)) (q (w 0x1dc40198039015a 0x119446f80030096 0x18c6e440398006 0xe48c8810111aa) (w 0x7f4026404b8006 0x26e48e28abd0346 0x15c446b86a10a76 0x29c0d39153083a))) (q (q (w 0x40402588d51b92 0xcc01c80032322 0x23546e483810216 0xc01c91910202) (w 0x9c46c800308ca 0x2382025c0030072 0x2ba446b87751b96 0x1aa026c16f11ca)) (q (w 0x13432a890909b6 0x1dc48a980270066 0x12c04580390ae2 0x239c00184650006) (w 0x2392019c0030ee2 0xe646f88d71f5a 0x37a009c0131251 0x235c46f806500ee)))) (q (q (q (w 0x113403680130a76 0x4e00180330c0a 0xd4c05a80fb20f5 0x51c06a8b971582) (w 0xee400187b5001a 0x20fa025c59b09f2 0x95c0739007102e 0x2f4362919f172e)) (q (w 0x51c470833715d6 0xc29d87751a66 0x182c304848f010a 0x483a026c8cf0066) (w 0x214024804d0096 0x5fc2cd88c1119e 0x360419381790306 0x237c472912d09f2))) (q (q (w 0x18142ee800311aa 0xcc3058609091e 0x12e009806d089a 0x1d5c1d6821707d5) (w 0x10c05b827f0126 0x147c042817d0322 0x1f7415f8e691182 0x41a42ee8be2809b)) (q (w 0x182c304848f009a 0x12c03680330bba 0x118401940138026 0xaa009c0130097) (w 0x482a015c0330c0a 0xf5c0a38aeb03c6 0x5e40c188c1010a 0x47249078d810626)))))) (q (q (q (q (q (w 0x182c304848f0bba 0xeac472841b0066 0xc009806d0056 0x2e44467402b889a) (w 0x1b401985dd0056 0xae019860511be 0x181446b8065013d 0x182c304848f0922)) (q (w 0x136025806d0066 0x12c0bc8d0306e9 0x13415f8247026e 0x177400982eb0056) (w 0xe2009c06d0066 0xae01986050bba 0x4e001801308c9 0xe601985dd1e4d))) (q (q (w 0x1d6c19b80d51a65 0x2c447081a51782 0x13e4734861b1182 0x5e40bf88e5119e) (w 0x1774001806d0072 0xcc3058609091e 0x34ca01cc0130d42 0x230446780f306d6)) (q (w 0x36040a6817902fe 0x4c2ee90b311ca 0x182424780390056 0xae00180330c16) (w 0x24cc46b83491fe5 0x12444278877114a 0x1824247802b0e56 0x167c31184e70c16)))) (q (q (q (w 0xcc2ee80130c3e 0x9bc049401380da 0xe604280b70086 0x233c46082c30322) (w 0x340c27284fb0026 0x182424785dd0c46 0x1b401580330c16 0x10e03288d68027)) (q (w 0x233c28f82c30071 0x10c734817f1182 0x18142ee801302f2 0x182c304848f0056) (w 0x237c00184650066 0xa82009c0330c0a 0x489c422884717ae 0x413c1e583c5071e))) (q (q (w 0x1ad41a48ca30cee 0xc311903711ae 0x182424784910bba 0x2352015c0330c16) (w 0x1dd45024039972e 0x12e3ba80748087 0x139447180f90c41 0x27f423b83530c72)) (q (w 0x483c46a8069172e 0x28a401a872301aa 0x23942ee85d701e2 0x1b446c84070ae6) (w 0x182c304848f0026 0x233a026c0030066 0x1b4472804d0096 0x10e00180430006))))) (q (q (q (q (w 0x35409b83550071 0xd42a6819b119e 0x48dc23a89a900e2 0x145c01887750af2) (w 0x23640438573080e 0x1e7c02187dd057e 0x1814001802b00da 0xcc3058609091e)) (q (w 0x1dd4077402b8026 0x4c46c8573206e 0xc601588d70006 0xac01cca4f20f5) (w 0x4c46c8573206e 0x1c8a021c8e50006 0xd5446785d701e2 0x2384762850b11aa))) (q (q (w 0x10c67e877511c6 0x15cc81b80310056 0x123c00988d9080e 0xc019860b0c12) (w 0x238c67e88e48087 0x2364021868d0d3a 0x1824247802b0062 0xae00980330c16)) (q (w 0x15b2018c18511ad 0xd458680f101fa 0x101c46088cf0a32 0x23640c1817f0ae6) (w 0x182424780030056 0x119400980330c16 0xcc30288df0006 0xae6828d808027)))) (q (q (q (w 0xce4b0815d1305 0x23f201ac09712c1 0x2392021c9871d0e 0x12e00988e91b3a) (w 0x13647886bd156d 0x23a2025c04b11b1 0x1a62f780638026 0x21dc3be921719c5)) (q (w 0x1c342148bbc80d7 0x8dc17087650ed2 0x18741e58e590a86 0x121c30f806b068a) (w 0x188c27388771162 0x1ae3be888117e2 0x1b64e98d95172d 0xe041fb8c6f0c95))) (q (q (w 0x27b47a686c311c2 0x239c3f183731cae 0x110c03588d71182 0x187c27d84e70b36) (w 0x12c39580690c46 0x3292025c0630efa 0x236a035c7f7017e 0xdcc7a6404b8096)) (q (w 0x12c46c40758fc6 0x1a454d88ce8097 0x614025c8db0096 0x274c11e835a80d3) (w 0x1de42d83d3172e 0x2161ce8a230f7d 0x2864036409380da 0x1c1c7d482ff0206))))))) (q (q (q (q (q (q (w 0x30141cf8b8f1446 0x366c03b8ebd1b36 0x2f5417f8f3680ef 0x1df4487839f00da) (w 0x21404fc4ef012f 0x2b62f7861b1b36 0x235401683d716c9 0x1dc058c8d7138e)) (q (w 0x185c2d588e706e6 0x2d646b81310c32 0x2de19b83730251 0x481c05b80ad0161) (w 0x18c03488d7016a 0x2b646c81310096 0x185c2d58d9b0125 0x2b605688da8127))) (q (q (w 0x17bc05ac013220d 0x239206fc04b015a 0x5e4018807d1ada 0x4444169861b09f2) (w 0x2b40c289c701be 0x1da018c8d90096 0x446430c861709c6 0xc405a80690d7a)) (q (w 0x27a03bc04b015a 0x21430d88f109ce 0x1dc06f84931b36 0x2b40188069016a) (w 0x12c05688f30096 0x12e26e80628063 0x7a436780230435 0x44b48998305057e)))) (q (q (q (w 0x271c46b88d5005a 0x1a6018867b0096 0xe7c37d8f831f51 0xc0a03bc5ef180a) (w 0xc403189a5124a 0x243c492403180d2 0x3f1c4be406980c6 0x2fea056c9551306)) (q (w 0x3f1c47040b5907a 0x20f45e840df91c6 0x3eec7ac82e101b6 0x6946e083ff15de) (w 0x25444a7894d0dfa 0xc403480ad01be 0x1992056c0131eba 0x1d7a06fc76703ae))) (q (q (w 0x94c10f40ef9c5e 0x3ce48788e681e3 0xf4c3b092031d79 0x69444b8a591032) (w 0x221426e893c81f3 0x3ee30980130fda 0x20fc5da80f11d79 0x186c59e8bfb108a)) (q (w 0x3c627c85ef182e 0x13e4078859511c1 0x4c43cf80fb0772 0xc403480630efa) (w 0x25ec5c580f881e3 0xc427c80f1121e 0x3c603480630efa 0x2fbc45082410c9d))))) (q (q (q (q (w 0xfdc40c8c810ca2 0x3c44bc8725034a 0x1a4031877d0062 0x3c62f78a1080d3) (w 0x472a034c06911b1 0xcfc46840f9806a 0x28c43b1852f1b76 0x38423d8a57240e)) (q (w 0x1df446784f90b5a 0x1a427c80f90caa 0x4c018854f015a 0x10e03480130086) (w 0x10c026c04d12a9 0x270a021c01300d2 0x67c1064069834a 0x10843b08bf8815b))) (q (q (w 0x228207ccfd90e0e 0xfdc44b8615100a 0x235a07dc59d0b56 0x137447388e10652) (w 0x1cac2cd85ab01f6 0xb403a40fb8efa 0x13ec47388d71182 0x13742f782690c36)) (q (w 0x1df446a80fb00d2 0x1cac2a7803100c6 0xb4c021c8d90086 0x3de4052898880eb) (w 0x429403e40a59202 0xc4021807500d2 0x3de40b8894c80d3 0x10c03488f10a22)))) (q (q (q (w 0xc409080438062 0x10c04d803280d3 0x16ac00989870062 0x4802019c0690b52) (w 0x1b404b854309ce 0x16ac3c18c05182e 0x2f1c42a40758b52 0xe5c64b8f9305fe)) (q (w 0x1e0c03680930f32 0x16742d581350592 0x1d2036c1250b52 0xc40198075824a) (w 0xce03481310086 0x221435f89ed12f9 0x1cac4c48941128a 0x16ac034803300ea))) (q (q (w 0x10c01880130b36 0x27c1e340338262 0x1a69038783182e 0x4840988063024a) (w 0xce02180310066 0x301460b8703012d 0x4844a880638f06 0x4c4aa81250b52)) (q (w 0x3aec03640938262 0x1b7c44f894c80db 0x150c0498e570d86 0x254c090893500da) (w 0x2554098859b0b56 0xbfc7a1406d8026 0x4943c1838d209a 0xf1c27a80628127)))))) (q (q (q (q (q (w 0x24c092813112a2 0x4c4aa806d0176 0x130467b4063826a 0xe7c1e387fd1f26) (w 0xb243c18839180a 0x2ec031872b024a 0x4c019895500da 0xce0188043026a)) (q (w 0xd42d6812100e9 0xcc01880430026 0x49455b8068806b 0x29409a80bb0126) (w 0xc40218013006a 0x4c019804d0066 0x1c14143915c8067 0x21a42029202806b))) (q (q (w 0x2eec45481a31996 0x401c1a089331fd2 0x16bc3c882270596 0x38cc32940438b3e) (w 0x13615a86e30372 0x18e1c690090d61 0x5d2034c3531215 0x1c148f5406d8232)) (q (w 0x25e18989a680eb 0x9b204dcc5711b5 0x27e1ce82671e1e 0x2961a08353107d) (w 0x103c24684370d01 0xcd2037c7f900de 0x1f840a48eb31a36 0x40c3fb40bb8aea)))) (q (q (q (w 0xb7c4e140fb8212 0x7441d8820a81fb 0x34145eb895e8213 0x428c467410f8bc2) (w 0x16dc338412984e2 0xd4c840412b83d2 0x1e4433e8c1715f2 0x26dc8ba87aa8263)) (q (w 0x1bfc52141378f22 0x50e39f873d15aa 0x3c420a3c7df0281 0x107485e41538e3e) (w 0x1bf48928e0c82bb 0x32b438c836082bf 0x5c68738bd082df 0x1b8c2728a350ca5))) (q (q (w 0x5d62128a0d0372 0x5de2ef85e51aa5 0x5ee23a91350895 0x23a447085b700ed) (w 0x40da0bec8e311be 0x23a483d817f9842 0x4e4312418b91ca 0x44040154139828a)) (q (w 0x368c2518d048057 0xae015813f027a 0x1e0c1648a23013d 0xae015903a813f) (w 0x16bc2cf8f6710ed 0xd048cd86c51086 0x27c156813d8f22 0x23a427c893702fa))))) (q (q (q (q (w 0x62c89688e511be 0x27e3c1844d0a76 0x236c003803311b9 0x113404f912d11be) (w 0x288c6fb8f44813f 0x8e47fb413f8d16 0x29040bf81b0828b 0x4f4015885682fb)) (q (w 0x1e0c16482e50362 0xae41f882b0092 0x2fea087c10f1685 0x1240be802b0272) (w 0x13e480d883f1056 0x3f94035402ba0a6 0xe343c48bd5160e 0x2114415810f0056))) (q (q (w 0x414c018883f1086 0x237480d873722fe 0x13e402486fd027e 0x239446f88e9131a) (w 0xb243c1809f0d16 0x17ac3dc402b889a 0xb418340498e06 0x23540f489c711ae)) (q (w 0x238c26e802b013f 0x30e2015c8e911be 0x137437e8fdf182e 0x13e43be802b1b56) (w 0x44b447288df11d2 0xcc46d402b889a 0x2374087c7710067 0x1a8422688e720ce)))) (q (q (q (w 0x235209cc02b11be 0x28fc821413f934a 0x1242f78c171b46 0x13e409c87911572) (w 0x237c47480350efa 0x21d2015c8e50056 0x268a01ad20502c6 0x2392024c4251d22)) (q (w 0xac00988dd1df2 0x184022413991be 0x4c46e88df11ca 0x238c226912d0056) (w 0x11609c806511ae 0x218a030c59f2349 0x44842ab805d1eae 0x21ec20f8253193e))) (q (q (w 0x17a46d180010b5e 0x18420b87810166 0x4c46e84f9055a 0x23942be80450a76) (w 0xac009800911be 0x16f2022c44d225a 0x219463485511932 0x21ec43b814313ae)) (q (w 0x77200bc45f002e 0x199c01e81ff0b1e 0x46b43808c5f0142 0x30bc39b873f0ec2) (w 0x16bc365843f1586 0x1094343845f002e 0xab4030804506f2 0x237c46e84f90f02)))))))) (q (q (q (q (q (q (q (w 0x4c29d912d11ca 0x26226802b0012 0x30541cc815b0659 0x1e443be83410596) (w 0x477c61a82e6802f 0x198c6b786648057 0xae0a2802a807b 0xaa022c0b51179)) (q (w 0x304171402b8dfa 0x27c44dd89e280c3 0x404c32e84b315f2 0x10943bf868b0856) (w 0x6f40db40659582 0x3ab417f81de8143 0x17140528835073e 0x240508791172e))) (q (q (w 0x23544e3818c8167 0x2cc05ac0a10772 0x4342059c00911c6 0x17744d980a7084e) (w 0xd4c7a8810b021a 0x237446a8b970682 0x2cc47480131342 0x29e00480a111c6)) (q (w 0x4082059c77504e1 0xbfc2fe810313d6 0xe7c4ca82f71d5a 0x2d455c82c90b8a) (w 0x4c474877d0f22 0x28447188e511ba 0x31c47240b58012 0x3a0a060c44d016a)))) (q (q (q (w 0x1d8c3e78139821a 0x1d9c09c41438fbe 0x1eac16f864d0216 0x1dd447086c50286) (w 0x23a44d088d51ea2 0x1e0412288db0182 0x2405080a7016a 0x238c472844d225a)) (q (w 0x47c0b08084814f 0x34940ab83c4810b 0xbfc04290210672 0x28bc1c687891426) (w 0x1b02042c77d0592 0x214a05ac7630f2e 0x14bc8b3854b0db6 0x23847f583f71dce))) (q (q (w 0x11348968613124a 0x236c00988e911ca 0x29c46b88e70ee2 0xfc422d40c18012) (w 0x1e5c2fe89f109e2 0xe4c50987bb0f7e 0x1bec20e82571ff2 0x16dc09590bd0132)) (q (w 0x1df4472844d225a 0x236c0f4801311d2 0x238c05388d70ee2 0x13c43988e008133) (w 0xa2c2fa85fd006a 0x27bc3cb87bc806b 0x42e1c9877d182a 0xd41e181c301f9))))) (q (q (q (q (w 0xfdc1c98a130216 0x36c070809911c2 0x23543b888db0182 0x2430988e7010a) (w 0x29c46b844d225a 0x4c474877d11ca 0x4c47489ff11ba 0xd605388d711ba)) (q (w 0x2384365815d05a9 0x11bc1c38a6911aa 0x1e442818c211fba 0x238c226912d1bea) (w 0x239c1a4878111ca 0x29c46b803520ce 0xe24051907a810b 0x419c473834911ca))) (q (q (w 0x28e06c830e8133 0x1cdc39c84e90b85 0x30437d86288183 0x183c1f98a5f0f26) (w 0x238457a86c51622 0x22c05180d50eea 0x214474809911aa 0x91447388db0692)) (q (w 0x29c46b803520ce 0x2394226912d0012 0x38ec0718494806b 0x20ac2fe88db00d6) (w 0x285c2b887630f2e 0x45fc6838d69107e 0x352c1c6878900c6 0x235c7fc86130592)))) (q (q (q (w 0x113489680090142 0x4c47486fd0efe 0x1ae01a88e511ba 0x1d943b4862d0079) (w 0x26aa042c6fd0efe 0x37b41c98cef016a 0x3fe4309802b010a 0x1dfc89680a111ae)) (q (w 0x239400988e90dfa 0x1ffc64a8daa810b 0x17d42fe80411ade 0x33bc509874b2056) (w 0x21406d80e30726 0x239c035877111b6 0x2405088d71ff2 0x237400988e90dfa))) (q (q (w 0x113489680350efe 0x201c46d404191ca 0x15c43b1879710ee 0x352c0318d071086) (w 0x370437e8ff90592 0x18e3bf801311d2 0x70c3b1854520c9 0x18b46bb844f10be)) (q (w 0x18c01e8dab0762 0x370431d80ff1b06 0x239c46b8ff90082 0x1dfc00486130142) (w 0x23a437e844d225a 0xd447288dd0026 0x409455c84b48083 0x2d0c3c88e0d00c7)))))) (q (q (q (q (q (w 0x1bf4226912d0082 0x239446e801311d2 0x271c3a44041806a 0x1dfc0af831911aa) (w 0xab4212844d225a 0x10401a88e50f42 0x3d44086804880d7 0x44b400487df010b)) (q (w 0x10401a9093089a 0xc2204cc06b11d2 0x1f7c053c0490202 0x44b400488d7138e) (w 0x1e84156808b089a 0x2354020803511ca 0x10b2035c06b11d2 0x44b404c806b0692))) (q (q (w 0x23943d082ad089a 0x380a01ac041006a 0x65420c920f1f42 0x35345cb88cf066e) (w 0x2b7c6b0801311d2 0x465c57a40418142 0x15341f7877511c2 0x2394050804101aa)) (q (w 0x1068968adf1ac2 0x10446b8503206d 0x15c400988e911c6 0x10409088da8083) (w 0x2405088d7089a 0x225c8524041806a 0xed2035c03511ce 0xc24720833304ae)))) (q (q (q (w 0x81c040803718aa 0xb7c0aa8151041a 0xcdc19c806b01aa 0x400c0bc88c10baa) (w 0x28dc6f290871426 0x23543b888db0726 0x235c18e82990082 0x44b400480a111ce)) (q (w 0x23a401a88e5089a 0x15c403940378026 0x2f944f8404191ca 0x37ac7ea870300ea) (w 0x2152035cac1108a 0x2ca486085fd0596 0x3f52039c7910efa 0x1cc1cc84b500ea))) (q (q (w 0x26dc7ee90790a7e 0x1db2039c7911572 0x415c43e825314fa 0x1cc1a080a505b6) (w 0x2ae43be86f300d6 0x236c057918d0f22 0x4c47480370082 0x1134896800911ba)) (q (w 0x41201bc03511ca 0x2e424890c91746 0x27540cb832b13f2 0x235c41f88430702) (w 0x3a428a80a91366 0x23540fc81a7021a 0x23042a7912d0012 0x113406388e9029a))))) (q (q (q (q (w 0x23943c0803511c6 0x10601b906711ce 0x23845e086930149 0x18d42ee80010eea) (w 0x388c1958f1f0b9a 0x236c89687df032e 0x5344608009048a 0x238c22680c711d2)) (q (w 0xbac4728781006a 0x419c47380410116 0x487b406b806e 0x174491191bf02ca) (w 0x104175806b11ae 0xdc3c0906711ce 0xd4472844d225a 0x1d2c0e88844806f))) (q (q (w 0x33bc1c98deb1426 0x1bf470d8ff909e2 0x44b446e801311d2 0x1dfc01a88e5089a) (w 0x2405088d7006e 0x243d082ac8013 0x2d0a004c03711ca 0x1bf4020ce0d00c6)) (q (w 0x237400988e90f22 0xdc472844d225a 0x1e841d440638012 0x247ed88e100c6) (w 0x2601a88e5006e 0x85410d90c30045 0x7a430882bf0626 0xd60f48a9e8047)))) (q (q (q (w 0xde1a986d31fb9 0x1df4619809d0415 0x22544c940638f22 0x45d4617406b93c6) (w 0xe844f14073a00e 0x17f403940758e12 0x1ce1a08c150cae 0x2063f381951801)) (q (w 0x4c47489a5206d 0x237446b802311aa 0x233a04cc00911c6 0x237c05080811a9a) (w 0x235c01188d50132 0x26600488e311ba 0x6541f4838100d5 0x2b043c8807d0b8a))) (q (q (w 0x237c05083dd0fce 0x113404c88db0062 0x2e5c19b82bf0e56 0x4c474877d11aa) (w 0x238c46e88d70046 0x8f44e9406b8012 0x23540358099972e 0x238c00488d70046)) (q (w 0x302c37c406b91ba 0x72c0ce90210436 0x274c18b82ff0672 0xbac1c68b97149a) (w 0xee400488e30c22 0x192a054c01311d2 0xfdc3b38bcf1d3a 0x236c3b788e11fd6))))))) (q (q (q (q (q (q (w 0x189c3f08edb0ee2 0x2be004861103d2 0x2bc025c04b11bd 0x4c4ff88e8815f) (w 0x2d405788e6816b 0x2a647180a911aa 0x2a418180b51249 0x2a646e844d00d6)) (q (w 0x2a485584b30499 0x237400988e900d6 0x28408788de80d7 0x2be22680a991ce) (w 0x235400988e9134a 0x238c46e88d70046 0xbfc08b40b58012 0x45ec24f90270cae))) (q (q (w 0x26541cf8a41136e 0xd5406e83cd11c2 0x2042b888cf0166 0x1ac06a80b511be) (w 0x23a405787910b8a 0x235c01188d50026 0x2ce00488e311ba 0x1f9c17f838115b9)) (q (w 0x141c52440b58012 0x38c05a8a970ffa 0xc413888df01b6 0x1e442e280b311b6) (w 0x2354035844d015e 0x8c00988e90efa 0x2447188dd11ae 0x264c18f8894815f)))) (q (q (q (w 0x1341c0823313c6 0x237c57587e715ba 0x17143ba803104e2 0x1df4308872b089a) (w 0x79401188d500d6 0x238c3b788e70f22 0x237400988e90012 0x235c22680af0606)) (q (w 0x11341e080a8809b 0x8c46a801311d2 0xf0447340a98012 0x13405483030ede) (w 0x113446b802311aa 0x4c47488e30012 0x40c44ef404d91ba 0x123a054c38d1c2e))) (q (q (w 0x23540f486270bee 0x8cc3b082df0152 0x1b0c373864b0ca2 0x7941b380530f66) (w 0x1f842ea88e107ee 0xc413888df0ede 0x1844226877111b6 0x23a403588e30012)) (q (w 0x1ae02688dd0026 0x23a403589ff11cd 0x1ae02688dd0026 0xc0c1c98df51249) (w 0x4c474804d00d6 0x27a026c44d11ba 0x1ae02688e3144a 0x13947b2859711bd))))) (q (q (q (q (w 0x3d443a88e990dee 0x1c4c26987dd16d2 0x235c15f90670c22 0x113400488e30a9e) (w 0x1ac474409f809a 0x1a5417d406b813e 0x1e443c085851e36 0x419c55f88e6813f)) (q (w 0x622054c04d00d6 0x1ac05488e9019e 0x13600488e3009a 0x113446f90370065) (w 0x235c050804d0d16 0x4c224406b91ba 0x2fa471e40a991ba 0xe044f182ff0e0e))) (q (q (w 0x2040ca83e911b6 0x2e5c41f88cf066e 0x23a47a98ac11a9a 0x2be00487e70026) (w 0x37406b81db0ff9 0x243458081119e 0x19743838df88167 0x28f4214917f1926)) (q (w 0x236c06d80e320ae 0x210c41f88450166 0x23a47a980090e56 0xbda059c68b0026) (w 0x366c1a08d2502d6 0x237c05780b3072e 0x237400988e90152 0x1ac00488d7057e)))) (q (q (q (w 0x2a6026877f0592 0xfc0b480b70161 0x32c42f783a11faa 0x23a451388cf182e) (w 0x1343bf88d70026 0x123c39490e8815f 0x9e42cd86c30c06 0xdfc4db8fdd0ae2)) (q (w 0x1f41f2835511b6 0x237c04b87e7119e 0x23a40268655015e 0x1e7c00482bf0026) (w 0x235401689c7060a 0x237403580a911ae 0x2a64539166812f 0x3214196815b0789))) (q (q (w 0x38f43fe883f2052 0x1d8c062845b0852 0x127c5e782570ed6 0xcdc1b38807197e) (w 0x1b0c6a787b305ba 0x30c1ff83f71b6e 0x1dbc2ea88e10c76 0x237c3f080a9119e)) (q (w 0x239c81b88db0062 0x23a4004872b089a 0x1dfc04b88dd0026 0x326a018c04d0d16) (w 0x167c67189f10c2e 0x1662054c7911fb2 0x14ec1c98e3b00e6 0x35741a489b7093e)))))) (q (q (q (q (q (w 0x1dfc00988e90f22 0x36dc63882dc80e7 0x3cc46ec863b07ee 0x2a403988db20f2) (w 0xd244db8d5d093e 0x25c01883910f22 0x1dfc34580090e56 0x237400988e9009a)) (q (w 0x25e31d89d08063 0x6fc11180250e65 0x3c04b88e10af6 0x271c01683050662) (w 0x1ac1a983c111aa 0x1a2c00488d7057e 0x237400988e9009a 0x39da012c031046a))) (q (q (w 0x236c3b788e10356 0x13434580310ee2 0x239c3c88de880d7 0x23a4018802500d6) (w 0x120a012c8dd0026 0x109432e842b07ea 0x20cc250868b2026 0x10ac32e901310a2)) (q (w 0x9400382ad084a 0x92018c04d0d16 0x1f74026868b010a 0xb4053406b8012) (w 0x1f7403588d5138e 0x94004803111d2 0xc646b804d0d16 0x448446f84e5137d)))) (q (q (q (w 0x2384361886315f6 0x3f7442788d5138e 0xf0401b865d2026 0x235c21280090856) (w 0x1c156803106a6 0x1ae012804d0d16 0x456c74a84cb1719 0x6a401d87610ec6)) (q (w 0x29040838e6f104a 0x10941648b250132 0x2e62042c3530d16 0x40404288d5138e) (w 0x23a43ee899b0092 0x235c018823500d6 0x1a2c00382ad0012 0x212a018c025009a))) (q (q (w 0xf0c80587f7030e 0x392c176880b1c86 0x352c4da91c50032 0x1a2c00382c9164a) (w 0x207409b40198692 0x19443b80a92052 0x197480989b70722 0x1c212877f0856)) (q (w 0x116a024c3490d16 0x1ae27785af02ce 0x94003907b11b5 0xb8a04cc04d0d16) (w 0x14d46498e1d223a 0x5dc5c689a30ed6 0x109403f806b0132 0xab401880490692))))) (q (q (q (q (w 0x134012868b000e 0x2e0a035c0090e56 0x1804876848f0df6 0x15ec0ba8ced0bba) (w 0x1bec3e6407f8fb6 0x32b403f88e11db2 0x23a403588df0fb6 0x6446a808b0092)) (q (w 0x1c15680090e56 0xc4026868b004a 0x1e445d98a468033 0x640c286768093) (w 0x1343458007055a 0x4da035c031004a 0x10ac80980650276 0x1961a4868b000e))) (q (q (w 0xb2404291ad1049 0x1d8c8584085884a 0x177403f8b8d11c2 0x23540458ced195a) (w 0x19447487db010a 0x8d433b806b11be 0x1c15680310032 0x24026868b004a)) (q (w 0x64350810e8033 0x284012c8df089a 0x4192018c8e711ae 0x1f843b788e1110a) (w 0x13600c86a10012 0xc647380310096 0x1a8422687750065 0x18c3fd40658032)))) (q (q (q (w 0x42e4073805b102a 0xb9c45082cd0036 0x1a840d28fe905c2 0x30cc04e87ae80c7) (w 0x30ea035c7910efa 0x20cc2f789191cd2 0x3fa44d2806b1076 0x1cac03288e1034a)) (q (w 0x1a8400988e90012 0x1612032c0310032 0x11bc03183870b5e 0xd2444c8d5d136e) (w 0xcc513853b00ca 0x1df4004872b089a 0xc43c880190d42 0x10e2031c01311d2))) (q (q (w 0xc2c2c185fd0b6a 0x49409a8839132a 0x1df4004872b0592 0x157c08e40658032) (w 0x72c28d8ad11692 0x28e4351820b091e 0x228c14082c31a1e 0x19446a802d19ba)) (q (w 0x1dd446d807d032a 0x113447091550d4a 0x4c47480190d42 0x1f9c47180310f3e) (w 0x1f603188df0012 0x15c404080910c5d 0x236a03fc0190012 0x1f40d2807f074a))))))))) (q (q (q (q (q (q (q (w 0x237c01880190d42 0xe4c44c406380c6 0x18c46b834900fb 0x23a401880090e56) (w 0x92c46d40318026 0x239c00c80310ee2 0x10c617406391ba 0x1eba021c6a10efa)) (q (w 0x16143b3853702e2 0x21dc0b48a550b22 0x3f547af81591876 0x17bc01f8e691086) (w 0x3e402180751962 0xc400c80090e56 0x4c47480630f22 0xe6408d403f91ba))) (q (q (w 0x26dc24f85850596 0x233c1aa83cd00ea 0xfc46f808100fe 0xc4004872b0a76) (w 0x4c47480630f22 0x3ee201fc8d711ba 0x40400780cb0232 0x265c05e85310b36)) (q (w 0x72c5e8830b061a 0x82c82b81a305b2 0x28e41408173041a 0x20fc19b8f4d07d2) (w 0x24395844d003a 0x19446a802d0f22 0x6401886a11f8e 0x332a00ec01311d2)))) (q (q (q (w 0x30542da85a30bfa 0x1d400e8c2f200e 0x3f1c46f81950fce 0xfc46d80330bb6) (w 0x24395844d11ae 0x1a8400988e90efa 0x1e7c46e80310032 0x41e43f2401d80c6)) (q (w 0x2a403988db1f8e 0xe446ae89b7093e 0x24395801d0692 0x1e4401880190efa) (w 0x237400988e900c6 0x23740268024803b 0x1c1c7ea402591ce 0x20dc6f5915b03c2))) (q (q (w 0x1eac3fe87ff0daa 0x16c02e82cd1cce 0x364c270879106a6 0x9403486b3034e) (w 0x4c474801d044a 0x7600c86a111ba 0xe841cc8001107d 0x1e0459585fb15fa)) (q (w 0x1a8400e8007055a 0x3d443e640018032 0x24012c7130fba 0x1747a34031803a) (w 0x69c27082cd00b6 0x441282250d66 0x235c01888e90f22 0x1a8400e8007055a))))) (q (q (q (q (w 0x27a000c8e30032 0x26dc2378387093e 0xc63c088991fba 0xab40008613009d) (w 0x7400c86a1000e 0x1de40b780548067 0x1f6c22386a50a1e 0x23540458e88807f)) (q (w 0x1f6c01f88e1218e 0x24226803311be 0x41a488e30a9e 0x643508007055a) (w 0x42a42704033803a 0x1dec018838111aa 0xc7401988e91132 0x1cac00083b90692))) (q (q (w 0x7400382ad0012 0x210a000c0190d42 0x1a8400382b30086 0x17c08489f08063) (w 0x1a8432e89050246 0x6947f487848067 0x197443b80310066 0x1a8400390130856)) (q (w 0x468c76b4031884a 0x1c3c085852242 0xce422886b084a 0x332c45490f5011d) (w 0x401c01d91711266 0x10943508007185e 0x1d9c89e87d0807f 0x10945ac86670df6)))) (q (q (q (w 0x313c87887cc8087 0x3d4402181d511aa 0x743c080090fba 0x10e00080190d42) (w 0x1acc024805f1209 0x10ac32e8031012e 0x109435080072026 0xa0c4dd83c28063)) (q (w 0x1eb4387913a8093 0x2114240803b1166 0x1094350803f0066 0xfec7dd40338062) (w 0xcc7608b211776 0x364c3b582f08067 0x235c1a480490066 0x109401888e90086))) (q (q (w 0x1e0400382ad0002 0x1cac00c86a1003a 0x17bc88d40018012 0x1b1c68f87368013) (w 0x76571862a8033 0x1dcc0e585dd0695 0x1bb2018c38d149a 0xe8450340338efe)) (q (w 0x1a343bf870903a2 0x395438384308077 0x20cc4218873007a 0xac022403d9076) (w 0x188a015c6fd0efe 0x316201fc5e521ea 0xafc50e40438efa 0x1bf43428040808b)))))) (q (q (q (q (q (w 0x180488240418f22 0x29946b0404982f6 0x13604387751a3a 0x4f200ec43b0039) (w 0x1a743be8bc10d26 0x470a027c7911572 0x127c01040558932 0x1e0434b8811155a)) (q (w 0x3204010405b8692 0x1a5c0d28781155a 0x17604d89b68043 0x17e009807d11d1) (w 0x16d42d1801715f1 0x27444db8b9b13c6 0x236c02f863b0cfe 0x446c8393004e))) (q (q (w 0x485202fc01311d2 0x21c038847d0812 0x247c46040638aea 0xe4c02f88e100c6) (w 0x236401388e500ba 0x17e00988e90002 0x1f9c0ca86f50239 0x17402f88d700c7)) (q (w 0x15d4013801311d2 0x446c88e50a42 0x235c03188ce80bb 0x148402e834906aa) (w 0x239400088d90aea 0x4c74088e880bb 0x4fa02fc05d11be 0x237c00988e90046)))) (q (q (q (w 0xe6448887848047 0x25c7ee8b290da2 0x1e4401188e316be 0x4c47488df0bde) (w 0x174472877520f6 0x23a407b805f11ae 0x17e02e88df0026 0x224075806d01a5)) (q (w 0xf400788c11922 0xe041d085d9074e 0x265459488d50162 0x8c4718b5f0c76) (w 0x41ec46b80870efa 0x23642b9806f0eea 0x23a446f85ef0002 0xd4c19b88dd0026))) (q (q (w 0xd5446783490682 0x8c20588da8047 0x23a402e88df00be 0x8e47288dd0026) (w 0x4c4748fa511ad 0x180c029848e807b 0x1f840a485d506ce 0x233c1a3803c80a7)) (q (w 0x235c14082a900a6 0x21c05085750176 0xf6473800111b2 0x201c243404b8096) (w 0x2a5c3ff867f0e0e 0x26745ea810304ca 0xbfc6e483ff180a 0x238446d839f1f52))))) (q (q (q (q (w 0x4b43b7877111aa 0x237c2f7804b11ae 0x239401188e7007a 0x4c474877d0002) (w 0x2c3c474402391ba 0x9c46d88cf0026 0xf600088d911ba 0xf40508e3b11ad)) (q (w 0x2374467801311d2 0x238c3038472807b 0x1cac552804111c2 0x446c85730046) (w 0x237c2f78e8511b6 0x233c00988e9007a 0x3a1446d903711ba 0x23a401e88df0bde))) (q (q (w 0xf646e88cf0026 0x2b8c4e7917311a9 0x10ec72e8cdf05ae 0x23a43be86391e2a) (w 0x446c85750026 0x30b4460404b91ba 0x1d2c2ee8d6f07a2 0x3fe45098cef2056)) (q (w 0x2842ea88d70726 0x1bf40208a0f11ce 0x15d402588e31026 0x23a43be800111b2) (w 0x8c39588dd0026 0x19544e5404b807a 0x276479540538002 0x3ea40e58ee880bb)))) (q (q (q (w 0x18e421d8053073e 0x237c2f7800111b2 0x237400988e90096 0x236c32f8c7280a7) (w 0xdcc3b884710162 0xe4c1cf88d71fc6 0x204c0208a1711ce 0x237c2f7805311c6)) (q (w 0x4c47480010096 0xf4011872b11ba 0x38c45b988b48047 0xf62bb808705ae) (w 0x20c03881c91119 0x604843814f1182 0x35847c380d102f2 0xc341c98349078a))) (q (q (w 0x7a404588d71d36 0x3457e88d5003e 0xa43ba803d0016 0x153c00088d911be) (w 0x8c83388e70e56 0x235408682488017 0x21c00585e7006a 0x2e011800111b2)) (q (w 0x5041608a030331 0x15dc01e8a65091e 0x12743ed807b169e 0x2362006c775010e) (w 0x1201ec00101ea 0x9416488d71ede 0x3446f803d11aa 0x23a4001853b20f6))))))) (q (q (q (q (q (q (w 0x195483388e70016 0x1600088d90046 0xab4000801f2455 0xab43959225048a) (w 0x122005c8df048a 0x2c474804d14ca 0x14842bb87710eea 0x8c2a788df0052)) (q (w 0x1400088d9010e 0xd2405489b68017 0x60c35a8130801b 0x3446b83a71182) (w 0xacc0458f5f119e 0x18ec3c884b7144e 0x14ec83d827b055a 0x446c80870e56))) (q (q (w 0x179c3c0800511c6 0x241a006c00b0046 0x9605580070a5a 0x18ec46a8b1f2255) (w 0x41ec00687910856 0x179c01288db055a 0x1e04005800511c6 0x16bc144400d8046)) (q (w 0xfc35a83cb1946 0xd240c285a51b4e 0x2c395800111ae 0xab400288e304f6) (w 0x3447480030a76 0x1b0c3f440258046 0x2d6c27288cf0eb2 0xc4c1f580510b2e)))) (q (q (q (w 0x22c01287dd057e 0x1dd40058005010e 0x14ec156800111b2 0x8c00688e90006) (w 0x343401f89f0807b 0x23040bc85150d6a 0x3d445ad8f4d07d2 0x233c01287dd057e)) (q (w 0xf446a8abb0066 0x9ec156863b13a2 0xc29d907b0eea 0x238c005800d11d2) (w 0x446c8087000a 0x271c18340058046 0x23843628fdd0692 0xbac2a780290eea))) (q (q (w 0x8c12282ad00ae 0x446c800511ca 0x1dd4014400b83d2 0x446c80230a9e) (w 0x235c6b0812f001b 0x2c47489a102a6 0x14472863903d2 0x23642a780290aee)) (q (w 0x8c12282ad0002 0x1bf406c86e08017 0x23642a7802911ca 0x238c12282ad0002) (w 0x8c002800b1026 0x1b1408a860e804b 0x14472907b0692 0x23642a780290aee))))) (q (q (q (q (w 0x8c12282ad0002 0x183c06a80608067 0x233c1aa907b0d8a 0x15dc01988d707b2) (w 0x446c854f0052 0x204c4728245055a 0x23a401180050016 0x51c233400b804a)) (q (w 0xd5446b88cf032a 0x238450286730066 0x15dc00288e5001a 0x446c854f0052) (w 0x23540118245055a 0x351a005c8df0016 0x16bc65590450bba 0x35742c68d790ec6))) (q (q (w 0x23a44d088d70146 0x1e7c3098057006a 0x14ec00088d90c72 0x23943628d23140a) (w 0x23840118781000a 0x26ca006c00b0eea 0xb242f49047212e 0x467c803800d11aa)) (q (w 0x23943ba88e10d8a 0x1954011800b000a 0x236c48788e8801b 0x36005800d0006) (w 0x13d400c84c90c35 0x348c0d68bc30b5e 0x18ec36291fb0c9a 0x23a483d80570002)))) (q (q (q (w 0x2c40983791942 0x3447187a111b6 0x6600288e50046 0x10fc2d784f5064d) (w 0x296c8038d2313e2 0xde431d8d210d8a 0x6446a907b11ca 0x1e8446d800b1026)) (q (w 0x2394011800d11c6 0x2ac1564005800a 0x1601180050017 0x8ea006c69700b1) (w 0x5c24f85a30bfa 0x3f744db8b2922d6 0xd2400683931736 0x236401388db000a))) (q (q (w 0x3600988e90002 0x4a438a8de71181 0x23642ba8027000a 0x429400988e90002) (w 0x235c00688e70fc2 0x2364472801f0a42 0x104471400d8002 0x10c470801d002f)) (q (w 0x23a4395800111b2 0x17741e840198026 0xe4c6fd8a111182 0x1a740d281290baa) (w 0x4c474877d000a 0x6405088d711ce 0x15d401388db001a 0x1b72011c00111b2)))))) (q (q (q (q (q (w 0x3fe424b83931426 0x1bf401d86891c36 0x8c470801d11c6 0x6405088d70532) (w 0x14006872b0d3a 0x237c01388db0aea 0x23a43be800111b2 0x2b9446b400d8026)) (q (w 0x349c01884ad0962 0x3e8c06a880f066e 0x3aec863843b0d56 0x144708ec511c6) (w 0x23a401388db0aea 0x446c85210026 0x7676a88e28033 0x446c80190b12))) (q (q (w 0x6600988e9000a 0x36c071809311ad 0x140218ebb0142 0x9609385a68047) (w 0x444c7668cc105dd 0x238401288e30dfa 0x64472869d0046 0x236c3be800d11aa)) (q (w 0x4c013857511d2 0x237c002800111b2 0x3b8c048850a801b 0x41ec34b89b911ae) (w 0x15dc46e800b000a 0x446c800d0052 0xe4472401991be 0x2c00285770032)))) (q (q (q (w 0x2364006802911ba 0xa8a006c8df0002 0x3334884891d148a 0x20ec41987fb108e) (w 0x6947f4803700d6 0x1a5c00685ef1faa 0x4440774019800a 0x8240078f590396)) (q (w 0x100484580110036 0x1e9c2f780191d82 0x142c2358ceb0da2 0x236429d85731372) (w 0x2114435800d0002 0xdc0d28fe900d6 0x23a400288e10d2e 0x3407b82eb0026))) (q (q (w 0x3409f801311d2 0x4646e801311d2 0x409684dd11ad 0x34473801311d2) (w 0x238c35580768037 0x4400d88d51d8a 0x1400088d911c2 0x4c47488e5001a)) (q (w 0x1dd407b401191ba 0x4c474800d0022 0x46008892511ba 0x1ab400c87670e75) (w 0x841a981a5090a 0x434b800700b6 0x3400285e71ebe 0x66008800b0f22))))) (q (q (q (q (w 0x5a43ae81831e01 0x29443280190296 0x153c3da82b30cfa 0xd4c02d81a51fd2) (w 0x3434b80070042 0x440058001000a 0x13b4822889e8033 0x187c31187a70eb6)) (q (w 0x17a40c18d0d0d6a 0x23a43ee8f4d1182 0x2394175808b0032 0x16c46b8337034a) (w 0x1c0108355119e 0x4002800d0d2e 0xf9200cc0110016 0x23a47a887dd1ae6))) (q (q (w 0x7e476288e315fa 0xcdc46b801911aa 0x1a5c003802100b6 0x4400588e50002) (w 0x3bbc77d4019800a 0x179c3c8868d1a7a 0x23a410780070a5a 0x6483d800311b6)) (q (w 0x400887810016 0x3a003c00d000a 0xabc715806708f2 0x1bec26a81f109be) (w 0x1a9c79589030b4e 0x3400088d90876 0x1c34e80130e56 0x238400b8011800a)))) (q (q (q (w 0x340028007009e 0x3409f801311d2 0x3200bc01311d2 0x6600988e909ba) (w 0x1ee4326872d2309 0xb9c3b287690a86 0x17bc50888a11776 0x1a743be81a5001a)) (q (w 0x1eba00dc005000e 0x215c14880db04fa 0x3f7c1d0801b17f6 0x642f78c171422) (w 0x1dc446d851107fe 0x23a43be800d0002 0x239c003869d0026 0x238400281a5002e))) (q (w 0x295c06f83508033 0x1dd446d863f0b5a 0x1df400888e30dfa 0x1c34e801311d2) (w 0x446e8019000a 0x1b801a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,598069),(1,2089172),(2,434216),(3,917557),(4,69826371133487),(5,1015895),(6,786485),(8,1040457422433869877),(9,2089175),(11,14429429813),(12,15302582325),(13,100611085738013),(14,1035897736974999593),(15,1013416031312281672),(21,1416266118938142421061105284073052987210235910),(22,12953575607),(23,59546533420542504549384244),(34,72846562326919316090921000),(35,100609676443681),(42,14647133675475050209284),(46,69823915659915023140790327),(60,139103321989303),(67,132506789158952),(70,139103321989175),(80,15101075580),(82,1783494176009527342),(86,3837161484503136673800),(102,563017030543646797),(118,671110017394835484),(120,314472437459597811936483852324),(121,138546988720213),(125,218256749289476),(137,968374534258720808),(153,1135037413527691436),(182,1876020),(218,95118829191208),(221,90718635196456),(224,828757449729155124),(245,8781695141206379520040),(290,15100207189),(329,68010047270111171421732997),(339,4686036006805437218917),(343,8855085734207045771305),(351,132504104607784),(355,8855234388183684874281),(372,846777896022474804),(377,34088551759894),(385,15302459497),(392,101717106917416),(394,106115287646248),(408,7932969247590541787283),(417,572025879736918045),(433,81922609283100),(436,106115557072948),(475,139650796011693),(487,1013429777355866313),(562,1744948),(603,4686036001857030864941),(615,563012082607030308),(660,1040437629144195247),(713,8523368657783106977924),(716,38388006922695450907066412),(733,846777894210412596),(736,2576175540341027697636788979294230),(760,7932969250889076342836),(776,132506789404712),(796,128108608430120),(841,37783101295547710209122345),(859,70125999554384591188443332),(861,4503229787092090927158024120754217),(880,4686036006805437251688),(888,62128246136873),(907,55615199843201665932361757),(955,35665599322618872151064580),(962,2576175536109455283082613892792364),(1024,37783101295547712356818964),(1035,3252501),(1046,106115287662644),(1078,4612217497064990793783),(1083,222657145061452),(1084,14647120165776485146642),(1085,217709342736460),(1098,33854018585813373099032620),(1100,38388006963242141405921340),(1101,77378373754336014173110312),(1129,55615199897253658359308340),(1161,37782769240634789804351524),(1226,69827377741879),(1235,8892344059559383851165),(1265,69827377872958),(1272,3320765255823988736044),(1305,33854018585810625662386222),(1307,69823350833184),(1322,69827377856604),(1337,633901471333153050184327233708),(1393,972895730301067411),(1418,4612194982366663966756),(1428,69827377741886),(1455,15436906601),(1488,3837377657284981997573),(1504,4612194980714644938793),(1512,31131979875570177766735876),(1516,86321663098932),(1547,69826908004411),(1552,572025879736918076),(1561,572024230804594735),(1566,3984965149810598518789),(1606,1085498367583903945),(1613,572025876515348512),(1722,454910296508121096),(1725,66497856775238581174181940),(1730,572019281996030017),(1755,3837377684775725768740),(1758,77380144848956865694474416),(1777,8302025743298712903840),(1791,572025878461554743),(1819,2072628),(1833,38386715538020300621275180),(1863,106115288719412),(1930,1040455223679312073),(1950,2656412220204165152772),(1971,38387896309805347112812623),(2001,8892371098751414640836),(2018,37782252628212986168188974),(2024,68726725238869),(2025,8227819878902483312678),(2030,69827377856572),(2033,4685981958661636603942),(2046,563017030879060045),(2091,1787975784867209222),(2103,486444288650321940),(2109,1744996),(2111,117101545463845),(2136,563017030409134125),(2137,1015860),(2139,1819484489450373164),(2151,1783487578738401321),(2156,1783494178157273166),(2177,4685981960860659916841),(2245,4564077012883461696696524970369079),(2253,572025879736918108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2705605 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x3cf45e890cf0159 0xac06d80e320ae 0x305c0048fe303ae 0x236c00d8d850bde) (w 0x1bf415780950eea 0x400c801111c6 0x23a43be872b001a 0x14003869d0026)) (q (w 0x3c2004c8dd002e 0x1df400681a5073e 0x1a7446e801311d2 0x2446a8005000e) (w 0x4402e88e08023 0x23a4006800111b2 0x2446a88dd0026 0x23a400488d5003a))) (q (q (w 0x2600288dd0026 0x2948378c3d00a9 0x1b1458a8693099e 0x1bc400580011782) (w 0x14003869d0012 0x1bc446d907f20f6 0x60048005000e 0x4232400582da)) (q (w 0x260008e36800f 0xbcc17b81cd216d 0x3600081c08017 0xda2008c0011d1d) (w 0x417440138002 0x6600080e4802f 0x20b200dc0010b75 0x4859401d8002)))) (q (q (q (w 0x8e00083628043 0xba012c0010e2d 0x407640278002 0xae0008bd88053) (w 0x35ea017c00111a5 0x42f840318002 0xd600083148067 0x11a01bc0010375)) (q (w 0x418840398002 0xf600081b48077 0x44a01fc0011135 0x3f4c35d40018002) (w 0xcf41a688948083 0x10e44c8b2913c6 0x102023c0fb0eed 0x23446b404183aa))) (q (q (w 0x12e00480f28093 0x3a026c00711b5 0xd401e80370662 0x12c026400f8002) (w 0x14470403791be 0x10c06689f0807b 0x2ca461984cb0bea 0x326c1c98a3713c6)) (q (w 0xf43c8877d2162 0x166201cc0390087 0x170417b80cd059e 0x1e44858804302c2) (w 0x1df401e8dff071a 0xe446a40438042 0x112010c0210086 0x36da01cc521010e))))) (q (q (q (q (w 0x3ec43c8d75002a 0xbd417b80c90cc2 0x1e1443d82cf10da 0x1e4431d80cd096e) (w 0x2ca42fa85fd13c6 0xfa00ac77d073e 0x238a009c013076e 0x29cc46c8611002a)) (q (w 0x1e7c4f186fb0072 0xafc009839f0142 0x1ed401b87e705d6 0x4cc7d14039800a) (w 0x19ec1818b5f1b7a 0x1ed415f80130072 0xdc050879f0fce 0x238a009c00505d6))) (q (q (w 0xdc2ba8c8d0082 0x30cc5d080468073 0x28cc43d8225039a 0x13201fc39f007a) (w 0x1063688a550b6a 0xfc01c801511b1 0x278c2fe85f50df6 0x1df43c8839f132a)) (q (w 0x239400986970082 0x237401b88d70142 0x132009c03d0042 0x7c4d388cf004a) (w 0x28400988d5003a 0xf401b88e511ae 0x1b447fe40138042 0xdc122804c802b)))) (q (q (q (w 0x2372009c013003b 0x1c0c7e2401f8aea 0x3f7446d85a30e0a 0x1040038a550dc2) (w 0x239c47086c50d1e 0x1600280130012 0x264738049006d 0x2446a807911ad)) (q (w 0x26002803711ce 0x164c00d8293079d 0x15d478a843b15c6 0xa9c01e401b806e) (w 0x2400986fd0d0a 0x9600288d68043 0x1adc0f58023004d 0x233c31c8f150876))) (q (q (w 0x8c01788d88047 0x233c003819511b6 0x238c37083430df6 0x3f7419b8035006e) (w 0xf4009868f0d8a 0x860048021004a 0x378c78a918b091d 0x7c46b819511c6)) (q (w 0x144678009006e 0x394c05f800a803f 0x244c61e81a10032 0x205c00f88d91002) (w 0x547e890d910ee 0x23541a1800711b6 0x1e443628f672206 0x466c2cd8c210d3a)))))) (q (q (q (w 0x243be8021007a 0x6c478400b8026 0xa4015802f11f6 0xec46b800f002e) (w 0x1b147ee83370002 0xb1c1f140018026 0x6542948031001a 0xb446788e30066)) (q (w 0x44009872b006e 0x1bf41a1800111ae 0x3f74370859b066e 0xf4362868f14aa) (w 0x2c0098009000a 0x6474801d11ba 0x80070005 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h60 h64 h76 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2705605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R u1 Z3 1),(R u1 Z3 1)⟩,Z996,(R Z1734 u33 33),Z2411⟩,⟨⟨Z284,Z3670,Z284,Z284⟩,Z1182,(R u37 Z1873 37),Z2650⟩,⟨⟨Z512,Z3960,Z512,Z512⟩,Z1375,Z2032,Z2813⟩,⟨⟨(R u15 Z785 15),Z4152,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1553,Z2276,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3449,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,Z1771,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z370,Z3774,Z370,Z370⟩,Z1205,(R u37 Z1914 37),(R u60 Z2667 60)⟩,⟨⟨(R Z643 u5 5),Z4050,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),Z2054,Z2850⟩,⟨Z896,(R u15 Z1573 15),Z2333,Z3166⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z1808,Z2547⟩,⟨⟨(R u1 Z411 1),(R (R Z3895 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,(R u37 Z1961 37),(R Z2699 u124 124)⟩,⟨⟨Z688,Z4075,Z688,Z688⟩,Z1507,Z2126,Z2886⟩,⟨Z926,(R (R Z1627 u28 28) u160 160),Z2354,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1140 21),(R (R Z1844 u44 44) u164 164),Z2613⟩,⟨⟨Z478,(R (R Z3932 u12 12) u76 76),Z478,Z478⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2000 101),Z2791⟩,⟨⟨(R u15 Z731 15),Z4123,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1529,Z2203,(R u57 Z2923 57)⟩,⟨(R Z962 u17 17),Z1649,Z2385,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u148 148),Z1750,Z2420⟩,⟨⟨(R u15 Z305 15),Z3696,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1190,(R u101 Z1889 101),Z2654⟩,⟨⟨(R u15 Z529 15),Z4022,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1390 u89 89) u123 123),Z2042,Z2824⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,Z1558,(R u37 Z2285 37),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z1775,Z2467⟩,⟨⟨(R Z375 u136 136),Z3816,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1215,(R u101 Z1934 101),Z2677⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4056,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u21 Z1462 21),Z2058,(R Z2858 u117 117)⟩,⟨Z900,Z1584,Z2340,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R Z1814 u97 97),Z2560⟩,⟨⟨(R u1 Z421 1),Z3909,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1239 57),(R u37 Z1971 37),Z2766⟩,⟨⟨Z700,Z4104,Z700,Z700⟩,Z1513,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2893⟩,⟨(R Z934 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2362,Z3257⟩⟩,⟨⟨⟨Z177,Z3639,Z177,Z177⟩,(R u21 Z1144 21),Z1849,(R Z2619 u179 179)⟩,⟨⟨Z491,(R (R Z3939 u12 12) u76 76),Z491,Z491⟩,(R Z1335 u89 89),Z2017,Z2795⟩,⟨⟨(R u15 Z736 15),Z4129,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1537,(R Z2218 u105 105),(R u57 Z2927 57)⟩,⟨Z971,Z1656,(R u15 Z2389 15),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3388,Z35,Z35⟩,Z1021,Z1754,(R Z2434 u79 79)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3745,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1195,Z1905,Z2659⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,Z1422,Z2046,(R Z2832 u53 53)⟩,⟨Z817,Z1562,(R Z2299 u173 173),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z87,Z3498,Z87,Z87⟩,(R u85 Z1066 85),(R Z1787 u33 33),Z2483⟩,⟨⟨Z400,Z3824,Z400,Z400⟩,Z1219,(R u101 Z1938 101),Z2685⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,(R u85 Z1481 85),(R u57 Z2074 57),Z2869⟩,⟨(R Z906 u17 17),Z1597,Z2344,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),Z1821,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z443 65),(R (R Z3922 u12 12) u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R Z1983 u167 167),Z2770⟩,⟨⟨Z720,Z4110,Z720,Z720⟩,Z1517,Z2183,Z2907⟩,⟨Z943,Z1636,Z2369,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z186,Z3645,Z186,Z186⟩,(R u85 Z1157 85),Z1859,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z503,Z3949,Z503,Z503⟩,Z1358,Z2023,(R Z2800 u117 117)⟩,⟨⟨(R u15 Z743 15),Z4137,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1541,Z2250,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z982,Z1723,Z2394,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3418,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R Z1761 u97 97),Z2450⟩,⟨⟨Z359,Z3765,Z359,Z359⟩,Z1200,(R u37 Z1910 37),Z2663⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,(R (R Z1444 u76 76) u124 124),Z2050,Z2840⟩,⟨(R (R Z824 u76 76) u79 79),(R u15 Z1569 15),(R (R Z2325 u105 105) u125 125),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),Z1797,Z2487⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,Z1223,Z1957,(R Z2694 u124 124)⟩,⟨⟨Z683,Z4069,Z683,Z683⟩,Z1501,(R Z2086 u33 33),(R (R Z2881 u64 64) u184 184)⟩,⟨Z922,Z1606,Z2348,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z147,Z3602,Z147,Z147⟩,(R u21 Z1130 21),Z1831,Z2604⟩,⟨⟨Z466,(R (R Z3928 u12 12) u76 76),Z466,Z466⟩,Z1293,(R u101 Z1995 101),(R Z2776 u53 53)⟩,⟨⟨(R u15 Z727 15),Z4115,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1521,(R (R Z2193 u44 44) u171 171),Z2911⟩,⟨Z954,Z1642,Z2375,Z3294⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3663,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u85 Z1168 85),Z1867,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z507 u76 76),Z3953,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1365 u28 28) u155 155),Z2028,(R Z2804 u117 117)⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,Z1546,(R (R Z2272 u76 76) u124 124),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z989,Z1727,(R u15 Z2400 15),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,(R Z1735 u33 33),Z2413⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,Z1187,(R u37 Z1875 37),Z2651⟩,⟨⟨(R u15 Z524 15),Z4017,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1384,Z2033,Z2814⟩,⟨⟨(R u15 Z786 15),Z4153,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1554,(R u37 Z2278 37),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3471,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,Z1772,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z371,Z3794,Z371,Z371⟩,Z1206,(R Z1931 u166 166),Z2670⟩,⟨⟨Z651,Z4053,Z651,Z651⟩,(R u21 Z1452 21),Z2055,(R Z2853 u117 117)⟩,⟨Z897,Z1575,Z2335,Z3167⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1102 u150 150),Z1810,Z2548⟩,⟨⟨(R u1 Z414 1),Z3896,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1228,(R u37 Z1962 37),Z2753⟩,⟨⟨Z689,Z4077,Z689,Z689⟩,Z1510,Z2135,Z2888⟩,⟨(R Z930 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2356,Z3245⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3632,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1141 21),Z1845,(R Z2615 u179 179)⟩,⟨⟨Z479,(R (R Z3933 u12 12) u76 76),Z479,Z479⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2009,Z2792⟩,⟨⟨(R u15 Z733 15),Z4124,(R u15 Z733 15),(R u15 Z733 15)⟩,Z1530,Z2205,(R u57 Z2924 57)⟩,⟨Z967,Z1653,(R u15 Z2386 15),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u148 148),Z1751,Z2425⟩,⟨⟨(R u15 Z308 15),Z3697,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1191,(R u101 Z1891 101),(R u60 Z2655 60)⟩,⟨⟨(R u15 Z530 15),Z4026,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1391 u89 89) u123 123),Z2043,(R Z2827 u53 53)⟩,⟨Z793,(R u15 Z1559 15),(R u37 Z2287 37),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1782,Z2474⟩,⟨⟨(R Z376 u136 136),Z3817,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1216,(R u101 Z1935 101),Z2679⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4057,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u21 Z1467 21),Z2060,Z2859⟩,⟨Z901,Z1586,Z2341,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R Z1817 u97 97),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z429 u137 137),Z3910,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1242 57),(R u37 Z1972 37),Z2767⟩,⟨⟨Z701,Z4105,Z701,Z701⟩,Z1514,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2897⟩,⟨Z936,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2365,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z179,Z3641,Z179,Z179⟩,(R u21 Z1145 21),Z1851,Z2630⟩,⟨⟨Z492,Z3943,Z492,Z492⟩,Z1341,Z2019,Z2796⟩,⟨⟨(R u15 Z737 15),Z4132,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1538,(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨Z972,Z1657,Z2390,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3390,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1026,Z1756,Z2435⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3746,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1196,(R u37 Z1906 37),Z2660⟩,⟨⟨Z558,Z4033,Z558,Z558⟩,Z1425,Z2047,Z2837⟩,⟨Z818,(R u15 Z1563 15),(R u101 Z2304 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1788 u33 33),Z2484⟩,⟨⟨Z401,Z3825,Z401,Z401⟩,Z1220,(R u101 Z1939 101),Z2686⟩,⟨⟨Z677,Z4064,Z677,Z677⟩,(R u85 Z1487 85),(R u57 Z2076 57),Z2872⟩,⟨(R Z908 u17 17),(R Z1600 u79 79),Z2345,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),Z1822,(R Z2590 u113 113)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z3923 u12 12) u76 76),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u57 Z1254 57),(R u101 Z1985 101),Z2771⟩,⟨⟨Z721,Z4112,Z721,Z721⟩,Z1518,Z2185,Z2908⟩,⟨Z944,Z1638,Z2370,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3649,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1159 85),Z1864,(R Z2643 u113 113)⟩,⟨⟨Z504,Z3950,Z504,Z504⟩,(R (R Z1362 u28 28) u155 155),Z2024,(R Z2801 u117 117)⟩,⟨⟨(R (R u15 Z745 15) u143 143),Z4139,(R (R u15 Z745 15) u143 143),(R (R u15 Z745 15) u143 143)⟩,Z1542,Z2251,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R Z983 u81 81),Z1724,(R u15 Z2395 15),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3420,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R Z1763 u97 97),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z360,Z3767,Z360,Z360⟩,Z1201,(R u37 Z1911 37),(R u60 Z2664 60)⟩,⟨⟨(R u15 Z621 15),Z4043,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1445 u76 76) u124 124),Z2051,Z2841⟩,⟨(R (R Z825 u76 76) u79 79),(R u15 Z1570 15),Z2329,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),Z1799,(R u57 Z2490 57)⟩,⟨⟨Z405,Z3870,Z405,Z405⟩,Z1224,Z1958,(R Z2695 u124 124)⟩,⟨⟨Z684,Z4070,Z684,Z684⟩,Z1503,Z2117,(R Z2882 u184 184)⟩,⟨Z923,Z1608,Z2349,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z151,Z3604,Z151,Z151⟩,(R u21 Z1131 21),(R (R Z1839 u44 44) u164 164),Z2606⟩,⟨⟨Z469,(R (R Z3929 u12 12) u76 76),Z469,Z469⟩,Z1294,(R u101 Z1996 101),(R Z2777 u53 53)⟩,⟨⟨(R u15 Z728 15),Z4117,(R u15 Z728 15),(R u15 Z728 15)⟩,Z1524,(R (R Z2194 u44 44) u171 171),(R u57 Z2919 57)⟩,⟨Z956,Z1644,Z2380,Z3298⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3665,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u85 Z1169 85),Z1868,Z2647⟩,⟨⟨(R Z508 u76 76),Z3954,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R Z1366 u28 28) u155 155),Z2029,Z2806⟩,⟨⟨(R u15 Z779 15),Z4146,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1547,(R (R Z2273 u76 76) u124 124),(R (R u122 Z2998 122) u124 124)⟩,⟨Z990,Z1728,(R u15 Z2401 15),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1010 u28 28) u148 148),(R Z1737 u33 33),Z2414⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,Z1188,(R u37 Z1879 37),(R u60 Z2652 60)⟩,⟨⟨(R u15 Z525 15),Z4018,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1388 u89 89),Z2034,Z2815⟩,⟨⟨(R u15 Z787 15),Z4163,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u15 Z1556 15),(R u37 Z2281 37),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3475,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z1773,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z372,Z3810,Z372,Z372⟩,Z1213,(R u101 Z1932 101),Z2674⟩,⟨⟨Z654,Z4054,Z654,Z654⟩,(R u21 Z1455 21),Z2056,(R Z2855 u117 117)⟩,⟨Z898,Z1580,Z2336,Z3168⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),Z1811,Z2551⟩,⟨⟨(R u1 Z415 1),Z3906,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1230,(R u37 Z1969 37),Z2764⟩,⟨⟨Z690,Z4078,Z690,Z690⟩,Z1511,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2889⟩,⟨(R Z931 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2358,Z3246⟩⟩,⟨⟨⟨Z173,Z3635,Z173,Z173⟩,(R u21 Z1142 21),Z1847,(R Z2616 u179 179)⟩,⟨⟨(R Z480 u12 12),(R (R Z3936 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2011,Z2793⟩,⟨⟨(R u15 Z734 15),Z4125,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1532,Z2214,(R u57 Z2925 57)⟩,⟨Z969,Z1654,Z2387,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u148 148),Z1752,(R Z2430 u79 79)⟩,⟨⟨(R u15 Z317 15),Z3701,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1193,(R u101 Z1895 101),(R u60 Z2656 60)⟩,⟨⟨(R u15 Z531 15),Z4027,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1393 u89 89) u123 123),Z2044,(R Z2829 u53 53)⟩,⟨Z797,Z1560,(R u37 Z2290 37),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z1784,Z2476⟩,⟨⟨(R Z377 u136 136),Z3820,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1217,(R u101 Z1936 101),Z2680⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4058,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R Z1470 u157 157),(R u57 Z2067 57),Z2862⟩,⟨Z903,Z1588,Z2342,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3551,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),Z1818,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z434 65),Z3911,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),(R u37 Z1973 37),Z2768⟩,⟨⟨Z718,Z4106,Z718,Z718⟩,Z1515,(R Z2165 u105 105),Z2903⟩,⟨Z941,Z1634,Z2366,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z180,Z3642,Z180,Z180⟩,(R Z1154 u151 151),Z1853,Z2639⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,Z1352,Z2020,Z2797⟩,⟨⟨(R u15 Z740 15),Z4133,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1539,(R (R Z2220 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z979,Z1658,(R u15 Z2391 15),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3412,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1029,(R Z1759 u97 97),Z2437⟩,⟨⟨Z353,Z3749,Z353,Z353⟩,Z1197,(R u37 Z1907 37),(R u60 Z2661 60)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4034,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1431,Z2048,Z2838⟩,⟨Z819,(R u15 Z1565 15),(R u101 Z2311 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R Z1791 u33 33),Z2485⟩,⟨⟨Z402,Z3854,Z402,Z402⟩,Z1221,(R u101 Z1940 101),Z2689⟩,⟨⟨Z678,Z4067,Z678,Z678⟩,(R (R Z1496 u89 89) u125 125),(R u57 Z2080 57),Z2875⟩,⟨Z920,(R Z1603 u79 79),Z2346,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,Z1825,Z2594⟩,⟨⟨Z459,(R (R Z3924 u12 12) u76 76),Z459,Z459⟩,(R Z1256 u17 17),(R u101 Z1987 101),Z2773⟩,⟨⟨Z723,Z4113,Z723,Z723⟩,Z1519,(R (R Z2191 u44 44) u171 171),Z2909⟩,⟨Z945,Z1640,Z2371,Z3292⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3651,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1166 85),Z1865,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z505,Z3951,Z505,Z505⟩,(R (R Z1363 u28 28) u155 155),Z2025,(R Z2802 u117 117)⟩,⟨⟨(R (R u15 Z746 15) u143 143),Z4140,(R (R u15 Z746 15) u143 143),(R (R u15 Z746 15) u143 143)⟩,Z1543,Z2254,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R Z985 u81 81),Z1725,(R u15 Z2398 15),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3445,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,Z1765,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z363,Z3769,Z363,Z363⟩,Z1202,(R u37 Z1912 37),(R u60 Z2665 60)⟩,⟨⟨(R u15 Z622 15),Z4048,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1446 u76 76) u124 124),Z2052,Z2842⟩,⟨Z883,Z1571,Z2330,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),Z1800,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z406,Z3871,Z406,Z406⟩,Z1225,(R u37 Z1959 37),(R Z2697 u124 124)⟩,⟨⟨Z685,Z4071,Z685,Z685⟩,Z1504,Z2122,(R (R Z2884 u64 64) u184 184)⟩,⟨Z924,Z1609,Z2351,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z157,Z3609,Z157,Z157⟩,(R u21 Z1132 21),(R (R Z1842 u44 44) u164 164),Z2607⟩,⟨⟨Z476,(R (R Z3930 u12 12) u76 76),Z476,Z476⟩,Z1296,(R u101 Z1997 101),(R Z2778 u53 53)⟩,⟨⟨(R u15 Z729 15),Z4120,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1525,(R (R Z2195 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨(R Z957 u17 17),Z1646,Z2382,Z3299⟩⟩,⟨⟨⟨Z262,Z3666,Z262,Z262⟩,(R u85 Z1170 85),Z1869,Z2648⟩,⟨⟨(R Z509 u76 76),Z3957,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1372,Z2030,Z2811⟩,⟨⟨(R u15 Z780 15),Z4147,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1548,(R (R Z2274 u76 76) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z992,Z1729,(R u15 Z2402 15),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3353,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z1011 u28 28) u148 148),Z1749,Z2416⟩,⟨⟨(R Z297 u69 69),Z3694,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1189,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2653⟩,⟨⟨Z528,Z4019,Z528,Z528⟩,(R (R Z1389 u89 89) u123 123),Z2035,Z2823⟩,⟨⟨Z791,Z4164,Z791,Z791⟩,Z1557,(R u37 Z2284 37),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),Z1774,Z2465⟩,⟨⟨Z373,Z3813,Z373,Z373⟩,Z1214,(R u101 Z1933 101),Z2676⟩,⟨⟨Z663,Z4055,Z663,Z663⟩,(R u21 Z1456 21),Z2057,(R Z2856 u117 117)⟩,⟨Z899,Z1583,Z2339,Z3178⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R Z1813 u97 97),Z2553⟩,⟨⟨(R u1 Z420 1),Z3908,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R u37 Z1970 37),Z2765⟩,⟨⟨Z698,Z4103,Z698,Z698⟩,Z1512,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2891⟩,⟨(R Z932 u81 81),(R (R Z1630 u64 64) u160 160),Z2359,Z3247⟩⟩,⟨⟨⟨Z174,Z3637,Z174,Z174⟩,(R u21 Z1143 21),Z1848,(R Z2618 u179 179)⟩,⟨⟨(R Z481 u12 12),(R (R Z3938 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2016,Z2794⟩,⟨⟨(R u15 Z735 15),Z4126,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1536,(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨Z970,Z1655,Z2388,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3385,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1016,Z1753,(R Z2432 u79 79)⟩,⟨⟨(R Z323 u5 5),Z3742,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1194,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 Z2658 60)⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,Z1421,Z2045,(R Z2830 u53 53)⟩,⟨(R Z803 u12 12),(R u15 Z1561 15),(R u37 Z2296 37),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),Z1785,Z2482⟩,⟨⟨(R Z379 u136 136),Z3823,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1218,(R u101 Z1937 101),Z2683⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4061,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u85 Z1475 85),(R u57 Z2070 57),Z2863⟩,⟨(R Z904 u17 17),Z1592,Z2343,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),Z1819,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z437 65),(R (R Z3918 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1248 57),(R u37 Z1974 37),Z2769⟩,⟨⟨Z719,Z4107,Z719,Z719⟩,Z1516,Z2170,Z2906⟩,⟨Z942,Z1635,Z2368,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,(R u85 Z1156 85),Z1854,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z502,Z3946,Z502,Z502⟩,Z1353,Z2022,Z2799⟩,⟨⟨(R u15 Z741 15),Z4134,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1540,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z980,Z1712,(R u15 Z2392 15),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3415,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1035,(R Z1760 u97 97),Z2439⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,Z1199,(R u37 Z1908 37),(R u60 Z2662 60)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4038,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R (R Z1443 u76 76) u124 124),Z2049,Z2839⟩,⟨Z823,Z1566,(R u101 Z2317 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),Z1796,Z2486⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,Z1222,(R u101 Z1941 101),Z2692⟩,⟨⟨Z681,Z4068,Z681,Z681⟩,Z1500,(R u57 Z2083 57),(R (R Z2880 u64 64) u184 184)⟩,⟨Z921,(R Z1605 u79 79),Z2347,Z3231⟩⟩,⟨⟨⟨Z141,Z3601,Z141,Z141⟩,Z1129,Z1830,Z2600⟩,⟨⟨Z465,(R (R Z3925 u12 12) u76 76),Z465,Z465⟩,Z1288,(R u101 Z1988 101),(R Z2774 u53 53)⟩,⟨⟨(R u15 Z725 15),Z4114,(R u15 Z725 15),(R u15 Z725 15)⟩,Z1520,(R (R Z2192 u44 44) u171 171),Z2910⟩,⟨Z946,Z1641,Z2373,Z3293⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3661,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1167 85),Z1866,(R Z2645 u123 123)⟩,⟨⟨(R Z506 u76 76),Z3952,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1364 u28 28) u155 155),Z2026,(R Z2803 u117 117)⟩,⟨⟨(R (R u15 Z748 15) u143 143),Z4141,(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,Z1545,Z2260,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R Z988 u81 81),Z1726,Z2399,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3447,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1039,Z1770,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z364,Z3773,Z364,Z364⟩,Z1203,(R u37 Z1913 37),Z2666⟩,⟨⟨(R u15 Z634 15),Z4049,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1447,Z2053,Z2849⟩,⟨Z894,(R u15 Z1572 15),Z2332,Z3158⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),Z1801,Z2541⟩,⟨⟨(R u1 Z408 1),Z3872,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,(R u37 Z1960 37),(R Z2698 u124 124)⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,Z1506,Z2124,(R (R Z2885 u64 64) u184 184)⟩,⟨Z925,Z1620,Z2353,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z160,Z3610,Z160,Z160⟩,(R u21 Z1133 21),(R (R Z1843 u44 44) u164 164),Z2610⟩,⟨⟨Z477,(R (R Z3931 u12 12) u76 76),Z477,Z477⟩,Z1305,(R u101 Z1998 101),Z2790⟩,⟨⟨(R u15 Z730 15),Z4122,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1527,Z2201,(R u57 Z2922 57)⟩,⟨(R Z959 u17 17),Z1647,Z2383,Z3300⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3668,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1171 85),Z1870,(R u60 Z2649 60)⟩,⟨⟨(R Z511 u76 76),Z3959,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1373,Z2031,Z2812⟩,⟨⟨(R u15 Z781 15),Z4150,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1551,(R (R Z2275 u76 76) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z995,Z1732,Z2409,Z3327⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
