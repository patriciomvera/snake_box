import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1970120 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455917625396) (lf 286725) (lf 286725)) (lf 1384489) (lf 12175328519692063703106) (lf 2007251)) (node (node (lf 113811198713999) (lf 138552693194836) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 1531274456545656852) (lf 3293443)) (node (lf 6715326495144419672198) (lf 12819325083) (lf 139103322218701) (lf 3375457)) (node (lf 53328528793629) (lf 869299194305052832) (lf 843877) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (lf 828759099802173576) (lf 14832738501) (lf 16443547861)) (node (node (lf 46730922074131) (lf 138553766936676) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 3227941)) (node (lf 119309428007061) (lf 139100906021045) (lf 1843407) (lf 3252619)) (node (lf 106113677910161) (lf 112713432342661) (lf 1941739) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 53331750363153) (lf 2056411)) (node (lf 117108257235077) (lf 1499191) (lf 123709622395033) (lf 3522869)) (node (lf 837756402579759250) (lf 35738356211743) (lf 15101206689) (lf 92368640737296)) (node (lf 55528894341157) (lf 127007486189767) (lf 9298226494919463764140) (lf 13422362659))) (node (node (node (lf 92919001391241) (lf 16913031292) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 5839167571) (lf 2023663)) (node (lf 47832446984211) (lf 106115288719513) (lf 51133398294557) (lf 3195211)) (node (lf 6936696433977169445004) (lf 12819292319) (lf 1099008066820260004) (lf 10201096216)) (node (lf 30239321546759) (lf 110514274869385) (lf 132507191877809) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 1925325) (lf 2023635)) (node (node (lf 7674638256168252850312) (lf 15772336214) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 121510330671253) (lf 3514795)) (node (lf 7896026205551422750854) (lf 9224227824150620029082) (lf 121510330736797) (lf 3514795)) (node (lf 53328528793617) (lf 565315) (lf 843817) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 14832738445) (lf 2023655)) (node (node (lf 46732801155093) (lf 138553901154406) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995749) (lf 14430134471) (lf 3309863)) (node (lf 7969822190145161576596) (lf 139101174472885) (lf 1794207) (lf 3219847)) (node (lf 123705863938201) (lf 125908377247941) (lf 1941613) (lf 117658348077086))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 123709085573265) (lf 8389615709)) (node (lf 117110136348821) (lf 1396149973036613654) (lf 1008925627771322520) (lf 3522871)) (node (lf 981886983952621714) (lf 106115691405495) (lf 106993846205060452603936802) (lf 117657408552976)) (node (lf 125905692598437) (lf 127007083520135) (lf 132507192058031) (lf 15301640227))) (node (node (node (lf 6198790635083801870468) (lf 125357748158536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 14430150867) (lf 1024113)) (node (lf 100615582834835) (lf 101716973658265) (lf 68725718556749) (lf 3375445)) (node (lf 8117414157133615890572) (lf 4362592317) (lf 1099008066820014244) (lf 117657945423896)) (node (lf 100617059377319) (lf 119311039013061) (lf 1085498367919390896) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 1794243) (lf 2056371)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 9002984002601856041108) (lf 3457297)) (node (lf 1261025489527685128) (lf 68723839311925) (lf 9298167940976811344028) (lf 3457381)) (node (lf 53328528777233) (lf 1614019) (lf 827465) (lf 126454307012636))) (node (node (node (lf 4765048839) (lf 125357211287616) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 1712335) (lf 16577781943)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 119311441764553) (lf 3309867)) (node (lf 1269787) (lf 103915996946589) (lf 1008926177661403294) (lf 3416479)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 139104396091597) (lf 131951999451166))) (node (node (node (lf 110510650499207) (lf 15436636262) (lf 110510650499207) (lf 110510650499207)) (lf 4228243495) (lf 132506252353741) (lf 139105067180221)) (node (lf 7822230220957885309074) (lf 9076653869361651925158) (lf 16846135515) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 106115691372703) (lf 6778560549) (lf 138548129792016)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 16040911055) (lf 16912449571))) (node (node (node (lf 42333143965709) (lf 131954818023496) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783057) (lf 14430134419) (lf 925761)) (node (lf 118208171548823) (lf 1531963) (lf 139103322218715) (lf 3490133)) (node (lf 88521357615255) (lf 106115691389105) (lf 13208364209366475784230) (lf 15771828248)) (node (lf 127005875314855) (lf 7969930299079227113608) (lf 1007699) (lf 105565196386356)))) (node (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 6241755205) (lf 9224480056518695862450)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 188022327492678) (lf 3522841)) (node (lf 101715631349911) (lf 106115557187765) (lf 15101288607) (lf 3482023)) (node (lf 106113677910173) (lf 1613893) (lf 925737) (lf 10603487262))) (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 13893165199) (lf 13946297033705294348346)) (node (lf 86321931657349) (lf 9002857885867424759956) (lf 119311441666201) (lf 3391797)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 15101305041) (lf 3342721)) (node (lf 319523) (lf 47833655336967) (lf 139104127590573) (lf 12214255651))) (node (node (node (lf 110510650499205) (lf 1925315) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 132506252353681) (lf 1139548161054572732)) (node (lf 30238650343447) (lf 9076653868811560468630) (lf 14698569883) (lf 3260741)) (node (lf 121508719730843) (lf 12953575583) (lf 134706081079493) (lf 92369177608216)) (node (lf 1026919682362613892) (lf 4899512329) (lf 8855513644349823500462) (lf 11274838056))) (node (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 1531274456545771588) (lf 3162371)) (node (lf 100615985488019) (lf 12819341499) (lf 139103053766813) (lf 3473751)) (node (lf 1318945) (lf 106115557171361) (lf 1071983720075411622) (lf 10469269532)) (node (lf 127005875298439) (lf 972891882211803272) (lf 1666398938913718322) (lf 116560312827956))))) (node (node (node (node (node (lf 548869) (lf 12080472116) (lf 548869) (lf 548869)) (lf 2751782949) (lf 1695949) (lf 2007219)) (node (node (lf 927828394321764486) (lf 123159664394326) (lf 927828394321764486) (lf 927828394321764486)) (lf 132504104607889) (lf 119311307530389) (lf 3326211)) (node (lf 7895918115861830975622) (lf 16845889723) (lf 123709890863261) (lf 3408225)) (node (lf 18144022437905) (lf 869299194036617376) (lf 6913040425) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (lf 828759099802157192) (lf 15906480325) (lf 16443547829)) (node (node (lf 29139004497941) (lf 15435915366) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125460) (lf 14564384967) (lf 3260709)) (node (lf 119307817394313) (lf 139100906021021) (lf 15101190303) (lf 3449251)) (node (lf 123705863954577) (lf 125908377215173) (lf 1958123) (lf 13087522846))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 123709085573321) (lf 2056379)) (node (lf 117110136316053) (lf 1396149973036711974) (lf 1008925627905638600) (lf 3359031)) (node (lf 981871590655615122) (lf 34638576148511) (lf 123709622460577) (lf 105562780467216)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 1957999) (lf 14227767331))) (node (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 6107603027) (lf 16577847487)) (node (lf 47832447049751) (lf 101717107875993) (lf 68725987057749) (lf 3244363)) (node (lf 8117288054694580748428) (lf 12819226783) (lf 1062975421309026468) (lf 13087473688)) (node (lf 56628540153895) (lf 119311039013063) (lf 132507057660081) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 1695939) (lf 2023603)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 9003002018649834406084) (lf 3547567)) (node (lf 1253401) (lf 1548349) (lf 139103053717661) (lf 3539297)) (node (lf 18143888220177) (lf 581699) (lf 6912811049) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 15906480269) (lf 2023639)) (node (node (lf 46732801187861) (lf 16107044971) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447589) (lf 14430036119) (lf 3195179)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 1761487) (lf 3277179)) (node (lf 106113677893777) (lf 117111747289221) (lf 139104396091621) (lf 123155906297886))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 132505178595473) (lf 8389615677)) (node (lf 117110136283269) (lf 105015777091751) (lf 8255152219) (lf 3178813)) (node (lf 1286173) (lf 106115691405471) (lf 15504023779) (lf 123154966773776)) (node (lf 99517145063557) (lf 127008023109831) (lf 16175194319) (lf 15435874339))) (node (node (node (lf 7379382255801213173892) (lf 126457259802696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416572945) (lf 14698586323) (lf 1024097)) (node (lf 118207768879251) (lf 106115288604825) (lf 51132995575837) (lf 3391829)) (node (lf 1302559) (lf 11806208975238779502624) (lf 1892455) (lf 123155503644696)) (node (lf 96218610196615) (lf 114912455598217) (lf 1085498367919390896) (lf 15771959336)))) (node (node (node (node (lf 106662426886276) (lf 116560447045686) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222821) (lf 1925339) (lf 1859795)) (node (node (lf 10403111059) (lf 15772418144) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 9003002017000365523092) (lf 3375385)) (node (lf 1261025489527668744) (lf 33538661785629) (lf 9298167940976811278492) (lf 3359079)) (node (lf 35736342700049) (lf 1630403) (lf 827433) (lf 15771861020))) (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 1925307) (lf 16040730831) (lf 16577650871)) (node (lf 99516339626131) (lf 134702322458773) (lf 119311441764505) (lf 3326251)) (node (lf 32437673631771) (lf 139100905971885) (lf 1843297) (lf 3441021)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 139104396091565) (lf 138549069316126))) (node (node (node (lf 92919001325703) (lf 876611) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 123709085556881) (lf 139104127525053)) (node (lf 7822230220957683957892) (lf 9076653869361651925142) (lf 14832853147) (lf 3408193)) (node (lf 88521223397525) (lf 12953575607) (lf 13134568224772871192612) (lf 85772107743256)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 16040911023) (lf 98967321215016))) (node (node (node (lf 24740957888517) (lf 138551887888456) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607919) (lf 14698569875) (lf 794689)) (node (lf 100615582834823) (lf 4228358203) (lf 123709890977949) (lf 3539285)) (node (lf 10805829783) (lf 106115691389089) (lf 131407143297191) (lf 131951596797976)) (node (lf 127004935774343) (lf 936859236700815496) (lf 1007667) (lf 12080144436)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 828759099802173604) (lf 14027432133) (lf 16980549861)) (node (node (lf 14161240211) (lf 15301697636) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 188022327492630) (lf 3490077)) (node (lf 119307817394327) (lf 106115557187741) (lf 15101255887) (lf 3359091)) (node (lf 123705863954589) (lf 97926681079912863791333380) (lf 598057) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 13422362691) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 1958095) (lf 2072827)) (node (lf 99516339658901) (lf 9002839869819446395028) (lf 123709622493385) (lf 3424565)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 15101304993) (lf 85771570872336)) (node (lf 417827) (lf 56630687948871) (lf 130307497500845) (lf 12885426211))) (node (node (node (lf 92919001325701) (lf 16107044931) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 8265082710607389065360) (lf 1139548160517701820)) (node (lf 47830836387863) (lf 106115288719541) (lf 16846119067) (lf 3342661)) (node (lf 103914654638229) (lf 12819325111) (lf 130307497435301) (lf 98966247473176)) (node (lf 1026919682631049348) (lf 12101424440460528091144) (lf 1974385) (lf 13087604776))) (node (node (node (lf 918828892453707908) (lf 126458065109076) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607917) (lf 1531274456545771540) (lf 3187075)) (node (lf 118209782145171) (lf 12685107379) (lf 123709890928845) (lf 3490135)) (node (lf 18144022470681) (lf 106115557105825) (lf 1108012517094375590) (lf 92369446043676)) (node (lf 819750800968704134) (lf 745549) (lf 2023669) (lf 117659824472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782921) (lf 1679555) (lf 2056439)) (node (node (lf 82209907429036952849055752) (lf 125358687682646) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7084346957107568115856) (lf 117112149942421) (lf 3350935)) (node (lf 7896026205551489900690) (lf 12550824091) (lf 139103322218653) (lf 3473761)) (node (lf 35736342749209) (lf 869298094524989600) (lf 925799) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 483363) (lf 13758931085) (lf 16443416757)) (node (node (lf 46731190542357) (lf 15772467302) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 16577667287) (lf 3326245)) (node (lf 6789122479188201341064) (lf 106115557138605) (lf 1843359) (lf 3162491)) (node (lf 123708011454623) (lf 117111478853765) (lf 1925347) (lf 109961766567966))) (node (node (node (lf 22541666164743) (lf 14362894422) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 132505178595529) (lf 16846119099)) (node (lf 99516339626117) (lf 1396149973036711958) (lf 1008925627905638552) (lf 3408183)) (node (lf 981886983952629915) (lf 34638307647519) (lf 1013430876934635680) (lf 9664225296)) (node (lf 99517413531813) (lf 127008023060679) (lf 16175194343) (lf 14362001443))) (node (node (node (lf 110512261177481) (lf 117661166649416) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 5704933395) (lf 1958079)) (node (lf 47832446984199) (lf 106115288703145) (lf 53332555767837) (lf 3293515)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 1099004218327990436) (lf 109961363914776)) (node (lf 56628540137479) (lf 114912455614601) (lf 132507124990160) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 1794255) (lf 2056419)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 8117540287063797563540) (lf 3383707)) (node (lf 1261025489527685140) (lf 33539064504349) (lf 139103053652125) (lf 3342691)) (node (lf 35736342732825) (lf 680003) (lf 925797) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 8707854109071898083468) (lf 2023607)) (node (node (lf 86321931657363) (lf 16108052592) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 9076770979996205891734) (lf 3244331)) (node (lf 7969822190145161576584) (lf 139101174472877) (lf 1761439) (lf 3342715)) (node (lf 123708011454621) (lf 125907840311429) (lf 132507057823949) (lf 125354929586206))) (node (node (node (lf 40134926082057) (lf 15302418532) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 123709085556937) (lf 8389369917)) (node (lf 6641530511650192507012) (lf 105015642742935) (lf 1810651) (lf 3277119)) (node (lf 51129237069845) (lf 12953575611) (lf 1053968771944571074) (lf 126453501706256)) (node (lf 125906229469349) (lf 127008023044231) (lf 16175194287) (lf 1925155))) (node (node (node (lf 7379454313395251101828) (lf 13422649416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783081) (lf 14295916691) (lf 1024065)) (node (lf 87421443301511) (lf 864792845495992472) (lf 68725718556701) (lf 3424597)) (node (lf 10551681742394114621454) (lf 106115691421873) (lf 6913024071) (lf 125354526933016)) (node (lf 127005338443943) (lf 119311039013001) (lf 132507124760752) (lf 131952670539816)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 9003002018649834291348) (lf 3408153)) (node (lf 119307280507029) (lf 68723570810909) (lf 15101288663) (lf 3457383)) (node (lf 53328528744465) (lf 1728707) (lf 6778593321) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 15772155968) (lf 10134560903) (lf 10134560903)) (lf 128655344124076) (lf 1695943) (lf 2056315)) (node (lf 117108525670547) (lf 6936804533563976614036) (lf 123709622509769) (lf 3359023)) (node (lf 50029859676187) (lf 139100905971869) (lf 1585320401323032608) (lf 3383707)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 132507057627309) (lf 11274616867))) (node (node (node (lf 110511187370119) (lf 1925187) (lf 110511187370119) (lf 110511187370119)) (lf 4228243471) (lf 132506252353737) (lf 1139548161054703836)) (node (lf 7822230220957885309060) (lf 9076626847213796245654) (lf 1794259) (lf 3547567)) (node (lf 103914386186389) (lf 106115691307167) (lf 130307497681093) (lf 86871619387416)) (node (lf 810742502202318980) (lf 1646665) (lf 131407143362735) (lf 100066832859176))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 8043744303020015894674) (lf 7584096321)) (node (lf 118207768879239) (lf 8254890043) (lf 139103053766869) (lf 3359063)) (node (lf 10671579287) (lf 106115691323553) (lf 1108016365720846534) (lf 138548666662936)) (node (lf 127005875364007) (lf 972888033719779464) (lf 811091) (lf 13087703092)))) (node (node (node (node (lf 10000343173) (lf 12214689846) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 14832771277) (lf 16980549845)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 1540278906820018198) (lf 3522845)) (node (lf 88520954912905) (lf 139101174472891) (lf 1843415) (lf 3391859)) (node (lf 106113677910169) (lf 117111747322053) (lf 876643) (lf 100066161770526))) (node (node (node (lf 11208417415) (lf 13423370312) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 1695887) (lf 16980599003)) (node (lf 117108525703317) (lf 9002857884217955877012) (lf 123709622493337) (lf 3473717)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 15101272273) (lf 86871082516496)) (node (lf 811043) (lf 56630687883271) (lf 8855504637150434525356) (lf 548899))) (node (node (node (lf 110511187370117) (lf 16107724912) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 8855446076609906966672) (lf 1139544861982818492)) (node (lf 47830433718279) (lf 101717107974313) (lf 1810525) (lf 3375433)) (node (lf 121506840682645) (lf 12819325087) (lf 134705543946405) (lf 100065759117336)) (node (lf 1368103) (lf 114912455614661) (lf 132507192107217) (lf 109962437656616))) (node (node (node (lf 43432789811215) (lf 15772319828) (lf 43432789811215) (lf 43432789811215)) (lf 106114751733905) (lf 1531270608053633044) (lf 3227907)) (node (lf 100615985488007) (lf 12685107355) (lf 139103322218709) (lf 3539287)) (node (lf 18144022470673) (lf 869299194305118384) (lf 1108016365720617126) (lf 98966515908636)) (node (lf 1035923583082487942) (lf 745551) (lf 2056437) (lf 123157382692916))))) (node (node (node (node (node (lf 1106053) (lf 131953475846196) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 1794253) (lf 2023651)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 134705007239381) (lf 3416479)) (node (lf 7896026205551489900678) (lf 16845856923) (lf 139103053717709) (lf 3490145)) (node (lf 53328528793625) (lf 1597507) (lf 843849) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 15906611405) (lf 1135041811574325428)) (node (node (lf 46730922074117) (lf 131956831289446) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 14564384919) (lf 3211559)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 1794263) (lf 3187075)) (node (lf 106113677893785) (lf 125907571875973) (lf 2056427) (lf 116558836432926))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 132506252353743) (lf 2072701)) (node (lf 117108525670533) (lf 1396146124410372118) (lf 1008925627905540248) (lf 3506487)) (node (lf 981886983818403986) (lf 11732417495893935505438) (lf 1859683) (lf 109960827043856)) (node (lf 95119098552453) (lf 118210990497927) (lf 132507192058063) (lf 15033172003))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 5839151123) (lf 137455464202430)) (node (lf 87421443301523) (lf 106115288703129) (lf 68725987057693) (lf 3342667)) (node (lf 8117414155484147122316) (lf 1581121) (lf 9003074083391570215076) (lf 116558433779736)) (node (lf 88859811084653856798556166) (lf 119310502125705) (lf 132507124990128) (lf 126455112319016)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 1925327) (lf 2056403)) (node (node (lf 12013707411) (lf 125359358771296) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 9003002018649834406036) (lf 3326217)) (node (lf 1261021641035644936) (lf 35738221977629) (lf 8265136760400524181660) (lf 3391845)) (node (lf 53328528777241) (lf 811075) (lf 7584129065) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 14027448519) (lf 16577781975)) (node (node (lf 99516071190675) (lf 16913358972) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 123709622509781) (lf 3260715)) (node (lf 7969822190145161560200) (lf 139101174472861) (lf 1695903) (lf 3391869)) (node (lf 106113677861009) (lf 125908377182341) (lf 132507057823917) (lf 126454441230366))) (node (node (node (lf 79791760605864921497911300) (lf 15435874371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 132505178579145) (lf 14020088513050138345532)) (node (lf 7822122132367603810436) (lf 7010591510958326464662) (lf 14832853203) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 106115691372719) (lf 1876069) (lf 131951059927056)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 132507191861423) (lf 16107044899))) (node (node (node (lf 24740957921293) (lf 15772221512) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849705) (lf 14698602707) (lf 925793)) (node (lf 100615985504407) (lf 833265998702641304) (lf 123709890978005) (lf 3473749)) (node (lf 10551816850933027127318) (lf 106115691421857) (lf 6912794663) (lf 126454038577176)) (node (lf 100616656707719) (lf 972891882211819716) (lf 132506990543024) (lf 138549740404776)))) (node (node (node (node (lf 4630618117) (lf 123157516910646) (lf 4630618117) (lf 4630618117)) (lf 101716168319113) (lf 1679437) (lf 1728691)) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 1761367) (lf 3490073)) (node (lf 88520954929289) (lf 95509714830349899919622172) (lf 1843419) (lf 3285391)) (node (lf 53330676293657) (lf 1859779) (lf 925769) (lf 138548935098396))) (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 16040714439) (lf 8389615707)) (node (lf 117110136283283) (lf 9002857885867424759972) (lf 123709622509721) (lf 3375413)) (node (lf 87421711769747) (lf 139100905906333) (lf 15101305049) (lf 3211649)) (node (lf 303139) (lf 1630279) (lf 139104127590605) (lf 12080021539))) (node (node (node (lf 110512261111943) (lf 1597547) (lf 110512261111943) (lf 110512261111943)) (lf 91277957943850287122137102) (lf 132505178546321) (lf 1139548161054703804)) (node (lf 1237015) (lf 9076653869361651826838) (lf 1794203) (lf 3178821)) (node (lf 121506572230805) (lf 12953575599) (lf 130307497681061) (lf 10200834072)) (node (lf 1026915284316102788) (lf 4899528713) (lf 16040714415) (lf 105564391079976))) (node (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833321) (lf 1744981) (lf 1729450434148171840)) (node (lf 118209782161559) (lf 8254906427) (lf 121510733455517) (lf 3408215)) (node (lf 12819095707) (lf 106115557171377) (lf 1108016365720846502) (lf 86871887822876)) (node (lf 127005338427527) (lf 972891882211819656) (lf 679987) (lf 109963242962996)))) (node (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 828755251310133384) (lf 15906513101) (lf 16980549813)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 188022327394326) (lf 3522847)) (node (lf 101715631349909) (lf 103916399665309) (lf 15101255839) (lf 3506547)) (node (lf 123705863954585) (lf 125907840344261) (lf 1007723) (lf 105563719991326))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 1712209) (lf 16980598971)) (node (lf 99516071190661) (lf 9002857885867424645268) (lf 119311307448473) (lf 3506485)) (node (lf 102815008776339) (lf 1564735) (lf 15101272225) (lf 9663963152)) (node (lf 1351717) (lf 118211393167559) (lf 9298240007368015970476) (lf 1597475))) (node (node (node (lf 110512261111941) (lf 16912449603) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 1728595) (lf 16846282943)) (node (lf 47832447000599) (lf 106115288719529) (lf 68725718605909) (lf 3457353)) (node (lf 121508719730837) (lf 12819292335) (lf 1099008066820260036) (lf 105563317338136)) (node (lf 30239724216359) (lf 119310502125765) (lf 132507192107185) (lf 116559507521576))) (node (node (node (lf 87420906365063) (lf 131955623329876) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607913) (lf 12544200348022960848916) (lf 3252619)) (node (lf 118209782145159) (lf 16845873339) (lf 123709890928797) (lf 3318163)) (node (lf 35736342749213) (lf 869299194305118368) (lf 9076870067985174806694) (lf 100066027552796)) (node (lf 1035927981531652230) (lf 745539) (lf 2007267) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126231cc59f0c71 0x161441048b38776 0x182c16b48b59036 0x180c15f42cf859e) (w 0xa4c16942b5856a 0x3140e582b485af 0x22e6230849a916f 0x22ee121824502c1)) (q (w 0x22f61a683570469 0x127a387c7310e1d 0x444349868d0dea 0x19742fe865a917f) (w 0xa3405482a28cb7 0xc9c17382b88cbb 0x230e39a86f49183 0x1a4c462c7350d85))) (q (q (w 0xa3408682c5118f 0x1cba465c0a91193 0x17fc2b4472f8e62 0x18542bb45638ac6) (w 0x37c08645698c16 0x16ac01483b2919b 0x18f432a848b091e 0x522467c46b0c3a)) (q (w 0x23460b1816905fa 0x126c469c8c30d25 0x235e2fb849a91ab 0x123624a86010919) (w 0x187432a860f091d 0x236614682c4892b 0x18ec32a48db81c6 0x38c24e48dd8c3a)))) (q (q (q (w 0x32c1d2849091bf 0x238e06d849e91c3 0x201c40485ab0ffd 0x22042d5887891cb) (w 0x181432a48e790fe 0x23ae0cf812c91d3 0x23b617482e70fad 0xd2e1a583550469)) (q (w 0x123a1aac63b0cb1 0x1cd437448ef8186 0x1cc436946f58dea 0x1f942d588dc8da7) (w 0x23c63ef87ed0fde 0xca4479c61f06a9 0x23de37a847c91eb 0x23ee23088f98932))) (q (q (w 0x1c6e346871b0bf1 0x23f643384bf10ed 0x23f426084bd10c5 0x1aee39186ba91fb) (w 0x23fe43384b91105 0x23fc25b84c110c9 0x240646286b691ff 0x18ec1a985c50ccd)) (q (w 0xd8416749038c62 0x18b41b082d2920b 0x242639886ea920f 0x20aa485c5ab0abd) (w 0x202a486c829097e 0x1f52487c7d705c6 0x243e48782e105d6 0x1d743ac82df0ebd))))) (q (q (q (q (w 0x1b0c161475d921e 0x244634686b6921f 0x1ae2383c7090e0d 0x243a369c36b0da6) (w 0x202a487c2a51222 0xf142564911920e 0x1bb639186ec9227 0x23b43ac82e50ebd)) (q (w 0x24561ce848a8e47 0x23ba48bc63b0cad 0x160444748ef8c4a 0x246e46286d09233) (w 0x8d248ec60b0571 0xbac3bd491f84ea 0x94c16149218f02 0xe74246425384aa))) (q (q (w 0x248e13f838484ab 0x1e32492c4550a89 0xa92493c7870982 0x16ac32d4929851a) (w 0x180c30886569257 0x1a26344869a925b 0x23b43f882eb0fa5 0x23b60e682b68d37)) (q (w 0x24be40380c310fd 0x100435886ff0dc9 0x173411a46b1844e 0x179c18e832d0b46) (w 0x7bc16a46e58cae 0x24ce14b82b89263 0x9fc1be4935816e 0x24e61e38012926f)))) (q (q (q (w 0x16ac49dc5cd0bcd 0x24fe30e8658927b 0x187c4a0c3290cb1 0x6741ac83829287) (w 0x89c34286b2928b 0x251e05e81268d67 0x123a4a4c6010959 0xa34487494b88d2)) (q (w 0x253631682d2921f 0x7144a7c8bd06f9 0x187c32c49518652 0x18fc11a4953866a) (w 0x255e30e848e92ab 0x106c1fb49598a16 0x8ec11a495b87ea 0x257e39886b892bb))) (q (q (w 0x258628685b10cb5 0x258e37887090d7d 0x259e23e8965854a 0x25a63b9858d0ed9) (w 0x25ae285863b12a5 0xb3a4b6c29b0025 0xd6c11a496f83d2 0x1bc638486f092e3)) (q (w 0x20b249cc3931271 0x88a4b9c8830362 0x25de0e6897584fe 0x25e60d481a7105d) (w 0x1c4a4bdc2410469 0x185c16a47138e6a 0x16ac2f3497d8c12 0x26062fb847c92ff)))))) (q (q (q (q (q (w 0x260e30e84fd06a9 0x254a4c2c1f30441 0x108c2f249878a0a 0xf244b682d49313) (w 0x10524b6c1f10c62 0x151421a84cd0842 0x263613b82229317 0x263e13a81c50445)) (q (w 0x17ba4c8c27f0705 0x4ba4c9c5b304ee 0x4a4cac1a70176 0x91c2f347a38f46) (w 0x9fc11049978446 0x69c19783849333 0x1aee35d87329337 0x4ba4cec50904a9))) (q (q (w 0x1a2c37e499f8172 0x1592250c6c90942 0x191430c49a18746 0x26962fb82a29347) (w 0x19f24d3c0e30ea9 0x91c2df49a98e42 0x88a4d5c55f0aca 0x16fc12089ad848e)) (q (w 0xc841998234935f 0x144d486e29363 0xa3415046e38802 0x26ce2db855e9353) (w 0xb0a4dac5b70ac1 0xcdc11a49b7851a 0x7342b049b98646 0x1a0e34286829377)))) (q (q (q (w 0x1862342c2970139 0x1c2437d49bd8532 0x24ca4dfc6c70df7 0xa6411a49338166) (w 0x1394055847a9383 0x27161a4837e9387 0x12624e3c30b0701 0x16d420a49c988c2)) (q (w 0xe4c2f685e7085e 0x17b412085e49397 0x273e2f285c1139b 0x274612c820d03f5) (w 0xb1a4e9c6430469 0xa3424f89bf937e 0x36c45f49d581be 0x276604f816693af))) (q (q (w 0x1df234cc68b0d31 0x1bb439949db814a 0x19fc33e80048ddb 0x97c12c837c8cfb) (w 0x17b420f85c08cff 0x12408847338bce 0x268e23789a293bb 0x277e0fa89c105a5)) (q (w 0x18624f0c293056d 0x1a2c36443038606 0x278e0f682348d93 0x1b024f2c0a91251) (w 0x1ab4113468b8d16 0x1b060bc81128d5b 0x8d24f3c3190469 0x1e0418fc331063e))))) (q (q (q (q (w 0x1cc434a4331906a 0x90c15c46b98d72 0x27ae05482a493d3 0x276a36fc7190dbd) (w 0x16e42b049db8152 0x27be484869493db 0x27ce08989f188fa 0x19e633d86790009)) (q (w 0x19ee34386eb08f5 0x1ada343c4e508f5 0x234c24e46eb9186 0x118406f89f5919a) (w 0x26fe4df849c93ef 0x199a4fcc0df051a 0x169c4e949fb86a6 0x11ec4f7810c93a7))) (q (q (w 0x6dc0dd89ea93fb 0x27fe1cc847893d7 0xc224ebc18713ad 0xd041644a018532) (w 0x281631d86669407 0x1592503c0db0f39 0x1b0c1634a09875e 0xebc246468d8d1a)) (q (w 0x202c0f887d68d87 0x2836033812e9417 0xa8a4f3c32513cd 0x11a42484a0f9202) (w 0x17b420f85e69423 0xdfc13889e69427 0x16e445e4a158706 0x18ec194865706fe)))) (q (q (q (w 0xe1413c88bc942f 0x8ec15b4a1986fe 0x286e12086570c22 0x1ac250ec4ed08f5) (w 0x15ea099c133026a 0x1c08141358a96 0x174c11a46b18012 0x97411e8288943f)) (q (w 0x12b2510c38306fe 0x288e31980fb08e2 0x28961c2823b0569 0x289e45c86f508f5) (w 0x28a619488af13cd 0x28ae18d832b0469 0x5840b484f30291 0x8fe0d68385047e))) (q (q (w 0x35c06d89110f3d 0xa540eb82b69223 0x6b41c24a2d8456 0xfc02082d4945f) (w 0x28ce2a585769463 0x4b251ac25f03f9 0x28c451a4a37806e 0x3dc25682d505a6)) (q (w 0x28d637a849c9463 0x2fc097801f0575 0x28ee13983829473 0xe0c1c2834f1455) (w 0x28fe2268544947b 0x1bb43274a418a02 0xe1413d834a8ddb 0x1c6438a4a4386fe))))))) (q (q (q (q (q (q (w 0x114428185448e2b 0x96407981fc948b 0x267a523c2d105a6 0x1c64388499f80ba) (w 0x4b400e81288e23 0x292e12c83829493 0x8d2526c2410709 0xe141a4834f04f6)) (q (w 0xedc2bd4a4f86fe 0x7d41684a5183ba 0x13f428280ce94a7 0x2956003800d0cb2) (w 0xc2252bc3490469 0xd4c1684a598272 0x7c15a4a5b8c5a 0x19a43b94a5d803a))) (q (q (w 0x166c2c4886a94bf 0x298e2d5865694c3 0x2572532c657115d 0xa541c2895d84b6) (w 0x15ea15fc2b9057e 0x30c2484a678072 0x29ae010856494d3 0x29b62ff8615056d)) (q (w 0x1512537c6290af5 0x185415d4a71884e 0x11a45344a738bfe 0x9743334a758c4a) (w 0x29e645e838314ef 0x1253dc4550bd9 0x1bc09946838d06 0x1be0be814f02a2)))) (q (q (q (w 0x9cc1c182650bd5 0x29f613989e68267 0x292e1a78a4b05a1 0x29fe2fe85fb13f5) (w 0x1664540c593113d 0xe0c1a789e69507 0x38c3d84a85870a 0xd7c4b84a879042)) (q (w 0x188c0e982ba92e3 0x2a2e13182d09513 0xa4c16b825f05a9 0x2a3e22385ec951b) (w 0xb5a529c63114a5 0xf241fb4a918c62 0x27a64f482ba9527 0x2a5600480070211))) (q (q (w 0xb5a17fc2ff0c31 0xb5a54bc62d12e2 0x199a54cc3530c5a 0xe8c0eb4a9b93a6) (w 0x2a7e15d8491153b 0x412550c45507ed 0xe0a082c107001a 0x2a8e0d281078696)) (q (w 0x2a960068007019d 0x123a553c4611439 0x19a44034aa989fa 0xcb418e82349557) (w 0x2abe0558a1c955b 0x2ac6114822f0679 0x2ace556825d1409 0x15d255ac6110ccd))))) (q (q (q (q (w 0x11845134ab78a96 0x2ae60108490944f 0x2a8234fc6d50d3d 0x19c44584abb8792) (w 0x16644384abd8cda 0x38c4114abf8b36 0x29f45274ac18f66 0x9ec1c24a7d950a)) (q (w 0x168432b4a85864a 0xdfc15c82bf0c22 0x38c40d42bf8652 0x28744584ac38f5e) (w 0xa5c0844ac58f2a 0xe4c1e94ac78526 0x17662d185d887a7 0x15321e8c39307a1))) (q (q (w 0xe4c1e7454d872e 0x11d61ca8474879f 0xec21dac3910769 0xe441d943b18722) (w 0x16f62d085bc8767 0x17022dfc5a10b7d 0xb6c54c45c18b42 0x29d62598a749533)) (q (w 0x79a460c0bb1181 0xe241cd41e78372 0x15262ce85488737 0x26520e1c1b70385) (w 0x15c4c2499585ce 0x263e172898e930b 0x26824dac61b1369 0x186c4f649a18c42)))) (q (q (q (w 0x28263108a0893db 0x280a534c62514d1 0xccc50d4a0381c6 0x265e13b89969437) (w 0x277a4c5c3911315 0x8b44e549df8c62 0x26be2d089ae9397 0x233a488c0df1221)) (q (w 0xe4c4b648cf8822 0x8fe115823e92db 0x1250bc61b142d 0x1aac11340058d02) (w 0x89e35782268d03 0x100212bc6b504ad 0x1b9c20046ab8dc2 0x152638685488803))) (q (q (w 0x17e2357c71d0bf1 0x1cac31c45f98e3e 0x1b8639686388d6b 0x95a31cc7250c71) (w 0x1cc435742578e6a 0x1a4638c86908d5f 0x1a7234bc7090d2d 0x1c9c31c469d8daa)) (q (w 0x1a0639486808c73 0x1a82355c7290d55 0x1c5c35146a18e42 0x1b5638b86d88d47) (w 0x12113c717044d 0x1b3c35240058dfe 0x1a3e367868e8d4b 0x4a367c8590025)))))) (q (q (q (q (q (w 0xe54009440b8816 0xe461c88012872b 0x4a36cc7bf0025 0xe1c00946e790ae) (w 0xe4e1c98012870f 0x4a1cbc3970025 0x10440094405880a 0x1bfe3ed80128823)) (q (w 0x4a384c84d0025 0x2104009470d907a 0x1c6641380128e2f 0x4a38ec8610025) (w 0x2114009471f90ba 0x1c9640780128e43 0x4a393c8510025 0x212400947298ec6))) (q (q (w 0x1cb63fa80128e57 0x1052009c7850025 0x2c20a40118022 0x3e00784148017) (w 0x286a20ac1bd0a91 0x277c16745498c3e 0x1cd620388ce8e63 0x25423b1c36d1565)) (q (w 0xcac11f478585ca 0x1efe3198a30847f 0x1f6e007800b0729 0x1fd607980e90e31) (w 0xd0446d891b06d5 0x16c429087da901f 0x1254236846b0b42 0x1f6e30e84fd091e)))) (q (q (q (w 0xe52413c0551575 0x123c246846d074a 0x21a241ec61d09fa 0xfe2420c59b0b26) (w 0x212622a88458746 0xaec4f4801f03ad 0x11541d383f8909b 0x3cc074839090a3)) (q (w 0x2166318857a90af 0x9dc19c485d83e2 0x196c32a85ef0c7e 0xcea430c61b0b56) (w 0xaec2b082950b5e 0x7343118a73056a 0x16b422885e4919f 0x145c290800e9237))) (q (q (w 0x277e124865892a3 0x108c3078a1b8b7a 0x125430e848f091a 0xa5c15d4a3189fa) (w 0x25c44a64ab3839a 0x2b2e2e285e69593 0xa4c566c1cb0575 0x16343ff4acf8c3e)) (q (w 0x16344104ad1900e 0x165c4344ad39032 0x16444314ad58b1a 0x16344584ad790f2) (w 0x163443f4ad99142 0x16344534adb90f2 0x286c32a4add8b02 0x23bc23683909437))))) (q (q (q (q (w 0x108c50d4adf891a 0x187446e863b0916 0x16443ff4ae189fa 0x16444394ae38fee) (w 0xd6c4ae4ae59142 0x15a4110821f05a2 0x2b9e0f8862d0b8a 0x236a407c30f101d)) (q (w 0x283e1a0828d141e 0x15dc2d781ed13a5 0x18a42e28acb0cce 0x7c42bb4ae98a96) (w 0x18b42a585c515d7 0x2bbe1ab838295db 0x295a3b1caad0ec6 0xe141bf827104f2))) (q (q (w 0x295e1a7838284f3 0x2bc613c8aad04e2 0xada3b1c76306fd 0x28b414a8af3804e) (w 0x152412d8235145b 0x2bd615f838506fe 0x1b8e23284630dc5 0x44c57bc9ef0901)) (q (w 0x109c12385bc95f3 0x195c32c82b715f7 0xa8a57ec6050c16 0x26064af89091302) (w 0x196c32c824112a9 0xca430f8af492ab 0x9c12381d695eb 0x196430882b70572)))) (q (q (q (w 0x28b415c4aff8cb6 0x183c2564a2d852a 0x296614a8a589603 0x1e72581c4270a1d) (w 0x2782582c35306b2 0x17dc1624b0785b6 0x2424462847b1613 0x36408686950d26)) (q (w 0x2c3631f86589617 0x44203dc42500f5 0x32c1c3442581b2 0xf0c1f84b0f816e) (w 0x2c4e21386589623 0x1c6258ac5071229 0x2c5e005800f0022 0xe0258cc1e1058d))) (q (q (w 0x3641624b1b86b2 0xd1c11386cc963b 0xcfc1c0422785e6 0x1b36258848e868f) (w 0x144a470c62511c1 0xe2423c4b1f899a 0x16cc48b4b21871a 0x22f2592c8bd1647)) (q (w 0x66458d4b278b66 0xa4c16d82b88333 0x168c13189b09653 0x2cb60d08b1a9657) (w 0x2cbe19483270f2d 0x2cc630f83291651 0x17b2599c52d0f65 0xca448b4b358b8a)))))))) (q (q (q (q (q (q (q (w 0x2c9c5024b378c3e 0x187c19489e0964f 0xd4c1be4b3985b6 0x1b3623486cc9677) (w 0x187c15e86110cb1 0x2cfe3128880967b 0x17145a0c3c50ae9 0x2d1601583909687)) (q (w 0x2c008800f0e11 0x281421d8527168f 0x245c2d885b3117a 0x228430f83290c56) (w 0x244a5a4c89d0cd6 0x2cfa5a5c4690962 0x32c38e4b3f8c3e 0x18ac2e2857c969b))) (q (q (w 0x2d461398234969f 0x2c5a5a9c6731055 0x19ac41c4b17906a 0x3641634b558ce6) (w 0x1244210851296af 0x187c1998b2296b3 0x2d76213891696b7 0xe4a5afc3910921)) (q (w 0x19cc4184b618022 0x164c5418b490b26 0x17240fa85769693 0x2c007872096c7) (w 0x22125b2c8890022 0x2d265a48b678b26 0xa5c05b89e9153d 0x12b254fc8e10c4a)))) (q (q (q (w 0x2da631983c701fe 0x11e25b5c39d07e1 0x22f454d446388c6 0xe025b6c27b04e6) (w 0x284a0d0c2830342 0x17145b68b6f8b8a 0x2dce1e283f696e3 0x123c24884210765)) (q (w 0x2dde00480b716eb 0x15f25bcc63f0cad 0x16cc32b4b7b8b92 0x2d125bec2351362) (w 0x2c1d94b7f801e 0x44446382c89703 0x2e0e29687a0918f 0x22f25a8c27b16a1))) (q (q (w 0x184415d4b8596b6 0x2e265a8837c970f 0x2d861df83c716c1 0x22b4008800f0e3d) (w 0x2e3605b83929717 0xfd25c7c46911c1 0x7ea5c8c95b076a 0x2e4e2bd857504c6)) (q (w 0x2e561fb895b08b9 0xfba2a6c5a50a99 0xfba5cbc3f70042 0x2dc2484b99876a) (w 0x2bce57982b89737 0x199a5cec5cb139d 0x141c46e4b9f8b9a 0xd8c3334ba18b62))))) (q (q (q (q (w 0x3643d44ba38b9a 0x2e265168b88974b 0xb125d3cb21107d 0xeca5d4c0d90682) (w 0x6fc10e4bab8846 0x7a41af82d0975b 0x2ec60f482d0975f 0x2d3e1e281f1169d)) (q (w 0x5225a1c62b1685 0x25c23a4bb38126 0x2ede2ec8666976b 0x4ba5dcc43507a5) (w 0x1fb25ddc05d017e 0xc945124bbd8cd2 0x187c15f4a25917a 0x2efe3168a04857f))) (q (q (w 0x19625e0c66d0fad 0x13f42464bc38a76 0x2f1e2d58654978b 0x1d8e1a9862d0ec5) (w 0xc745568b5114ad 0x17c43274bc9949e 0xe0c2d788bc9797 0x17145b64bcd8bce)) (q (w 0xdc5334bcf8c52 0x2f462d685ee94cf 0x1fba5e6c5c51799 0x16343f64bd38cd6) (w 0x177c48b4bd58fca 0x2f5e2e68aad06fa 0x28125ecca050c3a 0x29e45154bd797ae)))) (q (q (q (w 0x1541ca4a798656 0x2a1445e837e97b7 0x2f7e07188b897bb 0x2f863ee85870fcd) (w 0x2f8e0948035025d 0x159254ec3a51539 0x1b5c1cd4be594e6 0x27a40eb46798cf2)) (q (w 0x27a623584928daf 0xae25f3c1a706fd 0x7442b04be98c4a 0x165c3f64beb8b5e) (w 0x2fbe2a5856097db 0x12b2545c2651515 0x10ec2ec4bf188d2 0x2fd65c28bd697e7))) (q (q (w 0x7d42e98ab514b5 0x2fde01e81fc956b 0x2fe6197850b06a9 0xb44045803d0dfd) (w 0x9041be4bfb85a6 0x2ffe234848a97fb 0x122a600c6690fdd 0x7f2601c4bb0746)) (q (w 0x13f432d4c0584b2 0x302622a85ee980f 0xb0a578c1b315e1 0x1272161c1b90376) (w 0x12c3a24c0b81be 0xe2c21f845907b6 0xb944914c0d8712 0xdfc180895c9247)))))) (q (q (q (q (q (w 0x60c2124c0f870a 0x4e43a287a10092 0x4e642a8b510506 0x217a212c54b0c31) (w 0xa42474c118cb2 0x2bdc0864c138916 0x2940c784e515ef 0x305e34c810c982b)) (q (w 0x2d1260cc4e31641 0x306e15a82b9052e 0x120260ec0a30219 0xe1a60fc0a509ca) (w 0xe2c6054c21811a 0x13b45904c23871a 0x309e4b182a2984b 0x3082614c0ab1386))) (q (q (w 0x24c0944c218182 0xb9c5dd8387011a 0x212c4bb885a9857 0x16442cb80430fb2) (w 0xe241c583db0b36 0x30b625e88ee92ef 0x30be2c384bb1075 0x12bc618cc0b1085)) (q (w 0x31c1d2848c9867 0xa8c1878782986b 0xe1c3f980c7051a 0x30de04f808d161e) (w 0x16ac61cc5911095 0x30f6338885a9877 0x237a61fc4551075 0x15d2620c38d0716)))) (q (q (q (w 0x18a42e88c438782 0x31162c9884a8ba3 0x73415a4c478fb2 0x19cc4124c4985d2) (w 0x313633988469897 0x19b442f4c4f904a 0x314e61d865498a3 0x50c005807711a1)) (q (w 0x2d0203bc855070e 0x23cc42f48d18c5e 0x1b2446d866d0fe6 0x1bf424e4b418682) (w 0x1e8417e80e31682 0xe2c0d4819f028a 0x2d0628e8843071a 0x1f6203bc01100ed))) (q (q (w 0x315e02d8c558b36 0x31661c6838b0931 0x316e627851d1086 0x19c442f87db10b5) (w 0x313c61084bd0cda 0x114403b4c5d904a 0x21542a285210a4a 0x317e30d865480ef)) (q (w 0x20ec2c88c3b1096 0x216c31d80770982 0x27c336867110be 0x242462e883f08fa) (w 0xe345a08c5b0dee 0x203441284d70712 0x81c2bb4b41989e 0x1714565856118b7))))) (q (q (q (q (w 0x317630d854b0c52 0x161c42587d9109e 0x318661d85910b36 0x318e0a185210021) (w 0x217c28285010a4a 0x318a632c8550cda 0x2c82631c5050a02 0x210a37acc410dea)) (q (w 0x1e8437a8c678a3a 0x2c1c34c698a4a 0x31b62238c6b8022 0x11fe151896308fd) (w 0x20946278c651681 0x303c15a4b4189ae 0x31a2627c2e7181f 0x2ac1514c6989ba))) (q (q (w 0x31c63118ab298df 0x3152639cc69107d 0x1d140d7812500c2 0x25de17389770882) (w 0x67409b82bf0a21 0x20fc26e86f50f42 0xae263ac2e7011a 0x14440a2861f063a)) (q (w 0x12e461581a7033a 0x25dc41d8c751086 0x2c8437786df05ce 0x20fc26e8c73108e) (w 0x144604c8093011a 0x94c1a281df04ad 0x9fc2e186b30fb2 0x17bc2f286e104d2)))) (q (q (q (w 0x109c20e82f10626 0x143c3d081451852 0x1ef40d3819d0f06 0x1bcc36483ff10a6) (w 0xe3c1c6828d0e36 0x19bc42d866b0dd2 0x211c41f84dd1642 0x1f642c4884e84a7)) (q (w 0x49c2568067078a 0x210a12bc4b90c56 0x20ec12982570932 0x19bc42f885b18c2) (w 0x24c28887f30cd6 0xe341c5808d0136 0x211c59086e91186 0x95e41f84dd18e6))) (q (q (w 0x50c295850d0015 0x210c25c812701e2 0xbc602e885518b2 0x1074521812107f1) (w 0xa8c0a1850f0616 0xbc404f81570052 0x216c630883b00ba 0x94c335866f10be)) (q (w 0x1bcc3458855051a 0x211c59086e91186 0x51a090c83f09ba 0x311a129c2fd064e) (w 0x94c15a81d30396 0x1fcc05f82e705e3 0x31cc12b83870242 0x95e2c987d88243))))))) (q (q (q (q (q (q (w 0xb9c61082f1070d 0x1446335884685e3 0x217c0ce8129097a 0x230417e8329028a) (w 0xbc404980990572 0xbc6610862505ce 0x19bc4a28b5110b5 0x4a425e884710aa)) (q (w 0x5644bbc145033a 0x30ec48b415985fa 0x19ac337885f10b6 0x121c423883b1487) (w 0x14d2615c4bd097e 0x11041ed86df0e0a 0x2f621edc3890716 0x19bc42f885b0c56))) (q (q (w 0x216a382c8550cd6 0x19bc427837d179e 0x210c07189bf03c6 0x20ec03387d90e0a) (w 0x10c423874507b6 0x4ac0bc81b1035e 0x21541c58c2b0252 0x4fc3d084dd071a)) (q (w 0x56414689770602 0x217a09fc7f30126 0x1c1642383db8cd6 0x4fe09f84ff0a16) (w 0x290a4bbc5ab122d 0x12f4423848702b2 0x4220acc4bf1076 0xbc409f815902ea)))) (q (q (q (w 0x135c5a081211842 0x20ea243c497101a 0x4bc02e8a4398ae 0x125c1c38109033a) (w 0x69c0ce814297b3 0x5660ac81289857 0x30ac0ac848717b1 0x48461082f1027e)) (q (w 0x56626b8b41101a 0x50c30e84ff0e09 0x292401080f10922 0x210c23484b3025e) (w 0x4fc1c38c2b02b2 0x2d0409082f11842 0x20ea09fc80d09ae 0x152c5c941598b36))) (q (q (w 0x213c425862f078a 0x166c2c485931076 0x91c0ea44878fb2 0x26842af805d17b3) (w 0x152c31083a31092 0x164c42d884f1096 0x311e3ec85990b12 0x157c33585ab10bd)) (q (w 0xe8c2a58621108e 0x20ec427884b188e 0x166c2c4859310b6 0x135c09082f10b32) (w 0x4fc17587d9101a 0x230c24c42f19682 0xbc425f8158988f 0x48409f82eb0fb2))))) (q (q (q (q (w 0x4865a0880d09ae 0x1e0c09fc27f1335 0x4a2178c85f10b6 0x19c0954c57833a) (w 0x30ac02e812e98b3 0x13945d34c73870e 0x6c40d388470f06 0x31cc5214c75907e)) (q (w 0x4a40978093070e 0x244e31789129487 0x3064272866f05e1 0x18ec62942f185d6) (w 0x217c42d884b0c36 0x20ec335866f0b22 0x306625b84b9108e 0x2e452480f10285))) (q (q (w 0x3064521808d070e 0x2d0426b848705d6 0x9fc42d4c538242 0x121c175866f06fa) (w 0xc0417e81b1108e 0x67426b81a7028a 0x31aa629cb4118a6 0x1514246841b0862)) (q (w 0x31ce42a81b1097a 0x51c0a2852f0021 0xd545fc85b105fa 0x217c42d861d11ba) (w 0x31cc423866b0cde 0x216a610cc2110aa 0x1f642cc859b187e 0x6c42a28a4305d6)))) (q (q (q (w 0x16b421d80109487 0x5dc2f785ed0292 0x31b20bbc3010a7a 0x5dc1c1453d88a2) (w 0x212c42d82eb04fe 0x166c2c885970fb2 0x6c442a84c11076 0x290c04f88fa82ef)) (q (w 0x5de1c4838b02ee 0x290e1c4838b11f5 0x22f44278bcf0701 0x196c42585b30b02) (w 0x1e0c0d3832f1256 0x23d43f98a430156 0x19ac337885f10b6 0x308441f8177108e))) (q (q (w 0x135c42a8c531086 0x217a090c1211682 0x2a8a0bbc66b11ea 0xc944f3814504da) (w 0x215460782fd064e 0x73417282b49683 0x19bc4bb885a981f 0x261c4238c4512ef)) (q (w 0xa5414b87d9028e 0xad415e82e50c22 0x3086194861f09ae 0x31161c381cb04ad) (w 0x26415c82e504ad 0xca430f884b188a 0x31b61d1849098a7 0x1f642d5859910b5)))))) (q (q (q (q (q (w 0x30846298c0f122e 0x2cd2610c61f0652 0x213c629c455179e 0x216c2cd85891076) (w 0x1f6433588470cd2 0x308442f8855039a 0x6b417e814498e7 0xb945a082b9034a)) (q (w 0x13b457b45118a22 0x1e843c180d9014a 0x2d040bc81a5035a 0x189441f866b108e) (w 0x164c3ec82e50a22 0x311442583890132 0x4843b08c731096 0x308442f880d09ae))) (q (q (w 0x14462c0884a8133 0x19ac42d8c53108d 0x20ec288884f0cd2 0x144642f88551872) (w 0xbf419385250289 0x94c0cc4af7857a 0xa5c0a3814916a2 0x216c4238af7052a)) (q (w 0x144431186690cd6 0x2154610885f0132 0x188c288409989ae 0x121c1728af30c3e) (w 0xc144618c0b1086 0x31423e81470dd2 0x2c3c1c38253107e 0xe2c04c809f011a)))) (q (q (q (w 0x1d8426b8389071a 0x211a04cc80d0242 0x187442f866b0a4a 0x316046814301a2) (w 0xbd418b86390d95 0x1c442a982a30382 0x1bbc2d4868b0e36 0x191c32d86f30dd2)) (q (w 0x31c41f862708fa 0xe34062814b02ae 0xa341ff838f0712 0x55404f884b0fe6) (w 0x192c60840c5818a 0x1a2c38d82a30c6a 0x20fc23e86f30dd2 0xe340aa8157018e))) (q (q (w 0x52e04f838f0712 0x2c6c1bf827f05dd 0x19ac42d8847034a 0x14bc00541558cd2) (w 0x55442f86590a0e 0x34417e83070602 0x21540a581470286 0x31404687f3051a)) (q (w 0x20ea062c80d06ce 0xe1a0a5c84f1226 0x48426b808d018a 0x5d408040c58132) (w 0x213c25889130126 0x4842c885811076 0x164441d415588d2 0x1dc0bac4bb02af))))) (q (q (q (q (w 0x216c42381ad09fe 0x20ea0ccc6690cd6 0x18745fc42539876 0x664183c85f060b) (w 0x22f450241999096 0x2b2c2e28b268a23 0x16044278bcf0c52 0x189e425885510b6)) (q (w 0x19bc42381751461 0x189e42586270bb6 0x1adc46181551861 0x189c42f83150546) (w 0xe2c0cc87830146 0x4843b084d7071a 0x2643f9880d051a 0x2e62062c0c51096))) (q (q (w 0x115425a85b1172e 0x3645c141559812 0x66460a83168333 0x211c18bc6390d96) (w 0x213c13f83c502aa 0x160442f885b1076 0x210c3ec858d0b22 0x164c0e082f50c96)) (q (w 0x1c6c4f2865d1846 0x1bcc374868b1186 0x31441f80a908fa 0xe3c1c4838d1096) (w 0xd9c090876107fe 0x2643f9880d051a 0x2ab45d18144818b 0x18ac4bb82fd065e)))) (q (q (q (w 0x217c42d861b0c76 0x55642a866b0cde 0x186c31d832d0cad 0x189e28e88468383) (w 0x18e626b80c502aa 0x213a0e0c5b90381 0x9fc5748077185e 0x1e0c3ec81ad09fe)) (q (w 0xa8404f80a30406 0x216c4238ba70546 0x19a433586490c96 0x28c5fc878280ef) (w 0xa3432e82a3107e 0x1e0c28288468407 0xc2c18989770cb2 0x1b8430d86b30406))) (q (q (w 0xbdc128807710be 0x1abc1628635067e 0x1bdc364868b1212 0x27e460580df0dfa) (w 0xe341c586391086 0xffc1c788530f7a 0xa34090876109ae 0x31404c87f3101a)) (q (w 0xbf4283865880ef 0x3166068c3e8133 0x1dc31ccc511049 0x1b8631d89868d97) (w 0x1c464128673108e 0x51463182fd06a9 0x215433988470a4a 0x152c4d047bd8c3e))))))))) (q (q (q (q (q (q (q (q (w 0x1ef24fcc1cd10a7 0x1dc41284d70e22 0x30cc24747118d96 0x1b1c41f86fb0c3a) (w 0x61406c8ba91196 0x4dc28287a10682 0x26c046838d0716 0x12bc4ab4137851a)) (q (w 0x11f442184dd107e 0x1a243788c0b029e 0xa8c35b86bf1186 0x1e0c0c6830f0146) (w 0xe241c6838b026e 0xa3404d808d0262 0x4de30e8aa8811b 0x1fcc339808d108d))) (q (q (w 0x203409087610e22 0x2363658077104a 0x124c1d781751095 0x302c37e868b186e) (w 0xe2c60984af1086 0x16ac42d4711871a 0x5d4338884b0caa 0x216a0bac4fd0c3a)) (q (w 0x19c441e849504a6 0x1bf43458c3702ea 0x183c23488431816 0xe2c30e84fd0e22) (w 0x1e0a0bac387071a 0x2a405287f3130e 0x302c37b890908fa 0xe2c31d851d1086)))) (q (q (q (w 0x5d441f8389071a 0x209440681210ec2 0x313404686cb00ee 0x1c6a03bc077104a) (w 0x2361c7838d0c6a 0x4a2090c4350959 0x96c4bd41758362 0x94e42a837f070a)) (q (w 0x12561c6838b0939 0x11fa365c28d1639 0x11fe1c4838d0156 0xe341c5818f13e9) (w 0x139423f471181be 0x123c210849088ff 0x20f65ac848e8f7b 0x236a29ec8550a79))) (q (q (w 0x210c1a080e30942 0xe2c292851d0f42 0xcfc1c144a1871a 0x25ee27d848c92af) (w 0x11f24fac4230b79 0x28c61c4838d0152 0x17b257bc3a30abd 0xbac1104b1b8502)) (q (w 0x18846364b2780a6 0x12c430e8b149683 0x136c0a34b1588d2 0xc5415144db8c7e) (w 0x2e0e30f8bf496b3 0xcbc5ccc92b1095 0x13943ec87830b26 0x242459084dd05e2))))) (q (q (q (q (w 0x19ac42f866f10b6 0x12b41e3883a85e3 0x196432d86011876 0xfe25fac0f51832) (w 0x3c1da8c0d888a 0xf1c4ad4c11800e 0x20ec25c80551822 0x21542698c6102aa)) (q (w 0x217c337885b08ee 0x30a43c141558cd6 0x1fcc185832f051a 0x18ec0aa817717ea) (w 0x19bc335885b10be 0x50a0aac62b071a 0xe426b8c2b128e 0x11a429684b3095a))) (q (q (w 0x343158155107e 0x1604427415581ea 0x1dc0aa8c4a928f 0x1bdc24c4155901a) (w 0xe2c339882505e2 0x2fd642182f1871a 0x14bc0a38099001d 0x18ec5fc809989ae)) (q (w 0x19ac412885f0c3a 0x20fc00688550ce6 0x18ec00680989823 0xbf426983548133) (w 0x18745fc81410286 0x209460cc66b10be 0x2fd441f8c110ce6 0x55603b800d02aa)))) (q (q (q (w 0x306442f8bf90131 0x26600688550cd6 0x26604c861d07b5 0xcbc59084dd06a9) (w 0x305437b87831212 0x217c1c480df1846 0x14ac00743db8cd6 0x216c4b0835509a6)) (q (w 0x217c19788550cde 0x2c861ed88430cd6 0x196432b84d31605 0x1bcc34e814f0616) (w 0x307c0c784e5014a 0xe24590878309b6 0x217c299800d0262 0x213a0a7c83f0cd6))) (q (q (w 0x16442c0883b1686 0x216c4618c231086 0x212c518866f0dd2 0x17fc30f861b0fe6) (w 0x20fc335885f029e 0x55462587610132 0x51a04cc80d00ee 0x19640a3c2fd09ae)) (q (w 0x3430e84fd09b6 0x53e04c884700ee 0xe3405288f71845 0x186c5e341558712) (w 0x1fcc1948c4e91ef 0x6c4521809f0156 0x1e0c0aa876110aa 0x2c862698c649607)))))) (q (q (q (q (q (w 0x187c32c800d028d 0x3426d80ab0fe6 0x1e0c58188251642 0x20fc47d8847107e) (w 0x1dc1c4838b029e 0x1fca0a3c099101a 0x53e31d89870942 0x203404c8847028e)) (q (w 0x152c0f98a6e89b7 0x1f644258b038792 0x16642c6883b109e 0xdfa590c5970b0a) (w 0x2e62129c2530602 0x2c843ec885b0b26 0xcbc32d825305d6 0x141403b84db104a))) (q (q (w 0x26442381470352 0x1874518883e84a7 0x136e47a83550fe6 0x136a5ccc60f0cb1) (w 0x24240a78825065e 0x94c3b08c0b0dee 0xe341c581470a0a 0x51e04c8847101a)) (q (w 0x51c42180990c4d 0x94e14686ae828f 0x20ec062859710b5 0x136e14682a2818b) (w 0x3152313c14718a1 0x12544214bf580a6 0x2ba224ac0d701ea 0x9fc425884f06b2)))) (q (q (q (w 0x2c8442d85910b0e 0x1ba44618c410f42 0x1f641c4838d08fa 0x20fc25b88430b36) (w 0x9b45154bf9897a 0x8fc45e837f0706 0x1e8437a84ed0f06 0x2fe404f812501da)) (q (w 0x12dc25e8843107e 0xbac0d8800d10aa 0x8fe5fa859b0fb2 0x1fcc3c1828d16b1) (w 0x11f441f80c3017a 0x1bf437b868b1212 0x4b40978495013e 0x166c3ec82eb047e))) (q (q (w 0x6c41c4838d17ea 0xcfc17e837e847f 0x35c07682c50282 0x216a0a0c00d025a) (w 0x164c42586691092 0x23140a082eb0fb2 0xa3418a82a30d6e 0x30c05e87f30f06)) (q (w 0x130402a81b1013e 0x25420a0c23f1076 0x13fc24ac545089a 0x49c07684d70286) (w 0x6c400688550282 0x8fc41d84c100aa 0x215463484948283 0x8fc41d84c10362))))) (q (q (q (q (w 0x1f620a0c141107e 0x1bf413f86990272 0x19a4605838110b6 0xc0417e838d0716) (w 0x50a09cc14918ce 0x13fc5d3423f89ae 0x135c09c449589ba 0x34292823f035a)) (q (w 0x189c41281410ec2 0x264423814710be 0x59203bc80d00ee 0x217a04cc1ad064e) (w 0x264412866d029e 0x11f4518809f0fe6 0x1bdc3c18909092a 0x210c41f8c0b02aa))) (q (q (w 0xe341c584b50976 0x4e640680770712 0x19c442f8c6110b5 0x50609c883b0cda) (w 0x2943f980990f05 0x11f451884dd013e 0x20fc1c4838d174e 0x53e13f85ee828f)) (q (w 0x166c42d87d91876 0x8fe36f80c50b2e 0x1be2313c83b0dde 0x12bc4218c0b047e) (w 0xe341c58627028e 0x4e441d880d00ee 0x2cd211fc141104a 0x1f64427862784fe)))) (q (q (q (w 0x3142cd85870deb 0x302c42d86f90dbe 0xe2c25788430cd2 0x216a5acc83b071a) (w 0x165c2cd85870dea 0x51c37786df018a 0x1dc11f885f16b2 0x209409c883b101a)) (q (w 0x21545e641398282 0x1f6442782eb04fe 0x166c2c3885b1096 0x20ec0d885970b22) (w 0x58c46741418982 0x16ac1d880bf004a 0x7342b285610846 0x1adc15041478c46))) (q (q (w 0x158432a81bf011a 0x24ac30d85ab0616 0x216c29b8c51051a 0x161c427854b0b2e) (w 0x50441285911096 0x4e43b084c11076 0xba40a3423f901a 0x12f403b823f0fe6)) (q (w 0x165c42d81410a6e 0x213c2a5859b0fb2 0x20ec2c8884b0b0e 0x51e09c87610982) (w 0x186c2d589bb10c1 0x150c0d4866d10be 0x1f64427854b028e 0x166c2c3885b1096))))))) (q (q (q (q (q (q (w 0x209429b85970b22 0x1d84260883b0282 0x10455041398272 0x4741c383b1043e) (w 0x233c05780bf0186 0x15842b284230b56 0x6a431182e9039a 0x19b441241418362)) (q (w 0x179211fc1b1028f 0x16ac4d88c0904ba 0x115411f885f1256 0x5663ec815910aa) (w 0xe520a0c1390282 0x7c1f7846d0072 0x21241d18c031342 0x150e2cd883b08aa))) (q (q (w 0xe241c689f10219 0x29402489f28dbf 0x66c0d187830e8a 0x68e0bc8389071a) (w 0x217c377c63b178d 0x1e0c0d688250cda 0x1e8406c86df014a 0x5e42a1883f0346)) (q (w 0x1e0c0d681468347 0x5e406c86df014a 0x6940a34543901a 0x1aa0a3c5430f42) (w 0xb94111821b006e 0x19b4412827f0366 0x51c41f89a11412 0x7342b085ab10be)))) (q (q (q (w 0x5043b081a30fb2 0x506311880d0272 0x319a0a3c00f0a79 0x1b740d1c8c31816) (w 0xe2c2a28455018a 0x111c0a340c5871a 0x19542a2863d08a2 0x51a29ec8550b56)) (q (w 0x151422884470a2e 0xe8c246454390aa 0x4e40a085428dbb 0x3ac057809c8283) (w 0xfda2a1c6130c2a 0x150c1c38055078e 0x2a8400783d28a87 0x56428b843b00ce))) (q (q (w 0x152c42a85450bca 0x11541d38543073e 0x5042aa80770272 0x1742a18bb882b3) (w 0x5641f783f90072 0x4e42a5807708aa 0x161c41d41598282 0x152c42781590a87)) (q (w 0xcd431c41598282 0xaec15e878305ca 0x1e8231cc09f014a 0x1b7c42180d90a3e) (w 0x1f640e6863913ee 0x213c30a838b0b12 0x3140bc81410a96 0x4e431181590ec2))))) (q (q (q (q (w 0x300c2a140c5901a 0x152c42780c5107e 0x31631181410c26 0x2720a0c46d0729) (w 0x3ac057829708e2 0x1d840cf87a082b3 0xe341c58c0b1882 0x1b7e55d89468c73)) (q (w 0x19b442f89b111e5 0x215413f826f104a 0x15cc5d685528deb 0xe2460485ed0b52) (w 0x1bd45dc8455071e 0x1c3c24b86df1542 0x11542a286390dee 0x2dcc4a3455384ae))) (q (q (w 0x154e22a85531086 0x2c3c2b9c46d091d 0x1bd42f746df8c4a 0xe1c36f83b50846) (w 0x154c010845500ae 0x203409c80c51096 0x154e062884b04ae 0xf1442180df117d)) (q (w 0x19c3b08581109e 0x95c1fc83ef0086 0x11542a281790aa6 0x212c09c880d0716) (w 0x3144258157018a 0xc222a9c53b018b 0x279c14a89d3117a 0x2154139827b16a2)))) (q (q (q (w 0x3c63546df80ee 0x17b4213843b0deb 0x1c3e26688550bde 0x14e606285390dbe) (w 0x1b7e10d825f0705 0x1d1642a89b118a1 0x217c45fc5ab16f1 0x9bc11a87450cda)) (q (w 0x1d16311885504ee 0x51e2238855028d 0x51a4ddc4f118a1 0x1d1438749f1883a) (w 0x14e441289bb13e2 0x17142f2470f818a 0x217c4f9c5ab0e8b 0x1f642c4866d109e))) (q (q (w 0x20944dd89f10e1e 0x31aa29cc0c50a72 0x217c520852112a2 0x26ec2c8866d1076) (w 0x22f41c1470f90aa 0x9fc1728a851377 0x1c3c412825710aa 0x4e42a985391096)) (q (w 0x237c3d040c5818a 0xe2c28d85231086 0x215437a4539871a 0x17aa29cc5390aa7) (w 0x17442846f584b6 0x214612585be8e1f 0xfe246fc66910bd 0x14542a94b598886)))))) (q (q (q (q (q (w 0x186228ac13916b2 0xe1c14b84730c52 0x15944d581d30c7a 0xfd428a83d30a96) (w 0x2d6431188550aa6 0x4e4062885b1642 0x145422683f88a2b 0x19c441245158272)) (q (w 0x2de615d82e716b3 0x7345d3c5990fb1 0xe1c057829716f2 0x2c843118515074e) (w 0x2d0228ac0c510b6 0x19c5d34b7988da 0x1456062885b0a2a 0x209442f85050131))) (q (q (w 0x55433886690f06 0x31442d8077101a 0x2acc172882482ab 0x216c00684870ce2) (w 0x5544218623018a 0x121e2a5856482ab 0x16140e983a7109e 0x5543118b21070e)) (q (w 0x14543b080c510b6 0x11f40d186e882ab 0xe341c58155013e 0x203428a87610712) (w 0x68e5908b0e82ab 0x2f1427d86131355 0xe8c0d1848d1682 0x21543118155107e)))) (q (q (q (w 0x556062885b0272 0x68e21184210ca9 0x216c0aa858d1095 0x165c41d4155818a) (w 0x316062885b02aa 0x212c0aac61b14c5 0x14562cb859110b6 0xfe442186391315)) (q (w 0x213c0338aa116e6 0x212c2c985810fb2 0x20ec42a815508aa 0x1a8c35a4a638a2a) (w 0xc2c685990386 0x25841da400387fe 0xf1400e83ef01aa 0x302c427884316e6))) (q (q (w 0x298c42587610b02 0xc42d815508aa 0x192c42f85151076 0x18d418582f50472) (w 0x230c38d89290546 0x11f437986e90d16 0xe241c6838b013e 0x20fc3f9828d071e)) (q (w 0xed40bc8a408d47 0x10c02f83ef0226 0x302c4218b73078a 0x1bcc34c8a630ec2) (w 0xe241c6838b08fa 0x1f642c0884f107e 0x11540aa884b0b26 0x59228ac5151076))))) (q (q (q (q (w 0x1e0c520c1a90a0a 0x298e05480ab0ec2 0x1ba4461808d0a29 0xe241c68a6308fa) (w 0x20fc3f9828d00ee 0x203409c80c50d46 0xe34613847c811b 0x128441245158712)) (q (w 0x14540558783065e 0x2034146808d0616 0x23641f80c50fe6 0x51e2a28517028d) (w 0x13cc37488c30a71 0x6c45228147092a 0x2a405587610f06 0x1ba4325871a892b))) (q (q (w 0x209424a847d0a2a 0xe34046885f0cda 0xa3409c838f0712 0x20fc06287f3101a) (w 0x237a24acc3d011b 0x1a8c03b8165065e 0x216c4068139018a 0x1de24a8825011a)) (q (w 0x216c03b850511bd 0xc4944077811a 0xc34189868b0e36 0x145437986e9062a) (w 0xe241c680ab08fa 0x1da001c28d071e 0x20940018783035a 0x20fc046885b092a)))) (q (q (q (w 0xe06287f3101a 0xc5ac8669060d 0x27c3ed885e80ef 0x1b1c34b810d0cda) (w 0x20943d08ba901b2 0x6a40d6819b0ec2 0x29140a3408d82f2 0x13fc03b885b011a)) (q (w 0x1fcc406828d0272 0x305a03bc003018a 0x38c3b086fd0146 0x210c3d081b10c72) (w 0x128428e8525104a 0x154c228854502f2 0x1fcc09c85170a42 0x1dc3c1880d018a))) (q (q (w 0x13ec290855280ef 0x1de001807709de 0x210c10186eb0c71 0x15140d8851d0ec2) (w 0x154a046c3550616 0x23420f84310a2e 0x217c30e84fd11ba 0x216c3388669104a)) (q (w 0x1fcc406813900ee 0xfba001c003018a 0x1abc36240778782 0x31603383f6811b) (w 0x122c09cc60f0ca9 0x51e30e841b083e 0xe1a0cdc2490b7d 0x8ec4f642038162)))))))) (q (q (q (q (q (q (q (w 0xc4618882a0860f 0x80a24ac4711225 0x19c42642038182 0x14e631d81548943) (w 0x18e631d833502a9 0xbd411c83171085 0x230c38d89e51846 0x1ba428a86730d16)) (q (w 0xa3451880a90de6 0xffc1c78389071a 0xc423880d0cd6 0x1f641728bd685eb) (w 0x25dc5a48b850c56 0x21541ed83291086 0x217c17a87f30c3e 0xc423880d0cd6))) (q (q (w 0xc5e0018c4c85eb 0xbd618b82f51049 0x172c5028629128d 0x16cc4258553117a) (w 0x245c0aa850709ea 0x187442a863b06aa 0xf6e22285ec862f 0xbd41ffc317107d)) (q (w 0x1a5c0cc810c85eb 0xa8c38886bf1086 0x1e0c14680a3031e 0xc2c194832f0fe6) (w 0x211c406885f05ea 0x211c33588250006 0xc42386730006 0xbd6337885a8333)))) (q (q (q (w 0x66600188470332 0xefc22283a307dd 0x1a8e0df85628a2b 0x1792375c5cf0bcd) (w 0x10c41f847118b96 0x16c1c347a180aa 0x1ef458f48df80a6 0x28c621885ea92ef)) (q (w 0x21543298aad04e6 0x141c2a983170b96 0x209442d885f09ea 0x211c339866f0cd6) (w 0x2b2c4a343178006 0x9fc1be88bd0b66 0x212c2c987d905d6 0x6643b0885502aa))) (q (q (w 0x19bc42d8673104a 0x211c335885f0c76 0xa3423f4a458006 0xcbc19487830fe6) (w 0x209442f8a450616 0x211c40686730cd6 0xc5e18b883f0006 0x1c1223fc1f3043d)) (q (w 0xbc41ff47058006 0x209438281990ec2 0x211c337885b0ce6 0x16ac42541998006) (w 0x18a446e884f0b02 0x17346148667107e 0xcbc556878306ae 0x1fcc14681990616))))) (q (q (q (q (w 0x209442d81770c76 0xe3442a86730cde 0xc5c4068003108e 0x144441241778e0a) (w 0xc42388550ce6 0x5dc421862f0e0a 0x66638285b30b8a 0xbc6001866f108d)) (q (w 0xbc442d8199128d 0x18ec3158b9e8333 0x2094556832d117a 0x211c42a86730cb6) (w 0x210c38283170006 0xbd40cc817782ee 0x252a0ccc003108e 0x212a178c0c30966))) (q (q (w 0x16ac0bb41998332 0xc423866f10b6 0x2ffa001c1990e0a 0xb8462541778746) (w 0xb3c14c895c8333 0xb8c10f822105aa 0x166c42787d903e2 0xbd600188550b0e)) (q (w 0x2f5a18bc6130abd 0x217c17083530c36 0x19bc335882510b6 0xffe00188550ce6) (w 0x7c446f829b05a9 0x161c2cd884f0fb2 0x2f642af45118006 0x1c1630086130aca)))) (q (q (q (w 0x211c42f845513e5 0x216c42786730cda 0x166c41d85990b12 0xb8c3ec82e1104a) (w 0x11541fc480d8006 0xc31683fe91bf 0x213a4a5c847128f 0x7c410f49f38c62)) (q (w 0x1f6442781cf148b 0x298e001859b0b0e 0x209442f81b10ec5 0xc42a86710cd2) (w 0x9fc14c8a46961f 0xd4c1c18bcf16a2 0x291e00188550c5a 0x13c44f887110aa5))) (q (q (w 0x186c2d5853d0a02 0x291c412866d10be 0x195229ecb0f10b6 0x186c31d85ab0a76) (w 0x6c4412866d10be 0x2034587885b0a7a 0x154e0588b788a7b 0x3cc406c0550259)) (q (w 0x14f629e894a93e3 0x252e3378b0f108d 0x25c43984b0f90b6 0x242a590c00310aa) (w 0x144417a490b8c36 0x14465238b0e85eb 0x291e00181b105c2 0x18ec2d585370ca9)))))) (q (q (q (q (q (w 0x19b442d885f0c36 0x211c52388250ce2 0x186c3774b0f928e 0x14f6587853c8ddf) (w 0x2c3e1c6838b188d 0x31d430e862d17ad 0x217c41283530a22 0x2c3c374866b0ce6)) (q (w 0x19bc42d800310aa 0x2c3e00181990a23 0xb3a0ccc1990005 0x16040a54b5986a6) (w 0x52e00180f70b22 0x1f625b9c3531049 0x16042c9884f03e2 0x3dc0a5897d0006))) (q (q (w 0x2dca0a5c1990006 0x216a4bec0030ce6 0x19bc42f882517ae 0xb4c301866b0ce6) (w 0x3dc319885512fa 0x2c3c42181990006 0x115403383f88333 0x164c42d883b0fb2)) (q (w 0x14f4425858d0b22 0x20924bec199108e 0x664423866d148e 0x13f430e848a961f) (w 0x2e9e27e88dc96e7 0x211c4be84c102ad 0x66629e884b0332 0xaea4bec1f105a9)))) (q (q (q (w 0x4aa5d4c0c30c4a 0xbd25d6c0210052 0xbd6001858713e6 0x25424f9c4bd1899) (w 0x1f6c32a82030846 0x211c42d863b09fa 0x66442a86730ce2 0x2c3c42f89f30c3a)) (q (w 0x8d45fe89168407 0xb3c14c8263155a 0x18b41a98a0505a6 0x2154101882505c2) (w 0x2c3c42f861d0006 0x20ec1d78c388407 0xc1018857074a 0x99411a42038332))) (q (q (w 0xc31883fe93e7 0x245c1218b20961f 0x291c412866d10be 0x15742ad8b0f108e) (w 0x156e0cc800310ae 0x19b442f89ed1641 0x215c2a58a47104a 0x156e2ad81990006)) (q (w 0x18c42ad83ff108d 0x298c41d43ff8006 0x6641ff8021074e 0xa4c31182ba87ff) (w 0x73405782ba8ab7 0x19c096455d8c46 0x291e11e8222904b 0x298e2d782771811))))) (q (q (q (q (w 0x1614564883b10b6 0x215c1c3829b05ea 0x1f640cc800310aa 0x211c1ff884f0b12) (w 0xe9c2a142f5928e 0x150e1ff884f0332 0xb3c10f81c912e1 0x215c17a81ef00a6)) (q (w 0x213c2c487d90a86 0x664001885507fe 0x212c25c814a85eb 0x1444421414b85ea) (w 0x187c15d414b8296 0x30943f9885f0526 0x24243c1847d0156 0x127409786f70352))) (q (q (w 0x210c5a280210052 0x3dc07980e910ae 0xe241c6838b01ae 0x80c41f81990006) (w 0xffe0a588470982 0x319a250c4a10255 0x187c250809f1486 0x211c26083ff107e)) (q (w 0xa4c17a82030296 0x8fc4f844a18006 0x2eb400180af070e 0x52c42384c107fe) (w 0xe1e250885f0332 0x217c1c3823f0251 0x52c42384c10942 0x19c12b423f87fe)))) (q (q (q (w 0x130417a884b0256 0x95e1ff814b108e 0x179414d86651299 0x252c0d4885b01a6) (w 0x164c3ec8067025a 0x108c20d823f04ae 0x13041ff8bad076a 0x664001814b108e)) (q (w 0x52e17a884b0406 0xbd40a581571095 0x55e12281d48297 0x1f642c9853d1095) (w 0x52e001814b05c6 0x66616e81cd0ab5 0xfbc5cb84230769 0x100c2238b9c8407))) (q (q (w 0x179c1398aac847f 0xb1a122c5ab02aa 0x4438b425791ae 0xbd643e800f0016) (w 0x2a6a1c3c35d14b1 0xffe316827712e2 0xcec2fd82f905a1 0xaec11e831f13ce)) (q (w 0xada19dc293056a 0x247a250c1cd052a 0x9bc2f3451184da 0x14f632d89b90b92) (w 0x150e0f6826f0441 0xf4a2adc63105a1 0xfbc1fc84370072 0xa424483b48f07))))))) (q (q (q (q (q (w 0x1f6631485748913 0x15dc2bc862f079d 0x1fce3178b4a8af3 0x15f241dc6311379) (w 0x20fe2e2857d8c52 0x1e02421c02b03a9 0x96410f4847866a 0x212e4d882b10446)) (q (w 0x1ca2427c54b10b9 0x1dc4005800f0022 0x11b405b868490ab 0x110c226800e8d0b) (w 0x161c2cb88a690af 0x247e4b88bbe90bf 0x231406f88d70589 0xbe411a49479186))) (q (q (w 0x252e32c86550492 0x2a43ca850b10fd 0x2c5c549bd8146 0x5ec60e4a59915a) (w 0x5de31081769537 0x2c3e03384bf025d 0x229c09ac3c50269 0x2c8655f8a830b12)) (q (w 0x17fc48ac4fb1229 0x18445254b4b8c26 0xdfc5158a791717 0x29e631682e106a6) (w 0xc460db81bb0621 0x14c02d8ab30db1 0x1ed40cc87c8973b 0x289a0ccc5890b02)))) (q (q (q (w 0x2f1604f8bbf89ba 0x2b325e3c34f1761 0x24c2566c6250196 0x19b43dd40ff81fe) (w 0x2e3a5e6ca991263 0x7bc36c4b8f8962 0x2fd633487ce97b3 0x1f3a5fcc6730f75)) (q (w 0x2fc5674bfd8cde 0x3a436c4bff85ba 0x279c4984c1181e6 0xad410f87d103d2) (w 0x2fc0e5805b17fe 0x304616e87cd1822 0x24c64f389310fa1 0x1f3415d82b50c3e))) (q (q (w 0x18b41498c11151a 0x71454b4c1585ba 0xb7460887cd182a 0x2bc05f86d8982b) (w 0xb540f78c15182f 0xb74149862d1822 0x8d42a683029823 0x1f3415981c5039a)) (q (w 0x187c5e687d08567 0xadc19989308607 0xacc1ad82350606 0xb5c54687cd0122) (w 0xb7414982d503e2 0x8f41818af28567 0x74111835b046a 0x7bc15986d90396))))) (q (q (q (q (w 0x1f3416a8a8d05ae 0x87a159c2dd0526 0x25c2181c1cb003a 0x1b6401a821f038a) (w 0xb743e682cd0606 0x19b43e842cd8116 0x1f3c2b185ab0607 0x24c62c085850f92)) (q (w 0x2ce413f8bf50fa1 0x7411189310f76 0x1b643e581cb0052 0xb34168803d03e2) (w 0xb7414982b30116 0xb3612d821a8567 0x1f02159c62d0565 0x2b3c18149318b22))) (q (q (w 0x241c07c80fd0db2 0x3e615982dd0526 0x2f363e689b10605 0x30560f780930205) (w 0x25c411a82d10612 0xad42fe81c5152e 0xa4c3e68bcd0572 0x18b424b82b305ba)) (q (w 0x18b45d78c1101f2 0x86a07cc2dd0526 0x3ec12d86d90396 0x3fc0f48a8d05a2) (w 0x2a36149863305ba 0x72c567833b0435 0x1f3416a80fb0db2 0x18cc16e80ff0566)))) (q (q (q (w 0x1f2a07fca8d0526 0x1f1407f81f10332 0x2f6207cc2b301f2 0xc2416b82d10126) (w 0x72c0e282350692 0xae415a85fb0bfa 0xb7414987cd13ce 0x3fe07c87bb0566)) (q (w 0x1eec07f81e914b5 0x3e614982dd01f2 0x17a207fc4bf11c1 0x7d4519419988aa) (w 0x164c3e587c90567 0xa4c3168a8b0b12 0x1f2a16bc0f90f6a 0x19c43dd433b8b12))) (q (q (w 0x173448f4a3385b6 0x28cc3e7866d0fa2 0xb6c3dd82290f9a 0x74411a42d785ae) (w 0x26c42d588bf0ac2 0x16643e782d70f9a 0x164c3e4854b0c46 0x3e43da85890f96)) (q (w 0x28ce2e28a7a85af 0x1eec545cc530f8d 0xb5c3e8866d0cd6 0x1f042cc87cf0f9a) (w 0x1ed42c487cb0b36 0x6c452740f981f2 0x293e2a58b4285af 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,14942159955973048942596),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(55,25942836127355921462632720756362311845709443399697),(59,8523368653936427344068),(61,887303695062114436),(70,1400686560898859058),(76,68010194790009567702106260),(98,7969930299079226892441),(124,12282404899),(127,7859258841835083341957),(130,963870386419859607),(131,70729281719427358610686111),(144,9076770979996205965462),(153,72846488431839036399018144),(154,9076838541687533412518),(155,9335065929974743187604),(156,1139544861982818515),(159,76473450290564717798989977),(160,117112149426308),(163,9335043411976606326989),(165,1253443),(167,1085497266528592041),(170,1139548160853319868),(171,810740302977540228),(172,968373436022988947),(186,68010047216058627024666772),(187,8449599696438682099913),(204,8892402629996791275696),(205,1135039063399170237),(208,8892199942722308792465),(209,1139548161054449861),(224,139103590424749),(225,10773348923201055662084),(243,10847144907794660253702),(257,71637267500358471861739718),(275,262462633466178950501803245598),(287,9298244509317973418191),(290,76473782548160517861318849),(297,15385134050509878386741),(298,8117540287063462060180),(299,12618969110134265266198),(316,70729281737446155904876689),(345,9076870067985376010415),(346,846777897163456660),(351,9334921797192333394068),(353,170428463505443),(358,7047484994707095077028),(359,855785096552431766),(363,596757829397904879571921461401),(376,9003002018100078354585),(378,981901280825409620),(383,74357940935336641697374386),(385,16911966243),(386,139102516682909),(387,1139536614974169261),(392,1387177409069359139),(395,1099008066820137156),(399,1053946228801650845),(408,7084401004151520624668),(413,15435374627),(419,869298093987987519),(421,1053948428495978655),(426,139104597278908),(451,9224218816401206665373),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(461,11953940561512800755716),(472,954875284611965060),(473,1026932878649892996),(474,1026937276964839556),(487,963883583378350214),(488,1035941177416278150),(489,1035945575865442438),(493,1085498365973176496),(511,72846562335903423520948393),(512,15053020595190753755202),(514,112709740839044),(517,113809252466820),(520,120406322233476),(522,1837524729771876418),(530,75566940623003906559590578),(561,1531274456948449348),(570,981902380739747986),(575,8523224517304988532871),(579,1099005318040944804),(580,1026942224767164565),(582,990910679573102740),(586,8523368657784314970259),(592,73752924452057685264081065),(621,1387141674270367764),(648,1053948428160475305),(650,72846230213462898058584265),(668,139104396026044),(670,626470506366951372618804306077),(673,8892371076208741654664),(676,1139511872942645421),(678,15436906723),(681,8449581680389965160595),(685,8523251547150365376678),(686,69217792390006045798506643),(689,129757741613220),(692,130857387319462),(697,9003002018649833898131),(700,71939609680759268614389894),(702,130857387475110),(734,1080994217999302828),(735,1135039063399170220),(736,1135037413527748780),(744,127008761307337),(748,1080995317645164718),(764,1927607717301207090),(787,1085494517749522601),(796,1139543212245295261),(813,139104060407996),(814,11363577188362450542617),(828,2028429149014349121198275170451460),(829,1878051627853299732),(830,14647012050793696116740),(831,869298094524981415),(832,14499618255385133416482),(833,15089733908562725355524),(834,959366236768223379),(835,12544222866021097381908),(836,3514653),(837,3547445),(838,1860016886029533206),(839,3350793),(840,3481873),(843,3514649),(844,3547417),(845,833250047998459944),(846,3547421),(847,3547423),(848,3252517),(849,129757741613093),(850,3350821),(853,14499618272979467206722),(854,14610298719827390726178),(855,1878068121400131634),(856,963857191877664901),(857,15089914065743839068194),(858,1801508028924248122),(860,2531609),(861,3121461),(864,1261096408027660296),(865,8449599696438547349637),(868,3547447),(869,11437260579116945760281),(870,9003002018100078518420),(871,129202415255684),(873,11400380605617169367072),(874,3285317),(875,4949472499566187942209211931459716),(876,80273342496803),(878,8449599696438547783828),(879,58337459990954735821947040),(880,139103321890973),(881,2150145892881844370974053398265860),(882,76473782561672966144794800),(883,80273342496875),(885,1085497266461343919),(886,12581242475300793319484),(887,139104396026076),(888,3514709),(890,8892402629995650343087),(893,3514711),(895,756685010740740136),(898,8449559153044570308740),(899,3514721),(900,1026900988382969956),(902,900800198816596040),(903,72846230253995843654983813),(904,132506990543055),(905,3383655),(906,3481959),(907,954843394345042004),(908,864771401797632064),(909,1860053722890649650),(910,1134987379439861884),(911,1080944183911415920),(912,963850593599782998),(913,833265441161150488),(914,819735405523927094),(915,1035908187637710950),(916,684627416702812184),(917,1008886589873487968),(918,810728206269186100),(919,3416445),(920,70730683699002957085638806),(921,76171219038350535487258796),(922,76473450412181152346054856),(930,132506990731472),(942,833201119059836952),(945,9335106449725059424416),(961,72241804197143180798927044),(962,76473192036146037067686053),(976,65289632116568881095712903),(977,711649014467035166),(990,9002984002601856114836),(991,4665489063924366747346849066451097),(1004,130857387704518),(1005,9335137992516784791700),(1017,1040449725718405270),(1018,7084373967159050666048),(1030,65289410679057909309161607),(1031,215421213909605470835264708637),(1042,65289410679062857581273238),(1043,72846304040972138493190279),(1053,75566866777478066511241399),(1054,5111771402567281864138860839272596),(1055,132506654916774),(1056,15302459433),(1057,887308094182588581),(1058,8449581680390435315848),(1059,9334917296341484306460),(1060,72846230253995844460683400),(1061,626468389012547896616468783240),(1062,604183654732200676539210301577),(1063,1040457421293019305),(1064,1135039063399170189),(1065,1040457422299799716),(1066,981897982155882520),(1067,8634089656273023344775),(1068,1040455772025577638),(1070,1040455772025577641),(1071,16108011593),(1072,5132046386041928847735396098187420),(1113,1540287703248683087),(1114,131956831862838),(1115,6936804533563372576901),(1116,188022327517206),(1117,6383316631413488566420),(1118,128655814025388),(1119,9335151512112632135867),(1120,9002880402216092672153),(1121,3383639),(1122,3383607),(1123,18740379517029239962648584),(1124,18740379584583234373206036),(1125,25691961310803128658108438),(1126,10330568524683647590420),(1127,5111763976437244051550882002862228),(1128,1071983720075550921),(1129,2810137),(1130,154487222845462),(1131,188022327238678),(1132,1396149973036736534),(1133,11437373172956055117855),(1134,139104060408021),(1135,8892344072204908527752),(1136,7969952822025367494789),(1137,1540278906014392345),(1138,8744567407048492089396),(1139,8744711522236567945300),(1140,1139546511787262172),(1141,68010047175512486482985096),(1142,73752924452056035795288233),(1143,8117540287063797440665),(1144,66497118743321304174854184),(1145,139102986404021),(1146,139102986444981),(1147,1139548160853319900),(1148,3210116319878463389716),(1149,391859901523591188),(1150,977365238222061640),(1151,977365238222078024),(1152,2548021),(1153,1139543212379611319),(1154,828762947891486870),(1155,828762948696793238),(1156,3416405),(1157,1139543212245663940),(1158,8006751703236677795904),(1159,2287643992259098345492),(1160,58035228545009892223819799),(1161,8523368657784919367830),(1162,73752777004220180550230217),(1163,139104597409980),(1164,125359358795872),(1165,1085498367449768141),(1166,9113790554088039424148),(1167,1139541563313414316),(1168,6825997952931338715164),(1169,8892199941622327484576),(1170,8892344074404938457248),(1171,8006589573650897764380),(1172,1387138925356941332),(1173,1139543212245614780),(1174,139104060145843),(1175,8855126288044705611828),(1176,13422600227),(1177,9002857885867424587923),(1178,9002970478057333629075),(1179,8892199942722308997289),(1180,968384434159108228),(1181,132506990280879),(1182,1139543212245254319),(1183,1139548159443902652),(1184,9335178535359059861685),(1185,1139548159443738805),(1186,869295894964723865),(1187,1860034479021023257),(1188,9076901584935490994326),(1189,76473782561669116780339374),(1190,855785096552530070),(1191,8633945524590595145900),(1192,128657961615495),(1193,1139548159443640477),(1194,76473561155696537263022254),(1195,869295894964731967),(1196,9335025395928627650708),(1197,972890232944377992),(1198,1053947328648847525),(1199,3416373),(1200,1139543210634739869),(1201,2793781),(1202,1535756613347213332),(1203,25692699239112873404039188),(1204,131956697399320),(1205,139102516584605),(1206,571989054014914226403918659716),(1207,7010591510958125162646),(1208,128655679742124),(1209,7895931627206777421888),(1210,8892199939422498881672),(1211,5111771402567392544603303096582292),(1212,725165861937872960),(1213,8302007727800557535380),(1214,74357461130824696754151574),(1215,1139543212849668272),(1216,15384967400829514850324),(1217,139103322153148),(1218,8523301086745796616327),(1219,1139548159779184797),(1220,1085498366040318149),(1221,70730462455180858096132256),(1222,8892159400978538594440),(1223,869294245496037512),(1224,8892199942722040438944),(1225,1139543210835943593),(1226,7969862734086948462728),(1227,8892402601405999030408),(1228,8892199939422498898056),(1229,9334921797191997825177),(1230,7969952819276588228756),(1231,65289410679057909577621637),(1232,1031448573777617060),(1233,74357940935341591244529842),(1234,1387154318989631508),(1235,5829855722268025618455),(1236,1387141674270367780),(1237,623995533130319274531454812356),(1238,8744585450038398099592),(1239,76171182140342292813521032),(1240,1139539361270243502),(1241,9335151505515361181892),(1242,1139536614974398628),(1243,1396149973036736550),(1244,1139539361270186141),(1245,8633945522391034986656),(1246,76473413523137769741950997),(1247,26297162157928486757777430),(1248,1053942930132549804),(1249,12544222866021097578525),(1250,7121289991998519304352),(1251,869299193499615293),(1252,188022327517254),(1253,8892402620099441590445),(1254,132507124760749),(1255,76171219038350535487520972),(1256,833265998501306502),(1257,16845750444),(1258,3210048751039504760857),(1259,3579060201952221798408),(1260,8117414155484147056661),(1261,810733700538114069),(1262,10330361346455935041553),(1263,9335178535360200933549),(1264,9002857885867559002276),(1265,8634116660276118233255),(1266,11363577185613537116185),(1267,1053948428361834670),(1268,9003002020299101733012),(1269,1387155418031349785),(1270,1139536614974136484),(1271,2793753),(1272,65289410679070554162667655),(1273,1076488966621315244),(1274,1080994217999245484),(1275,26297272838392927807021076),(1276,8523427203479959412905),(1277,1126035162746331319),(1278,27808430166941764950343700),(1279,1531332181376016466),(1280,9224227824150620070042),(1281,11437373174605322436639),(1282,139104731644094),(1283,6715326459403781218327),(1284,1031448573777313925),(1285,8523260544995784310824),(1286,65289410679062857581273236),(1287,26296534923593984560586772),(1288,9002984003701568995476),(1289,132507124736176),(1290,70729281746453355025399953),(1291,76473192198282221259759776),(1292,8633945524590595014801),(1293,76473782561672415852331212),(1294,12544348966810663755796),(1295,1076488969305669804),(1296,594283459296003503592200994960),(1297,972895730301067411),(1298,70729281750956954652770452),(1299,414379000178327572),(1300,869298644079460476),(1301,1053948428361777309),(1302,73752887558569537844977832),(1303,8301904131263823216797),(1304,1085498367919382704),(1305,1085494518890438832),(1306,1535775307192647702),(1307,65288783413198209519108231),(1308,604180027954741832651149353093),(1309,8892199942722040488096),(1310,70729281719431207169818781),(1311,8302025743848334500000),(1312,76472859972221516542845076),(1313,47834460610580),(1314,8523224525001905701000),(1315,6973698017312745226376),(1316,7969822190145161576581),(1317,74356059178275094828277920),(1318,8744625989032852431008),(1319,1085494519158989001),(1320,1108012517093335079),(1321,8523251547150365376687),(1322,626473226745152854673090322567),(1323,7121271975400449630368),(1324,1080983771162443888),(1325,869295895434641574),(1326,846777897163235461),(1327,131951596904472),(1328,15436677161),(1329,8892362091551220146345),(1330,9224471044921998409852),(1331,1108012517093875847),(1332,7969952822025031950489),(1333,9003042556540749947013),(1334,1022420481855627428),(1335,127008761233574),(1336,8744770119615701950624),(1337,1022418282630906004),(1338,968391031027835033),(1339,1126035159524974767),(1340,8633945521840205308057),(1341,1085498367181136048),(1342,72846414577303799280869536),(1343,134706147893431),(1344,131956697071657),(1345,16107995177),(1346,8892199939423304261792),(1347,8855256897381701705751),(1348,8449437547608159715461),(1349,72846414748449931640176675),(1351,1085498367181185200),(1352,8523251547150365401238),(1353,8523368653936024158343),(1354,963870386419851397),(1356,106115154485398),(1357,10330415389101976133654),(1358,7859218307238809895077),(1359,534854480019716593410305753235),(1360,8892344072204908544136),(1361,70730462351584870983368863),(1362,954848893111279751),(1363,12544348967910376710164),(1364,76473561115161943271424148),(1365,131953475952692),(1366,1139539361538744494),(1367,12544348966810663952413),(1368,1135011022027219100),(1369,73752924434039987212812435),(1370,74357461171360942093951151),(1371,1108016365720871110),(1372,73752444949314401467441285),(1373,72846304040972138493051015),(1374,16913399873),(1375,16107765801),(1376,9297978755151536250903),(1377,8486322015906839584791),(1378,841875397895834087070221615124),(1379,7896021713497137275014),(1380,8633904989444767056022),(1381,132506990731440),(1382,7859141737249454235781),(1384,131956697628724),(1385,131956697645110),(1386,15302459505),(1387,125358554284116),(1388,138554573095036),(1389,131956697890900),(1390,16108011621),(1391,544758907138954721986444574852),(1392,76473413554725100480798930),(1393,125357748813876),(1394,138553767559292),(1395,72846414748440585120850056),(1396,8892371100948759969961),(1397,9076870067985174683817),(1398,1085494519158726825),(1399,869295894964854944),(1400,76473192180267822750294161),(1401,9002857885867424759941),(1402,626468390451434468412533047456),(1403,9003074083391570354377),(1404,27808430103891370167140360),(1405,1080994217999442085),(1406,626472320050855719688268611765),(1407,626471412766105104374633504936),(1408,9261373529272213880982),(1409,1040457421494231175),(1410,106115690315806),(1411,9002880406064719110308),(1412,1396161518378606614),(1413,227806659189820762165157765140),(1414,1139544860908814523),(1415,64382716314351885700243604),(1416,65289669037080275546341511),(1417,9335178535360200810684),(1418,1139528917520589001),(1419,981897982156210240),(1420,11437229051169969717255),(1421,1085498366040023185),(1422,11437260579116744433689),(1423,1135030266232406172),(1424,9076879066384309289001),(1425,1139544862318100653),(1426,76473561187229431571669180),(1427,7121235938906178003079),(1428,9002880406064719110292),(1429,1139542110049312935),(1430,869298093987979409),(1431,869298644079050780),(1432,1139516820879220884),(1433,138552894521374),(1434,132506654998704),(1435,139104060186805),(1436,1139516820879220900),(1437,869298094525046960),(1438,9335043396581295685780),(1439,134702322122836),(1440,8449581680390569533588),(1441,1085494518957662409),(1442,108312969494662),(1443,8634103167071704154212),(1444,1026920227353051177),(1445,8375835238141846462665),(1446,76170185763930494244798588),(1447,8892371093252916830377),(1448,1085496166010273969),(1449,116561118240852),(1450,16913006689),(1451,11437229051169768464409),(1452,869295895434543254),(1453,139104395632813),(1454,1139544860976062652),(1455,604180029024783576821882994820),(1456,70730204196258027646017668),(1457,9076883578784056795311),(1458,981902380337037398),(1459,125358687567913),(1460,7969961829224622252167),(1461,65289853509026811628535944),(1462,9076883582632884445361),(1463,132506654974128),(1464,9076883580433659961537),(1465,9335065929974743187652),(1466,604183655912936430039030988932),(1467,604183655912936430039031259283),(1468,8449581680389965119635),(1469,9076883578782177681574),(1470,626473226745224937558177652910),(1471,70730204155725630730969234),(1472,70730573144651400432124101),(1473,76473634974205726409818293),(1474,9335137997463043432629),(1475,9261364504478491115668),(1476,40546342511579268454713288889388671144),(1477,75869171848198141246824608),(1478,7859209291241918349444),(1479,968391031363379333),(1480,68916741666347340694356100),(1481,74357461319984127709347974),(1482,594278926672802243065335120008),(1483,972891882211819653),(1484,1139544860909002940),(1485,73752444949314404689027219),(1486,4949474975446266472429117605224483),(1487,1126035162947633327),(1488,139104395894989),(1489,1126035162947510431),(1490,7895918079571503816727),(1491,139104060448981),(1492,7859141737249454194841),(1493,1067478469435760772),(1494,7969880750134456926341),(1496,74355948497810652570968233),(1497,981886983952621719),(1498,981902380739747991),(1499,75566940604988956750626990),(1500,126458200121478),(1501,65289410679069454651039877),(1502,131952670646312),(1503,995343352109121556),(1504,105564391579688),(1505,9335178535359395365025),(1506,995377437104316438),(1507,74356059178275094828277929),(1508,76473450475217251330351264),(1509,14020088505352483135548),(1511,1085496168560468145),(1512,1085493418237993136),(1513,138549740183592),(1514,131956697530408),(1515,626472017819405322929472782520),(1517,7785431306752970793092),(1518,72846414577305998371233952),(1519,1540278907021221919),(1520,126457260343336),(1521,7969822190145161560199),(1522,73752924488084832814137492),(1523,7121298999747529646233),(1524,7859159753297432559764),(1525,9003096601389706944685),(1526,131952670220328),(1527,1099008066954502308),(1528,9076770979996407218326),(1529,131957436235950),(1530,16107151395),(1531,1035923583082487959),(1532,12885696547),(1533,4989943235330579381132507864924200),(1534,16106922019),(1535,9334876759545986883717),(1536,138549740314664),(1537,73752924618709015365042377),(1538,1035925232349929606),(1539,1139540463198052540),(1540,1085497267669508272),(1541,12617964804669589348377),(1542,8892303534860459868296),(1543,8449478083853298245780),(1545,9003002018649834406021),(1546,529893651406141811864989008023),(1547,815235655193903139),(1549,73751743860435318383739014),(1555,1535760461839351828),(1556,29319587441475446460792861),(1557,8043649699386536173714),(1558,8302025742199402438809),(1562,8117540287063193264261),(1569,9076870067985174880457),(1572,8449455562006065258644),(1579,65289115531152180200521876),(1580,65289410679062857111486612),(1581,74357719596934550607175845),(1582,9335137998565105508521),(1583,1139548160517775580),(1591,11363577188362316300317),(1592,8449437547607555735699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970120,get4 s1970120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec3e382d70f9d 0x1f34336866b0cd2 0x4400586d885af 0x14743e34a8d92a2) (w 0x245a567c66b152f 0x16ac5f74baf8b62 0x161c3e487cb039a 0xaea5e6c61f0b22)) (q (w 0x16f432b4bd98c2e 0x305c60d4c118a02 0x209c1fc8c199362 0x1f3c22a80670a86) (w 0x16042c687c10f96 0x307630f87cd0b22 0x29cc53680671095 0x16ac5e685610f82))) (q (q (w 0x212e0e6861f0f9a 0x15940f681f31831 0x1f2c033854b043e 0x1f3c2cb85850f82) (w 0x30743e481cd1096 0x306a425c61f0f9a 0x305c2af85c91362 0x152c41385ab0bca)) (q (w 0x1f2c3e487cf08aa 0x16242c985990f82 0x1f3442587b50b36 0x4436c484b8c3e) (w 0x8d260cc00b001e 0xaac0e885c9117e 0x152c2d585610bca 0x1f043e587c908aa)))) (q (q (q (w 0x166c2c485930f9e 0x212c17487b50b32 0x1f3a425c61f0f9a 0x166c3da8597179a) (w 0x130460ec7c1179b 0x37c3e2484b9096 0x6ec0dc851d058e 0x308628e87c4983f)) (q (w 0x1de40c680a5119a 0x1b1c34b863b130e 0x1ee44258757183e 0x15c55d4c2381f2) (w 0x1ed43e587cf0db2 0x164c2c0858d016e 0x11a45c787c91552 0x12ec27e861f02ee))) (q (q (w 0x27c22f8aa882ef 0x15140bc810d0936 0x27e43e44abb89fa 0x16142c687b50f96) (w 0x2aec22a87cf0b32 0x12ec0bb87c501be 0x1b1c37d86970c3e 0x1ee44258757183e)) (q (w 0x308c3e1817781f2 0xb9447649f9983a 0x5dc3e048ed8f6a 0x27cc2f64177979a) (w 0x144422a85b306fa 0x16343da87cf05ca 0x2f343e087cd0b26 0x250431f83290cb6))))) (q (q (q (q (w 0x27ce4fc87bb0c3e 0x16ac3e7859911d9 0x196c30889f30f92 0x1eec194861f1282) (w 0x7b410d48ed93f2 0x73425082350a22 0x16143da87cb05ca 0x16ac2dc87cf0b32)) (q (w 0x2506194861f0f9a 0x16643e782731811 0x7440e682350f6a 0x195c306863f0ac2) (w 0xca430f87cd1282 0x2f343e089f90f76 0xcfc58587989283 0x248c1be8179034a))) (q (q (w 0x1ed43e782e504fe 0x25043e485930b1a 0x13742828779014a 0xca40bb87c311da) (w 0x3e43dc89f90f76 0xb1a07cc84b0eae 0x7444f6417781be 0x23b60ce837e9097)) (q (w 0x250623484b11681 0x6e45ab852d0f31 0x164c3e449f38376 0xca417281550f6a) (w 0x19cc33787bb0f9e 0x27e607c87c70c76 0x171455dc6291409 0x55413f8b889617)))) (q (q (q (w 0x187c3e6832906fa 0x18ec3e68b8513f2 0x2ff407c87c717f2 0x86a07cc0f90f8e) (w 0x9742b449f9838a 0x2e3e21183b09713 0x6f40dd84610d5d 0xc0e07c83028d5f)) (q (w 0x3a5cecc171739 0x128411a4bcd8876 0x15840f685af13ce 0x152c17281cd0436) (w 0x1f243da827f0c46 0x165c2c8859b0f9e 0x2fe618187bb0f9a 0x1ed25bdc1ed16f5))) (q (q (w 0x30c5874c178b26 0x17143994c1d8362 0x2e4e3148b92983f 0x1f443e6866b1515) (w 0x1f0418187bb01f2 0x11b454f4a8b97f2 0x1f445458bf4953f 0xc642504a8b81f2)) (q (w 0x2e725fcc2e50c46 0x1eec172862300a6 0x29ac36c4b9d8606 0xdc3118ab314e6) (w 0x2fe4288821b0446 0xc0c3dd82e50f9a 0x16a45e54a6b839a 0x24243978563143a)))))) (q (q (q (q (q (w 0x44c57c86950732 0x1f04032873f0316 0x1de418584ed0b0e 0x2dc3e180b3056e) (w 0x27c00e86d9052e 0xdc5ce875714d6 0x1444111821b0086 0x1f3417281cd17f2)) (q (w 0xc0c3dd80f90fa2 0x3e63118a8b0f96 0x3e4181c5890f69 0x1f2207cca8b0f96) (w 0x1f2c07c872f8b02 0x22f451d40f99516 0x28765ee8a8513ce 0xf3a4c8c3531321))) (q (q (w 0xb5a51dc577086e 0xc443db42d785c2 0xe8c249431181f2 0x28ec42e4a6b8c42) (w 0x13fc0d685449477 0xf6a545c4550976 0x192c15043db8b96 0x2ace16387b88c97)) (q (w 0x15dc22381f3079d 0x17145e785ed0fb2 0x152c33687bb0c52 0x16443e587b50f92) (w 0x1f343e085870b36 0x2be633587c7092e 0x1e0c2c083a30f91 0x1ed25cec5c50f96)))) (q (q (q (w 0x17b413f8bcf0676 0x1f3433687bb173a 0x1f1c22a87c3092e 0x2be425d8af90cd6) (w 0x2fd43e1866b0f8e 0x6ec0dc81768677 0x2be629287c682ef 0xb1c07187990cd6)) (q (w 0x1aba5cec1bb0372 0x2e74362895f0c96 0x3e43db81b70376 0xa64168464b8676) (w 0x1eec18582d68d5f 0x6dc0dd83110542 0x192c3dc80f90f6e 0x25e453c87ba85af))) (q (q (w 0x2abc33587790cda 0x1f3416b86bf0de2 0x1ee423080f90f6e 0x11ea16bc33b0c96) (w 0x1afc38d86f10c92 0x1d5c05489eb0d6e 0x6ec19d846105ae 0xb5e07c87b7037a)) (q (w 0xc4633989030f75 0x17141af83ff0bd9 0x1f1c22a87cd1616 0x1f043e587cf0622) (w 0x1f442c885810b1a 0x23140bb87b905ae 0xe6c36a86b48677 0x19542d587cf0b2e))))) (q (q (q (q (w 0x89400087c90c36 0x305a000c6350fa2 0x106426580010676 0x2a423d847d09ba) (w 0x6f40dd871b05ae 0x89623080f90f6e 0x157c19dc4dd13fd 0x186c2d5854b0caa)) (q (w 0x16243e487cf0f96 0xb0a1ffc5930b32 0x1f42324c7b9067e 0x1c6c31a82d707fe) (w 0x192e23081bd0376 0x1eec3dc8369136d 0x1edc0dc82eb05c6 0x2f9c3dd46b581f2))) (q (q (w 0x1b56185833f06d2 0x266c0d389c50a21 0x4fc3e749038f9a 0x1edc4e1866f0ef2) (w 0xdfa4dbc2eb01f2 0xbac19789030c92 0x249626089248c93 0x16344e2c7c10f9e)) (q (w 0x106426580010b22 0x2ac23d847d09ba 0x1f1c0d886490ef2 0x1f4407c87b7136e) (w 0x19c26088de8c93 0x42c887c113ff 0x137420c84cb0732 0x14f2000c47b08fa)))) (q (q (q (w 0x16443e587c90b56 0x141449287c10b0e 0x405587790352 0x19c433987cf0f8e) (w 0x192c3da86490f76 0x231416b87d10f9a 0x1edc0de81bb0e36 0x8943ab846101f2)) (q (w 0x11ec05587788003 0x3e43db84dd0a0a 0x132e2608a0c844b 0x4a409280670985) (w 0x1ed431d83fe8c93 0x166c4e243ff936e 0xc04288464b8b32 0x1ed4175899b06fe))) (q (q (w 0x1f1c11281650c96 0x5963e681a707fe 0x6a43e489251261 0x1f1c31d8155044a) (w 0x89633886730f9e 0x89404f81650f75 0x1d5c055830b0ef2 0x1adc4f582a50542)) (q (w 0x1f440db81bb0002 0x3e43db846105ae 0x1f3c0aa87c88003 0x1f220b2c5990b26) (w 0x5540d484cb1262 0x19c433987cf0f8e 0xb0c3dc89030f76 0x5943da86b50daa))))))) (q (q (q (q (q (q (w 0x27c055830b0ef2 0x27ac15282a10eae 0x3e43db81b70376 0x1b24345871b0c6a) (w 0x6ec00086f30dd2 0x118416b87d1037a 0x1de428286588003 0xa9415080ab0616)) (q (w 0x3e43db81b70376 0x1964285877882cb 0x89617588ec837b 0x2be21ffc50b0cb1) (w 0xb1c07187990ce6 0x306231ac1bb0372 0x15140a385230a32 0x192e3e684bd09fa))) (q (q (w 0x55435ac5cd1559 0x19bc3e7863b048a 0x192c3e382458f9a 0x1e6431a87bb033a) (w 0x6ec0dc82c701c6 0xb5c3e880010f86 0x192e58587ca8c6b 0x1f242c685810f9e)) (q (w 0xcfc16b87d10c6a 0x2aa2161c7570586 0x187425e84fd1732 0x160445e864a8c6b) (w 0x91448b87c90b66 0x19cc3dd866f0f9e 0x27c18586350f8e 0x1b144af89290542)))) (q (q (q (w 0x6dc3e681bb0586 0x1f4400087c30c3a 0x1d5c07c87b705ae 0x18b41a98bd68587) (w 0x1eec33782e10f9e 0x1874325c7cd0ce6 0xb5c3e880010f86 0x1b5616187b90eae)) (q (w 0x6c43ccc4310a89 0xc3c21187bb001e 0x18f436c877916e6 0x30405e80b10c1e) (w 0xc2c31a8c070cb2 0x187407c87b70f9a 0x2a3231ac4fd097a 0x1f3a476c5170f9a))) (q (q (w 0x16dc2d887c90b1a 0x92448f843b11da 0x18743e6835511ba 0x1b543e388ed89fa) (w 0x43e182d70fa2 0x1512161c2c30f72 0xaca36ac4550976 0x23b43dc42b38c62)) (q (w 0xa8435b88c502ee 0x6ec27e83550616 0x43e1861d036e 0x3e43db82d70fa2) (w 0x16043e548ed8586 0x1f3c12285c50f92 0x19bc3168353140a 0x5dc33987b90f76))))) (q (q (q (q (w 0xb5c3e886b7118a 0x5de47687c70586 0xa84051830b0379 0xb0c31d8177054a) (w 0x1f0c30e81b70376 0x1edc16b87d10002 0xd4c502400181f2 0x6f632587c682ef)) (q (w 0x2a5a161c96308f5 0xb5e00087c50ce6 0x1f2a325c7cd1831 0x16342c087cf1686) (w 0x2aca476c0010f8a 0x1f02481c0d701ee 0x1f242ff859111da 0x1741fa48ed8c36))) (q (q (w 0x3ac24a4931874e 0x256c2378bcc892b 0x1b6407a8a671226 0xf142ba8931092a) (w 0x1f143e6862f0a96 0x6e448149138002 0x240e00087c50376 0x43e2866f152d)) (q (w 0x1f024e2c7cf136f 0x164c2cd87c91226 0x2f240d881bc9227 0x271447687cd05c2) (w 0x283619f8b0a837b 0x1b6425684350021 0x11a424787bd09ea 0x4ac3e1805300b6)))) (q (q (q (w 0x2834487809f0156 0xbac13f899b0ef2 0x6e431789130f6a 0x3e43db81b70f9a) (w 0x271447680010f8a 0xeca36cc1bd0f72 0x12443de87c7048a 0x19c02d81b108d2)) (q (w 0x2ac09581290f86 0x1f1407c87b7013e 0x266c3bc88ed0002 0x244e17589c504fe) (w 0x243c19f862b17ad 0x1f340dc82eb1226 0x1f1407c87b7036e 0x1ee44e288ed0002))) (q (q (w 0x2ebc32541bd837a 0x17342e58527155a 0x43e287cd140a 0x1f2c0de83028c97) (w 0xb5c3dd41bd8db2 0x2c9432541bd837a 0x1f3433987bb0c56 0x290216bc0010f8a)) (q (w 0x18fc31e87791766 0x18d43e181650156 0x27c18582d70f8e 0x1b144af82a50542) (w 0x27140de80f11206 0x1f140db81bb11da 0x59607c87b70002 0x1eec12285910f91)))))) (q (q (q (q (q (w 0x1f0425b87c70ce6 0x43e281650972 0x6f601583b082cb 0xc2c3e1861d07fd) (w 0x6dc0dd82a113d6 0x1ed216bc0f90f6e 0x164c3e787c1169e 0x43e2858d0b22)) (q (w 0xffe0008c208607 0x1eec3e582450e5d 0xffc3e386730622 0xb5a188c9b70f9e) (w 0x1ee431d89f31202 0x1d5c00087c50622 0x11442f742d782ca 0x10c36043118b62))) (q (q (w 0x1f242d58aca8c6b 0xa042c385910f96 0x1343e7873f0f6a 0x63c089866f0096) (w 0x6ec15286bf0d2e 0xb5c3bc80a3036e 0xffc3e380f90f6e 0x1ee2025c1650eae)) (q (w 0xcfc3e4890f0606 0x1f140dc8b0b149e 0x28c02587c10002 0x3e43db82d70ef2) (w 0x12e0b28757036e 0x1f2433982450f75 0x1f1c02587cb0b02 0xffc3e38bfd07fe)))) (q (q (q (w 0x13619789608097 0x1f14567804b0fa1 0x52c3b040018002 0x3e61c784148097) (w 0x1222089c42b10a1 0x12fc2a9414b8842 0x6de31282f082cb 0x12520dcc4bb1695)) (q (w 0x12ec42441bb8972 0xa062608826848b 0x300a16bc2831659 0x10740a342f18c42) (w 0xc0e30d88be828f 0x14521c7c4c10e1d 0x188c25043ff8962 0x1226174855c882b))) (q (q (w 0x203a24ac4f50e69 0x18945bb44a182fe 0x154e2cc8b208a2b 0x29f211fc40f047d) (w 0x17ec57e455d85b6 0x1b060618ade8c97 0x2bfa36cc62916e1 0x9b436f470f8c3e)) (q (w 0x1cbe3188ab48dbf 0x35239ac61f16f9 0x1222068c0d10012 0x11b428a40d5852e) (w 0x145620486d88913 0x2e4236cc35f0e5d 0x2262397c3f50052 0x2ce239fc5890b26))))) (q (q (q (q (w 0x445bf4757838a 0x1de65308be08ec3 0x19e23dac0d71171 0x258c15346798002) (w 0x1374185847b0f6f 0x254a3dcc6550cae 0x196a3ddc63d09f2 0x230c12b47c18846)) (q (w 0x234c45c4257918a 0x14c1ca47c3821a 0x1f1630b801f109a 0x2d1a3e3c0df021d) (w 0x18b430c47c9913a 0xccc32d47cb8c76 0x14043e447cd8b66 0x145c3e447cf89e2))) (q (q (w 0x14843e786550b62 0x7bc10f47cf8c76 0x32c5c647d180a6 0x124c1ef848e901f) (w 0x137c23c4827901e 0x434186790802 0x38414882c69093 0x22fe174864890a3)) (q (w 0x234e07580af0251 0x30c31286d71751 0x12f40d8812e8daf 0x18944bb8c1291db) (w 0x72c15a83270652 0xb9c56686170186 0x244e13186669207 0x244c4f385a30ccd)))) (q (q (q (w 0x16c1b7837b0432 0x72c15a86110c16 0x254e1738acd0186 0x279c28882630431) (w 0x182c33349b78b46 0xd6414a89b70c22 0xad45668293152a 0x12cc4a981250396)) (q (w 0xb9c061805b1206 0x254e28984929207 0x26de20284110722 0x22ba4e2c3b30925) (w 0x19bc45849eb8cd6 0x283633788ac93e7 0x2b5444f859110e1 0x27ce33589f29483))) (q (q (w 0x19ac527c8af1439 0x46c19482e713e6 0x7ac3358a2894f3 0x14c092837b0432) (w 0x73415d8617136e 0xb9c061862501aa 0x29e419383291206 0x4941bd822294fb)) (q (w 0x185c14b89b700a6 0xb9c06186250576 0x2a3619383291206 0x1f14092836f0ccd) (w 0x144c249860908da 0x168c20484130766 0xb9c06186250b4e 0x2a5e1938329097e)))))))) (q (q (q (q (q (q (q (w 0xe54554c1eb164d 0x101c26689c49567 0x2aa44db4ab58a62 0xc9c19486251566) (w 0x240c54b851113ce 0x29e453e8a8d0632 0x134c4e24aa98186 0x11b43428145080e)) (q (w 0x4940ce8aa9138b 0x240c17380c30c4a 0x29e41938319097e 0x18944e2412594fa) (w 0x18943e289b6938b 0xecc4a947c58186 0x1f1408389c492a7 0x1444092812300a6))) (q (q (w 0x29e453e8a8d152e 0xc941948319064e 0x12fc48182e70186 0x8c4136894e824b) (w 0xb9c06182b5038a 0x27145068234938b 0x71431282b9052a 0xb9c0618125056a)) (q (w 0x16843358a64938b 0x49417382b90c22 0x254a506c6250186 0x253a4a9c403081a) (w 0x7144e2827f141a 0xb9c0618125056a 0xdf444988bc824b 0xad414a81c50a22)))) (q (q (q (w 0xb9c06186250572 0x14c24e2c1251126 0x1864333846b0bae 0x254e4a98ab4941b) (w 0x254c30786131419 0x279c19383290c4a 0x28343048952941b 0x30c3128a8d0552)) (q (w 0xc9c25984bf1206 0xdbc09288930652 0x862154c11b138a 0x734395895383d6) (w 0xb9c09182a901aa 0xc6428889e71206 0x26ec0928893138a 0xc64288832505ce))) (q (q (w 0x3560928893138a 0xc642888325020d 0x224c4e280d5033a 0x225206ac2e7024a) (w 0x4962e681078cd2 0xb9c1108b270f89 0x73419383291206 0xdec10a812e8553)) (q (w 0xaa403384888f8b 0x3543e281cd0442 0x2e52154c0c305ce 0x254c11a47c587a6) (w 0x26dc20980530a22 0xc9c30b8297107a 0xaec19283290632 0xb9c0618625056a))))) (q (q (q (q (w 0x26da4a9c0d51206 0x1ccc3e249b7872a 0x103411a826303da 0x1224075883d0826) (w 0xca418c89b708da 0x7140e689030c4a 0x4bc0d78995040e 0x254c105812b007a)) (q (w 0x1f1606a82e70186 0xae460d8a75158d 0x4ac0ce803d0f8a 0x30c312820b025e) (w 0x1f164a980d505ce 0x104c28882e7129d 0x69c14a81c5107a 0x185c248839117c6))) (q (q (w 0xb9c15c829701aa 0x189406189531206 0x14c4cc85bd0cae 0xa5c3de84910722) (w 0x189415c86110c2e 0x35448182e70186 0x1f144a981c5039a 0x3564a987c50552)) (q (w 0x64639e81910eed 0x6440c081890e75 0x15fc2d18a1e8313 0x12bc5b941918c52) (w 0x15fe28b8b648553 0x122605b8c710911 0x1cee2ff86130925 0x1b8a037c00100dd)))) (q (q (q (w 0x434146e38002 0x19f6000867c8d07 0x1aca002c0010009 0x435646b38002) (w 0x1a0600086808d5b 0x14c2000c001044d 0x7bc1104227899a 0x1aa40f3477780a6)) (q (w 0x160440d4005800a 0x152c57546a99032 0x240e03382228f8b 0x110643984410ea1) (w 0x1caa4a7c0df0f85 0x224c008800b001e 0x16c422785e492a7 0x10063418400936f))) (q (q (w 0x24da4ddca2b145d 0x27161b387590e46 0x2c2c4e285830edd 0x1db41948771170a) (w 0x2716194863b02aa 0x2154290866f0ed5 0x245c47a8427099a 0x27143b983290c3e)) (q (w 0x28362d585ee938b 0x143a3e0c4210f81 0x287e32b865b0c7a 0x86a35ac6b51409) (w 0x1e22517c221003e 0x9240b44a658146 0x278c2be4a798496 0x2a361738bba94fb)))))) (q (q (q (q (q (w 0x61454bc0db0f85 0x8a411783389553 0x278616e89e09567 0x18bc0f983cd0af5) (w 0x2b240f489c0956b 0xc3c63749c1859e 0x19c433488389593 0x25f6318897c959b)) (q (w 0xe9406084bf0919 0x123400e83f0959f 0x37c1624ad5874a 0xd4c40f4adf851a) (w 0x1bcc3648adf15f3 0x19a44564afd867e 0x22b413f87ea95ff 0x2c962c685931643))) (q (q (w 0x18c049807902c1 0x2f8c09781290d9e 0x2ac3b88793133e 0x1024116809f0152) (w 0x1fac2cc88ac80c7 0x179203cc27d0506 0x267e2d085a308aa 0xfd449881f30721)) (q (w 0x22c24e83b70afa 0x132c033812d01ae 0x1ba457e88c30ee2 0x168c2d288d11112) (w 0x81c2fd85769263 0x11f41cc85630abe 0x1e44cf82891262 0x18c468888908c2)))) (q (q (q (w 0x168411885a3045a 0xdb41ba83710b4a 0x195a031cb25113a 0x1e62d085a70c36) (w 0x6f62af81bd0ac1 0x2bfc13f859b0fd5 0x1e4457806310de 0x18e1b68b25113a)) (q (w 0x16942d084090379 0x24c613f88ac837b 0x2bf62cd85971641 0x27aa3e2c6310f89) (w 0xdb4592889d00f2 0x103c204806312a6 0x188457b40638826 0xf3a03cc5a50b42))) (q (q (w 0x165c49844138072 0x15842af886f1086 0x2c9444e862100f2 0x1684116806310fa) (w 0x158a031c29f0b4a 0x15dc2ba820707be 0x24c62d285a10b46 0x157c10383df0af9)) (q (w 0x168c49885fb0ac2 0x15d21efc5a50b42 0xfa41f1855f0bf6 0x1fac2cc88ad0bca) (w 0x227457e886f07be 0x16942d085a3164a 0x24c63188aea87bf 0x18a4f5c27f15fd))))) (q (q (q (q (w 0x185c534406387be 0x30c5f182b91836 0x168c62d4aeb8c4a 0x1042ba4af78b4a) (w 0x12445a28afd8aee 0xae43058617052e 0x18942d285a3056a 0x16942d18afc95ff)) (q (w 0x2bf2596c60b15fb 0x2dc06586cf0c52 0xdc41b683df15fe 0x1b3a1efc063100a) (w 0x2bcc15c86190122 0x7ea57fc5a50b4e 0x8c42d1857713d6 0x201430f88af0b4a))) (q (q (w 0x2bf457f82c100c6 0x18c402837106da 0x2cb44f5c62915f2 0x23440de889c95f3) (w 0x180c2d285a3164a 0x22e20dec3df13d6 0xb1457fc6c70df6 0x15da596c0df164b)) (q (w 0x2fc15a8af703f6 0x6f44448b2d0ee2 0xa4c40f8af90d9e 0x27ac305828b052e) (w 0x18c40283df10fa 0xcfc2d282310b46 0x195a031c36d06e2 0x6f62d085a70c3e)))) (q (q (q (w 0xdb6096808b025d 0xdc607480f30d9d 0x2c821efc66f12a5 0x22944f5c5850b12) (w 0x60c088406380c6 0x2be6054810e95ef 0x1b3a590c699021d 0x2fdc1694b2d8162)) (q (w 0x3fc36b4b4785a2 0x1b5e06088ec81ff 0x1a5c54d4b4b80ba 0x22bc51481bc969f) (w 0x307406a41bd8462 0x2dde314866696e3 0x2dda5bec0df04ad 0x229403185a30b4e))) (q (q (w 0x2344437406393d6 0x1584421855e93d7 0x386070849a96ff 0x28da5c6c0b10725) (w 0x2c40954a37807a 0x11642f24b9581d6 0xa1414385a10b46 0xa160318231045a)) (q (w 0x20d414286731125 0x19cc41a428580c6 0xd942928892850f 0x168c2d38b770ce6) (w 0x169c30e865488b3 0x168c4984b998b42 0x2c2460549318b4a 0xaa623482a89613))))))) (q (q (q (q (q (q (w 0x13f430e84691825 0x2cb60608b2c973b 0x20d4119823108b1 0x8ce142893100c6) (w 0x21ba142c29305a1 0x16042c3889d00f2 0x267c2c3886e88b3 0x19cc3388893115a)) (q (w 0x8cc4528063106a 0x8ce01386ce80c7 0x1b3a5d4c60305a1 0x1a843564baf815a) (w 0x17ec30582b68d43 0x19c44cf88ac9767 0x2f2605e8128933f 0x168c2d3862d13f5))) (q (q (w 0x16842d185e693f7 0x9c0ea4bcb80c6 0x2f2e5e588ac979b 0x19f2366c61d0d99) (w 0x2e620f0c6ad03c2 0x317c44e467d89fa 0x37c513858d09ba 0x201440f88890152)) (q (w 0x21f40de89fb0a3a 0x22bc338867d106a 0x2f2c3b885a10b4e 0x234445245a79126) (w 0x19f62d285a30b0a 0x19bc5e586690b4d 0x1a0435345a79796 0x31c36141e783ce)))) (q (q (q (w 0x1a0628e8888818f 0x666456819910dd 0x16842d185990b36 0x662353c89300c6) (w 0x16842d185850b0e 0x88a0ccc89300c6 0x132c4c2836d0466 0x229403184c100ce)) (q (w 0xbac44981b10332 0x8ce35387eb0b4e 0x165c353c5e71159 0x168c11986ad90de) (w 0xf3a119c0630b42 0x224c2078497133e 0x1f6457e8233106a 0x66445285a50c52))) (q (q (w 0x66644986810b46 0x662119c0bb117d 0x19ac0de4287850e 0x1a063398198837b) (w 0x662361c4b918b1 0x169a0dec287037a 0x12e44124287965a 0x20960d38bc88ee3)) (q (w 0x224e2d380b9175d 0x16842d185990d4d 0x8cc2d348af80c6 0x243a119c1990a66) (w 0x207c0ee81bf12ae 0x14c3bb8b270446 0xbac031809f1126 0x201432485a7034e))))) (q (q (q (q (w 0x11dc29981a70466 0x22bc3f582eb0332 0x8ce34088350b4e 0x6fc49489fb103d) (w 0x1fac17580630446 0x1a2c05585a7115e 0x1e4c40289c30de6 0x8cc0de819908c2)) (q (w 0x8ce34088351112 0x116c2cb85e91159 0x1e4e030806710de 0x168c45787eb0466) (w 0x18c2d0840f0812 0x8ce0cc85330b4e 0x16242cd89eb1149 0x1a9a449c5a50b46))) (q (q (w 0x18c2d085a30cfa 0x16842d182330d5a 0x22bc3f5423380c6 0x73c2c0889c8cfb) (w 0x169c4988371114a 0x26fc1db87d886e3 0xdc440f81ff051a 0x77401e81bd100a)) (q (w 0x8c42d182210446 0x8cc06b80630b4a 0x1a0441a82eb08c2 0x19f43c9867d0b4e) (w 0x168420784090b46 0x66429985a700c6 0x22742c8886e837b 0x88c0ff81cf11a2)))) (q (q (q (w 0x1a0441a82eb145e 0x3ac3f586cf00b6 0x222444980f701ea 0x8c42d18233037a) (w 0x6f62d380630b4a 0x2c3c095819d0211 0x88c0ed82870012 0x12fc0338079130a)) (q (w 0x22944988063045a 0x20d406a82eb08b2 0x1fac0cc85330d02 0x169c0de887d115e) (w 0x18c2d085a30d5a 0x8241058b9480c7 0x18842af8561168a 0x15e44378591113a))) (q (q (w 0x18c55a84b311a2 0x116445288af0fd6 0x16942d381bd10fa 0x18e2d1840f0b42) (w 0x1e602280dd021d 0x22443c886e11151 0x1e543708abc81bb 0x187c3e7410f912a)) (q (w 0x1eca0ccc88f1142 0x1fc1e941bd8a4a 0x1fe1f980890872 0xfd41f984550989) (w 0x43e338810e8417 0x2254116c5250f61 0x37c45c42318ce2 0xa1e19488468467)))))) (q (q (q (q (q (w 0x2cc459c8027019d 0x102601e8a5a86e3 0x2022207c3290e1d 0x27143ba44398cd6) (w 0x15438e44598eb6 0x168628b88548af3 0x29ba2d1c3290709 0x19cc3f845a58a96)) (q (w 0x227c2d288a68b4f 0xb841a982d28b4b 0x1a0654c88228cfb 0x8d2353c1f90af5) (w 0x18c1698349069e 0x167c2ce871a8d5b 0x17142a587d88d9f 0x223c29287ac8e1f))) (q (q (w 0x1e4e30d83548e37 0x249233ec62d0cf9 0x18b416c47eb8352 0x207e5f98a04900b) (w 0x4a241ac1b10a89 0x18c48f484785c2 0x21f6031897090df 0x222643385050f0d)) (q (w 0x227a449c5ab0ac5 0x18c3ff88190aba 0x11f420c86788abb 0x2ab43c9489d88f6) (w 0x20da452c0630eea 0x22b641c88310dde 0x2962457c52f14b1 0xad245fc4f90a1a)))) (q (q (q (w 0x14143f5491f85ce 0x8e01181568fd7 0x15da0abc5c516ed 0x24c6314854b0b8a) (w 0x17924abc0f30e39 0x18342af4971886e 0x26fe47b8894933f 0x1ffc4008931100d)) (q (w 0x6c4512837e938b 0x7524f5c06305ce 0x152c2af49fb8b72 0x22f603188bc944b) (w 0x262a11ac0630469 0x18c1a5498b80c6 0x1e1603187848697 0x1cca398c0630e61))) (q (q (w 0x18c4dc473380c6 0xc7e031831e9373 0x279a4d5c0631355 0x18c51549e780c6) (w 0x285e0318a169457 0x28f24e7c063139d 0x18c4ae4a3d80c6 0x2a8e0318aa292bb)) (q (w 0x26c2556c0631559 0x18c50a49b180c6 0x2ad60318ae6942b 0x2bd2005c0630015) (w 0x18c13c4ae780c6 0x28660318a1884f3 0x3a4aac06312a9 0x18c008400f80c6))))) (q (q (q (q (w 0x254603189508023 0x1cd257ac06316d9 0x18c5c0473580c6 0x2c3e0318b8295fb) (w 0x2d42596c06317ad 0x18c50e4b5180c6 0x2db60318b84943b 0x1d8a5c0c063179d)) (q (w 0x18c5b0476380c6 0x2bc60318af096c3 0x14424a5c0631295 0x18c29e451180c6) (w 0x215e03188568a7b 0x307a3b0c0630ec1 0x18c4dd4b8380c6 0x29f60318a7c9377))) (q (q (w 0x1ad24f1c06313c5 0x18c4e046b580c6 0x39e073871c80c7 0x18b41a98a4b168d) (w 0x2c39649c18526 0x2c00887249497 0x2d1e008871c8e4b 0x2c008800f0e4d)) (q (w 0x2e563358774970b 0x248a5ccc66b0f65 0x225a5d7c327035a 0xcc415a4bc98cd2) (w 0x28aa5e5c09f014a 0xd4c1c1837f04da 0x2a8a5e7c1ad05be 0x22f2542c27f150a)))) (q (q (q (w 0xe0c1c28aa3864a 0x279c45e837e97af 0x2f5e5eb826d04ea 0x2f760e6862317c9) (w 0x22f25f0c1e913cd 0x3c5254be78b5e 0x9d445e4a4b8022 0x15825f9c37f070a)) (q (w 0x7fa5fac1c90b5e 0x88c10d8acb00a6 0x1ffc45e81c90b5e 0xd5c1a9827f05d6) (w 0x2ff6334871c97ef 0x300e0e485af0ac5 0x1b7e0e686df13cd 0x305e077836100c5))) (q (q (w 0xae43c282950a21 0x306630f8329056a 0x25145f9831d0a21 0x2db449b4c1d833a) (w 0x2c00886fe983f 0x22f428883828dff 0x2fcc196831d1843 0x307e1948c1e9847)) (q (w 0x3042612c1b11845 0x14444aa8bf90c7e 0x168c491826d0a92 0x14422a4c61f0652) (w 0x168e1c2837f0692 0xc74556851114ad 0x17ec48e49238b46 0xb440b88c14923b))))))))) (q (q (q (q (q (q (q (q (w 0x18c11a82990612 0x3c5a341718c5a 0x2a43fe4a578016 0x19c5504b478ed6) (w 0x16dc42a4c118982 0x1dcc0548806982b 0x1d4c055875a985f 0x2a43b64c3193b6)) (q (w 0xb8c2654c338ffe 0x2f5a61bc7ed10e2 0x1d7a61cc2e5035a 0x19b44174c3b8cda) (w 0x30fe336880a987b 0x121a620c66d0f01 0x1c62622c623039a 0xcac6104c478cda))) (q (q (w 0x8d2610cbf30636 0x874625c26f04ee 0x2a6e06d8a9a989b 0x278631181cd13c1) (w 0x5c2627c4590ebd 0xd4c1be826d04ea 0x1a06340880882e3 0x3146502843b0a61)) (q (w 0x2c5a031c87d00c5 0x9744d84c5389f2 0x113c4db86570bde 0x2c5a62ac61f0b62) (w 0x1e7c62cc5290a5e 0x312c2e685ea98b7 0x195c20e83211362 0x187c31d85b10caa)))) (q (q (q (w 0x4400780128caf 0x14bc5db4c5f8016 0x241c482861103e2 0x2812482c62d06c2) (w 0x2f925dbc6290ba6 0x13044754be5839a 0x14a4297895291d7 0x255e4ab882298c3)) (q (w 0x26fa631c01b1139 0x2c144a649bf8c76 0x244606d80d71222 0xe0a632c29b12f9) (w 0x179a633c35304ea 0x1bfa634c5c504ee 0x3c39246ff801e 0x31ae1a482348e4b))) (q (q (w 0x25f2636c0a5154d 0x185442e4c6f8526 0x2ec15f4c7392fa 0xafe42e87268177) (w 0x29ea63ac1f10ab5 0x8d263bc27f0f06 0x14441114c798612 0xd2a63dc1cd17f2)) (q (w 0x896112838504ea 0x8621a5c34f18d5 0x27c2635c1eb00a6 0x29c3414c7d8982) (w 0xe5c15f46838142 0x23ae03388ea857f 0x23dc2d5861b133d 0x28bc0ed821a98ff))))) (q (q (q (q (w 0x25b64b68c729903 0x21cc438813f0f0d 0x8e40e1413f9052 0x13b418a86ec9907) (w 0x44c01646ed955e 0x1daa642c563005b 0x279a643c78d014a 0xfca5e3c293178e)) (q (w 0x7244f64c8987a6 0x32362e485769917 0xe1e11a89d3070d 0x118423e89ef1199) (w 0x323e137822293df 0x17aa648c207056d 0x194c1378c938b9e 0x16ac2b04c959362))) (q (q (w 0x32662dc8234992f 0x152264dc9ed0469 0xf2439745498362 0x27fc32b83b4993b) (w 0x10545368c9a993f 0x87c11182591362 0x32860e680671937 0x328e02d80530e39)) (q (w 0x326a652cb8f0ac1 0x2c8437e4c9b839a 0x2940c689ee9643 0x15840148b8e93df) (w 0x182c15d8b8f8aca 0x15c23f4ca78c0e 0xa540e2823488ff 0xe42654c2b9056a)))) (q (q (q (w 0x425f2cbe518e2 0x286a655c4f30a06 0x111c64a4cad889a 0x2a5654a8bac992b) (w 0x2eb62e6826f14f5 0x32be2d6839f0ac5 0x109c658c4cd0a1d 0x303c5368b8e9967)) (q (w 0x303e2e6873294db 0x3a65aca2b0656 0x14045254cb78786 0x3b40734cb989e2) (w 0xfe421783d281cf 0x6a43ca40ed87ea 0x30de04f8c2f186e 0x32ee0e783a70ac5))) (q (q (w 0x32ea65ec8d70545 0xb60e783a7005a 0x197435b88c31171 0x181c2b24cbf81be) (w 0x9640ff4cc18bf6 0x2661c223043e 0xb7c5ac400184a2 0x30444c589fe96b3)) (q (w 0x8a44824cc588aa 0x1512482c2e300c6 0x5ec4fe4cc788a2 0x332e185865c9993) (w 0x432666c44f0bdd 0xedc1f94ccf830a 0xd044654cd18086 0x6b461048cb830a)))))) (q (q (q (q (q (w 0x2fce5158bf29843 0x334e0d38a2b0709 0xe0a5f9c1a717e5 0x69c5f9835704da) (w 0xef41dd840097e7 0xedc1cc88f88803 0x174c1b18a0491f3 0x183464b43638c52)) (q (w 0x2b2266ac61b11ee 0x325a66bc0ab0586 0x241448381c90c2a 0x3be30d80ef182e) (w 0x1baa482c87d18a1 0xc8e19189b91896 0x18f422384510ec1 0x23dc66a886118fe))) (q (q (w 0x260463182a6982f 0x1952631c95f1212 0x186c2db839f133e 0x271e19f89c6933f) (w 0xb7c491863b02e1 0x13940c789fc99b3 0x3376032822299b7 0x432032c06500fd)) (q (w 0x1404392407f8d26 0x36c6674cdf89e2 0x14a42978724999f 0x338e4dc865899c3) (w 0x332a629c50d18a5 0x137437e86590d16 0x2a42308a270936 0x339612d89549997)))) (q (q (q (w 0x199a673c1c11179 0x270a674c63b0876 0x27724b2c0ab12ca 0x2c8445c49dd832a) (w 0x33ae26687249643 0x245c1bf82411179 0x90619781a71336 0x22f2676c5c70af9)) (q (w 0x154423e4cef8b66 0x1bdc345890913ca 0x118406f88b90dfa 0x6943cd4cf18152) (w 0x2c2c677891699e7 0x33de2e385ec99eb 0x210c1d8832d0f81 0x16ac2af85610056))) (q (q (w 0xd2a421c54b0c36 0x69c05d4307860e 0xdfc18383848177 0x33e612c857c860f) (w 0x186c2af89fb0ac9 0x2c2c67785e693f7 0x159267dcb810b8a 0xec267ec3a703a6)) (q (w 0x34060e98cff8f82 0x2552681c43f1325 0x84c13684870676 0x245a19dc61b0702) (w 0x229455684cd182a 0x22f455d8ce90ba6 0x16343b6861b0382 0x1dbc3148cfb0ee6))))) (q (q (q (q (w 0x11142f748a58c8e 0x18f45a8839f0ec2 0x21023b0c5610abe 0x223a60ac7dd1086) (w 0x2ab2682c7e30b26 0x2a0c5ea4d078b92 0x2f5655f87dc9507 0x34263bd85990f29)) (q (w 0x882685c2990ab5 0x18343b04d0d8a22 0x16ac30d81550606 0xd5467488be8ec3) (w 0x143437f48bf8c52 0x18a41aa8ce909f2 0x2a0c30d88bf0b32 0x2c1c889fa917f))) (q (q (w 0x33a4266800f0022 0xd5448b842719ce 0x2a0c30d854b0c52 0x2edc5564d0f99f6) (w 0x343c67d8a8319ce 0x12641db8c729a1f 0x289c46180d7150e 0x2ac27289c30dd2)) (q (w 0x126633784610f2a 0x31ce44a858d111d 0x2fcc61181b10932 0x2c9224cc2eb183a) (w 0x344e1468d1181c6 0x339c1aa84cd18a1 0x225268ac61b0c52 0x345268bc2eb184a)))) (q (q (q (w 0xbac60e8c230362 0x33ec24b84991a33 0x346e2e985768933 0x86c0ed854b0c52) (w 0x2ab428889e3145e 0xbac24c832d063a 0x24ea24cc29f1a1e 0x55418e8aad16a2)) (q (w 0x1664453893b8b56 0x18a68ec63b0e7e 0x2b0c29a88a71a06 0x289c381866f01ae) (w 0x224427289c31212 0x1e440bc81b10156 0xbac5f98c23183a 0x229424c8d1d0fce))) (q (q (w 0x164c3e9449988c2 0x16643b948a58ffe 0x16643e94d038eb2 0x278c10d4d1f900e) (w 0x2fe40e68c8b0a22 0x1d844534d218a96 0x89a691c73f0b32 0x285c67481b1033a)) (q (w 0x2a0c673862911ea 0x285e68782e719f6 0x285c692cd1d0fcd 0x349e68c8ad0942f) (w 0x2ec47a8cb3122d 0x33ec693861f0a92 0x2ee175849708ee 0x328460f8add1131))))))) (q (q (q (q (q (q (w 0x1526175886b1002 0x278c3fb80670441 0xcb418e83290a22 0x285c17585490176) (w 0x191c24b8499189e 0x157c1948d008177 0x152c2d588430ac2 0x1de43f687e50c36)) (q (w 0x73c67f855e8933 0x186c2a58c970b56 0x290468c87728a93 0x116a421c49719f6) (w 0x6c40d7841d0866 0x24ac1c285ef0bce 0x226413f82eb0b56 0x1264421885f0ede))) (q (q (w 0xf542cd85970b22 0x2c9c1e7443388ee 0x29f42d5842f0eda 0x2ab42e485ed0bce) (w 0xc7419689e304fe 0xd2c07487309087 0xa344b28d168e63 0x1c7c0df87311042)) (q (w 0x1444517821b164e 0x1dcc3ca880705d6 0x118424b89e31086 0xca4197831d065a) (w 0x9fc49e8aac8e63 0x10cc398885f1132 0x166c2cb85910932 0x2ee23b80bb07aa)))) (q (q (q (w 0x10ce3f38599114d 0x1cc61d381cf090d 0x1db2421c25d0bb1 0x25963b287730ec2) (w 0x1f743f687610fc9 0x1e943b087ac942f 0x287c20e85ee99ff 0x24ae30d85ab1256)) (q (w 0x2ac0ee81bf121d 0x2fdc40c8d0d0446 0x2db41a9834d00ce 0xcfc49588690f1e) (w 0x266c1c2837d0362 0x243e175847704fe 0x14cc48b8cb306a9 0x227c68b8bf30c36))) (q (q (w 0x259450b82eb121e 0x16242c2858108ee 0x24843a9490f8176 0x343413185e69243) (w 0x19c55685ab1257 0x1e5409f878f0a22 0xcbc18e86470ef6 0x179c2d5888e827f)) (q (w 0x19c686826314f6 0x1aac1dd89c892cb 0x13ac27086770e6e 0x230c36786f108f6) (w 0x30a415186b70d7e 0x1d74490828d0156 0xc2c025864708c2 0x16142c4890f065e))))) (q (q (q (q (w 0x144449e43bb8176 0x1d643b9876d155a 0x24f43f244e1863a 0x24a42d5881889d7) (w 0x98c0f481bf0bce 0x1ba355cd0d0446 0x21b43d2815100e2 0x18403381890e8e)) (q (w 0x1a7446188b30d56 0x270c37986e90d16 0x2ac2c0846109ca 0x30944334061849e) (w 0x13ac60e806112ca 0x1862c0858916a2 0x13940f48a87144d 0x19c60e8d171a1a))) (q (q (w 0x2ab403088710fda 0x1624197831d0616 0x138409f80ab0b0a 0x1624487804b0776) (w 0x12e05d85810b0a 0x19c55685111255 0x1f4c34d880711ca 0x191c02587f70eb6)) (q (w 0x16244878329063a 0x161c05d85810b0a 0x22f45db404b8176 0xd2a030caad065a) (w 0x1154506406f8eae 0x5e406b87c280e3 0x206205dc92312de 0x4fe40888210ec2)))) (q (q (q (w 0x22544338761111d 0x21ac60a8abe8313 0x348a127c5890402 0x11dc14f824f1a1e) (w 0x2292127c5890402 0x8043fb88070ec2 0x339c45f43bb8b32 0x349467d889f0f2a)) (q (w 0x16642c98201014a 0xb6c18344e18b12 0x1834428813f0aba 0x1b244848943113a) (w 0x5e40238045040a 0x2c8437e86f709ba 0x118445c8a270f86 0x93c1dd85990b26))) (q (q (w 0x2a6409f40459486 0x138402280d701be 0x16642c9824f0776 0x11e6878d24808b) (w 0x8042c480450652 0x2c007870c808b 0xd2c5fd42058022 0x2cc41498cfd1096)) (q (w 0x1f542a5863105b6 0x187c3ee87e50866 0x22d46908ad2849f 0x1604692430785ca) (w 0x20021ddca1719f6 0x33ec40d44e199f6 0x5e454b8b0489d7 0x13ac16f892306fa)))))) (q (q (q (q (q (w 0x160427080a919e2 0x5e41a3455d84fe 0x37c146894f164a 0x55409f87ff1866) (w 0x125c2ae863b19b2 0x307a1a3c27f0216 0xeec1a3855d85ca 0x332c30d889e868f)) (q (w 0x30621ddc0df19e2 0x1a6e17288f5178a 0x208406f83bb100e 0xd1c3f6863b19b2) (w 0xcea1a3c10b092e 0x20046738c21035a 0x2a44ed8c33168e 0x320c32e433b8216))) (q (q (w 0x1e4c56843bb93ca 0xe6c36d86a50776 0x11f400a84dd0832 0x242419d8b21144e) (w 0x19bc37e86f70d16 0x176c23080df1172 0xd1c2c280470b1a 0x33a42138cea8677)) (q (w 0x186c6738355122e 0x336445a8ad30c52 0x125c023833b0777 0xd1c2c285db0216) (w 0x33a421386fe8677 0x18a447a891709e2 0x1f9421987e319ce 0x37c337869b0c3e)))) (q (q (q (w 0x10662c685850bb6 0x10641278cd9060d 0x176c08584970676 0x1141a3858d0b0a) (w 0x94e1298802849f 0x12a09fccd9027d 0x7a4640424f849e 0xcee40c830785be)) (q (w 0x2ee16f834b0175 0x16042a784e115a1 0x32fc2758ad2868f 0x11c2888307068e) (w 0x201a1a3c54f0b02 0x20043fe8585175a 0x1fdc3be806119b6 0x118406f8cbf0fa6))) (q (q (w 0xca419789db155a 0x17343f644198616 0x11c3ea858510de 0x2ec03088b4808f) (w 0x11c288833b127a 0x11455683470832 0x276c18e832d0616 0x12c1278329065e)) (q (w 0x227c2c28898808b 0xf641eb88fa808f 0x179a127c0df1642 0x9fc1a3c5491a0e) (w 0x2b8c403880111ca 0x16ac1a343d98c8e 0xd1e13f88191036 0x29b220cc30316a1))))) (q (q (q (q (w 0x93a270c2e5039a 0x12642c383d90152 0xf542cb85910b36 0x93e0258477008a) (w 0x93c1dd8cd9068d 0x161c025810b092e 0x165c2cd85910932 0x93e23b804507aa)) (q (w 0x32fc05d83471041 0x93c185832d155a 0x161c02583d90152 0x165c2cd85910932) (w 0x12e23b804507aa 0xb942708c1f113d 0x1264025861f0652 0xf542cd85970b22))) (q (q (w 0x2c5a022c477008a 0x5542f3863d0b8e 0x157c121823b0f82 0x16ac2a5856116fe) (w 0x20c441b88330c36 0x8042c985990b12 0x2ee1e08cec8097 0x93e2788501162d)) (q (w 0x1a2c4c08551054d 0x21821a3c6fd0dee 0xec420d84210a7a 0x152c64b855f039e) (w 0x20c441985ab0c36 0x165c2c88587106e 0xeee02587d707aa 0x344c405875d1569)))) (q (q (q (w 0x26dc19f8c590f3e 0x19c3f885c51616 0x20a402587d70ebe 0xf6602284770776) (w 0x291a191c32318a5 0x1d743fa80630486 0x1bcc34584db1016 0xc8c3c080ab08f6)) (q (w 0x55426e8cbb0616 0x160441888ad0b56 0x1d7c03383d91066 0x1f5c3f8864708c2) (w 0xeec31d88290096 0xf662ed804508ee 0x21bc24cc5b318d1 0x20cc2e28cf11016))) (q (q (w 0x12c3eb87f10b02 0x316a275c3d9008a 0x1bcc65786991536 0xc8c23d81bf0f02) (w 0x16ac0aa84dd0f72 0x13ac41888ad0c36 0x11842ed83d90152 0x12c3eb87f10c8e)) (q (w 0x11dc1dd863b1052 0x278c68d4323808a 0x26ca1ecc629046a 0x11cc58b84eb873e) (w 0x17441ec829d0c32 0x152c39887191916 0x20cc30d8b030c52 0x20dc2c685851062)))))))) (q (q (q (q (q (q (q (w 0xeec414863b0646 0x11423b804b0fae 0x25540a583f2853b 0x7cc4c2857d0bc2) (w 0x2fc05787190792 0x1c8c03385431952 0x52e3eb861f0ebe 0x8340f682071795)) (q (w 0x11142e380bb0bda 0x1e043dd8961162e 0x111467b4323814a 0x113c2d885ee8777) (w 0x18fc62583bb162e 0xc8c5df453d8c7a 0x14f430f814b0cb2 0x60429a414b8fae))) (q (q (w 0x17b4417843f09ca 0x26c4143826f14f6 0x2f7c46187010296 0x21bc3cf880b01c6) (w 0x31545ad85c518b2 0x1f5c41488330a7a 0x153c2c985910b02 0x17920a5c29d008a)) (q (w 0x8d458b85c9088a 0x16ac0aa83030c7a 0x179c1ee8cf8850f 0xa1c4d885c90bca) (w 0x152c425855f073e 0x166c2c488291066 0x3132143c5ab0c3e 0x179c2f78b2b07d6)))) (q (q (q (w 0xc842c3826f1052 0x152c0aa88331362 0x73444985610c1a 0x20c42d582870fae) (w 0xa7430f80450296 0x278c2ea85768297 0x18f431f8b17046a 0x174412742878c0a)) (q (w 0x187c32c866f105e 0x7344da89ed050e 0xc841ec424f8a96 0x7342a589ed049e) (w 0x1f5c41888291066 0x16642c685970b0a 0x11414e814b106e 0x52e02b8c9c808b))) (q (q (w 0x310a127c5b30469 0x173443742878b8e 0x26e214ec9b9066e 0x186c31d89171746) (w 0x8ec2b043038b56 0xa74618432396fe 0x108435187b8866f 0x326229ec99f0b6e)) (q (w 0x143432a45498c7e 0x65c4a745518b6e 0x1a7620f8a1a8d37 0x26e432c85490cb5) (w 0x1a8e17c83388a93 0x159a34ec69d0ca9 0x251c34946a58486 0x152628285488d57))))) (q (q (q (q (w 0x11d2367c5d30565 0xc2404dc09b09b2 0x1ea26cc2991076 0x12bc5ce4025804a) (w 0x1cc616e8c6e80f7 0x2dc239bc2e30fa1 0xb8c3bb474785ce 0x43e339810e8eb7)) (q (w 0x3062118c6730461 0x186c64b475d85ca 0x1e4e3118cfc8eef 0x15423e8c63116c5) (w 0xe3437145518c36 0xe261c48678871b 0x31ea33cc2e5178d 0xc7c1c346e385ca))) (q (q (w 0x168e16f85a2870f 0x319a3fac2e517ad 0xba4650480385be 0x21b61758bf290c3) (w 0x3072016c05f0059 0xb7c491489d85d6 0x22fe2608cc49167 0x1522472c52518c1)) (q (w 0x189441345498c36 0x23ee16d89c0904f 0x892487c2e51509 0x17ec6534225833a) (w 0x248e3118be49243 0x232a1c5c38b0801 0x188c270440181b2 0x232e160891089c3)))) (q (q (q (w 0x3ba36fc2e50dbd 0x8a419d40ef85c6 0x5c60b885a28677 0x26421c6c38d1091) (w 0xb843b145a385be 0x21260d2890e8ec7 0xcea112c2eb0449 0xcbc65a433b84da)) (q (w 0x5c616f8170921f 0x2446297852910a9 0x93a1aec35d0e69 0x93e32c865b0c7e) (w 0x173c2f647359372 0x101c5da45cf888a 0x148466f86ee9257 0x25863c185e492ab))) (q (q (w 0x118460888f913fd 0xa341a08d1091f3 0xf4c01f806292cb 0x11546088ab51326) (w 0x26c24c0c52100ce 0x11443e085e50b92 0x2fbc2af81d30762 0x26462d5861f0a96)) (q (w 0x18ec1b1835d1615 0xd8e589891686bb 0x27fa346c68d0d25 0x215a4cdcc9f152a) (w 0x25c41e9499f8a2e 0x26ce55084550b56 0x266e17488611335 0x11e401584dd1679)))))) (q (q (q (q (q (w 0xed623b8399076a 0x26d6585825f1261 0x18e447b8c551961 0x2ac3fb46398c76) (w 0x2ac3c849c18f0e 0x2ac3c749c99002 0x26c465449ed8ffe 0x285e42087dc941b)) (q (w 0x1cfc3f285810fcd 0x290e2c48890943f 0x16243f64a478fc6 0x2252542c58514db) (w 0x1f9255ac7e30b32 0x21064208a170b22 0x2c0e3d885990f35 0x2c4e55f8bed17a9))) (q (q (w 0x1f962c8859b0fc9 0x11544d885cd0bc9 0x16ac31d863902aa 0x2c9628b8a589643) (w 0x2cae3f485991155 0x208259ec6730089 0x1bfa5b1c7d50b32 0x148428b87c90b26)) (q (w 0x26dc59e8d0516db 0x1f9450b8a1f0b8a 0x186c1918aca8fcb 0xc8e3f2854b0b56) (w 0x1f8c31c859b10cd 0x11423b83230ce6 0x19cc5234a178fca 0xb4a50bc045142e)))) (q (q (q (w 0x1bfa5b8c6070c2a 0x14042e58b850b12 0x115437785e509e2 0x26425cec5ab0ef2) (w 0x11dc5ce83231642 0x2dfa191ca170fca 0x1f962a58bef0486 0x2cf455a86711649)) (q (w 0x152c27580450ba2 0x186c5898a850866 0x21f2191c3231506 0x1eaa24ccb0b0932) (w 0x205c4db896518c2 0x16442e2849910ce 0xc8c33987fd111e 0x344c3964991808a))) (q (q (w 0x254400580110f46 0x1cb628b85250e4a 0x1cb422885b10bc9 0x1714290833f0932) (w 0x1cb619189911616 0x26463ff85811001 0x224250bc2e300c5 0x2ad633989199232)) (q (w 0x1dba590c72d008a 0x126c06b80db142e 0x21ac3d784551326 0xc8c23085910b02) (w 0x36c50b876c973b 0x11544c9849b01ae 0x226438d858710d2 0x14cc1918461173a))))) (q (q (q (q (w 0x67e0cf88be8e37 0xd1a5cec5251641 0x196c18589b91392 0x145c5c285010b62) (w 0x11544c9886f0b9a 0x14842c8858110d6 0x23e4554876c868f 0x16c432d89b913da)) (q (w 0x173428b87c90a02 0x21a422a899310de 0xd1c44c87ad0b0e 0x2644191871b0a42) (w 0x2e7459080450e5a 0x257c5648790868f 0x236c3b786c50fd6 0x1ebc1a0828d0802))) (q (q (w 0x16442c0881b10d6 0x259440c4401808a 0x2e741a384010f5a 0x11439689911642) (w 0x10062d58c5c868f 0x14f2362c323068e 0xa7443380ef190e 0x161c31d891711ca)) (q (w 0x186c2308b3d1122 0x1b1419183470b56 0xa844b1847881df 0x1ddc2af81bf0732) (w 0x1e3238dc5ab0c36 0x1c6c303830319ae 0x245c14684dd0616 0x3bc59e88170dde)))) (q (q (q (w 0xd1c2d5861b08c2 0x19c4c640ef808a 0x2ac29e8cb08607 0x245c14e88670f1a) (w 0x22442c3863b0dde 0x186c2308477167a 0x1c6e36283470b56 0x2cf440b89650f55)) (q (w 0x3be02280ef0e36 0x11407786730ff9 0x1c6e2908b8481df 0x1cb637784f10a02) (w 0x3c00883970eed 0x140429081bf0016 0x18ec37787b909e2 0xd1c2d5861b08c2))) (q (q (w 0xb8c4c047b981de 0x1bbc48b8889066e 0x1cb42c387b90156 0xd1c2d5861b092e) (w 0x3bc29986c50646 0x1a2c26d8954866f 0x1bbc26e847b0de6 0x16ac30d89170616)) (q (w 0x19c65b89b28f73 0x30c44e089271822 0x140428287b90156 0x1cb42c386ef09e2) (w 0xc8c2308497066e 0x3bc29986c5068e 0x305c2e58cb8866f 0x1c42f2826f0a92))))))) (q (q (q (q (w 0x20042c387f708aa 0x16ac36280ef066e 0xc8c0228367068e 0x10ec26a8b8481df) (w 0xcde5ad865710de 0x21bc21d84d50f91 0x2d6c19b85810cae 0xa4c24c854d0f96)) (q (w 0xd743ce43478c3e 0x1a6c1ae87aa8d8b 0x3bc0228aa90d8a 0x1b16339876a8d37) (w 0x252a34dc0450d36 0x289c03384dd0a86 0x1eac2c880e310ce 0xd74339888f102e))) (q (q (w 0x18ec585861f008a 0x3bc191869b05d2 0x1a6e19180ef068e 0x14c402183c10415) (w 0x1a4c3748111076a 0x61419a87bb10ce 0x1e342c8894701be 0x19cc44788170f56)) (q (w 0x118423b8497014a 0x1b14022809f01de 0x187c506420b808a 0x19c21a8412866b) (w 0xba419a854316f6 0x125c32b835d0416 0x18a404f80ef0646 0xd1c34d8b0b067e)))) (w 0x1dba105c32301de 0x1a3c76d0b02 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32038895686789422534418462),(1,1491011),(2,252559716987521837668862312452),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(17,98967322140813),(18,108313439338637),(22,76171182104311845520310405),(34,139094060081216),(35,131956832239716),(37,1139516270921121833),(38,1139543210634780829),(48,139103724642493),(49,828762948294221974),(50,38219645829515324900525410516932485265),(55,9334921801040758481065),(56,9335137994716411928752),(59,8523368653936427344068),(60,10330568516986596392967),(61,1139534415213011077),(63,1855500640340590612),(70,1400686560898859058),(76,68010194790009567702106260),(77,117661972979867),(93,1085494517682479270),(98,7969930299079226892441),(99,8449599696438547423365),(104,954862087519273109),(106,8265100717857529208985),(110,8486317493615514615836),(112,1540278906819895315),(115,9297875169613139968124),(118,69521204585161854402232454),(119,1139543208956190805),(124,224307217989731),(127,4624916815565338378304592417194137),(130,963870386419859607),(131,131956428742752),(135,131953542570012),(137,138554573168781),(144,9076770979996205965462),(146,1076483467988934752),(153,72846488431839036399018144),(154,9076838541687533412518),(155,9335065929974743187604),(156,1139544861982818515),(159,42041176280254826851416402311965638710),(160,117112149426308),(163,1139529467276435661),(165,571997214891512034342143697031),(167,1085497266528592041),(170,1139548160853319868),(171,137455128600766),(172,968373436022988947),(178,1031441426146336915),(184,75565759801675965565051032),(186,68010047216058627024666772),(187,1139545961628442807),(196,626465366845590789093935808584),(200,8523413684433733386406),(204,8892357563757168984160),(205,1135039063399170237),(207,8892344063956423532697),(208,8892199942722308792465),(209,1139548161054449861),(219,990910129817165977),(220,1022440824767094985),(221,1040449724912705683),(222,138553565610014),(224,139103590424749),(225,10773348923201055662084),(240,17613609726801645310645872814238875652),(243,262474118076930293647676858374),(257,71637267500358471861739718),(258,981897982156275784),(261,76473450461725696585293909),(274,869298093518217369),(275,1008927826928844958),(278,131956495745054),(280,16106659870),(281,1540278907021221913),(282,12483674284),(287,1135039612551176399),(288,9335151485721332916377),(290,8892362091552025682056),(295,9335151512112028156078),(297,126037158072189611890327607),(298,8117540287063462060180),(299,1860034478551121942),(316,7121289990349184565393),(320,8892371098750474723463),(322,9076653869361651949734),(323,9076883578784056991945),(334,1139543209560957085),(340,1139534415213011140),(345,1071983720276615343),(346,846777897163456660),(351,59848580340443732211957862),(353,1391662868097286164),(358,7047484994707095077028),(359,855785096552431766),(363,1085473625686139025),(376,8449622216635707965641),(378,981901280825409620),(383,74357940935336641697374386),(385,72845197051656489550512281),(386,139102516682909),(387,564558995337248886891071504553),(392,1139543211977056432),(395,1099008066820137156),(399,103915996954781),(401,139099495915605),(408,7084401004151520624668),(410,9334881263145949929620),(411,626470506145486834551963852902),(413,68915892971990466381512758),(419,126459139260440),(421,106115691372716),(426,139104597278908),(430,1139543212379512991),(433,1139548161054449852),(438,7969822190145161552008),(440,626461740068109465145184551058),(451,815247201609703581),(452,30225949719762040749342724),(453,262474421489161483201370275844),(454,3791296842547965798876687812898302277837701124),(455,8892362091551219982469),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(461,11953940561512800755716),(472,954875284611965060),(473,1026932878649892996),(477,1085494517682479280),(487,963883583378350214),(488,1035941177416278150),(489,1035945575865442438),(492,1040455771220181161),(493,132505044328624),(495,1008926177124515953),(511,8892362086054467592393),(512,1139543212379906217),(514,112709740839044),(516,7121271975400583651463),(517,113809252466820),(519,76472970796820940098805928),(520,120406322233476),(521,963883583378350217),(522,8449455565305607004329),(524,9335137994714264338609),(530,75566940623003906559590578),(537,131956831748198),(540,138550545489972),(544,9298059812248247607377),(556,869278299288141848),(561,1531274456948449348),(570,981902380739747986),(575,8523301086745326813319),(579,1099005318040944804),(580,65289853472986468395065491),(582,990910679573102740),(586,9335137989218249908424),(588,1139543212379529385),(592,26296534901074886576562205),(613,68009493773195773224362132),(620,41543324348218522390642658449754120375),(621,1387141674270367764),(624,69218825493250814065942697),(629,9335151505515361181897),(648,106115355779241),(650,132506654974145),(668,139104396026044),(670,42041906573282835136697737245977124884),(673,8892371076208741654664),(676,1139536614907035805),(678,15436906723),(680,1139548160047816861),(681,1108017464158240809),(685,8523251547150365376678),(686,1139543209829376169),(689,129757741613220),(692,130857387319462),(697,9003002018649833898131),(700,76169742915970285777748092),(702,130857387475110),(703,1013427577728630870),(720,1013423179547475992),(721,1085473625350676640),(722,8855328959373786267748),(723,105565196656692),(734,1080994217999302828),(735,1135039063399170220),(736,1135037413527748780),(743,1085481323140087983),(744,127008761307337),(748,1080995317645164718),(764,1927607717301207090),(787,1085494517749522601),(794,1261096415543894036),(796,76473450452716297502924981),(804,4543789653634645920312620712378516),(805,76473671863186975331123381),(811,1139543210634682537),(813,139104060407996),(814,11363577188362450542617),(828,9076667382909313130665),(829,1878051627853299732),(830,869295345343078550),(831,869298094524981415),(832,9298028290349390544948),(833,15089819494548301324294),(834,959366236768223379),(835,12544222866021097381908),(836,3514653),(837,3547445),(838,1265541735216627734),(839,3350793),(840,3481873),(843,3514649),(844,3547417),(846,76473782561672415852331217),(847,3547423),(848,1319612968828518444),(849,7084410015749225414812),(850,73753182891143743202107565),(851,9076838540037124972679),(852,126459139506230),(853,1265559328208117785),(854,74356059178275094828253334),(855,9076653871010986516646),(856,963857191877664901),(857,1842030525603495980),(858,9335160519309470974141),(860,2531609),(861,3121461),(864,66498890031610683836121220),(865,64987179224159199817810068),(868,3547447),(869,11437260579116945760281),(870,9335043411426850447508),(871,127008962437295),(873,11400380605617169367072),(874,8892344074404737130656),(875,68009936535594184767242373),(876,1040437629144195247),(878,8449599696438547783828),(879,8449478084403054059680),(880,139103321890973),(881,1031430429688012936),(882,76473782561672966144794800),(883,80273342496875),(885,1085497266461343919),(886,37783433354946641343717405),(887,139104396026076),(888,3514709),(890,8892402629995650343087),(893,3514711),(895,981897982156013608),(898,8449559153044570308740),(899,3514721),(900,1026900988382969956),(902,900800198816596040),(903,132506655170758),(904,132506990543055),(905,3383655),(906,3481959),(907,954843394345042004),(908,864771401797632064),(909,1035951623984742502),(910,1134987379439861884),(911,1080944183911415920),(912,963850593599782998),(913,833265441161150488),(914,981897982156128310),(915,1035908187637710950),(916,684627416702812184),(917,1008886589873487968),(919,68916741666347340694462600),(920,1040432131384615062),(921,9298244511516996272300),(922,9335151512112028041373),(923,824251651548455047),(925,1022438075987951764),(927,15436906537),(930,132506990731472),(931,7859218305040390627481),(939,9334921796642577686697),(941,824255500174696583),(942,1139516820744904852),(944,9335137994714801250492),(945,1139516820879048857),(952,64987179224159200287596694),(955,1139543212245663908),(956,15436677288),(961,72241804197143180798927044),(962,9334921795542730481829),(969,1031448572972146821),(972,1013430876934627488),(976,65289632116568881095712903),(977,711649014467035166),(986,188026622500949),(987,1535760461839237140),(990,9002984002601856114836),(991,4665489063924366747346849066451097),(992,139101979844796),(993,3210116292387652419604),(994,1071983720276615337),(995,10330568524683177787400),(996,1026940575633997924),(997,9335151503865019818162),(998,1139543211641315501),(999,9335151512112565330020),(1000,1085494518957400239),(1004,130857387704518),(1005,9335137992516784791700),(1010,73753182900152591254454440),(1017,1040449725718405270),(1018,106115020169376),(1025,869295345007665312),(1026,855784546461073558),(1030,65289410679057909309161607),(1031,959376134184804486),(1039,9335160518762198188206),(1042,65289853441461269392728214),(1043,66498779337646440900370566),(1050,8302025743848535761049),(1053,75566866777478066511241399),(1054,5111771402567281864138860839272596),(1055,132506654916774),(1056,15302459560),(1057,1080995317645164721),(1058,8449581680390435315848),(1059,65289115526649130328965268),(1060,8892344059559182409887),(1061,1139536614974202029),(1062,604183654732200676539210301577),(1063,1040457421293019305),(1064,1396163716931960851),(1065,1040457422299799716),(1066,981897982155882520),(1067,1013429776953188487),(1068,1040455772025577638),(1070,1040455772025577641),(1071,16108011593),(1072,9335083936124767641753),(1078,106114214764697),(1079,139104194322604),(1086,12819292332),(1097,1139543212245418148),(1102,1139516819939516569),(1106,125356406538292),(1110,8117432151737895780416),(1111,1080983771027857520),(1113,1139516820879122592),(1114,131956831862838),(1115,6936804533563372576901),(1116,188022327517206),(1117,6383316631413488566420),(1118,12953575596),(1119,8892344063956423540889),(1120,9002880402216092672153),(1121,3383639),(1122,3383607),(1123,18740379517029239962648584),(1124,18740379584583234373206036),(1125,55617340012292486455304215),(1126,10330568524683647590420),(1127,5111763976437244051550882002862228),(1128,1071983720075550921),(1129,65289927187903518518485139),(1130,154487222845462),(1131,188022327238678),(1132,1396149973036736534),(1133,11437373172956055117855),(1134,139104060408021),(1135,8892344072204908527752),(1136,7969952822025367494789),(1137,1540278906014392345),(1138,13691510880),(1139,8744711522236567945300),(1140,1139546511787262172),(1141,68009493773195773157253270),(1142,68009936535594184767340680),(1143,8117540287063797440665),(1144,66497118743321304174854184),(1145,139102986404021),(1146,139102986444981),(1147,1139548160853319900),(1148,596755108429258925479199154196),(1149,8486371569251938271392),(1150,977365238222061640),(1151,977365238222078024),(1152,2548021),(1153,7416419876731041906841),(1154,626472017081431966193873682590),(1155,828762948696793238),(1156,3416405),(1157,1139543212245663940),(1158,8006751703236677795904),(1159,8892357570358601449629),(1160,112160857587736),(1161,1126035159524958375),(1162,73752777004220180550230217),(1163,139104597409980),(1164,126459139850336),(1165,1085498367449768141),(1166,1112492474403037332),(1167,7121289988698641997972),(1168,74659618924862195027583140),(1169,69217792390001096586739844),(1170,8892344074403931488409),(1172,1387138925356941332),(1173,963886882651480215),(1174,139104060145843),(1175,8855126288044705611828),(1176,132506655170726),(1177,9002857885867424587923),(1178,9002970478057333629075),(1179,8892199942722308997289),(1180,968384434159108228),(1181,1139548160853319873),(1182,1139543212245254319),(1183,1139548159443902652),(1184,1031442526463664276),(1185,1139548159443738805),(1186,869295894964723865),(1187,1860034479021023257),(1188,9076901584935490994326),(1189,9335178535359059845294),(1190,855785096552530070),(1191,3210116305032505925652),(1192,15101165703),(1193,1008926177124515936),(1195,76167972019532010070442038),(1196,9335025395928627650708),(1197,972890232944377992),(1198,105015844151461),(1199,3416373),(1200,596758434045385724710295773380),(1202,3210116310531607797791),(1203,25692699239112873404039188),(1204,131956697399320),(1205,139102516584605),(1206,69822882502625414171771012),(1207,7010591510958125162646),(1208,1085497266528706759),(1209,7895931627206777421888),(1210,8892199939422498881672),(1211,5111771402567392544603303096582292),(1212,725165861937872960),(1213,8302007727800557535380),(1214,8523224525002509721750),(1215,1139543212849668272),(1217,139103322153148),(1218,8523301086745796616327),(1219,1139548159779184797),(1220,1085498366040318149),(1221,8302007725051375820960),(1223,869294245496037512),(1224,126459139489844),(1226,7969862734086948462728),(1227,8892402601405999030408),(1228,8892199939422498898056),(1229,2821372337204754523910612039835933415375618201),(1230,7969952819276588228756),(1231,123709085524103),(1232,1031448573777617060),(1233,74357940935341591244529842),(1234,1387154318989631508),(1235,5829855722268025618455),(1236,1387141674270367780),(1237,76171329727819428086251716),(1238,8744585450038398099592),(1239,76171182140342292813521032),(1240,139100905971886),(1242,1139543212379906223),(1243,1139543212849471689),(1244,139100905914525),(1245,8301904129064263073949),(1246,76473413523137769741950997),(1247,9335083948771768139872),(1249,12544222866021097578525),(1250,6641575525653079162932),(1251,869291495843684413),(1253,8892402620099441590445),(1254,132507124760749),(1255,9298244511516996534476),(1256,833265998501306502),(1257,16845750444),(1258,3210048751039504760857),(1259,3579060201952221798408),(1260,8117414155484147056661),(1261,810733700538114069),(1262,10330613552982870114321),(1263,9335178535360200933549),(1264,1031427681043259561),(1265,1040433780048076967),(1266,11363577185613537116185),(1267,106115557138606),(1268,9003002020299101733012),(1269,8301904131263621701780),(1271,26297272829391227653955609),(1272,65289410679070554162667655),(1273,16913399905),(1274,1080994217999245484),(1275,26297272838392927807021076),(1276,6789217067426303516838),(1277,76473007717332334281031812),(1278,27808430166941764950343700),(1279,8892344063958235553945),(1280,9224227824150620070042),(1281,11437373174605322436639),(1282,139104731644094),(1283,6715326459403781218327),(1284,1031448573777313925),(1285,8523260544995784310824),(1287,26296534923593984560586772),(1288,9002984003701568995476),(1289,132507124736176),(1290,7121298997548305088657),(1291,824253301151441046),(1292,869298094524858513),(1293,76473782561672415852331212),(1294,1085473625417883808),(1295,15436906664),(1296,594283459296003503592200994960),(1297,972895730301067411),(1298,1099008066954502340),(1299,414379000178327572),(1300,869298644079460476),(1301,106115557081245),(1302,73752887558569537844977832),(1303,828759099802173573),(1304,1085498367919382704),(1305,1085494518890438832),(1306,1535775307192647702),(1307,7969822193993922060423),(1308,604180027954741832651149353093),(1309,4990044759108665685488665401540742),(1310,7121271975400449507485),(1311,8302025743848334500000),(1312,16107995336),(1313,126458870366249),(1314,8523224525001905701000),(1315,126458870956128),(1316,7969822190145161576581),(1317,981897982156111924),(1318,8744625989032852431008),(1319,76171218835661061310644348),(1320,1108012517093335079),(1321,8523251547150365376687),(1322,626473226745152854673090322567),(1323,1135026966690889852),(1324,1080983771162443888),(1325,869295895434641574),(1326,846777897163235461),(1327,131951596904472),(1328,15436677161),(1329,8892362091551220146345),(1330,7822122094977765023765),(1331,1108012517093875847),(1332,7969952822025031950489),(1333,8449599694789079015572),(1334,131952670539879),(1335,127008761233574),(1336,8744770119615701950624),(1337,1022418282630906004),(1338,968391031027835033),(1339,1126035159524974767),(1340,8744747577974843482260),(1341,1085498367181136048),(1342,8781690619463803961513),(1343,134706147893431),(1344,131956697071657),(1345,16107995304),(1346,16107503719),(1347,8855256897381701705751),(1348,8449437547608159715461),(1349,8892344070555641061533),(1350,65289410719601851297374341),(1351,1085498367181185200),(1352,8523251547150365401238),(1353,8523368653936024158343),(1354,534854781771479588856430534789),(1355,3210116292388055097364),(1356,106115154485398),(1357,10330568523584068886553),(1358,7859218307238809895077),(1359,65289853477490068022427795),(1360,8892344072204908544136),(1361,106115691421877),(1362,954848893111279751),(1363,12544348967910376710164),(1364,3210116310529996955668),(1365,131953475952692),(1366,139101174472878),(1367,12544348966810663952413),(1368,1135011022027219100),(1369,864795044384989340),(1370,126459139850305),(1371,1108016365720871110),(1372,73752444949314401467441285),(1373,139104194715838),(1374,16913399873),(1375,16107765801),(1376,9297978755151536250903),(1377,8486322015906839584791),(1378,841875397895834087070221615124),(1379,7896021713497137275014),(1381,132506990731440),(1382,16913006705),(1383,990909029500002437),(1384,131956697628724),(1385,131956697645110),(1386,66498890031625530464845957),(1387,125358554284116),(1388,138554573095036),(1389,131956697890900),(1390,16108011621),(1391,11437373172956055117849),(1392,76473413554725100480798930),(1393,125357748813876),(1394,138553767559292),(1395,76472970675218802156044448),(1396,8892371100948759969961),(1397,65289853418943272866545817),(1398,1085494519158726825),(1399,869295894964854944),(1400,9335065917328413089937),(1401,9002857885867424759941),(1402,1108018015457779889),(1403,10330316306611169271816),(1404,10330559516384411435016),(1405,1080994217999442085),(1406,8412697195593711812805),(1407,170979897286678),(1408,9261373529272213880982),(1409,131952670916638),(1410,106115690315806),(1411,9002880406064719110308),(1412,846844681832268996679970267158),(1413,139104396042430),(1414,1139544860908814523),(1415,9335160519309470924981),(1416,65289669037080275546341511),(1417,16107765928),(1418,1139528917520589001),(1419,981897982156210240),(1420,11437229051169969717255),(1421,1085498366040023185),(1422,11437260579116744433689),(1423,1135030266232406172),(1425,1139544862318100653),(1426,1080987619453141104),(1427,7121235938906178003079),(1428,9002880406064719110292),(1429,16107503723),(1430,76473634987720373582676152),(1431,869298644079050780),(1432,1139516820879220884),(1433,138552894521374),(1434,132506654998704),(1435,139104060186805),(1436,1139516820879220900),(1437,869298094525046960),(1438,139094731186261),(1439,134702322122836),(1440,8449581680390569533588),(1441,1085494518957662409),(1442,108312969494662),(1443,8264952076524132671509),(1444,1026920227353051177),(1445,68009936571627931669045381),(1446,76170185763930494244798588),(1447,15827545123067422515222),(1448,132504104681649),(1449,116561118240852),(1450,16913006689),(1451,11437229051169768464409),(1452,869295344739205270),(1453,139104395632813),(1454,1139544860976062652),(1455,604180029024783576821882994820),(1456,8043748802220925706372),(1457,131953610522678),(1458,981902380337037398),(1459,125358687567913),(1460,7969961829224622252167),(1461,65289853509026811628535944),(1462,125359426732200),(1463,132506654974128),(1464,1022421581367271574),(1465,9335065929974743187652),(1466,604183655912936430039030988932),(1467,137454927274174),(1468,8449581680389965119635),(1470,1860034478551121945),(1471,73753182891143742128226472),(1472,132506654875825),(1473,9298244507668705575084),(1474,1035947774888738918),(1475,9261364504478491115668),(1476,1040429932092973222),(1477,75869171848198141246824608),(1478,7859209275848755560580),(1479,73752924623208216073109653),(1480,68916741666347340694356100),(1481,8523413684433464918150),(1482,138548666441752),(1483,972891882211819653),(1484,138549069094942),(1485,73752444949314404689027219),(1487,1126035162947633327),(1488,139104395894989),(1490,7895918079571503816727),(1491,139104060448981),(1492,9076901570639759335590),(1493,1067478469435760772),(1494,1085491218744729769),(1495,8892344059559182409885),(1496,74355948497810652570968233),(1497,1112492474403037348),(1500,126458200121478),(1501,65289410679069454651039877),(1502,131952670646312),(1504,105564391579688),(1505,9335178535359395365025),(1508,138553498411104),(1510,810742502202318997),(1511,1013416031312748701),(1512,1085493418237993136),(1513,138549740183592),(1516,9002961468658854166676),(1517,7785431306752970793092),(1518,8449491592453157101716),(1519,1540278907021221919),(1520,7121294493398921978023),(1521,7969822190145161560199),(1523,1085497817693692095),(1524,7859159753297432559764),(1525,9003096601389706944685),(1528,9076770979996407218326),(1530,9003096601389706879145),(1532,1031430430090764457),(1534,1134987379439861873),(1535,9334876759545986883717),(1536,138549740314664),(1537,1085493417432424617),(1538,1035925232349929606),(1539,1139540463198052540),(1540,1085497267669508272),(1541,12617964804669589348377),(1542,8892303534860459868296),(1543,9298244506015948464300),(1544,8892344063958369771673),(1545,9003002018649834406021),(1549,73751743860435318383739014),(1552,1013416031379857565),(1553,1139516820946231456),(1555,1535760461839351828),(1556,29319587441475446460792861),(1557,8043649699386536173714),(1558,8302025742199402438809),(1559,8855247886883912065045),(1560,810733705034899477),(1562,8117540287063193264261),(1563,39881403868848757985744956930260172821),(1564,1013416031178530973),(1565,105563317837848),(1566,123158188236896),(1567,105565331103798),(1568,105563586273308),(1570,1040457421158785193),(1571,864771401797632125),(1572,8449455562006065258644),(1573,132503634845865),(1574,8892168405978568753288),(1575,684615317376630808),(1576,76473634897635738060832926),(1577,9335047910077265846336),(1579,65289115531152180200521876),(1580,112163072237632),(1581,112163071459358),(1583,981897982155915292),(1585,567607605098280528745254924711213544914950),(1586,8523224525001905586323),(1589,55617081744409742328144007),(1590,12544348967910376710169),(1592,8449437547607555735699),(1593,131956697989216),(1594,8523251547150365376681),(1595,40047658884367738124248332023035863209),(1596,75564874335436931207626906),(1598,68009493773203469805756551),(1599,1139543212245614788),(1602,623994323798500117755466940549),(1604,569517103277397695814928760966),(1605,1139536614974136489),(1606,9076883578784056729766),(1607,8892159402078050222216),(1608,604171565474004530248067391655),(1609,8892393607403165581487),(1610,626470505961064443005818544297),(1613,9335083926778918805640),(1617,9297920205609078169724),(1618,604183958513321706073128992900),(1620,73751411801025943365296276),(1621,1013431426018943123),(1622,5132068673496845767988289243586761),(1623,1085493418036633764),(1624,1008927826794610844),(1625,1067476271821914268),(1629,1062975419631083653),(1630,103374521163246356008189972),(1631,3210116307782828728345),(1632,135805055565988),(1633,69520023849408354581545094),(1635,8892344074404938490016),(1636,227806659927582437072812818452),(1638,1085497266327330992),(1639,10330568530181138620436),(1640,936859236565573641),(1641,7121271971552024567961),(1642,1139543212245614756),(1644,76472454166386937446080664),(1646,7416419876731041906833),(1648,112162401148982),(1649,9335178535359059706013),(1650,9335151500565209907377),(1651,139103590424767),(1652,139104731390142),(1655,1139543212782264511),(1657,8301904120267162320926),(1658,9335151512112766394556),(1661,139104396042433),(1663,626470504780324176556695552030),(1665,131952670867480),(1666,125359359328352),(1668,131952670900252),(1669,8523251548799699968166),(1670,7121280983148990349448),(1674,626467483794102873669999493278),(1676,626467483794057826128517996697),(1678,1139537162514776105),(1679,131953476304948),(1682,1139537162515316838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82e022820b1569 0x26c21dac5810f1d 0x5541908c4b127a 0x3bc0e687770c1a) (w 0x1f2a105c3230416 0xa4c30f854d066e 0x191c0cc85810932 0x82c29980ef0646)) (q (w 0x26c458682348333 0x160443543378c3e 0x161c44c44998b22 0x1f6224cc49910d2) (w 0x4400583970726 0x195c28b852112a2 0x82c07783230b8a 0x3761da80dc8caf))) (q (q (w 0x261c06e818d129d 0x14cc07786470c76 0x66435480450416 0x37234dc657068e) (w 0x29429986470dc2 0x3bc32b83470d36 0x164410240dd8416 0x14843e788f90caf)) (q (w 0x187c19184f10a02 0x1a6e06e820b01de 0x17b40298447079d 0x17242a18a7d14f6) (w 0x1f3419b822f04de 0xba410584970d36 0x1a6e077832301ba 0x17242a1841314f9)))) (q (q (q (w 0x67c4cd4413845e 0x2a3c209419f8982 0xcd4114826f0b92 0x67c24c869b013e) (w 0x125c0cc80dd05d2 0x82c077832308ee 0x44005839681bb 0x55464a8199801e)) (q (w 0x1ddc27885010c1a 0x82c06e81cd19aa 0x8c206ec32301de 0x3be3798699199e) (w 0x1ec2023cadd008d 0x227a0cfc58d1552 0x31cc292819f0ce2 0x11406e8969167a))) (q (q (w 0x18342ff8658833f 0x2940878ad08417 0x1144b4819f0152 0x15041fc419f81ba) (w 0x19cc63984c10996 0x1140ed80270056 0x19c52282210476 0x37402381f11482)) (q (w 0x8c6191819f05c6 0x3a40798393057d 0xc8c118873117fe 0x67c06e80470ad6) (w 0xafe4b287b08463 0x19cc63986710a4a 0x3741188ad315a2 0x16343ca4413808a))))) (q (q (q (q (w 0x16343d8469b8f1e 0x35c07188eb0f5a 0x32b41fc46c59482 0x11f423d839909ba) (w 0x1ba4461849a8dc3 0x1304362863b0dc2 0x187c1748b3d18e6 0x11841188ad30826)) (q (w 0x374520819f00ce 0xa641ec42318646 0x7c443e855b0c2a 0x257412e8aba8937) (w 0x8bc0f6821f0442 0x27c20982e9066a 0x11c0cf80670462 0x67e06e83231482))) (q (q (w 0x8c633886731129 0xcd640385851001 0x104e06e82310089 0x20ec592892b1009) (w 0xf6421b887d0532 0x213c3e281f11916 0x156e31d861b0a96 0x3bc3b982e31205)) (q (w 0x137448b847b047a 0xd7c4a585b90392 0x14f45928ce910fa 0x18ec30d804508c2) (w 0x156c42f88710c5a 0x125c23b8323033e 0x2ac61b46c581ba 0x201c2ad885f0d8a)))) (q (q (q (w 0x11423b84970ce2 0x67c06e83230402 0x283c11646c58826 0x15243ca80ab061e) (w 0x152c64583d9045e 0x201c209819f0646 0x37402286711042 0x146452c422d8d8a)) (q (w 0x118429e82bf0a46 0x18ec209819f0c36 0x21c43628821100e 0x114338822d10be) (w 0x1e6459242bf81ba 0x130428281a90aa2 0xafc0558c2f0f2a 0x201c116885f10e2))) (q (q (w 0x11420986710c76 0xb42116c19f01ba 0x194c19b81e9059a 0xa4c0e685631982) (w 0xafe4f0833305ba 0xb363b9806710e1 0x161443580670edd 0xe6423e80ef059a)) (q (w 0x118416e8c9b057e 0x8b40cf8323008a 0x21aa077c0dd10be 0x1dca15fc8710b0a) (w 0x27bc190841505d2 0x322c1cc882107b2 0x125c2a58c450ab6 0x43c0cf832308ee)))))) (q (q (q (q (q (w 0x1143388231045a 0x253c45a433381ba 0x1dcc052818d01de 0xccc42f887110c2) (w 0x67c1168671021e 0x116022832301ba 0x195206ec8d50219 0x141c37f40ef8c7a)) (q (w 0x11b44ac410f89ea 0xd4c674419f816a 0xc8e0308354845b 0x2824199c0270919) (w 0x277c46e4413875e 0xbd220ac61d0c76 0xe12282c4f10a02 0x76a28cc37f19ca))) (q (q (w 0x148e10d8a2f048e 0x2c2a29ec25b0469 0x18c451d45499296 0x141c62f455b83e2) (w 0xe4c42e46c589ea 0xa6416c46e1872e 0xc424f472d90fa 0x338a018c0e5058e)) (q (w 0x1b72398c61d0a16 0x441c846dd8976 0x1db61d783a9001e 0x2bf400883950925) (w 0x14623bbc00f0016 0x281a28cc32f035a 0x101c298479d81be 0x119c07047b98806)))) (q (q (q (w 0xb8c0748c6481c3 0x1f3e0728b188f77 0x441ca839116e5 0x1254228800f0016) (w 0x13f449285450f32 0xecc5b947eb897a 0xb841a98b2c8767 0xdec64948198c5a)) (q (w 0xfe242ecaad0ca6 0x8b2430c3a30862 0x182c07f48698c5a 0xc5c5a040ff8c12) (w 0xc5e30e85ab0746 0x19d63b98675189d 0x1ee462884f51435 0x18ec30e862d06a6))) (q (q (w 0xfe40a3845c8f73 0x26b222ec3a310c2 0x141c62885bd06ea 0x184191891709ea) (w 0x6bc22e80470c52 0xbac44e8c2300ce 0x125c33788370fda 0x122a1bac5330c3a)) (q (w 0x117630e84f508d6 0x29646748ce71501 0x18a419184f50a0e 0x19bc41b8589114e) (w 0x29021bac61d06ea 0x125c42f80611a32 0x2c438f486190e2 0x20dc4308b128163))))) (q (q (q (q (w 0xdd633983750cde 0xb7c40f817312dd 0x207e1ac862d1166 0x432355c6ab0219) (w 0x37c14681e30d1a 0x2d5c185813e8d1b 0x238c46b856f0546 0x161c4af88c51186)) (q (w 0x1a543498a8515ba 0x28c24b80db1536 0x2430c8a70ee6 0x136c56f82c70626) (w 0x1a54349895f118a 0x28c06f828d021a 0x208440f8a848003 0x229c43087b10002))) (q (q (w 0xc143ca818f1156 0x1aaa40fc773106e 0xcfc1ac88210f3a 0x141c52c8ce9045a) (w 0x207c314832309ea 0xc143ca80a3031e 0xdd43378773106e 0xa8a1bac61d0ce6)) (q (w 0xd141a186b30626 0x1a54349895f128e 0x1aae051828d1536 0x33fa359c06119e9) (w 0xb1c185856f11c6 0x257c46288c309b6 0x1a5434985810b0e 0xa34051818f021a)))) (q (q (q (w 0x136a430c2c10f3a 0x179a35cc10d0d72 0x1bbc2d586c50b96 0xc1443083b5876a) (w 0xd140f3488984fe 0x95c189830d0062 0x1ae446288c3128e 0x60454d80a30d26)) (q (w 0xa3445187af0f22 0x1dea018c2c10f3a 0xc1401888611112 0xc342c48d1c861b) (w 0x18ec0aa8346861b 0x95c2b7849e8627 0x235635b88899186 0x13d43298a3110a9))) (q (q (w 0x182426d809f091e 0x2ab445e85cd0d6a 0x9fc189830b065a 0x1dbc46a8ba10c3a) (w 0xc4c2c487588627 0xc343b7875501c6 0x5542c0889a8627 0x1ae4000830b1146)) (q (w 0x606f80a3031e 0x1dec182827f0769 0x18ec00087910b12 0xd521dac16b060a) (w 0xed4488489b89ea 0xdf2189cba10626 0x116a1dac91719de 0x1244111843107d6))))))) (q (q (q (q (q (q (w 0x27c0df85ed0c12 0x136c15085cd165a 0xed41858aad06de 0xbac13f8c23035e) (w 0xa861468ba10c3a 0x18ec1858155143d 0x1de418b8a1e9147 0xa8445184db013e)) (q (w 0x228e29980e311aa 0x16042f385ab0f59 0x9fc1da8aad0b9a 0x1e6a46bc61d05d6) (w 0x228e45188d70b12 0x99c21e8b270105 0xdbc12b85cd03ba 0xed435b81af155a))) (q (q (w 0xbac13f82a11846 0x228c5618d250c3a 0x1bfa041c2c10a66 0xa862978ba10a52) (w 0xd540aa84f50f91 0x10f65d0863b0c3a 0xa842c485291709 0x20c2978ba1113a)) (q (w 0x27c35c40838626 0x27c26d43138616 0x20a40aa83170616 0x23542c085871062) (w 0x2e8462c48a381c6 0x20cc4518c5a91af 0x20e5d0863b0106 0x2ab42e6897f0675)))) (q (q (q (w 0x176c2c08587027e 0x4fe14f849704fe 0x23c4316822d021d 0x4fc2c485810faa) (w 0x4fe2ed80450c8e 0x8b662886b51135 0x13d43298a310a61 0x76c08e8c8e8677)) (q (w 0xcec3778c13091e 0x2ab435a85cd0c12 0x308c1da836f065a 0x226e30e827f05d6) (w 0x206444d85890fa9 0x14cc30e8497027e 0xd4c116489b853e 0x125c44d881b0c5a))) (q (q (w 0x8b604185330c3a 0xd6435a862d19c1 0xe540668b5e9137 0x3c00580111032) (w 0x226c1aa84f50e4a 0x14bc1828ba10c3a 0x8b6041829f045a 0xe8c27a8c031209)) (q (w 0x1f5c41888ad1052 0x191c02585810b0e 0x28c240cc62d0bb6 0x252c43e8653047a) (w 0x18ec58b8c510b96 0x125c40c48a38c5a 0x202c419829f0a66 0x8b446b8083045a))))) (q (q (q (q (w 0x8b621a83ce8107 0x14d43af843f0189 0x1e0426e81811536 0x1644398894b1052) (w 0x15f43eb883103da 0x127c1db804b0e1e 0x1b1c34b86fb0e0e 0xcfc14f88db01c6)) (q (w 0x2e8462c879f1616 0x18742e2863b0d66 0x13d445140c58106 0xd7c2d98415122e) (w 0x3164062880b10fa 0x19cc0418b0b0d66 0x14cc30e84971742 0x19c4cc408386ea))) (q (q (w 0x230c65e40c585d6 0xd7e34a869312be 0x16ac3f24375821a 0x36c05183748e0f) (w 0x182430b82d08fcb 0x2b7c5a786c69033 0x63c34648a381c6 0x38c46a468d8146)) (q (w 0xc3426d876f0eaa 0x1d5409f881a8eab 0x18241f48493013e 0x1ad419d886f0bda) (w 0x125c55688bd0b9a 0xcb418585330c3a 0x207c263827f0eab 0x23ae1b38533092e)))) (q (q (q (w 0x173419d86ef0931 0x2ab425f8533092e 0x21c2478c31d0a22 0x12fc47888f990be) (w 0x4fa475c8eb11e3 0xf6c5c2885510c2 0x125c40f84c704fe 0x141c27a83670a66)) (q (w 0x218630e88eb06aa 0x23e4481c27f0769 0x23ac43082eb097e 0xc3409f48618c3a) (w 0x4fe18287910ea6 0x4fc17588f11205 0xc1430e88610f2a 0xc745a88754827f))) (q (q (w 0xdfc14181b4861b 0x314431682ef076a 0x245c27a85b3117a 0xa7c30e830d06aa) (w 0x14cc24b84c7060a 0xc3609f8367103e 0x4fc18684bf0ef1 0x290425f8772827f)) (q (w 0x1ee419f88211146 0x18427a8d1518a2 0x1acc3ca87b10646 0x187424b813f0c52) (w 0x215209fc3050a66 0x14a45c28c5f0d1a 0x2e12186c52f1136 0xc341aa84f50b12)))))) (q (q (q (q (q (w 0x18741508779097e 0xa862978ba1060a 0x317c000c00110a9 0x18ec1b3889b0a52) (w 0x1c92186c52f02d6 0x5c427a86c50002 0x125c44e830d06aa 0xc1431d83670c3a)) (q (w 0xa842978ba102d6 0x207c44e8a848003 0x61b38001114e 0x33a427a850714b1) (w 0x431486b30646 0x1874337813f06b2 0x12c3eb40018106 0x161c419413f853e))) (q (q (w 0x10042c8883082e3 0xfa44f442a182e2 0x17342e785ed162e 0x27c285873504de) (w 0x61c3f283750f02 0x2434414875f01b6 0x114185813f0542 0x1e7c41b8ba10c3a)) (q (w 0xcfc5858030827f 0x1d7c451804b0b02 0x21bc4058591121a 0x20c43c08b170b96) (w 0x5542d9850b09ea 0x1e7c09f89170cb2 0x18ec14f861d008a 0x2e8462c88371742)))) (q (q (q (w 0x20c339866f106e 0x1bbc4c840018002 0x2d4411a85cd0676 0x1acc194832d063a) (w 0x1acc4c840318c3a 0x14cc018863b02aa 0x287a025c4970c3a 0x554359804b0aba)) (q (w 0x125c29980310c76 0x345454040318c3a 0x1d743f68a85114e 0x201c1948533092e) (w 0x15bc453404b8cde 0x127c19f8c510c52 0x1a4c4618257128e 0x1ec406d8497021a))) (q (q (w 0x20c43488208107 0x12c04f80c30cea 0x60427a850714b2 0x201c3ca87b111ea) (w 0x14cc32383050062 0xdf2018c66f0002 0x1792025c27f05ca 0x16ac2e680838862)) (q (w 0x22b45d084f5162e 0x26c432385811062 0x23ba09fc8370fe2 0x4342c88c4f121a) (w 0x5bc29a814d0fe2 0x230c34c869f0e02 0x184c21f849f0dfa 0x15dc2f68653076e))))) (q (q (q (q (w 0x164c3eb8acb14fa 0xcfc12d825f1062 0x20cc3148b0b136a 0xc844d885cd027e) (w 0x20dc5ad80450c8e 0x1fc44b587810302 0x20c209fc79f01c6 0x18ec0aa814d8b02)) (q (w 0x18541068c9082df 0x1f5c3ec857d0bda 0x20cc21a84310b26 0x20c458b85cb02de) (w 0x4fc479815509ea 0x20dc5d0863b0c3a 0x13d419b413f8fe2 0x21f44378c510b9a))) (q (q (w 0x2d6c09f880b0c5a 0x125c01887f1106e 0x19bc33980010a66 0xca42948a4a8063) (w 0x16045c2413f8a5e 0x4fc1aa843d09ea 0x18745d086b30a5e 0x13d428388ae827f)) (q (w 0x4fe09f880711ea 0x5be17281c5056d 0xc43378001027d 0x446b88368003) (w 0x6339866f0062 0xc619688bd0d69 0x153419c82fb0c31 0x13d423586ef082a)))) (q (q (q (w 0x18ec30e8b0b18a2 0x16cc11e85ea827f 0x1964398813e8543 0x314450284f50b9a) (w 0xa8209fc63b0c3a 0x8ac1b242a18862 0x334249430d8452 0x44005800f072a)) (q (w 0xce630e85b70eda 0x1db203fc25700fd 0xd9647b8c7f0c7a 0x12f4177862d0061) (w 0xed630e83551232 0x1acc1da84fd1231 0x160c44843b58c3a 0x21ba1f4c7e3111e))) (q (q (w 0x1fac2a282ef0bba 0x23741aa837907d2 0xfa2200c61d082a 0x1874359840109fa) (w 0x14fc1c143b5876a 0x16cc18e88bd16a2 0x291c5d384fd06aa 0x10061da861d0d66)) (q (w 0x145c21ec0110199 0x18241c18c130362 0x1f6c01888bd16a2 0x16cc29083051742) (w 0x13f41aa831d174e 0x187435983e90c3a 0xcea1dac3b50802 0xddc4a985cb0a5e)))))))) (q (q (q (q (q (q (q (w 0x1bbc48b8ba709ea 0x125c2d5861d1742 0x10c442e81328677 0x13d418e8953046a) (w 0x7043778917174e 0x4ce2d5861d1742 0x4ca18ec1b10fd5 0x4ce00083b50676)) (q (w 0x1ddc19dc00b0879 0x15143cc849508a2 0x187419783790daa 0x124a1bbc31d09fa) (w 0x4fa1dac567179a 0x2e8431688e510fa 0x172c150886e827f 0xfa60008d048543))) (q (q (w 0x17ac3d582690941 0x205c2e584310a5e 0x13d43c689530542 0x16ac37781550a16) (w 0x20bc31d8ba107d2 0x4ce09980010ffa 0x10065d385b116d9 0x13f4377443d8266)) (q (w 0x4ce099843d092b 0x176c194859b0311 0x112c3a541898a9e 0xdac134826b0bd6) (w 0xd0450188c50da2 0x78c29787ab02fe 0x26d41508891102e 0xc2c4d889530b9a)))) (q (q (q (w 0x2e84377891709ea 0xfa42d58189105e 0x430e87e30f1a 0x1bfa099c13312d6) (w 0x1004099417f8a2e 0x2462099c133092a 0x93a0c4c61d0d66 0xeec43341e3955a)) (q (w 0x93e44785911232 0x31320c4c0010311 0x252c17c81db04be 0x219c5858067159e) (w 0x105444785911232 0x76e30e863b0cb2 0x246443380670a85 0xba419b888f0b22))) (q (q (w 0x2c8a0edc41503b6 0x9ae30e813f0542 0xf04033844507ed 0x164448c886711fa) (w 0x76c27a8953111e 0x148a0edcba1008a 0x2c2c4a5825b04be 0x187409f82ed1232)) (q (w 0x4fe46e84150c76 0xf641e48613104d 0x164448c8a7d10ce 0x4fc19b83210b9a) (w 0x187424b84150cb2 0x1ae209fc63b111e 0x28c40b82a181be 0x125c3fe826b061e))))) (q (q (q (q (w 0x1caa0c6c82f031a 0x7cc106868515e6 0x41418086151362 0x17441378c4b0176) (w 0x93c433835d1616 0x2d6c43785911232 0x1e344a985cb031a 0x1dac09f850b09ea)) (q (w 0x223c0c48ba103b6 0x4099861d092e 0x13d428389528177 0x8d209fc365020b) (w 0x18fc6458c4b0dd6 0x20a0c4c5ab0c1a 0x2ec2d5813f0b96 0x1b9c35540838002))) (q (q (w 0x4462f87250f46 0x254442a8a4b0016 0xc431685170a4a 0x2e842ae830506aa) (w 0x148430e84fd063a 0x432386770e72 0x136a05dc3670bb6 0x9fc183413f8146)) (q (w 0x2ec099418d8452 0x18ec2a440bb8106 0x6a44c18ab30932 0x6a627e861d0fd6) (w 0x6a40edcba10b41 0x1f6c4a88b8c8353 0x30444ff8acf073a 0x6a40ed84fd0976)))) (q (q (q (w 0x145c32b87c88353 0x1ae452541db9742 0x1f6c28b830b013e 0x13f430e8ba106aa) (w 0x76c25d86d502f2 0x332106c4fd01be 0x2c3bb8011053a 0xd5428b861d0e4a)) (q (w 0x42c27e861d1742 0x56c19d424f8352 0x2e841aa87db0a2e 0x12ec36a84fd0c3a) (w 0x6a4085820d049e 0x173453d41a989fa 0x1f3419b826f03b6 0xeca0d4c1a909fa))) (q (q (w 0x76e27e861d1826 0x4cc05d85210351 0x6241b240bb8106 0x13f405d818991ee) (w 0x31cc041c1330106 0x161444840bb8002 0x187408283230267 0x4ca0d4c82f112a)) (q (w 0x339c0d48ce90c52 0x2254118882f0176 0x20d2000c0830002 0x20c54140bb897a) (w 0x441ca8b728267 0x145c4a8876d0016 0x6a65d385b7097a 0x6a4106c5170671)))))) (q (q (q (q (q (w 0x2e9c27e830511ea 0x29643388b16849f 0x16dc127826b8a2e 0x40418ba70266) (w 0x4cc29080008267 0x2ec0d4869c8267 0x6a631d84fd0c3a 0x13f430e8323008d)) (q (w 0xa7642f82be849f 0x23d40d4820d049d 0x20c27e8ba7060a 0x6a600085210002) (w 0x2b8402b805f0281 0x1a7421184bb07f2 0x13f430e8a1b1482 0x9aa0a0cba70c76))) (q (q (w 0x2e9c0a085b70a42 0x404181330352 0x20e04580cc8003 0xca40b785bd180d) (w 0x187427e8a1b0c22 0x16c430781da8267 0x18741bb8c070cb2 0xde42a2414189fa)) (q (w 0x83632c869d0353 0x122c0a381a90f81 0x504106860f03b6 0x2dca0a0c4fd0c3a) (w 0x18743b683390272 0x3c1ca413989fa 0x67c063860f0aa2 0x13f43b6813916e6)))) (q (q (q (w 0x51e16f8b3a8273 0x67e022800115ad 0x18b413f8031028d 0xca4037804a8353) (w 0x1484282832280df 0x230c1db8b0883b7 0x774349857d118a 0x83606f88c70222)) (q (w 0x114000859b10c5 0x93e02280010fbe 0x239c13f863b0dc9 0x19cc337882b10fe) (w 0x9ae30d854f0c8e 0x40228877049e 0x3bc17a42bf833e 0xc442f784470a0a))) (q (q (w 0x3be30d85ab04fe 0x218c077859710fd 0x93c15f819f008a 0x111c388424f8002) (w 0x21fc47386ef0a0a 0x191c127882b0ce2 0x67c2a78001008a 0x164c43c419f857e)) (q (w 0x4022824f8fbe 0x2dfc30386b4857f 0x70467386390ec2 0x191c337887f11ce) (w 0xafc30d854f10ee 0x2d4c0008045033e 0x706000804510ee 0x33ec176c58110f5))))) (q (q (q (q (w 0x21e443b866f10fe 0x21dc13580450002 0x2d4c0e08001008a 0x706022800110ee) (w 0x1d8403882731559 0x1c60e0819f057e 0x21fc3ef858f10f1 0x1c6000804500e2)) (q (w 0x1f7c0ed858910f5 0x186c00080450382 0x172c282407180e2 0x239c37784550bca) (w 0x153c323867110fe 0x1c441582bf04d7 0x7040cf8001008a 0xafe28b800a80e3))) (q (q (w 0x26dc17a43058a42 0xbb429085c50a2e 0x11443c81c1033e 0x40228adb0002) (w 0xc1e0d888be85db 0x3be077826b1055 0x20ac0ed858510f5 0x3bc43f861b04d6)) (q (w 0x67c0e0807105da 0x33a2000c001008a 0x122a038c62d10fa 0x2d02077c3a3097e) (w 0xb9c575419f897e 0x2c606080b08383 0x1c7a0edc3a307e5 0x2ce2135c05700be)))) (q (q (q (w 0x165c40842ed839a 0x16143b943119042 0x534419431d8ede 0x20c42c88828866f) (w 0x1e442c287948673 0x1e1c2cb87948677 0xd7600583948683 0xd9640085870fed)) (q (w 0x181c5b8820905b1 0x3f41cb436b8c2a 0x34341a48d0a86ef 0xece35283b486f3) (w 0xfba1daccf30fad 0xb621f4c3f90072 0xdbc5d840fd81fa 0x100630b8609155a))) (q (q (w 0x10f6222844f0015 0x2720c4c4fd0311 0x1484592409d88da 0x12561a48a008897) (w 0xa1207ec1f901f9 0xa160f882dd0c62 0x87216ec2e30935 0x8d4533856904ba)) (q (w 0xa5c14a839113c6 0x272c11a44a18c16 0x190432187d10aea 0x17145c08b770c1a) (w 0x32c54444c786a6 0x148e2e38ab68a0b 0x15261be830916a1 0x7ea0efc1df03c1))))))) (q (q (q (q (q (q (w 0x7862bb85750082 0x13b415186bb0c9d 0x2aba2a6c3150156 0x222a2aec0ab184e) (w 0x25ba2b3c82d0ce2 0xa3c631456985be 0x61439e428f8bee 0x60c3a141858326)) (q (w 0xb620c2c1850f3e 0xcb432d41938082 0x17ec5d445838b66 0x22cc16d8ae68b1f) (w 0x1bc0c681e28b7b 0xdf20c6c61d09fa 0x192c35641e38a22 0xca416d806f0eae))) (q (q (w 0x295439045cf8526 0xb3c30286330116 0x1064144867f05a2 0xca40e8834b06fa) (w 0x2cc459c80270526 0x103a31cc2db15e2 0xb6c31c85bd0a76 0x103e0008647167e)) (q (w 0xaa460387f31755 0x8a419681fd049e 0x18cc07d86ad05aa 0xb5614d800d0012) (w 0xb54196cb670fc1 0x147443a42d58002 0x16f6000861d0a77 0x4da31ec0010a75)))) (q (q (q (w 0x11a4257807b019a 0x13f428c832d026f 0x416a85bd0c7a 0x288c1c842d5881e) (w 0x50458a8b6916c2 0x11a425782a900f6 0xb54127832d0a2e 0x4e203dc001081e)) (q (w 0xeca09cc4af0a36 0x1954603860d0c1e 0x21a43b68b650b6e 0x186c31e84fd0272) (w 0x428b840f00f6 0x5062cb886480f7 0x22cc16f840105e2 0x6260c4888b09fa))) (q (q (w 0x16e431f834b03c5 0x4e40c48c070cb2 0xb7c000851705da 0x4e630e84fd00f6) (w 0x1ec0c6858d1115 0x62609c8001110a 0xca403787c10265 0xdbc3e0801080df)) (q (w 0xa6c07d82d30a36 0x1bc5e788b3026e 0x4e40c486330552 0x14ec03d82df0a2e) (w 0x25bc556406f8002 0x173a03dc2df06de 0x2cc417683710116 0x4ce28e8cd881f7))))) (q (q (q (q (w 0x257c15381bf0435 0x35c09bc10d0d2a 0xdec556807b03d2 0x3ec3fd81330616) (w 0x22cc3c58179014a 0xb7c28e8769179e 0x3ee037804508ee 0x1f8430f863916cd)) (q (w 0x4ce037804501f6 0x221430d87070ec1 0x164c432888b110e 0x1f842cd85990b12) (w 0x1bc09980fb008a 0x3ee2d5888480df 0x1ba099c04915ed 0x6c43b1406f8a3a))) (q (q (w 0x11417a406f80de 0x17ec474413996ca 0x6363028b008313 0x6340c489490ca9) (w 0x4fe18a813e8313 0x123424884cf0a25 0x10449841e38c4a 0x185c3de42d58e1e)) (q (w 0x29cc50442ed8c06 0x22c081437183a6 0x1cdc02d86e08767 0x1eec17181f1043e) (w 0xb944f38ca8843f 0x14ac2938a4a8803 0x133e00087fa881f 0x123228cc4fb147d)))) (q (q (q (w 0x12bc245451b89fe 0x16e6312848a8a77 0x1044205851d07bd 0x45fe43df880a) (w 0x101420583df16ca 0x12f428d45bd8822 0x173e31289e88a37 0x2a62302c0c10921)) (q (w 0x102614982db0812 0x157231cc0c317d1 0x2e24654455d862a 0xf2c291463d8572) (w 0xae01583328a47 0x28aa199c3a30e09 0xccc5a0463f84e2 0x1ab414c82348667))) (q (q (w 0x13ec277800a8c97 0xba4361402b8056 0x194e3128b9a8c9f 0x31d232bc4fb198d) (w 0xb7c0f88d0d0532 0x28c18a82a68ce3 0x19d62698148854f 0xfca329c46d0ca5)) (q (w 0x14622b83c900a2 0x86a33bc46d0921 0x1812346c2e504fe 0x13dc24743a5874a) (w 0x146e05e851a8c0b 0x32ec1fc844d135d 0x1b7c27043a7874e 0x17cc2fb86ec8d3b)))))) (q (q (q (q (q (w 0x15742f8854c8be7 0x23c1c9454d8be6 0x22ec0ea45f1804e 0x17de2da8ccc8be7) (w 0x144a352c0eb0959 0x127a355c403081a 0x37c4618b7d14a2 0x1ad61d4897a8d5b)) (q (w 0x23235dca210ccd 0x236148885108ce 0x332148c2650469 0x9241484467800e) (w 0xa4617c85ef0bda 0x1b16333884306f9 0x334a368ca2b0701 0x9e236fc1a715de))) (q (q (w 0x274213cca3d0c7e 0x18fe2ba85770082 0x2004263c631098d 0x190433346e18b12) (w 0x7ec52586e586ae 0xb542e88b6f0b8a 0x1b844e286291702 0x16243fb88010a96)) (q (w 0x176c2c988a50b36 0x14743fe46e18402 0x1bae2278bd08dcf 0x10661398aad0831) (w 0x2892291c62f0a45 0x1c1e3b686ed8b5a 0x201a388c66f0ff9 0x2682398c7f70b2e)))) (q (q (q (w 0xb541e74735839e 0xd9457187398e1e 0x1cf6336880886cb 0x28923a1caab1011) (w 0x19bc40347538b5e 0x18ac6738ce88eab 0x12a40d183f08eaf 0x1745ed41a38c02)) (q (w 0x1c4428e84ce8953 0x1d760a787d28e23 0x133a3b1c4571635 0x1b843ae47778dce) (w 0x16c42d38711100e 0x201c267840f089e 0x10e2370c7770e22 0x267c2a24439899e))) (q (q (w 0x10e624b84388e23 0x76e02b83c303b5 0x119a3aec0c11571 0xc43aa4467801a) (w 0x2ac4d289c28eef 0x1c0c484870b0d16 0xbac0ce86488e07 0x19c1e28b908e17)) (q (w 0xbe411e853c8f03 0x1da4051878a8a7b 0xf2435347878ff6 0x21f426c479f8c62) (w 0xacc13282d88f73 0x1ee2132c63103ea 0x152c31882d905f2 0x183c11586230526))))) (q (q (q (q (w 0x1ee604b847108da 0xa4c17c82cb0571 0x16fc14380108597 0x15942b084230762) (w 0x136454883210556 0x24311854b0c62 0x11c4236860f0456 0x1ee2155c473012e)) (q (w 0x188c04882ab0596 0xaac4e986188557 0x188c318854b0526 0x42117c22b045e) (w 0x2e3c30c85d10c82 0x92415e80b70122 0x7442b285610846 0x152c31881f5046a))) (q (q (w 0xaae11786230526 0xb2e16c865f0c31 0x188c149808b0122 0x18c42a582ab0aee) (w 0x158412482bc8123 0x8d2155c62303a2 0x8bc04882ab0d9e 0xbfa048c2930a96)) (q (w 0x103415e823508ea 0x15841e78b8f0b5e 0x188c00381d30f26 0xbfe339872a845f) (w 0xaf42df83210469 0x15845c783ad0556 0x74c3c9822f0aca 0x15d415981f90726)))) (q (q (q (w 0xa4c2a586310aee 0x31e2117c0910c46 0x174c43e809b1362 0x152c42587cb0c76) (w 0xace11786230526 0x74c5a2879f0761 0x101c2df89ab0ac2 0x18c44e9861908ea)) (q (w 0x24431182930a96 0xace11785c50566 0xa45c7879f0721 0x152c0e882ab0aca) (w 0x103604886230526 0x1e4c1e742b38566 0x99442c803f0726 0x152c15981f50baa))) (q (q (w 0x8be11780910526 0xe42132c62317d5 0x74c159c5651412 0x15dc2ba81f90726) (w 0x8bc04886230a96 0x16f438f43cf8c62 0x188c15981d308e7 0xaac242856489b3)) (q (w 0x197c43e861903a2 0x7e442c803f05b2 0x188c149854b09b2 0xf3c318822f0122) (w 0x15d2117c3cf0b8a 0x74c1e7c3930b8a 0x152c04882b309b2 0x1a9a159c6230c62))))))))) (q (q (q (q (q (q (q (q (w 0x16fa242c631079a 0x158400583210b8e 0xa45a283ad057a 0xc86311854b0722) (w 0x74c1ef85c50e3d 0x8d44d183210aca 0x15ec2ba81f5081a 0x24431182930c62)) (q (w 0x152c11784850566 0x323432885be8643 0x11bc11a861903ea 0xeb415e800b1346) (w 0x74c2b28561171e 0xa4c318840d0726 0x121415980910c46 0xc841e583c50a96))) (q (q (w 0x19a44394091845e 0x6463218190845f 0x2c1a07ec63101f9 0x188c1a589e703a2) (w 0x2b3455e88368567 0x1f7c02287e08643 0x27cc5e488948797 0x10363b6855e87bf)) (q (w 0x1b3c0e4872d0469 0x1032237c631090e 0x8c216440d8c42 0x11cc1e48b128047) (w 0x18843b6846e890b 0x15840e483d8890f 0x11bc16584230532 0xb2e3e2854b0c62)))) (q (q (q (w 0x11be43f8c311589 0x11d4165861b0641 0xfc2428b59090e 0x11cc00781f9079a) (w 0x122c27b846683f3 0x1bfa165c46b0922 0x257223ac4ef09f6 0x25f416782210532)) (q (w 0xb8e10f82e300ce 0x121631083a30ea5 0x121e1c9839107e9 0xb8a26cc44f07f1) (w 0x7b418f42e383e2 0x248462488cf0aee 0x152c31181cd171e 0x190c1ec457585d2))) (q (q (w 0x188421243d98c1a 0x10ce5428432884b 0x24d2082c4fd0209 0xd3c2b445bd8c4a) (w 0x13ae30d84ea8ad3 0x3ba0b7c32502dd 0x32c1b840ef8c42 0x171e25d891486e3)) (q (w 0xaca2eac4710d49 0x14f414842b3869e 0x64630681908523 0xe9a03fc0df00fd) (w 0x183c0d143a780be 0x4de05181368347 0x194643985871151 0x197e45485811141))))) (q (q (q (q (w 0xc742c38a7b0ec9 0x279c4f182630ede 0x1a965fc8511064a 0xd241a5851113f1) (w 0x2d621a4c1f1050a 0x34a353c1f10f6a 0x2aba069c4771842 0x1cbc34d83b7146a)) (q (w 0xe9c05c8ad915a2 0xdb409780d701a6 0x11dc03382eb025a 0x6c42608461008a) (w 0x16fc0cd8a4c81a7 0x9c1fc8563089a 0x6c409780450052 0xfc537419b8982))) (q (q (w 0xdb40cd8473146e 0x152c0d884c1025a 0x66e06984331506 0x2a0c2a580e91725) (w 0x166445843a78866 0x19f45b145bf8fde 0x23c684855d051a 0x23e2df8129015a)) (q (w 0x15742a28cab1a11 0x2d8c1e083e5051a 0x11cc04780e9074e 0x11840cd805d00aa) (w 0x347c21981b10982 0x23e02280d30b7e 0x44c2a283dd0ac5 0x11404985f302c6)))) (q (q (q (w 0xf242398cab1506 0x1512049c4330782 0x32ac049812707ca 0xf041e48473015a) (w 0x342421981b10982 0xb845b1828d0aba 0x1142df8461011e 0x2e4a049c0d31a3e)) (q (w 0x2a0c056c54b001a 0x13cc388419b8866 0x11cc02a83f710ae 0x6c426080930336) (w 0x2d8c146855d1a12 0x16fc230808f05c2 0x24e0698d1f008a 0x2e409385250211))) (q (q (w 0x24c004800700ba 0x2d8c146855d1a12 0x347c2df808f05c2 0x1184022849701a6) (w 0x26aa004c1b10982 0xf841f2855f14e2 0x1141e4847306da 0x188c219854b0982)) (q (w 0x244056408f9506 0x29ba049ca830866 0x23c0498473146e 0x130454184330a96) (w 0x11c0a58472811f 0x19c26586e306da 0x241738a8d011e 0x2623b84c10362)))))) (q (q (q (q (q (w 0x2423b8c21019d 0x24742ff857a811f 0x343418c808f0c7a 0x11c1e481f3130a) (w 0xb9423980570dc6 0x29427689fc811f 0x30e43fa869b02f2 0x11c1a48ad301be)) (q (w 0x248c049c96915b2 0xb940048461008a 0x24a056c08f001a 0x24e1728461008a) (w 0x2b1405cc5851151 0x1f1c34a890918da 0x1a940f688b50676 0x8d4021821b0ad2))) (q (q (w 0x1b8c0b782b70a22 0x24c31181cd17f2 0x2b404f808b0166 0x1184022808f052e) (w 0x24a047c2e50012 0x24047805f0dc6 0x11dc61080d0811f 0x1dd2049c08f0012)) (q (w 0x2ce02280ad94be 0x167c2ce82531039 0x208426d8806819f 0x1a82068c6690c9a) (w 0xb1c0e1825105e6 0x2bfc11c82c50036 0x37c65f828d13ca 0x11ec06888091046)))) (q (q (q (w 0x257c48480cf08fa 0x208a00dc461008a 0x33e37b80450466 0x33c33482331041) (w 0x34456c40cf8dee 0x242400d847b0a9e 0xb7c05980cf12be 0x1184022809f0126)) (q (w 0x24e04782010012 0x1dd456c854f0035 0x11ec4af804501a2 0x2400dc4611212) (w 0x2022059c08f0402 0x19a4068c7750152 0x2402280b3185e 0x2f3c61840b3811e))) (q (q (w 0x161455788a881a7 0xcd45e7846f0676 0x426230804508ee 0x1e7c1c9809514b5) (w 0x152c427896d03e2 0x2cc484810905be 0x1a6a04ac009011e 0x25456c8aa7179e)) (q (w 0x2404780b301a6 0xd2a04ac909008a 0x11c5228671038e 0xb7c04a805f005a) (w 0xb604980450166 0x88a049c7b500c5 0x9d40e488030c6a 0x1a9c18e80470126))))) (q (q (q (q (w 0x23c00482df01a6 0x23e01686f70d2a 0xb404780cf0159 0x22e2016c009008a) (w 0x24e06f808f8dee 0x242432e864d08f5 0x1184054809312be 0x1145de85be8127)) (q (w 0xc2404d8618812b 0x18fc2e9823513a6 0x125c19f83810c52 0x152c15581ad08ee) (w 0xc9c14582b90866 0x27c4848c6d1a12 0x2d8c0498d1f0c46 0x26e54180450b7e))) (q (q (w 0x32ac11a813b0131 0x15dc1e483930ba6 0x2ce31485d10b4a 0x37c04d82c903ba) (w 0x16644848c6d1a12 0xa2c1558793012a 0x24c68f84330a96 0x340c541854f16c6)) (q (w 0x2a1402285bf0012 0x2bfa04dc09f005a 0x77a067cb6301be 0x17e417b80b3046e) (w 0x77437d868301f2 0xb1c16288b90f9e 0x29c05080cf0136 0x342406f8461013e)))) (q (q (q (w 0x2542cc890918da 0x2d8c0498d1f0f26 0x1142df854f0006 0x10cc2a58b2b150a) (w 0xb40048d031506 0x22f4157837e812b 0x157c0e8811302d2 0x11ec1cc84dd0aca)) (q (w 0x6b4193809508fa 0x11844848c6d1a12 0x347c31184330a96 0x246818b630126) (w 0xb454180450b7e 0x340c5b180df011e 0x1272047c02d0012 0x1a542308af919a2))) (q (q (w 0x149458140938dee 0xd7c03c409581b6 0x11ec32682a3051e 0x254049895f1212) (w 0x216c52c839f089a 0x19a42e885170fda 0x1142df83d508c2 0x347c054854b0a9e)) (q (w 0x10cc541808f0122 0xc84004802d1a06 0x2e44584009808a 0x1e5c5d6831e805b) (w 0x19b45d6833080f3 0xaf415d82e500f2 0x1284022809f014a 0x152c3c9800904ca))))))) (q (q (q (q (q (q (w 0x1e631181cd188a 0x202c60583b70e1d 0x2fe44f1868c811f 0x2562a58265039a) (w 0x23c3368ccf0379 0x1bcc37486991186 0x1184022807908fa 0x25462283990122)) (q (w 0x145c52b40798012 0x1d7c047c66d0ba2 0xaec23f8391015e 0x23c391409b808a) (w 0x128404a80790136 0x31141328793195e 0x240228623039a 0x168203cc2010a96))) (q (q (w 0x145c008408f8ba2 0xe3c14084870782 0x23c26080671822 0x23e004854b195e) (w 0x26e59a82071261 0x23e0048455011e 0x2ce1468aff058d 0x26e00484550135)) (q (w 0x77439289d51495 0x24c42e88517076e 0x1e42a58aed0e1e 0x2404d8caf011e) (w 0x16b40118cae80f3 0x28ac09e84948047 0xe7c376408f8c8a 0x2c1c9870e8137)))) (q (q (q (w 0x174405cc011001e 0x782067c54b0012 0x17142f4857704b2 0x33c2d6809b0bf6) (w 0x1e42a5800908aa 0x2e42d6874480f3 0x115403c8631050e 0x1e628b854b0012)) (q (w 0x19341c0817913f9 0x30c43be8cbf0616 0x16bc11a88bd17f2 0x1dec5d6827f0bde) (w 0x42c004845508c2 0x29451340cf81be 0x37c2c480cf09da 0x20cc2c487d6819f))) (q (q (w 0x3e606d8cc881a7 0x81c084c87d0d5d 0x1bac6018c4b0426 0x148452b839f195e) (w 0x1fbc28b80090c5a 0x11403c88a90b12 0x2ee41cf8950824f 0x4ee24b8c1113fe)) (q (w 0x20e465f836915bd 0x1bac0e6827f1012 0x2bfc2908a57195e 0x208c09d877501be) (w 0x22a42c487ef024e 0x145c03c8009008a 0x1a2c4f287f0824f 0x118460586fd0cda))))) (q (q (q (q (w 0xfcc1db8c3f1876 0x6fc1cf827f042a 0x215209dccaf039a 0x193433d413d87b6) (w 0x292c65f80a90126 0x8d406f839117f2 0x44005800f162e 0x11845d683db0e4a)) (q (w 0x17bc2d786eb0a2e 0x49c336800908aa 0x145c00486eb027a 0x19b42908b168127) (w 0x49c09d827f0a2e 0x24e049800908aa 0x105c09dc5210dfd 0x1fa405380a10716))) (q (q (w 0x1e6c0c1807e8297 0x9ec14183870e82 0x1f4c193838104e6 0xb24163833f051a) (w 0x37c2b7814b15fe 0x60c027414b835a 0x1b6c3cd802f0d1e 0xfcc1cd85251772)) (q (w 0x10c2748399002a 0x27dc3e3847b08fa 0x2422a83d5092e 0x1a6409380790a9e) (w 0x127437b89090dfa 0xe3200ac0df08c2 0x60c0b681e500fa 0x170c3a081310ae2)))) (q (q (q (w 0x179414180990a8e 0x16b437585030abe 0x1e6c37f8417073e 0x11541ea85250a42) (w 0x1f4c31187e90a9e 0x29c017c0a90142 0x242438a8015013e 0x1bf437b86f90d3e)) (q (w 0x1184067814b093a 0x19b43eb80df0a2e 0x49c00480790fce 0x6404f802e802b) (w 0x31b4231847b0ef6 0x1be434f89090e2a 0x118424e86fd0dee 0x19b43eb80df0a2e))) (q (q (w 0x137c00480790fce 0x1ba200cc127002a 0x1fa4053838d1112 0xfec1fe875901be) (w 0x15b41de808d144e 0x137c31b80190ade 0x1d643f380df002a 0x153c1ea80930faa)) (q (w 0x56001812700f2 0x1a6414181330e99 0x1ebc5c286fd0dd6 0x34c29285211172) (w 0x1dbc40d80df0cda 0x2400a82010b12 0x56093851700f2 0x1d345e781330fcd)))))) (q (q (q (q (q (w 0x1e4433680751066 0x242429b8c6d085a 0x1bf437b87830d32 0xe7c2d688b90bca) (w 0x14843d78b8501b6 0x145c22a84970a4a 0x1dbc0048079024e 0x1bfa00cc01500f2)) (q (w 0x172c13b823b195e 0x11542d789cd1812 0x25341088804805f 0x8d408183f30532) (w 0x440058bb90722 0x13e290852512a2 0x81c10986af1895 0x11540278caf0dd6))) (q (q (w 0x2eb42c4802f0c5a 0x8c47d8bc0809f 0x17943c185370a7e 0x13c37f839f0b5a) (w 0x125c017852110fa 0x145c03c800908aa 0x642c48015024e 0xe7c2d68960802b)) (q (w 0x304421a8b168033 0x19b400c813b060e 0x2422a84970b12 0x1304093851700f2) (w 0x6438d402f802a 0x145c00a84c1005e 0x2422a849700f2 0x54022823e802b)))) (q (q (q (w 0x243c1c040198012 0x279c025402f835a 0xbc3c8854d1002 0x197c2da85cd117a) (w 0x17bc2d48a7b008a 0x115400a8a1f04fe 0x145c5c2402f8012 0x1eb200cc019005e)) (q (w 0x15344c8884901f2 0x197c23084ed014a 0x16a41838347008a 0x5450f827f0bde) (w 0x642c0800908aa 0x2bfc4e382c4805f 0x1ffc06f828d197e 0x6b45e78baf0d52))) (q (q (w 0x642c0802f0f1e 0x24183827f068e 0xcda00cc015143e 0x11432f80190cda) (w 0x164c3f74019802a 0x164c418402f9142 0x19b459a8b810fae 0x26244e7404f805e)) (q (w 0x13c4ff85c500eb 0x2e0459a407988aa 0x1dd4336875f00fb 0x2422a804500f2) (w 0x189a046c019002a 0x24e00c800908aa 0x2940b38c410f2d 0xc043ce87c3013e))))) (q (q (q (q (w 0xf645bb887d0522 0x14942158427030a 0x1d8c2f289cd1896 0x24c2e28b35139e) (w 0x2422a8045009e 0x560468019002a 0x18344e982590aed 0x16443e440198c52)) (q (w 0x111c22882050172 0x13e2e28517139a 0x111c22882bf0761 0x9dc2d78c030bde) (w 0x13e02787790932 0x2f4413f866d1065 0x2664548b8508a2 0x9fc050c66d1051))) (q (q (w 0x21cc102845117a2 0x26400a80450b0e 0x5402287790932 0x2e0433683388133) (w 0x171439c8ae50e66 0x125c29085170132 0x11dc00a804f008a 0x2661618928809f)) (q (w 0x156c006800703f1 0x101c201854b109e 0x21cc2cb88b0814f 0x33e33488708173) (w 0xc8433481b10ee5 0x2ac05287310d3a 0xc843348a87144e 0x11405c847709da)))) (q (q (q (w 0x2c4c520829d014e 0x149424b8015009e 0x6c37b8bde81a7 0x21b43fa87b1185e) (w 0x6e02283210cd2 0x3e63d285970f61 0xd0419081ad0035 0x29c188852501a6)) (q (w 0x290455f8b13092e 0x5402780b9053a 0x19a4225401b808a 0x11400a804f0172) (w 0x2c239401b8036 0x31140e68ca4809f 0x1fba053c54b0c46 0x3f2069c8730b36))) (q (q (w 0x177c11140fd86a2 0x29c2ba85610042 0x152c3118c45039a 0x1f7a010c2e9012a) (w 0x20b2093c87b0b12 0x1caa098c82b0036 0x4d2099c0eb01ea 0x2d42b941358c5e)) (q (w 0x52e00088868277 0x25bc0b3cbf50469 0xa640b3416d96e2 0xa640b641678c2a) (w 0x9f466e416d85a6 0x66e00087ee830b 0x17f4320809b14ad 0x24c413081e0837b)))))))) (q (q (q (q (q (q (w 0x22a431485c50a96 0x8042c485bf005e 0x220400d888c8387 0x7e625e84b703bf) (w 0x81e23584ef05e1 0x7345fc85110435 0x6543a8421385ca 0x122446981de8467)) (q (w 0x7e403381171946 0x6c28e888c83bf 0x35c06f8680846f 0x12c4c788bc8473) (w 0x22422b80d2847f 0x2ca40d582830386 0xbc4ee86230ea2 0x444021823f0fde))) (q (q (w 0x8e445c86fd0d32 0x2940688797165e 0x6c44b809f0152 0x180c0b640898216) (w 0x16243f782df120e 0x18b426388a90cbe 0x36c4118b050f66 0x2243e180d701be)) (q (w 0x6c44b8b5513e6 0x2962948a568113 0x14bc51585cd1426 0x27cc1ac81a10506) (w 0x65c41c81950ea2 0x61c3d9818f0f2e 0x22600d88970112 0x2b02068c6df16a9)))) (q (q (q (w 0x136c163830b044a 0x197a0cbc823051a 0x1c7411181f3039a 0x202405f80af1946) (w 0x65e04f81dd032e 0x6fc05780991011 0x2c9c517821b0e3a 0x1a2c3398839032e)) (q (w 0x139434386f30d92 0x225c23080d10f2e 0x27c04487750036 0x27cc44b40999046) (w 0x2d520cbc01b01a3 0x225c0cb81a184fe 0x18a04cc0990036 0x255c39b875b0476))) (q (q (w 0x285a0cbc2c10e3a 0xb40768277022a 0xa410f82230ca2 0x328c0cb8007004e) (w 0xa6c33e8b548053 0x125c04c802901d2 0x2243ba801b112e 0x2661758b548053)) (q (w 0x1dd400d88970052 0x26444b40298112 0x26604487750036 0x87c32883030059) (w 0x65c3dd865e81db 0x3b607681c70392 0x45600d8b55112d 0x65c13f81cf0445))))) (q (q (q (q (w 0x3a4016865f1946 0x3b60768a1705ba 0x7fc36f8ab10cfd 0x314371827f007a) (w 0x1944016865f00ce 0x2f9c574419781da 0x27cc0e1c27f1596 0x4540cb801b112e)) (q (w 0x71e04487750132 0x171403389971705 0x71c56c8ae504fe 0x2640448775032e) (w 0x171432f4197822a 0xe6421f8bdd0bda 0x9fc40484790a6a 0x27cc05589090e02))) (q (q (w 0x2f7c51386f71186 0x1ecc560879709ca 0x19243858179034e 0x4540768823032e) (w 0x11dc24b80290132 0x1dd400d889708c2 0x1b9452b40298112 0x18a4263851503f6)) (q (w 0x24c42e88b550b8a 0x1624454854b05aa 0x1fbc2df802f01a6 0xa600d88970052) (w 0xa22044c05d0af1 0xdfc11e86bb1716 0x2a5a04cc3530706 0x23b419040ed8152)))) (q (q (q (w 0x22040fc84891946 0x34606882e90052 0x220406887470641 0x1e432f40d18052) (w 0x233c339889715ca 0x1e606882e91072 0xba406a81df11d9 0x346014888100f2)) (q (w 0x35408ac1f902e9 0x220417480d100f2 0x172445840798052 0x99c2c5866f1152) (w 0xdc02a803310e6 0x1c740b2806c8067 0x28a41bd836f0066 0x220442682b90a0a))) (q (q (w 0x225c3f78029167e 0x4a40d7812b022a 0x1c7402a80d28067 0xcc30b82970eba) (w 0xa459f88810256 0xcc25f80d28067 0xce03c80291102 0x3463378a4f1161)) (q (w 0x185c06ac97711dd 0x2cfc019811b0c72 0x4560d880291102 0xa44408b3f01a9) (w 0x123420e83f881ab 0x185c15d8a9d03c6 0x45c08a832501aa 0x2cfc03c80330236)))))) (w 0x34c0d880291102 0x20404340d580f2 0x206277876d0892 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,252559716987521837668862312452),(4,1080987619116638293),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,123708547719253),(12,1130534363857297580),(13,15100207189),(16,5111763977043072146530886829285529),(17,4888627757516640124024896825491624),(18,108313439338637),(20,138546787311701),(21,8302007727800624390277),(22,138554573111420),(23,138553767297148),(24,1139545961829769405),(25,41874596827894998875292531565035225175),(34,16979255381),(35,16108011748),(37,8892199942722308972713),(38,1139543210634780829),(39,8855419053362740609158),(40,8892371085555999580295),(48,139103724642493),(49,828762948294221974),(50,38219645829515324900525410516932485265),(55,139103321989303),(56,139102113947820),(58,9298244511516996534469),(59,8523368653936427344068),(60,623976489928871363097584959575),(61,76471679385118693416771734),(62,132506654998721),(63,3209981187697835974676),(64,38053715468737918420559320535016808588),(65,6641530511650326749316),(68,9298064320797154025596),(70,1013420422916120600),(71,8080543201829485658269),(72,127008962437301),(73,8301940162808613888085),(74,8892371100948961337513),(76,609139041998855948400764125328),(77,9003096602489420095689),(78,7859114700806403817619),(80,109964048703560),(82,1135020369486536828),(83,69823915646403678127333508),(86,138554572472344),(88,8855396506223854534768),(89,3210116305033915318294),(92,138554572865660),(93,8302025742199268319385),(98,8892235973167320187033),(99,8449599696438547423365),(103,131954818129992),(104,76169447907695937870332001),(105,138551888248956),(106,41874596827894999059773484750280294487),(110,3210102781588770308116),(112,188022327271443),(115,9297875169613139968124),(118,3210116303932994347033),(119,8449599694789079015577),(124,131954818400286),(125,9335137999113719414870),(126,8523265057399155974279),(127,611611296037914189755713912985),(130,1139532216055480416),(131,131956428742752),(132,9076640358562769764518),(135,9335047913926496157736),(137,138554573168781),(144,9076770979996205965462),(146,1076483467988934752),(147,126458065649748),(152,1013427578131185728),(153,8265109703064537825376),(154,1040457422434017446),(155,30575814025617213684602714348857794582),(156,9335034403677772824780),(157,9003002018649833971859),(158,72845824331042381855129624),(159,11363757329598631878681),(160,117661166870614),(163,869298094457880745),(165,139103657705574),(166,125357211312192),(167,1085497266528592041),(170,1139548160853319868),(171,137455128600766),(172,968373436022988947),(178,1031441426146336915),(179,73753367358560839656652969),(182,4990076950083712286217437892124822),(183,9002880402216092803241),(184,126456722694208),(187,1139545961628442807),(191,1013423179547607080),(194,7416460413525734752401),(196,76473265944738765915865238),(198,1130522268155822230),(200,1130530513351966886),(201,74356280566225577106915463),(204,124809201172684),(205,92367298945064),(207,8449568167941815607444),(208,1135039609128165473),(209,626462949805711934653841612936),(212,1139543209829392553),(219,990910129817165977),(220,1022440824767094985),(221,1040449724912705683),(222,623997648787383577479705337980),(224,65289853441463470026653849),(225,1085494519158808745),(237,69218862422775455957721223),(240,74357719596934550942761128),(243,262474118076930293647676858374),(252,1135030815719366780),(257,71637267500358471861739718),(258,981897982156275784),(259,1031448024424554697),(261,139103456428220),(262,589329277375936477927898816520),(265,1031430429688012966),(275,1008927826928844958),(278,117661167575174),(279,138551887798344),(280,16107962433),(281,9297807599672186118169),(282,12483674284),(283,138553565610069),(288,9335151485721332916377),(290,8892362091552025682056),(295,125358554021972),(298,8117540287063462060180),(299,1860034478551121942),(309,8855342471824217809008),(316,7121271975399375741073),(322,1040435979809628329),(323,9076883578784056991945),(334,16108011720),(336,26296350433634148407255060),(339,11363757328497979400217),(340,1139534415213011140),(345,1031430430359216309),(346,846777897163456660),(357,604180935829842289425464361095),(358,8855198339041673674776),(359,855785096552431766),(362,132506655170695),(363,1085473625686139025),(369,8523301086195570909334),(374,972894631259168916),(376,8449622216635707965641),(378,981901280825409620),(383,1008886589873487937),(386,15101165701),(390,864796144030818462),(392,131954818596918),(393,57127242354252312662450198),(395,76473450452711899523522708),(400,16913400000),(401,1139544861647274177),(406,125358688239702),(409,567041827846181653771925487748),(411,126459139588160),(420,8523265057949247512745),(421,106115691372716),(426,139104597278908),(430,8043730788922128744582),(433,1139548161054449852),(434,8892294527111382073396),(437,8375677594009993519254),(438,7969822190145161552008),(440,1031441425005715589),(442,26296350424615403810635796),(443,8375646055617254277252),(444,69822587354720234819076232),(452,30225949719762040749342724),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(466,73752444949314405024342149),(473,7895918115861831000198),(474,8301791526421677801502),(477,1085494517682479280),(485,1139528367697362984),(487,74357830277398990783824004),(488,1035941177416278150),(489,1035945575865442438),(493,132505044328624),(495,16913400032),(500,972891882211803271),(511,8892362086054467592393),(512,9002880402215824334996),(514,112709740839044),(516,106115154485383),(517,113809252466820),(518,8707894651365021622478),(519,118211191668788),(520,120406322233476),(521,8449626720235536687237),(522,139102986608813),(524,1139543212245393585),(530,75566940564456010818404530),(537,16108011688),(540,98962556772404),(542,1085487370991116421),(544,9298059812248247607377),(549,131956496498800),(556,869278299288141848),(558,1139531116745236676),(563,810733705035423879),(569,131951194325124),(570,8302030245798761267240),(578,8892371100950303678637),(582,990910679573102740),(588,15436906696),(589,1040432681274671273),(596,950370032562618505),(611,132506654875831),(615,139102583685172),(620,8892303533760948240520),(624,69218825493250814065942697),(629,1139536614974398665),(648,106115355779241),(650,132506654974145),(652,8302007727800557576352),(653,1013427027301343385),(657,1085494519158989007),(668,139104396026044),(669,73752777022235678772707524),(670,12819341489),(673,8892371076208741654664),(676,619042864544620918604867977370),(678,563009332753899549),(680,1139548160047816861),(681,1108017464158240809),(689,129757741613220),(691,131955758202966),(692,869295345141883030),(702,130857387475110),(703,1013427577728630870),(705,1139543211641413805),(711,1103486374659940518),(721,1085473625350676640),(723,105565196656692),(732,8117540287063797563573),(734,959370087072440467),(735,138554572603516),(736,1135037413527748780),(739,9003024534998502449353),(743,8117553797861740028052),(744,127008761307337),(746,9076770979995400216723),(748,1080995317645164718),(760,896314743211597958),(763,1085480223628460205),(770,73752555643291296035217556),(787,1085494517749522601),(805,74356059178275094559817878),(807,64987179210648400935698580),(808,138553901777020),(809,972894630655205523),(811,8892344072205713907872),(813,139104060407996),(815,138553902006396),(826,995397782834733202),(827,9002984002600916123795),(828,9076667382909313130665),(830,869295345343078550),(834,959366236768223379),(836,3514653),(840,3481873),(843,3514649),(849,7084410015749225414812),(853,1135030266232430748),(854,124830667713750491963252761),(856,963857191877664901),(857,1139544862318452929),(858,8449622214436684669076),(860,18135916674775919785852948),(864,66498890031610683836121220),(865,64987179224159199817810068),(866,5071211539956281620081358929363128),(869,11437260579116945760281),(870,9335043411426850447508),(871,127008962437295),(872,7121298993149788815517),(873,11400380605617169367072),(874,8892344074404737130656),(875,68009936535594184767242373),(876,1040437629144195247),(878,8449622216635707891860),(879,869295894964707481),(880,139101711269940),(881,1031430429688012936),(883,118209580367924),(885,1085493418036633776),(887,139104396026076),(888,3514709),(890,8892402629995650343087),(893,3514711),(895,981897982156013608),(897,13023838211936069525533),(898,8449559153044570308740),(899,604187585475324561788092661965),(900,1026900988382969956),(902,900800198816596040),(903,132506655170758),(905,3383655),(907,954843394345042004),(908,864771401797632064),(910,1134987379439861884),(912,963850593599782998),(915,1035908187637710950),(916,684627416702812184),(917,1008886589873487968),(919,68916741666347340694462600),(921,9298244511516996272300),(922,8449626716386238996613),(924,8892371100950370828488),(925,1022438075987951764),(926,138550545227828),(927,15436906537),(929,138554572701748),(931,7859218305040390627481),(938,131953475723316),(939,1139536614236217537),(942,73752444949314401802985605),(944,9335137994714801250492),(950,1031444175731146949),(952,64987179224159200287596694),(955,76473634758008204411281460),(956,15436677288),(960,4685801184391377315352472852832388),(961,72241804197143180798927044),(962,9334921795542730481829),(963,7896017197252722999317),(969,1031448572972146821),(972,1013430876934627488),(974,819741999438700567),(976,65289632116568881095712903),(977,711649014467035166),(987,1535760461839237140),(991,4665489063924366747346849066451097),(993,3210116292387652419604),(1018,106115020169376),(1026,855784546461073558),(1030,65289410679057909309161607),(1031,959376134184804486),(1036,950363987329343654),(1042,65289853441461269392728214),(1053,75566866777478066511241399),(1054,5111771402567281864138860839272596),(1055,132506654916774),(1056,15302459560),(1058,8449581680390435315848),(1059,65289115526649130328965268),(1062,604183654732200676539210301577),(1065,1040457422299799716),(1066,981897982155882520),(1067,1013429776953188487),(1078,106114214764697),(1086,12819292332),(1092,1860043276791767062),(1097,1139543212245418148),(1113,1139516820879122592),(1115,6936804533563372576901),(1118,12953575596),(1120,9002880402216092672153),(1121,3383639),(1122,3383607),(1124,18740379584583234373206036),(1125,55617340012292486455304215),(1126,10330568524683647590420),(1128,1071983720075550921),(1129,65289927187903518518485139),(1130,1391668915545235478),(1132,1396149973036736534),(1133,11437373172956055117855),(1134,139104060408021),(1135,8892344072204908527752),(1136,7969952822025367494789),(1137,1540278906014392345),(1138,13691510880),(1142,68009936535594184767340680),(1146,139102986444981),(1147,1139548160853319900),(1149,8486371569251938271392),(1151,977365238222078024),(1152,2548021),(1157,1139543212245663940),(1159,8892357570358601449629),(1161,1126035159524958375),(1163,139104597409980),(1164,126459139850336),(1165,1085498367449768141),(1166,1112492474403037332),(1167,7121289988698641997972),(1172,1387138925356941332),(1174,139104060145843),(1175,8855126288044705611828),(1177,9002857885867424587923),(1179,8892199942722308997289),(1180,968384434159108228),(1181,1139548160853319873),(1183,1139548159443902652),(1184,1031442526463664276),(1185,1139548159443738805),(1186,869295894964723865),(1190,855785096552530070),(1192,15101165703),(1193,1008926177124515936),(1197,972890232944377992),(1203,25692699239112873404039188),(1208,1085497266528706759),(1209,7895931627206777421888),(1210,8892199939422498881672),(1211,5111771402567392544603303096582292),(1212,725165861937872960),(1218,8523301086745796616327),(1221,8302007725051375820960),(1223,869294245496037512),(1224,126459139489844),(1226,7969862734086948462728),(1228,8892199939422498898056),(1230,7969952819276588228756),(1232,1031448573777617060),(1235,5829855722268025618455),(1236,1387141674270367780),(1240,139100905971886),(1244,139100905914525),(1245,8301904129064263073949),(1246,76473413523137769741950997),(1247,9335083948771768139872),(1254,132507124760749),(1257,16845750444),(1259,3579060201952221798408),(1260,8117414155484147056661),(1261,810733700538114069),(1264,1031427681043259561),(1267,106115557138606),(1269,8301904131263621701780),(1272,65289410679070554162667655),(1273,16913399905),(1274,1080994217999245484),(1277,76473007717332334281031812),(1282,139104731644094),(1285,8523260544995784310824),(1288,9002984003701568995476),(1289,132507124736176),(1290,7121298997548305088657),(1292,869298094524858513),(1294,1085473625417883808),(1295,15436906664),(1298,1099008066954502340),(1300,869298644079460476),(1301,106115557081245),(1302,73752887558569537844977832),(1305,1085494518890438832),(1308,604180027954741832651149353093),(1312,16107995336),(1313,126458870366249),(1315,126458870956128),(1316,7969822190145161576581),(1317,981897982156111924),(1321,8523251547150365376687),(1323,1135026966690889852),(1324,1080983771162443888),(1325,869295895434641574),(1326,846777897163235461),(1328,15436677161),(1329,8892362091551220146345),(1330,7822122094977765023765),(1331,1108012517093875847),(1332,7969952822025031950489),(1333,8449599694789079015572),(1334,131952670539879),(1337,1022418282630906004),(1338,968391031027835033),(1339,1126035159524974767),(1340,8744747577974843482260),(1341,1085498367181136048),(1343,134706147893431),(1345,16107995304),(1347,8855256897381701705751),(1348,8449437547608159715461),(1349,8892344070555641061533),(1353,8523368653936024158343),(1354,534854781771479588856430534789),(1356,106115154485398),(1359,65289853477490068022427795),(1360,8892344072204908544136),(1361,106115691421877),(1362,954848893111279751),(1366,139101174472878),(1367,12544348966810663952413),(1368,1135011022027219100),(1375,16107765801),(1379,7896021713497137275014),(1381,132506990731440),(1386,66498890031625530464845957),(1387,125358554284116),(1388,138554573095036),(1393,125357748813876),(1394,138553767559292),(1401,9002857885867424759941),(1402,1108018015457779889),(1405,1080994217999442085),(1413,139104396042430),(1415,9335160519309470924981),(1416,65289669037080275546341511),(1417,16107765928),(1418,1139528917520589001),(1419,981897982156210240),(1422,11437260579116744433689),(1423,1135030266232406172),(1433,138552894521374),(1434,132506654998704),(1435,139104060186805),(1437,869298094525046960),(1439,134702322122836),(1440,8449581680390569533588),(1441,1085494518957662409),(1443,8264952076524132671509),(1444,1026920227353051177),(1445,68009936571627931669045381),(1446,76170185763930494244798588),(1448,132504104681649),(1450,16913006689),(1451,11437229051169768464409),(1454,1139544860976062652),(1458,981902380337037398),(1461,65289853509026811628535944),(1464,1022421581367271574),(1466,604183655912936430039030988932),(1467,137454927274174),(1468,8449581680389965119635),(1472,132506654875825),(1473,9298244507668705575084),(1475,9261364504478491115668),(1482,138548666441752),(1483,972891882211819653),(1484,138549069094942),(1487,1126035162947633327),(1488,139104395894989),(1490,7895918079571503816727),(1491,139104060448981),(1494,1085491218744729769),(1497,1112492474403037348),(1500,126458200121478),(1501,65289410679069454651039877),(1505,9335178535359395365025),(1511,1013416031312748701),(1512,1085493418237993136),(1513,138549740183592),(1516,9002961468658854166676),(1520,7121294493398921978023),(1521,7969822190145161560199),(1528,9076770979996407218326),(1532,1031430430090764457),(1536,138549740314664),(1537,1085493417432424617),(1538,1035925232349929606),(1540,1085497267669508272),(1542,8892303534860459868296),(1543,9298244506015948464300),(1549,73751743860435318383739014),(1552,1013416031379857565),(1556,29319587441475446460792861),(1557,8043649699386536173714),(1558,8302025742199402438809),(1562,8117540287063193264261),(1566,123158188236896),(1571,864771401797632125),(1577,9335047910077265846336),(1579,65289115531152180200521876),(1589,55617081744409742328144007),(1592,8449437547607555735699),(1593,131956697989216),(1594,8523251547150365376681),(1595,40047658884367738124248332023035863209),(1598,68009493773203469805756551),(1602,623994323798500117755466940549),(1604,569517103277397695814928760966),(1623,1085493418036633764),(1624,1008927826794610844),(1625,1067476271821914268),(1632,135805055565988),(1633,69520023849408354581545094),(1651,139103590424767),(1652,139104731390142),(1661,139104396042433),(1666,125359359328352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970120 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9404080d1112d 0x1b4360865304e2 0x2b1c4268a390e3a 0xcc59f849702d6) (w 0xc945148be300f2 0x4bc01488810382 0x185c51c402581aa 0x1ecc07380818eba)) (q (w 0x2cfc440812f004a 0x9606a80330052 0x7e444b80d501a1 0x2f8c38e4025804a) (w 0x9425f8a9f1776 0x1e4014888101aa 0x2de41f3870e804b 0x16438e81d5016e))) (q (q (w 0xe8c028848510a6 0x22a42df80d3005e 0x109202cc7ef0b12 0x134414b80798c52) (w 0x1e4c40785cf0e3a 0x21e23583a30a96 0x35601384cd14d5 0x295c235808703aa)) (q (w 0x14402c83f30782 0x214c1d184850136 0x1624454802f0c42 0x1fbc2df80d308ae) (w 0x1665a1888c80a3 0x16fc02888810052 0x1624454854b01a6 0x2d02028c02f0fde)))) (q (q (q (w 0x295c38e846b004e 0xfe41fa84450792 0x214c25f81650112 0x21e310809b0746) (w 0x1244044c3e30e1d 0x11ac1d18853004e 0x188404d844514ae 0x199a08ac0291102)) (q (w 0x83419f8629037a 0x4540ea80911046 0x11142ee8897032a 0x2894242885308aa) (w 0x1d4402483a30c42 0x2204043877500a2 0x1fbc2c488a90052 0x4562df802f01a6))) (q (q (w 0xedc4eb85290f65 0x152c2e8870f14ae 0x1d4402486210136 0x2204043877500a2) (w 0x1fbc2c488a90052 0x1262df802f01a6 0x81c25d807714ad 0x26c08a8049112e)) (q (w 0xa444086210746 0x22a4069802f0b7e 0x152c02c87ef0b12 0xbc06985891152) (w 0x1c72017c7ef0b7e 0x30b2024c0f501d6 0x2b92028c46b09de 0x30c246839d0d6a))))) (q (q (q (q (w 0x295a02cc4fb097a 0x225c02880590a42 0x20e4460802480a3 0x39c4468ac70ce6) (w 0x2f8c09780810092 0x14431280c30252 0xb9c339883880b3 0x166028805900ef)) (q (w 0x25da03bc07700a1 0x20644681b708d2 0x14cc31281a70066 0xce061805900a2) (w 0xcc043cb5500a1 0x94040403380ee 0x18940618087132a 0x45c08c80510a66))) (q (q (w 0x2f62019c0590066 0x1894061875d003e 0x206339805080b3 0x20e401281a701a1) (w 0x223402880c30102 0x9603b80330966 0x2e457280210ca1 0x7343974021804a)) (q (w 0x2bc38e83c700ce 0x2204014888d0972 0x2342019c0bf004a 0x330c5cb82230bc2) (w 0x1441e28cc280a3 0x72c44b8a7313e6 0x3dc07a8049046e 0x223425c82e90c9e)))) (q (q (q (w 0x19c01288810052 0x27cc28e88968093 0x944408029111a 0x225c0d0822280a3) (w 0x19c17480511542 0x12e4057871d078e 0x2204014888d017e 0x960248033004a)) (q (w 0x2f62019c5fd170d 0x135c0a240498c02 0x86012802080a3 0x9607a84b91019) (w 0xde2010c021005d 0x10ac2e0407783e2 0x1ddc32c40818496 0x109c20740878c76))) (q (q (w 0x1d543158031122e 0x1cf2043c62b010e 0xeac24640d1899e 0x1c1400f89a081a7) (w 0x69436a40e78c26 0x4663018166822b 0x20ea08dc4cf0e85 0x1b9a094c23513a6)) (q (w 0x1fea068c0d10ce6 0x1fc20b3c01b0a3a 0x9e404c40d181a2 0x186c04340999842) (w 0x5d621c87fc810f 0x2024370808715c5 0x5d43fd87fd0cd6 0x1fe2043c7fd0b4e)))))) (q (q (q (q (q (w 0x1474043416782ce 0x65e290808682eb 0xe744c887831235 0x12ec28b8a4b0a2a) (w 0x21c0cb836508aa 0x21c0b380d102ea 0x3462288bd0810f 0x46a0b3c41b0919)) (q (w 0x2d42043c175010e 0xca430f8419145a 0xb9c50e411b84fe 0x145c290813882eb) (w 0x1e6420f857e832f 0x13f45d384bb0a8a 0x6f6290857e8343 0x22120cbc1a1032d))) (q (q (w 0x222c191861b0b1a 0x6842c288868343 0x220c44581970a02 0x19bc334888d0282) (w 0x221a0a0c88b0ace 0x172c5b2419799f6 0x115427885010bca 0x221443288f70b56)) (q (w 0x68631d85810b0e 0x16c432d853d0bd5 0x14845b284510a02 0x221c58585170b8a) (w 0x7060a081a18342 0x221a0bac175010d 0x50428a81c78b02 0x704446866d105a)))) (q (q (q (w 0x221a0efc1bd110a 0x115403e81e38b12 0x1534515878a83f3 0x302445e85a90702) (w 0x9fc5d68a63010e 0x7e60fc87e10fea 0x87e0e18587110d 0x219410f859b0fc1)) (q (w 0x29ec11641f983f2 0x17145c0870f05aa 0x17142a581e0843f 0x78c3f041e18c52) (w 0x8964f3808683c7 0x78a116c5890fc1 0x161c4324237843e 0x3445b282070473))) (q (q (w 0x21d42e5823704fe 0x34610f888703f2 0x145c290891b16c9 0x19b441681df01a2) (w 0x3460a081c1111a 0xd345a88acb038d 0x22f42d98ce7110a 0x70458581e28383)) (q (w 0x160407d85e6838f 0x9fc1c08aad0b9a 0x7045858887038e 0x19cc335882d111a) (w 0x3460a080d11106 0x221207dc581032d 0x3ee31d80fb1276 0x1634442861b1785))))) (q (q (q (q (w 0x18ec337888301a2 0x21c3c386b88283 0x6b40bc830b0652 0xd9c4b9876901b2) (w 0x205406881a50f52 0x222c337888300de 0x3ec445814101f6 0x1f622a807c80df)) (q (w 0x31da07dcbf9010d 0x108c29f814188aa 0x9fc60483db16ca 0x344334888b045a) (w 0x19ac44185170ad6 0x65e11c806f111a 0x219431385950fc1 0x87c03e88850a82))) (q (q (w 0x220c4458197110e 0x1bc446866b0cd2 0x68444640d181a2 0x20b433988830cda) (w 0xa8a0cbc0d10ace 0x686146830f0da6 0x22020e0c329010d 0x31c20e3c0010cd6)) (q (w 0x88c01b871d016e 0x2fe428883710426 0x77e1728001039a 0x279c20085bd1699) (w 0x19da0f1c2e50c4a 0x1c7440783e707c2 0x7b42e4805f0afa 0x9fc4c281e30a86)))) (q (q (q (w 0x189432f8ad915ca 0x77e00081df05ca 0x22320f1c0b71699 0x7b606f80d91666) (w 0x2c5a0fcc4e51101 0x34a116c6210e0e 0xa444040d389f6 0xe446f4237911a)) (q (w 0x8e622a898b1772 0x229a11ec25f03fd 0x109c52c423f94da 0x1d5c48b835504a3) (w 0x1ae418580470c36 0x149c28e8895030e 0x222c29687b101b2 0x1b3443f42538002))) (q (q (w 0x2a604f80a9137a 0x94e000888b04a6 0x94c4f9851d1129 0x37c46a813e84b3) (w 0x1514226844a84bf 0x97c3ca81ad09fe 0x2254049887f0976 0x22c412c888b13e6)) (q (w 0x21c4453823f04a6 0x8fe2938a588127 0x29642ff8b5d0415 0x774674857b0a4e) (w 0x231458e8b57067e 0x3640c3810d0d26 0x14b405483c50f62 0x27cc00080611116))))))) (q (q (q (q (q (q (w 0x24c314828d10e2 0x2a628e888a8127 0xc543ca420b8002 0x27c0bc81ad0d72) (w 0xe7427d848d0a8a 0x21fc25d844b089a 0x147444580df0036 0x24c44a820b1162)) (q (w 0x5443f409390e2 0x82e25a84bb1116 0x8fe58a852b047d 0x11a129c52b14b1) (w 0x222c43883c519ce 0xe2212cc9f30002 0x54424081e5002e 0x1c4c34486f10ae2))) (q (q (w 0x1adc35f85f508ca 0x2ac0c082a31852 0x19543ca830b09ba 0x186c2db8551122e) (w 0x28142e180470a9e 0xedc1e288a704b2 0x1ec431d862b051a 0x105c11f887f0a5a)) (q (w 0x4445852704a6 0x62200bc87113e6 0x12a40d1841d083e 0x94c00b84ad0baa) (w 0x18ac3b984b90a4e 0x444588710126 0x256c129401793e6 0x444584b90a4e)))) (q (q (q (w 0x3ac23984ab00ba 0x4445801701ea 0x24c3b9887113e6 0x54628c844a802f) (w 0x2a20c4c00910fe 0x22520d1c895011a 0x13040d1887f02a2 0x1dcc00b88950362)) (q (w 0x95200bc8710126 0x94239409389f6 0x11ca0d1cbbb11a6 0x24bc3a38a9f17c6) (w 0x68c445800910fe 0xb9c0d884c11776 0x6244384009810e 0x27c06e41898152))) (q (q (w 0x37627d839d091a 0x117c234888b0896 0x6943d880d902f2 0x7961e183ee8347) (w 0x68c31285c70895 0x260048773010e 0x2443f80150151 0x82c43880170312)) (q (w 0x27cc44a400990e2 0x222c00080090313 0x82e00089f28347 0x19ac458423f9116) (w 0x14b40d142538002 0x189460d8a1084ab 0x97e30f89f284b3 0x2d243ab84cd14b1))))) (q (q (q (q (w 0xd5459b87ed084e 0x27cc3fa861f0652 0x13341284261892e 0x9461aa89170eae) (w 0x225400b8261010d 0x27ca130c1a30012 0x225443881850f0a 0x5c04382e50012)) (q (w 0x22f44e98308830b 0x1b8c0234265846a 0x9ac239898504e3 0xc9c45b825f1266) (w 0xb9444a810b036a 0x72c3c0804684f3 0x12e43a386e30446 0x21c413c8773059a))) (q (q (w 0x98412a81a30012 0x61400b808705ca 0x2bc07586c2830b 0x250c6598b3681d7) (w 0xf1c07a818d13e6 0x97c15b42798972 0x9e42394281852a 0x22540d3874701d6)) (q (w 0x54c13240eb85ca 0x3ac0da825f0802 0x9f414a82810396 0xdec136851104ea) (w 0x21c43882e5030a 0x68c0048895002e 0x942075c26104aa 0x2d2431189f30652)))) (q (q (q (w 0xad20a9c7ed092e 0xca448b88f515f6 0x68c0758152830b 0x5c0438009112a) (w 0x5e03386e28013 0x84a048c0910865 0x244075c9e117c2 0xb6c1a480468123)) (q (w 0x68e204808682a7 0x2084043809102a5 0x82c5a441538012 0x21c04881530fda) (w 0x24644a80091042 0x2ab40a9c61b04a1 0x4445813503ea 0x21c4541843313e6))) (q (q (w 0x4d644a80091042 0x4842ec817713e5 0x15a425c8633112a 0x19f2090c0f705c6) (w 0x8fc07b81210c2e 0x9d41be4121912a 0x126c36241778656 0xcbc16f817700e2)) (q (w 0x18cc4f983530c76 0x35c0f4813680e3 0xb7c0bc807b155a 0x9f44f981470616) (w 0x5ac0388795036a 0x24409a81210ee6 0x225443880091042 0x2a0a038c895047e)))))) (q (q (q (q (q (w 0x222c4598aad02a6 0x154a03dc8210002 0x22cc3f6807b04c6 0x44458633140a) (w 0x624004882106a6 0x11c43df407180e2 0x2924239829b0376 0x3dc25c80250ee2)) (q (w 0x27c4058884680f7 0x14b44454091897e 0x225412980710f62 0x1744015885280e3) (w 0x16244538a830a96 0x21a015c4bb0402 0xac43f40b185b6 0xdc1f8402b8036))) (q (q (w 0xfc1f840418082 0x215c02082cf006a 0x227c15982070746 0xb6c54f84730b26) (w 0x6c43f84bb0402 0x296438285c68083 0x152c2e886210746 0x16244538a830a2e)) (q (w 0x6c43f802b0082 0xae05482011042 0x7bc239829b1299 0x1061a982df059e) (w 0x22c63a8b41008d 0x12ec16f829b012e 0x222c1a9801b10fe 0x25e3f680410a3a)))) (q (q (q (w 0x123c277885707ed 0x2a600d887f0976 0x2f3c041828504e1 0xfc2c788190152) (w 0x25c239826b03de 0x222c1a982df0216 0x1063f680410a3a 0x6c43f84bb02a1)) (q (w 0x147c4454097834a 0xb7c03b4097812e 0x2dc439a804680ef 0x1ac400d835310fe) (w 0x25c03b851d1116 0x1fb416f804100be 0xae410810b0056 0x2445a580e908e5))) (q (q (w 0x1ec445801b10fe 0x1060d882e118fa 0x1c4020802b0ee5 0x2643880091042) (w 0xae04389db14c9 0xf4a020c27b0bed 0x100c22a83f300fa 0x11e1d08007003e)) (q (w 0x32bc196801b049d 0x1dc6444047808e 0xe84201800700be 0x11e28e8455008e) (w 0x1de3b3808d0ed1 0x13ec56a851507a5 0x115420180470976 0x24182851d000e))))) (q (q (q (q (w 0x2d9400d82f4808f 0x23628b852100f7 0x50437f85890e4d 0x3c008807d0722) (w 0xb3a048c5170a42 0x24204bc037006a 0x11c004808d0976 0x12ec049408d8a3a)) (q (w 0x221c00d887a8123 0x22c048807d0127 0x24c25d8b6a8153 0x101401f803500fa) (w 0x40a054c4550152 0x6c404580830812 0x13ec28c8091022a 0x342041c4bb1516))) (q (q (w 0x15ac00ac127002a 0x34416f899881a3 0x80a06bc03d006a 0x2f442d18c090a7e) (w 0x35c1e980d104fe 0x100c22a80a90ad6 0x10403140838106 0x20c00a806385be)) (q (w 0x98c53f40158a2a 0x145440285c703fa 0x119c14d846d00c6 0x6c41a98a99019a) (w 0x12ec54585190122 0x23428e8083002a 0x126200ac009008e 0x11443bc827f17a2)))) (q (q (q (w 0x11e0048015098e 0x11c28b85210409 0x14744324015802a 0x21ca023c8630036) (w 0x19ac01440638cd6 0x3a433e4083808a 0x16243ee408d8536 0xd4c58581a910d6)) (q (w 0x54433800900c6 0x2a6335886680c7 0x223411b81df005d 0x138c273878881a3) (w 0x12c5c08c0481af 0x1b64523404b86fa 0x296c02589e70cf2 0xb6c31683530812))) (q (q (w 0x19ac01040e98526 0x6d422b85ec81ef 0x287454c817301ee 0xc645a8832705b6) (w 0x296c07489e704c6 0x296a074c29305b6 0x3a41a984090096 0xb6c03180150012)) (q (w 0x2cea025c0870526 0xb6c02583290236 0x1ba025c009010e 0x444140638002) (w 0x3a6367812880df 0x26207bc3ad0015 0xd3c5294099835a 0x46e33a8160822b)))))))) (q (q (q (q (q (q (q (w 0xaf2090c2490b81 0x127a05bc297016e 0x21a072c0e50772 0x2a8c50a412784b2) (w 0x11ac30241299432 0x4de5338a92826b 0xd720a0c0df1749 0x546226844310ae)) (q (w 0x13e008800f009d 0x13a0a9c00f06b9 0x13a0b0c4f90a1a 0xc8c0b5c4f50a0e) (w 0x145c02741738a56 0xc540bd86b882ef 0xa7c01587890f4e 0xfe423681508057))) (q (q (w 0x6261d1820705e2 0x21a0d3c10f127d 0xc9415b41bb864e 0x1db44fa41df83a2) (w 0x105424580310a4e 0x14ac08781a711ba 0x18743f0862b08d2 0x2f4c087c63b0002)) (q (w 0x3c60788c5683df 0xc40aa8cfb143d 0x1fbc31d866f0fda 0x20c3f0862b0cd6) (w 0x1d820aac1ef0fbe 0x1de450f84a50062 0x1fb43f78cfb0796 0x7be23b866f0cd6)))) (q (q (q (w 0x18ec018852b034d 0x19bc33587ed0fde 0x19ac0cd41a78c56 0x7bc3ef81a70fc2) (w 0x2bcc043415582aa 0x1f84334819a834f 0x151429084748337 0x7d628e87e083df)) (q (w 0x5543f182038036 0x1f8c257819a8417 0x66e10587df02aa 0x1f7c0cd810f1801) (w 0x87c420410f8416 0x111c0bf419b8ef2 0x1fb20bfc65703de 0x5543f1810f0336))) (q (q (w 0x66e0aa87e30a3a 0x1f7a101c2030fbd 0x14740bf87e10036 0x1fb40cd81b10982) (w 0x5fe0aa87e3021e 0x115410184bb03dd 0x117c1788a1e83df 0x11d428b86ff01ba)) (q (w 0x12ec28e87e10a42 0xed406c820b0fbe 0x5fc3ac81ef02f2 0xf5403e80150faa) (w 0x1f8c08787ed0336 0x4fa06cc36702aa 0x1e8206ec6cb1202 0x324043410f877e))))) (q (q (q (q (w 0x36606c87d68193 0x40fa413f8cda 0x36209fc13f0fde 0x36609f87e30ce6) (w 0x4fe2e686f50ccd 0x1c1a0aac297010d 0x304069417f8c42 0xb9c04340c1897a)) (q (w 0x874157822081a7 0x7160e280868337 0x21a0f7c2bb010d 0xc6404341f58572) (w 0x82e19280868407 0x21a061c0c3010d 0xa7c0664213856a 0x2be0578086819b))) (q (q (w 0x21a05fc0bf010d 0x32c043421f855a 0x8fe30f80868197 0x21a127c625010d) (w 0xb9404342518c46 0x72e0e5808684a7 0xcf212ac293010d 0xa540434259853e)) (q (w 0x7360e6808684bf 0x21a0e8c1d1010d 0xa7c17741d383a6 0x75614f81d484c3) (w 0x21a0ecc29f03b1 0x265404342638562 0x9c64c7808684d7 0x21a13cca5d010d)))) (q (q (q (w 0x29d4043427d94d2 0xa0e4d880868503 0x21a142ca89010d 0xa7c558428994e6) (w 0xa466388086851f 0x21a149cb3f010d 0x2a7c04342959452 0xaae4708086852f)) (q (w 0x21a156c8f5010d 0x306c04342af961e 0x5660ac80868563 0x1c12159c685010d) (w 0x6dc04342b5853e 0xade4698086836f 0x21a15cc747010d 0x27ac04342bb9766))) (q (q (w 0xafe14f8b46857b 0x21a161c8fb010d 0x1fd404342c58dc6 0xb2648e8086858f) (w 0x21a166c29f13f5 0xa7c35142d38f26 0x5be0b7808685b7 0x21a07fc0ff010d)) (q (w 0x247c04342dd86e2 0xb962dc808685c7 0x21a173c653010d 0xa7c01142e98b7a) (w 0x25604a80868047 0xb2a053c0a7010d 0xa7c23342cb853e 0x86010808685df)))))) (q (q (q (q (q (w 0x39a019c033010d 0x12404340e7853e 0x16602c80868093 0x21a075c0eb010d) (w 0x2dc04340d181a2 0x78e0f18086816f 0x21a14fc29f0665 0x6140434017802e)) (q (w 0x4a60948086830b 0x21a0efc1df010d 0x66c04342f389c2 0x15dc5098198810f) (w 0x190c12f86188337 0xbde269814485eb 0xe4a144c2890ac9 0x5441f782ef003a))) (q (q (w 0xe8c0c486dd08da 0x10120a8c20705e2 0x20da0c4cc35016a 0x6bc0ba40098012) (w 0xa6022802885e3 0x165c418822d106d 0x182c0f743018b22 0x34c09441ef8bf6)) (q (w 0xcac08d81688253 0x16b42af411b8456 0x9fc0a34303873e 0x9ce139837c828f) (w 0x22f411a8a7706f9 0xc1e21e83f8860b 0xc26502853d0bcd 0x65a05ec0bd033d)))) (q (q (q (w 0x12fc422419f8002 0x144a187c1650952 0x19ac0834319883a 0x107c2178152863b) (w 0xe8c310855f07ea 0x12a42358613097e 0x13a187c30f02ca 0x81c27d88571622)) (q (w 0x11cc02a80ef0746 0x12fc18783a502ca 0x133418c431f8c42 0x43c1f8816b0633) (w 0x43e02a84bf078e 0x43c0cb800107bd 0xe940b28473063e 0x2f40778621097e))) (q (q (w 0xe4a087c3a3061e 0x1561fc83ef00aa 0x3bc20e84cd001d 0x18841d28055088a) (w 0x12fc187810f02ca 0x19c166431f8746 0x10441cb83f50a26 0x107422a831f0726)) (q (w 0x3bc1d2810f00aa 0x12fc187827d017a 0x1561d1862102ca 0x144c0cc85ab0819) (w 0x115422284cd017b 0x3be1d183ef083a 0x13445a085f100f1 0x214c04d851308d6))))) (q (q (q (q (w 0x403cc6ab07a6 0x14cc0778621092e 0x2c5422e80bc821f 0x7520b2c3ff0746) (w 0x1bac020802704fe 0x5945aa8b1f195e 0x43c0cb85331282 0x43e27e806e8083)) (q (w 0x43c077862100f1 0x10dc2f640418082 0x3340ea8011042a 0x157c5a0801f048e) (w 0x188430386091982 0x81c22a80550746 0xe4a03cc24509f6 0x214c143801f0022))) (q (q (w 0x13ec03c8bb90a96 0x3bc0208245040e 0x740738b408083 0x75203cc3a300be) (w 0x32bc375823b042a 0x59403c84cd0a26 0xfe2077c0410a3a 0x14740b280ef0632)) (q (w 0xf4a020c3a30082 0x144a077c4030136 0x184c02b8303048a 0xb2c5a08317053e) (w 0x1884020800705de 0x332020c0550746 0x1234309846d0826 0xe8c31080410916)))) (q (q (q (w 0x3034007404180aa 0xad41ca830300ae 0x31c09d861308d6 0x1041d186210916) (w 0xe5422281da818f 0xe8c2368153056a 0x3c22281e4819b 0x85c1c28b54821f)) (q (w 0x157c22b85e300d2 0x1cac1fa83ef1342 0x57c0ae8393072e 0x18840668b41016a) (w 0x43c28584ff00aa 0x104063850909ee 0x1e418340698746 0x10406384f700d2))) (q (q (w 0xb4c20540418746 0x4d43098153021e 0x1884064899d1682 0x1a61d1804105ce) (w 0xfbc17284550179 0xe4c202840b072a 0x1a41d1804105ce 0x43c22783e880d3)) (q (w 0xb4c30982aa80f3 0xe8c03c8068816b 0x208a034c041016a 0x50440a40798cd6) (w 0x133417240b58f3a 0xe8c020806908d6 0xbe335802e8083 0x1a602084b1033e))))))) (q (q (q (q (q (q (w 0x24da044c0890081 0x8cc3ba40c7917a 0x142c27a80bc8193 0x1da40ca8748817b) (w 0x1a4a087c0c90002 0x27c09ac8cd1112 0x208c26680df14d6 0x1dd452b88a905be)) (q (w 0x65c33980011072 0x2240348445089e 0x12c422b866b021e 0x29aa044c0550082) (w 0x133429481b502b6 0x9fc45e80c70706 0x10425d805516aa 0xe8c0348c0308ae))) (q (q (w 0x113c2228a570112 0x104258819f0cd6 0x11b4235815280d3 0x29ac27b878c8113) (w 0x1543b5809f0146 0x51c4448816821f 0xdd4086830b0d26 0x23943d5818301b6)) (q (w 0x20bc44882c5021e 0xfb41f1866d0e1e 0x1d2c4a980550ed6 0x1bc44b888308ae) (w 0x111404480690962 0x43602084bb089e 0x1f8c1f1870f1485 0x113c222808900d2)))) (q (q (q (w 0x1a608680410976 0xb7c08c88cb06e9 0x8d407d82a1102e 0x1943d5410d905e) (w 0x5e40c5817b0e96 0x1543b58315021a 0x3ec31384b11106 0x9fc2f685cd046a)) (q (w 0x12ec41783a31806 0x5e409a40658082 0x23c05a8381102e 0x1943c685291456) (w 0x173411a80fb021e 0x22f431385ed1122 0x1a4336882f04fe 0x225c44180550ed6))) (q (q (w 0x10425d84b100de 0xf6a032c3a31806 0x225c336882f04fe 0x10425d84b100de) (w 0xf6c57a882e811f 0x225c086c5cb0cda 0x10425d84b100de 0x46613f86ea821f)) (q (w 0x16b4336814f105d 0x1a4032808f12a6 0x12ec258806f112e 0x3340e640658082) (w 0x11ac4d083030e6a 0x19631080650c26 0x54c047c43507e5 0x11b423580e70606))))) (q (q (q (q (w 0x1a41d186210c26 0x7c04740e780ca 0x1a41d185af03aa 0x25c41f9408f80ca) (w 0x17ba09ac3a3003e 0x4d40ea813b84f6 0x19b44178069011e 0x12c4037889700ca)) (q (w 0x290a047c0410976 0x1943f186210136 0x291a09ac0410976 0x51e02084bb00ca) (w 0x51c24280d503a9 0x194047813512a6 0x23e07380410976 0x1940478853148d))) (q (q (w 0xb62047c0410976 0xd61f98037006a 0x254a06ac87d0ccd 0x39e30686410606) (w 0x186201fc03f0325 0xb4c044839302aa 0x152c04d82d50e1e 0x188408780e7148e)) (q (w 0x23c03280410976 0x23c3148a46811f 0x19602084bb00ca 0xba047c5891151) (w 0x2f2017c0650002 0x2e8437785e50876 0x26e02084bb0b56 0x104258802f032d)))) (q (q (q (w 0x1042588196805f 0x18343038666817b 0x22f45aa40e78b96 0xe8c0178c03021f) (w 0x39c05e800100ca 0x4d60a089a681cf 0x3ea087c001021d 0x8d439d82650626)) (q (w 0x173426684d7030e 0x19ac5aa86670eea 0x14a409a86150002 0x1940178c03021e) (w 0x6641d186070c1a 0x12c405e8caf01ce 0x14a45cc80550082 0x465780e70332))) (q (q (w 0x2d52073c065017a 0x1a40738557029e 0x2f4000802f00ca 0x33623580cc81cf) (w 0x29ac04f88d51251 0xf6c4548a57099a 0x19ac5aa827f0c4e 0x4032806901be)) (q (w 0x73406681bf017a 0xc0c01787351342 0x45ca862101ce 0xbe0328055017a) (w 0xf6c33584cd14ad 0x2f613f80650232 0x1a405e85ab029d 0x104258819e817b)))))) (q (q (q (q (q (w 0x19405e80e796aa 0x199c2e58198817b 0x1e4306887d099a 0x224c4d085630b5e) (w 0x1941d18cc1195e 0x10d400540fb805e 0x7c1f980ef099a 0xe8c31081d5000e)) (q (w 0x3ec02080690962 0x8ec2f740bd817a 0x1a405e85af01df 0x12c5aa40bd81f6) (w 0x2f403285db07aa 0x1e205ec0690136 0x2f403cc0690136 0x19205ec065005e))) (q (q (w 0x192017c02f00f2 0x14bc05240798cd6 0x1e6034809b00f2 0x8c1b5808b06ed) (w 0x188403c8303195e 0xd8405e80690746 0x2ee41f94023805e 0x9c00e885300f3)) (q (w 0x12c41d18023000e 0x158a011c04100d2 0x1a41d185af01de 0xd601f8034804f) (w 0x15c133803b07e5 0x7542e6826f03d2 0x185414c89a1046a 0x18b403483a3006a)))) (q (q (q (w 0xd6017802710fa 0x8241f985f105b1 0x18840ea816d042e 0x21f431680690746) (w 0xd41d9802f004e 0x15402084b10046 0x8445cf81fc8077 0x2dc416c8bb907e6)) (q (w 0xec4d0860d0c2a 0x1541d180350766 0x18b403480410962 0xbc013887d0046) (w 0x1c00e80788047 0x10425883a30046 0x152c074401d80d2 0xbc3108027003a))) (q (q (w 0x1e200ec0410906 0x3341438007003e 0x268418186090112 0x188400e873b14d6) (w 0x1a402084b10746 0x12c073401d817a 0xf54032802f003a 0x1474031401d8bb6)) (q (w 0x9e17580d88047 0xbe12981cb0425 0x236a01ac5b7009d 0x584658403b8686) (w 0x186c41b83230eae 0x1061758974807f 0x12e06b81f90f2d 0x205c409801b1029))))) (q (q (q (q (w 0x1a607b8c8480cb 0xe4409983c717e1 0x3fc14b82ab0a3a 0xa0406982b900aa) (w 0x2c7a03cc4690966 0xac4476826b0382 0x34c5ba80070eba 0x11a425980c3049e)) (q (w 0x1e40db82810842 0xbdc0ac4079832e 0xac41c881bb0406 0x3c414081b7049e) (w 0x22e06180d30966 0x133416481c10a25 0x20940d8803917e2 0x34c07a8be30256))) (q (q (w 0xa0421084b30186 0xebc03c409b836e 0x65c140809b0116 0x22e092866680f3) (w 0x29611f82af0309 0x22a05ec1cb1a09 0xcc112836f0c56 0x29401080bd0426)) (q (w 0x2fc069812f0c56 0x17342938068817b 0x362034c6670bae 0xdbc03440cd8446) (w 0x184410981c1044a 0x2f414281d30c16 0x1a605f80d3025e 0xf441c181170959)))) (q (q (q (w 0x199c2eb85d304ba 0x7bc1058225117a 0x9e402e80490066 0x2fc0698069003e) (w 0x1260ba8106803f 0x244a02ec59b01b1 0x16c13682190066 0x89445e805d0396)) (q (w 0x18ac05f80d30416 0xbc0e98d0480bb 0x23fc05f805d05c6 0x65c28e8197003e) (w 0x36404a8708803f 0x161c2cd85910e4e 0x5d4239402f88e6 0x12dc06981b1056e))) (q (q (w 0x8fc0e081f480bb 0x126024802080d3 0x1cac057815500d2 0x65c00f805d01a6) (w 0x1461018050812b 0x34c0eb80c7020d 0x149c0a240bd85c6 0x7d412880bd0456)) (q (w 0x2544bc819d00a2 0x1a4010815906ce 0x17439580af02aa 0x7e069801f032e) (w 0x1460e08b5d0559 0x176112836f0115 0x22f40ef816f1a09 0x17433488950a92))))))))) (q (q (q (q (q (q (q (q (w 0x185c0a980510042 0x634256852b0c02 0x149c615862b01a6 0x14202ec00d01ea) (w 0x161c4484051847e 0xf1c1e688670117 0x1760cb801f00ba 0x164406c82f3111d)) (q (w 0x19a401040958b36 0x3642a18224817b 0x165c2cd8095112a 0x12e447f81230116) (w 0x65c03c80d300ba 0xdfc0e0804880bb 0x254433404981a6 0x362012c0d3004a))) (q (q (w 0x174012408b839a 0x7e0cb8079003e 0x12400f820b1179 0x7e0cb851d00ba) (w 0x26c09340258cd6 0x12606980c30966 0xab402882411961 0x8411f81c10092)) (q (w 0x14cc0cb80d3004a 0x19ac010401f803e 0x17f430881f4804b 0x34140e280c68093) (w 0x1760698025112a 0x8417182bd0cd2 0x34c0fa825100d2 0x1e6218845a80d3)))) (q (q (q (w 0xabc18281d100b9 0x34c02482c90bb6 0x1a412f82e3057a 0x26e3358876812b) (w 0x34c02482c90609 0x82024c06904be 0x7440528069863a 0xaf406982c90092)) (q (w 0x5d2024c09505c6 0x70405e40958362 0x2961b383d50012 0x4a204ac049012a) (w 0x19a443f40bd8362 0x39e010817501af 0x3a60d880490382 0x12f402c8be300d9))) (q (q (w 0x1660d880d311da 0x16400f801b01d1 0x6c41638095017a 0x1b6017870c80b3) (w 0x1b204acc0f1481 0xa441448a9518d6 0x34c04a8251039a 0x82c0e0801f092e)) (q (w 0x6741bd82250092 0x1642618049058e 0x1b623b801f092e 0x1e650980790bd9) (w 0x2c4c1788b510b9a 0x124101806d044a 0x19ac523406d80b2 0x14c400b864116ee))))) (q (q (q (q (w 0x8411285cd0e66 0x251400f84970382 0x82c45e80d307b6 0x80c03680a516a2) (w 0x26a036c0590092 0x17b4218845b003a 0xbc42e687331426 0x704010820b044a)) (q (w 0x2d4403680590092 0x1a2010c0490406 0x16402480210382 0x960e080248043) (w 0x16652380eb1231 0x1240698225022a 0x122034c02104aa 0xb0a012c069004a))) (q (q (w 0x34c1128115058e 0x9401081b104aa 0x8c07340218092 0x7c01080c30036) (w 0x162406c40238362 0x7c0e38876804b 0x12601080230186 0x98c024804500b9)) (q (w 0x7c1b380090082 0x19c1ea80230042 0x5e2c28025002e 0x1de402981cd0081) (w 0x2fc386829d0932 0x5c2b58021015e 0x7cc44c40178b0e 0x9fc0208087039a)))) (q (q (q (w 0x8e02980170042 0x8c14e80a71481 0x16442cd802f01b2 0x2bc06180bf07aa) (w 0x19a401440238042 0x7c00d8071003e 0x19ac44840258046 0x7c00d8029002e)) (q (w 0xbe0f980c4802f 0xbc041870f1a09 0x5c00f801b0792 0x8c01480a9004a) (w 0x1caa00bc01f0036 0x6c00b80238cd6 0xa401080af017e 0x17b200bc049003e))) (q (q (w 0x171439c8b81085e 0x284c4a9401f8e1e 0x10742f540218a46 0x107c2958952804b) (w 0x149c5c08acb0c4e 0x149c0108d048053 0x865c085c50052 0x1dac02181790419)) (q (w 0xcfc00b8271058e 0xa61a98817117a 0x60c03f89d90f19 0x1bc44b888301ba) (w 0x1dac0338040805f 0xedc41f81dd005e 0x236436386fb093e 0xcfc2c980d90052)))))) (q (q (q (q (q (w 0x205c44187ab01c6 0x1bc090808106a6 0x17142f382470a9e 0x2cd422b874b117a) (w 0x135c0108359044e 0x14545c083bb12a6 0x782010c59110ce 0xd4c010888f0386)) (q (w 0x10c44a9402186ae 0x19045c08a13166a 0x171431480210cce 0xa620e85e48043) (w 0x932017c59501b1 0x22f41c0404184f6 0x12631d8362808b 0x14e06c85930e11))) (q (q (w 0xc429c85810e11 0x1c9c00087210c56 0x1c74239861d0d66 0x1a62c8870c80bb) (w 0x1c741c882a905fd 0x1c8202ec05d0e32 0x17638e805d0002 0x1c245a185810e4d)) (q (w 0xe5c23982051216 0x1c7420881390722 0x1b602e840b080a 0x14e40d4802f0e11) (w 0x14b425680310202 0x11cc33987190c56 0x104409c83950726 0x132420584050e3a)))) (q (q (q (w 0x1b41ea805d0216 0x143c2c1402f8a66 0x14c175886d018e 0x1c6431580310a72) (w 0x14cc01788550ce6 0x104402e813908e6 0xbe20584050e3a 0x1014208851d0271)) (q (w 0xbc395805d0816 0x5c22c402f8e3a 0x17612780b680a7 0x5fa036c51d0379) (w 0x12ec28c40718806 0x2061ab827280ff 0x352041c357173d 0x94414440878c5a))) (q (q (w 0x26e30e8172812b 0x362052c4bb02a1 0x9dc06c40a784ea 0x2be0e280d88153) (w 0x36205bc27f01b1 0x94c06c40bd85be 0x30e13780d8817f 0x362062c20f01b1)) (q (w 0x19c06c40c7842a 0x16e02d80d880cf 0x36202bc05701b1 0x7ac06c40d38396) (w 0x3760f980d881ab 0x362071c1f101b1 0x73c06c40e78392 0x17e02f80d881d3))))) (q (q (q (q (w 0x362075c21b01b1 0x87406c40ef8442 0x3c610081fa81b3 0x76207ac20103f9) (w 0x80413040f78402 0x3fe335802e81f7 0x1044202851d12a6 0x19b401741018816)) (q (w 0x9440458564820f 0x456071857a821f 0xfd208cc017188d 0x18842b2412380ce) (w 0x47408f80cc824b 0x47e0838718823b 0x1caa093c0270dbd 0xbe412c412981fe))) (q (q (w 0x146c0d883850706 0x1c6401380b70046 0x11cc09280e70cda 0xbc32383970722) (w 0x1a425f8122824b 0xe4409287090726 0x1c2400e870c80d3 0x48e23985930b36)) (q (w 0x1a6017811900d2 0x1ea08ac6310229 0x102c07f872b0a3a 0x1a403dc4050822) (w 0xe5c1e7847280d3 0x18842c8870881ff 0x1e6438680890916 0x13fc0d68a8b0cae)))) (q (q (q (w 0xdd2044c4730722 0x14943d180db02f6 0x1ca405181010e42 0x4c017831500d2) (w 0x1c22009c11f0112 0x161c2c88727003e 0x1c64080870d08e6 0x4a400984bb020e)) (q (w 0x7e31480fe8027 0x1c84017801b0045 0x4c03d40238202 0x160400f8726805f) (w 0x48c38b401f8e12 0xbc00f810f0046 0x36200fc391072e 0x2b2a011c0a901ce))) (q (q (w 0x2fc1be4069848e 0x2a4061823480f7 0x2a603383f68113 0x30e07180bd14b5) (w 0xc4207fc4690a75 0x238c35683b7022a 0x2afc314852501f2 0x21ca07cc8c3053a)) (q (w 0x3fc4328001019e 0x12ec27d83a90c42 0x17bc05b80a0819f 0x114403885ad14c2) (w 0x21940008873019e 0xea431080ff080e 0x17ba050c4bb09f6 0x19b441980cf816e))))))) (q (q (q (q (q (q (w 0x1c42d6814b0ca2 0x188407f840708a2 0x161c25d84fb0752 0x1ada038c0a10b36) (w 0x2f416840f981f2 0xa2c31880e30696 0x40649482a50622 0x5241ca80fd0621)) (q (w 0xc6c30b846d1352 0x58c0b484930616 0x1e540d68101013e 0x19b418080f9054e) (w 0x44c2dd81bf01d2 0x22c42af8565021e 0x229c3b980010a96 0x165c2cd80711116))) (q (q (w 0x101c20180a10b0e 0x12f427d83a901fe 0x33a038c6210976 0x1b5a050c4510b5a) (w 0x3cc00f40e980b6 0x7a079c36d025a 0x20ba04bc0f3012e 0x19a433688950042)) (q (w 0x3ce5d089528043 0x3f60378021112d 0x33207fc41d0cb5 0x3742be410780ce) (w 0xe7c26c41138792 0x3f624b80fc822b 0x2ac3db41199486 0x1e340df8aaf062a)))) (q (q (q (w 0x21dc36f80cd08c2 0x246444a8055016e 0x125c03788970b0a 0x9c07e8891002e) (w 0x161c433811900ce 0x42202ac0fd1122 0x15461e40ab8c5a 0x15624b806f112e)) (q (w 0x246207ec2b3003d 0x187431088970042 0x225400e88668213 0x224448c85850b0e) (w 0x149c07982308233 0x14ac0828323105e 0x42408c8021112e 0x179418480fe81e7))) (q (q (w 0x171429389530b62 0x254a07fc52b0c52 0x219c2758323099a 0x165c2a5861b105e) (w 0x3fc44a8c730462 0x8444b806f0a56 0x17344dc8cb081ff 0x14e431585ab0612)) (q (w 0xfe425183f2820b 0x1bac65780c70213 0x414227839f018f 0x254a082c895137e) (w 0x20bc05b86eb0a4e 0x41444b866d021a 0x22542c489190c56 0x22442c388670b0a))))) (q (q (q (q (w 0x774059410581fe 0x37c06680d9017e 0x259a059c0550ed6 0x6fc045828d057e) (w 0x11841cc83eb0166 0x5e402240b380aa 0x1eac30c80ed05f6 0x239426a866105ea)) (q (w 0x155443b8641046a 0x4644a985590b5e 0x841ed85cd1232 0x402a88970ed6) (w 0x7408240218846 0x11407f8918808b 0x17b44178021032e 0x3cc08240218bde))) (q (q (w 0x19b444b806f008b 0x20bc05b802100df 0x3fc448402180de 0x1312082c58901e7) (w 0x464441878300aa 0x842f680ff008a 0x1bc4178105016e 0x22c05f80948043)) (q (w 0x60c3e180ed013e 0x23943b587ab01b6 0x464441887700aa 0x20bc07f80451232) (w 0x115c3a5844f00de 0x3b204ac1050042 0x1943d580590306 0x154059876b11ca)))) (q (q (q (w 0x246408c888310ee 0x41405b80ff008a 0x113c22b874b012a 0x86037882f0042) (w 0x84433858701e5 0x22542c280f28043 0x18ac01840218042 0x192c01e80f48063)) (q (w 0x2dc5a8827b0156 0xf61a9837d0102 0x1954141841d027d 0x8fc31d85b10092) (w 0x108420e80c6808b 0x161c414801d1962 0xc242e288330b12 0x14ac315803118a6))) (q (q (w 0x15629c85ab0dde 0x16c40144059829a 0x20cc2e28527162e 0x196a02cc52b00b2) (w 0x149c58b85b10612 0x1be295862b0b8a 0x20c403785811065 0xf202cc05500b2)) (q (w 0x2c2c39f403d817a 0x14407b8041117a 0x33c2d8865b0852 0x1542d8865b083a) (w 0x42020c0590062 0x14ac00f80410a4e 0xe8402f81088083 0x2c39f8499087a)))))) (q (q (q (q (q (w 0x10402a852b0a4e 0x843398001032e 0x282c044819a80a3 0x1714160835b0b26) (w 0xa432d40599616 0x1ba014c5b105b6 0x16418680290a1a 0x14b4585852b1062)) (q (w 0x18ac02285c50a4e 0x2e04012865a8053 0x962d880290062 0x1442e285270016) (w 0x65c02a852b0082 0xa601086730002 0x17142938025001d 0x4ec13240258a56))) (q (q (w 0x196c4968143083a 0x14b420385b1009a 0xc4315863b0106 0x106293800e8063) (w 0xa4006852b0062 0xcda018c001032e 0xa40188055004a 0x843398001032e)) (q (w 0xa605788bc804b 0x2b2c018c66b0ca1 0x3a022c5ef089e 0x8dc02285270a56) (w 0x84335802508ee 0x22842c98056808b 0x10421185ad07e6 0x8dc00389390bba)))) (q (q (q (w 0x3a003c00d08ee 0x8dc00385271426 0x2dda003c66b08ee 0x3c2da88bd13a6) (w 0x1c01885c50a4e 0x19ac23b823716aa 0x7dc1e68190801b 0x3401882290106)) (q (w 0x18ac022852b000e 0x945aa8477046e 0x23a003c0210cd6 0x2d5400380b71702) (w 0x1e01280210cd6 0x23a006c5931141 0x44a018c00d05aa 0x10600e865f0b8a))) (q (q (w 0xdc11a80af0199 0x161c439403781aa 0x10633588810082 0x20fc123803901b1) (w 0xb5406e8b830bce 0x2dc02088a90b8a 0x1c0188b550cd6 0x1e01080250cd6)) (q (w 0x21ca006c01d0019 0x94440800d0b36 0x295a006c0210cd6 0x284c52b40318a4e) (w 0x149c5c080398a56 0x23c23b82370b8a 0xe629380388083 0x2d5433580410019))))) (q (q (q (q (w 0xe2006c021004a 0x8dc05b80398b8a 0x22f405780ea8083 0x89401e807b03fe) (w 0x194201ec0b7017e 0x197a022c4770082 0x8da026c0b70dd6 0x295a028c4770a4e)) (q (w 0x2dc1ed8051009a 0x10623b8041008a 0x11632f801d0ca1 0x19ac0f6404d898e) (w 0x173400e807880a3 0x1e5c515890f0356 0xc2c0bc86b90146 0x8f202ac37d0706))) (q (q (w 0x10c07780cd00d2 0x1b1c0c386970222 0x22f41ac88d90f66 0x208c05b8055067e) (w 0xeec0084055809a 0x2b9432f811b09ee 0x284c2d7824b14f2 0x8c32f40578bce)) (q (w 0x10c02b85c503fe 0x28c34b87970222 0x236446486c7013e 0x22f41ac835706e6) (w 0x13441180b7067e 0x10e2e280448047 0x295c3208b770089 0x10c2f68a130862)))) (q (q (q (w 0x284a011c0b70046 0xb5c52b8a2b0b9a 0x1e5c3d9852f0a52 0x8c0c780c9030e) (w 0x134411805100aa 0x104440810b016e 0x945aa8007001a 0x84a011c0210cd6)) (q (w 0xa605f807b0052 0x51406984a701f9 0x20c2938033107a 0x80c0dd82950a5a) (w 0x34431584690052 0x8c14981e3017e 0x1c33580411102 0x945aa800d016e))) (q (q (w 0xa3c04040238042 0xdf433285e68067 0x22f41238027016e 0x10601380b706fa) (w 0x179c2d7810715c9 0xdf445e80410cca 0x2dc0118775004e 0x843358b55001a)) (q (w 0x10c2f34041804a 0x2d5405b866b0492 0x45c04e801e8087 0xbec066811d00b6) (w 0x22f411a838305fa 0x49c01380330086 0x112021cb55016e 0x9c01989d302ae)))))))) (q (q (q (q (q (q (w 0x90c45e80b7024e 0x8c02987750086 0x2d540208007001a 0x1e010866b004a) (w 0x197c03384b90229 0x295c38185350882 0x149c295830b035e 0x274c1be838302ae)) (q (w 0x25143d98181117a 0x49c3cb80270066 0x17dc0184033816e 0xe432880b707b6) (w 0x220411b804b0066 0x14c3ba8127000e 0x2d5400680b70046 0x1e010866b004a))) (q (q (w 0x18430d8049007d 0x241ea8a41106e 0x20dc4f9806308ee 0x84003866f0ce6) (w 0x19cc00483d5053a 0x3601080070cde 0x5ac293803511b9 0x160445340238eae)) (q (w 0x21fc011889f0136 0x20dc4f98063001a 0x84339866f000e 0x65c006c51d000f) (w 0x19b409840018002 0x4003800d046e 0x433686508043 0x8c0b888288047)))) (q (q (q (w 0xc8433680448047 0x7419b80010042 0x419080210046 0x148439c8ae48047) (w 0xc8400380230a3a 0x1e5a012c66d0002 0x6240bc81e30342 0x6e403f8137013e)) (q (w 0x295c25d84fb0122 0x14742908823046e 0x640ab8087067e 0x115451989cd04d2) (w 0x1c28b866d004a 0x8c31483210b8a 0x273400c40258002 0xc0200cc5c5166a))) (q (q (w 0x145c41480210a42 0x8601280070046 0xfe42bb80f10189 0x12ec03a81b9026e) (w 0x1484098822d162e 0x55c043825b0a3a 0x115451989cd0032 0x171431480250042)) (q (w 0x1c19080230a2e 0x8bc00440198002 0x8600c83670002 0x65c11b801b01ad) (w 0x2b2011c001000e 0x147401140258002 0x3040274031800e 0x6c40468521012e))))) (q (q (q (q (w 0x145c1a984bd05c2 0x2ec04f81668067 0x13c18584fb0546 0x12f4290851706fe) (w 0x2e201ac0270362 0x1cc04240398002 0x5f400281e707ae 0x1e5407080e5093e)) (q (w 0x1a4446c803b068a 0x146c12b88c51186 0x2a1c3d882690e9e 0x114c20d86b70d7a) (w 0xd42928383087e 0x6401381b10176 0xa3445580030ad6 0x145c02784fb1042))) (q (q (w 0x402001c0070a42 0x6fc073809f01f2 0x152c3b685650d6a 0x9452080710c42) (w 0x148428b804f0006 0xa740188019000e 0x19a4010800d032e 0xea422540038072)) (q (w 0x18842a580e70aca 0x19a400188bd1482 0xc400c80070072 0x1db40874003853a) (w 0x148428b8a410a96 0xc003829d0062 0x1629081768007 0xbb2001cabf0005)))) (q (q (q (w 0x40c1c182ef0a7e 0x8d4292851d014e 0x264167829b0532 0x2f407180c30db2) (w 0xd4c00280330c52 0xc4001829d157e 0x7a002c0070032 0x1b6411282e9034e)) (q (w 0x93c05881a304aa 0xc414e8003000a 0x3c01740038032 0x1b2002c00b0022) (w 0x161c050887b0036 0xc00c80070932 0x218a010c007008e 0x65c049801b0b16))) (q (q (w 0x860038021001a 0x195c28b85210009 0xbe25e80170362 0x1605085170009) (w 0x1262019c1ad0da1 0x640018521000a 0x3540354005800e 0xb7411280eb019a)) (q (w 0xe0c0d984990116 0x8401780b700f6 0x1405f80070006 0xdc075402f8032) (w 0x174065801f006b 0xd3410580af0052 0x1405f802f117a 0x840018019016e)))))) (q (q (q (q (w 0x2c00f400594c2 0x111c005c011001e 0x145c05b8b351426 0x6c56b400f8b8a) (w 0x148428e81970e72 0x460038003000a 0x2c22885b50bd5 0x7e45e827b0a42)) (q (w 0xe0c1c080fb043d 0x108c249848b0a7e 0x13ec22880bb0bd6 0x183c321800b16a2) (w 0x145c0ab85210bfa 0x2a010c00f0b8a 0x7c010402f8a42 0x1428b85c50022))) (q (q (w 0x460018019000e 0x54002859b001d 0x176c00c80070022 0x8e405440038006) (w 0x1d9c22a807d0982 0x65c00d80190046 0x1600380030a3a 0x3a41b689510025)) (q (w 0x12ec00c8067004e 0x46001800700fe 0x9405b85170279 0x64002807f0022) (w 0x24a002c003000e 0x4e03e80118b12 0xc28e80190046 0xba002c007000a)))) (q (q (q (w 0x1400fc07f0a2e 0xca002c003000e 0x17b42e680190cca 0x1c28e802308aa) (w 0x149401540218006 0x5403280df0042 0x8c44085db016e 0xf5400c80010a66)) (q (w 0x14740cb80050036 0x2a002c003000e 0x4c002400b8a2e 0x1c28e801f0046) (w 0x1dfa002c0030032 0x4e41188130a9a 0x1dc05a801b0055 0x4c28e8197046e))) (q (q (w 0x2dc00a8c090b52 0xf5400080310bb6 0x6c40d281ad0006 0x4e0038019000a) (w 0x81c2e884fb009d 0xb456c854b014a 0xd9c00080090cd2 0x140d881ad07aa)) (w 0x1600380030032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,200),(2,16107872309),(3,224),(4,131948912115776),(5,15101182156),(6,215),(7,1085494518890373160),(8,1035951623716372521),(9,14227513384),(11,12953264180),(12,192),(14,132506520821961),(20,7121289985948788359208),(24,1966292),(26,56221839806623085169639464),(30,609139345595410440959126044712),(61,7121298999746991915048),(62,1085494518890438849),(87,95118829191208),(91,132504104607784),(95,106115287646248),(104,1135024766794563636),(144,1135037413527748797),(274,106115557081140),(349,1112492474402897972),(493,132505044328624),(736,1135037413527748780),(927,15436906537),(961,72241804197143180798927044),(1245,8301904129064263073949),(1362,954848893111279751),(1540,1085497267669508272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1970120 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x17b43c1839d0015 0x115403e80b707b6 0x4c28e84bb000a 0x2e0018019000e) (w 0xf541b385990011 0x2c00c80138006 0x1f40068010802b 0x640018015001b)) (q (w 0x1cfa008c00b000e 0x44002807d003a 0x1c00c80030016 0x198c552803c800b) (w 0x8944dd807b0052 0x2dc00785ed0b9a 0x1c05f803108aa 0x6400280170006))) (q (q (w 0x2c00680308017 0x2e00c8003000e 0x2bc15d80350079 0xe742e081210456) (w 0x12ec00785cd0f06 0x11542f6801d017e 0x19a400480b71812 0x1c005851d01a2)) (q (w 0xc1ea80050002 0x4c000c01906ce 0x1cfc00040058032 0xc0058005003a) (w 0x64003800500fa 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h81 h111 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1970120 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4043,(R u1 Z6 1),(R u1 Z6 1)⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121)⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,Z1227,(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨Z559,(R u85 Z1487 85),Z2369,Z3758⟩,⟨Z781,(R Z1656 u128 128),(R u60 (R u52 Z2649 52) 60),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4061,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u116 116),(R u101 Z1936 101),(R u121 Z2980 121)⟩,⟨⟨Z463,Z4146,Z463,Z463⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨Z607,Z1533,(R u127 (R u111 Z2416 111) 127),Z3854⟩,⟨Z811,Z1751,(R u101 (R u85 Z2736 85) 101),Z3967⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),Z2029,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z500,Z1341,Z2267,Z3570⟩,⟨(R Z665 u69 69),Z1559,(R u111 Z2470 111),Z3900⟩,⟨Z901,Z1797,Z2804,Z3993⟩⟩,⟨⟨⟨Z184,Z4100,Z184,Z184⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R u127 (R u111 Z3254 111) 127)⟩,⟨Z528,Z1426,Z2336,Z3663⟩,⟨Z718,(R u127 Z1598 127),(R Z2589 u116 116),Z3926⟩,⟨Z944,Z1848,Z2895,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨Z404,Z4128,Z404,Z404⟩,Z1231,Z2161,Z3337⟩,⟨Z564,Z1496,Z2373,Z3763⟩,⟨Z786,(R u37 (R u1 Z1666 1) 37),(R u60 (R u52 Z2656 52) 60),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z475,Z4152,Z475,Z475⟩,Z1319,(R u111 Z2207 111),Z3505⟩,⟨Z614,Z1539,(R u127 (R u111 Z2424 111) 127),Z3868⟩,⟨Z816,Z1755,Z2753,Z3971⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,(R u85 Z1111 85),Z2046,(R u64 Z3161 64)⟩,⟨Z504,(R (R Z1366 u28 28) u59 59),(R Z2275 u124 124),Z3579⟩,⟨(R Z670 u69 69),Z1580,Z2511,Z3908⟩,⟨Z922,Z1801,Z2839,Z4001⟩⟩,⟨⟨⟨Z188,Z4106,Z188,Z188⟩,Z1182,(R u121 Z2093 121),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z541,Z1434,Z2346,Z3707⟩,⟨Z723,(R u64 Z1610 64),(R Z2593 u116 116),Z3930⟩,⟨Z967,Z1855,(R Z2908 u116 116),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1251 57),Z2167,Z3395⟩,⟨(R (R Z590 u28 28) u44 44),Z1513,Z2378,Z3780⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),(R u60 (R u52 Z2661 52) 60),Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z3040 121)⟩,⟨⟨Z489,Z4163,Z489,Z489⟩,Z1331,Z2251,Z3524⟩,⟨Z618,Z1543,(R u111 Z2430 111),Z3875⟩,⟨Z822,Z1760,Z2793,Z3977⟩⟩,⟨⟨⟨Z174,Z4090,Z174,Z174⟩,(R u21 Z1140 21),Z2051,Z3193⟩,⟨Z508,Z1389,(R u101 Z2310 101),Z3614⟩,⟨Z697,Z1585,(R u52 Z2557 52),Z3916⟩,⟨Z927,Z1814,(R u127 Z2849 127),Z4013⟩⟩,⟨⟨⟨Z262,Z4110,Z262,Z262⟩,Z1216,(R u121 Z2106 121),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z545,Z1447,Z2358,Z3713⟩,⟨Z751,Z1637,(R Z2620 u59 59),Z3935⟩,⟨Z971,Z1866,(R u57 Z2924 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,(R u37 Z1910 37),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3439⟩,⟨Z597,Z1527,(R u111 Z2412 111),Z3830⟩,⟨Z806,Z1712,(R u60 (R u52 Z2665 52) 60),Z3961⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R Z3129 u63 63)⟩,⟨Z496,Z1337,Z2258,Z3564⟩,⟨Z647,Z1547,(R u111 Z2463 111),Z3892⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2797,Z3985⟩⟩,⟨⟨⟨Z180,Z4094,Z180,Z180⟩,(R u85 Z1156 85),Z2057,(R Z3207 u128 128)⟩,⟨Z518,Z1393,(R u101 Z2320 101),Z3637⟩,⟨Z707,(R u127 Z1589 127),Z2584,Z3922⟩,⟨(R Z933 u81 81),(R u52 Z1834 52),Z2855,Z4020⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨Z550,(R u85 Z1475 85),Z2365,Z3721⟩,⟨Z777,Z1644,(R Z2643 u116 116),Z3941⟩,⟨Z982,(R Z1870 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4044,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u52 Z993 52),(R u101 Z1889 101),(R u121 Z2934 121)⟩,⟨⟨(R Z348 u69 69),Z4124,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1228,Z2147,Z3327⟩,⟨Z560,(R u85 Z1488 85),Z2370,Z3759⟩,⟨Z782,(R Z1657 u128 128),(R u52 Z2651 52),Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u116 116),(R u101 Z1937 101),(R u121 Z2981 121)⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,(R (R Z1311 u28 28) u58 58),(R u111 Z2201 111),Z3493⟩,⟨Z609,Z1536,(R u111 Z2417 111),Z3861⟩,⟨Z812,Z1752,(R u101 (R u85 Z2742 85) 101),Z3968⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u85 Z1107 85),Z2042,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z501,(R (R Z1363 u28 28) u59 59),(R Z2270 u124 124),Z3572⟩,⟨(R Z666 u69 69),Z1565,Z2479,Z3903⟩,⟨Z906,Z1798,Z2806,Z3995⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u127 Z3255 127)⟩,⟨Z531,Z1428,Z2341,Z3665⟩,⟨Z719,(R u127 Z1599 127),(R Z2590 u116 116),Z3927⟩,⟨Z945,Z1849,Z2901,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4050,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u101 Z1894 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2164,Z3339⟩,⟨Z565,Z1500,Z2374,Z3764⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),(R u52 Z2657 52),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,Z1325,(R u111 Z2214 111),Z3519⟩,⟨Z615,Z1540,(R u127 (R u111 Z2425 111) 127),Z3870⟩,⟨Z817,Z1756,Z2790,Z3972⟩⟩,⟨⟨⟨Z159,Z4087,Z159,Z159⟩,(R u85 Z1112 85),Z2047,(R u64 Z3162 64)⟩,⟨Z505,Z1372,(R u37 Z2284 37),Z3598⟩,⟨Z671,Z1582,(R u121 Z2516 121),Z3909⟩,⟨Z923,Z1808,(R u127 Z2840 127),Z4003⟩⟩,⟨⟨⟨Z189,Z4107,Z189,Z189⟩,Z1199,(R u121 Z2096 121),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z542,Z1437,Z2347,Z3708⟩,⟨Z724,(R Z1627 u28 28),Z2594,Z3931⟩,⟨Z968,Z1857,(R Z2909 u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4054,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1026,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),Z2168,Z3432⟩,⟨(R (R Z591 u28 28) u44 44),Z1517,Z2379,Z3784⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u60 (R u52 Z2662 52) 60),Z3956⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u121 Z3041 121)⟩,⟨Z491,Z1334,Z2253,Z3525⟩,⟨Z621,Z1544,Z2435,Z3876⟩,⟨Z823,Z1761,Z2794,Z3979⟩⟩,⟨⟨⟨Z175,Z4091,Z175,Z175⟩,(R u21 Z1141 21),Z2052,Z3204⟩,⟨Z510,Z1390,(R u101 Z2311 101),Z3615⟩,⟨Z698,(R u127 Z1586 127),(R Z2566 u58 58),Z3918⟩,⟨Z929,Z1817,(R u127 Z2850 127),Z4017⟩⟩,⟨⟨⟨Z264,Z4112,Z264,Z264⟩,Z1217,(R u121 Z2109 121),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z546,(R u21 Z1449 21),Z2359,Z3715⟩,⟨(R u111 Z757 111),Z1638,Z2639,Z3936⟩,⟨Z972,(R Z1867 u116 116),(R u57 Z2925 57),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u116 116),(R u101 Z1932 101),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3456⟩,⟨Z598,Z1529,(R u111 Z2413 111),Z3833⟩,⟨Z807,Z1735,(R u60 (R u52 Z2667 52) 60),Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R u111 (R u101 Z1998 101) 111),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z497,Z1338,Z2260,Z3566⟩,⟨Z650,Z1550,(R u111 Z2465 111),Z3896⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2798,Z3987⟩⟩,⟨⟨⟨Z181,Z4095,Z181,Z181⟩,(R u85 Z1157 85),Z2059,(R Z3208 u128 128)⟩,⟨Z519,Z1421,(R u101 Z2322 101),Z3641⟩,⟨Z709,(R u127 Z1592 127),Z2586,Z3923⟩,⟨(R Z934 u81 81),(R Z1840 u44 44),Z2859,Z4021⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4117,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1223,(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨Z554,(R u85 Z1478 85),Z2366,Z3722⟩,⟨Z778,Z1646,(R Z2644 u116 116),Z3943⟩,⟨(R Z983 u81 81),(R u37 Z1875 37),(R u121 Z2930 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u52 Z999 52),(R u101 Z1890 101),(R u121 Z2935 121)⟩,⟨⟨Z379,Z4125,Z379,Z379⟩,Z1229,Z2152,Z3328⟩,⟨Z561,(R u85 Z1490 85),Z2371,Z3761⟩,⟨Z783,(R Z1658 u128 128),(R u60 (R u52 Z2652 52) 60),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1053 21),(R u101 Z1938 101),(R u121 Z2982 121)⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),(R u111 Z2202 111),Z3496⟩,⟨Z612,Z1537,(R u127 (R u111 Z2418 111) 127),Z3865⟩,⟨Z813,Z1753,(R u101 (R u85 Z2745 85) 101),Z3969⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,(R u85 Z1108 85),Z2043,(R u121 Z3150 121)⟩,⟨Z502,(R (R Z1364 u28 28) u59 59),(R Z2272 u124 124),Z3574⟩,⟨(R Z668 u69 69),Z1570,(R Z2487 u128 128),Z3904⟩,⟨Z920,Z1799,(R u127 Z2837 127),Z3997⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,(R u85 Z1170 85),(R u57 Z2074 57),(R u127 (R u111 Z3257 111) 127)⟩,⟨Z532,Z1431,Z2342,Z3668⟩,⟨Z720,Z1600,(R Z2591 u116 116),Z3928⟩,⟨Z956,Z1851,(R (R Z2906 u116 116) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1020,(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),Z2165,Z3341⟩,⟨(R (R Z588 u28 28) u44 44),Z1506,Z2375,Z3774⟩,⟨Z789,(R u37 (R u1 Z1677 1) 37),(R u60 (R u52 Z2658 52) 60),Z3952⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,(R u85 Z1064 85),Z1957,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1326,Z2220,Z3521⟩,⟨Z616,Z1541,(R u127 (R u111 Z2427 111) 127),Z3872⟩,⟨Z819,Z1757,Z2791,Z3973⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,Z1128,Z2048,(R u64 Z3174 64)⟩,⟨Z506,Z1384,(R u111 (R u101 Z2304 101) 111),Z3610⟩,⟨Z678,(R u127 Z1583 127),(R Z2537 u81 81),Z3911⟩,⟨Z924,Z1811,(R u127 Z2841 127),Z4006⟩⟩,⟨⟨⟨Z190,Z4108,Z190,Z190⟩,Z1213,(R u121 Z2100 121),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z543,(R Z1443 u124 124),Z2348,Z3710⟩,⟨(R Z746 u47 47),Z1634,(R u52 Z2597 52),Z3932⟩,⟨Z969,Z1862,(R (R Z2910 u116 116) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),Z2169,Z3433⟩,⟨Z595,Z1519,(R u111 Z2409 111),Z3789⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R u52 Z2663 52),Z3957⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u111 (R u101 Z1995 101) 111),Z3105⟩,⟨Z492,Z1335,Z2254,Z3536⟩,⟨Z622,Z1545,(R (R Z2457 u44 44) u47 47),Z3881⟩,⟨Z825,Z1763,Z2795,Z3981⟩⟩,⟨⟨⟨Z176,Z4092,Z176,Z176⟩,(R u21 Z1143 21),Z2054,(R Z3205 u128 128)⟩,⟨Z511,Z1391,(R u111 (R u101 Z2313 101) 111),Z3620⟩,⟨Z703,Z1587,Z2573,Z3919⟩,⟨(R Z930 u81 81),Z1818,Z2851,Z4018⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,Z1219,Z2112,(R u64 Z3284 64)⟩,⟨Z547,(R u21 Z1456 21),Z2361,Z3716⟩,⟨(R u111 Z763 111),Z1640,(R Z2641 u116 116),Z3938⟩,⟨Z980,(R Z1868 u116 116),(R u57 Z2926 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1038 u116 116),(R u101 Z1933 101),(R u121 Z2978 121)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u121 Z1280 121),(R (R Z2194 u44 44) u59 59),Z3458⟩,⟨Z602,Z1530,(R u127 (R u111 Z2414 111) 127),Z3835⟩,⟨Z809,Z1749,(R u37 (R u21 Z2719 21) 37),Z3965⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4080,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),(R u111 (R u101 Z1999 101) 111),(R u121 Z3137 121)⟩,⟨Z498,Z1339,Z2262,Z3568⟩,⟨Z654,Z1551,(R u111 Z2466 111),Z3897⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2802,Z3989⟩⟩,⟨⟨⟨Z182,Z4096,Z182,Z182⟩,(R u85 Z1159 85),Z2061,(R Z3210 u128 128)⟩,⟨Z521,Z1422,Z2329,Z3652⟩,⟨Z710,(R u127 Z1595 127),Z2587,Z3924⟩,⟨Z936,Z1845,Z2888,Z4022⟩⟩,⟨⟨⟨Z309,Z4119,Z309,Z309⟩,Z1225,(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨Z555,(R u85 Z1481 85),Z2367,Z3724⟩,⟨Z779,(R Z1654 u128 128),(R Z2645 u116 116),Z3944⟩,⟨(R Z985 u81 81),(R u37 Z1879 37),(R u121 Z2931 121),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,Z1230,Z2155,Z3331⟩,⟨Z563,(R u85 Z1493 85),Z2372,Z3762⟩,⟨Z784,Z1659,(R u60 (R u52 Z2655 52) 60),Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R Z2998 u124 124)⟩,⟨⟨Z474,Z4150,Z474,Z474⟩,(R (R Z1314 u28 28) u58 58),(R u111 Z2203 111),Z3500⟩,⟨Z613,Z1538,(R u127 (R u111 Z2420 111) 127),Z3866⟩,⟨Z815,Z1754,(R u101 (R u85 Z2746 85) 101),Z3970⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,(R u85 Z1109 85),Z2045,Z3158⟩,⟨Z503,(R (R Z1365 u28 28) u59 59),(R Z2274 u124 124),Z3578⟩,⟨(R Z669 u69 69),(R Z1577 u63 63),Z2488,Z3906⟩,⟨Z921,Z1800,Z2838,Z3999⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,Z1180,(R u57 Z2080 57),(R (R u127 Z3259 127) u128 128)⟩,⟨Z539,Z1432,Z2345,Z3670⟩,⟨Z722,Z1606,Z2592,Z3929⟩,⟨Z959,Z1853,(R (R Z2907 u116 116) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2166,Z3359⟩,⟨(R (R Z589 u28 28) u44 44),Z1512,Z2377,Z3776⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R u52 Z2660 52),Z3953⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨⟨Z488,Z4159,Z488,Z488⟩,Z1328,Z2250,Z3522⟩,⟨Z617,Z1542,(R u127 (R u111 Z2428 111) 127),Z3874⟩,⟨Z820,Z1758,Z2792,Z3974⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,Z1129,Z2049,(R Z3183 u58 58)⟩,⟨Z507,Z1388,(R u101 Z2307 101),Z3613⟩,⟨Z694,Z1584,Z2541,Z3914⟩,⟨Z925,Z1813,Z2842,Z4009⟩⟩,⟨⟨⟨Z261,Z4109,Z261,Z261⟩,Z1215,(R u121 Z2102 121),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z544,(R Z1444 u124 124),Z2356,Z3712⟩,⟨(R Z747 u47 47),Z1635,(R u52 Z2604 52),Z3933⟩,⟨Z970,(R Z1865 u116 116),(R (R Z2911 u116 116) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1029,Z1905,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),Z2170,Z3437⟩,⟨Z596,Z1524,(R u127 (R u111 Z2411 111) 127),Z3823⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2664 52) 60),Z3959⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨Z495,Z1336,Z2256,Z3563⟩,⟨Z645,Z1546,(R u111 Z2462 111),Z3888⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2796,Z3983⟩⟩,⟨⟨⟨Z177,Z4093,Z177,Z177⟩,Z1154,Z2056,(R Z3206 u128 128)⟩,⟨Z512,Z1392,(R u111 (R u101 Z2317 101) 111),Z3632⟩,⟨Z704,(R u127 Z1588 127),Z2574,Z3920⟩,⟨(R Z932 u81 81),(R u52 Z1828 52),(R u127 Z2852 127),Z4019⟩⟩,⟨⟨⟨Z291,Z4115,Z291,Z291⟩,Z1221,Z2117,(R u64 (R Z3288 u63 63) 64)⟩,⟨Z548,(R u21 Z1462 21),Z2362,Z3718⟩,⟨(R u111 Z766 111),Z1643,(R Z2642 u116 116),Z3940⟩,⟨Z981,(R Z1869 u116 116),(R u57 Z2928 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u116 116),(R u101 Z1934 101),(R u121 Z2979 121)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,Z1288,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3467⟩,⟨Z603,Z1532,(R u111 Z2415 111),Z3840⟩,⟨Z810,Z1750,(R u37 (R u21 Z2720 21) 37),Z3966⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1105 85),Z2011,(R u121 Z3138 121)⟩,⟨Z499,Z1340,Z2264,Z3569⟩,⟨Z656,Z1553,(R u111 Z2468 111),Z3898⟩,⟨Z883,Z1796,Z2803,Z3990⟩⟩,⟨⟨⟨Z183,Z4099,Z183,Z183⟩,(R u85 Z1166 85),Z2064,(R u127 Z3252 127)⟩,⟨Z522,Z1425,Z2335,Z3656⟩,⟨Z716,(R u127 Z1597 127),(R Z2588 u116 116),Z3925⟩,⟨Z941,Z1846,Z2889,Z4023⟩⟩,⟨⟨⟨Z331,Z4120,Z331,Z331⟩,Z1226,(R Z2142 u58 58),Z3322⟩,⟨Z558,(R u85 Z1482 85),Z2368,Z3756⟩,⟨Z780,(R Z1655 u128 128),Z2646,Z3945⟩,⟨(R Z988 u81 81),(R u37 Z1882 37),(R u121 Z2932 121),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
