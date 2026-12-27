import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1761491) (lf 100066832859176) (lf 9518817198302440767492)) (node (lf 10671546515) (lf 15638257865) (lf 10671546515) (lf 10671546515)) (node (lf 30239321546759) (lf 141304224653533) (lf 30239321546759) (lf 30239321546759)) (node (lf 35738356211743) (lf 3547567) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 1543577607) (lf 8120885321) (lf 139650057355316) (lf 1543577607)) (node (lf 50029859676187) (lf 16980484269) (lf 50029859676187) (lf 50029859676187)) (node (lf 1417261) (lf 141304359002361) (lf 1417261) (lf 1417261)) (node (lf 1441187619047702576) (lf 3441021) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 7379454313395251101828) (lf 15101321375) (lf 15033172035) (lf 7379454313395251101828)) (node (lf 35736342749213) (lf 141303419363565) (lf 35736342749213) (lf 35736342749213)) (node (lf 62126769446929) (lf 9482761497348356702400) (lf 62126769446929) (lf 62126769446929)) (node (lf 15503909063) (lf 138548935098396) (lf 15503909063) (lf 15503909063))) (node (node (lf 14161240211) (lf 127558517031076) (lf 131956428636256) (lf 14161240211)) (node (lf 319523) (lf 1040487) (lf 319523) (lf 319523)) (node (lf 2040001) (lf 3244331) (lf 2040001) (lf 2040001)) (node (lf 1712271) (lf 1335363) (lf 1712271) (lf 1712271)))) (node (node (node (lf 1204359) (lf 14832787605) (lf 126455112319016) (lf 1204359)) (node (lf 12282224791) (lf 16712081641) (lf 12282224791) (lf 12282224791)) (node (lf 8486322024707362447522) (lf 1153060609606779068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200686117039) (lf 3318163) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 11208417415) (lf 68725987057693) (lf 117659958689846) (lf 11208417415)) (node (lf 51129237020685) (lf 62129856897071) (lf 51129237020685) (lf 51129237020685)) (node (lf 11611185293) (lf 141304358969569) (lf 11611185293) (lf 11611185293)) (node (lf 17248559265) (lf 9663963152) (lf 17248559265) (lf 17248559265))) (node (node (lf 17043571204103) (lf 17114587295) (lf 17046683715) (lf 17043571204103)) (node (lf 53330676293661) (lf 9445818464107209818288) (lf 53330676293661) (lf 53330676293661)) (node (lf 169328817643540) (lf 3227907) (lf 169328817643540) (lf 169328817643540)) (node (lf 99135754491495030974873608) (lf 100066161770526) (lf 99135754491495030974873608) (lf 99135754491495030974873608))) (node (node (lf 1220755) (lf 127008828350631) (lf 136354877866086) (lf 1220755)) (node (lf 1859747) (lf 843831) (lf 1859747) (lf 1859747)) (node (lf 12819341499) (lf 3424565) (lf 12819341499) (lf 12819341499)) (node (lf 1958111) (lf 14362632278) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 14094467220) (lf 105565196386356) (lf 11074084997)) (node (lf 14429905047) (lf 15638012073) (lf 14429905047) (lf 14429905047)) (node (lf 10920940892388331929608) (lf 1720444884026638398) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 140200551833775) (lf 3457393) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1122313) (lf 138553499295900) (lf 136351656640566) (lf 1122313)) (node (lf 8117288054694580748428) (lf 140203907735727) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 91277957943850287122137102) (lf 141304224751857) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490495621) (lf 139647641436176) (lf 13490495621) (lf 13490495621))) (node (node (lf 82209907429036952849072136) (lf 1153045214564942032) (lf 139651399532616) (lf 82209907429036952849072136)) (node (lf 15100813471) (lf 2056403) (lf 15100813471) (lf 15100813471)) (node (lf 1396149973036613654) (lf 3457297) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1044945627757707400) (lf 139648580960286) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 1220741) (lf 1071983720075411622) (lf 136355548954736) (lf 1220741)) (node (lf 11342749829) (lf 17181909224) (lf 11342749829) (lf 11342749829)) (node (lf 35738221977629) (lf 3408183) (lf 35738221977629) (lf 35738221977629)) (node (lf 62128917192777) (lf 16107044899) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 11074183301) (lf 118211594469526) (lf 126455917625396) (lf 11074183301)) (node (lf 1220745) (lf 68727060930637) (lf 1220745) (lf 1220745)) (node (lf 1417379) (lf 1153061709118554302) (lf 1417379) (lf 1417379)) (node (lf 9371810785588751548590) (lf 3187075) (lf 9371810785588751548590) (lf 9371810785588751548590))) (node (node (lf 9731907717) (lf 15101321431) (lf 136352327729216) (lf 9731907717)) (node (lf 8191210140627843072142) (lf 62129856946281) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 62125695688745) (lf 141303956250817) (lf 62125695688745) (lf 62125695688745)) (node (lf 15503794375) (lf 117658213859356) (lf 15503794375) (lf 15503794375))) (node (node (lf 7674638256168252850312) (lf 1153045214430625952) (lf 136353804124246) (lf 7674638256168252850312)) (node (lf 15100813457) (lf 1040505) (lf 15100813457) (lf 15100813457)) (node (lf 1499305) (lf 3408169) (lf 1499305) (lf 1499305)) (node (lf 7315496973) (lf 12080930868) (lf 7315496973) (lf 7315496973))) (node (node (lf 30238650327059) (lf 66528037642281) (lf 139654620758136) (lf 30238650327059)) (node (lf 6641602578041397330052) (lf 2072701) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 3408193) (lf 139101174472877) (lf 139101174472877)) (node (lf 14027399313) (lf 16912769148) (lf 14027399313) (lf 14027399313))))) (node (node (node (node (lf 1106053) (lf 1728659) (lf 109962437656616) (lf 1106053)) (node (lf 12282159251) (lf 15638257833) (lf 12282159251) (lf 12282159251)) (node (lf 56628540153895) (lf 139104127525053) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956087) (lf 3424585) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1543626759) (lf 8120967241) (lf 105565330604086) (lf 1543626759)) (node (lf 102265051635858) (lf 138554573168812) (lf 102265051635858) (lf 102265051635858)) (node (lf 11879686309) (lf 141304359002337) (lf 11879686309) (lf 11879686309)) (node (lf 1441187619047702560) (lf 3539325) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 24740957921293) (lf 140202833862815) (lf 15435874371) (lf 24740957921293)) (node (lf 53330676293663) (lf 141303419347153) (lf 53330676293663) (lf 53330676293663)) (node (lf 6863008549520194945170) (lf 3162371) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036103) (lf 139648446742556) (lf 14430036103) (lf 14430036103))) (node (node (lf 1220629) (lf 129757540286628) (lf 136354475212896) (lf 1220629)) (node (lf 1351843) (lf 1040471) (lf 1351843) (lf 1351843)) (node (lf 2039977) (lf 3309867) (lf 2039977) (lf 2039977)) (node (lf 1827015) (lf 13422362659) (lf 1827015) (lf 1827015)))) (node (node (node (lf 1335431) (lf 14161584277) (lf 136350717116456) (lf 1335431)) (node (lf 14429708439) (lf 16175145161) (lf 14429708439) (lf 14429708439)) (node (lf 1384489) (lf 1139548160517701820) (lf 1384489) (lf 1384489)) (node (lf 140200686117023) (lf 3473761) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 13355901063) (lf 16980386013) (lf 123157516910646) (lf 13355901063)) (node (lf 85837127663781805736280084) (lf 140203907735783) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906218149) (lf 141304358969537) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 100065222246416) (lf 1613893) (lf 1613893))) (node (node (lf 87420906365063) (lf 1843297) (lf 117661166649416) (lf 87420906365063)) (node (lf 53330676293649) (lf 9445818464106941382832) (lf 53330676293649) (lf 53330676293649)) (node (lf 1387141674136010772) (lf 3252619) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 128107132035271) (lf 117658348077086) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 10537312403) (lf 1071984270166999238) (lf 139653412798566) (lf 10537312403)) (node (lf 1351717) (lf 712759) (lf 1351717) (lf 1351717)) (node (lf 12685107355) (lf 3473717) (lf 12685107355) (lf 12685107355)) (node (lf 1958031) (lf 15033172003) (lf 1958031) (lf 1958031)))) (node (node (node (lf 13221568645) (lf 14765555860) (lf 109963242962996) (lf 13221568645)) (node (lf 7896026205551422750854) (lf 9150666052579047833768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 10920940892388331913224) (lf 141304358985967) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 140200551833759) (lf 3482023) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 40134926016521) (lf 69825498701911) (lf 138550679928886) (lf 40134926016521)) (node (lf 8117414157133615890572) (lf 17114718439) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11879702695) (lf 141304224751841) (lf 11879702695) (lf 11879702695)) (node (lf 1613957) (lf 10469269532) (lf 1613957) (lf 1613957))) (node (node (lf 82209907429036952849055752) (lf 1013431976714698912) (lf 123159664394326) (lf 82209907429036952849055752)) (node (lf 123705863954577) (lf 1859795) (lf 123705863954577) (lf 123705863954577)) (node (lf 855784546461073558) (lf 3178773) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1044949476249747592) (lf 11274616867) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 1482901) (lf 1908841) (lf 138554572243056) (lf 1482901)) (node (lf 12148121765) (lf 17114833147) (lf 12148121765) (lf 12148121765)) (node (lf 68723839311925) (lf 3359035) (lf 68723839311925) (lf 68723839311925)) (node (lf 62127843385361) (lf 16643981347) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 13221666949) (lf 122060220711062) (lf 131953475846196) (lf 13221666949)) (node (lf 1319049) (lf 68727060930605) (lf 1319049) (lf 1319049)) (node (lf 1532077) (lf 1153061709118423230) (lf 1532077) (lf 1532077)) (node (lf 9371810785588751483038) (lf 3219847) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 13490004101) (lf 140202833862871) (lf 138551351017536) (lf 13490004101)) (node (lf 8191210140077751713934) (lf 13577312605488510795824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737416572945) (lf 141303956119745) (lf 35737416572945) (lf 35737416572945)) (node (lf 13490512007) (lf 123155772080156) (lf 13490512007) (lf 13490512007))) (node (node (lf 10134659219) (lf 1892579) (lf 138552827412566) (lf 10134659219)) (node (lf 15101075617) (lf 991335) (lf 15101075617) (lf 15101075617)) (node (lf 2039991) (lf 3424553) (lf 2039991) (lf 2039991)) (node (lf 1712327) (lf 12214255651) (lf 1712327) (lf 1712327))) (node (node (lf 30238650327047) (lf 62129453998121) (lf 139654889193596) (lf 30238650327047)) (node (lf 1368103) (lf 208915598770236) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 3440961) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16175079633) (lf 17046683683) (lf 16175079633) (lf 16175079633))))) (node (node (node (node (lf 1204357) (lf 14430134419) (lf 117659019165736) (lf 1204357)) (node (lf 14429642899) (lf 136905372803303) (lf 14429642899) (lf 14429642899)) (node (lf 127005875298439) (lf 1153060609606910172) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956063) (lf 3244363) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 11208302727) (lf 1810525) (lf 12214362166) (lf 11208302727)) (node (lf 102265185853586) (lf 1957999) (lf 102265185853586) (lf 102265185853586)) (node (lf 15906250925) (lf 141304359002305) (lf 15906250925) (lf 15906250925)) (node (lf 1441187619047604256) (lf 3383707) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 42333143965709) (lf 17114587351) (lf 16107044931) (lf 42333143965709)) (node (lf 35736342732817) (lf 9445818464107210014928) (lf 35736342732817) (lf 35736342732817)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805)) (node (lf 15503777927) (lf 10603487262) (lf 15503777927) (lf 15503777927))) (node (node (lf 29139004465171) (lf 129757942939812) (lf 138553498501216) (lf 29139004465171)) (node (lf 1368227) (lf 1040439) (lf 1368227) (lf 1368227)) (node (lf 1116998272919437480) (lf 3457327) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1958087) (lf 13423108168) (lf 1958087) (lf 1958087)))) (node (node (node (lf 1335443) (lf 14765670596) (lf 139649252048936) (lf 1335443)) (node (lf 12282159239) (lf 16712016073) (lf 12282159239) (lf 12282159239)) (node (lf 10920688686960707141640) (lf 1153060608667254972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 140200551866551) (lf 3539297) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 13356032135) (lf 15101304989) (lf 126456051843126) (lf 13356032135)) (node (lf 85837127663781805736230924) (lf 16175194343) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906349229) (lf 141304358904033) (lf 15906349229) (lf 15906349229)) (node (lf 1646789) (lf 117657408552976) (lf 1646789) (lf 1646789))) (node (node (lf 10671497359) (lf 12986944728738600452128) (lf 123158724870216) (lf 10671497359)) (node (lf 10805829789) (lf 9445818463007429755056) (lf 10805829789) (lf 10805829789)) (node (lf 846776247694688404) (lf 3416479) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1044949476249747652) (lf 123155906297886) (lf 1044949476249747652) (lf 1044949476249747652))) (node (node (lf 10537312389) (lf 1071984270166999206) (lf 16643981419) (lf 10537312389)) (node (lf 29140078370853) (lf 2039929) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325083) (lf 3522869) (lf 12819325083) (lf 12819325083)) (node (lf 1712209) (lf 15435874339) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11074117765) (lf 122060220809414) (lf 117659824472116) (lf 11074117765)) (node (lf 1237141) (lf 893035) (lf 1237141) (lf 1237141)) (node (lf 10994736881380318609442) (lf 141304358887647) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 140200551768223) (lf 3539313) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 9731907719) (lf 53332690001951) (lf 139650191573046) (lf 9731907719)) (node (lf 8191075032088930599054) (lf 16040911023) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226791) (lf 141304224751809) (lf 12819226791) (lf 12819226791)) (node (lf 56630687899719) (lf 98966515908636) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 6493974569610265067656) (lf 1153045214564941984) (lf 126458199326806) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 1728691) (lf 10805813393) (lf 10805813393)) (node (lf 1499317) (lf 3211543) (lf 1499317) (lf 1499317)) (node (lf 1044949476249731208) (lf 11275624488) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 10537312389) (lf 62129454243881) (lf 139654083887216) (lf 10537312389)) (node (lf 11611185285) (lf 17114816699) (lf 11611185285) (lf 11611185285)) (node (lf 68723839311901) (lf 3391803) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206729) (lf 16644333688) (lf 15101206729) (lf 15101206729)))) (node (node (node (lf 13221798021) (lf 6510272585) (lf 136351522422836) (lf 13221798021)) (node (lf 87970997764232) (lf 13429734148749316948012) (lf 87970997764232) (lf 87970997764232)) (node (lf 1532079) (lf 1153061708313116862) (lf 1532079) (lf 1532079)) (node (lf 1581121) (lf 3391869) (lf 1581121) (lf 1581121))) (node (node (lf 11342585993) (lf 123710025162911) (lf 139650862661696) (lf 11342585993)) (node (lf 1318945) (lf 13577312605488242360368) (lf 1318945) (lf 1318945)) (node (lf 62126769446953) (lf 9482770506747171700928) (lf 62126769446953) (lf 62126769446953)) (node (lf 127008023060679) (lf 126454307012636) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10403111059) (lf 129757943185604) (lf 139652339056726) (lf 10403111059)) (node (lf 1335331) (lf 991319) (lf 1335331) (lf 1335331)) (node (lf 1581237) (lf 3457321) (lf 1581237) (lf 1581237)) (node (lf 1827025) (lf 12215148598) (lf 1827025) (lf 1827025))) (node (node (lf 47832447049751) (lf 16175145191) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239724216359) (lf 208915598639164) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808194401697964) (lf 3473729) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101206673) (lf 17046986878) (lf 15101206673) (lf 15101206673))))) (node (node (node (node (lf 1335429) (lf 14832787653) (lf 123156577386536) (lf 1335429)) (node (lf 10671546503) (lf 136904835915977) (lf 10671546503) (lf 10671546503)) (node (lf 6715398561535624495238) (lf 1153060609606910140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117051) (lf 3293515) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 13355786375) (lf 68725718605853) (lf 109963377180726) (lf 13355786375)) (node (lf 51129237069845) (lf 69826572574823) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992677) (lf 141304358969585) (lf 12684992677) (lf 12684992677)) (node (lf 1441187618913386528) (lf 3539327) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 94567664820356) (lf 140202699579551) (lf 16643981379) (lf 94567664820356)) (node (lf 53328528777233) (lf 9445818464107210014896) (lf 53328528777233) (lf 53328528777233)) (node (lf 169328817643556) (lf 3195139) (lf 169328817643556) (lf 169328817643556)) (node (lf 127008023044231) (lf 98966650126366) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1243008891726479364) (lf 128108608413863) (lf 139653010145376) (lf 1243008891726479364)) (node (lf 1466531) (lf 843863) (lf 1466531) (lf 1466531)) (node (lf 1414164371881811994) (lf 3391797) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1630351) (lf 14362001443) (lf 1630351) (lf 1630351)))) (node (node (node (lf 89070240841860) (lf 14765670548) (lf 100067638165556) (lf 89070240841860)) (node (lf 14429642887) (lf 16712016041) (lf 14429642887) (lf 14429642887)) (node (lf 10920940892388331929636) (lf 2089087) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 140200551866527) (lf 3178861) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 7305658333200028598407) (lf 16980353181) (lf 131953610063926) (lf 7305658333200028598407)) (node (lf 6936696433977169445004) (lf 17114734831) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906218125) (lf 141304358772929) (lf 15906218125) (lf 15906218125)) (node (lf 13490495621) (lf 136349106503696) (lf 13490495621) (lf 13490495621))) (node (node (lf 10671480967) (lf 141302345474257) (lf 136352864600136) (lf 10671480967)) (node (lf 10805829777) (lf 2056419) (lf 10805829777) (lf 10805829777)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191)) (node (lf 936859236700815496) (lf 136350046027806) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 1286293) (lf 1044962122311188646) (lf 16912449643) (lf 1286293)) (node (lf 29139809902597) (lf 17249018089) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548349) (lf 3359031) (lf 1548349) (lf 1548349)) (node (lf 44535388905489) (lf 15436374118) (lf 44535388905489) (lf 44535388905489)))) (node (node (node (lf 13221601413) (lf 122060220809366) (lf 123157382692916) (lf 13221601413)) (node (lf 1237129) (lf 1941613) (lf 1237129) (lf 1237129)) (node (lf 1433773) (lf 1153061709118554334) (lf 1433773) (lf 1433773)) (node (lf 7084410014100092207262) (lf 3449251) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 13490004103) (lf 69825498701855) (lf 117660629778496) (lf 13490004103)) (node (lf 8191210140627843104918) (lf 1974385) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16040452263) (lf 141303956250849) (lf 16040452263) (lf 16040452263)) (node (lf 14430052551) (lf 100066027552796) (lf 14430052551) (lf 14430052551))) (node (node (lf 7674566190327676371080) (lf 1153045214564843680) (lf 131955757547606) (lf 7674566190327676371080)) (node (lf 15100813469) (lf 137454121795762) (lf 15100813469) (lf 15100813469)) (node (lf 1581239) (lf 3522845) (lf 1581239) (lf 1581239)) (node (lf 1486246157188956226) (lf 12080021539) (lf 1486246157188956226) (lf 1486246157188956226))) (node (node (lf 1237015) (lf 57731273269289) (lf 138555109113976) (lf 1237015)) (node (lf 12148056197) (lf 139654890217658) (lf 12148056197) (lf 12148056197)) (node (lf 68723570810909) (lf 3375425) (lf 68723570810909) (lf 68723570810909)) (node (lf 16174948553) (lf 16912449571) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 7231862348606289805445) (lf 8120967255) (lf 138550545711156) (lf 7231862348606289805445)) (node (lf 32437673631771) (lf 16175177901) (lf 32437673631771) (lf 32437673631771)) (node (lf 102266259734690) (lf 1148555359906676926) (lf 102266259734690) (lf 102266259734690)) (node (lf 11806208975238779502624) (lf 3416479) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 13490266249) (lf 17114603743) (lf 14362001475) (lf 13490266249)) (node (lf 18144022470673) (lf 13577312604388730732592) (lf 18144022470673) (lf 18144022470673)) (node (lf 62125695639569) (lf 9482770506746634698944) (lf 62125695639569) (lf 62125695639569)) (node (lf 127007083520135) (lf 136349911810076) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 12013723795) (lf 129757943185572) (lf 126458870415456) (lf 12013723795)) (node (lf 303139) (lf 991287) (lf 303139) (lf 303139)) (node (lf 2039989) (lf 3162411) (lf 2039989) (lf 2039989)) (node (lf 1958097) (lf 12885426211) (lf 1958097) (lf 1958097))) (node (node (lf 10256777031044682629126) (lf 16712016103) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 56628003282983) (lf 1711436585126035516) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 3522881) (lf 1564735) (lf 1564735)) (node (lf 132506252353681) (lf 98967321215016) (lf 132506252353681) (lf 132506252353681))))))
set_option maxRecDepth 65536 in
private def p2539998 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c4185822f077d 0x4a4057447d82de 0x62408f447f824e 0x91410a4187830e) (w 0xdbe1d2836e8313 0x292240c39f0739 0x120e05880b302d6 0xc12242c2d1041d)) (q (w 0x22c10b430585e6 0x12261cf8378890f 0xcae19583210875 0xcac23d83350879) (w 0xc2617983088657 0xda219ac32105e1 0xc9421c4369872e 0xcae195847708f2))) (q (q (w 0x86221dc48906cd 0x8f410b448b837a 0x12361798306847b 0xdda184c3230611) (w 0x1cc1da448f86de 0x1fe1aa807e8923 0xe1a1aac0730841 0x4540eb83630712)) (q (w 0xe1e100820e86c7 0x121a1c4c2e308f1 0x1bc2484247848e 0x1246117820e890f) (w 0x3a249c39f06cd 0x63408f449587ea 0x125e21d81a6831b 0xc2224cc0d70139)))) (q (q (q (w 0x90c12b449b8456 0x58c231449d81a2 0xda41d0449f880e 0x6b4108436985fa) (w 0x115c193845c8743 0x69c0d1813d0306 0xc84172845c8943 0x16404b80b88947)) (q (w 0x32c06183ad0796 0xa5c17d4059817a 0xe740a380eb04be 0x12841bc834d06ce) (w 0x164251845b02e6 0x10dc20a81350266 0x57c2028429020e 0xbc40b1815b02c2))) (q (q (w 0x3940f381db03c6 0x6cc1084059805a 0x56c0af840e83cf 0x9a40e080588943) (w 0x12241ce405984ce 0xd62251c1a30913 0x3e21b3c367073e 0xa8c12f825d0366)) (q (w 0x6e41758426894b 0x16602c821d02b6 0x51a253c1ad04c1 0xda60bb822906d2) (w 0xc5a1c1c3970705 0x4ac15144a985e6 0xd6a255c25d04c2 0xe7417e435b872e))))) (q (q (q (q (w 0x6cc255434d869a 0x2d40b68198872f 0x128c17e439d8172 0x10ee21d81a28947) (w 0xb1616581250589 0xbea256c2f5023d 0x12260b981a70912 0xd261a583490001)) (q (w 0x4521a5c34f06d9 0xe140eb434f86c2 0xd861c9839083af 0xc9c239436d8716) (w 0xcc423a43858642 0x21c2c38508f6 0xd721a1c3450686 0xbcc18c43458726))) (q (q (w 0xe460d9826086bb 0x84a239c193063d 0x6b410644af8366 0x10ee21d81468963) (w 0x5f2259c201042d 0x4ec0d3416b82d6 0x694247815082fb 0x12d613382f0891f)) (q (w 0x58c08381170949 0xccc01680e502b6 0x9a41338145066e 0x12de25a805908ce) (w 0x8b40f181db04a5 0x12ee0af84208973 0x39425244b7896e 0x41c08b815f0216)))) (q (q (q (w 0x99c01680e502b6 0xc9c085832104d2 0x842133c4b5096e 0xbb424f42698402) (w 0x12d425b832900b2 0x2841b1426784ce 0x96c13740a1813e 0x8e410a449f84fe)) (q (w 0x12d609480b2894b 0x9ba25bc28d08a1 0x1cc1084027804e 0x28225fc201097b) (w 0x2fc05580ad0086 0x2ae09282628087 0x85a092c1910319 0xc049418d8476))) (q (q (w 0xe041bf4003800a 0x646115820e8127 0x8421bfc25b04d5 0xb741c440138026) (w 0xc6c15884ac8713 0x96c25542b1863a 0x5c02344c1835a 0x11e0728108802f)) (q (w 0x41a073c0e70285 0x38c07c410781ca 0x42614a829c81f3 0x452000c3470001) (w 0xd94098411586be 0x50e1b981668263 0x50a0b3c37502cd 0xe7c0b34143874a)))))) (q (q (q (q (q (w 0xa761c9835082cf 0xd5a098c3930261 0xe6408a43478702 0x61cd8000822b) (w 0x3a1a8c0dd001d 0xf54007435787c2 0xd961f2800e86bf 0x3a1b9c3fd001d)) (q (w 0xf74007437587d2 0xe4e1ec800e8703 0xe660b881730781 0xe6e0468083001d) (w 0xe7e04680830929 0xe96034807106bd 0xf060c281810869 0x94611f81fb04a1))) (q (q (w 0x51a186c22f0619 0xbcc18d43dd892e 0xf8609e81a68637 0xf9607080df021d) (w 0x11ba261c1bb039d 0x1232237c29505f6 0xaac16544c5864a 0x131e00e800e8597)) (q (w 0x131a264c2010915 0x24c0d144c781c6 0x132e0c184a28347 0xafc1b6c36d0499) (w 0x9ac09b8106899b 0x814007413784de 0x9ac133826c899f 0xbea187c30f04cf)))) (q (q (q (w 0x79418b42fb82e6 0x8f6045823c89a3 0x3a013c025004d 0x78c10b44d3806e) (w 0x16413644d58432 0x96c12e405984d6 0x6b410944d784fe 0x9fc12d805889b3)) (q (w 0xb5e12d82d689b7 0x6e106801b041d 0xc5a26ec28d05e1 0x80412344df8556) (w 0x138610083a0848f 0xabc18ec23f0639 0x139616f842489c7 0x3e2273c1e10171))) (q (q (w 0xacc13844e98256 0xbcc0bc830689d7 0x8c410741798542 0x13b60e08188860f) (w 0x692277c245042d 0xca417844f18276 0x13d6172844889e7 0xbc413f82e90885)) (q (w 0x109417284490652 0x13de13f82f08893 0x85a27cc27f0885 0x86227dc2150056) (w 0x9aa0e1c08f0386 0x77410d44fd83d2 0x74e012802903a6 0x9bc01484fd0435))))) (q (q (q (q (w 0xbac21244fd838e 0x9540ee825889ff 0x966037849084ab 0x6a404e44918402) (w 0x6fe0df81d08353 0x1362280c2dd087d 0x80c107407380e6 0x6b40fa84c28a07)) (q (w 0x4bc1514505806e 0x142610183a08a0f 0x1292285c1ad0399 0x95a252c1c10402) (w 0xbc422340db81b6 0xba4212450d89ca 0x143427cc4f90a1f 0x144609682a28a1b))) (q (q (w 0x11262728449088d 0x4da289c173028d 0x122a0e9c49f03a6 0x6f40e94205840a) (w 0x13d20e9c25b050e 0x127e212850d0642 0xb5c02f839706ad 0xc54189821709f6)) (q (w 0xcfc177825b09b6 0x127c287844302c2 0xadc22484410402 0x17e27f843f0a1a) (w 0xe1a189c32709e9 0xc4c212431580de 0x13e4178805f088a 0x7dc145850a80bf)))) (q (q (q (w 0x7740e74313836e 0xd5e047821b006e 0x111a1cbc07103cd 0x74202fc05f09ca) (w 0x10fe0ea842583b6 0x972220c0910965 0x110e169826109d2 0x1352222c0690a11)) (q (w 0x127e04884498402 0x56c223850100be 0xc8c182405f80be 0x4a407c44b38456) (w 0x13a60c9815289cb 0x86c10b81c7099d 0x13d600e80f8899f 0xd720b6c16d0145))) (q (q (w 0x5b405a435d824a 0x5b606f8512816b 0xf6a27cc15b07b5 0xf4a27fc15b05ca) (w 0x50409e83a9007a 0x5cc24b816c807b 0x4341b3816c8753 0x57c0b183d707a6)) (q (w 0xc401e80df01c2 0xc9c1f8816107be 0x13fc1fd832107ee 0x57c1d483d68063) (w 0x5841ef809d017a 0x4f40b183d2807b 0xfc41fb8031007a 0x13fc1fd83270642))))))) (q (q (q (q (q (q (w 0xc6031816107be 0xf9a01ec15f07ad 0x22404583db05d6 0xc8417283fa817b) (w 0xdc4249816d07ee 0x56c1ed818102a2 0x1dc05e83c501c2 0xc401e816107be)) (q (w 0xf604884c88063 0x9e403bc13d07c9 0x1de03b83d2817b 0xf6a070c2010479) (w 0xfcc0aa810d85be 0x5b41eb427982be 0xdc6249836784f2 0xc3a1d4c16107bd))) (q (q (w 0x7a418d43c58556 0xd76092835d0637 0x3741848305025a 0xbac27c40dd8456) (w 0xf12182c2dd07e6 0xa241784285850a 0xbf411283148613 0xd2c1b483a30766)) (q (w 0xfdc1f5817302da 0xf9c06f8331066e 0xc2413c83d7060a 0xf7c19c82f082db) (w 0x51a0b6c28902da 0x5c41f2834506d6 0xf4c0b083df027a 0x37c12c83b3051e)))) (q (q (q (w 0x5b41f8827907ae 0x9cc18283e70402 0xd6414780768613 0x9cc0b683f106e2) (w 0x1de1d4830907ee 0xfdc0b882590765 0xf5c06f83670296 0xc141f3820104f2)) (q (w 0xf8c0e983ec8297 0xd141f2827b04ea 0xf4c09e814b06d6 0x58c0ad83df0062) (w 0xf9c03b82f102c2 0xc60b683f1060a 0x1de0d8803b03a1 0x86a0a5c0850409))) (q (q (w 0x52c1a8808f03d2 0x96c0de826b00ee 0xfca03bc30507ce 0xfb20a5c03105b6) (w 0xc41f9807705b6 0xc411183f280ef 0xf6c06e83fa82db 0xc41f982df05b2)) (q (w 0xf8c06ec16d07d6 0x77c166407780ee 0xa041f1416d858e 0xfb203bc07701ba) (w 0x95a03bc0770296 0xfda06ec0d903fe 0x1bc1d0407780ee 0xf8c0d8c2010297))))) (q (q (q (q (w 0xfcc18283e70446 0x1c418341bd8062 0xda40de83b283a7 0x1dc13c83d701be) (w 0xfec048818c80ef 0xf9c16f82d907b6 0xfac01883f3060a 0xc141f3820100ee)) (q (w 0xf7c1b383f680ef 0x37e03b8323065e 0xc41f981590219 0xdac1a280bc821b) (w 0xcbc06f83f107be 0x1dc16c83fb065a 0xc41f9810d07a6 0x88c01e83e280ef))) (q (q (w 0x1dc1f5830507ce 0xb6c1f682df07b6 0x5e2018c03107e6 0xcb4128403d864a) (w 0x2f610084ee80ef 0x37e16e82e708d1 0x436047808506e5 0x2e405d80cd0145)) (q (w 0xb6416f84348177 0xb7416f842882f3 0x10c41758458831b 0x88c22541bd831a) (w 0xc405041ff843e 0x10e01880428143 0x2102c0310685 0xc41a440018062)))) (q (q (q (w 0x95e018834e84a3 0xd8a08ac0310229 0x127c21840318062 0x10b2163c45904f3) (w 0xb9416384db02b6 0xa9417182e105b2 0x8de11b81850622 0x61411b81a3074d)) (q (w 0x7c415e41858186 0xb6416d846a8347 0x4bc09680b2846f 0x18603080a2858f) (w 0x28e08b811d02f5 0x9b20bdc125063d 0xa6c01842cd84fa 0x97c27a825c8063))) (q (q (w 0x8ac100801a84bb 0x6000807e8537 0xe3a03fc1b304c5 0x4041284115822a) (w 0x1d4257410184ae 0xc1606584f084af 0x98a0a0c141057d 0xaac1bf42a18542)) (q (w 0x7ac18f430784fa 0x5427243098172 0x96c15582cc8623 0xc5609e82be859b) (w 0x2e208fc195023d 0x13e043804f016a 0x134205ac1eb0171 0xaa415e432f83c6)))))) (q (q (q (q (q (w 0x20404384948553 0xce604083808663 0xe521a1c2a304bd 0xa6401843498126) (w 0xd2e1a481a48063 0xdca19cc0870671 0x422040c0870102 0xa7c1644087822a)) (q (w 0xbac2164109855e 0x7ac1ce411585ce 0x61a0f5c2b503d2 0xc6c18c403d807a) (w 0x49c07c418785e6 0xa6014826e853f 0x10e05680450085 0x2ba022c18f023d))) (q (q (w 0x46c0cc40ad825e 0x22405a8472823f 0x22419c40b58326 0x13e004804e831f) (w 0xc20ccc2b303d5 0x65405d4031852a 0x6560bf83048177 0x2720f5c275021d)) (q (w 0xacc187426f8072 0x65a13ac25b04fe 0x28e051818702d2 0x84a0b4c33305e1) (w 0x13405c41978032 0x129a15ac2410173 0x44a164c25b0502 0xd4c03341138276)))) (q (q (q (w 0x61a033c05f040a 0xa141f74205807a 0x884226428581d2 0xcc0894305843e) (w 0xfc14881d48227 0x12c1b9430f835a 0xfc212830e8097 0x1c4221403f835a)) (q (w 0xfe148803e8633 0x113a03fc0f700fd 0x79a18dc463043a 0x80410a41e78402) (w 0xd3e17284208673 0x87420943518652 0x69c1a6837886a7 0x1084193841b027a))) (q (q (w 0x5d406482290996 0x10440b183ff0942 0x105a114c15f02c2 0x107c250822906a2) (w 0x4021a6c15f076a 0xae409840fd81fa 0x401080230222 0x3f40a882eb0062)) (q (w 0xbf411380a70286 0xdbc1be805f05f6 0xdec1ad848106ee 0x1940a380ef01da) (w 0x6841bc84930292 0xa5c17d4001827a 0x41de825b04be 0xbbc0a3846f01d6))))) (q (q (q (q (w 0xba41bc84810926 0x61cc813d0342 0x119419482e508f5 0x61a680010043) (w 0x9440eb822700cd 0xca41e1402380be 0xa6401140318776 0x1ec03c82fb05fa)) (q (w 0x51c07781490902 0x4f40d083790926 0x3f404f816680cf 0xc4033806502a2) (w 0x11bc07680ef05ca 0x401081470292 0xde41b784930902 0x17c09e81a106ee))) (q (q (w 0x11d2000c34d0732 0x86194833705ca 0x118419382e508cd 0x1032000c0010042) (w 0x101c194802185ca 0x114a000c1630002 0x6041e6824705d6 0xc6177800109e6)) (q (w 0xf4417580e108b9 0x832033c1810306 0x119a03cc2130632 0x40c1803100ce) (w 0x90427382528003 0x97408b811e8063 0x120412d82fb052e 0x6841708379085a)))) (q (q (q (w 0x100409e843502fe 0xc6068803080cf 0x1e401881b3031d 0x5428382648063) (w 0x25c0c780570366 0x3141d582b5009a 0xbf41d18093034e 0x3440188225049e)) (q (w 0x10bc09e83b70732 0xe02018c4010866 0x96c038806909fa 0x10a42168225070e) (w 0xf0417182e10946 0x19c01883c90182 0xca419b8435085e 0x41db84330856))) (q (q (w 0x56c177816302c2 0x61a6839902be 0x9b4135802d020d 0x1361a482ba8063) (w 0x117202bc3490629 0xb4166406785b2 0xcdc27b402d860e 0x25e0b8818480f7)) (q (w 0x68204fc27f04c1 0xb7420a40a782e6 0x3a4072827081c3 0x56c172838081cb) (w 0xff40058007001a 0xbe413f834281db 0x3a607480e30232 0x3a41fc827f0669)))))))) (q (q (q (q (q (q (q (w 0xe0417483ef050a 0x2c003800d02b6 0x61a074c3f501da 0x8841f440ed8642) (w 0x2c003836501fb 0x7040724101801a 0xce2072c3ef0202 0x3f407281e503d2)) (q (w 0x2c003800d06ca 0xfbc07182c8800f 0x1e07482db000e 0x68a005c1db0671) (w 0x8b4109400d8696 0x39614684aa81c7 0xb1c13181270969 0x2ae09180aa81d3))) (q (q (w 0x13a07ec007001d 0x13ea027c24101a2 0x1c410841018472 0x20c04683748233) (w 0x47e065817c8107 0x4c6091812b02d9 0x65a0a1c4bb08f1 0xa240984151803a)) (q (w 0x5b610e84b68263 0xf0a0bec21d08b9 0x5cc0b8847b061a 0x60407581468303) (w 0x51407c812b024e 0x7aa0c0c161087a 0xd140988475027a 0x11ac081818106d6)))) (q (q (q (w 0x10f420680eb09ee 0x4c60a280f902c2 0x27402a80690095 0x26c0cc404b819e) (w 0x26e0ad819880ab 0x47c1bc8493028d 0x26c06683c302e2 0x103402a804b0762)) (q (w 0x12e26d815b087a 0x3202ac1730875 0x1541c2813d04f6 0x12a006c0c30782) (w 0x114400683d10102 0x136c26b82a5035a 0x4a409882e908d6 0x3ac07c81230256))) (q (q (w 0x58421e840d028a 0x1142006c15b086a 0x1174177821d087e 0x12e03882110402) (w 0x1174025816d05e1 0x7403882110402 0x4c2006c00d0022 0x119c199822b02a2)) (q (w 0x56c21a4011801a 0x11d409e80a6803b 0xde4174846b00f6 0x51c1e884930782) (w 0x11740b98201047a 0x53c00882eb08f6 0x10f40068467003a 0x11e4075840d02c2))))) (q (q (q (q (w 0x340b18478801b 0xb7422e400d8286 0x43424582368023 0x6627080190402) (w 0x119c11c844102f1 0x64228401d8446 0x85200cc00d003a 0x4da00ec26b03d2)) (q (w 0x17405740298052 0x64008404b80b6 0x5ac059400d801a 0x3140d340118162) (w 0x96c04f401982ea 0x16e0d7811880ab 0xbc404c82c303a9 0xc4c22e821f08f2))) (q (q (w 0x6b4169821104ca 0x206006828b094e 0x5c41e1825908f5 0x43426a409982e6) (w 0x117410083970402 0x2060408451043a 0x99a04dc06f01c5 0x11fc07c409f84b6)) (q (w 0x2be19682ca814f 0x56c20c82e9081d 0xb8421040b189ee 0x4da066c0b10652) (w 0x96c0b184fd0382 0xc2071c27f02b6 0x97c0f282a3022e 0xa401584ab098e)))) (q (q (q (w 0x12a002c00504b6 0x29c12f85070a22 0xac002839300ba 0x58c19b8029012a) (w 0x35c13f815b04b6 0xccc0668419069a 0x12e409b40058162 0x1bc04e4027804e)) (q (w 0x56c12d8163004e 0x10641a680d704fe 0x140588333019a 0x23c0428392800b) (w 0x105c1468352804f 0xa620f8005066a 0x15a018c0ed083d 0x30c24681a5052e))) (q (q (w 0x105c1e380a303e2 0x140ad82470922 0x5fc01e8411027a 0x106c1ff84130062) (w 0xf64144828f051a 0x107c19082f104e6 0xc401484148063 0x79a014c4a1069e)) (q (w 0xf6013803180e2 0x16a025c0050839 0x77410d80270402 0x9a02bc1db01c2) (w 0x88c10d84170536 0x76c02b841301c2 0x6c4118402783ba 0x105420980270496)))))) (q (q (q (q (q (w 0x1082013c21f0446 0x1054100818905b2 0x76c0fa84130442 0x12c013c027082e) (w 0xb4c072404b882e 0xbe403783a1035a 0x92c11882b70052 0x107401482f90096)) (q (w 0x9e0258353004e 0x12e02581f706a5 0x9e02580270835 0x774013800b0829) (w 0x9e19282048017 0x862025c03b09a5 0x1c40094057838e 0xf601e84488027))) (q (q (w 0x19a02ec06f0931 0x3cc15040678712 0x4140e284ea812b 0x1a4038800e8147) (w 0x6609d8018814f 0x19a04fc27f013d 0xc1418d406785da 0x20e04880828163)) (q (w 0x72048c0d30569 0x2fc021401d8382 0x4409380b28087 0xb1c00840b38622) (w 0x5c00840bf8a0e 0x30e09282b0802f 0xb3c256813304d9 0x34e196849c819b)))) (q (q (q (w 0x1640dc81df0399 0x8ec27d40e5850e 0x3ce035850281db 0x38207cc2d304bd) (w 0x1e2070c41d007a 0x6b40ea800b02c6 0x14241c9400b851a 0x121c00580370076)) (q (w 0x1420b821d0826 0x104a005c03d082a 0xf420a821d09ba 0x1420b800b0452) (w 0x9ba002c0e10052 0xa04260400b80da 0xee0ae80048053 0x3f201ec1550009))) (q (q (w 0x8040c8829b00d2 0x15e047805680db 0x1ae03a806b01f9 0x1d616e82db08a9) (w 0x11fc12f812d0159 0x13dc13a833e80f3 0x10ac02c82ad02c2 0x97a02cc27f04b6)) (q (w 0x8b403780bf0166 0x108c000c00101ae 0x16412583370676 0x58c27b827f04b6) (w 0x1640a284a080b3 0x76100801c80b3 0x10ac12d81ad01c9 0x2b627b80590666))))) (q (q (q (q (w 0x10a4056821d084d 0x164199842b01c6 0x1340d3405989ee 0x162026c1f1027a) (w 0x57c002405982b6 0x2ce00682c8815b 0x11d2070c14506a9 0xa9414b82c1009a)) (q (w 0x9fc04f84f704be 0x1bc1e180c904b6 0x3407080050132 0x10f423380b308a2) (w 0x2660b1840c809b 0x5f2026c20b009a 0x1144233804d070e 0xd4007404d8166))) (q (q (w 0x2005c09d0016 0x96c13f84f702d2 0x1ec125843d0216 0x58404c815f009a) (w 0x240af80e68003 0x58c02c814f026e 0x46c0f282f705ae 0x27c12f83010546)) (q (w 0x81c006825b04fe 0x119a000c4f70002 0x154000807b0102 0x23c07e4001801a) (w 0x136159831c8013 0x9d400082e500b1 0x2600484ce8003 0x260048085099d)))) (q (q (q (w 0x10fa02ac22d01e5 0x11140d6828d0096 0xc2203dc3d500b3 0x6dc1ab40818492) (w 0x2140d9835e8133 0x84408084d5013f 0x3b401040b38402 0x8610080b3074a)) (q (w 0x1ee10e807b0805 0x101410081c30749 0xac04f407b80f6 0x9a410080bd0312) (w 0xb84204402b80f6 0xae015840d0002 0x1203dc14d0009 0x5140b2409f81ee))) (q (q (w 0x2f625e80048167 0x12064c4bf0009 0x1fc002407380e6 0x460a2801080ff) (w 0x5a070c145053d 0x2540024017828a 0x2560a280be800b 0xb4c03880e104c5)) (q (w 0x1152038c20d0426 0x56c214800105d2 0xa8a070c459017f 0x55c21b40e38606) (w 0x39e0d480b281cb 0x39c001818b0165 0x98c097801e8007 0x5ec001401f81ea))))))) (q (q (q (q (q (q (w 0x39e1978003863e 0x11e2076c2dd0809 0x39c03a846905c2 0x29c00782d3003e) (w 0xa040f281bb03c6 0x6b40e781d5051a 0x804222804b061e 0x1ea073c00705a2)) (q (w 0x39c04f807f01c6 0x29c00784d9003e 0x73c16982d50376 0x1c02581d50516) (w 0x37a03dc1ad088a 0x1ec02c81f70052 0x1fe10080e1000e 0x8040fb802900e9))) (q (q (w 0xaa2014c07f00f6 0xa44212407f8272 0x1114003804b035a 0x1c4185409f80f6) (w 0x37e174843080e3 0xba071c1a9073e 0x43c21880fb011a 0x47c1bd835b05d2)) (q (w 0x4fc071843908fa 0x3e168800f08e2 0xa9c119836d0579 0x2340018478811b) (w 0x31c09f800f003e 0x11c423483af077e 0x1d4070840b08c6 0xb4c13180eb0402)))) (q (q (q (w 0x1c41178209044a 0x4fc046400385a2 0x11a41d783bf018e 0x384205846308e2) (w 0x12a40068075001f 0x1c4112822f0006 0x80416982d104c6 0xc7c0ca832a8007)) (q (w 0x24c17084790952 0xebc09f82bf072a 0x102c231847108d2 0x774001829700ea) (w 0x72c0ef81e103f2 0x9cc146828b0502 0x6b401482f9084a 0x7b4025820105a2))) (q (q (w 0x1114003807b03ea 0x1f42474003813e 0x11421883cf0206 0xc7c0bd832b02fe) (w 0x3c06384790952 0xbe4002822f077e 0x11a423180e1044a 0x102c23883af027e)) (q (w 0xc5c0468478800b 0xec21c83410196 0x38411281ed000a 0xebc09f846908c6) (w 0xa0403a840b08e2 0x76c0ee81d104e6 0x1640fb81df03f2 0x7d404f800300e6))))) (q (q (q (q (w 0xb4c100804b00f6 0x11140d6800705a2 0x111428280fc8007 0x6fa002c00300b6) (w 0x26403a400d8502 0x111407e8037001a 0x7e0d6800300b6 0x11cc023811d0175)) (q (w 0x5c426284388053 0xd8403f804302de 0xe341c58297068e 0x11b411a824d099a) (w 0xba01dc0c7027e 0xec1e783310052 0xebc007847905e6 0x77411881df03c2))) (q (q (w 0x11a41df840b03f2 0x9cc146846308e2 0x17c0f681db03a2 0x8941d08063017a) (w 0x7c0708037001a 0x111407e80050132 0xc0a584b100b6 0xdc261803f035a)) (q (w 0x16c0d6844501fa 0x134c0ea40058006 0xc02d828b03ee 0x1400381ad088a) (w 0x1605480528007 0x1004006c2390881 0xc201400f8042 0x8600780ec803f)))) (q (q (q (w 0x7a014c32d09c5 0x7e01084070446 0x102c015800f080d 0xb9c202400f803e) (w 0x102c0008409001e 0xc8c12a400f803e 0xf4218401f8456 0xae0f981408043)) (q (w 0x10a2017c00303fd 0x33c05c4037807a 0x21404784948077 0x10e12580b0807f) (w 0x22022c003084d 0xa540434009800e 0x2e06a800a808f 0x3a025c283001d))) (q (q (w 0x3c4007405982b2 0x16e0858106801f 0x10202fc10b0525 0x42c05940418216) (w 0x16e09a805a80e3 0x80427682db08bd 0x804276407388a6 0xc182807280f7)) (q (w 0x56c174842a80e7 0x1cc231800108be 0x83c04a80f880e7 0x8e032802280fb) (w 0xe42032c1b30191 0x3e025825b001e 0x4e009803b0081 0xee03982d908cd)))))) (q (q (q (q (q (w 0x118c00082e108bd 0xee03984670076 0x332020c19d00e1 0x1ce15580af058a) (w 0x36a03fc1fb0211 0x1c013408783f6 0xb34016805a804f 0x16e0078008805b)) (q (w 0x13ec042803101f9 0xc61228201042e 0x3f2042c03f09a9 0x6c1c380690386) (w 0x37a00dc2250402 0x132a034c46902ae 0x1c092408d82e6 0x24e00380a6811f))) (q (q (w 0x2a04cc0070185 0x1c1cd400b800e 0x29e003835c813f 0x1122003c00700e5) (w 0x55c21840738116 0x9c23c408b85ca 0xfa013c4390116 0x9c100844903a6)) (q (w 0x11a41748278804f 0x2a602c84308117 0x1ce04b8073079d 0xefc039807b08f1) (w 0x9e0458463004e 0x1a2004c2390011 0x11a2034c439094a 0x232039c0a905d2)))) (q (q (q (w 0x1b41e784770182 0x6c1008057047a 0x8ec02d401b8862 0x164034801b08f2) (w 0x1041df802700e6 0x9a00dc02700d2 0xfa00dc01b001a 0x1bc10084d503ce)) (q (w 0xb94235401b8036 0x10b2013c2e90002 0x56c000843505c2 0x6e018801b004e) (w 0x98c07480150021 0x1ac07e80950366 0x46116825b0146 0xc00d804308b1))) (q (q (w 0xd401c80fc802b 0xd600d81bc804f 0xd201cc1fb01a5 0x184009403f80b2) (w 0x21a009c09d016e 0x1162020c32d047e 0x10e23c801b05c6 0x20404982f50025)) (q (w 0x2241218193009e 0x118c021803f01a2 0xbf2009c035002a 0x12cc23b81490046) (w 0x124077829703b2 0x144089802b00a6 0x9ec236803303e6 0xde42408493027a))))) (q (q (q (q (w 0xd8414e837b06b6 0x118c06083e106fa 0x8e0b8803f002a 0x3640fe823f04a5) (w 0x4c1e78023075e 0x10e4238844f077e 0x54231804302ae 0x89417e402b806a)) (q (w 0x36400f84770056 0xde42408023075e 0x4c1e780c107c2 0x113c01f83bf02e2) (w 0x10c0ab843908e2 0x4e01a801508c6 0x5c241812900f9 0x4400580b500be))) (q (q (w 0x95c02a809f047e 0x26c037801f090a 0x55c00980d7045a 0xfc00a84630086) (w 0x118c0208011806a 0x1dc2314013802a 0x7e0218011002a 0x3fc02380a102cd)) (q (w 0xbfc0e4811103de 0x6ac240838306b6 0xb3c055837906f6 0xc5c090807f033e) (w 0xa4157809902fe 0x111c01c83cf047e 0x4419682b708da 0x11640da8171006a)))) (q (q (q (w 0x4ec227803304ee 0x4c21c80c5007e 0x11dc11283bf0086 0x118c234801f0456) (w 0x372009c01b002a 0x4c1d7832d047e 0x44021801508c6 0x137c13e80068027)) (q (w 0x4c196823f03f6 0x10c00a84630022 0x1c116801e800f 0x1e001801508c6) (w 0x2fc000815b0229 0x23a000c0070036 0x1e01482af058a 0x10d2008c2230075))) (q (q (w 0xb2009c4290062 0x9f40fd804d000e 0xb640004007865a 0x260078008802b) (w 0x4007c031046d 0xbb402c81bc8037 0x2400d801f8002 0x112004c03b003e)) (q (w 0x7fc000401b8442 0xc12d804b003a 0x3c00f40098012 0x1c2004c0010012) (w 0x127c000800905da 0x40188178801f 0xbc007c00f02ae 0x634000401d8002))))))))) (q (q (q (q (w 0xbc01d401f801e 0x29a011c001001e 0x126c19184b3025a 0x7c011801508ba) (w 0x66a00ac00f08b6 0x45c08d81530482 0x7ec00b802504a6 0xdd4005805d00ee)) (q (w 0x83c02a808305aa 0x3c0ab80d70366 0xa6116809b00de 0x28c052805f00f1) (w 0x9419e811b09d2 0x2c02e8255002e 0x20c16a82d306ea 0x6cc014820f00aa))) (q (q (w 0x1bc04d822d0006 0xbe4004800105da 0x55c1dc80d7002a 0x2e007801f0046) (w 0x4033800700e9 0x7401d800f0012 0xbf2003c00f08ae 0x120414e8149000a)) (q (w 0xcc1bc837d0926 0x5dc00c80c503e6 0x2409e80150016 0x3c0338000800b) (w 0x2240c98090802f 0x80c01340198796 0x894041820f013a 0x52417e81b300c6)))) (q (q (q (w 0xa5c249848104c6 0xf74244837901d6 0x30400c4023834e 0x5c03a825b0046) (w 0x112c00283ad01b2 0xec003813d0006 0x3c0048001003a 0x540058177003e)) (q (w 0xb7400f800f01ca 0xe05680018002 0x38410080650109 0x1616f82eb0002) (w 0x1e000803d0089 0x4400682d90025 0x401b4007800e 0x401e4007800e))) (w 0x1e00280068013 0x2400380050035 0x1c0028020800f 0x30002))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2539998 : (runProg 5 (evenMask 217) (s2539998,get4 s2539998 0) p2539998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h76 h92 h103 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u106 Z2093 106) 121),Z4018,(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z539 76),(R u114 Z2676 114),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z944,Z3198,Z944,Z944⟩,⟨Z1559,Z3620,Z1559,Z1559⟩⟩,⟨⟨(R u1 Z90 1),(R u44 Z2231 44),Z4049,(R u1 Z90 1)⟩,⟨Z622,(R u114 Z2797 114),Z622,Z622⟩,⟨Z1076,Z3291,Z1076,Z1076⟩,⟨(R (R Z1628 u28 28) u64 64),Z3876,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z190,(R u103 Z2417 103),Z4085,Z190⟩,⟨Z780,Z2887,Z780,Z780⟩,⟨Z1202,Z3316,Z1202,Z1202⟩,⟨(R u103 Z1808 103),Z3959,(R u103 Z1808 103),(R u103 Z1808 103)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u114 Z2591 114) u122 122),Z4137,(R u65 Z450 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u59 (R u57 Z3010 57) 59),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z3521,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z3991,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u106 Z2150 106),Z4027,(R u65 Z25 65)⟩,⟨(R u76 Z544 76),(R u114 Z2684 114),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z984,(R Z3207 u122 122),Z984,Z984⟩,⟨Z1588,Z3756,Z1588,Z1588⟩⟩,⟨⟨(R u65 Z128 65),Z2345,Z4055,(R u65 Z128 65)⟩,⟨Z689,Z2813,Z689,Z689⟩,⟨(R u85 Z1108 85),Z3296,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u92 Z1651 92),Z3898,(R u92 Z1651 92),(R u92 Z1651 92)⟩⟩,⟨⟨Z305,(R u103 Z2428 103),Z4101,Z305⟩,⟨Z793,Z2909,Z793,Z793⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3321,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1841,Z3965,Z1841,Z1841⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z2636,Z4151,(R u106 (R u76 Z489 76) 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u59 (R u57 Z3014 57) 59),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1475 85),Z3566,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z3998,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u106 Z2167 106) u108 108) u122 122),Z4035,(R u65 Z64 65)⟩,⟨(R u76 Z548 76),(R u114 Z2689 114),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1014 u28 28),(R (R Z3235 u61 61) u64 64),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1597,Z3829,Z1597,Z1597⟩⟩,⟨⟨Z141,(R (R Z2379 u102 102) u109 109),Z4062,Z141⟩,⟨Z719,Z2841,Z719,Z719⟩,⟨Z1154,Z3301,Z1154,Z1154⟩,⟨(R u114 Z1754 114),Z3917,(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩,⟨⟨Z378,(R Z2482 u108 108),Z4113,Z378⟩,⟨(R u76 Z810 76),(R u121 Z2940 121),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R (R Z1362 u25 25) u28 28),Z3395,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R Z1868 u108 108),Z3980,(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z2646 u123 123),Z4162,(R u106 (R u76 Z500 76) 106)⟩,⟨(R u114 Z925 114),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1512,Z3574,Z1512,Z1512⟩,⟨Z2028,Z4009,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2220 u108 108) u123 123),Z4043,(R u65 Z69 65)⟩,⟨(R u92 (R u76 Z605 76) 92),Z2767,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u85 Z1061 85),(R Z3259 u123 123),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1601,Z3866,Z1601,Z1601⟩⟩,⟨⟨(R u76 Z178 76),(R u103 Z2413 103),Z4076,(R u76 Z178 76)⟩,⟨Z775,Z2860,Z775,Z775⟩,⟨Z1189,Z3308,Z1189,Z1189⟩,⟨(R u103 Z1797 103),Z3951,(R u103 Z1797 103),(R u103 Z1797 103)⟩⟩,⟨⟨Z404,(R Z2487 u108 108),Z4130,Z404⟩,⟨(R u76 Z821 76),(R u59 (R u57 Z3000 57) 59),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z3509,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R u37 Z1915 37),Z3984,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨Z524,Z2665,Z4166,Z524⟩,⟨Z930,Z3158,Z930,Z930⟩,⟨Z1541,Z3615,Z1541,Z1541⟩,⟨(R u103 Z2044 103),Z4014,(R u103 Z2044 103),(R u103 Z2044 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u106 Z2100 106) 121),Z4022,(R u65 Z19 65)⟩,⟨(R u76 Z541 76),(R u114 Z2677 114),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z945,Z3204,Z945,Z945⟩,⟨Z1560,Z3654,Z1560,Z1560⟩⟩,⟨⟨(R u1 Z99 1),(R u44 Z2240 44),Z4050,(R u1 Z99 1)⟩,⟨(R (R Z669 u69 69) u109 109),(R (R Z2803 u102 102) u117 117),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u85 Z1103 85),Z3293,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3879,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z261,Z2418,Z4089,Z261⟩,⟨Z787,Z2899,Z787,Z787⟩,⟨Z1282,Z3317,Z1282,Z1282⟩,⟨(R u103 Z1809 103),Z3960,(R u103 Z1809 103),(R u103 Z1809 103)⟩⟩,⟨⟨Z459,(R (R u114 Z2592 114) u122 122),Z4138,Z459⟩,⟨(R u85 (R u65 Z862 65) 85),(R u59 (R u57 Z3011 57) 59),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z3524,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z3993,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u106 Z2152 106),Z4031,(R u65 Z26 65)⟩,⟨(R u76 Z545 76),(R u114 Z2685 114),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z989,(R Z3209 u122 122),Z989,Z989⟩,⟨Z1589,Z3761,Z1589,Z1589⟩⟩,⟨⟨(R u65 Z129 65),(R u106 Z2367 106),Z4056,(R u65 Z129 65)⟩,⟨Z694,Z2837,Z694,Z694⟩,⟨(R u85 Z1109 85),Z3297,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1712,Z3902,Z1712,Z1712⟩⟩,⟨⟨Z331,Z2435,Z4104,Z331⟩,⟨Z797,Z2910,Z797,Z797⟩,⟨(R (R Z1314 u28 28) u58 58),Z3322,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1850,Z3971,Z1850,Z1850⟩⟩,⟨⟨(R u106 Z492 106),(R Z2641 u123 123),Z4153,(R u106 Z492 106)⟩,⟨Z883,(R u59 (R u57 Z3015 57) 59),Z883,Z883⟩,⟨(R u85 Z1481 85),Z3568,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z3999,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u106 Z2169 106) u108 108) u122 122),Z4038,(R u65 Z65 65)⟩,⟨Z564,Z2698,Z564,Z564⟩,⟨(R Z1015 u28 28),Z3239,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1598,Z3830,Z1598,Z1598⟩⟩,⟨⟨Z160,Z2388,Z4063,Z160⟩,⟨Z723,(R u103 Z2849 103),Z723,Z723⟩,⟨(R u85 Z1156 85),Z3302,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u114 (R u106 Z1758 106) 114),Z3941,(R u114 (R u106 Z1758 106) 114),(R u114 (R u106 Z1758 106) 114)⟩⟩,⟨⟨Z379,(R Z2483 u108 108),Z4124,Z379⟩,⟨Z812,(R u121 Z2942 121),Z812,Z812⟩,⟨(R Z1393 u123 123),Z3412,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z1869 u108 108),Z3981,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z2647,Z4163,(R u106 (R u76 Z501 76) 106)⟩,⟨(R u114 Z927 114),(R u121 Z3132 121),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1513,Z3589,Z1513,Z1513⟩,⟨Z2030,Z4011,Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2221 u108 108) u123 123),Z4046,(R u65 Z70 65)⟩,⟨(R u92 (R u76 Z608 76) 92),Z2768,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u85 Z1062 85),(R Z3260 u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1603,Z3868,Z1603,Z1603⟩⟩,⟨⟨(R u76 Z182 76),Z2414,Z4077,(R u76 Z182 76)⟩,⟨Z776,(R Z2883 u64 64),Z776,Z776⟩,⟨Z1199,Z3309,Z1199,Z1199⟩,⟨(R u103 Z1798 103),Z3952,(R u103 Z1798 103),(R u103 Z1798 103)⟩⟩,⟨⟨(R u65 Z434 65),(R u121 (R u114 Z2516 114) 121),Z4131,(R u65 Z434 65)⟩,⟨(R u76 Z822 76),(R u59 (R u57 Z3001 57) 59),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z3510,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z3985,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩⟩,⟨⟨Z529,Z2666,Z4167,Z529⟩,⟨Z936,(R (R (R Z3180 u58 58) u61 61) u64 64),Z936,Z936⟩,⟨Z1547,Z3616,Z1547,Z1547⟩,⟨(R u103 Z2045 103),Z4015,(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2106 121),Z4024,(R u65 Z21 65)⟩,⟨(R u76 Z542 76),Z2678,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z982,(R Z3205 u122 122),Z982,Z982⟩,⟨Z1563,Z3665,Z1563,Z1563⟩⟩,⟨⟨(R u65 Z117 65),Z2329,Z4051,(R u65 Z117 65)⟩,⟨(R (R Z670 u69 69) u109 109),Z2806,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u85 Z1106 85),Z3294,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3881,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z262,(R u103 Z2425 103),Z4095,Z262⟩,⟨Z791,Z2906,Z791,Z791⟩,⟨Z1288,Z3318,Z1288,Z1288⟩,⟨(R u103 Z1810 103),Z3961,(R u103 Z1810 103),(R u103 Z1810 103)⟩⟩,⟨⟨Z465,(R (R u114 Z2593 114) u122 122),Z4139,Z465⟩,⟨(R u85 (R u65 Z868 65) 85),(R u59 (R u57 Z3012 57) 59),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u92 Z1442 92),Z3540,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z3994,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u106 Z2164 106) u108 108) u122 122),Z4033,(R u65 Z31 65)⟩,⟨(R u76 Z546 76),(R u114 Z2687 114),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1010 u28 28),(R Z3210 u122 122),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1592,Z3764,Z1592,Z1592⟩⟩,⟨⟨(R u65 Z130 65),(R u106 Z2368 106),Z4058,(R u65 Z130 65)⟩,⟨Z697,(R u103 Z2838 103),Z697,Z697⟩,⟨(R u85 Z1111 85),Z3298,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z3908,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩⟩,⟨⟨(R u103 Z335 103),(R Z2459 u64 64),Z4105,(R u103 Z335 103)⟩,⟨(R u76 Z804 76),Z2911,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨(R Z1339 u122 122),Z3331,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z1865 u108 108),Z3972,(R Z1865 u108 108),(R Z1865 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z2642 u123 123),Z4156,(R u76 Z496 76)⟩,⟨Z894,Z3052,Z894,Z894⟩,⟨(R u85 Z1487 85),Z3570,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2011,Z4003,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2217 u108 108) u123 123),Z4040,(R u65 Z67 65)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 (R u21 Z2710 21) 37),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3245,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1599,Z3832,Z1599,Z1599⟩⟩,⟨⟨(R u76 Z172 76),Z2389,Z4064,(R u76 Z172 76)⟩,⟨Z772,(R u103 Z2851 103),Z772,Z772⟩,⟨(R u85 Z1166 85),Z3303,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1773,Z3944,Z1773,Z1773⟩⟩,⟨⟨Z400,(R Z2484 u108 108),Z4126,Z400⟩,⟨(R u76 Z814 76),(R u121 Z2944 121),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z3424,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R Z1870 u108 108),Z3982,(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),Z2654,Z4164,(R u106 Z503 106)⟩,⟨(R u114 Z928 114),(R u121 Z3144 121),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1516,Z3591,Z1516,Z1516⟩,⟨(R u103 Z2042 103),Z4012,(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u44 Z2228 44),Z4047,(R u65 Z71 65)⟩,⟨(R (R u76 Z613 76) u108 108),(R Z2776 u50 50),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u85 Z1066 85),(R Z3262 u123 123),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1606,Z3874,Z1606,Z1606⟩⟩,⟨⟨(R u76 Z184 76),Z2415,Z4078,(R u76 Z184 76)⟩,⟨Z777,(R Z2884 u64 64),Z777,Z777⟩,⟨Z1200,Z3312,Z1200,Z1200⟩,⟨Z1799,Z3954,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z443 65),(R (R u114 Z2588 114) u122 122),Z4132,(R u65 Z443 65)⟩,⟨Z830,(R u59 (R u57 Z3002 57) 59),Z830,Z830⟩,⟨(R u92 (R u76 Z1432 76) 92),Z3512,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z3986,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩⟩,⟨⟨Z531,(R u114 Z2674 114),Z531,Z531⟩,⟨Z941,(R (R (R Z3181 u58 58) u61 61) u64 64),Z941,Z941⟩,⟨Z1548,Z3617,Z1548,Z1548⟩,⟨(R u103 Z2046 103),Z4016,(R u103 Z2046 103),(R u103 Z2046 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u106 Z2148 106),Z4025,(R u65 Z22 65)⟩,⟨(R u76 Z543 76),Z2681,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z983,(R Z3206 u122 122),Z983,Z983⟩,⟨Z1583,Z3668,Z1583,Z1583⟩⟩,⟨⟨(R u65 Z118 65),Z2339,Z4053,(R u65 Z118 65)⟩,⟨Z678,Z2811,Z678,Z678⟩,⟨(R u85 Z1107 85),Z3295,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3886,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z2427,Z4097,(R (R Z296 u69 69) u102 102)⟩,⟨Z792,Z2907,Z792,Z792⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3319,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1811,Z3964,Z1811,Z1811⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z2630,Z4140,(R (R Z481 u12 12) u42 42)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u59 (R u57 Z3013 57) 59),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1470 u25 25) u61 61),Z3564,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z3997,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u106 Z2166 106) u108 108) u122 122),Z4034,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u76 Z547 76),(R u114 Z2688 114),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1011 u28 28),Z3211,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1595,Z3810,Z1595,Z1595⟩⟩,⟨⟨Z139,(R u106 Z2374 106),Z4061,Z139⟩,⟨Z718,(R u103 Z2840 103),Z718,Z718⟩,⟨(R u85 Z1112 85),Z3300,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u106 Z1753 106),Z3915,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨(R u103 Z344 103),Z2475,Z4111,(R u103 Z344 103)⟩,⟨(R u76 Z808 76),(R u121 Z2939 121),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1341,Z3339,Z1341,Z1341⟩,⟨(R Z1866 u108 108),Z3978,(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z2644 u123 123),Z4158,(R u106 (R u76 Z498 76) 106)⟩,⟨Z897,(R u92 Z3096 92),Z897,Z897⟩,⟨Z1500,Z3572,Z1500,Z1500⟩,⟨Z2024,Z4004,Z2024,Z2024⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2219 u108 108) u123 123),Z4041,(R u65 Z68 65)⟩,⟨(R u92 (R u76 Z599 76) 92),Z2753,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u85 Z1060 85),(R Z3258 u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1600,Z3861,Z1600,Z1600⟩⟩,⟨⟨(R u76 Z176 76),Z2392,Z4069,(R u76 Z176 76)⟩,⟨Z773,Z2859,Z773,Z773⟩,⟨(R u85 Z1168 85),Z3307,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u103 Z1796 103),Z3945,(R u103 Z1796 103),(R u103 Z1796 103)⟩⟩,⟨⟨Z401,(R Z2486 u108 108),Z4129,Z401⟩,⟨(R u76 Z816 76),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z3458,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u39 39),Z3983,(R (R u37 (R Z1888 u5 5) 37) u39 39),(R (R u37 (R Z1888 u5 5) 37) u39 39)⟩⟩,⟨⟨Z512,Z2657,Z4165,Z512⟩,⟨(R u114 Z929 114),(R (R Z3155 u109 109) u117 117),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1519,Z3614,Z1519,Z1519⟩,⟨(R u103 Z2043 103),Z4013,(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩⟩,⟨⟨⟨Z87,(R u44 Z2229 44),Z4048,Z87⟩,⟨Z621,(R u114 Z2792 114),Z621,Z621⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R Z3263 u123 123),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R Z1627 u28 28),Z3875,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨(R u76 Z187 76),(R u103 Z2416 103),Z4083,(R u76 Z187 76)⟩,⟨Z779,(R Z2885 u64 64),Z779,Z779⟩,⟨Z1201,Z3314,Z1201,Z1201⟩,⟨Z1801,Z3958,Z1801,Z1801⟩⟩,⟨⟨(R u65 Z446 65),(R (R u114 Z2589 114) u122 122),Z4134,(R u65 Z446 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u59 (R u57 Z3003 57) 59),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z3517,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z3987,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩⟩,⟨⟨(R Z534 u12 12),(R u114 Z2675 114),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z943,(R (R Z3183 u58 58) u61 61),Z943,Z943⟩,⟨Z1553,Z3619,Z1553,Z1553⟩,⟨Z2057,Z4017,Z2057,Z2057⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2539998 ok2539998)
