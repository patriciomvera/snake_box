import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (lf 155653) (lf 91882494649641645491191824) (lf 69825364451359) (lf 3342685)) (node (lf 7674638256168252850316) (lf 1564735) (lf 7584161895) (lf 126453501706256)) (node (lf 122606218076311) (lf 13758931077) (lf 9445818464107209818288) (lf 1335363)) (node (lf 57727649128485) (lf 1712209) (lf 3211559) (lf 12885917760))) (node (node (lf 4630585349) (lf 3691421747) (lf 122610245099679) (lf 3408231)) (node (lf 10182728842672787832836) (lf 96114251522628260181950494) (lf 1007723) (lf 876568)) (node (lf 53330676293649) (lf 14027382921) (lf 68726792364093) (lf 1335420)) (node (lf 10994736881380318609442) (lf 16174948497) (lf 3326257) (lf 1597564))) (node (node (lf 2617434119) (lf 105015642742935) (lf 1153045214564942032) (lf 3391859)) (node (lf 118209782145159) (lf 9371806279240076607646) (lf 62129856897071) (lf 10469802012)) (node (lf 1368227) (lf 1794255) (lf 140203706269886) (lf 548916)) (node (lf 12685025453) (lf 122060220711062) (lf 3350935) (lf 15033401440))) (node (node (lf 9731907717) (lf 35738222026805) (lf 13208364209916567371846) (lf 3441021)) (node (lf 981871590655615122) (lf 7121298999747529801888) (lf 62129856946225) (lf 123155906297886)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 3514795) (lf 12214632502)) (node (lf 12819226791) (lf 68725987057693) (lf 3195211) (lf 1925244)))) (node (node (node (lf 1106053) (lf 106114751783057) (lf 105784551419033653416149022) (lf 3342687)) (node (lf 1543675923) (lf 69823350956087) (lf 7047258153) (lf 286744)) (node (lf 53328528793629) (lf 12027664488512300269574) (lf 1007699) (lf 15033172003)) (node (lf 10920940892388331913224) (lf 12396716473473078771788) (lf 3424553) (lf 15033172035))) (node (node (lf 10000343173) (lf 33538661834773) (lf 140202699579551) (lf 3178857)) (node (lf 1237015) (lf 106115691372703) (lf 68727060930661) (lf 17046683672)) (node (lf 106113677893777) (lf 114362498449544) (lf 14020088513050138345532) (lf 11274838056)) (node (lf 1433763) (lf 6107586579) (lf 3473717) (lf 14362116182))) (node (node (lf 10134560903) (lf 101167352037526) (lf 1153045214430625952) (lf 3375481)) (node (lf 963870386419851398) (lf 1441187619047702560) (lf 69826438291503) (lf 131951865233436)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 141303419248833) (lf 819252)) (node (lf 3288719399) (lf 1794139) (lf 3473729) (lf 1925220))) (node (node (lf 42333143965709) (lf 35738221977645) (lf 128108608413863) (lf 3383707)) (node (lf 51131384602653) (lf 9445602264933327044768) (lf 13577312605488510992432) (lf 15771877406)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 3457297) (lf 131953610063926)) (node (lf 16040452239) (lf 123709890977949) (lf 3342667) (lf 139654083887216)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 123710025195679) (lf 3195235)) (node (lf 10403111059) (lf 34638576148511) (lf 132506789404841) (lf 12214255640)) (node (lf 53328528793617) (lf 14430036103) (lf 1666398938913718322) (lf 15435874339)) (node (lf 101716705222793) (lf 14027448465) (lf 3195179) (lf 15435874371))) (node (node (lf 11074117765) (lf 1387137825643986964) (lf 6510338141) (lf 3342701)) (node (lf 47832447000599) (lf 105015911309471) (lf 68726792429613) (lf 92369446043676)) (node (lf 864779649745649808) (lf 647245) (lf 1720444884832075870) (lf 11275108392)) (node (lf 1053944579064430754) (lf 14765555860) (lf 3408183) (lf 131955757547606))) (node (node (lf 13355901063) (lf 12886417576) (lf 59930430971941) (lf 3473785)) (node (lf 10330320810210796666888) (lf 106115691389105) (lf 132507192058063) (lf 10940039198)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 3162371) (lf 16107044916)) (node (lf 3154436111) (lf 104576584825608357357961242) (lf 3227973) (lf 15435915366))) (node (node (lf 112710479126669) (lf 68723839311901) (lf 1071984270166769830) (lf 3539327)) (node (lf 8117288054694580748428) (lf 581699) (lf 141303419363537) (lf 11275624488)) (node (lf 127005875314855) (lf 7449862223) (lf 3490073) (lf 13087801408)) (node (lf 62125695688721) (lf 123709890863261) (lf 3227987) (lf 62125695688721)))) (node (node (node (lf 1597587) (lf 132504104607913) (lf 140202833862863) (lf 3424613)) (node (lf 29139004465171) (lf 69823216672799) (lf 1925227) (lf 14362001432)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 8389615675) (lf 1925283)) (node (lf 8560118005452542083208) (lf 14027432081) (lf 3326251) (lf 1925315))) (node (node (lf 13221798021) (lf 1396149973036711958) (lf 12986944728738600452128) (lf 3375473)) (node (lf 118209782145171) (lf 140200551833775) (lf 130307833036972) (lf 10469531676)) (node (lf 319523) (lf 1679555) (lf 140754603065566) (lf 11275305000)) (node (lf 7315267629) (lf 14899929286) (lf 3522871) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 12819341499) (lf 13134550210374361710628) (lf 3219847)) (node (lf 87421711769747) (lf 106115557171361) (lf 9372026984762365821102) (lf 105563719991326)) (node (lf 30239724216359) (lf 14027432133) (lf 3293443) (lf 12214362166)) (node (lf 7449468943) (lf 1810525) (lf 3227975) (lf 139653412798566))) (node (node (lf 82209907429028706310520840) (lf 106115557187741) (lf 1908841) (lf 9664102416)) (node (lf 86441664234464075638292494) (lf 1630403) (lf 132506789224625) (lf 12215148598)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 3522847) (lf 126456722931776)) (node (lf 35737416572945) (lf 69825498701903) (lf 3440987) (lf 35737416572945))))) (node (node (node (node (lf 155655) (lf 106114751783081) (lf 69825364418639) (lf 3211615)) (node (lf 7674638256168252850312) (lf 35738356244511) (lf 7047274537) (lf 15771762704)) (node (lf 1318945) (lf 1613957) (lf 9445818464106941382832) (lf 1597603)) (node (lf 10920940892388331929636) (lf 62128917192783) (lf 3227943) (lf 139650862661696))) (node (node (lf 2483200005) (lf 3959857203) (lf 140202699612319) (lf 3424615)) (node (lf 10537312403) (lf 106115691405495) (lf 1941739) (lf 1925144)) (node (lf 106113677910173) (lf 15637995657) (lf 1711436586065690716) (lf 17046683683)) (node (lf 1433773) (lf 132506252353681) (lf 3375413) (lf 17046683715))) (node (node (lf 4764917767) (lf 855785096552431766) (lf 1013431976714698912) (lf 3506547)) (node (lf 819742003734659206) (lf 1581121) (lf 69826572574799) (lf 126454307012636)) (node (lf 1351717) (lf 1925327) (lf 141304358904033) (lf 1597492)) (node (lf 15906250925) (lf 794711) (lf 3375425) (lf 139653010145376))) (node (node (lf 11342520453) (lf 68723839311931) (lf 13208364209916567371814) (lf 3506557)) (node (lf 1286173) (lf 9445602264933595545776) (lf 62129856913457) (lf 10604019742)) (node (lf 56628540203047) (lf 1695823) (lf 3547567) (lf 126456051843126)) (node (lf 11745419407) (lf 68725718491165) (lf 3244363) (lf 17046683755)))) (node (node (node (lf 1204357) (lf 132504104607919) (lf 105785658228184424664121374) (lf 3408225)) (node (lf 5570207763) (lf 35738356146207) (lf 7584161833) (lf 1335320)) (node (lf 18144022437905) (lf 14430101703) (lf 1007667) (lf 15033720928)) (node (lf 97318121824393) (lf 12396644407632502292496) (lf 3457321) (lf 15033983072))) (node (node (lf 11074084997) (lf 33538661720085) (lf 9371954918371161129118) (lf 3211625)) (node (lf 30238247673875) (lf 140200686117047) (lf 68727060930637) (lf 86871887822876)) (node (lf 123705863938193) (lf 127556637982856) (lf 1711436585126035516) (lf 13087604776)) (node (lf 1532079) (lf 12470404365078690807826) (lf 3506485) (lf 126458199326806))) (node (node (lf 11208302727) (lf 104465886920854) (lf 6913040483) (lf 3408249)) (node (lf 1677910037) (lf 1441187619047604256) (lf 69826438094895) (lf 10469998620)) (node (lf 55528088969221) (lf 1679437) (lf 141304291786944) (lf 15435874356)) (node (lf 4228259887) (lf 6376104027) (lf 3522881) (lf 16107044964))) (node (node (lf 9887797121271134789636) (lf 35738221977629) (lf 131407143297191) (lf 3408255)) (node (lf 51129237020685) (lf 9445602263833815416992) (lf 13577312604388730732592) (lf 131951999451166)) (node (lf 88859811120685952352403462) (lf 6375989319) (lf 3522833) (lf 12214829110)) (node (lf 1450033) (lf 14832853149) (lf 3490125) (lf 17046683772)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 123710025162959) (lf 3342691)) (node (lf 84672462880915) (lf 69823216705591) (lf 15638257833) (lf 12885426200)) (node (lf 53330676293663) (lf 15503777927) (lf 3080296) (lf 15436374118)) (node (lf 6789194545579406164104) (lf 132506252353743) (lf 3244331) (lf 15436636262))) (node (node (lf 13221601413) (lf 1387141674136010772) (lf 53332690051105) (lf 3211631)) (node (lf 47832447049751) (lf 140200551866551) (lf 110016382146554406048989228) (lf 10469408796)) (node (lf 1008894837821505680) (lf 745551) (lf 1720444884832075838) (lf 126455112319016)) (node (lf 1417261) (lf 1761367) (lf 3424567) (lf 14362312790))) (node (node (lf 13356032135) (lf 4228358203) (lf 59930162274341) (lf 3506553)) (node (lf 1269787) (lf 106115691389089) (lf 140203907735759) (lf 92369580261406)) (node (lf 95119098552453) (lf 7315497029) (lf 3187075) (lf 1015860)) (node (lf 7449468967) (lf 14967087323) (lf 3293509) (lf 15772467302))) (node (node (lf 17043571204103) (lf 68723570810925) (lf 127558852591782) (lf 9663873040)) (node (lf 8117414157133615939732) (lf 680003) (lf 141303419363505) (lf 426019)) (node (lf 127004935774343) (lf 14027448519) (lf 3522841) (lf 117660629778496)) (node (lf 26941055115281) (lf 14832738461) (lf 3277139) (lf 26941055115281)))) (node (node (node (lf 873787397950718084) (lf 132503030800529) (lf 123710025097375) (lf 3457381)) (node (lf 29139004497941) (lf 69823216607263) (lf 893035) (lf 15033171992)) (node (lf 53330676293661) (lf 15637995717) (lf 8523833435) (lf 16107044899)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 3457327) (lf 16107044931))) (node (node (lf 1105927) (lf 1396146124410372118) (lf 123710025212113) (lf 3457393)) (node (lf 100615985488007) (lf 140200551833759) (lf 1957999) (lf 13087506460)) (node (lf 417827) (lf 1794253) (lf 140754603065534) (lf 139649252048936)) (node (lf 4094009381) (lf 122060220711062) (lf 3522875) (lf 15033262176))) (node (node (lf 22541666230281) (lf 12685107355) (lf 13134568224772871192612) (lf 3375485)) (node (lf 120407194837147) (lf 106115557105825) (lf 9372022478413690945710) (lf 10603749406)) (node (lf 56628003282983) (lf 14832771277) (lf 3326211) (lf 13087719478)) (node (lf 91277957943850287122137102) (lf 68725987057755) (lf 3293511) (lf 16107044971))) (node (node (lf 82209907429036952849072140) (lf 106115557073053) (lf 62129454243941) (lf 13087408144)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 9445818464107210014928) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 3227941) (lf 12885778496)) (node (lf 62126769446929) (lf 53332689936415) (lf 3178845) (lf 62126769446929))))) (node (node (node (node (lf 286739) (lf 97318524493969) (lf 69825364418591) (lf 3244383)) (node (lf 7674638256168252833928) (lf 69823350956091) (lf 7584161893) (lf 10469212184)) (node (lf 18144022470681) (lf 13758931077) (lf 9445818463007429755056) (lf 14362001443)) (node (lf 10920940888539839889416) (lf 62127843434513) (lf 3375401) (lf 14362001475))) (node (node (lf 4630683653) (lf 3557187603) (lf 140202699579599) (lf 3457383)) (node (lf 10537312389) (lf 140200686117051) (lf 1958123) (lf 16107044888)) (node (lf 123705863954589) (lf 14027366537) (lf 1711436586065690684) (lf 17046986878)) (node (lf 1532077) (lf 6107619411) (lf 3391797) (lf 17047249022))) (node (node (lf 4765048839) (lf 104465954168998) (lf 1153045214564941984) (lf 3539315)) (node (lf 963857191810515078) (lf 35738356260913) (lf 69826572574767) (lf 10469859356)) (node (lf 29140078370853) (lf 1794243) (lf 141304358904001) (lf 14362001460)) (node (lf 15906218149) (lf 712729) (lf 3408193) (lf 15435874404))) (node (node (lf 11342585993) (lf 68723570860085) (lf 13208337187768711561254) (lf 3539325)) (node (lf 18143888236565) (lf 9445602264933595545760) (lf 62129722695729) (lf 126454441230366)) (node (lf 56628540137479) (lf 5436465223) (lf 3383707) (lf 12214689846)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 3260747) (lf 17047576702)))) (node (node (node (lf 1335429) (lf 106114751766697) (lf 123710025195735) (lf 3490145)) (node (lf 82814444134824463330082835) (lf 69823350956079) (lf 13282160193960349040680) (lf 11274616856)) (node (lf 35736342749209) (lf 15503843527) (lf 811091) (lf 819235)) (node (lf 101716168335497) (lf 15101206735) (lf 3522857) (lf 819267))) (node (node (lf 13221568645) (lf 1387141674136125476) (lf 9371950412022486253726) (lf 3260777)) (node (lf 30238650343447) (lf 140200686117039) (lf 68727060930605) (lf 10469269532)) (node (lf 123708011454621) (lf 127557309087880) (lf 2089087) (lf 117659019165736)) (node (lf 1925295) (lf 1810581) (lf 3522869) (lf 14362173526))) (node (node (lf 13355786375) (lf 106115288719529) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 2214797335) (lf 1441187618913386528) (lf 110620845065368920025317422) (lf 139648446742556)) (node (lf 55528894341157) (lf 5436448837) (lf 141304291655872) (lf 876596)) (node (lf 7449485359) (lf 6241869907) (lf 3547567) (lf 1015908))) (node (node (lf 112709673787525) (lf 68723839311925) (lf 130857454854342) (lf 3441023)) (node (lf 51131384569877) (lf 1597507) (lf 132507192107241) (lf 10604216350)) (node (lf 100617059377319) (lf 7449731143) (lf 3522835) (lf 139650191573046)) (node (lf 62125695688745) (lf 15101305037) (lf 3178833) (lf 62125695688745)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 140202833862871) (lf 3375461)) (node (lf 1220629) (lf 69823216705567) (lf 16175145129) (lf 548888)) (node (lf 18143888220177) (lf 127008023109831) (lf 8523849851) (lf 1925155)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 3260715) (lf 1925187))) (node (node (lf 11074183301) (lf 1499191) (lf 6510338081) (lf 3285391)) (node (lf 100615985488019) (lf 140200551866527) (lf 132507057627309) (lf 100066027552796)) (node (lf 1335331) (lf 12175328519692063703106) (lf 1720444884831944766) (lf 15771959336)) (node (lf 3288703013) (lf 12617996332616565440534) (lf 3473719) (lf 139652339056726))) (node (node (lf 1122313) (lf 4094124083) (lf 13134568226422340206660) (lf 3539321)) (node (lf 32437673631771) (lf 106115691323553) (lf 140203773452495) (lf 10603626526)) (node (lf 94569074278532) (lf 7315628109) (lf 3227907) (lf 17046683700)) (node (lf 4228243471) (lf 14967070875) (lf 3342661) (lf 131956831289446))) (node (node (lf 783713206245908614) (lf 68723570810909) (lf 1071984270166769830) (lf 9663963152)) (node (lf 8117414157133615890572) (lf 811075) (lf 141303419347177) (lf 1335348)) (node (lf 127005875298439) (lf 16040730831) (lf 3490077) (lf 123158187999296)) (node (lf 62125695672361) (lf 1826911) (lf 3490135) (lf 62125695672361)))) (node (node (node (lf 1089541) (lf 132504104607889) (lf 140202833862815) (lf 3539301)) (node (lf 29138736029701) (lf 96111964126363120197550110) (lf 909419) (lf 819224)) (node (lf 35736342700049) (lf 13356277897) (lf 8523833403) (lf 16107462768)) (node (lf 8560118009301034107016) (lf 16175079633) (lf 3178801) (lf 16107724912))) (node (node (lf 2617319431) (lf 1396149973036613654) (lf 141302345490653) (lf 3482023)) (node (lf 118208171532423) (lf 140200551768223) (lf 69826572574823) (lf 117658213859356)) (node (lf 811043) (lf 1925325) (lf 140754602934462) (lf 12214255668)) (node (lf 7315234853) (lf 14899929238) (lf 3211583) (lf 15772418144))) (node (node (lf 9731907719) (lf 104466222637210) (lf 13134568226422339960868) (lf 3391869)) (node (lf 120407060603027) (lf 106115288670369) (lf 1974385) (lf 13087522846)) (node (lf 30239321546759) (lf 15906513101) (lf 3350935) (lf 117659958689846)) (node (lf 11879702695) (lf 68725718605853) (lf 3342663) (lf 16108052592))) (node (node (lf 82209907429036952849072136) (lf 105565801365676) (lf 7047274597) (lf 117657408552976)) (node (lf 88521357615255) (lf 1459208065340948484) (lf 9445818464107210014896) (lf 12886237248)) (node (lf 8486322024707295297670) (lf 16040714383) (lf 3309861) (lf 15772155968)) (node (lf 91882494649641645491191848) (lf 69825498701855) (lf 3244381) (lf 91882494649641645491191848))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 69825364353055) (lf 3318163)) (node (lf 1204243) (lf 35738356211743) (lf 62129454227497) (lf 10603446296)) (node (lf 35736342749213) (lf 1630279) (lf 1007715) (lf 14362632278)) (node (lf 10920940892388331929608) (lf 62128917192721) (lf 3408169) (lf 14362894422))) (node (node (lf 9463472261) (lf 3691405331) (lf 122609976598687) (lf 3539303)) (node (lf 85771907383428) (lf 106115691372719) (lf 1941613) (lf 1015832)) (node (lf 123708011454623) (lf 127557309087940) (lf 1711436586065559612) (lf 100066832859176)) (node (lf 1925293) (lf 5839151123) (lf 3424565) (lf 123159664394326))) (node (node (lf 9597689991) (lf 104465954168982) (lf 1153045214564843680) (lf 3252619)) (node (lf 963870386419851410) (lf 1441187619047702576) (lf 69826438291535) (lf 15771861020)) (node (lf 55528357437477) (lf 1925339) (lf 141304358772929) (lf 15033172020)) (node (lf 15906349229) (lf 794649) (lf 3440961) (lf 876644))) (node (node (lf 756683911430455428) (lf 68723570860061) (lf 13208364209916567142438) (lf 3359103)) (node (lf 51129505521685) (lf 9445602264933595480224) (lf 13577312605488510992464) (lf 10604077086)) (node (lf 88858040197222780681601030) (lf 6376005711) (lf 3244301) (lf 15772074038)) (node (lf 16040583343) (lf 15101305051) (lf 3293515) (lf 16107143280)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 140202833862875) (lf 3514795)) (node (lf 10134659219) (lf 69823350956063) (lf 16175145191) (lf 426008)) (node (lf 35736342749201) (lf 15503909063) (lf 811059) (lf 1335396)) (node (lf 101716168319113) (lf 16174948559) (lf 3162411) (lf 1597540))) (node (node (lf 10000375941) (lf 1387141674136125460) (lf 1843297) (lf 3309933)) (node (lf 30238247673863) (lf 140200686117023) (lf 68726792429645) (lf 10940022812)) (node (lf 123708011454609) (lf 127557309071496) (lf 69826438225983) (lf 123156577386536)) (node (lf 1925307) (lf 1613973) (lf 3359031) (lf 15772336214))) (node (node (lf 11208417415) (lf 12886417590) (lf 59930430972003) (lf 3449251)) (node (lf 2214797333) (lf 106115691421873) (lf 140203907735783) (lf 10603487262)) (node (lf 55528894275589) (lf 6241787981) (lf 141303352131776) (lf 1925172)) (node (lf 4228243495) (lf 6376087635) (lf 3178821) (lf 17046683748))) (node (node (lf 95118293082253) (lf 68723839311917) (lf 130857454854310) (lf 3473791)) (node (lf 85837127663781805736280084) (lf 565315) (lf 141303419363561) (lf 139648580960286)) (node (lf 100616656707719) (lf 5302181903) (lf 3178773) (lf 12885450816)) (node (lf 62126769446959) (lf 15101304989) (lf 3211601) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 123710025162911) (lf 3391845)) (node (lf 29138736029715) (lf 69823216672815) (lf 131957033582760) (lf 1597464)) (node (lf 35736342732825) (lf 127008023044231) (lf 8389615707) (lf 1335403)) (node (lf 8560081976655523119240) (lf 16174948557) (lf 3309867) (lf 1597547))) (node (node (lf 13221666949) (lf 1396149973036711974) (lf 6510321697) (lf 3342703)) (node (lf 118208171532435) (lf 105015642808479) (lf 131957302050988) (lf 105563585773596)) (node (lf 303139) (lf 1695949) (lf 1720444884026638398) (lf 131952670539816)) (node (lf 4094042157) (lf 122609976533143) (lf 3506487) (lf 15033204832))) (node (node (lf 22541666164743) (lf 94905178124558541550665754) (lf 13134568226422340206628) (lf 3187075)) (node (lf 50029859676187) (lf 141300197744817) (lf 8855513644349823500462) (lf 100066161770526)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 3252619) (lf 105565330604086)) (node (lf 7449600047) (lf 122060556427418) (lf 3162439) (lf 15436054630))) (node (node (lf 927837191354310790) (lf 68723570745373) (lf 130857387475110) (lf 10939924496)) (node (lf 1302559) (lf 1614019) (lf 141303419314353) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 3490079) (lf 12885721152)) (node (lf 62126769446957) (lf 69825498701915) (lf 3539287) (lf 62126769446957)))) (node (node (node (lf 1409359877) (lf 8855234388183685070992) (lf 140202699612375) (lf 3359079)) (node (lf 29139004465157) (lf 96114251527134608856825886) (lf 876643) (lf 15435874328)) (node (lf 53330676293657) (lf 15638077639) (lf 8255135803) (lf 1015843)) (node (lf 385069) (lf 15101206673) (lf 3309873) (lf 1015875))) (node (node (lf 4764803079) (lf 105015777091735) (lf 123710025212065) (lf 3359091)) (node (lf 118209782210711) (lf 9371810785588751483038) (lf 62129856897103) (lf 123155772080156)) (node (lf 1351843) (lf 1695939) (lf 1153061708313116862) (lf 12885426228)) (node (lf 7315365933) (lf 14430027926) (lf 3277119) (lf 131956428636256))) (node (node (lf 11342520455) (lf 1548349) (lf 1892455) (lf 3416479)) (node (lf 837756402579759250) (lf 141300197695649) (lf 62129856946281) (lf 117658348077086)) (node (lf 56628540153895) (lf 15906611405) (lf 3416479) (lf 123157516910646)) (node (lf 16040468655) (lf 68725987057741) (lf 3162443) (lf 1015915))) (node (node (lf 7674638247921714299016) (lf 103916332482716) (lf 57731273498665) (lf 123154966773776)) (node (lf 105014032031895) (lf 1679557) (lf 8892402629997261095088) (lf 1597475)) (node (lf 1384489) (lf 8781650092566125265038) (lf 3162407) (lf 131954281152576)) (node (lf 91882494582086001678942224) (lf 69825364451415) (lf 3277149) (lf 91882494582086001678942224))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb608382870591 0xa643f7c5150a69 0xa9415681b08fe3 0xab62848534854b) (w 0x185a3f9c5470891 0x10941dc46178cbe 0x1194287823a8feb 0x1fe633485ae8fef)) (q (w 0x19723fdc3fd0fe1 0x12f429947fd8cbe 0x200611082388fff 0x19a433348038166) (w 0x104c18583ba900b 0x202604d822e900f 0x1922405c44b08c1 0x1712406c6670cd2))) (q (q (w 0x19642f0480f8cbe 0x204e1ce84409023 0x18fe2b2863f0a21 0x168a2d3c64f0b4d) (w 0x93434948158ff2 0x11ca40bc6910d1a 0x1a64346830f02e2 0x183240cc6910d3e)) (q (w 0x203c2d2460d8c1e 0x207630684389037 0x1a7c34684931031 0x207e18783be9033) (w 0x14d21e0c3110781 0x10541e048218512 0x209633485c29047 0x170a413c47d0f6d)))) (q (q (q (w 0x8340d848298ff2 0x7540e882369057 0x75617f83b083a3 0x11222d7c5af046d) (w 0x884118482d873a 0x20c63348638905f 0x179a2b0c5610ae9 0x68419a85970c0e)) (q (w 0x20ce188801a8aeb 0x16660d0855d0b31 0x20d62d2865f0c95 0xcb241bc50f08b1) (w 0x169241cc32b06b2 0xc441df483b8cbe 0xfcc05183b0907b 0x121434e483f85fe))) (q (q (w 0x5b412148418d4a 0x211615981b09087 0xb2c412c8250ccd 0x116e22d869c908f) (w 0x662419c2f91065 0x1932424c13f0282 0x21362e3884b8c9e 0x2146165884f8a26)) (q (w 0x187a429c40d0781 0x146c29a461f8cd2 0x165e2cb81a08cd3 0x14cc333c8310ccd) (w 0x124c0b9819a9063 0x215e1bc84da90ab 0x92242cc5490a05 0x3741eb485b82e2))))) (q (q (q (q (w 0x217610c850281bb 0x169411c855f0b61 0x6a42fc82f0442 0x1be236ec6d10dba) (w 0xb22430c1410492 0x169c33048299052 0x218e32786608b4f 0x149a432c5a70a4d)) (q (w 0xfcc0ea486787c2 0x21ae144823690d3 0x8da436c5c30591 0x1972437c2891052) (w 0x21c6164880f901e 0x16262c4864f0b8d 0x16e41da85630bed 0x17de08986868b8f))) (q (q (w 0x133419a88110c65 0x19b432785b290e7 0x164c32385548b67 0x8841164875800e) (w 0x21e6283845690ef 0x116243dc221046d 0x15742ad487d8292 0x157630785f48ab7)) (q (w 0x149a2fac1490305 0x12a43d8487f8a2a 0x220e43885269103 0x8bc40dc81b0591) (w 0x140c0e184fa910b 0x1492443c4fb0972 0x9b41668889901e 0x15ce2b185729117)))) (q (q (q (w 0x15562ab8555000d 0xb8a2abc5650b5d 0x148a0f0c1e103ba 0x158c2c642e386a6) (w 0x16362b185b88acb 0x6822b1c5630b59 0x164c0d045ad90ea 0x16be28782368b27)) (q (w 0x11522dcc2810a81 0x178c19a48758a0e 0x203e407852a8bc7 0xf5a31dc63d0c75) (w 0x14d2446c42301b6 0x1544003488f8a16 0x18f42c545518aa6 0x162e155853a8aa7))) (q (q (w 0x19f2211c4230a81 0x88411d489180b6 0x225606c80f29127 0x149a040c06f0101) (w 0x226611788978a16 0x157e2af85a50cba 0x36605180d90125 0x169633185ab1131)) (q (w 0x8b232ec0db01e5 0x12a429146639036 0x12b413985249133 0xcd440886029137) (w 0x96e12d827c9023 0x9f6298866709d1 0xec244ec4170885 0xa3c29a489f85f6)))))) (q (q (q (q (q (w 0x143c22b48a1880a 0x13f2452c2311147 0x13a21aec50306ba 0x4c06244fd9062) (w 0x12f42984831802e 0x35406b8574914f 0xcac1ce84969153 0x193c33648ab8652)) (q (w 0x68c0d282be915b 0x2c00480c4915f 0x77c0e0821e9163 0x18620e0c2e905ca) (w 0x22ce29281df90c6 0xee245ac4130771 0x2e41df48b7881a 0xaac20a853c9173))) (q (q (w 0x9e413d81b09177 0x22fe20e853c917b 0x230602880530491 0x230e26384c90ae9) (w 0x22f2462c4050fe1 0x231e17482eb054e 0x1122464c50708c1 0x193c30c48cb872a)) (q (w 0x14a40ef84568c33 0x188a0a3c4b1028e 0x18f43124529915a 0x22b620b84468c4b) (w 0x111a0a3c277028d 0x1112466c3930826 0x1492467c40d07d2 0x11a412448d18952)))) (q (q (q (w 0x18f430d4469877e 0xa9c10a81b08c37 0x234e17282eb0546 0x149c326c8630c99) (w 0x112c183846490c7 0x235e15181b091ab 0x22ea46cc2ab0489 0x156c00348bb8a8e)) (q (w 0x122c24487ca8ab7 0x5d60ba824891b7 0x912422c2b91089 0x112c23148dd83ca) (w 0x238620a83bc91bf 0x172a471c4bd09d1 0x112c23245cb8b9a 0xe74247832c91cb))) (q (q (w 0x32400880c691cf 0x3263278622818f 0x9fe0d181ab04fd 0x14ca2bcc5cd0af1) (w 0xc4c47346238a2a 0x228628a88a08c9f 0x8e4473c2810a79 0xad429e48e98a16)) (q (w 0x10143f748eb8362 0x5e60a0817891db 0xc6226dc4a509b5 0x129426b431985f2) (w 0x5de0a0817689af 0x5ea0bec14102f9 0x129426c417b8282 0x12de25184b689b3))))) (q (q (q (q (w 0x55225cc4a30971 0x129442b413f827e 0x12ce24d84b282ab 0x5aa0b3c13902cd) (w 0x4e40b4416b8272 0xeae17983aa82d3 0xbf2184c2f10611 0x127426642fd85de)) (q (w 0x113624f844c899b 0x21520a8c13702a1 0x1274461449f80be 0x1e2ac800690ab) (w 0x682046c56d0119 0x16440d045598b1e 0x6862ca81a08adb 0x95a0edc59b03b5))) (q (q (w 0x177c19a42578b76 0x16462f083348b1f 0xcd22cac5e50669 0x17a419a459b8bce) (w 0xd5e2f58356866b 0xeaa2ddc5f10755 0x17e41e843ab8be6 0x177e309844c87a3)) (q (w 0x1442226c6110899 0x191428845e18c82 0x144632185108bcb 0x15a22f0c65f0bc1) (w 0x18f40ed45698c7a 0x15c6307857083b7 0xd5a2bbc60f0aed 0x17342b543578c1e)))) (q (q (q (w 0x2362e6808c8ad7 0x15fa12bc5cd04ad 0x195c2eb457f8cae 0x156632b85588b9b) (w 0x15b22c7c6570b1d 0x19642c8456d8cb2 0x113632c844c8b23 0x160a2bdc6470af5)) (q (w 0x191c2e845838c8e 0x175e32385d88ba3 0x18b22ddc6470b75 0x18d40d045d98c6a) (w 0x165631a85948343 0x176a2e9c6070ba5 0x181c00345db8c0e 0x166e303859a800f))) (q (q (w 0x6a2d0c5c10b41 0xcfc00d45c18f32 0xbde17b801a867f 0x6a2f3c6ff0035) (w 0xbb400d45e98f2e 0xbe617c801a85db 0x6a19cc3390035 0x1cac00d4345868a)) (q (w 0x17c63c7801a8bd7 0x6a2f9c7710035 0x1e9400d45f98f42 0x183e3ce801a8c0f) (w 0x6a308c7870035 0x1e4c00d46138eb6 0x18d634b801a8c5b 0x6a31ec78b0035))))))) (q (q (q (q (q (q (w 0x19ec00d46418e86 0x6e35d801a8c87 0xd2200cc0190691 0x3c1a446458e06) (w 0x5600a8348801f 0x17021a4c7190c89 0x4d42f345c18e32 0x179e38b85e8826b)) (q (w 0x177a176c70105d9 0x4f422645df827a 0x17a637885ea889b 0x17ca2f5c70f0be1) (w 0x1c842fc45f18dfa 0x17e639286068be7 0x1842303c71d0c1d 0x1be4309460f8e0e))) (q (q (w 0x184e389862c8c23 0x18f2316c68b0c69 0x1bd432046358e16 0x190633b86428c7b) (w 0x229200dc6af0035 0x213c16646438292 0x191e0a4845c8c8b 0x195e0a488370459)) (q (w 0x1b2a32cc28f10a1 0x16b232fc26b04da 0x195a33bc2250446 0x8b232bc83b0c2e) (w 0x19842b186191146 0x121c25485250cca 0x163411c467b8292 0x88414c88c50ce2)))) (q (q (q (w 0x106400a46978166 0xa6440146bb881e 0x144c41a822e8df3 0x211412346ff8442) (w 0x144c42682c88e07 0x1d2a395c28f0e33 0x21423a1c751097a 0x213c3f6475b83f6)) (q (w 0x1d4424287488ee3 0x1f3c24287e88f0f 0x11f424287d48f17 0x9b413886b28f1f) (w 0x1e5e17d84548f27 0x115a3ccc17108dd 0x8b428385a90c36 0x12a40a484870cf6))) (q (q (w 0x82410988d68f3b 0x1e72109c2eb05ca 0x14ca33dc67b0a16 0x173c17e479d8976) (w 0x148a0a5c58f0296 0x185c3fe84570a0e 0x56c0b085ac8f43 0x1e96055855482b7)) (q (w 0x237a1fbc3f70cd1 0x89c11c466982be 0x2fc1de42278156 0xa641fe85368fdb) (w 0x1fd618587f48a6f 0x1f9400780150bf1 0x20d625e84609007 0xa5429a48378896))))) (q (q (q (q (w 0x4f422b870c909b 0x2bc3d24851826e 0x1e9618786c2815f 0xf0242bc0ad0471) (w 0x12a422a43c1817a 0xbd43c6879f1147 0x14943ef48a585de 0x2342461c49b0942)) (q (w 0x6842df48d78a2a 0x20f214fc253053e 0x146429348ef817a 0x14ca479c26711e3) (w 0x167247ac1cb039a 0xee247bc2010ab2 0x156c2ea48f9861e 0xbbc01288fb85fa))) (q (q (w 0x10e021846491fb 0x7260e681c911bd 0x10a47fc61b0ca1 0x133c28140438082) (w 0x240e22584549203 0x2416142851d0a69 0x10a483c30f08d9 0xa1416449098896)) (q (w 0x21d643a85249217 0x17aa486c0230309 0x243e0078019002a 0x11d2488c4290fd9) (w 0xfe429a4913899e 0x245e28e8532922b 0x92a48cc0ad0475 0x6417c491b82ae)))) (q (q (q (w 0x166c31784b2923b 0x247e31b84cc8c5f 0x11ba490c2a50a75 0x98c4854923899e) (w 0x3c00a860e9217 0x1fa492c7af0032 0x16fc150492780ee 0xb2c2c481868543)) (q (w 0x162606083be8597 0x172c16445bf8622 0x241648285749253 0x24862a282151241) (w 0x1152495c8050a69 0x12bc1a6852303be 0x24b6149823883bf 0x11fc334836d08c9))) (q (q (w 0xd72497c15f0896 0x133c490848f099e 0xc3c19649318a8a 0x21fa49ac48f1267) (w 0x24de144887190e2 0x220a49cc2bd0a79 0xb22441c3e104e2 0xc3423a48899112)) (q (w 0x161249dc4d108eb 0x6440145578aae 0x10a436d48038fca 0x15c4068493d8f46) (w 0x85410581b08ae3 0x129429c87e4927f 0xc5e18b83be9283 0x247618583111239)))))) (q (q (q (q (q (w 0x1f7400c80150c0d 0x170c3fc82389287 0x251e180832e928b 0x9bc256880f0599) (w 0xc2c21383b8901f 0xcb401683269293 0x252e0f384d6805b 0xca24a6c0490651)) (q (w 0x253e03083010732 0x14c24a8c35105f9 0x134c44349538a2a 0x255e05686de92ab) (w 0x256605682870471 0x8ea4adc0450611 0x1c057895d82ca 0x11824afc5970b26))) (q (q (w 0xee24b0c36906ca 0x9b42924963883e 0x106c1c6844692cb 0x25a62f0866a92cf) (w 0x9f625e851504f9 0x13f21bbc3770631 0x21d227ec4a90a2a 0x133c490496b8952)) (q (w 0x25ae136896a9243 0x25b639884850e6d 0x14c0f2846b02f5 0x11ae0f388dc80a7) (w 0x228a46ec04f02f5 0x199c27348a38896 0x14f2333c4bd114e 0x7740bd496f908a)))) (q (q (q (w 0x14124b9c24312e3 0x14a42994975873a 0x112c23d84568a53 0x110416f844292ef) (w 0x111a16fc413071a 0x1fe43244979873a 0x25f6136867a92f7 0x25fe05283030761)) (q (w 0x23a415780ad0db5 0x260628a87a30a7a 0x1a524c1c3c70f11 0x23fc22a4985878e) (w 0xbbc24289878a26 0x21b24c4c4a905ea 0x1e8c28a82890c7e 0x110c22081030a86))) (q (q (w 0x9b411082f505e6 0x262e267853890db 0x2636209838d0885 0x263e26984190a7d) (w 0x264600c800f05d9 0x264e3cf89890f19 0x17844cac64b0a25 0x185c4ca49978a2a)) (q (w 0x15244c4879a9333 0x24408080c29337 0x11f43c888f9103e 0x260420a8982933b) (w 0x14543cd87a30a8a 0xf143c2879f114a 0x178430b86550b1a 0xbcc17a85130c96))))) (q (q (q (q (w 0x1a541e28785133a 0x1e343a087590442 0x13cc2778194914b 0x8ec474854102ae) (w 0x24f41de80a901fe 0x1ca436d81430f46 0x195c4ac822d0a2a 0x192c2c685630bc2)) (q (w 0x9b44ce85130caa 0xbcc3a0824f0442 0xf143c282f505de 0x1dbc3c689890f36) (w 0x1e7c3ac8695114a 0x13be1e2878485df 0xefa394c5630c39 0x88442b48a58616))) (q (q (w 0x23a64a282c890af 0x111249ec4bb08c1 0x1454410495987de 0xbc405883b49043) (w 0xa6442b43b585e6 0x1e1420b86db1303 0x17942ae858d076a 0xbd417982210a22)) (q (w 0xef21dac3f50a2a 0x16da028c3b900a2 0x252c29e45118aee 0x884117455d8a72) (w 0x16de135822e8aef 0x252e1ea841701c1 0x3ee07d85110471 0x1d04136882910ad)))) (q (q (q (w 0x144636d8287021a 0x1444414c4170781 0x1e7c34a83c50f0a 0x1d6417789850f12) (w 0x11141ca86ba8a23 0x14235dc5470fe6 0x1e2400880c71296 0x13ba3f9c2ef130a)) (q (w 0x1a543f981010782 0x214c277410185de 0x1e144a583c08fe7 0x4043f980e1078a) (w 0x26143c486950022 0x20a4277410185de 0x1e8c1da874089df 0x1e1418888230776))) (q (q (w 0x110a3f9c695078a 0x543d183b5072a 0xfbc4c686bb0e82 0xed63cf812d0f2a) (w 0x31c1da83d500a1 0x1dbc08087f30d2a 0x26143c4879f0a22 0x1a5427782ef0eb2)) (q (w 0x31e17789850f12 0x144a080c10d0591 0x1e12177c61f0c92 0x544c843b591f2) (w 0xf141da44ef8f2a 0x144620d8442876b 0xed235dc83b045d 0x13444438695087a)))))))) (q (q (q (q (q (q (q (w 0x1e543c6847d0f22 0x11e41f683e709de 0xbd41798996876b 0x1fce2098538887b) (w 0x1e14411c3c50d29 0x1e8c2a184d30fe6 0x264c3cd83b5087a 0xf9c1f6879f09de)) (q (w 0xe3427743b58442 0xed61da835b07ce 0x1e1421ec30b0771 0x1be2269c695078a) (w 0x1e8c3c280b30b8e 0x106c20c84130db6 0xbcc17884d307ea 0x25a43f840b38e82))) (q (q (w 0x1e7c17a82f30a2a 0x105c20a86db0f46 0x8841fa88230f0a 0x1dba269c7590e82) (w 0xe6c43684411336 0x13bc3c689890f36 0xed405984d307ae 0x1e7c06387590e82)) (q (w 0x88414482388167 0xed6136822c818f 0x260a269c0a90471 0xc3419640b38166) (w 0x2ce059869489df 0xcba2e3c2810495 0xfb40ea46db873a 0x1d660ab84648df3)))) (q (q (q (w 0x14e23cfc33b0855 0xbc441a47f3882a 0x18419442f185ea 0xcdc1c9895480c3) (w 0x80c41548238a86 0xde402683188407 0xcd2415c327065e 0x15d241ac3550796)) (q (w 0x59a429c293052e 0x21b6230846503a6 0x18b22fbc11f0bed 0x1a8c00780150032) (w 0xe341ca80149297 0x1f74007894292ab 0xc401381929287 0xd40148192804f))) (q (q (w 0x19de33b822e8063 0x219e28a827510cd 0x9cc11681bd0a55 0xed24b4c7fd1076) (w 0x206c1dac1370276 0x1b3a40dc6f304da 0xf143444983817e 0x9c40838718930b)) (q (w 0x26461e386889313 0x264e2a986510a25 0x6124cbc1070591 0x25ec289499b80b6) (w 0x5400c813492f7 0x4e44354135801e 0x11f4386499d8276 0x26862d98532933f))))) (q (q (q (q (w 0x23fe28988ff10a1 0x214638684a910a1 0x21421dac3b50de5 0x1c32428c70d090a) (w 0x269638d89a3890a 0x144a4d3c1530339 0x268c28949a98916 0x227e04a889e9347)) (q (w 0x1c7a4d5c83b1329 0x1c5409a49ad876a 0x1b3c1d188ac826b 0x40c08c81070cea) (w 0x1c14379826b0592 0x239c40d4675930a 0x1c1420a89790206 0x2644384871f130a))) (q (q (w 0x192c4cf85128e2b 0x239e38f83b51076 0x19d41478983103d 0xf342dd85fd07ca) (w 0x149431f86f706aa 0x4ec28a899d10fe 0x2614382813d000a 0x168c3fc86f304da)) (q (w 0x158c332883b0b8a 0x2644384871f076a 0x1c8a002c8e70e22 0x4d2002c0050e2a) (w 0x4d209ec3ed07ce 0x1114224840d0736 0x4f44c28705119a 0x1c244c28705119a)))) (q (q (q (w 0x129c27d41359322 0x14c429284790976 0x105439185150a26 0xe744c2870507ea) (w 0x20ec32585a3100a 0x9d411685630cca 0x1c2409a812d0d5a 0x1c7c00286fb1322)) (q (w 0x1609d86f3026e 0x14220843d0279 0x1c144c88709073a 0x185c4284005930a) (w 0x1438d871f0c96 0x4de20a83b8826b 0x4d400289a30e35 0x1c3425488fe800b))) (q (q (w 0x15244d2871f0e36 0x1a2400283c70e12 0x4f62d189ac826b 0x1fbc20b828f0d9d) (w 0xef41fa871f0a9a 0x1bec2968005100a 0x1c7a1e6c9850e0a 0x1b3c147810d1036)) (q (w 0xf3443586f7017e 0x4e4344813d0ff2 0x1bec4c287050276 0x186c4284135826a) (w 0x1c6c37d83b50b52 0x1c242a185470e3e 0x4d43918005078e 0xbd42ef40058d12)))))) (q (q (q (q (q (w 0x4e617a844c826b 0x237a09dc47d11c9 0x126c41a413d88fa 0xf3623d8836876b) (w 0x220a226c3431045 0xd3c0ef454d8236 0x7de0fb880e83bf 0x24c22efc47f0cd1)) (q (w 0x12243e245fd867a 0x23c1df46698906 0x1a26225887c8ceb 0x94c04480430b59) (w 0x60c118822d0396 0x15942b1887b0476 0x140af82210b1a 0x60c0db822c8b5b))) (q (q (w 0x8842b285630b5a 0x155c0c145ad82be 0x57c23f81c903ae 0x22400341c98bbe) (w 0x116411d80250086 0x20ec30b87f90462 0x2cc11085870b0a 0x11fc0a4844b046a)) (q (w 0x8c22abc00502be 0x8842b185ad003e 0xbf22d6c2350166 0x116422b802106a6) (w 0x155c0c285ad0c3a 0x57c23f85970ba6 0x52411081c90896 0x72600285df093a)))) (q (q (q (w 0x147e28f83a90bc9 0xd4c2f185d105f9 0x155c28f88fa8aaf 0x115c1a981b90392) (w 0x2cc2d6861d08b2 0x177c24e892f046a 0x11940c2803f0306 0x14225815f08fe)) (q (w 0x155e0a782308a3f 0x5860b080570309 0x11622e8c39f0891 0x8da356c2310e52) (w 0x118a367c25304aa 0x16be0e681cb0b5e 0x1122379c7c9121d 0x15241ce83ef025a))) (q (q (w 0x1644301840a8def 0x180e43c88d08817 0x5400780190c81 0xabc45f46418d06) (w 0x1c1630b86428df7 0x1c2632a864b0ac6 0xb1a386c3cf0755 0x1c461448221128a)) (q (w 0x1fc438ac80d0a25 0x1c7e05b83bc8e37 0x182391c30f116d 0xffc29840618606) (w 0x1445443ff8a36 0x1ca600288548a37 0x15420adc00502b5 0x142ad4551800a))))) (q (q (q (q (w 0x155600285548ab7 0x165a003c005000d 0x142cc4597800a 0x164e00285928b33) (w 0x15b22acc0050ab1 0x140d0456d800a 0x203600289048343 0x23da2bac0050ae9)) (q (w 0x1447e480f800a 0xa7e002829e9037 0x257a057c005015d 0x144294823800a) (w 0x160028676906b 0x1a9a080c28f0201 0xf1c14783fd0fde 0x20de00385968cef))) (q (q (w 0xa3c33b89290ce1 0x1c2be46778226 0x160c0b3457d82a2 0x5431a41678b26) (w 0x21463de8019001e 0x132414b89a110f5 0x2e41de485382c6 0x21ae0a4823090ab)) (q (w 0x127c0cd80630c59 0xac0ca449f8926 0x17ec1f2487d8336 0x8c2be458f8b1e) (w 0xb9a2bec22d045e 0x139a2fdc1c70386 0x2014261853106ce 0x130e328863b0c92)))) (q (q (q (w 0x1502115c22b08b9 0xa4194445d908a 0x22a618183b11107 0x22fe11080b10471) (w 0x23963ee82190e69 0x13ea473c4850912 0x23de25184a5073a 0x163411c80a9103d)) (q (w 0x23ee11085130caa 0xaac154842b11f1 0x1d9a47ec3470686 0xf0c49288fd11f6) (w 0xcf41a188510502 0x105c16048fb868e 0x8e405483bd11c2 0x88428986550b1a))) (q (q (w 0xa040d781ad0ece 0x23e41fa87ee835f 0x1f942898649100a 0x6be14081af0556) (w 0x1ff429382750d8d 0x111433583d907de 0x1ba4216851511da 0xd0c15582a90fca)) (q (w 0xb063d78281068e 0x19542c688bf0d45 0x1ebc16087670a26 0xb5447d8281035e) (w 0x1f220d7c2d70fc2 0x6be3a781af11ce 0xb06110897b0471 0x239245fc15f10f5))))))) (q (q (q (q (q (q (w 0x8f2472c4810906 0x1ffa11ec15f015a 0x215c3a748e78a2a 0x1ba415587670502) (w 0xd0c1a3894b055e 0x23b623c897b067a 0x13e422383c710a1 0x239c3f787dd07ea)) (q (w 0x252c16b82d50502 0x1f4c19e8343068e 0x1c5447687e5035e 0x13f227cc7e108f2) (w 0x10544a044fd897a 0x1f7437984fd0fca 0xf143de892511ee 0x13e43f088e5078e))) (q (q (w 0x1f4c16b828103d6 0xd0c1a3894b035e 0x218c28941af867a 0x264c0c442d78a2a) (w 0x13f61e2894a89f3 0x218e1a38343067a 0x14ea476c4ad0ae9 0x1a8a47bc4a5035e)) (q (w 0x151c42888fb878e 0xd1c1a1833d11ee 0x61e0af818691ef 0xf3247ec0971035) (w 0x1f7424b832d060e 0x16c341821d073e 0x1f2439a845f00aa 0x1d3a47bc8f70fca)))) (q (q (q (w 0x23fe23f81890292 0x1f2423f82ef11ed 0x23fa47bc6a30e6a 0x23ec3de88f71326) (w 0x1f2439a847f03d6 0xa4c0df81c891ef 0x20ec11088bf045a 0x115c2c2861f0ff2)) (q (w 0x112c0a485870c2e 0x237412341c988fe 0x7240c14585848a 0x1ef42a3853a8b0f) (w 0x194431d84eb070e 0x1f8425284a90a26 0xd0c10b864103d6 0x8643ee833d068e))) (q (q (w 0x1f240d788e511ee 0xe1e25487c8835f 0x144c328863b11c6 0x1f740d787e511ca) (w 0x1f840f588f70432 0x2e403085c0835f 0x13c10f8177073e 0x241c23b8493091e)) (q (w 0x24943de881f061e 0x12940d383c5078e 0xd1c1a1833d035a 0x5de0d787d300c3) (w 0x11220d3c3d9113d 0x145429141af825e 0xcf40bb894a843f 0x17820bbc3470686))))) (q (q (q (q (w 0x184351433d874e 0x1ba4086865880c3 0x7ac20a84170fca 0x1e621a3c1770efa) (w 0x223c11b43a7894a 0x1954324858d100a 0x190613687e0846f 0x19663f284290a81)) (q (w 0x1e6625284150a81 0xa1c14486590dd1 0x115a32cc4a50502 0x1df20dfc1bb037e) (w 0x1eba32cc1770cb2 0x11f43e448dd90c6 0x1ba41a387ec91cb 0x1d9c1e3810d0f7a))) (q (q (w 0x172c16386590d46 0x239428986450caa 0x1843e981eb0c82 0x23740bb877d0e9e) (w 0x5de25287f280c3 0x161a1a3c0bf0485 0x161e23f815f0292 0x56e111822502b5)) (q (w 0x1906184855b0bb9 0x1d9a32cc41d0a81 0xa3c14486e9068e 0x16fc0bc43478502) (w 0xbbc09d417982f6 0x130626085748fe7 0x1ffa472c5150a49 0x19bc46884e9058a)))) (q (q (q (w 0x187c31287fd0c72 0x145425e84a90c42 0x191c0d387a0858b 0x20ec0a484a90462) (w 0x52411641a78c2e 0xf1c1ce87bc8fff 0x1ef247dc50111ef 0x129447d48ff878e)) (q (w 0x1a8c3ee80610946 0x243e111822c920b 0xfe61fc84c70a61 0x1df4482854911fd) (w 0x227247fc7dd0d46 0x23dc27f490587de 0x18425184a5092a 0x9b41a382c891ef))) (q (q (w 0x6b40bc874f04a2 0x2d406c41798586 0x43448286e881b3 0x5e408181170d8e) (w 0x19542e583c50f5e 0x1f9423c848f0a26 0x1ef41ce854309fe 0x128c25288f7078e)) (q (w 0x23fc35187dd00c2 0x18425184a511f6 0x5e63f086a30fba 0x185c3218229034d) (w 0x8a64be874e834f 0x12a446881a70e9d 0x158c28a848b0f92 0x26a432587fd0caa)))))) (q (q (q (q (q (w 0x69e39a81790fc2 0x5762c9815d0aa9 0x1df2128c2bb0cb1 0x5dc3e485470452) (w 0x1a8c39a83c50f5e 0x5e43f081a70fca 0x145c1e58522834f 0x69e0d387bc8453)) (q (w 0x149202cc0590aa9 0x69a1a3c51904ca 0xe9a0d3c6a3078e 0x1f4a251c7d30926) (w 0x5e423c8481074e 0x6dc2ba43a7834e 0x9462528250836f 0x128a321c515114d))) (q (q (w 0x144c3248805114e 0xa043cc87e50a2a 0x5e43f087bd034e 0x128e1d388630f5e) (w 0x1a0a32cc7150fdd 0x18c3ad831f00fe 0x1704086802710fa 0x1ba403b8241047e)) (q (w 0x23841dc88550efa 0x10543cc88bb04a2 0x128c2df86590fca 0x1841a181ad074e) (w 0x1f843de81a70d46 0x9e43187af02f2 0x1f4c24087150c85 0xa64374841711f2)))) (q (q (q (w 0x1ef414087990fca 0x218c3d781790fc2 0x1d3a030c0270ece 0xef405482390442) (w 0x1f4a0d6c415034f 0x129423c8481120e 0x1f942c681ac8687 0xd0c28986590caa)) (q (w 0x1ebc013876700c2 0x5e43de87e110c6 0x18624287c8804f 0x9e35183c7004d) (w 0x139a0d6c56d0b01 0x1ff42558523069e 0xd0e328863b0c96 0x5a21a7c4a909cd))) (q (q (w 0x23443e443a7835a 0x15d2251c1790fc2 0x14bc14d82950686 0x14540bc87950932) (w 0x9c20084070fc2 0x239c47c87d28933 0xef405f86e90932 0x1f840bc802707ea)) (q (w 0x139a24cc649100a 0x1f84013852f070e 0x110c0d3838102f2 0x1df436383ef025a) (w 0x1d9c251826d04ea 0x1ff431d889b0932 0x195432586510b1a 0x9c1fa85150a26))))) (q (q (q (q (w 0x23743de81790fc2 0x212c28940278e9e 0x1d9c06786fe834f 0xb2408686e904a2) (w 0xa043be826d109e 0x1f940bb87990a8e 0x1ef446e874f004e 0x1a8c1e387e10d46)) (q (w 0x3d2013c17900c2 0x141c23140338066 0x282030c4bd114e 0x118a050c5510ade) (w 0x6120bbc1cf03ae 0x5e60a4844b0b5a 0x1f6a128c5190a49 0x9ac119438789ce))) (q (q (w 0x53411944998292 0xe74193426984d2 0x98c12844a3891e 0xa9c0a081b084a3) (w 0x9c12382490546 0x129600f890c84c7 0xdb61b2836d09cd 0x146624d821f0fbd)) (q (w 0x62228ec51d1099 0x7b42c945518372 0x99448741f583ea 0x3ac073807a8adf) (w 0x3ae111863e80f7 0x14f22d6c72908cd 0x6f40c445c18556 0x3b407382c88313)))) (q (q (q (w 0xa9601382a481db 0x22f20d8c0270361 0x9c4434683804e 0x1b1e01388c68d47) (w 0x234a374c0271089 0x9c4754735804e 0x1c0e01387028e9f 0x84a007c027001d)) (q (w 0x9c00a4213804e 0x660138018802b 0x24823adc027127d 0x9c48e4767804e) (w 0x1e56013896e8efb 0x2552101c0270405 0x9c22e4799804e 0x1a6c0938686804f))) (q (q (w 0x1ebe007863c88bb 0x20d42ba82910815 0x102e00c85f28523 0x3c00c80150c25) (w 0x151c2a287be8f7b 0x1f4e24889128f93 0x1ebe00c80150f5d 0xb94175820d0549)) (q (w 0xa9410182e885cb 0xbae2258456854b 0x21b215ec2bd0361 0x9b429547dd8086) (w 0x1f96285822c8fc3 0x102e00780150815 0x1162422c7e50a4d 0x12544ba44598896))))))))) (q (q (q (q (q (q (q (q (w 0x5044188248909b 0x9e413d82a49063 0x6c213cc54705ca 0x1b62103c2070422) (w 0x6c213dc125025a 0x202a152c2b70562 0x5400d42b18976 0x140a15bc00f0032)) (q (w 0x6c2172c39d092a 0x73c0b4484f8546 0x213e153884e82d3 0xb1a431c4c50a65) (w 0x1314274488791ea 0xe541808328917b 0x232625e88c8918f 0xc2094c12905c1))) (q (q (w 0x23d445e403182fa 0x234e25588ec917b 0x1d3a46ec1d30a65 0xa34443474f9272) (w 0x221e25d8470851b 0x5f2294c52911bd 0x6740cc817d83ba 0xa7e0e7829e83bb)) (q (w 0x14121cdc39b0891 0x4b413c48eb872e 0x20de0b2883684f3 0x81610782050361) (w 0x147a107c2a50495 0x187430a85650c3e 0x884225814908ae 0x9140f085848c2b)))) (q (q (q (w 0x23b6268850283c3 0x66a46dc8db12d9 0x1eda424c8490406 0x23ee3df88f7890a) (w 0x1f5247fc4890d39 0x1f12483c7330916 0x23b2486c7cb0902 0x11fc17548ed871e)) (q (w 0x2096412888e85d7 0x130215ac2b50579 0x51411642bd897e 0x209641288848983) (w 0x1a22487c48f1275 0x151c37d468988fe 0x241609289048df7 0x61a471c48111c5))) (q (q (w 0x11ec16241878906 0x234e24d88d2858b 0x16ba15ec49d0579 0x11fc30a45af82c6) (w 0x147e0a4851e8c2b 0xb22489c61f0aa6 0x11f43994825904a 0x1a3248ec6690e62)) (q (w 0x120c39b48ff91fe 0xe3428849218902 0x1f3c23e87d88a23 0x1d2423e874a9253) (w 0x209e41387b8925f 0x24c634e847d0d3d 0x24e6387847d0e25 0x1c9249dc0190db9))))) (q (q (q (q (w 0x2432491c1411246 0x1214364478f8f1e 0x53c002490d8d82 0x1c12002c2690466) (w 0xf40b542699076 0xd601a83b082d7 0x65443e81c5027d 0xa860d082a08e0b)) (q (w 0x8ba412c28f1049 0xf0c34d487d8446 0x25061cf832e927f 0x22524a2c0a30c79) (w 0x37400c48958146 0x28634a80a092ab 0x257e14b815910f5 0xd661ac83750029))) (q (q (w 0xdd632b889f0465 0x21aa44fc599123d 0x18742b28563094a 0x11fc0a4861505d6) (w 0x191a252c15f0442 0xf14346461585f6 0x191e207898a8c3b 0x18b248fc09b0aed)) (q (w 0x23c053496d878a 0x25e61ca844092df 0x5e24bdc4db0a01 0x1b6a0bcc56502be) (w 0x13ec0c884a70f2e 0x112c40584bb05ca 0x123c4764797873a 0x260e17f885091db)))) (q (q (q (w 0x8ca0b5c16b0305 0x1332074c0e901ce 0x1424156853103ae 0x75e25e83fe8307) (w 0xe1a156c0230141 0x13ba1c3c49b093a 0x120435243918722 0xa8c12243ff8d3e)) (q (w 0x143c0bb44ef9092 0xcbc02683268a13 0x261613589969093 0x26461c78397001d) (w 0x1bfa4cbc2f10f35 0xa8c12e499d8136 0x22604480a0933f 0x26863ed84850f8d))) (q (q (w 0x268e187849308e5 0x23e24d2c26d1111 0xf1c3dd89ad882a 0x1f8c3d687d10d42) (w 0x26c61e386a0935f 0x202a4d9c64d0a25 0xc1c3e3847d05de 0x12744d887bb026e)) (q (w 0x1f8e4d787e30f5a 0x26be3a689650ef5 0x144c3e8847d0f8d 0xcc1d847c791f2) (w 0x9d436280a5025a 0xa3c3bd825f0e9a 0x2fc06086e70bce 0x146429983bd07b2)))))) (q (q (q (q (q (w 0x19243fe88050a4a 0x128424d87c70c96 0x1f8c42a87df093a 0x2692019c7650f5a) (w 0x268228cc10d051e 0x144c3bd86c50dee 0x14943a6851904ea 0x19ac33687fd1096)) (q (w 0x128424d87df12a6 0x105c37386a1093a 0x1eb43f1803307ea 0xcc4d887ba8067) (w 0xfee1fd84388067 0x2820acc15902b9 0x1a542aa85e307ba 0x10441f384428143))) (q (q (w 0x178e0a682bc82bb 0x121e254848709d1 0x14a614b81630a51 0x210a362c26b0e55) (w 0x103c2e046e7849a 0x10f6209843c8ecb 0x128a3e3c29b10c5 0x250c3de82f70efa)) (q (w 0x1ef600a8019001e 0x1f7e39684890f51 0x2232421c4170185 0xc54236488d87d6) (w 0x2e417b49a189aa 0x9d448f49a58182 0x12b4254857c923f 0x20e09780828afb)))) (q (q (q (w 0xcd2260c2730981 0x2e404949b187b6 0x26d617c83b88127 0x69c330899910e9) (w 0x24ae49585c2834f 0x64a33bc26d0ced 0xaf4273419382a6 0x31604780c49333)) (q (w 0x6d418485d70b25 0x6d64bb88e306da 0xb1a1b6c14108ed 0x1c5429948e384da) (w 0x9b437a47158a2a 0x26de1aa858e92ef 0xdb2408c8110811 0xf64295436d861e))) (q (q (w 0x26e617d84530762 0xefa1b5c36b0ae9 0xe341a443238646 0x111422383e707da) (w 0x232e1f688ca9377 0x26ec20c840f0692 0x152441649bb8a8e 0x9d433d49bd87da)) (q (w 0x245e1498916937f 0x11824e0c3c70d15 0x16a24adc46312b6 0x244e11085a31226) (w 0x1112456c1271159 0x12a40d349c387ce 0xb324e3c2fb138b 0x1bc2166c1fb023a))))) (q (q (q (q (w 0x120424587131346 0xf1434546f18282 0x1c3e468870e9347 0x27261f683e70691) (w 0x11841a885170bc5 0x25941a381a708ae 0x185c3fe861f0fc2 0x192c32484a90896)) (q (w 0x23e430985130bd6 0x18f438085f104da 0x10541dc83070de2 0x183c39089c10e16) (w 0x4c00b800d1346 0x30c155853e8bc7 0x23e421e812709ae 0x6a400980171376))) (q (q (w 0x13742a38415077a 0x5c00689a30c1e 0x270438585e30026 0x105c38d86dc8bc7) (w 0x12f41a7470187ea 0xe0447c86130bd6 0x158c48f86af120a 0x1b4420b86510c76)) (q (w 0x144c32a858d1302 0x18f42f187250d16 0x183c4e0870b0de2 0x4c00b800d1346) (w 0xaa4125434f8e42 0x1140da46d1817e 0x239c1e688df0536 0x13641b68613097a)))) (q (q (q (w 0x185c38b81a9131a 0x18ec32488050c3e 0x50436886dd0ca2 0x22641ec84a9068e) (w 0x234413a86af025a 0x144c32587fd0bd6 0x14544d1860f0de2 0x18f426e85e30e4a)) (q (w 0x341a786110e42 0x270438580170026 0x1454136870e8283 0x17c4289864b0ffa) (w 0x1c944d1860f0de2 0x340a0863d0bc6 0x1fb20a0c013002e 0x50439041a9882e))) (q (q (w 0x120425e87148283 0xd3e1e3862c836b 0xdb6110826d11d1 0xee41df884310a1) (w 0x13622f1c345078e 0x11ce239846d03ca 0xcfc31683390bc5 0x16226cc14105f2)) (q (w 0x89411181f500ae 0x52443585f5030a 0xca421d842a80af 0x207c47c83b1017e) (w 0x15c0c2809500aa 0x15942b1863d0292 0xbb42f385130caa 0x11e431682f7068a))))))) (q (q (q (q (q (q (w 0xcfc29684730bd6 0x55c26e814105f2 0x15e26c81710bd2 0xee41fa89530be5) (w 0x1662898649100a 0x15c23b84bb08f2 0xbe419f852d08e6 0x16202bc4dd0282)) (q (w 0x12f40a082f90902 0x214202bc0570c26 0x15c2fc8415069e 0x50419c833f068a) (w 0x15e0a082f90772 0x15e02b83c51249 0x226c139814d0fc9 0xce419f805680b3))) (q (q (w 0xd144a58141068a 0x15e0a08339067e 0x99c13b88bd0ae9 0x1420fac3e307ba) (w 0x103402842ed8826 0x234c13b8524867f 0xe8c0d7434f8b32 0x62429241af8a92)) (q (w 0x23420c4c27703e6 0x145410f84c303ea 0x201432587fd0952 0x7ce328863b0c92) (w 0x7d64a1800f00ad 0x10ae1ca87990032 0x20ec3fe88970ffd 0x20ec3fe88448877)))) (q (q (q (w 0x1366093896688ef 0xd22f1c15f1125 0x82434140358072 0x82621083bc8073) (w 0x23422f3c26d0cc5 0xfac007463d8a16 0xc5445a466387e6 0x1abe1f3800e862b)) (q (w 0xe6a378c40d0779 0x9d4119439b87da 0x9940ac470f8136 0x21dc2608097013a) (w 0x16342b1823b105e 0x96c07a41598442 0xc3c25140f581e2 0x13061f7844284b7))) (q (q (w 0x88408b809b1109 0x20841b885328e2f 0x26402088050142 0x23a41f185c30046) (w 0x24dc16485e7110a 0x1c5c28a822110de 0x2402050c2710512 0x12d447545e78a86)) (q (w 0x1e661e2868e8e4b 0x22a41d88675014d 0x3a3f2c2ff07da 0x1da3bec77d0616) (w 0xa3c43841e983d2 0x7060e0853a9043 0x104c29dc3ed0f5d 0x211600480a69087))))) (q (q (q (q (w 0xd3c46983e50a45 0x20442ff829b052a 0xcd628a83350b2a 0x136a1a7c7ed0e79) (w 0x34227dc4fb0416 0x13ec2824595812a 0x1b1c01c821289f7 0x84e17f87ae8073)) (q (w 0x24bc18a825b0e46 0x17fe1e3868e862b 0x17fc3a383150f0d 0x1b1e4d9821e862b) (w 0xec20f4c37d03d1 0x1c8c3d74325864a 0x15144c5437d871a 0x1fb63c987708f0f))) (q (q (w 0x1182021c04312b9 0x143628683b9060e 0x1d1a437c0bf103d 0xcdc3cf4871878e) (w 0x147628e87288f3f 0x196244bc0b90491 0x1d4c14c88bd862a 0x2f436a85bf0e7a)) (q (w 0x20f602883f5107a 0x20f43aa813710e1 0x1df241ec3110d1e 0xfd41de48d18de2) (w 0xb1423d880a91a7 0x2406052894491bf 0xf4c2ff88430e8d 0x103420982129087)))) (q (q (q (w 0x1a3c43888430762 0x210e438868e8427 0x210c1f3843d0f5d 0xf5c0488344925f) (w 0x14449bc77d0606 0x24bc1d883b9077a 0x754109c2130dea 0x24be1f6887083ab)) (q (w 0x756347821303aa 0x4ea109c92f0d1d 0x55c3f9492f82ae 0xa0414c873d0496) (w 0xfd420b86d5117a 0x1d4c3a58307077a 0xc5440f83950fca 0x1cf607188430e92))) (q (q (w 0x1acc3f9c83d1201 0x1cf60ea873d117b 0x1d2c4a2c7291015 0xf741338277060e) (w 0x87c29287e5126a 0x7cc3fe861f0ea2 0x129c289864b0c92 0x1d4c28a839506c2)) (q (w 0x25bc01b802f0052 0x1d043a487f30d66 0x84c1a583150e9a 0x1a3c43881d50e7a) (w 0x87e00888448427 0x99e20684130f5d 0xe344b780371105 0x1bd43d7877d100e)))))) (q (q (q (q (q (w 0x84c2ff874703aa 0x22a44b7403781c6 0xcd239ec3bb04ef 0x190c473834d070a) (w 0x18e4337845509ce 0x189433c86170ffa 0xf3409786210c3e 0x1d442a587430952)) (q (w 0x1d1c296874d0e82 0xd363a5844b0ea6 0x1c6436a8289069d 0x152439f82710e56) (w 0x40c39e8307069a 0xc541d984430882 0xf24109826703aa 0x1c8c071874907ce))) (q (q (w 0x1d4c2ff8747006e 0x1d440f98512806f 0x1d043a98037073a 0x1d1c3a483150e9a) (w 0xde0ea88bd0bfe 0xe541be839d0ab9 0x151c1dc844106e6 0x75601b8755082a)) (q (w 0x24041d882ff126d 0x1bd41de883d0772 0x4ae09584428427 0x99e2a0861f0561) (w 0x202c38c84bb0b71 0x1d5410987490f26 0x144c324861f006e 0xc5447c874b0ea6)))) (q (q (q (w 0xc561f3853a8563 0x1acc39f81170561 0x1d1c18a821303aa 0xee4183868f078e) (w 0x75601b87550fea 0x84e30b87fd10e9 0xac618189a5103d 0xe2c18485cd0bd9)) (q (w 0x9f4022836503f6 0xb1423188df0cce 0x145422584bd08f6 0x10c2be427d8952) (w 0x187c293852b0a0e 0x2642c685630ffa 0x1bfc32a864b0c92 0x9d411084810a26))) (q (q (w 0x1a6404d86bc858b 0xd3601082fc862b 0x1b6182806d06c1 0x1c721a7c0570c0d) (w 0x43435541418282 0x5d6060817486cb 0x15b417982f501d5 0x6e426686330b22)) (q (w 0xf2c0e684e306aa 0x21fc4b288c306e2 0x14d429982c70a26 0x20142e2864b0cca) (w 0x14542d1883b0ac6 0xf2c43940eb84da 0x14cc0e684e106e2 0x19542e582c70a6a))))) (q (q (q (q (w 0xd544618649100a 0x9b443f851512ca 0xcba179c64b0ffa 0x8ea17ac2ff072e) (w 0x15020b4c23902d2 0x14921b9c507127a 0x9be13782c70372 0x241a1bec9230281)) (q (w 0xa9c37343859242 0x11561f689788717 0x147a24ec49d113d 0xd243de44cd8442) (w 0x5e623f817889c7 0x1e5a0f9c48503e5 0x11f437144e7892a 0x11f43e645078dca))) (q (q (w 0xe742f3451f8fae 0x86412681948a77 0x16e624d89ae8afb 0x179a2e6c5430c8d) (w 0x6f443b45e78ece 0x19542b1827311ca 0x1ee22f6c64b0ffa 0x149a2ffc7b70d12)) (q (w 0x9a303c5170796 0x135e0d281ab09ae 0x2022319c5151131 0x94c11c463984ea) (w 0x7c356423984aa 0x21dc0c289130042 0x112c110815f0392 0x1054028401f8292)))) (q (q (q (w 0x20143ce84fe8043 0x22242e18479094e 0x95628a82c90e32 0xd9e1b4836712a5) (w 0x16aa1b4c4111385 0x11a40bd45718ae2 0x11a61db88c10492 0x13322d5c2211109)) (q (w 0x16c441d886b013a 0x13362da86250aa6 0x68c23445538476 0x25fa234c3bf04c6) (w 0x187c3fb464787de 0x199e32a86490b1a 0x36e06d83e907ad 0xb2a1f4c063134d))) (q (q (w 0xaac0e041f983f2 0x11f422589868383 0x13be0b884ee8597 0xa8c42782030325) (w 0x19be3cc87448327 0x185c25881bf11c9 0x150c40941bf8ffa 0xc1618283b08cf3)) (q (w 0x1a8a235c46b0b09 0x18c4a346ad86f2 0x1524093882c8d67 0xde01b866e8dab) (w 0xf143a2841503a9 0x210c01b87550d1e 0x9e401c81c0806f 0xfbc09540398a8e)))))))) (q (q (q (q (q (q (q (w 0x107409284c08257 0x7561a0855c8383 0x15da13cc3490ef9 0x8f436f466f84ea) (w 0x61a11ec281055e 0x61e0f5821d1122 0x11f428184d10f55 0x123c2f3468f88f2)) (q (w 0xd4417145e7873a 0x103c20c892485c7 0xf9c1c989248dcf 0xe4e1cd8445088e) (w 0xbb619f82ed0029 0xe6e35383c70f81 0x15da37ac3c50f65 0x23a42d8883b019e))) (q (q (w 0x9b41108289018e 0x19761f5865c8e3b 0xdc42ba88630c5d 0xcaa39ec7ef0a66) (w 0xc5c1a742b18562 0x1d0646488a68e7f 0x7523a1c3ed0609 0x16c4074745883e)) (q (w 0x294051834e8e8f 0x154e0af85528e93 0x6e44af86cf0e8d 0x133400f81850936) (w 0x11fc25285870392 0x7e0af82210292 0x72611084cd117d 0x1efa23fc2210aa5)))) (q (q (q (w 0x9d437f44a5878e 0x2254414834e899b 0x4b432383ef0dd6 0x9d42c686c91302) (w 0x144c37f865504be 0xf1c3df83c50f62 0x163449688228aa7 0x27406586550bda)) (q (w 0x1f6c2a98513012e 0x145442982210f36 0x1fa43ea878f0fce 0x36e20880da813b) (w 0xd3c4bf89490cc5 0x76a2a9c3c10e3e 0x74426481630b5e 0x1fd44a141d1852e))) (q (q (w 0x1f2420a874508aa 0xf141e387b10f7e 0x5240ac409d813a 0x76e096895882b3) (w 0x26b42c3c3c50f61 0x16be04e83c70f7e 0x16ce4c085b30fe1 0x16cc37584170b0d)) (q (w 0x161a367c3f50fce 0x12943f486cf11f2 0xec204ec09d0b5e 0x12961ec85210c2a) (w 0x200411d81cf106d 0x107c1de45af8442 0xdc04e86a48c2b 0x1efc1e386a4813b))))) (q (q (q (q (w 0xe961d283d08d9f 0x24ba19ec2250679 0x192412587cb0c3e 0xe1432c85130502) (w 0xfd418387e90faa 0x215445c88e1103e 0xcba1c2c7e70172 0x22a4014830f092e)) (q (w 0xc0c1ca83ed0e86 0x5244d5870e87a3 0x5fc3f387cb11b6 0xd3c32386c9006e) (w 0xe160bf85bf070a 0x125e06080b9069d 0x1da41e283850f61 0xa043c78658870b))) (q (q (w 0xd3c42a824707ea 0x1fa442d83bf0622 0x9343f388bb092e 0x912364c7370b0e) (w 0xc1c09d81570326 0x187c031824d0282 0x22d44a1471f8c92 0x1c7c03188b7118e)) (q (w 0x1f2c3ea878f0a26 0x93424984ee8e3f 0x13bc38f858689df 0xe1439b86c900c6) (w 0x27436786a50ed2 0x1acc1f484b8813b 0x93410c849512ea 0x1e521c2c39d0a92)))) (q (q (q (w 0x26cc47243e9882a 0x231c01487428b0f 0x104c20683b7001e 0xd7c25c46b384c6) (w 0x1404247846a8d93 0xe742a482db12ea 0x123c187802c88d7 0x10f426d85028d9f)) (q (w 0x55445a471f873a 0x104c1bf415589b6 0xf9c220437f8616 0x12d41bf800f081a) (w 0xa9c03a81550a02 0x4bc16a884f0556 0x22b4004873503c2 0xe74367800d0a92))) (q (q (w 0x5542804735870a 0xa9c16781c702ab 0xb3e1ce8549109e 0xba2105c20b0b09) (w 0x204a235c54908d6 0x15240e386c90d66 0xb3c105846a838f 0x22ec00681e1038e)) (q (w 0x15241c2839d0d9e 0x71c1678734838f 0xe74367800d1176 0x3c1af8500838f) (w 0x201c378844909b6 0x8fc15382d105a6 0x7861ce86cf0a92 0x4bc03a837f0d5d)))))) (q (q (q (q (q (w 0x24364835f0bf6 0x9d43424075915a 0xb3e13a85868417 0x38425a825d0361) (w 0x103409682d9001e 0x1d440982df0892 0x22b4006800b09da 0xe740e381e10a92)) (q (w 0x1b3c2a4871f02aa 0xfc40074075873a 0x4b446788cd0892 0x115435740e18a92) (w 0x4ea0aac549087e 0x1f3c0d8c2690c42 0x97648e87d90e76 0x6c2168c1b10f99))) (q (q (w 0xd8412584a702ae 0x1d0c18383b7005e 0x1b2c3e6809b1152 0xc0435387390fae) (w 0x1c2436041b1923a 0xb6616785130d62 0xc1c1db891b04b9 0x247416c88a904bb)) (q (w 0xdfe04a874285bf 0x129c1b0802f0e85 0x204c0d8837f05be 0x3c1ce86cf0602) (w 0xe140aa8813081a 0x38413f82e7006e 0x7842a48075073a 0xfb40074075838e)))) (q (q (q (w 0xb742238449081a 0xe7421e81c700ea 0x115400740758a92 0x10f403a84150eca) (w 0x85439240758a92 0x10b42fe831881c3 0x11541f686d51152 0xe742a483370676)) (q (w 0x55603a8009001a 0xaac3b2898f001d 0x123c36d41b18a92 0x22a41d883190052) (w 0x241ce800f07ce 0xc3425141c78606 0xb5416e897283c3 0x1ecc36387b4842b))) (q (q (w 0x1a9c36386a884ff 0x11e4253827f078a 0x22c410a85030a02 0x111c409812707b2) (w 0xe742a4837706f2 0x7841c281b10012 0xe92004c303038e 0x12bc42585750a36)) (q (w 0x144c0a382950536 0x145432c86c70896 0x1a1c354869f080a 0x1a3434c86850d3a) (w 0x51e34a86a70d42 0xb5c13fc275006d 0x1ecc35e87b505ab 0xb7c1e2814685bf))))) (q (q (q (q (w 0x22a423c83d909b2 0xd8c0f08009005a 0x191c1818385038e 0x260d8839d0a92) (w 0x51e22383d30891 0x27403a81550011 0x1d944c784fc8013 0x24720aac5490556)) (q (w 0x1a720d8c6a309a2 0xf8c1ee85750962 0xa5432587fd0a4e 0x161c32c85130536) (w 0x9fc28a86a10d2a 0x1a9c342840511fe 0xd8c37b842f08ba 0x149c1058036838f))) (q (q (w 0x1454289864b0ffa 0x6c623c81b083c3 0xf640d881e10d4d 0x152435481c7105a) (w 0x1a720e3c6f7073a 0x129c34f82fb0596 0xb9442688ed1056 0xf140e38219092a)) (q (w 0x5541ce854909fa 0x136c0b8857c838f 0x213425c81a3038a 0x152410c849505ca) (w 0x1a1447f82ce838b 0xdc1e286a70d52 0xd040e286f7094e 0x267c418875a83c3)))) (q (q (q (w 0x7844ba82db05ba 0x1b541ce814702aa 0x15241f3881307aa 0x77c034835683c3) (w 0x1ca41f182e3095e 0x6fc402895300d3 0x192c32486530ffa 0x19642258513052a)) (q (w 0x1a74339869f0a2a 0x1a1c35386a90d0a 0x11e424783c50d2a 0x1b540d783f503c2) (w 0x71c1e483e71026 0x55637b854902aa 0x123c3d5844b00d1 0x6244a984bb0d46))) (q (q (w 0x194c2b287fd100a 0xa5432a864b0c92 0x1f7c02d86590a26 0xfd436f867d0e5a) (w 0x6bc3d481c50a2a 0x1a643da88130daa 0xd041e4876507ce 0x1af43c2839d0a92)) (q (w 0x52a02dc7b30dee 0xbac48183e307ba 0x1c3c01b40698d8e 0x1bdc35e87b308a6) (w 0x1cb434480368297 0x11e442e81b08313 0x149c330884b0a26 0xf641bd803704ea))))))) (q (q (q (q (q (q (w 0xe742a4882d0726 0x1ed428a86f70d7a 0x1a3c3d441c58f66 0x6c41ce85490432) (w 0x1ab20d8c39d0a92 0x6243d541c7873a 0x19c02587a9121e 0x71c193832d05f6)) (q (w 0x1b1a025c39d0a92 0xdec253881307b2 0x12c10c82e5109a 0x6c4289864b0c2e) (w 0x4bc3da87b30a92 0x52c034404b838a 0x192c2b186170312 0x1cb43d487ab0caa))) (q (q (w 0x11e424a848f0a26 0x8d401987b50096 0x1ecc37b86bd0f0a 0x263a025c69906c6) (w 0x16c492804b0556 0x2404e854902aa 0x269417c83268097 0xc9a02dc0c10172)) (q (w 0x1df400a801905ee 0x1a621e805b0de2 0x52e05c88d11171 0x30419f88070029) (w 0xdc12f843a82ab 0xa041ec864b05ce 0x4bc10e85d10a26 0x22ac2fc80670cb2)))) (q (q (q (w 0xbe42f483f5082a 0x123c4da85f30bd6 0x52c17b8479092a 0x5541ce854900d2) (w 0x2724206881280d3 0x12c034843d0692 0x12e004809d0a92 0xfb417f80a70761)) (q (w 0x972034c0170dee 0x14c28084a705b2 0x11a410a82d30496 0xdc48e88b90db6) (w 0xce40338095011e 0x16fc20a81af0762 0x11541f688cb05fe 0x1a41ce85490dee))) (q (q (w 0x12d44bd412f88be 0xa8c42782a70eb6 0xb4439c4155866e 0x254097845f123a) (w 0xc6c253835f0762 0x25c4029835d0a02 0x92c0ab88b9060e 0xe744708155006e)) (q (w 0x16fc19c80b90a92 0x91c126806908be 0xce405c88e102aa 0xe742a4845f0b7e) (w 0x16c131405380d2 0x1524126849501c2 0x15944cd405b873a 0x144c04186550d02))))) (q (q (q (q (w 0x55c0bd897103c6 0x238419181550496 0x16fc399869f0292 0x152423c848f0f8a) (w 0x1a402d8037073a 0x112409687a48107 0x129c1af88b9059e 0x1f6427d891d0672)) (q (w 0xcdc1ce85bf0fae 0x20c07083e9006e 0x207c034805b0a92 0x30405c833880b7) (w 0x14e034805300b6 0x16e37b896f0df1 0xb94070870309b5 0x86424a885b0716))) (q (q (w 0x1a619b8549049a 0x92c0bd81e50b15 0x87c00b80690bfa 0x1b5421682ab014e) (w 0x1bdc22a83ed0df2 0xcdc19d805300b6 0x2742a480090096 0x12e0de82328013)) (q (w 0x15d202dc27311ca 0x1e9a034c2950536 0xf1c34c4083878a 0xd4c47e412f8f4e) (w 0xd4c0b0881a82ab 0x89404d84570d86 0x1ffc32b82330a1e 0x19542b185650292)))) (q (q (q (w 0x25fa0bdc64b0c2e 0x16f414e418987b2 0x142c35d41af8ada 0x25920d8c88b0b8a) (w 0x25425241bd8a16 0x52430b87a104d2 0x6f60de822e838b 0xdd201cc12d0071)) (q (w 0x10ea0e3c1491076 0x1cfa0efc1c707b2 0x1ff430141e1892e 0x20920f1c4a90c2e) (w 0x198c18241e5821a 0x9b42bb4215801e 0x11c41ac832c843b 0xdc4439425d8656))) (q (q (w 0x84c4dc81e284d3 0x25920f1c7fd0952 0x2c44ab421390f2 0x124027825c8163) (w 0x6400a81f4809f 0x9761ed852683eb 0x221213fc26b0e2d 0x16344c0429d84c2)) (q (w 0x186c3328212854f 0x9b411685a90ac6 0x14942d385768427 0x8ba168c09b04ea) (w 0x884050887f01ce 0x105c3d442d384e2 0xa241b642db8dc6 0x884144888485bb)))))) (q (q (q (q (q (w 0xb9e088843885bf 0xc063fa84150ab9 0x1a32182c47b1145 0x25fc24b430d878e) (w 0x1874396431b877a 0xc36186872e865b 0x247a19dc09b0999 0x14ea19fc857102a)) (q (w 0x9b401b4349891e 0xd66214874e86af 0x153408d850b1109 0x23c470436384d6) (w 0xdd624287a886db 0x1a6203840100d1 0x14cc3f783711021 0x2d430743778a2a))) (q (q (w 0xfcc0fa40bb8176 0x232c373437987d6 0x76e2a381db025a 0x8a412988f5036d) (w 0x1ff42c384c309d2 0x1c54328863b0c96 0xd0c324880512a6 0xcd20dbc5150a26)) (q (w 0x24ea114c401080e 0x2712129c015001e 0xcd634e86a51082 0xb321bfc38d0855) (w 0x9b408e81fb0362 0x20ec3fe81bc8363 0x7ee4d6878e837b 0x2b436089050dc5)))) (q (q (q (w 0xa2434e827f0e3a 0xfd42d9869c84ff 0x152445684410dc6 0x19e213fc27f0eee) (w 0x9fc3b042cd882a 0xda1c2c03710aa 0x1f3c3e6876104fe 0x24721c5c39d059a)) (q (w 0x4c439582550436 0xa3c01b864704da 0x6a42df86e30bd6 0x1f343bb83850716) (w 0x204c22185490206 0xb343e7839d11f2 0x19640f28930870b 0x1ddc147826d0717))) (q (q (w 0x25413f87610012 0x1be43e6803704b6 0x103416d86f305fe 0x1f3c1c283f50826) (w 0xb341ce84dd0766 0x6440c5824884ff 0xcbc19384ff076e 0x14c417f84950976)) (q (w 0x77c40282530da6 0x192c324828f094e 0x9b428986590b0e 0xce20c5c51507ea) (w 0x1adc01781918146 0x157c25383dd06c2 0x94e04a86fd0b0e 0x249a0c8c97f0321))))) (q (q (q (q (w 0x4c410283858346 0x110c26b83d1096e 0xb3c3c18415059a 0xcbc1b08479094e) (w 0x22a4014802f061e 0xdc1ca843d0352 0x64435b878105fe 0xe362df86f90dfa)) (q (w 0x94c30f81570b59 0x192c32484b10496 0x144c1678281052a 0x1e0c3bc847d0cb2) (w 0xdb41fa8307061e 0xce442a8675011e 0x64435b8275071a 0x1dbc37e86d90f02))) (q (q (w 0xd2c2df81a90eee 0xbfc01b86f9072a 0x1f140ab806084a7 0x12a4125861f100a) (w 0x144c16782810c92 0x24029878f0cb2 0xfd4047800b006e 0x1be433a830f10aa)) (q (w 0x2417783cc80a7 0x14c3e6851f0fae 0x1be433a830f060e 0x187c497824880a7) (w 0x144c39d8649049a 0x24a400482750cf6 0x14c3f587cf0fb2 0xc1c04788bb006e)))) (q (q (q (w 0x14e37c8675061e 0x11f425e84a9036d 0x1b0436186cd0012 0xc3c02986b90d96) (w 0x8d4019883f0cea 0x14e45d86f90766 0x6dc27784bd0d85 0x12a404a802905b2)) (q (w 0x1ae4360890d0762 0x137402b86470606 0x22ec36640618012 0x15c32386cb00c2) (w 0xcc2df80370012 0x18e2030c3b3046a 0x192c2b187fd0c7a 0x1aa43c585130caa))) (q (w 0xdc13a88bb0f9e 0x926030800909ba 0x92612488bb0fd5 0xb6645488b706fd) (w 0xc1c18783cd0fad 0x144c324861f05b2 0x1f340048075090a 0x1d612485bf0be6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51177428023221085793878941840464576518),(3,1823994134176776196),(4,123708011634800),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2576143349366128454663085173841945),(16,140202833797255),(19,9408911456361258516642),(22,127557309087877),(24,4665409825786960047547857780129925),(25,7181353014),(26,14765301893),(27,52),(28,631421963886624947013768462493),(33,886458763716739102561779728391),(37,11363685274753373151252),(39,8560329701575210754183),(40,14899929223),(41,8302003219802078240915),(43,80273342496881),(44,114859316620751259287593005),(45,114859316629765052390809620),(48,68010194889095358318788636),(52,314468810017930061362114166815),(54,8707854109071897665669),(58,68010194889095358318788732),(61,673467491848248150193405566990),(64,62870636653085369849487502),(65,123159664394265),(68,1033125767164584837124),(70,130869245464505973024653331),(73,968374535534575763),(78,16107708528),(80,314474552821352054828417941533),(87,14647012062339038109700),(88,963857185367072791),(89,1491011),(93,7896030709700805820502),(98,963857191810539654),(99,11437553318590417379350),(100,3449191),(108,100615985537171),(109,123709756268701),(110,999920078253432979),(112,9445818460806594437293),(116,11363613213309903577117),(117,93394205601230858849075253),(118,11806335077677747380245),(122,66498004403236016451911820),(125,232751467765222564116929134614),(128,11806488200064943775769),(148,58337681405931764137042065),(149,1013431975908974737),(151,15034138710),(154,224307217989731),(155,140202833797318),(156,216060880781411),(157,1612345298226036774),(158,1612349146651205670),(159,11544076420),(160,1966243),(163,1153045214363517088),(165,8302003219251651166355),(168,10773348923201055662084),(170,4021700985581706846214),(172,71947000835532844220385383058336063510),(173,2150190453584401461496005454520324),(174,1013430326641557663),(176,89464348038143194538647559),(179,262460819745340580137078677510),(180,767611684168060962188527058950),(181,49187399129987718660769329979488239625),(186,1040449723772100743),(187,13208337187768711503919),(188,1072164276793168497290850508841),(189,7647037920146695367388988002607129),(190,1035927981732978822),(193,945896811412502722554310058062),(195,49186324434653041365563516169929170969),(196,10537181277),(197,180357982143678976381907992161831945403311031281262645),(200,8117490719426792824966),(201,3914978002217119378890358059499653),(208,1806001728584532012),(211,4612172464368527114300),(212,123709488029855),(214,1328620168083259436),(215,262462633466165444101101944862),(216,309519165960538665034744758289),(218,572025879736934462),(219,314474553079809162984198832194),(222,126035128867268016761905172),(223,126035202730826948493983789),(224,1148541613997547677),(226,1032479775680835256239520129065),(227,126038633730647414276530217),(228,31133566376633007601950745),(232,8620910540316525224013882622099503),(234,9445881515601102094555),(235,14093884491596093415511),(237,9408852905168727154774),(238,574473698252265855907775185030),(239,126035128849273409461723177),(240,8855477605104289464452),(241,126035977494082992298827836),(242,314465182133594508309005803540),(244,131402243891334),(249,933445177628144475216412164125),(250,131956026753228),(251,4612194975767178092576),(252,257511175503508768520681955336),(253,1148549861476065385),(257,869296994543542434),(258,837766848812695697),(259,1085469776657326242),(260,120410952949910),(261,702630265440608280),(263,6752283041383941660822),(265,309517654655852330344134361124),(266,981897979001733253),(270,11363757335096324431892),(271,10470203527),(275,1396149973036507155),(276,4237314471934693842528055072423750118110912543),(277,881445952805698018997334089749),(283,13909417040410885677094),(284,1396149423549374486),(286,51512757381011095783039947850805223449),(292,68010194889095358318788734),(296,1711436585125814331),(297,68010194889101955992838208),(298,4888575750733817389389743219245088),(299,130870721258093759498174490),(301,1085494518890553540),(302,14020088513049400139836),(305,869295895434592406),(307,1022615549661934649514323124294),(308,2271904730338006225373277352116270),(311,114859759342613973703311405),(315,8117504250016817143957),(316,981902930092851399),(317,1013398437381013534),(318,21104030014091578386176649453187465281),(319,1085491220020125796),(326,115464222261428487545389103),(328,144295676237479092629783422816950273032236),(334,19647332230744382502076436),(335,311992928795602618697113722910),(336,311992928758686608703401328670),(338,860288145685758111),(339,15975452355225274540057),(342,1365185175439622160390),(344,70126220901793329763860616),(346,1148522919883980959),(347,981897982155915292),(350,279808000370424893023302664236),(352,468408449798414358),(354,2535581006038571652189612952322077),(357,59380540940356),(358,1148550411231920343),(359,4686036004056255078429),(360,37783433354930146722947097),(361,7708078258839841491549495354630173),(362,572025879132864541),(363,572025879132864572),(364,8855450586257452220549),(365,1013432518416449566),(366,38388006751547119590703126),(367,38385793119740276307656724),(369,1711436586065436741),(370,9445818464106471358633),(371,106389051217826614903824401),(373,13134568225872583925796),(374,123709488201863),(376,13208440776058102145091),(377,933445177628094913627862581301),(378,132506722082952),(379,887298196832829572),(380,896305396087570564),(382,178125984538628),(384,9445881515601102119127),(386,13134644792563942072388),(388,1468220762757849094),(390,15033761832),(394,963856087936049173),(395,127008022642823),(396,1035945575865442438),(397,8855437075458569986205),(401,128107534270601),(402,120960306020489),(406,14362673192),(410,1080932634609549336),(412,923326993851793540),(413,4612154423028761206809),(414,15385134050510213914643),(415,37781219506949420338094105),(417,113945870734198511432958029),(418,986377388634980484),(419,1711436585125765173),(420,1148550411634614448),(422,178125984538633),(423,131951194325124),(427,8389140541),(428,9445881501853313941663),(430,9445818464106941358256),(433,37782510824075525559132180),(434,5829873724570430832665),(435,1720444885033164879),(436,1153045214363123871),(437,2150170653798176453410861072367660),(441,886442145340542829720847048774),(442,117655328333910),(443,519972560685190730473846523740230540312606),(444,131956228079773),(446,127558852305022),(447,131956496613585),(450,4219251282054852372995939012509830),(451,1657456611449176144),(453,38217881054349417084590292542404419604),(456,1044962121035686024),(461,1835132),(467,262474118076930293647676858374),(469,1801489334743490578),(474,15053034108739421585474),(480,122060220391559),(488,8855450583508001816709),(507,1720444883154198590),(508,14093884496543895789647),(509,106389051208812818512216095),(511,131956831232024),(517,119860593524860),(529,1148548761561579679),(542,15101255887),(550,1148550411701723343),(554,140752589668557),(556,13134550211474074664996),(557,13134568223121590222872),(558,869283245211238424),(569,9372026980913873797318),(570,1071984270166843558),(571,15385147558008749203492),(575,31133566345106709893292054),(579,111225787599531549271654441),(587,1080982120351064196),(588,93091014645392451370721300),(590,33854018585804027250196524),(591,69822255277290414245298200),(593,1085494518890414276),(601,13429734148748914294828),(603,16108069036),(608,1013431975908999325),(609,113945944521174806136946767),(617,1396198901773951026),(619,631421964071223004234954236066),(625,68010121102126211715170406),(627,487343505269489922078563248875154415853638),(636,468400752277356552),(637,5192925804921273141655915116216513),(643,126454441254942),(644,13208337187766362595375),(646,108207052178212438181470291),(648,1013430876330262687),(652,314474553411841525468658655257),(653,2150128559605231334346751075393563),(654,63473212939603218722903377767884488735),(655,15436054633),(660,314473646274736963223181254703),(667,14093884489946423025695),(680,89464532510089730620424200),(681,1080985970789310621),(682,1787965337157812228),(683,11363649242107861958661),(684,1751958533056086060),(685,1842008532686258180),(686,9445881515601102094542),(687,15385147558008749203476),(688,3514653),(689,3547445),(690,3547433),(692,3481873),(693,3547409),(694,1769972931565568044),(695,1387177408666705956),(696,11400231966485950660616),(697,3547417),(698,262470492037476332793191841836),(699,1387141674270367764),(700,3547423),(701,3252517),(703,3186983),(705,3252519),(707,572025879401398332),(708,118210789040263),(710,3547447),(711,262472305979671133941301526556),(712,14499618272979467206722),(713,1783483730447679532),(714,10330847735215691055112),(715,1819512527466643500),(716,1842030525603495980),(717,14942340130748496445506),(720,3350833),(722,15790975927630359339028),(723,3121461),(725,19647332235249081842401300),(727,421967749342159459622661977496996930535428),(729,38388006882151508784439321),(731,11363487112521276694548),(732,1711473419906662507),(733,1787978535861379090),(735,14429905031),(736,1153061707239137463),(739,100616455241791),(741,3547457),(742,1148550411634614491),(745,3318085),(747,3252551),(748,3285353),(749,3318087),(751,13208364209366676987945),(752,1878068121400131634),(753,11437445226701668032534),(754,1945622115810689074),(755,9408924972110761697442),(757,80273342496868),(758,13909417057452846129197),(760,864771401797632064),(761,80273342496892),(762,89464348029142593159110694),(763,86867928686625),(764,1143994578694602878),(766,9408924972109419520162),(767,107602884456835000595554345),(771,1711436584253612092),(774,3514721),(775,963850593599782998),(776,819735405523927094),(777,1035908187637710950),(778,140202431144086),(779,3416421),(780,3449189),(781,3481957),(783,3383655),(785,1720444885033402430),(786,3481959),(790,80273342496792),(791,2271899778577775274351287710793772),(793,14020097521898996146268),(794,1008886589873487968),(796,11363757328498918924313),(797,3481969),(799,1860053722890649650),(800,25994783133581884581265412),(801,14093884498193834369118),(802,468410099401359392),(803,15100780677),(806,3121529),(807,1085494518889906311),(812,572025879132880958),(814,8080520668986331078804),(815,85766269542453),(817,121509860581509),(819,113945095885355379520225302),(820,15435898921),(823,11363757329598631878676),(826,118210788761747),(827,4686035998006323879967),(828,1148550411231936732),(829,4612194980714644938793),(833,869298643609600157),(836,13134545706772720951337),(843,4686035992508094652447),(849,9445818464106941382860),(866,38387231988294922868613149),(867,572025879401398364),(868,15906611372),(871,1085494518219407493),(872,968380035039019167),(877,1085495068646211720),(878,711649014467035166),(883,9408852910117939150934),(884,1148522920622260386),(888,123709756727446),(890,14362312729),(891,132506252222621),(892,15101173908),(893,140202833617055),(895,468407350286786580),(896,37389060891150720877375522711272226871),(898,8744801627218759721126),(902,1801492083522560018),(903,11363757328497979400217),(904,38385793119740276307787798),(906,572025879535616062),(908,468410099535675424),(909,4686036001856560750623),(910,38388006751547119590645782),(913,127008694296791),(916,314470321470415540720478142508),(917,4685941404821627338783),(926,34894767858756870265132534910787480476180216758316),(928,945894393560867997995703713862),(932,131951932645510),(940,13208620915095327490118),(947,9408924972108614082722),(952,3837215534296405893149),(958,981902929958592674),(963,1148550411634589889),(967,16108011625),(975,1144037465621373086),(978,968383331761438748),(995,14093884496544566468639),(996,1157565304919687264),(1001,9408924972108949561510),(1006,7261830578286269596025549368918039),(1007,117659019321430),(1008,14020088505352482988085),(1009,8456593494),(1014,47152719119399064267120669),(1015,1720444885033271358),(1016,14093884498192558907423),(1018,17114521807),(1020,3383607),(1021,14093884498192760234015),(1022,3416445),(1024,1396149973036736534),(1025,1144034165945630846),(1026,3383679),(1027,123709488226454),(1029,13208364209916567396422),(1030,519972560299795235629690440237428496515116),(1033,1153054010859307228),(1034,2548021),(1035,833201119059836952),(1036,459414444615991320),(1038,15827743316089871400992),(1039,15503909014),(1040,38388006873149807557607455),(1041,3456759802610970293228846808983953707041439748),(1043,126458870440032),(1044,123709487833223),(1047,1387138925356941332),(1049,968383332164452484),(1050,2576128490155799620174094440783916),(1052,127557107761288),(1053,3416373),(1055,13758603411),(1056,16106987544),(1059,1724914395571945504),(1060,127557309071495),(1061,3449209),(1063,869299743725289634),(1064,1008926177124515936),(1065,4686022490505305563183),(1066,122060220588179),(1068,72846562326919316090921136),(1071,2287643992258964013076),(1072,101166009729078),(1074,1391681012522254396),(1075,14020097521897922011165),(1076,13758603412),(1077,11363649242107862130708),(1078,7261830578286269596025549368918022),(1079,127008022913183),(1083,1387141674270367780),(1085,1396149973036736550),(1086,1387141674538803220),(1087,1711437685778513980),(1088,8855400994427634491478),(1091,1044962120431878255),(1092,37783433354935644885319712),(1094,140202430685341),(1095,1720444882952634419),(1097,1396146124611698710),(1098,8117414157133750182035),(1099,968375087236694163),(1101,14020088513050473570349),(1102,8302025743298779676831),(1104,14093884498192089227295),(1106,14430101654),(1107,14093884496544566927454),(1108,120960239321221),(1111,1144019871287582878),(1113,1607853794636169276),(1115,123709756727494),(1116,118210789040275),(1122,14093884498192089145375),(1125,140752589529248),(1129,14429634655),(1130,13208765030283403370534),(1131,14020097521898996146236),(1132,1148524020201087142),(1134,14093884496541143916583),(1136,140202833797270),(1137,11806479192865823432752),(1138,1711437685778645052),(1139,14093884498193834369086),(1140,19647332235249081641074710),(1141,9445818463007429730480),(1143,14429708423),(1144,1711436584052031547),(1145,1711436584052023325),(1146,1720444884831576111),(1147,123152886472800),(1148,15503966423),(1149,131956428578912),(1150,2804215876716876439558),(1151,11275149336),(1154,1013428127618293917),(1156,13208337187768912502791),(1157,11806488233050628382752),(1159,132506654990502),(1160,140202162446495),(1162,14093884496543492988990),(1163,1720444884026351671),(1164,11437229051169768464409),(1167,11363757329598631878681),(1171,4219251282054889266484086431613062),(1172,139653412798569),(1173,1445725307562344510),(1175,1612380482732597318),(1176,15435898904),(1177,1044962121573073032),(1180,15436374121),(1183,15033098264),(1184,1044958821762605192),(1186,487305453034842610175598999721230780022828),(1188,14430101663),(1189,119860593524760),(1190,936857587298787463),(1191,112713230590085),(1192,178127125389316),(1193,1720444885033402462),(1194,8191345273908451582099),(1197,886463599641382996314285588558),(1200,13208337187768711651407),(1201,140202431144134),(1202,14020088513050138124341),(1204,15385147558008279416877),(1205,7708197100478707247403394881036341),(1206,80273342496855),(1207,85772041625732),(1211,89618586804285),(1214,4612194980714980483113),(1215,14765236357),(1216,11437553313092724842521),(1217,1008926177124458592),(1218,11806208975238309601309),(1220,4612154428526923341853),(1224,132505782591621),(1225,2433128),(1226,3407976),(1227,13208949690512576405571),(1228,500914421643819640010504582637496452988972),(1230,3837193013549355737113),(1232,1148545463832207567),(1234,7932987261437885997188),(1236,25233858601),(1237,2531432),(1238,140203236532439),(1240,1010196854899879905402200621122),(1242,8191322731717166416004),(1243,269902968640626434001976442908),(1246,1085491219013312672),(1247,4612194980714175078429),(1251,7268580177124371767356),(1252,123709890871459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2014321822911cd 0x1e3437187c50ffa 0x12a4255864b0c92 0x13743c782cf0a26) (w 0x15c16c8037061e 0x6a4217800909ba 0xecc11a80330b7e 0x15e03a824900c2)) (q (w 0x15c00b80530295 0x9f40c586ea80a7 0x10bc16d85070dca 0xfd421e81a90766) (w 0xa3c1c54057881a 0x92a02bc3f500ae 0x1924140861f125e 0x24a408385130e32))) (q (q (w 0x1b343e786ef0fb2 0x1bb40f286a680c3 0x25432f806100ae 0xe5437c8253107e) (w 0x1054183830f0696 0x22e405c814b07ea 0x6a400b803710aa 0x70c493406180a6)) (q (w 0x110c25b81310346 0x1b143f58415059a 0xc3c1b081070a3e 0x22a4014802f0d96) (w 0x1c842f986ed0322 0x18421e85bf0352 0xbfc01b86f9072a 0x12da03ac05304a6)))) (q (q (q (w 0xbc0368205070a 0xf4409884d70052 0xc6c2218141069e 0x6a420a89ad059a) (w 0x184029843d0b7e 0x192a036c6f9072a 0x24a42538513037a 0x22a4017830f06c2)) (q (w 0xdc13680950bf2 0x13d42a5414b85fe 0x15c19783610882 0x2541a58029005e) (w 0x52c17f803704da 0x14c129806d00ea 0x16fc03083950df2 0x1a2c086872a80af))) (q (q (w 0x15c19c86dd1272 0x52c01b826d0352 0x14c129806d00ea 0x16fc03083950df2) (w 0x128c45481e080af 0xbfc1ca8061061e 0x135c2a5405780ae 0xcbc098807f09ee)) (q (w 0x1112036c4410886 0xe7c26b81310a96 0x6ac03b806d073a 0xf5c014802f01be) (w 0xc0c00783b1081a 0x16fc0d4800d0c8e 0x15c0308053087a 0xfd44bb89b480db))))) (q (q (q (q (w 0xa3c23e86590e56 0x17e431685f3021a 0x184c2f8834f059a 0x6a403685eb0dba) (w 0x14e03080530b7e 0x18627184dd03e9 0x15c029845f0e46 0xb743bc4053887a)) (q (w 0x110c3ec85490206 0x10341ce82cd1026 0x15e02987230ec6 0x25ac3f0814f12a1) (w 0x1b92036c4a90426 0xb3c14c87a50aa6 0x1f642a381d480eb 0x174c036877900ea))) (q (q (w 0x1641a381cf0b2e 0x185c3fe88010476 0x1954325858d0ac6 0x1e3c3ea84a90a26) (w 0x2a411087d700ae 0x1f4445b83bd006e 0x1c8c3b1840d0f8a 0x1bdc3bc405780a6)) (q (w 0x144c361826d0f1e 0x20ec324866f0aee 0x227202cc5b10ff2 0xa643bc86e5024e) (w 0x1c6a036c801018e 0x105c37289811262 0x1b405483bd07ea 0xe54029876300b2)))) (q (q (q (w 0x1be404a80370fae 0x1bfc138877880b3 0xc040c885470d86 0x1f6401082cd03f6) (w 0x1f5c01b809500b2 0x1c4c02987630df2 0x10f402b80608043 0xd3a010c02100af)) (q (w 0xb6404783290092 0x8412d881f061e 0x15c1ca82ff0df2 0xc444a683be8043) (w 0x70c127803080af 0x227425b81270346 0xbc1e880c306c2 0x117c029808f069e))) (q (q (w 0xbfc02b86f90042 0x19bc3664031872a 0x20143a0876d0fd6 0x195432485630c3e) (w 0x16622f878f0a26 0x1f9c375847d0e35 0x1643e587e90ed2 0xefc1fa8417060e)) (q (w 0x64401888e1077a 0xdc01080530282 0xbfc02b86f9012a 0x9d43554031872a) (w 0x2512030c71b0dfe 0x53406b80d50c4a 0x41442f80fb0b6a 0x1b2c14c8981015a)))))) (q (q (q (q (q (w 0x11f403086ed0d4e 0x55c38240618442 0x86448c84e709f6 0x1fe430f861b092a) (w 0x168c2d4873b0a92 0x1fb448f847f0f06 0x1aa437786cd015a 0x117c11080610fd6)) (q (w 0x1254393406188fa 0x129c0bd854909f6 0xb3c13a85130eae 0x1a4436b81050d8a) (w 0x1843b5876d0d6a 0x18623e845f0166 0x18442fc87010be5 0x1be4029897f0146))) (q (q (w 0xb341ca82ff00ae 0x84018827f08fa 0x1d613b83be80db 0xbc19784f506c1) (w 0xef4017c96f0052 0xc1c030841708aa 0xd2c19b805300ea 0x9fc1668095006e)) (q (w 0x1be41ca82ff0062 0x30c1de40618042 0x18448280a300da 0xe5417f805700a6) (w 0x241401740618df2 0x11541de808f0186 0x15c018806107ea 0x14c1ca82ff0df2)))) (q (q (q (w 0x3f41eb800e805f 0xbc21e83bd12de 0x1cc40af87608063 0x12ec0ee880b08ce) (w 0x117c37d8423049e 0x16bc286808c80af 0x8e40dd829f0a5e 0x1bfc3338801105e)) (q (w 0x158c2c683f50442 0x186324861f0caa 0x1db43b081f30d69 0xb0c04e80610ed6) (w 0x18ec1c380570a96 0x144c32486510c3e 0xf5c06980ff0f1e 0xa41c0839d063e))) (q (q (w 0x111400e8035001e 0xc1c054896f0886 0x10f41dc83bd0062 0x8422f80530166) (w 0x3dc1fa8095005e 0x30a030c0371052 0x18410f83bd011e 0xefa030c05307ea)) (q (w 0xbb406186f104f2 0xbc029806d887a 0x201c378801880eb 0x152a03fc02f011e) (w 0x187c02b8059013a 0x3fc3c785130c92 0x11141eb839d063e 0xd400780290886))))) (q (q (q (q (w 0xc1c01b80a70062 0x105c21e83bd0772 0x18403f80751052 0xbc010845f00a6) (w 0xe744824031812a 0x28c176806d069e 0xbc029803112fe 0x255420680188063)) (q (w 0xe74482806c806b 0xbc21e803500a6 0xec41818035069e 0xbc01882ed087a) (w 0x9d44ce868a806b 0x17cc17b801b08fa 0x8402985eb0c22 0xbb401b83b10606))) (q (q (w 0x6e01a802f0062 0x10341de809107ad 0xbc21e801b0032 0x144c2af864a8037) (w 0xbe04d82750043 0x8844c088150c71 0xf9c21e80188063 0x1dfa01ac01b07da)) (q (w 0x10f40fa4053813a 0x15e00d83ed07ce 0xc9c401847905a9 0xadc17c82f7026e) (w 0x544e4800f0816 0xd402b839d087a 0xf641f383ed07de 0x107c29c401b8036)))) (q (q (q (w 0x16ec3028408806b 0x201431f8535079e 0x16600d875c80af 0x1542030c0ab02d1) (w 0xd54259406d828a 0x1d6136852712ca 0x116203fc3750dfd 0x11f422b882f02aa)) (q (w 0x454035408d8896 0x25841b7807d00f2 0x17740fe895b0662 0x15542ad859f0ace) (w 0x19f43078087000e 0x154031806500be 0x50c0a6814f032e 0x59424a8037011a))) (q (q (w 0x4f4405815702c6 0x158c2b586170c3e 0x144c32a864b0c92 0x1d743c2847d0896) (w 0x1dcc10c817f0d32 0x1ec426787ab0976 0xb943d340078f52 0x8640038699078e)) (q (w 0x1e3d887730a8a 0x1be402a81050b29 0x1b9c19486df0162 0x4ec29f8307083a) (w 0x16342b9861f047a 0x1af432a864905f6 0x76c289815f0596 0x123c3d387a90f56))))))) (q (q (q (q (q (q (w 0x140423c84a7078e 0x1a643ae85450a06 0xe743d3406b8e5a 0x61a03cc699078e) (w 0x1d9c3ef87ab1326 0x1f6396875d0e0e 0x192430f85df0f51 0x12ec3d587df0a26)) (q (w 0x1e43d3806b0bce 0x1cb43ae8707078e 0x1dcc003869900fa 0x2409740078f62) (w 0x1492003c0070ee6 0x24fc34c406b8a16 0x1f61ce84c080f3 0x21e186801b0659))) (q (q (w 0x107c06e80510689 0x1140b340a787d6 0x2ae130887c808b 0x10643d80411001) (w 0x1fe440288dd10f5 0x5744a540b1852e 0x1a6206ac5110df2 0x19641fa8405077a)) (q (w 0xa04126823f11fe 0xaa434382ab0d52 0x121432c40d78d4e 0x6c34c84050012) (w 0x1a7415486870502 0x37635382ab0d52 0x24c40b88897093d 0x18b4031819281f7)))) (q (q (q (w 0x1a7a07fc68b112e 0x9040b883bf11aa 0x3ec2df80ff02ae 0xa8c10183c30d32) (w 0x32406b869d0d16 0x1a6c1fe87ef0cda 0xa04154868701ba 0x32615586a90d4e)) (q (w 0xff406488ff0cb1 0x1aa414080dd0d36 0x1a9c15486870556 0x1a4c1ab85268193) (w 0x24c206bc5150192 0xd5c34940dd88be 0x7fc24c803681f7 0x16842c7811901da))) (q (q (w 0xd541da862f0866 0x3ec38c8587058e 0x9bc26380d70796 0x158c3fe87150992) (w 0x144c32a864b0b96 0x1a8434a80dd0cb2 0x145406486930502 0x3b6179803681af)) (q (w 0x3ee34986950a26 0x1ec27f821b0ce5 0x23fc1c48233073a 0x114434d858f0bde) (w 0xd5431784310b22 0x259443f8607094e 0x20143fe85690a6a 0xb1c2e185c50b92))))) (q (q (q (q (w 0x67c0e681d90996 0x1a9428a86a10d2a 0x1ee25d826d08f2 0x95a07fc4510d39) (w 0x2594444866501ca 0x88c2b785b701fe 0x114407440e584da 0xb244b2887f00ea)) (q (w 0x19c433585cb0ffa 0x16641b886310a6a 0x145435080e5093a 0x1a6a03ac0eb04da) (w 0x14d41fa843500fa 0x222432d8103100a 0x9b428a80ff12ca 0xb2421b83e480fb))) (q (q (w 0x19c433585cb08ee 0xccc1b886010a6a 0x15bc24e85990662 0x1a8403a868500fa) (w 0x1ec13686a50a2a 0x186422d407581d6 0xb1c13781b90cc2 0xd541b8858e81cb)) (q (w 0x11dc29a89650c0e 0x170c2e288050ffa 0xfbc1d882fb01ca 0x145435086950d0a) (w 0x14d2072c69b04da 0x20141ee83e304d2 0x261408385c31042 0x392097c26d0a2a)))) (q (q (q (w 0x8b4119850f012a 0x19dc097868500fa 0x1d40d982a50d0e 0x9b4350868b00f6) (w 0x1a9407d803701d6 0xa0434a80c90d26 0x964079407581ae 0x79c4a582bf07aa)) (q (w 0x1c409584ff06f6 0x22bc33980f50746 0x40c34980f7021e 0x1a1c1ce80d480e3) (w 0x1a6c04a868500e2 0xf6421b823301d2 0x7ac08184a701fe 0xb1c164896510fe))) (q (q (w 0x19c433585cb0ffa 0x9b407580750a66 0x35c07d8479006e 0x32434982810d4a) (w 0x3b2038c5150a5a 0x210438a8513097a 0xa0434a807109ba 0xf92038c0c90d26)) (q (w 0x145c1a885990c02 0x25943f0825103de 0x192c2e587fd11c6 0x1c642fb85130caa) (w 0x1a8401b826d066a 0x137434586e90366 0x1a1c34e84a91312 0x1a4c03886a90576)))))) (q (q (q (q (q (w 0x137442082810192 0xd24187807880eb 0x23fc0b882070fa6 0x1aa415989310d16) (w 0x1e603a86a500e2 0x1dc0f484190a71 0x1bc0408085008e 0x1a6c33983a30a86)) (q (w 0x40c2fb810f03d6 0x19542e58719058e 0x1a1c4c486850a26 0x1d4352807906ae) (w 0xaec15c868b0dd2 0x1a4c14080710d52 0xf2c20440478192 0x1de4c8832880e3))) (q (q (w 0xa4203cc19d010d 0xf84295407b8806 0x664043407d84ea 0x21621287868103) (w 0xd404285fd10a1 0x2163858545099e 0x3563d383c50d35 0x10844284085810a)) (q (w 0x5ac27c40d7884e 0x8e011808881cb 0x22608b81070d0d 0x22604483650d09) (w 0x3a608d81130d55 0x3ae339811f0cfd 0x3b608e81210d35 0x3ce25782e30595)))) (q (q (q (w 0xf1c07ac01b0f85 0x3fe1e3863481f7 0xdfa089c495010d 0x1054373411b873a) (w 0x2ee05f80ba823b 0x3aa06bc41701ad 0x12842dc40eb81da 0x296052821481db)) (q (w 0x1fb208fc4c90a51 0x41c362412181c6 0x4be13681bc8257 0xa3209bc5150a31) (w 0x7140ef413b8a2a 0x5061068086827b 0x21a0a1c211010d 0x85c043414582a6))) (q (q (w 0x54e10c80868297 0x21a0aac491010d 0x93404341638926 0x59e10d808682cb) (w 0x21a032c065010d 0x5b4043405f80be 0x5b60b9808682d7 0x21a0b8c171010d)) (q (w 0x634043406380c6 0x5ee0c7808682e7 0x21a0b7c16f010d 0x66c0434187832a) (w 0x21e0cb80868317 0x1cf2033c17f00cd 0x54c0c5417f8936 0x13240bb8532831b))))) (q (q (q (q (w 0x11b20c7c8050c3e 0xd3c267837d05f2 0x6c07f41938bf2 0x5ac34140ff8c5a) (w 0x218412182e102d7 0x8d40b280bf0552 0xd3c0aa8192832b 0x3fc4b6860e8327)) (q (w 0x6660b282e8832f 0x59c0b88155010d 0x5ec44b80fe810f 0x5940c6402b8056) (w 0x9140a2884e81ff 0x202a0bdc1650102 0xe0c1fd418d898e 0x5c40b288d88337))) (q (q (w 0x67e0518196833b 0x68e1f383ed1295 0x1a740d5c4a90279 0xa6401982288367) (w 0x12f40da86430686 0x1924402864b0ffa 0x229a0dcc5150a26 0x6ee40f87b911a6)) (q (w 0x7cc36381890d7d 0x23ec3db85130952 0xfd43f8875f092e 0x1eec3c484dd11f2) (w 0x1ee424081b88313 0xecc0dd87c10312 0x21aa0c4c0d50f12 0x1b40c2815b11fa)))) (q (q (q (w 0xbec1a9832900aa 0x185c0b085ff05d6 0x195432585650ac6 0x209c3dc87bb0f12) (w 0x44c28987b70292 0x74367802d104e 0x1b645c80c1032e 0x1fe432484890a25)) (q (w 0xfd43f887c08183 0x26042c686710772 0x5863af869b0dc2 0xb43dc847f0225) (w 0x2dc05e81970d9e 0x2a4036875f02c2 0x72205ec69b0f6e 0xefa00fc01f0512))) (q (q (w 0x35c47c40bd817a 0x260437080bd072e 0x137400f87b90182 0x1ee418787b70d36) (w 0x1a6c3db84dd003e 0x192c0d587c0803f 0x122400f87bf0a26 0x67c1d8401f8f6e)) (q (w 0x89411840bd8b7e 0x35c3704097812e 0x12a436387c28183 0x198c3db88fb0fea) (w 0x58626e897f07b2 0x201447c81890181 0x144c25e86490f72 0x1fd43e18515036e)))))))) (q (q (q (q (q (q (q (w 0x3063dd8789066e 0x1ee40d5816308e5 0x6dc28984bd0c96 0x12a43dd87890a5a) (w 0x173c1a6418989ba 0x1ee42ac80d1060a 0x19fc0b181f10216 0x56430b863b09d6)) (q (w 0x19441c083990ae6 0xca441c86550c96 0x124289827304ca 0x1b8404a81910dfe) (w 0xd2c17f88690ebe 0x7d405484970852 0x1f0c4b183bf0772 0x12a406083790312))) (q (q (w 0x13743dd870b0f12 0xf1c1e287a702c2 0x137447d83c70f6e 0x23c1d840c1878e) (w 0x18c428863507a6 0xcac1cb838f00be 0x258c428410b864e 0x16cc0acc7c30fea)) (q (w 0x269406b875f0dc2 0xfd4085830305fe 0x209c40f88f9061e 0x1e9c38584790912) (w 0x5861e387b7078a 0x1d7c370871b02b1 0xc0c17f89a501ae 0xfd4187881f0e16)))) (q (q (q (w 0xf4c1d8415991f2 0x12403388510052 0x42c1cb838f0742 0xc3c0ac83270656) (w 0x19e247881f11f2 0x9d419581df0225 0x144c35f80290c96 0xf4c4bf83b10f82)) (q (w 0x1c3a014c0370f6e 0x4540a480a90ae2 0x19fc3e083230136 0xb435f805500c6) (w 0x26440528077129e 0x56601b87b710a2 0x1e9c0ac80290771 0x11fa014c3c7078a))) (q (q (w 0x23bc3af86e1015a 0x71c4ca40ad8b7e 0x18d405186bf04ea 0x1ee41d68037015a) (w 0xf143d387c100ce 0x662056c3c70f6e 0x74c0d641598556 0x202c3ee8223029a)) (q (w 0x34431c870f08ca 0x19242b985630c3e 0xcbc02a85130caa 0x1df43708397020a) (w 0x1eec38586150852 0x1ee422583b1012a 0xdc3e0816100ce 0x1afc3db83c50f4e))))) (q (q (q (q (w 0x1d620c4c307078e 0xa04324824b0c3e 0x6243e186590a26 0x215433a83f5060e) (w 0xec431a80bd011e 0x58403387b90896 0xf143d380370f82 0x23e1e3875f0f6e)) (q (w 0x18e440582230e51 0xc1c2b1861f0792 0x1ee432a86491322 0x12bc258832f0656) (w 0xb3c03180670a26 0x1e2401b808f02c2 0x1d7c2df81130f6e 0x6261e283c70f4e))) (q (q (w 0xf6401b8161005d 0xebc04941898312 0x18d41df877d07aa 0xc0c17f89a5077a) (w 0x1f0a0ccc5bf0e16 0x1d7c0cc87c10312 0x6261e383c50f4e 0xf5c01381a501bd)) (q (w 0x2644405841f0976 0x18c014832f060e 0xf6430f808f0016 0x1ee4289802f0c92) (w 0x244401b816100ce 0x1edc385875f0b7e 0x1e9c3fa80e30226 0xcea013c3c7078a)))) (q (q (q (w 0x1e9c1878037104e 0xee2017c3c7078a 0x9c01783bf0216 0xf1c08983c50f4e) (w 0x9d40b086fe804f 0x9c0c480370136 0x15c1498822804f 0x20d2017c7bb0f12)) (q (w 0x63401782270752 0x17b42f0898101e6 0x1e241e2851510a6 0x53c3fe83c70f76) (w 0x192430f8043011a 0x158c225858d0442 0x144c32586170caa 0x15e331897e805f))) (q (q (w 0x21443df81131071 0x20cc02f89630182 0x1fd402b870b0c6a 0x2361e383c50f4e) (w 0x122406080ad0f7d 0x20fc04688330f6e 0xdc02b870b10d2 0x2361e287a70fea)) (q (w 0x29e3fa8057014d 0x29c428808d0f81 0x1c2c1e287a70fea 0x9b40ef8994811b) (w 0x192c4d440ad8912 0x1a6a06fc4890356 0xa1c38c408d811a 0x63614385aa829f)))))) (q (q (q (q (q (w 0x1df442884250775 0x1f020cfc6150e16 0x19ec3db41a584ea 0x2b43db41ab8f82) (w 0x41c28d80ee835b 0xc4c0b6847081df 0x5b60f18994820f 0x144c04a81e30c95)) (q (w 0xc3c15841b98dfe 0xfc32041bb82c6 0x742318465097e 0x2a424b815701a2) (w 0x143c112824711b2 0x15cc2b1861f045e 0x1ee428986550c92 0xaac37081050376))) (q (q (w 0x1bfc3af81651222 0x1e2404d81a511ee 0xecc34d86bf0e16 0xfe01b877509ba) (w 0xa04157833f0dc1 0x170429e87c10ebe 0x44c17a8851083e 0xdc01f87bf0f92)) (q (w 0x1fd43ba869b0d7e 0x23c1af819e807f 0x158c06885770152 0x12ec40586270ae6) (w 0xc7419085050a06 0x17c0318055060e 0x44c032867f022a 0x1afc0d2809b0f6e)))) (q (q (q (w 0x42a047c69b011a 0x258c1df83b91306 0xda082c1130fea 0x1ee44138105011e) (w 0x1efc3e4808502a6 0xaac24b8246811f 0x23dc37f875f02ca 0x137401b809b034a)) (q (w 0x1afc01f8063011e 0xfe3ba869b011a 0x8ca047c1a50355 0x19a43db81491356) (w 0x69404787bf010a 0x1afc01b87750136 0xfe34d808d007e 0x21634d816111f5))) (q (q (w 0x23435f8199004d 0x4bc4ca40278d36 0x9c3df87b70952 0x26c04286ff0ebe) (w 0x1afc01f826b0d36 0x9e01b87c1011a 0x9c01b81ad0f81 0x9e34d8083007e)) (q (w 0xfd406b871b0dc1 0xeec05b8634807f 0x58403340858782 0x18e2046c0370f82) (w 0x1afc232818902b6 0x740148057060e 0x209c01387bb0f12 0x23e3db87b90896))))) (q (q (q (q (w 0xfd4370851d12a5 0x18d405c88550412 0x1e241a083c9011e 0x158c0cc85bf046a) (w 0x187c22581bf0caa 0x1ff40798649100a 0x1ee441385130c96 0x9c3e187b70a2a)) (q (w 0xe3c03688a481af 0x1b638588510efa 0x1e7c18387590da1 0x23c31a88551172) (w 0x187c06b806d066e 0x192c3248563037e 0x6643e085130caa 0x9c3e182350b7e))) (q (q (w 0x1edc3dc844b104e 0xc9c183802e811f 0x1edc17f83970f82 0x9c3e1801f0226) (w 0x195415386e081e7 0x1f0c01f8513010a 0xb43e0803f804e 0x1c2c428877d071e)) (q (w 0x9c3e1801f0226 0x209c047875f01e6 0xdc3ba808d0f72 0xfc1818028803f) (w 0xd043e0802f060e 0x23c3af80f3003e 0x1edc04687b9104e 0xdc3ba80270f86)))) (q (q (q (w 0x30418787b8803f 0xb3c0db86bf097a 0x1e243db88fb0952 0x1efc01387c30f76) (w 0xdc00f87c10053 0x5ec09f401f8106 0x5c40c580810282 0x7c34d402d82c6)) (q (w 0x7c05687c0803f 0x33438e87c0805f 0xdc00f80270f86 0x58438c403f8d36) (w 0xfc3e0802904da 0xdc01387c30512 0x1b201fc69b003e 0x2b406b811305ea))) (q (q (w 0xa40b087b700ce 0x1d7c34d801f006e 0x14ca014c7c1007e 0xa4041403f908e) (w 0x32c47440298d36 0x19e110828905be 0x1b600f826d0f81 0x1c4437f818100c9)) (q (w 0x33406780eb10be 0x1a6c01b806d00ce 0x9c3e182890052 0xbc3db4067803e) (w 0x5cc125402f806e 0x1c64041c281048e 0x3ac05c881f104e 0x1b403180650c6a))))))) (q (q (q (q (q (q (w 0x19c3af8037005e 0x7e2017c029003e 0x57c241867f01d6 0x1d7c144805f00ba) (w 0xc5c02687b90b12 0x9c3e1802f0092 0x7e0148055003e 0x5f4040402981aa)) (q (w 0x12242fa402f80f2 0x121c0e985f4809b 0x99443e405583da 0x254c0bb836a80bb) (w 0x112c39485331016 0x53422b40678a2a 0x12c4459806d8962 0x187c0bc407984e6))) (q (q (w 0x3fa040c6550c92 0x21602f811302de 0x65a046c11311d5 0x3e0078019002a) (w 0x1f5c34f891f0d85 0x340098196802b 0x106c007400d802e 0xf9c08d401386d2)) (q (w 0x3a00bc447088a 0x232c00b8419081e 0x4c1bd842c8033 0x26f422381470d46) (w 0xe60b28038811f 0xf6c1ef85211331 0x8bc28482a08183 0x52c09440cb80ba)))) (q (q (q (w 0x33c0b5818a819f 0x3560b2814b00ca 0x11ba05ac0b50495 0x55426780d782e2) (w 0xd44d0800e81d7 0x64a01ac4cf0a8a 0xd2079c05f00c6 0x1514267815506ba)) (q (w 0x107429c403582a6 0xef2082c543099e 0x23c2085c5e30152 0x48435f411584ca) (w 0x15dc02e80c08253 0x194431d86550ac6 0x51e1e3875e8183 0x29c061883f03e9))) (q (q (w 0xb12061c00d0fea 0x52e34f868507c2 0x53635380470a81 0x6c3fa854f0ab9) (w 0xef42a980c282b7 0x52c34840c380a2 0x27406186950d4e 0x6c00f83c702b6)) (q (w 0x1f4133865a8187 0x1d4342869d0952 0x1a94353869f00ae 0xef4061849707fe) (w 0xf1c3fa83b9060e 0x30e01b801b003e 0x30a00fc3c7003d 0x20fc3be40c391f2))))) (q (q (q (q (w 0x1fd402b80a71066 0x197c3b840a7801a 0x1dac3c086ed0d96 0x9b4074814e8297) (w 0x53e35b86b50d56 0xdcc3b187710dc9 0xa043fe861f0a4e 0x144c38c864b0c92)) (q (w 0x3a61f0827501d2 0x1ff44b488f30b5d 0x26432a864b0b1a 0x88437f8513013e) (w 0x3a43ab877b0ef2 0x2cc0a7827507c2 0x1dd409486e08133 0x2660a580990ebe))) (q (q (w 0xd6415a84f10a81 0x18c197802f028a 0x2dc12788330606 0x2a418380a70132) (w 0x44c1de80510772 0x1a42017c00d0186 0xa041608099828e 0x15141de80a90a7a)) (q (w 0xbe47c80c3005e 0xda04fc0af1125 0x584498402f805e 0xdc01780c30a3e) (w 0x13c429e402f91f2 0x2de1e38047029a 0x9a074c54502b1 0x18c197839b016e)))) (q (q (q (w 0x14442a81970606 0x6c01780c30226 0x158c0858014805f 0x144c04c86550b1a) (w 0x144c0d9864a802b 0x23e400f83ff0d4a 0xba028c39b005e 0xee433480a7002a)) (q (w 0x1a7200ac02f11f2 0xf1c34980b7815a 0x30c2a285c08187 0x14401780150736) (w 0x5600d8037004e 0x7e00a8415003d 0x254017c6ff0d21 0x21a40c885bf04da))) (q (q (w 0x107c00783f30d26 0x1460068015084a 0x182c2b0819b01dd 0xd8c2af85a50516) (w 0x1a72061c3e104da 0x7dc061809502da 0x1a4c342826d07c2 0x1a9c02886a50d42)) (q (w 0x109420f800f0696 0x1a1c4208695002a 0x262028c0150852 0x1a1409089890106) (w 0xc3c1db80a71262 0xbfc1cb82f5064e 0x1a9c34386930226 0x3c214841500a2)))))) (q (q (q (q (q (w 0x14600a8425083e 0x194c34f80c11039 0x144c13981630702 0x17c37f88390652) (w 0x2f404a87490d22 0xfcc0528869014e 0x1a9c17f809d07ea 0x107c007869500a2)) (q (w 0x1a72041c015084a 0x193403e40998372 0x1a1434e84a90a26 0x144353809d0106) (w 0x9d4017407d9082 0x4cc342809501d2 0x1b2403280a70762 0x23406e82f5064e))) (q (q (w 0x44c17f839701c2 0x15140a980350d3e 0x105402886a700fa 0x109420f800f0852) (w 0x2dc353402f802a 0x1a7201ac02f0d26 0x1a9c017805181be 0x2f203ec035013a)) (q (w 0x9d434283f3014a 0x192c04081df0d22 0x17f434f869d0a26 0x1a8401a802f00fa) (w 0x107c00782ff0d4e 0x1f60068015084a 0x122c34f85fd0139 0xbc01a807d0906)))) (q (q (q (w 0x54212841f001e 0x1240cb402f801a 0x20fc05283bf0652 0x19cc3428399014e) (w 0x1a1c088810905fe 0x107c0078429005e 0x7c01b8015084a 0xc940c8896e803f)) (q (w 0xc9c027806306b6 0xbfc187881f0656 0x7c013402f801a 0x25a00ac015082a) (w 0xf24007401f82a2 0x98c05f8686804f 0xb8433981410222 0x205c34880c9019e))) (q (q (w 0x223a01ac6930206 0x88c14e40498b8e 0x26c135818c809f 0x34152824680fb) (w 0x20e00d80288103 0x19a046c92b0591 0x3a04bc61f100a 0x48c0ca409d85fe)) (q (w 0x29e06980f8814b 0x20201cc00d0071 0x59405280bf0282 0x61c0ba802a8103) (w 0x29643285768057 0x2de13282730b25 0xc0c1a0830b00ed 0x65a03bc05700c6))))) (q (q (q (q (w 0x3642df894900ae 0x2f6006820e80af 0x352060c00d0bcd 0x340dd40c3801a) (w 0x36006802c8193 0x19c42c684d3077d 0xb614c830f0ff6 0x2502067c3ed001d)) (q (w 0x1b92069c2fb00ca 0x3563dc87630352 0x9d431c85a711ad 0x594079800c81c3) (w 0x3be08d81c081d3 0x15241ce8019011d 0x21fc4db8524811f 0x5c405e40f38a2a))) (q (q (w 0x191c06c8196817b 0x3e62a3801881b3 0x282084c4d508e9 0x1a84050410b8232) (w 0x65a050c6a90d22 0x3a02fc06300be 0xab443b411182ba 0x1a9a08cc221045e)) (q (w 0xc62090c6870cee 0x27a094c3271092 0x8d40598593074e 0xf6c261859a813f) (w 0x18cc254859707be 0x192c3fe851504ca 0x118402284628267 0x238c0f784e1008b)))) (q (q (q (w 0x8ba065c50f0196 0x22540cb406b80d6 0x51600387b48283 0x51e3ae80150ed9) (w 0x54c0b2802b01fd 0x1eaa015c17102aa 0x60a07fc7d9002a 0x52e2dd870d0666)) (q (w 0x53613984b111c9 0x4561a389b70229 0x53e36f80150ddd 0x5463c180150ee5) (w 0x5563d380150f85 0x5663c280150f45 0x12e139804b00d5 0x87443b80410045))) (q (q (w 0x9b414480c705a6 0x15d4219890a8047 0x14541fc83db101a 0x31e2f685128083) (w 0x1c5203cc44b00f1 0x23d402681d3039e 0x192440286550aca 0x3a2026c5150a26)) (q (w 0x543d440e9912e 0x3ec3da415b8f9e 0x1084434800e81f7 0x543f4415f884e) (w 0xf1c04141618f62 0x22e402f80c88107 0x2cc3c88785061e 0x3444b805e8167))))))))) (q (q (q (q (q (q (q (w 0x1084017800e801b 0x3ba017c8f9084e 0x131c18440c9911a 0x165c2ed804510da) (w 0x1e12077c56d0b02 0x5407a416b8036 0x5c465801281eb 0x1f0400d86f48027)) (q (w 0x58c0174017878e 0x1aac36186bd02db 0x57e0af855282df 0x5ce36680150d79) (w 0x3a60b2817101d1 0x12a0bac3df1361 0x192c3fe86550ac6 0x1e9c37d87b48097))) (q (q (w 0x5de0a8814f01ea 0x27a0bcc6f70ee5 0x16ec0bdc0010006 0x16642c981350bca) (w 0x1fe440280b1122e 0x158c25684df07ba 0x38437f80a50b46 0x145413a891f05a2)) (q (w 0x105c2a940e18442 0x5f636186e50f56 0x3420c0c01b0f51 0x27c0578893007a) (w 0x13142c685730b26 0x155c28981b70caa 0x9cc0c084a9090a 0x884059805d0aee)))) (q (q (q (w 0xa42428180807b 0x25fc0a0409f878e 0x11c418786bd0dbe 0x6dc1ec84bb02c6) (w 0x12a431981570076 0x3340c0889302d2 0x164c01e85830206 0x16342b187fd0162)) (q (w 0x192c324825f04ca 0x144c37f80c70caa 0x884070817d013e 0xa400b85150166) (w 0x1eaa01ec4dd078e 0x20c3d4409f81aa 0x1fbc3048070815f 0x99440281af0b32))) (q (q (w 0x161c324804b098a 0x144c36381b70986 0xf405784a9090a 0x5c0bb85150166) (w 0xc030403d878e 0x4e42bf85e50756 0x123431586290bb2 0x18dc0bd814a8007)) (q (w 0x16642c981a10bca 0xa4c00184b1089e 0x1fe440280b106ee 0x168c2b1835507ba) (w 0x247c16886ff014a 0x88428a80b304ea 0x6c0bc816e8007 0x1d72030c3c70052))))) (q (q (q (q (w 0xc04187730012 0xa401e805300c2 0xe1e38177002e 0x1ee4370816d0f4d) (w 0x144406d800e807b 0x9ec030c3ef0df2 0xf400d86bd0dbe 0xf1c00180950136)) (q (w 0x12a40c080288007 0x187c25e82f1036e 0x5dc24085130c92 0x44c093808e807b) (w 0xa400d87730dbe 0x5c1e3803d00a6 0x1eb2001c3c50006 0x1eec1e2803d8036))) (q (q (w 0x7a001c3c70006 0x15ec2f085bb0002 0x12142cc8593026a 0x226c28987c7022a) (w 0x20ec3fe86490ce2 0x1fe42c68401080e 0x26042d9833f0b62 0x628a82210532)) (q (w 0x1d7c0b881650019 0x363dc87750f4e 0x7e2548485059d 0x1eac3ae816301ad) (w 0x12140db84bb0036 0x400681810952 0x2cc00183c7002e 0x1c60a988588003)))) (q (q (q (w 0x1c4041c01b0ee5 0x11e425d839d00e3 0x19c428986230052 0x26043fc858d0c92) (w 0x2402c40a58532 0x29400680838106 0xf1c00b800100a6 0x1a445340018006)) (q (w 0x187c402889b132e 0x192c32483430ffa 0x12f424081b50a26 0x1c2006c51509ba) (w 0x163433886230976 0xe7408982991302 0x3402980290106 0xc1e380170002))) (q (q (w 0xc5413a807e8003 0x1ed407c812d0d7a 0xf1c00b815501ea 0x3a40ce87b48007) (w 0x512034c003028e 0x5540a880690036 0x12a40ad4069878e 0x1af418a827500d6)) (q (w 0x5c07a87b50072 0x51c26e83c702aa 0x192c2b187fd0006 0xe24085130caa) (w 0x3fc00180f50289 0xf1c000815100d2 0x401e87ba8003 0xbec1154001878e)))))) (q (q (q (q (q (w 0x185c04a83b103c6 0x103c04e40038952 0xf14000403d8252 0x12c065822e8003) (w 0x172c136812f0156 0x192430f86550ac6 0xb0c32587fd01da 0x49403040698902)) (q (w 0x137c272803e80c3 0x43409b828f0e56 0xc5201fc51504da 0x25400d86df00c2) (w 0x400b803f00e3 0x271c0ad403f878a 0x3d41f783b106ea 0x9b41e3803f02e6))) (q (q (w 0x2541e280170002 0x101c079403f8136 0x126c04687fd0802 0x40409b828f0b8a) (w 0x145404d826d021a 0x1be408e867880ff 0x3d40b083ef0f6a 0xfc038807f02e6)) (q (w 0x41e380170166 0xfe04d8095078a 0xf140b5807f00e1 0x1c600b83c70002) (w 0x19e423e8881034d 0xec408e815b05f6 0x3d41f787b50df2 0xf1c01f807102e6)))) (q (q (q (w 0xf1400b800104da 0xf1c014809b012a 0x1ff40b580f2807f 0x171424d8401080e) (w 0x9b4080813703ca 0xe7417a811080e3 0x144402f854b0226 0x18409280a30026)) (q (w 0x6c35e86df07de 0x1c6038852d0586 0x8cc02d845102fd 0x1004402883b0ffa) (w 0x170c2e28355009e 0xa3c0f2812b1042 0x14541368101026e 0xf140c0404f822e))) (q (q (w 0x1fe07e83d680b7 0x92c0a1828104a9 0x5c4007807f017a 0x1c413681170886) (w 0xf1c00083c5007e 0x171c12a407f802e 0x11bc03184f30176 0x58c220807f05ea)) (q (w 0x7c3d8839d121e 0x1b7c04f817100b6 0xb7c02c804f0036 0x1c40b5826d022e) (w 0x5c1e38001007e 0x2ec125407f878a 0x3c14082f500c6 0x18e1fa8411011a))))) (q (q (q (q (w 0x1fc04dc3e7019d 0x7c3d8890f00c6 0x27c0b1817100b6 0x45c16f80590a2a) (w 0x13c00d86df04da 0xf140b583c700e2 0x13e00b8001007e 0xf8c3248285012d)) (q (w 0x144c38c807907ba 0x1454136847d05ae 0x5ac00d804f0f52 0x1c408b82df0066) (w 0x4136803f078e 0xf1c01483c5002e 0x19e4226809a8067 0x34c33e404f8226))) (q (q (w 0x12a424281b1034e 0x58c0ad801b04da 0xfc000801700b3 0xf1c0aa801b0f62) (w 0x1a202dc3c50066 0x3fc24085130dfe 0x107402787b100b6 0x5c000826d029e)) (q (w 0x55400d87b5007e 0x18e1e28033078e 0x3ac09482ff0239 0x44c1ce844d009e) (w 0x143c02240698036 0x187c15e822f008b 0xf8c0e582830ac6 0x1954324804b07ba)))) (q (q (q (w 0x144c01089890c8a 0x1ec402d80ff0902 0x18c03e814700d2 0x5c136801b0f6a) (w 0x5540ac87e3007e 0x45c1e383c50066 0x1643d840218002 0x4340c6814700d2)) (q (w 0x1ed413680c90dbe 0x138402240598036 0x158c097861f045e 0x192402581ef0506) (w 0x191438c86550c96 0x16407f84810a26 0x6340a380690f62 0x1ed406486df021a))) (q (q (w 0x5cc3f1826d0036 0xfc01981550042 0x5c1e38001078a 0x6c05687a88003) (w 0xce06f87a88043 0x4c2a4803f80a6 0x843b986df024e 0x4e00d80170002)) (q (w 0x6c01880330105 0x4c00b80010042 0x1af437b803e8027 0x6c01087730026) (w 0xa2009c001002e 0x21bc3b04021878e 0xa624486690dc6 0x1343f7856f035d))))))) (q (q (q (q (q (q (w 0xef436083f50292 0x19542b180bf00ae 0xc60148649100a 0x12bc1fb89150b35) (w 0x4f42b781af0b2e 0x1b8c019c149009a 0x158c32585150062 0xa432488050caa)) (q (w 0xc401987608063 0x19542b1864b0a2a 0xa60148649100a 0x159433d80550265) (w 0x122c328863b0caa 0x145432587fd1136 0xf1400980208063 0x1c056815a8027))) (q (q (w 0x5c21780fb01ea 0x56a003c0130002 0x26fc0ad403392fa 0x54407c812d0d7a) (w 0x5c07d80f50066 0x1c21780130002 0x102000c3c50042 0x19242e58805031e)) (q (w 0x144c03c83df0caa 0x1a7c498844b05ae 0x1a54090869d005e 0x145435281130d42) (w 0x6c34d80150d52 0x24c428940078002 0x4e0008113005e 0x1a1443386611096)))) (q (q (q (w 0x5e00080150d52 0x10c31f808b0231 0x1bfc2c685630c3e 0x24c432a86490896) (w 0x1a7401780130d3e 0x38c04086910442 0x14543528113002e 0x6c34d80150d52)) (q (w 0x5e00080070d26 0xac34882210059 0x1a1c34d80150d52 0x97403340218002) (w 0xa543fe861f100a 0x19643258649095e 0x24c428980790b0e 0x1a8434a80210d3e))) (q (q (w 0x1a6c34383fd0a2a 0x434e80150d52 0x1c349801b0d4a 0x9a003c0170002) (w 0x13fc0338397071e 0x148c25d84a7095e 0xfe42eb817512b6 0x187c40280b70b32)) (q (w 0x192408f844b0ffa 0x1a4434f89310c96 0x1a54040802f0026 0x1aa428a81130d42) (w 0x9941398699002a 0x1a4c0a982750d0a 0x4e000869d04da 0x1cc05180a70125))))) (q (q (q (q (w 0x3bc0cb86731212 0x15e430f80850186 0x1a4401a82810536 0x1c6c32c86550c92) (w 0x1a7c498844b0a26 0x1a4c08986a10042 0x1a1c1fe80770d3a 0x1a6400a86a90d36)) (q (w 0x97c34d80130002 0x1a14136826504e6 0x6c003800104ea 0x1a9c00086a50d32) (w 0x7c34e40078002 0x434c80150d52 0x434286a7000e 0x192442085128027))) (q (q (w 0x1d2200bc8010ff2 0x1374009815f11de 0x4e0008699000e 0x1a440548299002d) (w 0x24cc02f88b9103e 0x58c391830f0236 0x1c26e80150d52 0x434c80130d0e)) (q (w 0x1a7c00686a6802f 0x1aa43508017001b 0x1a1c0038699002a 0x206200bc0010026) (w 0x14da00dc00108be 0x8dc4028157110e 0xa6442085130c92 0x13740b1830f0036)))) (q (q (q (w 0x5c34d83fd000e 0x5435480130d0e 0x1a8400680010d32 0x1c34c80150d52) (w 0x1e00080130d0e 0x1b6c3278303032d 0x2d2006c11300be 0x3a009c171008e)) (q (w 0x574032839105ea 0x28408581030ce6 0xe7429681130d42 0x1a9c00680130d22) (w 0x117404740138002 0x1a140518060802f 0x3dc00b86930026 0x1c1d9800d0226))) (q (q (w 0x21a009c0010d36 0x19cc0378065027e 0x40c087808901e2 0x2340d180c50122) (w 0x243c125828f04da 0x240b880470d26 0x1a1c20286970d22 0x3400580110026)) (q (w 0x145426e83b30d36 0xf0c00080070d4e 0x20fc098400b800e 0x1134007801902ce) (w 0x4140608349001a 0x24fc08985cd0a86 0x4003800b0d52 0x174073890a8017)))))) (q (q (q (q (q (w 0x1a8434a83dd00ce 0x254002400d8002 0x1a1406c80610076 0x259434384af001a) (w 0x2284136813b10fe 0x1a8434a80090d26 0x1ff432a85630b96 0x1b432488050c3e)) (q (w 0x112c289864b0c2e 0x1600086a70a2a 0x1a4c13682d30231 0x8844628043002e) (w 0x145419e80050d22 0x112c35384dd0d42 0x19542b1858d0d3a 0x201430f864b0ffa))) (q (q (w 0x1a6c06e85130c92 0xf2002c0010766 0x14354804f089a 0x1c1d9869b073a) (w 0x4005869f0226 0x912002c0070786 0x12a42c3826d102e 0x1d411a869d1082)) (q (w 0x400286a50d4e 0xc097400982e2 0x210425485130c96 0x42434981a30d3a) (w 0x5c400486a9033a 0x1a9c00286a502c6 0x12a434e40038002 0x1a8434a84bd036e)))) (q (q (q (w 0xffc34f86a70d4a 0x2600080050006 0x12a40f18095025d 0x14352869d04da) (w 0x144c32580010d4e 0x78c04a806a8017 0x9d434e87fd0952 0x2c34980390d0a)) (q (w 0x158c32586a50d4e 0xc1ff85130caa 0x400486a9000a 0x18408387488007) (w 0x23140db86870976 0x201409680f90d52 0x9d432486930d0a 0x12a40dc85130016))) (q (q (w 0x1a540b1869d1082 0x1a9c00286a50d42 0x40018691000e 0x7441a1807a8013) (w 0x12f432181d70bda 0x1a8434a81b50a2a 0x194411080010d4e 0x201430f86550b1a)) (q (w 0x262006c5130c92 0x3e4096868504ea 0x1aa4353800b0d26 0x2434f83ff001a) (w 0x1a9434d80030d22 0xf0c0008007000a 0x82c0ef4003800e 0x144c349864b0dee))))) (q (q (q (q (w 0xc34e8489015a 0x16000869b0d4e 0x1a9c00280510d49 0x802002c0030002) (w 0x1274072836705ce 0x1674329860d0aca 0x1342b685810ab2 0x15bc32587fd029a)) (q (w 0x1a840a486550ac6 0x141fe89530002 0x12242898649100a 0x2e402440078006) (w 0x6140cb886b02ae 0xbf41a6801d004a 0x14841fe80070d12 0x4f42df8029095e))) (q (q (w 0x159434a80ad03be 0x219c32488050c2e 0x1342cc85d5000a 0x19542b1856f0d42) (w 0x192c3fe814d0292 0xc34e84890a26 0x8d400080150d52 0x19744a4800e800f)) (q (w 0x1a4c343812310d2 0x8c3fd809504be 0x1c348882f10ee 0x1435088670d0a) (w 0x19542b1858d0292 0x1924402864b0ffa 0xc34e84890a26 0x434c80150d52)))) (q (w 0x12003c0010d4e 0x1a72003c0070786 0x144c35086950062 0x1400180070916) (w 0x1a9c00080150d52 0x141e180010d32 0x6e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h60 h64 h76 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1206,Z2398,Z3749⟩,⟨Z403,Z1553,(R u60 Z2652 60),Z3911⟩,⟨Z763,(R u100 Z1751 100),Z2909,Z3991⟩,⟨Z1002,Z2011,Z3500,(R Z4077 u126 126)⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1239 57),Z2421,Z3786⟩,⟨(R Z481 u42 42),Z1579,(R u37 (R u21 Z2720 21) 37),(R Z3934 u76 76)⟩,⟨Z797,(R u100 Z1851 100),Z3178,(R Z4014 u126 126)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2056 100),Z3551,(R Z4100 u126 126)⟩⟩,⟨⟨(R u1 Z102 1),Z1384,(R Z2482 u108 108),Z3835⟩,⟨Z558,Z1605,Z2813,(R Z3953 u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R (R Z3263 u123 123) u125 125),(R Z4036 u90 90)⟩,⟨(R u85 Z1104 85),(R (R Z2221 u108 108) u123 123),Z3613,(R Z4139 u126 126)⟩⟩,⟨⟨(R u100 Z180 100),Z1501,(R Z2615 u59 59),Z3876⟩,⟨(R Z666 u69 69),Z1653,Z2863,Z3972⟩,⟨Z946,Z1957,Z3337,(R Z4057 u114 114)⟩,⟨(R u85 Z1166 85),Z2345,Z3663,(R Z4159 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1216,Z2404,Z3757⟩,⟨(R u1 Z408 1),Z1560,(R u60 Z2662 60),(R Z3920 u76 76)⟩,⟨Z781,(R Z1787 u36 36),(R u57 Z2924 57),Z3999⟩,⟨(R Z1015 u28 28),(R Z2032 u36 36),Z3510,Z4085⟩⟩,⟨⟨(R u65 Z63 65),Z1294,Z2427,Z3793⟩,⟨Z512,Z1585,Z2764,(R Z3939 u76 76)⟩,⟨Z817,(R (R u100 Z1866 100) u108 108),(R Z3183 u58 58),Z4020⟩,⟨(R u85 Z1065 85),(R u57 Z2083 57),Z3568,(R Z4125 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1391 u89 89) u123 123),(R Z2487 u108 108),Z3858⟩,⟨(R Z563 u76 76),(R (R Z1629 u28 28) u64 64),Z2824,Z3957⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),Z3310,(R (R Z4042 u90 90) u114 114)⟩,⟨(R u21 Z1130 21),Z2276,Z3617,(R Z4143 u114 114)⟩⟩,⟨⟨Z262,Z1511,Z2630,Z3881⟩,⟨Z687,Z1657,(R Z2881 u64 64),Z3976⟩,⟨Z959,(R u37 Z1961 37),Z3395,Z4061⟩,⟨(R u85 Z1171 85),Z2359,Z3670,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,Z2412,Z3767⟩,⟨(R u65 Z443 65),Z1565,Z2680,(R Z3924 u76 76)⟩,⟨Z786,(R u100 Z1800 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4003⟩,⟨Z1032,(R u100 Z2044 100),Z3519,Z4089⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1312 u28 28) u58 58),(R u44 Z2436 44),Z3817⟩,⟨Z522,Z1591,Z2771,Z3943⟩,⟨(R Z824 u76 76),(R u37 Z1873 37),(R (R Z3232 u59 59) u64 64),(R Z4026 u114 114)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3574,Z4129⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1446 u76 76) u90 90) u124 124),Z2554,Z3862⟩,⟨(R Z586 u28 28),Z1637,Z2838,Z3962⟩,⟨Z906,(R u37 Z1910 37),Z3317,(R Z4046 u90 90)⟩,⟨(R u21 Z1141 21),Z2299,Z3635,Z4148⟩⟩,⟨⟨Z288,Z1516,(R Z2643 u113 113),Z3886⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),Z2893,Z3982⟩,⟨Z971,(R u37 Z1972 37),Z3437,Z4066⟩,⟨Z1192,Z2370,Z3701,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1226,Z2416,Z3778⟩,⟨Z465,Z1572,Z2700,(R Z3930 u76 76)⟩,⟨Z791,Z1817,(R u57 Z3112 57),Z4008⟩,⟨Z1039,(R u100 Z2050 100),Z3525,Z4094⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1364 u28 28) u59 59),(R Z2459 u64 64),Z3826⟩,⟨Z554,Z1597,(R (R Z2804 u114 114) u126 126),Z3947⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R (R Z3258 u123 123) u125 125),(R Z4032 u126 126)⟩,⟨(R u21 Z1080 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3579,Z4134⟩⟩,⟨⟨Z155,(R u85 Z1475 85),(R Z2565 u58 58),Z3868⟩,⟨Z645,Z1644,Z2856,Z3966⟩,⟨Z941,(R u101 Z1932 101),Z3325,Z4051⟩,⟨(R u21 Z1145 21),Z2329,Z3645,Z4153⟩⟩,⟨⟨Z376,Z1529,Z2647,(R Z3901 u90 90)⟩,⟨Z746,(R u101 (R u65 Z1698 65) 101),Z2904,Z3986⟩,⟨Z984,(R u101 Z1996 101),Z3467,Z4072⟩,⟨Z1199,Z2390,Z3737,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1213,Z2399,Z3752⟩,⟨Z404,Z1556,(R u60 Z2656 60),Z3913⟩,⟨Z777,(R u106 (R u100 Z1753 100) 106),Z2910,Z3992⟩,⟨(R Z1011 u28 28),Z2019,Z3501,Z4078⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1242 57),Z2424,Z3787⟩,⟨(R u106 Z492 106),Z1580,(R u101 (R u85 Z2736 85) 101),(R Z3935 u76 76)⟩,⟨Z806,(R u100 Z1854 100),(R (R Z3179 u58 58) u64 64),Z4015⟩,⟨(R u85 Z1060 85),Z2057,Z3563,Z4101⟩⟩,⟨⟨(R u1 Z103 1),(R Z1388 u89 89),(R Z2483 u108 108),Z3840⟩,⟨(R Z559 u76 76),Z1606,Z2814,Z3954⟩,⟨Z883,(R u101 Z1896 101),Z3298,(R Z4037 u90 90)⟩,⟨(R u85 Z1106 85),(R u60 (R u44 Z2229 44) 60),Z3614,Z4140⟩⟩,⟨⟨(R u100 Z183 100),Z1504,(R Z2616 u59 59),Z3878⟩,⟨Z671,Z1654,Z2866,(R Z3973 u114 114)⟩,⟨Z954,Z1958,Z3339,Z4058⟩,⟨(R u85 Z1167 85),Z2349,Z3665,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1217,Z2406,Z3759⟩,⟨(R u1 Z415 1),Z1561,(R u60 Z2665 60),(R Z3921 u76 76)⟩,⟨Z782,(R u100 Z1796 100),(R u57 Z2925 57),Z4000⟩,⟨Z1021,(R Z2033 u36 36),Z3512,Z4086⟩⟩,⟨⟨(R u65 Z64 65),Z1305,Z2432,Z3794⟩,⟨Z515,Z1586,Z2767,Z3940⟩,⟨Z818,(R (R u100 Z1868 100) u108 108),(R (R Z3184 u58 58) u64 64),Z4021⟩,⟨(R u85 Z1066 85),(R Z2086 u42 42),Z3569,Z4126⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1393 u89 89) u123 123),(R u57 Z2490 57),Z3859⟩,⟨(R u44 Z569 44),(R (R Z1631 u28 28) u64 64),Z2826,(R Z3959 u126 126)⟩,⟨Z899,Z1905,(R (R Z3312 u124 124) u126 126),(R Z4043 u90 90)⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3619,(R Z4144 u114 114)⟩⟩,⟨⟨(R Z272 u5 5),Z1512,Z2639,Z3882⟩,⟨Z689,Z1658,(R Z2885 u64 64),Z3977⟩,⟨Z962,(R u37 Z1969 37),Z3399,(R Z4063 u126 126)⟩,⟨Z1182,(R u106 Z2362 106),Z3677,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,Z2413,Z3774⟩,⟨(R (R Z455 u89 89) u105 105),Z1566,(R u100 Z2683 100),(R Z3925 u76 76)⟩,⟨Z787,(R u100 Z1801 100),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4004⟩,⟨Z1036,Z2045,Z3521,Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1314 u28 28) u58 58),Z2439,Z3820⟩,⟨Z531,Z1592,Z2776,(R Z3944 u90 90)⟩,⟨(R Z825 u76 76),(R u37 Z1879 37),(R (R Z3233 u59 59) u64 64),Z4027⟩,⟨Z1076,Z2170,Z3575,(R Z4131 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),Z2560,Z3863⟩,⟨Z618,Z1638,Z2840,Z3963⟩,⟨Z921,(R u37 Z1911 37),Z3318,(R (R Z4048 u90 90) u126 126)⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3639,Z4149⟩⟩,⟨⟨Z305,Z1518,(R (R Z2644 u113 113) u123 123),(R Z3895 u76 76)⟩,⟨Z720,(R u37 (R u1 Z1677 1) 37),Z2894,(R Z3983 u90 90)⟩,⟨Z972,(R u101 Z1985 101),Z3439,Z4069⟩,⟨Z1194,(R u106 Z2373 106),Z3703,Z1194⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1227,Z2417,Z3780⟩,⟨Z471,Z1573,(R u37 (R u21 Z2710 21) 37),(R Z3931 u76 76)⟩,⟨Z793,(R u100 Z1847 100),(R u57 Z3117 57),Z4009⟩,⟨Z1040,Z2051,Z3540,Z4095⟩⟩,⟨⟨Z88,(R (R Z1365 u28 28) u59 59),Z2463,Z3829⟩,⟨Z555,Z1598,Z2806,Z3948⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R (R Z3259 u123 123) u125 125),Z4033⟩,⟨(R u21 Z1081 21),(R (R Z2218 u105 105) u108 108),Z3596,Z4135⟩⟩,⟨⟨Z158,(R u85 Z1481 85),(R Z2566 u58 58),Z3873⟩,⟨Z648,Z1646,Z2858,Z3967⟩,⟨Z943,(R u101 Z1933 101),Z3327,Z4052⟩,⟨Z1154,Z2332,Z3649,Z4154⟩⟩,⟨⟨Z377,Z1540,Z2648,Z3905⟩,⟨Z747,Z1712,Z2906,Z3987⟩,⟨Z985,(R u101 Z1998 101),Z3491,Z4073⟩,⟨Z1202,Z2391,Z3742,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1214,Z2401,Z3753⟩,⟨Z405,Z1557,(R u60 Z2658 60),(R Z3918 u76 76)⟩,⟨Z778,(R u106 Z1756 106),Z2911,Z3997⟩,⟨(R Z1013 u28 28),Z2021,Z3508,Z4083⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1245 57),Z2425,Z3789⟩,⟨(R u106 Z503 106),Z1583,(R u101 (R u85 Z2742 85) 101),(R Z3936 u76 76)⟩,⟨Z807,(R u100 Z1857 100),(R (R Z3180 u58 58) u64 64),Z4016⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3564,Z4102⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1389 u89 89) u123 123),(R Z2484 u108 108),Z3841⟩,⟨(R Z560 u76 76),Z1608,Z2815,Z3955⟩,⟨Z894,(R u101 Z1898 101),Z3299,(R Z4040 u90 90)⟩,⟨(R u85 Z1109 85),(R u60 (R u44 Z2233 44) 60),Z3615,(R Z4141 u114 114)⟩⟩,⟨⟨(R u100 Z186 100),Z1507,(R Z2618 u59 59),Z3879⟩,⟨Z672,Z1655,Z2872,Z3974⟩,⟨Z956,(R u37 Z1959 37),Z3341,Z4059⟩,⟨(R u85 Z1168 85),(R Z2351 u42 42),Z3666,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1219,Z2409,Z3762⟩,⟨Z429,Z1562,(R Z2670 u36 36),(R Z3922 u76 76)⟩,⟨Z783,(R u100 Z1797 100),(R u57 Z2926 57),(R Z4001 u114 114)⟩,⟨Z1023,(R u100 Z2042 100),Z3515,(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1310 u28 28) u58 58),Z2434,Z3797⟩,⟨Z518,Z1588,Z2768,Z3941⟩,⟨Z819,(R (R u100 Z1869 100) u108 108),Z3211,Z4024⟩,⟨(R u85 Z1068 85),(R u122 (R u106 Z2162 106) 122),Z3570,Z4127⟩⟩,⟨⟨(R u65 Z118 65),Z1425,Z2511,Z3860⟩,⟨(R u44 Z572 44),(R (R Z1632 u28 28) u64 64),Z2829,Z3960⟩,⟨Z901,(R u37 Z1906 37),(R (R Z3313 u124 124) u126 126),(R Z4044 u90 90)⟩,⟨(R u21 Z1133 21),(R u37 Z2281 37),Z3620,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨Z286,Z1513,(R (R Z2641 u113 113) u123 123),Z3883⟩,⟨Z690,Z1659,Z2886,(R Z3979 u126 126)⟩,⟨Z967,(R u37 Z1970 37),Z3410,Z4064⟩,⟨Z1189,(R u106 Z2366 106),Z3689,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,Z2414,Z3775⟩,⟨Z459,Z1569,(R u100 Z2692 100),(R Z3926 u76 76)⟩,⟨Z788,Z1808,(R u57 Z3106 57),Z4006⟩,⟨Z1037,(R u100 Z2048 100),Z3522,Z4092⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R u44 Z2442 44),Z3823⟩,⟨Z550,Z1595,Z2795,Z3945⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),(R (R Z3234 u59 59) u64 64),Z4029⟩,⟨(R u21 Z1077 21),(R Z2196 u59 59),Z3577,Z4132⟩⟩,⟨⟨Z141,(R u21 Z1452 21),(R Z2562 u58 58),Z3864⟩,⟨Z621,Z1640,Z2849,(R Z3964 u90 90)⟩,⟨(R (R Z934 u90 90) u114 114),(R u37 Z1913 37),Z3321,(R Z4049 u90 90)⟩,⟨(R u21 Z1143 21),(R u101 Z2317 101),Z3641,Z4150⟩⟩,⟨⟨(R Z347 u69 69),Z1519,(R Z2645 u123 123),Z3898⟩,⟨Z723,(R u37 (R u1 Z1678 1) 37),Z2896,(R Z3984 u90 90)⟩,⟨Z982,(R u101 Z1987 101),Z3456,Z4070⟩,⟨Z1195,Z2382,Z3722,Z1195⟩⟩⟩,⟨⟨⟨Z35,Z1228,Z2418,Z3783⟩,⟨Z473,Z1574,(R u37 (R u21 Z2716 21) 37),(R (R Z3932 u76 76) u114 114)⟩,⟨Z794,(R u100 Z1848 100),(R u57 Z3118 57),Z4010⟩,⟨Z1041,(R u100 Z2054 100),Z3545,Z4096⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1366 u28 28) u59 59),Z2464,Z3830⟩,⟨Z556,Z1599,Z2811,Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),(R (R Z3260 u123 123) u125 125),(R Z4034 u90 90)⟩,⟨(R u21 Z1083 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3608,Z4136⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1496 u89 89) u125 125),(R Z2567 u58 58),Z3874⟩,⟨Z651,Z1649,Z2859,Z3968⟩,⟨Z944,(R u101 Z1934 101),Z3328,Z4055⟩,⟨(R u85 Z1156 85),Z2339,Z3651,Z4155⟩⟩,⟨⟨Z378,(R (R Z1548 u90 90) u126 126),(R u60 Z2649 60),Z3908⟩,⟨Z751,(R (R Z1734 u36 36) u42 42),Z2907,Z3988⟩,⟨Z988,(R u101 Z2000 101),Z3495,Z4074⟩,⟨Z1204,Z2392,Z3745,Z1204⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,Z2402,Z3756⟩,⟨Z406,Z1559,Z2660,(R Z3919 u76 76)⟩,⟨Z780,Z1765,(R u57 Z2923 57),Z3998⟩,⟨(R Z1014 u28 28),Z2031,Z3509,Z4084⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1251 57),Z2426,Z3792⟩,⟨(R (R Z506 u76 76) u90 90),Z1584,Z2753,(R (R Z3938 u76 76) u126 126)⟩,⟨Z813,(R (R u100 Z1865 100) u108 108),(R (R Z3181 u58 58) u64 64),Z4018⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3566,Z4124⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1390 u89 89) u123 123),(R Z2486 u108 108),Z3854⟩,⟨(R Z561 u76 76),(R (R Z1628 u28 28) u64 64),Z2823,Z3956⟩,⟨Z896,(R u101 Z1901 101),Z3300,(R Z4041 u90 90)⟩,⟨(R u85 Z1111 85),(R u60 (R u44 Z2242 44) 60),Z3616,(R Z4142 u114 114)⟩⟩,⟨⟨(R Z188 u76 76),Z1510,(R Z2619 u59 59),Z3880⟩,⟨Z684,Z1656,(R Z2880 u64 64),Z3975⟩,⟨Z957,(R u37 Z1960 37),Z3375,Z4060⟩,⟨(R u85 Z1170 85),(R u106 Z2356 106),Z3668,(R Z4163 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,Z2411,Z3763⟩,⟨(R u65 Z434 65),Z1563,(R u100 Z2679 100),(R (R Z3923 u76 76) u90 90)⟩,⟨Z785,(R u100 Z1799 100),(R u57 Z2927 57),(R Z4002 u114 114)⟩,⟨Z1029,(R u100 Z2043 100),Z3517,(R Z4088 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1311 u28 28) u58 58),Z2435,Z3816⟩,⟨Z520,Z1589,Z2770,Z3942⟩,⟨Z823,(R (R u100 Z1870 100) u108 108),Z3231,Z4025⟩,⟨(R u85 Z1073 85),(R u122 (R u106 Z2163 106) 122),Z3572,Z4128⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1443 u76 76) u90 90) u124 124),Z2542,Z3861⟩,⟨(R u44 Z578 44),Z1634,Z2837,Z3961⟩,⟨Z903,(R u37 Z1907 37),(R (R Z3316 u124 124) u126 126),(R Z4045 u90 90)⟩,⟨(R u21 Z1140 21),(R u37 Z2287 37),Z3632,(R Z4147 u114 114)⟩⟩,⟨⟨Z287,Z1515,(R (R Z2642 u113 113) u123 123),Z3884⟩,⟨Z694,(R u37 (R u1 Z1666 1) 37),Z2890,Z3980⟩,⟨Z970,(R u37 Z1971 37),Z3412,Z4065⟩,⟨Z1191,(R u106 Z2368 106),Z3690,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,Z2415,Z3776⟩,⟨Z462,Z1571,(R (R Z2695 u114 114) u124 124),(R Z3927 u76 76)⟩,⟨Z789,Z1811,(R u57 Z3111 57),Z4007⟩,⟨Z1038,(R u100 Z2049 100),Z3524,Z4093⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1363 u28 28) u59 59),(R u44 Z2448 44),Z3825⟩,⟨Z551,Z1596,(R (R Z2801 u114 114) u126 126),Z3946⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R (R Z3236 u59 59) u64 64),Z4030⟩,⟨(R u21 Z1078 21),Z2214,Z3578,(R Z4133 u114 114)⟩⟩,⟨⟨Z149,Z1470,(R Z2563 u58 58),Z3866⟩,⟨Z622,Z1641,Z2855,Z3965⟩,⟨Z936,Z1931,Z3322,Z4050⟩,⟨(R u21 Z1144 21),(R (R Z2325 u105 105) u125 125),Z3642,(R Z4152 u126 126)⟩⟩,⟨⟨(R Z352 u69 69),Z1520,(R (R Z2646 u113 113) u123 123),Z3899⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),Z2903,Z3985⟩,⟨Z983,(R u101 Z1995 101),Z3465,(R Z4071 u114 114)⟩,⟨Z1197,Z2385,Z3724,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1231,Z2420,Z3784⟩,⟨Z476,Z1577,(R u37 (R u21 Z2719 21) 37),(R Z3933 u76 76)⟩,⟨Z796,(R u100 Z1850 100),(R u57 Z3124 57),(R Z4013 u126 126)⟩,⟨(R u21 Z1044 21),(R u100 Z2055 100),Z3550,(R Z4099 u126 126)⟩⟩,⟨⟨(R u1 Z92 1),Z1373,Z2465,Z3833⟩,⟨Z557,Z1603,Z2812,Z3952⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R Z3261 u125 125),(R Z4035 u90 90)⟩,⟨(R u21 Z1085 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3610,Z4137⟩⟩,⟨⟨(R u100 Z177 100),Z1500,Z2594,Z3875⟩,⟨(R Z665 u69 69),Z1651,Z2860,Z3971⟩,⟨Z945,(R u101 Z1939 101),Z3331,Z4056⟩,⟨(R u85 Z1159 85),Z2343,Z3661,(R Z4158 u126 126)⟩⟩,⟨⟨Z402,(R (R Z1551 u90 90) u126 126),Z2651,Z3909⟩,⟨Z762,(R u106 (R u100 Z1749 100) 106),Z2908,Z3990⟩,⟨Z989,Z2009,Z3498,Z4075⟩,⟨Z1205,Z2394,Z3746,Z1205⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
