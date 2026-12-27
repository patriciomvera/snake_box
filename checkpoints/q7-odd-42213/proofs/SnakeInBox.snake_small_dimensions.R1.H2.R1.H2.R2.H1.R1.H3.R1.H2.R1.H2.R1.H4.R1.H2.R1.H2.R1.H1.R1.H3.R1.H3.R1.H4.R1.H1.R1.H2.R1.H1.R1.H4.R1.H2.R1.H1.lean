import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (lf 10994736881380318609442) (lf 6107619411) (lf 8389599349)) (node (node (lf 7379454317793297612932) (lf 136350717116456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1482805) (lf 53332690001951) (lf 17114718431)) (node (node (lf 10256524826167014998022) (lf 14362173526) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 17114194079) (lf 62129454243881) (lf 3178813)) (node (lf 35736342700049) (lf 1679555) (lf 1957999) (lf 3408241))) (node (node (node (lf 4630683653) (lf 15771861020) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 52232641372183) (lf 2040055)) (node (node (lf 44533509398541) (lf 139650057355316) (lf 44533509398541) (lf 44533509398541)) (lf 4362510377) (lf 53332690051105) (lf 3187075)) (node (node (lf 10268876937) (lf 15772450916) (lf 10268876937) (lf 10268876937)) (lf 55530236715013) (lf 128108608659657) (lf 3408201)) (node (lf 55528894275589) (lf 15906513101) (lf 140203773452495) (lf 3375485))) (node (node (node (lf 2617434119) (lf 15771877406) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 2040033) (lf 17114833147)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 12685107379) (lf 59930162274341) (lf 3277079)) (node (node (lf 33537050976269) (lf 16913358972) (lf 33537050976269) (lf 33537050976269)) (lf 56630687948871) (lf 9150666052579048063176) (lf 3473751)) (node (lf 11745435815) (lf 7449731087) (lf 141303419363505) (lf 86871082516496))) (node (node (node (lf 40134925950981) (lf 1925155) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849681) (lf 53332555702301) (lf 139104127525053)) (node (node (lf 86321931657349) (lf 16913031292) (lf 86321931657349) (lf 86321931657349)) (lf 95507501207548606221221916) (lf 108203214782563847118798886) (lf 3424553)) (node (lf 14966579343) (lf 12101532530700077023240) (lf 62129722662957) (lf 3391845)) (node (lf 97318121824421) (lf 62128917192777) (lf 1007715) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 10469269532) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 1728659) (lf 8389566517)) (node (node (lf 95118293082253) (lf 12080144436) (lf 95118293082253) (lf 95118293082253)) (lf 93091568025196665124454420) (lf 52232909938719) (lf 141304359002337)) (node (node (lf 14429659287) (lf 138552827412566) (lf 14429659287) (lf 14429659287)) (lf 1441187618913386528) (lf 66528037642341) (lf 3440961)) (node (lf 88521357631641) (lf 1794255) (lf 69826572574799) (lf 3359091))) (node (node (node (lf 11074084997) (lf 10603487262) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 12618104419007622332438) (lf 2023655)) (node (node (lf 7674638247921714299016) (lf 14362001472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120606761) (lf 12986944728738600452128) (lf 3293443)) (node (node (lf 50029859676187) (lf 139653278580836) (lf 50029859676187) (lf 50029859676187)) (lf 15369576645) (lf 132506789404841) (lf 3162443)) (node (lf 99517145063557) (lf 13758931085) (lf 1974385) (lf 3473789))) (node (node (node (lf 11208302727) (lf 139648580960286) (lf 11208302727) (lf 11208302727)) (lf 1958063) (lf 2039961) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 2056379) (lf 107598678076773038304034852) (lf 3162395)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 127007486173319) (lf 1925227) (lf 3195229)) (node (lf 15503532199) (lf 16040730831) (lf 9445818464107210014928) (lf 9664200720))) (node (node (node (lf 84122371432583) (lf 17046683683) (lf 84122371432583) (lf 84122371432583)) (lf 132503030800529) (lf 12839492372788972978204) (lf 1139548160517701820)) (node (node (lf 10268876933) (lf 123158724870216) (lf 10268876933) (lf 10268876933)) (lf 103915996946589) (lf 127008828350631) (lf 3309867)) (node (lf 53328528793629) (lf 110514274869385) (lf 68726792429613) (lf 3359079)) (node (lf 128104984289445) (lf 101553310987325458780586000) (lf 679987) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 14832787605) (lf 8121147495)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (lf 103366241173652) (lf 140202699612375) (lf 141304224751857)) (node (node (lf 14429708439) (lf 15033262176) (lf 14429708439) (lf 14429708439)) (lf 680003) (lf 66527500738601) (lf 3547567)) (node (lf 1008894837821505688) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 3408249))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 9076798001593970114710) (lf 17249018089)) (node (node (lf 1204243) (lf 876608) (lf 1204243) (lf 1204243)) (lf 8120705049) (lf 17248821457) (lf 3449251)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 15369543813) (lf 132506789388489) (lf 3293515)) (node (lf 125905692565637) (lf 5436465223) (lf 62129722499121) (lf 3383707))) (node (node (node (lf 11208417415) (lf 548899) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 1117015867253129368) (lf 14020088513050675347516)) (node (node (lf 29139004465157) (lf 1925187) (lf 29139004465157) (lf 29139004465157)) (lf 68723570860061) (lf 1062977070778040516) (lf 3522845)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 8486466154191170060422) (lf 1007723) (lf 3408225)) (node (lf 1035923583082487942) (lf 8781650092566125265038) (lf 9445818464106941382832) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (lf 1466419) (lf 16980353229) (lf 1720444884832141422)) (node (node (lf 12147990677) (lf 15772221512) (lf 12147990677) (lf 12147990677)) (lf 851282596235411612) (lf 9076870068535266164902) (lf 3326257)) (node (lf 53328528793617) (lf 128106595147913) (lf 132507057823949) (lf 3506535)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 2023635) (lf 109961363914776)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 120960373522580) (lf 7986798679)) (node (node (lf 927837191354310790) (lf 15772057652) (lf 927837191354310790) (lf 927837191354310790)) (lf 1466535) (lf 9371954918371161194654) (lf 1157564759124410592)) (node (node (lf 10330320810210796666888) (lf 138553498501216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1728707) (lf 62129453998121) (lf 3342661)) (node (lf 417827) (lf 6241755205) (lf 132507192058063) (lf 3506553))) (node (node (node (lf 1543577607) (lf 123155906297886) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 1761433) (lf 8389615707)) (node (node (lf 5570224147) (lf 16912449600) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 106993846205060452603936802) (lf 3326223)) (node (node (lf 1286173) (lf 16108052592) (lf 1286173) (lf 1286173)) (lf 56630151028807) (lf 136905372803273) (lf 3211601)) (node (lf 1026919682362613892) (lf 6375989319) (lf 13577312604388730732592) (lf 3506559))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 68725987057755) (lf 141304224768189)) (node (node (lf 10268876947) (lf 16107724912) (lf 10268876947) (lf 10268876947)) (lf 68723839311917) (lf 1062977070777794724) (lf 3211559)) (node (lf 10551960966121102950414) (lf 44535120437257) (lf 2056427) (lf 3514795)) (node (lf 2751766537) (lf 62128917192783) (lf 958547) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 125355600674856) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 53332690034775) (lf 17249067259)) (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 17114292383) (lf 66527500755045) (lf 3522869)) (node (lf 53328528777241) (lf 15638012041) (lf 139104127590573) (lf 3211631)) (node (lf 368675) (lf 132506252353681) (lf 1859795) (lf 126454038577176))))) (node (node (node (node (node (lf 286727) (lf 138548666662936) (lf 286727) (lf 286727)) (lf 1433773) (lf 5839151123) (lf 8121131109)) (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (lf 3557187621) (lf 69825498701903) (lf 9445881521099734106334)) (node (node (lf 10268893331) (lf 15772336214) (lf 10268893331) (lf 10268893331)) (lf 139650460401822) (lf 66527500755017) (lf 3350935)) (node (lf 53328528744465) (lf 1794253) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 12618104422856248672326) (lf 17114783975)) (node (node (lf 82209907429036952849055752) (lf 548928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362510361) (lf 53332689952801) (lf 3195139)) (node (node (lf 720660063086346376) (lf 131956697071716) (lf 720660063086346376) (lf 720660063086346376)) (lf 11953832472922519257092) (lf 128108608659625) (lf 3424585)) (node (lf 99517413531813) (lf 14027432077) (lf 8855513644349823500462) (lf 3391869))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 1433767) (lf 1843353) (lf 16980599003)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 12685107355) (lf 107598678076773038304280644) (lf 3375385)) (node (node (lf 85837127663781805736230924) (lf 17046683755) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 56630687883271) (lf 8855486620552901755048) (lf 3490135)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 141303419347121) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 97318390276241) (lf 68725987057693) (lf 1153060609606910172)) (node (node (lf 99516339658901) (lf 17046683715) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665309) (lf 108203214755541699262988326) (lf 3162411)) (node (lf 1318945) (lf 12101532530700077006856) (lf 68727060930637) (lf 3424613)) (node (lf 128104984289447) (lf 53331750363153) (lf 1007699) (lf 86871619387416)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 14430134419) (lf 7852564533)) (node (node (lf 112710479126669) (lf 13087703092) (lf 112710479126669) (lf 112710479126669)) (lf 103915996995749) (lf 69825364418639) (lf 141304358969585)) (node (node (lf 10671546515) (lf 139652339056726) (lf 10671546515) (lf 10671546515)) (lf 1597507) (lf 62129454227529) (lf 3473729)) (node (lf 88521357631633) (lf 1925327) (lf 69826572574767) (lf 3391859))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 12618104422856248573974) (lf 2023639)) (node (node (lf 7674638256168252850316) (lf 15033172032) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8120606745) (lf 1585320401457250336) (lf 3326211)) (node (node (lf 32437673615379) (lf 15435915366) (lf 32437673615379) (lf 32437673615379)) (lf 13490495621) (lf 136904835915945) (lf 3195211)) (node (lf 125906229469349) (lf 15906611405) (lf 62129856913489) (lf 3506557))) (node (node (node (lf 13355786375) (lf 11274616867) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 15101141145) (lf 2072701)) (node (node (lf 29139004465171) (lf 15302418532) (lf 29139004465171) (lf 29139004465171)) (lf 1548349) (lf 130307766132901) (lf 3277083)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127008023044231) (lf 893035) (lf 3277149)) (node (lf 127004935774343) (lf 16040714439) (lf 9445818464107210014896) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 98967321215016) (lf 92918464454791) (lf 92918464454791)) (lf 797232803100295312) (lf 16980353243) (lf 1153060608667254972)) (node (node (lf 12147957909) (lf 125357748158536) (lf 12147957909) (lf 12147957909)) (lf 139100905971885) (lf 9076870068535266394310) (lf 3326251)) (node (lf 35736342749209) (lf 14027399367) (lf 110016382146554406048989228) (lf 3408231)) (node (lf 128104984289417) (lf 101553901283135817486237712) (lf 111830139851395718072385586) (lf 10201071640)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 14161584277) (lf 8121147479)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 99517749035156) (lf 140202699579599) (lf 141304224751841)) (node (node (lf 14429642887) (lf 15772418144) (lf 14429642887) (lf 14429642887)) (lf 811075) (lf 57731139051561) (lf 3178821)) (node (lf 1008894837821505680) (lf 5436448837) (lf 110621361578709332567638062) (lf 3424633))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 1843415) (lf 140754200477928)) (node (node (lf 1543675923) (lf 1925184) (lf 1543675923) (lf 1543675923)) (lf 8120508441) (lf 17248821409) (lf 3547567)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 8412634141899923931268) (lf 132506789388457) (lf 3342667)) (node (lf 125906229436549) (lf 6376005711) (lf 13577312605488510992464) (lf 3408255))) (node (node (node (lf 13355901063) (lf 1597475) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 8255152219) (lf 14020088513050675216444)) (node (node (lf 10182728842672787832836) (lf 1597547) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35738221977629) (lf 1062977070778040484) (lf 3359007)) (node (lf 52229017165847) (lf 1646665) (lf 1941739) (lf 3440993)) (node (lf 1384489) (lf 1712209) (lf 9445818463007429755056) (lf 125353990062096))) (node (node (node (lf 92918464454789) (lf 109962437656616) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 16980353181) (lf 1720444884832141406)) (node (node (lf 12147925125) (lf 131954818023496) (lf 12147925125) (lf 12147925125)) (lf 1135011022429847708) (lf 9076870067985174806694) (lf 3375413)) (node (lf 53330676293663) (lf 15638012101) (lf 132507057823917) (lf 3178861)) (node (lf 1044928033423917192) (lf 132505178579145) (lf 2023603) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 1761367) (lf 17114800375)) (node (node (lf 26939175854089) (lf 131953475846196) (lf 26939175854089) (lf 26939175854089)) (lf 1466519) (lf 9371954918370892693662) (lf 1157564759124345056)) (node (node (lf 10268893333) (lf 139653010145376) (lf 10268893333) (lf 10268893333)) (lf 1859779) (lf 66527500509225) (lf 3162439)) (node (lf 811043) (lf 7315497029) (lf 132507192058031) (lf 3539321))) (node (node (node (lf 2617319431) (lf 125354929586206) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 16711950551) (lf 8389615675)) (node (node (lf 82814444134824463330082835) (lf 17046683712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094124083) (lf 15504023779) (lf 3375377)) (node (node (lf 51129237069845) (lf 16643981419) (lf 51129237069845) (lf 51129237069845)) (lf 56630687899719) (lf 136905372803241) (lf 3359063)) (node (lf 1026919682631049348) (lf 7449731143) (lf 141303419363565) (lf 3539327))) (node (node (node (lf 40133852209159) (lf 15301640227) (lf 40133852209159) (lf 40133852209159)) (lf 91882494582086001678942224) (lf 53332555816989) (lf 139105067180221)) (node (node (lf 99516339626131) (lf 16643981379) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311901) (lf 1892455) (lf 3227943)) (node (lf 10805829783) (lf 12101532530700077023300) (lf 1941613) (lf 3539297)) (node (lf 3288670217) (lf 53331750412305) (lf 1007735) (lf 136349106503696))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 1532083) (lf 69825498701915) (lf 17249067247)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 1433759) (lf 57731273498697) (lf 3309881)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 8855504637150434525356) (lf 3285391)) (node (lf 385059) (lf 8855446076609906966728) (lf 1859763) (lf 10201423896))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 1532077) (lf 1761491) (lf 8121131061)) (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 69825498701855) (lf 141304359002361)) (node (node (lf 10671562903) (lf 131955757547606) (lf 10671562903) (lf 10671562903)) (lf 4362575921) (lf 66527500754985) (lf 3375425)) (node (lf 53330676293657) (lf 1925325) (lf 62129856897103) (lf 3457393))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 12617996332616565440534) (lf 17114783959)) (node (node (lf 6493974569610265067656) (lf 1597504) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8120705077) (lf 1585320401457348688) (lf 3227907)) (node (node (lf 17044376608787) (lf 136354743648356) (lf 17044376608787) (lf 17044376608787)) (lf 11953940561512599404548) (lf 136905372803303) (lf 3457353)) (node (lf 95119098552453) (lf 14832738501) (lf 9372026984762365821102) (lf 3416479))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 2040009) (lf 16980598971)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 16845873339) (lf 107598678076773038304280612) (lf 3473689)) (node (node (lf 88521223397517) (lf 17047576702) (lf 88521223397517) (lf 88521223397517)) (lf 98530627489893313900199942) (lf 9150634525732254580904) (lf 3539287)) (node (lf 127005338443943) (lf 14027448519) (lf 132507057660081) (lf 92368640737296))) (node (node (node (lf 40134926016521) (lf 16643981347) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833321) (lf 68725718491165) (lf 1153060609606910140)) (node (node (lf 10537345173) (lf 17047249022) (lf 10537345173) (lf 10537345173)) (lf 139100906021045) (lf 128108608643271) (lf 3195179)) (node (lf 18144022470681) (lf 114912455614661) (lf 68727060930605) (lf 3457381)) (node (lf 128104447402121) (lf 62127843385361) (lf 1007667) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 1728709) (lf 2023543)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 103915996881045) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 565315) (lf 62129454227497) (lf 3506497)) (node (lf 88521357598865) (lf 1794243) (lf 69826438291535) (lf 3252619))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 14430134423) (lf 2039929)) (node (node (lf 7674638256168252850312) (lf 15301640256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362412057) (lf 1585320401323032608) (lf 3350935)) (node (node (lf 10404369013426366930962) (lf 15772467302) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 125907571875973) (lf 128108608430249) (lf 3244363)) (node (lf 125905424130181) (lf 15906480269) (lf 62129856913457) (lf 3539325))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 16711950489) (lf 68727732019261)) (node (node (lf 15944596496389) (lf 15435874371) (lf 15944596496389) (lf 15944596496389)) (lf 35738222026781) (lf 128108474179749) (lf 3326235)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8486466157489772093634) (lf 909419) (lf 3318163)) (node (lf 15503581351) (lf 13893165199) (lf 8892402629997261095088) (lf 109960827043856))) (node (node (node (lf 92919001325703) (lf 11274813480) (lf 92919001325703) (lf 92919001325703)) (lf 1080961229026328744) (lf 14832853149) (lf 2089087)) (node (node (lf 99516339626117) (lf 126457259802696) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971869) (lf 9076870068535266394278) (lf 3211569)) (node (lf 53328528793625) (lf 15638012103) (lf 110016824881924623630434348) (lf 3424615)) (node (lf 792726454291169416) (lf 132505178595529) (lf 2056439) (lf 10201096216)))) (node (node (node (node (lf 106662426886276) (lf 109961632350236) (lf 106662426886276) (lf 106662426886276)) (lf 4094042157) (lf 1810581) (lf 8523800679)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 140202699514015) (lf 141304224686305)) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1614019) (lf 66528037642313) (lf 3227973)) (node (lf 303139) (lf 6241787981) (lf 110621361574202983892762670) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 109961766567966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 1761481) (lf 2056315)) (node (node (lf 1812111379) (lf 16107044928) (lf 1812111379) (lf 1812111379)) (lf 1405158271601672216) (lf 1859683) (lf 3383707)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 1630279) (lf 136904835899561) (lf 3359055)) (node (lf 810742502202318980) (lf 7449747535) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 6241869851) (lf 14020088513050138345532)) (node (node (lf 86321931657363) (lf 1925315) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311925) (lf 1044961022799544484) (lf 3440927)) (node (lf 10551960966121102983190) (lf 44535120453701) (lf 1958123) (lf 3473761)) (node (lf 3288670247) (lf 53331750412361) (lf 1007733) (lf 126453501706256))) (node (node (node (lf 92919001325701) (lf 117659019165736) (lf 92919001325701) (lf 92919001325701)) (lf 1482931) (lf 9298167940976811278492) (lf 1720444884832075870)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 1532063) (lf 1908841) (lf 3391797)) (node (lf 18143888220177) (lf 13490495625) (lf 139104396091597) (lf 3195245)) (node (lf 1044931881915957384) (lf 132505178579089) (lf 2056419) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 52232641470535) (lf 16712130791)) (node (node (lf 44533509398543) (lf 136351522422836) (lf 44533509398543) (lf 44533509398543)) (lf 1368215) (lf 1843297) (lf 1157564758855909600)) (node (node (lf 10805780631) (lf 126459138850916) (lf 10805780631) (lf 10805780631)) (lf 1613893) (lf 132506789404901) (lf 3293511)) (node (lf 1351717) (lf 7315628109) (lf 140203907735759) (lf 3187075))) (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 1450159) (lf 16711868569) (lf 8523833435)) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (lf 11585104750433446281242) (lf 1053968771944571074) (lf 3490067)) (node (node (lf 51131384569883) (lf 16644923512) (lf 51131384569883) (lf 51131384569883)) (lf 47833655336967) (lf 132506789159081) (lf 3408215)) (node (lf 1368103) (lf 5302181903) (lf 132507192107217) (lf 83572547584016))) (node (node (node (lf 40134925950983) (lf 15435874339) (lf 40134925950983) (lf 40134925950983)) (lf 97318524493969) (lf 68725718605853) (lf 141304224653501)) (node (node (lf 10537312403) (lf 16644595832) (lf 10537312403) (lf 10537312403)) (lf 68723570810909) (lf 61029942616103) (lf 3309863)) (node (lf 10671579287) (lf 12101424440460528091144) (lf 68727060930661) (lf 3309923)) (node (lf 7046766601) (lf 53331750395977) (lf 974931) (lf 138548129792016))) (node (node (node (lf 110512261243017) (lf 15771959336) (lf 110512261243017) (lf 110512261243017)) (lf 1466515) (lf 53332690001999) (lf 17114816751)) (node (node (lf 47830836371475) (lf 125358687682646) (lf 47830836371475) (lf 47830836371475)) (lf 2089135) (lf 66528037642343) (lf 3326265)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 3309935)) (node (lf 483375) (lf 8265082710607389065360) (lf 1728691) (lf 15771828248))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 86871887822876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 1794259) (lf 8389566565)) (node (node (lf 95117487743109) (lf 12080119860) (lf 95117487743109) (lf 95117487743109)) (lf 3557072917) (lf 69825364451415) (lf 141304359002353)) (node (node (lf 10268893319) (lf 136353804124246) (lf 10268893319) (lf 10268893319)) (lf 35738221944865) (lf 57731273269289) (lf 3408193)) (node (lf 53330676293649) (lf 1695939) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 12618104422856248672278) (lf 2089207)) (node (node (lf 7674566190327676371080) (lf 13422362688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557105689) (lf 1585320401457348640) (lf 3252619)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 125907840344261) (lf 132506789404873) (lf 3490121)) (node (lf 125905692598437) (lf 15906480325) (lf 9372022478413690945710) (lf 3441021))) (node (node (node (lf 10134560903) (lf 138549069316126) (lf 10134560903) (lf 10134560903)) (lf 1433743) (lf 1646745) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532059) (lf 107598678058756990325784612) (lf 3522841)) (node (node (lf 121508719730843) (lf 136355548954736) (lf 121508719730843) (lf 121508719730843)) (lf 127007083520135) (lf 9150666052578913616040) (lf 3178845)) (node (lf 11342766215) (lf 14966989007) (lf 141303419314353) (lf 98965710602256))) (node (node (node (lf 40134926082057) (lf 16912449571) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833297) (lf 12839366271999406604316) (lf 1153060609606779068)) (node (node (lf 99516071190661) (lf 117661166649416) (lf 99516071190661) (lf 99516071190661)) (lf 139100906021021) (lf 128108608413863) (lf 3244331)) (node (lf 35736342749213) (lf 13490512069) (lf 68726792429645) (lf 3506533)) (node (lf 97318121808009) (lf 62128917192721) (lf 811091) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 10469507100) (lf 1204359) (lf 1204359)) (lf 128655344124076) (lf 1728661) (lf 8523817079)) (node (node (lf 9961593105863934074886) (lf 117659824472116) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103366241173668) (lf 140202833862871) (lf 141304358904033)) (node (node (lf 10671546503) (lf 126458870415456) (lf 10671546503) (lf 10671546503)) (lf 581699) (lf 66527500738633) (lf 3522881)) (node (lf 88521223381137) (lf 1925339) (lf 69826438291503) (lf 3375481))) (node (node (node (lf 13221601413) (lf 10603724830) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 14430036119) (lf 1693419988264583272)) (node (node (lf 7674638256168252833928) (lf 15435874368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8120705065) (lf 15101321437) (lf 3416479)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 15369609413) (lf 136905372803301) (lf 3260747)) (node (lf 125906229502117) (lf 1695823) (lf 62129856716849) (lf 3359103))) (node (node (node (lf 11208351879) (lf 524323) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 16711753881) (lf 14020088513050675347548)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311931) (lf 130307497435301) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7896134315035445444742) (lf 876643) (lf 3375457)) (node (lf 15503515783) (lf 16040714383) (lf 9445818464107209818288) (lf 117657408552976))) (node (node (node (lf 110512261111943) (lf 11274838056) (lf 110512261111943) (lf 110512261111943)) (lf 1080961229026328720) (lf 16980386013) (lf 14093884496544902529118)) (node (node (lf 10537312389) (lf 13422649416) (lf 10537312389) (lf 10537312389)) (lf 139100905906333) (lf 9076843046387410583718) (lf 3244337)) (node (lf 35736342749201) (lf 13490512009) (lf 139104396091621) (lf 3457383)) (node (lf 1044931881915957412) (lf 132506252353743) (lf 2023651) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 1613973) (lf 8523800663)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 103366241058964) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 1630403) (lf 66528037642281) (lf 3293509)) (node (lf 319523) (lf 7315529805) (lf 140203907735783) (lf 3473785))) (node (node (node (lf 1105927) (lf 117658348077086) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 2040023) (lf 8523849851)) (node (node (lf 3422740499) (lf 16643981376) (lf 3422740499) (lf 3422740499)) (lf 1405189057927249944) (lf 6913040483) (lf 3293455)) (node (node (lf 981886983952621714) (lf 16107044971) (lf 981886983952621714) (lf 981886983952621714)) (lf 47834058006599) (lf 128108474212521) (lf 3178833)) (node (lf 1026915284316102788) (lf 5436465167) (lf 13577312605488242360368) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446953) (lf 1810525) (lf 14020088509751603462204)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 35738221912093) (lf 1062975421309026468) (lf 3522847)) (node (lf 10551960966121102983182) (lf 57729796874311) (lf 1925347) (lf 3490145)) (node (lf 2751782921) (lf 62127843434569) (lf 958563) (lf 15771762704))) (node (node (node (lf 110512261111941) (lf 123156577386536) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 1826911) (lf 1720444884563640414)) (node (node (lf 47830433718291) (lf 138551887888456) (lf 47830433718291) (lf 47830433718291)) (lf 2089147) (lf 62129454243941) (lf 3506485)) (node (lf 35736342732825) (lf 14027399305) (lf 139104396091565) (lf 3309933)) (node (lf 1044931881915941000) (lf 132505178546321) (lf 2056371) (lf 125354526933016)))) (node (node (node (node (lf 2483200005) (lf 10469859356) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 52232641470487) (lf 16712130775)) (node (node (lf 26939175837705) (lf 138550545711156) (lf 26939175837705) (lf 26939175837705)) (lf 135251876954262) (lf 53332690051153) (lf 3162371)) (node (node (lf 10268893321) (lf 15301697636) (lf 10268893321) (lf 10268893321)) (lf 55530505183301) (lf 136904835916005) (lf 3375433)) (node (lf 55528894341157) (lf 14027432133) (lf 132507191861423) (lf 3219847))) (node (node (node (lf 2617368583) (lf 10604077086) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 1843401) (lf 8523833403)) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (lf 1548475) (lf 1876069) (lf 3178773)) (node (node (lf 51131384602653) (lf 16912449643) (lf 51131384602653) (lf 51131384602653)) (lf 56629748359175) (lf 136904835670185) (lf 3424599)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 132507192107185) (lf 85771570872336))) (node (node (node (lf 40133852209157) (lf 876579) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849705) (lf 68725987057741) (lf 141304224522429)) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (lf 68723570745373) (lf 108203214782563847118798918) (lf 3326247)) (node (lf 14966579351) (lf 12101532526851584983048) (lf 62129722662989) (lf 3375461)) (node (lf 89464347790445215167578120) (lf 62128917192781) (lf 974899) (lf 139647641436176))) (node (node (node (lf 7379382255801213173892) (lf 131952670539816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550824083) (lf 69825498701911) (lf 17114816735)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 2089119) (lf 62129454243913) (lf 3391803)) (node (lf 53330676293661) (lf 1695949) (lf 9298226494919463764140) (lf 3375473)) (node (lf 483363) (lf 1728595) (lf 1126035161941164210) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a4a9c33b0845 0x20924aac34108fa 0xb2c169866908e6 0x3b40d4829692af) (w 0x256e31b867292b3 0x257611282270291 0x257e2ee85e30ce5 0x1e044b0c7a50ec1)) (q (w 0x10ac2ee842492c7 0x1cea215c481084b 0x259e38f89658f62 0x1d444b4c7a50f45) (w 0x25b6253864f12d7 0x13b24b7c56708be 0x19c24b8c5f30bf6 0x24c05449738b06))) (q (q (w 0x1a0a049c391011a 0xb0c09b49758c4e 0x1b0a4bbc14b029e 0x1904331497992ca) (w 0x35c073801492f7 0x25fe3d887ae92fb 0x194c33989818f42 0x260e31b8617091a)) (q (w 0x16cc32789690f01 0x10ae07c842a930b 0x198a4c3c6931155 0x12dc26f49898bda) (w 0x2636222888c9317 0x1114453498f913a 0x23d24c9c8b71323 0x1fc24cac449088e)))) (q (q (q (w 0x26544008997888a 0x1b3e3d286ce9333 0x1e3a4cdc4471119 0x22e24cec7af0f62) (w 0x25ea4cfc8bb0d0a 0x22ec45a88ad0ade 0x110c43b49a19172 0x269632086669347)) (q (w 0x1ebc4d3c7b10e9d 0x17aa4d5c4ab1353 0x23a23c4c6b50f12 0x26be22189ad888e) (w 0x1d024d8c99f116d 0x229a4d9c76f0f0e 0x269c39d49b5888e 0x1d5a4dbc423134f))) (q (q (w 0x12ac38687578eb2 0xbfc45d49b98612 0x26f62f1866e9377 0x190433249bf8846) (w 0x6ac490820e9383 0x1ec438249c38346 0x271e34489a4938b 0x83a4e4c4f91219)) (q (w 0x3ac40649cb8346 0x273e075886a939b 0x1dfa4e8c0eb1119 0x3ac44e49d38f62) (w 0x275e07588a093ab 0x1cc24ecc0eb1135 0x8041be86e90e9a 0x276e0e3829e8dd3))))) (q (q (q (q (w 0x37c4eec2790521 0x278606f801493bf 0x26fe1de83c1137d 0x1baa4f1c1a3052d) (w 0x108a375c2010d5a 0x71c02b49e592be 0x27a6176866693cf 0x83a4f5c617129d)) (q (w 0x3944e649ed8c8a 0x27be13a8290939b 0x1bd24f8c21f041d 0x237400a46f58f4a) (w 0x1ffc28487f691bb 0x27d613e801493e7 0x7244fbc62909e1 0x27ee176829093f3))) (q (q (w 0xbdc10749fd81e2 0x28064e287ae93ff 0x280e30d86850c65 0x1da2502c7950f25) (w 0x18f433947698f62 0x17c42fe829e940f 0x282e313829e9413 0x19c44e9c9d30f5d)) (q (w 0x72e0e581f4941b 0x27d414f4a0f8a5a 0x27d60e48629068e 0x52508c95f084d) (w 0x18ac14f48339066 0x285613a89fa9427 0x239408381030029 0x28663ca87a6942f)))) (q (q (q (w 0x19424f0c0f313c1 0xe9c2be4a1b9302 0x287e0b987e2943b 0x1ed4510c7950e7d) (w 0x1c8a512c4231447 0x28a63a98a278f2a 0x28b62558a2b86c2 0x1a92517c6410d05)) (q (w 0x8a42be4a318f1a 0x7da519c4d109aa 0x15f62be82230452 0x83a51ac6490bfd) (w 0xa843f44a3785d6 0x28e63f3831713c2 0x28da51dc4570831 0x7341488a3785ca))) (q (q (w 0x28e415087e904ea 0x19b434d87fd00aa 0x7243f3849d0b52 0x139c30e86330fd6) (w 0x1ad43d7895a9473 0xcd41ad871f147b 0x28fe3f9847f0c2e 0x11fc30b87b512b5)) (q (w 0x1c518872c9483 0x18420080b906fa 0xd7c211842500ba 0x290435887230e7e) (w 0x1f9419a8a3f07ba 0x11fc30b87ed0ff6 0xbd451a405d8fe6 0x1c07f87e30532)))))) (q (q (q (q (q (w 0x1863f687e50ffa 0x1344182855b0ca1 0xc8401187f703be 0x1ebc35a87a100c2) (w 0x1cb435386a512b6 0x176420080b906fa 0x1cfc211842507fe 0xd6452086b10dc2)) (q (w 0x1fb43fd81bd07ba 0x18dc23f86170cda 0x29020efc31d1006 0xa6600e8361144e) (w 0xe6c35a87a10c9d 0x256c1be87af0732 0x18435286a70e5a 0xffc2ec84010172))) (q (q (w 0x185c33687ed0ff6 0x290205cc8030c6e 0x10921acc73f0d62 0xa641ac84230172) (w 0x185c19a805d03be 0x17640187f308fe 0x12ac0efca3d0e9d 0x5140634299830e)) (q (w 0x2a406f8279011a 0x5404081b5015a 0xa643de80b9002e 0x15cc2e183ff01ea) (w 0x134426a8423084a 0xcd418b831d06b2 0x1ffc23f861700aa 0x1f9c28987f71006)))) (q (q (q (w 0x7741ae40b98fe2 0x2e452086b10e46 0x1f9c40187f1066a 0x17fc16486488173) (w 0x18400b801504fa 0xdf439686a70d4a 0x10941ff84010806 0x2904358873f0846)) (q (w 0x1f9c02e80b907ba 0x1fb43fd87fd066a 0xebc1c4837f0fe2 0xc5c1a783c5079a) (w 0x11fc30b866d00aa 0x1fac0e488030fe6 0x18cc51c87ff0d22 0x18742748445086e))) (q (q (w 0x19e42ff405d89ce 0x25ac329406184fa 0x5164e582928173 0x520eec3311465) (w 0x28cc0ee840d00c2 0x13a42738055062e 0x178426241dd8ffa 0xa4416586508533)) (q (w 0x13144f082750bc2 0x181c15081d90fd2 0x103613a829283b3 0x1e8c39181d906c1) (w 0x1e0c35786b10ec2 0x1f9c12b85b90f02 0x1fdc2ae850b0392 0x1fac3ff83e103ba))))) (q (q (q (q (w 0x2014342868b1006 0xd3c1bf863300ba 0xc5c22287f1086e 0x139c02a861d066a) (w 0x185c23f842280bb 0x77603981f683b3 0x1ac633482cb0611 0x9fe13f86450bfd)) (q (w 0xb9e17382ef041d 0x12ac35ac9a90ce5 0x1ab435546e1890a 0x1ab613c80c68d57) (w 0x135411185c31439 0x1c8e0d584d303ee 0xa4417a8225041d 0x5239fc2750526))) (q (q (w 0x1d643a1476181b6 0x1ebe06d89dc8e87 0x194a4d4c0ed1429 0xf8425549cb8c6e) (w 0x25ae4b584ac93bb 0x12b24dbc9b7094d 0x2e42534a1d87c2 0x1c9e3ac87268173)) (q (w 0x12aa363c6b30d8d 0x18743194a3187ce 0x1a51cc4e7146b 0x15fa352c6a70d4a) (w 0x1a9e2e585d10742 0x21aa51ec275051d 0x83a51fc2ad0392 0x1acc37c4a41838a)))) (q (q (q (w 0x1be60d78a3c8d67 0xd6a521ca290959 0x1b9c1004a4587c2 0xab40e488848dcf) (w 0x144e2898922948f 0x83a396c72d06f9 0x203c171c2e905c6 0xb140a24a499166)) (q (w 0x1e120a2c5590bee 0x292e3aa87858f0e 0x1c82526c4ad0b72 0xc41484a4f92c2) (w 0x294e112829094a3 0x1b14392c7870e49 0x2956042814e8d8b 0x203a52bc57909a5))) (q (q (w 0x19ca52cc18502f2 0x1a7c00345e58bca 0xc43b0469f8d42 0x9d41718a3d0522) (w 0x1d860bc84a68d43 0xc400a80bf00c1 0x18613a8a3d0522 0x1cea350c1cd0d41)) (q (w 0x257c0ec473b938a 0x296e1568874938b 0xa9c4434a5d9152 0x298615688b294bf) (w 0x1352531c2bf041d 0xab445d4a658662 0xd3c1c58a6294cf 0xa441128437088a))))))) (q (q (q (q (q (q (w 0x27840e68275081a 0x193a534c055062e 0x1b22357c6af0f46 0x269c25546c98f3a) (w 0x29ae24087a3884a 0x29b643a847f1109 0x29be204827d0bfd 0x37606e812f018d)) (q (w 0x221a097c40904fa 0x28fe534805d147e 0xa8c534c1c910d9 0x17602e8a3f054e) (w 0x2b251fc071014d 0x5a405c4a7180f2 0x193a539c60905ba 0x269c2524a758aba))) (q (q (w 0x91612280a494ef 0xc2253cc085147d 0xb744074a7b84b2 0x29fe2f1842294fb) (w 0xbdc540c22505e5 0x1874350840d00c2 0x1862748055062e 0x172274c26914e1)) (q (w 0x274c2da405d8892 0x113440246a18cde 0x17448d88bb148e 0x22444be8060948f) (w 0x21dc15682a10fea 0x1a1402a83170392 0x1a3402e88ab1226 0x19ca030ca39148e)))) (q (q (q (w 0x28342da497d891a 0xcec2468424941b 0x10a42f384de9473 0x25e64bc8118948f) (w 0x462538c3e506c1 0x294451e4a838192 0x2b2542c27514a3 0x160c3374a87812a)) (q (w 0x49c09486e89513 0x274e4e985b69517 0x2a361598441116d 0x18ca547c7950f69) (w 0x8141364a918d2e 0xc0a549c23d0606 0x13ba54ac203040a 0x2a5e30e851f0976))) (q (q (w 0x2a6600580090229 0x6e40db822513dd 0xafc17941b99532 0x26ee4dd882e9537) (w 0x6dc1474a9d81f2 0x462102c20504ee 0xa7a362c3610d8a 0x169202ac05300aa)) (q (w 0x163c3744a9f8796 0x179c2714aa18b1a 0x278618b89e09547 0x13b2552c96706bd) (w 0x1e543c14aa78976 0x282412181d08f07 0x2aa63bf85b683a3 0xa4a555c5e109bd))))) (q (q (q (q (w 0x1e543b14aad81d6 0x2a3e547876c8ec7 0x19423b7c7870edd 0xcd42794aaf8aba) (w 0x3d414f4ab18b02 0x1e1c3b24ab3837a 0xa4415f8a808ecb 0x3ac14847878526)) (q (w 0x2ad62fb82909503 0x18bc3298a190f25 0x2ade30086371433 0x109455cc9650f1d) (w 0x18ba55dc33b0c5e 0x2ae4213499d933a 0x10fc3f84abd8c5e 0x2b063c7862e957f))) (q (q (w 0x2b0e307899d12b5 0x1faa562c31d098d 0x9d45404a8d951a 0x2b262b78664958f) (w 0x2b2e482833b11e5 0x13ba4f8c23d13e1 0x2ae43174acd8096 0x2b462fd828e959f)) (q (w 0xa4a569c5fb0525 0x1aac0034ad584f2 0x145c28889228d57 0x2b660e7829e95af) (w 0xc0a56dc61712f9 0xbf44ff4add857e 0x2b7e0d9829293ff 0x2b8613a8243053d)))) (q (q (q (w 0x160c1848a010ced 0x1914570820e9403 0x12dc2704ae38bda 0x2b765708adc95cb) (w 0x1e4a529ca530525 0x160c2da47838f06 0x2b9e52989fe8f27 0xc24387c7110e1d)) (q (w 0xf942dc4ae98f76 0xcec25b84e295d7 0x288e511842695db 0x18dc577c48d12fa) (w 0x1cfc56e4af18c2e 0x2b7613a829115c2 0x1faa576c61915d9 0x110c5464af38566))) (q (q (w 0x2bd617e8a36951b 0x29257bc4411001 0x17fa027c049009e 0xabc57b40bf817e) (w 0x2a3654682ad0886 0x2b0a3b6c7950ed9 0x2ba44be47958c02 0x1b5a561c6170c6e)) (q (w 0x286c4ad46d78e22 0x1fa4159889c9437 0xaa4153880095ef 0x184c4f54af795ee) (w 0x25f631b897c93d7 0x6da57cc2f9041d 0x1922113c02d044e 0x15542d346498ab2)))))) (q (q (q (q (q (w 0x168e2aa85a28b4f 0x12f21a6c3170699 0xc5c1a744bd8636 0xcce18a8332869f) (w 0x16921a8c31706a1 0x154c2bd45a58aaa 0x15fe2a9857e8af7 0x2a7a57dc6210c65)) (q (w 0x152c2b64a9f8aaa 0x15ae2a5856a8adb 0xc920dfc197037d 0xc3c1a24325861a) (w 0x164e2a68592868b 0x1652191c30d0645 0x15342c845958a9a 0x12e62a784b88b23))) (q (q (w 0x29e2507c06f141d 0x13ec5764a79831e 0x254e30c895295db 0x255257ec61512e5) (w 0x183c33949558c32 0x28e607c8a3895ff 0x2ada4bec61712f9 0x154c2be4ab78c1e)) (q (w 0x25be303896e8afb 0x26fa4fac31713e9 0x118c53949bf8916 0x2aee30c8aba94e7) (w 0x2a82500c6151401 0x2b8439f4aa18a9a 0x24e00880928e7f 0x1a354c6a9000d)))) (q (q (q (w 0x1af405d40078d46 0x1a8e37182008177 0xaf2100c6e50401 0x1ca41be42bd8dfe) (w 0x1b8e395837c8d7b 0xdf2372c72f06f9 0x1ccc1be46ff8e62 0xf0e39a83c286fb)) (q (w 0x17aa25cc75d0971 0x1ec436945eb8f16 0xf0e3d883c28da7 0x17aa15ec7a50579) (w 0x1d6405d45eb8f4a 0x1b4638886d08177 0x1a8a388c79d0e35 0x1e7435e46a38f3a))) (q (q (w 0x1c6e3cf87488d7b 0x1a394c79f0ee9 0x1e7c10040078f3e 0x1b8e3cf86e28403) (w 0x1c5236dc78d0db5 0x1dec37247158f1a 0x1ade3a686b68dcb 0x1c7238bc74d0e2d)) (q (w 0x1d34354471d8e9a 0x1bfe3a686fe8d53 0x1b3235cc7030d71 0x1c0c36f46cd8e06) (w 0x1bc638186f08dbf 0x5237ec7030df9 0xe1c00a470391aa 0xc6618c8014870f))))) (q (q (q (q (w 0x5218ac3150029 0x234c00a472b90a6 0xc2e18580148e5f 0x5218bc3170029) (w 0xe0400a431b8636 0xe361c680148703 0x52398c8710029 0x22fc00a47339196)) (q (w 0x1d2645280148e6b 0x523a6c8e10029 0x236400a475991ca 0x1dd646180148ebb) (w 0x523bdc8cf0029 0x231c00a478b8fde 0x1e7644580148f1b 0x523cfc7cb0029))) (q (q (w 0x4c1c840159026 0x3600683908027 0x12e2008c0110721 0x185c4df43918336) (w 0x1b860b986e08973 0x1c8a3d2c5031575 0x2404947238a6a 0x41c08187488127)) (q (w 0x146c28888ea8f63 0x294c01481b68f97 0x4c46e47ef8526 0x204e49e800d0022) (w 0x214e08381030629 0x21c6083810311b9 0x13ba445c607155d 0x22fe0e488a58c52)))) (q (q (q (w 0x15ec461c22b0ccd 0x232e11e826e918f 0x191c52982f30521 0x6ac56a48cf8bee) (w 0x9642ae8aea91a7 0x85c1cd86e891ab 0x236626284c70a96 0x2386446833b1129)) (q (w 0x1094201833d0d49 0x6a414948e5884e 0x24a2557c275137f 0x23aa55dc8f90a1e) (w 0x24ba56ac5090a2a 0xc62575c4f90a12 0x198a580ca09038e 0x180c49348c7918e))) (q (q (w 0x18144494b038c02 0x143c4494b058c06 0xbdc4f84b07911a 0x72429481f503e6) (w 0x165c29489709613 0x41c08187309617 0x41c081879c961b 0x18bc3c185b8961f)) (q (w 0x1f323c1c51507ca 0x13b2588c8f304b2 0x156c4ab4b138392 0x2c5618e841892af) (w 0x2ba58bc1851439 0x91c0524b1987a6 0xc41474b1b847a 0x193a102c20504ee)))))))) (q (q (q (q (q (q (q (w 0x25844b484c50bc2 0x290c1b14b1d8c0e 0x2c7e0ce84c69487 0x27b2590c2290af5) (w 0x27b633586670446 0xa440188229036d 0x19ac33385f7051e 0x9dc10282909647)) (q (w 0x2c9623d8a06840b 0x2c9e1ec83df06f9 0x1a0a594c55f0b65 0x2492595c58108ee) (w 0x129a596c5170a1a 0xeac2bd4b2f88f6 0x2cce32286669663 0x6da597c45b165d))) (q (q (w 0x62c4074b35843e 0x160c5724b378f92 0x2cee1d586669673 0x3400880130e91) (w 0x12dc2c184de967b 0x24404480a4967f 0x66c262885a9683 0x1b5c0aa4b43832a)) (q (w 0x15742614b458f76 0xc3418988c911be 0x2d2631b888a968f 0x194a170c70105c1) (w 0x2d2e16887018c76 0x15b25a6c2350ce1 0x1dce2a586bd0ee6 0x1af439b4b4f842e)))) (q (q (q (w 0x1c625a8c3eb0e6f 0xc3401083230d56 0x2d4e2a784c48e33 0x1c025aac2150cad) (w 0x10c2714701859e 0x8d41188ae48087 0x2d663b2879696af 0xee61dc83bf09bd)) (q (w 0x55a021c0410085 0xf543964b5b825a 0x2d3e1ce8b4e96bb 0x15462a8854d0cdd) (w 0x22d25afc63f15fd 0x22e445d8b618d0e 0x2d96119815896c7 0x10a5b3c39d0985))) (q (q (w 0x152c5a94b69896e 0x15a410a865096a7 0x2dae0198314842b 0x3400980110e65) (w 0x2d5610b8b5496db 0x1d325b7c61115c9 0x1c9c3cc4b7181e6 0x2cf64598b3c96e7)) (q (w 0x1e5a5bac63f0ce1 0x15dc4e04b778ede 0x8141074b7985d6 0x2df61f880aa96f7) (w 0x15aa4d2c6871349 0x174a5bfc6ff0eee 0x7342764b818ab6 0x1a1c5bc4b838b36))))) (q (q (q (q (w 0x340088774970b 0xd8a5c3c9030026 0x27fa514c4ab1452 0x12b25bcc68716f2) (w 0x28dc5bd4a2b9456 0x19dc2ed867496f7 0x19de32286688ceb 0xd7a5c4ca8f0ce9)) (q (w 0x11c44094b8b8642 0x16fe2df8664971b 0x28f25c7c6450cc9 0x26a64d482ed036e) (w 0x2e4651e8a85036d 0x129a5c9c59b09e1 0x18dc05c4b4f969e 0x120c23d86fe972b))) (q (q (w 0x2e6634289c0972f 0x28f2289c5190a25 0x3cc00a4b9b8452 0x12f25cec0df01e2) (w 0x9242d144bd8aae 0x2cee59d8b988b47 0x25ea5cfc6370cdd 0x2aa5d0c57508e2)) (q (w 0x2e425d1c261012a 0xb8c1484ba595ea 0x2b8451b4ba781e2 0x2e945cd86649753) (w 0x2e6e342864115ea 0x130a1e4c3c90b49 0x2e96303831f0ace 0x12aa5d5c3a70665)))) (q (q (q (w 0x1141a243b98772 0x1c5e38b8776975b 0x2ebe1da83b109bd 0x1cc3a443b98772) (w 0x1de42c94bb180d6 0xc341ad88bc9767 0x178c50c4bb5861e 0x28143174a198bba)) (q (w 0x13ac03084ec976f 0x4da030c61b0cda 0x120405c40c18182 0x19e41648648826f) (w 0x140c22388728cf3 0x1e625dcc6110c5e 0x2ef62538bbb8eae 0x4025dcc5d91771))) (q (q (w 0xf8c25541018d82 0x9404646c18306 0x27ea5dfc0ab015a 0xa424fdc5f301c6) (w 0x2f0614085f3139e 0x21ec5e1c5e312a5 0x17342c0859b0cde 0x133443f87c504c2)) (q (w 0x6dc1f083e3099e 0x10e4019887310ea 0x115c1e98419088e 0x18342f884a70956) (w 0x1d5c3c7897f12ca 0xbac51b82930f32 0x273c2f9887d1782 0xa044fd880b02fe)))))) (q (q (q (q (q (w 0x160c31b898493f7 0x160c31b86a0930b 0x18dc50646a18c2a 0x140c3174a0d8aba) (w 0x268e24e89a29783 0x19d25e2c56f0cc5 0x18a456c4bc78f72 0x2b360248acc95b3)) (q (w 0x109a5e4c33b1459 0x269c2134bcb8bc6 0x2eec2554bcd894e 0x142443f4bcf8c5e) (w 0x14543174bd190f2 0x14541f08bce97a7 0x2f5e1f385b897ab 0x2f6613a8adf1619))) (q (q (w 0x12145edc5830ce9 0x16dc52584ac97bb 0x2f86563886a97bf 0x2f8e01984cd036d) (w 0xcec4a98b2b09bd 0x120417f882a9657 0x25ae4b5865697cb 0xa4c5f3ca53036d)) (q (w 0x21d45f28a6c97d3 0x2fae2bc866897cb 0x29ba5f6c4070831 0x2a8c4a94bef8976) (w 0x2fce281879497e3 0x2fd62b981af09a5 0x112444082a517c1 0x14943194be190da)))) (q (q (q (w 0x13b25fcc61d17ef 0x2f1a02ec4eb00ba 0x2f1e4a985830e86 0x2fee0b984810955) (w 0x18bc3dc85d515fd 0x254c4fd874317fb 0x189c43d88850a06 0x106c5f286130c52)) (q (w 0x180c2878ac097ff 0x2f64213887912ca 0x2f945ff8ae101ea 0x184c43589cf146e) (w 0x21f42248881054a 0x111c43989a310ee 0x2ffe20d8be110da 0x143c22b8bbd0c5d))) (q (q (w 0x2f6401988790832 0x2c3613a8293161a 0x18a44fd8bb910f5 0x2c344ff8ae1110a) (w 0xbb45f2880b02fe 0x21ac4e78a3705d6 0xffc2248881054a 0x106c5ff85dd0bb2)) (q (w 0x21cc4d1887710fa 0x17765f0886d088e 0x21ac31581091751 0x21d421e8881054a) (w 0x21b443e8be10bba 0x273c5d387868bbb 0x21ac13a887d15c2 0x27ee4b28426939f))))) (q (q (q (q (w 0x18bc586878f07fe 0x21e430981730a1e 0x2f6443a8be51056 0x3d408d8109020a) (w 0x46e440887310ee 0x2f9443d8bf31109 0x273c31586290c4e 0x1804152886b0236)) (q (w 0x220c22388731102 0x268c43b886d0bba 0x177629786328237 0x1c409149a38d16) (w 0x12ec26849cf81c2 0x256a5d4c51f161b 0x112408d4bb98c2e 0x2ef617e8ba68237))) (q (q (w 0x21f425384631016 0xa8c4358275030a 0x2f663a8811b0fce 0x42c0878b6b0831) (w 0x2b6c213882b07fe 0x2f8644286170c6e 0x2b8443a80f517b2 0x3c45d3840d086e)) (q (w 0x129c22b84631016 0x21f439e87510f66 0x21ac13a8621030a 0x1f9c15888810546) (w 0x43c3984bd98236 0x21e441581b30216 0x3d42ec860715e2 0x1d0c3dc8bb897cb)))) (q (q (q (w 0x2b8407a842717ff 0x9842e64c018c2e 0x2bec360869b0f8a 0x10642228be310e6) (w 0x3002601c40d093a 0x19442ad8c0307fe 0x192c442863717ca 0x294c2068bd912d2)) (q (w 0x92457082910596 0x188413a887d174e 0x10dc43a84ab07a6 0x115c231880b01e2) (w 0xac444082a310d6 0xbf408d87e7030a 0x21f4231880b174e 0x1f9c151886b04ea))) (q (q (w 0x21f45de4c018236 0x1f9c151886b04ea 0x25944bf8be10236 0x21d407a8c010e9e) (w 0x2e9c206843715c2 0x115c231880b01e2 0x21ac13a862110fa 0x1f9c15888810546)) (q (w 0x2f9443a4bbd8236 0x1884570840d086e 0xa4416589cb110a 0x21ac158888104ea) (w 0x221408d87e70546 0x21d45f289ca97c3 0xbcc08982db147a 0x3cc07887311016))))))) (q (q (q (q (q (q (w 0x192c4428be1017a 0x188457082090406 0xa8c43582b11102 0x1cc25f0c11b0fce) (w 0x4da5f2c0bd01e6 0x18645e685d90bc6 0x43408588751056 0xbf45f0413781ea)) (q (w 0x2f865de8bd912d2 0x2e9c32580f30f0d 0x2fba600c87d04ea 0x6dc107887b058a) (w 0x10341488a53026e 0x18840c28be50e62 0x9d45d3880b05b6 0x2ef45f08c0110fa))) (q (q (w 0xa8c43582b11102 0x1f1209bc11b0fce 0x464125809f014a 0x1c3c36380830612) (w 0x129c064875b0286 0x43c02381910f0e 0x127407a8137009a 0x2f64367864b030a)) (q (w 0x2e9c40582db177a 0x21ac43e827517c2 0x27e08d87e70546 0x13c08c809b0f89) (w 0x20ac0c880f902b2 0x2ee4125888505fe 0x1b1c36b897f0612 0x129c3ad874f0e1e)))) (q (q (q (w 0x1cc4310829f093a 0x50c0418c0101be 0x192c04f87870192 0x2e9c40582db030a) (w 0x21ac43e827517c2 0x1f9c15888810546 0x2f643678bbd0236 0x26e21b88748107)) (q (w 0x1f9c15888810106 0xbec41540838236 0x185c5e685e315b6 0x1d3c4bf8af5110a) (w 0x28dc57080f5094e 0x10dc43a862110fa 0x220c0c282750522 0x2204151886b0106))) (q (q (w 0x27e08d87e70562 0x106420482fb0229 0x294c206863317c6 0x188443e8a3715c2) (w 0x21ac13a8291086e 0x1f9c15888810546 0x2a5c0dc41378236 0xcec43d82fb039a)) (q (w 0x21cc1f087a3066a 0x4dc348887f088a 0x27c22b843710ea 0xa4451b8ae101ea) (w 0x18840c2887d081a 0x2204151886b04ea 0x220c08d87e70562 0x37c398409f8106))))) (q (q (q (q (w 0xa8c435809f01e6 0x2a5a04fc11b0fce 0x2a3c2704137839e 0x18542c184f715fa) (w 0x6f40e7887b096e 0x18d454a810f053e 0x2214348866910fe 0x2e445cd8b230452)) (q (w 0x9d4310887d10f2 0xf841bd88728373 0x1ee43ab84ab07a6 0x15bc267887f17ba) (w 0xbd4334882b0996 0xa7c10780490592 0x221413a805515c2 0x1b3e43e81af13fe))) (q (q (w 0xf8c3e2c0ad0f89 0xcec3d183d31017 0x11c0c8887b10e6 0x21d409b844501ea) (w 0x2b8417d8247047a 0x294c51b8437036e 0x127443e840d0522 0x188402a8009030a)) (q (w 0x27f41588881013e 0x21ac13a80831106 0x4de08d87e70546 0x1f122eec6910bb9) (w 0x199a3e2c3d307ce 0x2a5e320868515ea 0x1b843a785e313f5 0x1f124fdc6170956)))) (q (q (q (w 0x202a3e2c5a91526 0x11145bd8873047a 0xf4c3e2887f0bba 0x20ac0c88a9513f6) (w 0x134087804710ea 0x127443e80f50226 0x220404f8621030a 0x20c44189fd0562)) (q (w 0x1f9c151886b04ea 0x21ea3e2c8850236 0x73c51e81b90d9e 0x1f14570829f146e) (w 0x18840c2887d152e 0x27c041888304ea 0xa8c43582b11102 0x4dc20a811b0fce))) (q (q (w 0x27e1e985ce8107 0x129a09bc33b0849 0x12ec02e41b98d6a 0x1aaa35ac61d0a3e) (w 0xdf447280f701f6 0x185c59246cf8e5a 0xf0e25c83c28f8b 0x25fc4b28589066e)) (q (w 0x202e4d984de8973 0x18545444a93884a 0x15bc4c485dc9513 0x20e041886c9313) (w 0xbfc41584810135 0x21b415888810106 0x29b204dc11b0fce 0xac4440809b086e)))))) (q (q (q (q (q (w 0x20c08d87e710da 0x25943b48a468107 0x291e38f83608137 0x20e041844110ed) (w 0x1e5254bc13d02a9 0xba437c4b7b8a12 0xac404188808df3 0x20e08d87e710da)) (q (w 0x46e25b84f70989 0x11e45dec4011799 0x2d643174bd988b2 0x2d1e4648509168e) (w 0xa5c148827916d5 0x160435a4b598832 0xc3c28a8a4497c3 0xca445e430d861a))) (q (q (w 0x6ac14b4a459192 0x188c2cb868297c7 0x2fbe239866897cb 0x30060c680790245) (w 0x16ca601c56f09a5 0x1a0a4b1c4c312c6 0x13422d1c61b0b46 0x11fc2554c058652)) (q (w 0x30260c18a30980f 0x13525c7c56f171d 0x289c3844c0b8976 0x13fc4b38bb48e13) (w 0xc4445e83e112a6 0x30364d58674976b 0x303e1fa808b015d 0x172a586c3291619)))) (q (q (q (w 0x74c2a24c118b3e 0x1b403a830a9827 0x305e24084a6982b 0x7d414f827b13e1) (w 0x233443781c903e6 0x306646885030a36 0x306e4448275053d 0xa7a60ec0d711a5)) (q (w 0x72460a8c1f84fa 0x140c28d88cd10de 0x238c17f8830982b 0x2ab2610c47f0902) (w 0x18a44664c238356 0x309e0e481f2984b 0x140c43788cd035a 0x9d456f4c298a36))) (q (q (w 0x18144448c2b81d2 0x30be22388bc985b 0x40c185811f1852 0x25943c7862f020e) (w 0x42446083110852 0xc2c61680f5061e 0x18ba614c1070206 0xc2c6168c2909ea)) (q (w 0x25943c781070206 0x42446083110852 0x236a614c0f5061e 0x30a66148c2d8892) (w 0xf843d181731145 0x231445e88d70902 0x238c226844f1346 0x1834309861711b6))))) (q (q (q (q (w 0x41446088311852 0x20c618780f50212 0x147c35a867b0c65 0x186430b88cd11c6) (w 0x113421e88c51182 0x23444ff444d8c1a 0x30c621c88c09853 0x113622688db0c26)) (q (w 0x2312619c2af1145 0x30cc4374c358886 0x135261bc5231867 0x30cc25d8c29034e) (w 0x8a426a4c33986e 0x236c28f8ba91852 0x21ba5d4c4bb1866 0x18bc46b81c90a2e))) (q (q (w 0x16042ea856f09da 0x2ee433a867311be 0x25943a1878f0f72 0xc4418781d908fe) (w 0x113461884bb0c52 0x112446d8ba911c6 0x305660a8c189853 0x12ec2688c291869)) (q (w 0x7644b3830c9833 0x110c21c88c51182 0x235c45e8311061e 0x236c60c851d0a42) (w 0xc365d488e30892 0x19042b786870cc5 0x6f43028c1a92cf 0x1dbc3c784e30c5e)))) (q (q (q (w 0xc4c187874112ca 0x306661084229753 0xc3c47186271752 0x2ff25d4c5030622) (w 0x11fc4b287430f1e 0x23144608ba903b2 0xc3c28184430872 0x11344188c2f0622)) (q (w 0xc36616830d119a 0x1e3c226c9651831 0x184c30185090c5e 0xc44187844911b6) (w 0xc2a418c30d1192 0xa7c0d481070206 0x83c152827b1112 0x7cc132825f1146))) (q (q (w 0x21bc0e4807d03ea 0x13d42878511117a 0x108c4b2878f0c5e 0xc3c46686291842) (w 0x184c46b831111a2 0xc3c2264ba98c06 0x13e456086130622 0x113630986031752)) (q (w 0x30b25d4c6910c65 0xc344648831089a 0x724437430d9862 0x113627c8511119a) (w 0x30d2418cb770c5d 0x72414f430d861a 0x140c6128c1496ef 0xc3c60c4bfd89ea))))))))) (q (q (q (q (q (q (q (q (w 0x308a60ac6130622 0x23244378c1984ea 0xa9430182af1112 0x30544b2878f0c5e) (w 0x10e446288c10c26 0x305661688a30886 0x21bc2fd89f509dd 0x13e4288829f119a)) (q (w 0xca419588c9089a 0x112446d8bfd117a 0x113660a84f5061a 0x23345fe84f91489) (w 0x1134310862911b6 0x10a2226cc15061a 0x184c301850f159e 0x230407a8311061e))) (q (q (w 0x22f419888c90212 0xc3422688530656 0x1864595430d985a 0x11362928ba88657) (w 0x1352437c1ab0819 0x1dc0f948bd882e 0x9dc14748c98a5a 0x97c0fa48cd8356)) (q (w 0x188c2784a45838a 0xcc0da4acf8b2e 0x2cae176880e836b 0x137c2718239037d) (w 0x305625d88be97fb 0x306e13a80f10525 0x30860c381730f81 0x19da50fc185143d)))) (q (q (q (w 0x1e2a611c20f05ce 0x1ff400680110026 0x102406f86ac984b 0x28dc5f5820e9853) (w 0x24ba5f5c2fb05ea 0x298a616c5030a2a 0x298e33386630456 0xc6018802703d9)) (q (w 0x30be1f181710955 0x7c2618c0e714a5 0x30ce03981a504c6 0x216a60ac5231829) (w 0x141427c884b10de 0x2bb44d98424986b 0x111442a4c378676 0x110442c847f186e))) (q (q (w 0xe7c2e64c39832e 0xb6c05c4c3b8666 0x118c4044c3d88c6 0x1d5c51e84a705d2) (w 0x256c10787b90346 0x3e4570882905ea 0x185c310886101ea 0xab4041818508fe)) (q (w 0x13c419a842485d3 0x1ed442e8a210a56 0x21bc42d895b1872 0x2e9c07882490382) (w 0x218425384631012 0x11fc30b862104ea 0xba41568083030a 0xba623f861703be))))) (q (q (q (q (w 0x13c64b2897f1421 0x16ac5a14a118c2e 0x1a440d5855b10c6 0x28dc531828f0cd2) (w 0x27418445ab90c2 0x276047812d027a 0xbec414815902aa 0x1b2c35c86d70b56)) (q (w 0x109c372837d0e8a 0x2c9431a85d5076a 0xc339867512be 0x21440ff81fb000a) (w 0x1c1430b827510be 0x115c25583950ebe 0x11fc508874f094e 0x1b2c35c809c827b))) (q (q (w 0xedc22a86e506fa 0xc25584a7072a 0x21440ff81fb000a 0x1d5c0ac815510be) (w 0x1eec3dc870f0dae 0x2aba002c48502e6 0x30dc42e40318062 0x123442d809d90aa)) (q (w 0x215c29a853f0a56 0x65c023811303ea 0x14ac04e41fb81ea 0x4f204ec1970a7e) (w 0x18cc3498859000a 0x162468621013a 0x215c3f2885b02d6 0x43408180bd11a6)))) (q (q (q (w 0x3d401881fb0e56 0x1cac0738ade8063 0x27613a81070206 0x27409ec2ad0fc9) (w 0xf8c2278854813b 0x1fbc01680a90f86 0x27ec07383d3081a 0x41c08188570e56)) (q (w 0x121415687e50212 0x20240b3844110b2 0xc4425809d1352 0x213c07a882910d2) (w 0x90c123823d05fa 0x9d41018ae105f6 0x1410240318c42 0x3d442d816b0606))) (q (q (w 0x43c41481070fca 0x2f4395811310ae 0x28dc54282750522 0x213c33688610062) (w 0x27fc0d18b9a800b 0x21840188a37051e 0xb2405f409d84ea 0x724107872b097a)) (q (w 0x9d443081a3038e 0x3ac09e40bf8c42 0x2fc09ec84f1096 0x18844348005053e) (w 0x28dc1488a85051e 0x27413a88610062 0x140d5813c800b 0xc451b8291051e)))))) (q (q (q (q (q (w 0x1caa002c27510c2 0xab4425403181e6 0x28f411081ec813b 0xab404189ff0346) (w 0x110442c82e910d2 0x11c089805110ae 0xc4002886710c2 0x27fc4344051817a)) (q (w 0x218421b885705d2 0x9d4220885914a6 0x146028800510ce 0x213a09ec3e11455) (w 0x37c3c3405180a2 0x14570886105c6 0xc4310827500a2 0xb8c3c3829f038e))) (q (q (w 0x144570800504ea 0x213c04e88610c42 0x2740d580be800b 0xa44542828f053e) (w 0x18845708275000a 0x1f92002c84f00a2 0x1600280318892 0x65c30c833b09c5)) (q (w 0x160c27040518336 0x2fe431809d90ba 0xb2c20c8457156d 0x2ab414884cd03f7) (w 0x17ac1ff827501d6 0x18dc27a862f0f22 0x2194300860f0336 0xa420ffc199000a)))) (q (q (q (w 0xc740fdc0eb03f6 0xffc0ff885b098e 0x18bc3c889610bd6 0x9d40cd81950332) (w 0x2194307860109ea 0x2fa0ffc637000a 0xacc42585230a66 0x183c27a819b032e)) (q (w 0xd1205fc78f0ed2 0x138c2c686bd0802 0x149c388885d09c2 0x157419188630e26) (w 0x216c5a184c70ace 0x2fc4b085eb0ed2 0x6640cb87910f1e 0x66c0ca80030002))) (q (q (w 0x180427a885f10a2 0x18bc1a986370c1e 0x2194307860109ea 0x600281ff0fca) (w 0xa42001c0f3137d 0x43406f8ae1028a 0x276a0a2c62b04ea 0x51439582e98226)) (q (w 0x215c31585ff0006 0x14a442e84bd00a2 0xffc2ae884b10c6 0x1da442d82b31686) (w 0x1e3c05f89610bd6 0x442a862f0f22 0x183c31b81ff0fca 0x13d413a819b0332))))) (q (q (q (q (w 0x600288650c02 0xba439580df15cd 0x516313827510c2 0x66613a886115cd) (w 0x3ac3f282b1109d 0x21a400288650332 0xabc42740018002 0x2154296809c83ff)) (q (w 0x1f940bb8b2e813b 0x10e43b9880910d2 0xce44fe8003028a 0x144271839b10ae) (w 0x1da43ab8b43098e 0x1e443c7879912c2 0x217430186110c5e 0x14f4294885b10aa))) (q (q (w 0x6540cb85a90a66 0x9d442881f90336 0x213c000886709ea 0xa7a0a2c00510ca) (w 0x72441488570222 0x1504242847f0c52 0x183c431835317aa 0x65c307809d10ca)) (q (w 0x218c27a88650336 0x7e615887e4813b 0x14432819901d6 0x6ac55687e48647) (w 0x1e5c3b7809d017e 0xc8c434860f0c5e 0x514002886509ea 0x9d44fe880902fe)))) (q (q (q (w 0x6427800110ce 0x216c0d58aad03f1 0x219413a80010c06 0xa7a000c84f000a) (w 0x39c39581c7020e 0x9d4313819901ae 0x140ff8864813b 0x215a000c0011096)) (q (w 0x215442e8aed0866 0x14cc29e852910b6 0x1da40008859032e 0x39c55740bf8f1e) (w 0x41c081872a828b 0x18bc05f85408333 0x180c56e844b0c52 0x13d4430886f10b6))) (q (q (w 0x66404e88690c1e 0x2164546884b028a 0x219415887e50002 0x1f94075884f000a) (w 0x14432884f0562 0xf4c60388588003 0x48c1bd844b02c6 0xc7442a833500fa)) (q (w 0x1d5c263805109c6 0x1e3c3cc89610ed2 0x66c0ca81970f22 0x189c434860d0002) (w 0x217461a862b10ae 0x21bc42d86030c52 0x18bc002886501d6 0x21bc61a885b0c06))))))) (q (q (q (q (q (q (w 0x1834002886501d6 0x26fa000c62910ba 0x4028c19901ce 0x9d4028400184ea) (w 0x27613a8aac80a3 0x2740d189ff15b9 0x2fe000805110c2 0x2fc06b80e70e55)) (q (w 0x4028829f038e 0x9c0f9400184ea 0x8f40f740518352 0x219400081f8817f) (w 0x9d40014001800a 0x6000884e832b 0x219400081ff1095 0x7345534001800a))) (q (q (w 0x65e4de8426800b 0x295a0ccc46f0cc5 0xe6c1ad419b835e 0x7fe5c484e083f3) (w 0x14ec191c68b0c65 0x18dc23f866e8673 0xede23189cc868b 0x2e4a293c3e30959)) (q (w 0xf2c1a741c5838a 0x1b409145ab89da 0xa8c42646cb820e 0xca420c47118002) (w 0x4152884c8e27 0x213c38880308003 0x2194000884e8063 0x8b42bd40018062)))) (q (q (q (w 0x9745434031875a 0xeb61ca8468845b 0x2fda002c6290009 0x2a3c54447118d16) (w 0xc3618687ec8e57 0x1c421c8c3130721 0x13e45b747118c46 0x17630e805c8ee7)) (q (w 0xba23e1c6911311 0x14a452242e98c56 0x71629481c48fcb 0x23523f6c4f7167d) (w 0x190446748098a16 0x85630382149053 0x2682425c6411675 0x176450c484d96c6))) (q (q (w 0x21465818b46909f 0x12e204dc6190135 0x185c0cb44b98916 0x215623f89fa832f) (w 0x126624c83890935 0x268a24dc2af0105 0x18543f648578c36 0x212e342884a8fdb)) (q (w 0x2f1a1a2c6170689 0xf5c25c485988fe 0x220403d87da8973 0x220403788dc90b7) (w 0x7fe30a81fe90bb 0x3c41768ab513d1 0xc40a7485f88e6 0x2e141808af890c3))))) (q (q (q (q (w 0x11fc24088bb105e 0x14ec5d443019166 0x2196348885e90c7 0x22a2433c3a70cd5) (w 0x1b1c5414869886e 0x10940db8745081a 0x2b8417d80f51532 0x188420d8a3705d6)) (q (w 0x2c8c20a8290919f 0x22ac52c8301119e 0x1fac0338a8d04ea 0x21a419d88651166) (w 0x1a44297853b10da 0x14e44538525115e 0xc063488afb0892 0xcec20180f70851))) (q (q (w 0x14ec57d45398c32 0x233e29a81ee90cb 0x23561f0855d12d5 0x262630986191261) (w 0x12dc4d0c33b09bd 0xd6c1ff8b149347 0x1c9c3c789650846 0x24845b649a98f32)) (q (w 0x26fe31385fe937b 0xbac33549db8c82 0xec0df466b8aee 0x27ee07b842693d3) (w 0x27f603681c703e5 0x157450e8b1d0ea1 0x18bc5dd84ac9433 0x186419d8428948b)))) (q (q (q (w 0xc7c2af84c29507 0x1062543c5e70bb2 0x2ab21b3c9e106ce 0x242a553c0eb17ce) (w 0x212255ac4850902 0x2ad655a883708fe 0x2b54491850f11e5 0x235630388d495ab)) (q (w 0x10923c1c55d0f05 0xa644454ae7934e 0xf9c1f188f28533 0x34009879e95f3) (w 0x28ba58ac7d70022 0x54c2114b3b8d0a 0x16da0a9c33b1506 0x2a2259fc2310472))) (q (q (w 0xb643294b439356 0x274e4e98674968f 0x13141cd85610dd1 0x19ba5b6c001098e) (w 0x109a5b7c63d090e 0x1062244c0f90912 0xe542534b858bf2 0x45454b898956)) (q (w 0x2a860008aa09517 0x1a7a46cc00111b1 0x4003469f8002 0x1aae00086aa800f) (w 0x1aa2352c0010d49 0x437546a98002 0x1b9e00086e68dd7 0x802351c0010d45)))))) (q (q (q (q (q (w 0x447242018002 0x1ba600086e891cb 0x1b3a38cc0010e31 0x177c2f240018002) (w 0x179621c89068bbf 0x11243f946cf9002 0x1b3e3678b93886e 0xfac2c88bbb92a6)) (q (w 0x1ba439c877904a6 0x2e242d783b50dc6 0x8d4186854d0956 0x1b40e381f487d7) (w 0x2f9e54a81ba8e73 0x1d5c38383eb0611 0x1bcc37b86f512ca 0x2c9433a895f02e6))) (q (q (w 0xfae24286730c7e 0x1bce3fc80790fa9 0xa8c12c8bdd0392 0x1b3a37ac2a10106) (w 0x12ac3a7896503b2 0x257c2c883db0776 0x26621ddc4850cea 0x2e243a789651776)) (q (w 0x1bd412d83bb1542 0x257c0b981f703de 0xa8c18682a5164a 0x1bb412582a10106) (w 0x153411a82010ef2 0x1214339863f0cea 0x1ffc42c87f88777 0x14ac36784491332)))) (q (q (q (w 0x257c10983bb0a76 0x20c1f58289033a 0x177c15282a30542 0xeee24286730baa) (w 0xf6e4cc83e11371 0x21922c8c4490ffd 0x112440186f58d22 0x256c1ed85910def)) (q (w 0xa8404182a3054a 0xeee1dd8173090a 0x12a42dc839d0dd1 0x23d449283e1033e) (w 0x1624498852d0a46 0x13d42a68a010b16 0x1c343ab870b0f0a 0xe7425443db8612))) (q (q (w 0x1ba418f83dd0986 0x24942c6858f033e 0x14f4299893111ea 0x1d5c1ed89470a52) (w 0xc24383870d12c2 0x30ba1edc4f50a9a 0x254c2f244a9890a 0x23d4254874f12ca)) (q (w 0x96c294853d1262 0x1bb4400895f128e 0x19d411a854d0402 0x179624286730c7e) (w 0x24c403c81c903d9 0x179412c8bdd0fb6 0x19d41ed824b0426 0xc3431f85e1164a))))) (q (q (q (q (w 0x20c1f58289033a 0xeec15188010542 0x177c33985d5054a 0x31a1edc173090a) (w 0x102c18182c70242 0x1d3c4b28953120e 0x23d4498827d0952 0x72443888dd0fb6)) (q (w 0x1d403c807d0382 0x19b412581f703de 0x27f4242895f02a2 0x30bc4cc40c79002) (w 0x21c414f4121890a 0x724613897100ea 0x9a40fb42c78c52 0x4844a387db00f2))) (q (q (w 0x1d5c16389310b06 0xf6c06383090e1a 0xa240ce83bb1002 0xa8c150808307d6) (w 0x16042ef8173054a 0x121433985d50cea 0xeb4372874a818f 0xa1e14380c68243)) (q (w 0x5540ab803d0d55 0xf6068813b0196 0xdf435e8747075a 0x129c2558b89076a) (w 0x1c14369854d0197 0x7d2068c70d0eae 0x249403c81c90a46 0x16245b687db1262)))) (q (q (q (w 0x153412c85ad17ba 0x18fc2f085d5164a 0x19d411a824b0ce6 0x14a44fc42c7890a) (w 0x7644a983351262 0xb1c4a386cf1332 0xa9440080d10612 0x257c0b98a210ec6)) (q (w 0x2c944ad86750b02 0xa1c151830d018e 0x1d4c0654287890a 0xa8c18682870daa) (w 0x256c33a854d02e6 0x32e0638485164a 0x32c143c2a10105 0x1aa436e81be8197))) (q (q (w 0xeee0598043058f 0x2d4163c03f058d 0x13741dd815502b2 0x2cc05a81548777) (w 0x55e1e08156816b 0x118409d803d06fa 0x4b40ab403d8a9a 0x11a43a386c90d7a)) (q (w 0xcd44fc412d8a9a 0x24144a981d9125e 0x1ffc227843d11e6 0x2d4412986e88277) (w 0x200c3108ba882af 0xf6e07f842684a7 0x1a9400c80211451 0x2d44cc8b9307b6)))))))) (q (q (q (q (q (q (q (w 0x1d6c3a786d712ca 0x16b412a84ab0dce 0x15344af81730b5e 0xc3431686730c7e) (w 0x662428675046a 0x14ac29f8acb125d 0x1bdc09d40218a76 0x8620d81d90042)) (q (w 0x129c5c4803d0259 0x259436b874f016a 0x845c9403d8e8a 0x3441848019007a) (w 0x5cc151830d050e 0x256c33a858112be 0x1214339863f164a 0xa7a00cc0cb018e))) (q (q (w 0xa8c367402192e2 0x6600c860f0c2e 0x12ec0e4852309d9 0x12ac1f08590807b) (w 0xa8c3dc8757090a 0x5cc00c82870a76 0xa240958718818f 0x157c31f8273057a)) (q (w 0x1b6426284c70402 0x1140f681bf033a 0x160c03c8ae5037a 0x12dc3f6825104aa) (w 0x23cc58886150c16 0x31c47788ed11d6 0x1db43d989610d66 0xa84184824b0f6a)))) (q (q (q (w 0x14d4295853b09ea 0x1eec38782870a7e 0x1ffa063c1730032 0x14fc06387f113ba) (w 0x1ee43ab84850a76 0x5cc00c82870546 0x15ac1188aec818f 0x1bc43bb87f304b6)) (q (w 0xdf437f8217086e 0x182431b84590ca2 0xf541f087ff04a6 0x12142558b89185e) (w 0xa22065c7fb061a 0x32c4cb40d184e6 0x1ed43b687b312d2 0xa8418487b90eae))) (q (q (w 0x1eec38782a3018e 0x2d6a065c1730032 0x1e2c0fe82330162 0x1b34378806b04b6) (w 0xf541f1837d0f7a 0x16c410b84450fe2 0x18dc53984590ca2 0x1fec18684850c12)) (q (w 0x1fc403d87bc8163 0x94c3ff83e104b2 0xa42558b890162 0x1fe40e481f503de) (w 0x129c15086d70196 0x92c1518287018e 0x1d5c3dd870f0612 0x643d989690f72))))) (q (q (q (q (w 0x1f72058c48502e6 0x2c2063c8f707c6 0xd4c4cc40b18892 0x2341e780a88197) (w 0xdfc2b78c230b9a 0x18dc5c08650825b 0x19b44a686990c12 0x4b609681ba8277)) (q (w 0x12dc263835509c5 0x1ecc4b0860b09f6 0x17320fec7b50eda 0x6b42b7812d0b4e) (w 0x4ec0fe8925034e 0x7240e089310c2a 0x7dc0fa819d037a 0xf843ed894700f2))) (q (q (w 0xf4c06588f5185e 0xa0425384ab08ae 0x25a4242849d0cda 0x92c3dc87570f66) (w 0x200449e82870612 0x1c3c15182a50162 0x32e0b980190f76 0x14cc47a83e1128d)) (q (w 0x344100412d8a6e 0x96c26f86ed0776 0x131c10b832106aa 0x12dc0fe8b57098a) (w 0x251c29489310c2a 0x1b5c24283e107c6 0x1ecc4b087bb0d66 0x13d449d87b50eda)))) (q (q (q (w 0x34609689250c16 0x24c44a385b10235 0x34447a852d0a7a 0x249430587b312c2) (w 0x6f459c40d1825a 0x24c40f689470c2a 0x13d4296807d0a7a 0x18ec09582bc8277)) (q (w 0x130c39482010ada 0xd5437686ef0d4a 0x2d5c271825b067e 0x7b430a84b7037a) (w 0x1f6c29480791262 0xf841f183dd128e 0x84c0d0813b11ea 0x182c068819d0506))) (q (q (w 0x1ecc4b0812d124a 0x24ec12587b50eda 0x200406584ab09ea 0xa84143830d0162) (w 0x1d5c18482a50546 0x643dd87b90e1e 0x7fa00cc173090a 0x2c625b858309ee)) (q (w 0x32e37386db037d 0x274a068c61b1675 0xf842db412b87c2 0x34008878c825b) (w 0xdf209dc9130026 0x17645db41a18d56 0xe9443341fd8ea6 0x7d401481ee83ff)))))) (q (q (q (q (q (w 0x8ce57b80828427 0x119a139ca4113ed 0x1362141c6bd0e8e 0xecc2d941b18362) (w 0x1e3c4bf85890cde 0xbc215ec7970f0a 0x1cb21d2c2030412 0x2dda1ddc47d08f2)) (q (w 0x3cc20c43db8c52 0x123407c842687d7 0x72427944678c2e 0x12a6314803c88d3) (w 0x155c2a985211809 0x1486025834e89bb 0x155c2aa86291625 0x103e20785fe8adb))) (q (q (w 0x16b608181070e05 0x30122d7c63712e5 0x28322d8c5570aa6 0x14d457d45df8b06) (w 0x16c62d888f08bcb 0x122c1cb873707d1 0x65c2db8b6f08fe 0x23442a485830f26)) (q (w 0x159437443e98c22 0x15642a981988acb 0x182e22089128333 0x24f235ec46f1225) (w 0x16c449046c98892 0x1b3619d835a8b63 0x1564202862b0bfd 0x23c2369c2750aae)))) (q (q (q (w 0x18dc327444b8896 0x137626e88f08dab 0x6d626981b509a1 0x48a373c1e109a5) (w 0x2a3404146ed81c2 0x1a5c1fc85c88ddf 0x154c2aa805d1226 0xffc2ff43f98aae)) (q (w 0x210237bc5570ab2 0x24f2385c48105fe 0x22cc1fc870d8936 0x82c103826d04d6) (w 0xfe613a8aa684d7 0x9b413585250e19 0x9ae459820b040e 0x1ff238cc2a51131))) (q (q (w 0xa941588899013a 0x24f40f4c1e91166 0x134a394c26b0a56 0x83410589211386) (w 0x15b239bc5570aa6 0x1ff2135c26b0e52 0x1d1e08487298562 0x155c2aa862908d1)) (q (w 0x2264301873688d3 0xfa23a5c2a50c5e 0x17844d084df0842 0x13f42c18afd0cea) (w 0x92c3eb82691272 0x2594135892d0c22 0x1ff21f4c97f0ed2 0xa9415888991502))))) (q (q (q (q (w 0x108616585f31166 0x38c09181e70525 0x20843fe8899020a 0x5ec0c082a51082) (w 0x1084184816302de 0x17cc459824b07d2 0x1e5c3c2879b0e1e 0x1cda0f3c62b1206)) (q (w 0xa943a5889909f2 0x9ac49686111166 0x1086562841887d3 0x1e3c0f386271289) (w 0xa9445941e787d2 0x54c225891287d3 0x9d442086f702e6 0xc2415887fd05fe))) (q (q (w 0x22640f388b30496 0x1e6c387890307d2 0x13e4317878f12ca 0x9ac49686110c06) (w 0xa7c08287fc82a7 0x82c18182750562 0x79c0a988b3041a 0x27ba0a9c3e91132)) (q (w 0x155c2ac8275081e 0x1cdc0f381530596 0x13120a9c3e91132 0xa7a10cc219043a) (w 0x22640a982750e8e 0x54e45981e707d2 0x79e27c85030b61 0x51431385ad053d)))) (q (q (q (w 0xac444c87fd04ea 0x28ec50c421d854a 0xccc0ce85fd11e2 0xa4422284bf09ee) (w 0x1cdc0788959052e 0xb5416d88991042 0x9ac49683850596 0x1ff40c28a031282)) (q (w 0x1ff2225c8b30892 0x1cec18445b18546 0x112c30c8481084e 0x3d421688411206) (w 0xa7c49c83ff05fe 0x18cc13a868b0bfe 0x15640c282a31132 0x9ac496824b0aae))) (q (q (w 0x22cc22089130c36 0x1ff2216c153127a 0x24f4216844b8892 0xc381442d82a6) (w 0xa7c0628303021e 0xa8c44c82750bfe 0x82c2ac84490ffa 0x24f44598557041a)) (q (w 0x24f4310842d02a6 0x13dc2ef415382a6 0x10b623f8bc88607 0x11243fe82ad10f9) (w 0x1c3445981530bbf 0x125a0a9c1531166 0xe3c1c581050212 0x1cee19d8bf08def))))))) (q (q (q (q (q (w 0xe2c17f843d092d 0x156430d8683071e 0x29843fe849d0aaa 0x1d1e0e988b30e1a) (w 0x9d434186f7053d 0xac444c87fd0c4e 0x22cc2aa8559054a 0x35438146f7893a)) (q (w 0x1ff4410812314f2 0xd3402b818502fe 0x210421e815f02c2 0x58c0c281730ffa) (w 0x1a0c0f5826b1166 0x9bc2aa85590c36 0x14ec1fd82070416 0x24f429f849d070a))) (q (q (w 0x54c3a3887d0dee 0x15744a040d58716 0xb2c3c28b990b72 0x35425589b90eaa) (w 0x1a0c49c847707c2 0x186c29d892111e2 0x1bdc49e85350a7e 0x15542ac874710fa)) (q (w 0x13d4459824b0aa6 0x87449e40d582a6 0x3542e3826d1166 0x18c4105820702a6) (w 0x1bba06ac15301aa 0x354489815303d2 0x57c220893c82bf 0x271206ac0d51226)))) (q (q (q (w 0x1dc43b787430f6e 0xab4225415f88fe 0x7ae2ef88b282c3 0x66210ec4371205) (w 0x244c2ae89410d26 0x1da43bf812d0b6a 0x185427a824b1342 0x248425b853f11e2)) (q (w 0x14ec49c85830a6a 0x3544a2815303d6 0x10c20ccc26b125a 0x1fb419a81111412) (w 0x11dc24287691082 0x244c096812b0efe 0x664481861f0876 0x248447889390b06))) (q (q (w 0x7ac29a853f0a76 0x25140a984f50496 0x356135892d01aa 0x4b630286d31131) (w 0x24f40a981e90935 0x1ca206ac8b301aa 0x1cea0a9c8b30872 0x1d2a0ccc9650ed2)) (q (w 0x354459849b03c6 0x7a6135892d0c22 0x6620f5c1e30dcd 0x6f40f4878f0e16) (w 0x24b4281861101aa 0x154c0f5426f84d6 0x25d20f5c0d50aae 0x11dc0f5826d0d1e))))) (q (q (q (q (w 0x138c49085e70846 0x81c4b2876915da 0x6f410585550ab2 0xcec281861101aa) (w 0x9bc489826b125a 0x81c3c781e8840f 0x23c428181531206 0x126a0a9c26b125a)) (q (w 0x6f4576892103d6 0x7a43c7876901aa 0x24b447885031166 0x10cc481420784d6) (w 0x115c358426d840e 0x61c2e48a450d32 0x9a43eb83fd07c6 0x248457285831272))) (q (q (w 0x15542ac81e303d6 0x92c2a9838b070a 0x184431680d5037a 0x1e3c3b4879b0e1e) (w 0x7a4096826d1226 0x24b447885031166 0x240c0a9894504d6 0x4b6459849b040e)) (q (w 0x22cc09684470e51 0x54e2c386e8825b 0x188413a840f0819 0x24f40f085570ab2) (w 0x1b2206ac0d5025a 0x226445985b1025a 0x58449e40d581aa 0x22cc06a887d025a)))) (q (q (w 0x4b631b865081ab 0x1d3c2f087691341 0xf8427f84ab1686 0x58623f85830c2a) (w 0x10dc222890311e2 0x1a4449c8685128a 0x155c2aa805d125a 0x2bec3498913030a)) (w 0x78622487fd1166 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3813588059840100953665745196412329075820142596),(1,99517749076101),(2,1071984270167023791),(3,1769950938648330244),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(12,4685909879624235917343),(16,9076870068535265902742),(24,131957302001805),(30,1108016365720871081),(33,108203214755541699262603271),(39,6494006103054195196039),(40,8560104494653659848837),(42,135253286338695),(46,9187550532977523703905),(48,9408961004756541432034),(65,1376296),(73,38884340957047103400135936313234882695),(77,124825649627337670324174870),(78,12148048025),(79,9445818464107209556049),(88,4685981958111746572326),(90,10551960966121102942227),(92,309521886338924840862301519904),(93,129660319644891343849947155),(95,1044931332160143524),(96,981886983952621719),(99,9298059812248247607377),(101,32038674249289998237229062),(104,1148557009912447198),(106,1925297),(110,7748434239113395355795),(128,14757530380152145592326),(141,107598678099293235598630948),(144,2515281262251981717995589676318748),(149,314470926191642827008533667888),(150,14020097521899197530172),(151,87421711728787),(155,12618036868861838041110),(157,1008926177124515936),(158,279805884528888644087987830792),(162,99517144965253),(169,18777597050402363529304283675741339692),(171,1248986025796747394734326425294449235749904430),(175,1616862091724644422),(176,38387564200849228427763744),(202,12148088965),(203,115465033918161135642271766),(204,1022574139598789428403421913126),(205,9335097462319832539309),(208,262470492037476332790507159556),(216,8707908163811694452869),(218,71335183677961894102401192),(220,38387896309796550080167968),(223,1324083581899038726),(226,9076883578782177681577),(229,8560329678483520290951),(232,1035943924047462534),(236,12618144956902162448454),(238,8560081976655388745861),(239,1589840495839723614),(240,139104932946152),(243,1058473463901921383),(252,99135939067026007887781958),(253,4259791343972711725669464348237928),(254,1589837196834963539),(255,1153060606586691772),(256,1769972931565568044),(258,1026924081684324520),(265,1044931881915957381),(266,14020088513049668231213),(268,107598678058756990325727277),(270,16712032342),(275,125355601207437),(278,62870599741582824055120008),(281,136351522816152),(290,53199193175658590463164552),(297,9187564043771103379480),(313,589330189420618157237992784041),(319,9335160511064274591891),(321,262472305979671133941301526556),(323,11274821685),(332,63145550647122476797166260155119534116),(350,933445177517486532621052477519),(355,19948973304261589441044484),(368,117268165960611931365933084),(369,1053946228801650845),(371,1139539361270186141),(372,118209446748295),(384,1139547611097112640),(385,38388006990269789034553392),(389,80273342496835),(390,548888),(394,108311694327940),(395,109411205955716),(396,116008275722372),(397,124804368744580),(401,1148554810687889640),(402,1459221259950268420),(405,3992298939355397884763522994130084965454069833),(409,1026932878649892996),(412,1148554810687889577),(418,14093884498193632993367),(422,1035945575865450695),(423,963883583378350214),(424,1035945575462789254),(428,1544804499565846615),(435,8117513258868225253510),(446,15053020595190753755202),(448,112709740839044),(451,113809252466820),(454,120406322233476),(456,222108194734179),(466,103915929854108),(470,12839492372788973019164),(475,5645374791625588056116),(476,7261974183562103984810181383544864),(477,119687567288493311217205314),(481,68629144009654251201440942259461283910),(484,1144046262788169902),(493,127005539770518),(500,15771574325),(501,990907379897245829),(508,1026920232118329476),(518,12148048020),(519,1126035161940902037),(528,7221082575991346526734764930252836),(530,1540282755446259734),(533,12618009843414641926169),(534,2576123542325352418222633778413576),(549,16712032280),(550,1139547611433148647),(563,12618144951404268347417),(564,129208120033449),(580,103367511418527590241263641),(588,1144037465621446814),(589,11275280449),(596,130857387729065),(604,15237582624165011775561),(606,15436906723),(622,129208120287304),(628,72845455238512379174199438),(632,15237582626914260672534),(649,1080989261941514281),(656,963883583378350217),(659,12986944727637813362705),(668,12618036865012607426579),(680,1720444884563615838),(690,20771479616327491572077834781940203566),(693,13429734148748914294828),(694,129208187412649),(701,1080994217999302828),(702,76171182140357687318487176),(703,1135037413527748780),(712,136905304703000),(713,13503584177088541343790),(714,13503584176538181550126),(721,633902378359608698477062373582),(722,1144046262788145326),(723,1144045712428351662),(725,4990047236500344315685013342699654),(726,129202885156996),(727,14093884498194169995367),(735,77380587633869978248642737),(750,1139547611433148645),(754,140754200338601),(757,126035018231867610875183154),(773,16712032352),(804,1144052860663316666),(821,9445872508950931742893),(826,210015244632158),(827,1139540462862303419),(828,141304157659354),(847,1751936540138848260),(848,314474553079800153585719427120),(849,1751958533056086060),(850,1787965337157812228),(851,5192920853161189796119410466226348),(852,1823994134176776196),(853,1842008532686258180),(854,7748447747163028619411),(855,15385147574505182167132),(857,3547445),(858,1121527164602982497),(859,3318031),(860,3350799),(862,139103993307232),(864,12986944728737324933137),(866,2109568691251538281200733216997384),(867,3547417),(869,761196308224704647),(870,99135754595085519656919108),(871,8053768216),(872,3547421),(874,14020097521899197530204),(875,3547423),(877,3252519),(879,3350823),(880,38387896309796549140422687),(881,14499618272979467206722),(882,14794766178158820032578),(884,262470492037476332793191841836),(885,1842030525603495980),(886,5903665252851260653701),(887,1843368),(888,3350833),(889,8486263457566811160592),(890,139104932995241),(892,125906229502109),(894,3350841),(895,14942340130748496445506),(896,14020088509750529499195),(900,2695489),(901,1148547104106078295),(902,136355213803585),(903,3547457),(904,140204444623079),(905,1031445275041407124),(906,3252549),(907,2990405),(908,129204696850497),(909,3219805),(910,3318087),(913,5213203265182545509298726564601992),(914,3481929),(915,3514697),(917,13245334269153927553118),(918,14610298737421724516418),(919,80273342496875),(920,756685010740740136),(921,1026900988382969956),(922,900800198816596040),(923,1058473467928977508),(924,1044931881915850887),(927,9076852026094377943188),(929,3514711),(932,80273342496832),(934,1134987379439861884),(939,3514721),(940,1143994578694602878),(942,1080944183911415920),(944,12986944728738600034329),(945,3449189),(946,3481957),(948,3383655),(950,3449191),(951,3481959),(953,13208413752811003355174),(954,963850593599782998),(957,1035908187637710950),(961,2535600817613557697238881398030353),(962,3481969),(963,1135006623846334612),(964,124826092412252981700476978),(965,684627416702812184),(966,1008886589873487968),(970,572025880273813598),(974,810728206269186100),(975,657604719426961424),(977,29319919505397767626555414),(978,36574286151890077655572502),(983,103366241001619),(984,84122774044736),(993,1139547611097506012),(994,1720444883154198615),(997,1026930674324283433),(1010,1085494515534733448),(1014,13208440776058035019846),(1015,8412530547011919970441),(1028,111225787599526599590420497),(1029,103669742959008987713650758),(1033,1117012568181407864),(1044,1148555905836744852),(1048,1616858794599284840),(1049,711649014467035166),(1061,1148557009912176828),(1062,8117134914162489327680),(1063,4612231011163079073852),(1064,9298185900393027739715),(1065,108312164229252),(1066,314466089639706037113791438870),(1067,140204444623077),(1069,9150490359409638965264),(1070,74960817064825511073480744),(1071,140754468380829),(1072,594282856124500891624589729940),(1073,1139547611433148585),(1076,16710811712),(1079,125906229469332),(1080,1116976830361927800),(1093,14020088513050473963580),(1106,1044962122311188646),(1118,1044961022799282325),(1119,1044962122311188649),(1121,9445872513899875238061),(1123,77380587633869427754893516),(1124,8523301078498788278405),(1125,131953275011216),(1126,1031427681311695017),(1127,9187509969790390550692),(1129,1031423831812767891),(1130,309519165702428384634585186336),(1132,3969690553638714945877731433676775144420655140),(1134,1116972980930379896),(1136,8486403092793753395252),(1138,8052963399303364416785811996065796),(1193,12618036868861838114889),(1194,12618036870511105556559),(1195,626473226892253885865344344117),(1197,1720444885033467998),(1198,6383316631413488566420),(1199,210015244501075),(1200,3416421),(1201,2353039321721917269672125079879748),(1202,3383639),(1203,1148557009375502556),(1204,3416445),(1205,309520072655047512638869700640),(1206,309521886338974382107604516896),(1207,37783433323428041827393568),(1208,1071984270166614182),(1211,544759509646406076895413289100),(1212,12654610563498200170504),(1213,1153061709319864540),(1214,1720444885033213983),(1215,3383679),(1216,3137917),(1217,38388006981251043833643039),(1218,2576175539736601708340871393149008),(1219,1157564209166024768),(1220,136354877857879),(1221,108203214782563847118823494),(1222,136901277843508),(1223,98964100153396),(1224,16710697024),(1225,8053653568),(1226,10268639304),(1228,8053653528),(1229,98966314745908),(1230,1724945185656176744),(1231,1157562001888608320),(1232,886400735498763035597200875593),(1233,886400735498763035597402202185),(1234,1148557009375428796),(1235,2892119),(1236,62644331797942882655582522572473442374),(1237,1724931989905735712),(1238,123155570753608),(1239,10268442696),(1240,1157494381789249600),(1241,2941271),(1242,10268246080),(1243,292183169190877664491053039648),(1244,29319919473864323226796064),(1245,8456241182),(1246,1026940575633997924),(1247,1148555359101272242),(1248,1153061709319864508),(1249,6863004042621361627236),(1251,1148557008301686972),(1252,8412724170455587283040),(1253,14020097521899197399100),(1254,84122639171612),(1255,5903665252851260727429),(1256,900804048113434676),(1258,1116976830227611700),(1259,1143998427991883828),(1260,1080948033208582196),(1261,1148557008368713906),(1262,12987016787982039982112),(1263,12617949331),(1264,109413554888838),(1265,846776247359185044),(1266,115465033918165533688782918),(1267,7305671843998910709895),(1268,1324083581899038729),(1269,139654620700759),(1270,77380587561800835915980974),(1271,12617949332),(1272,128655344148645),(1273,8855464059666629992472),(1274,8523301094991663906948),(1275,1071984270166769830),(1276,1071984270166769833),(1277,103367511432038389123325971),(1278,1044928033289609351),(1279,17114677420),(1280,314470925933343356385858289696),(1281,140204713124072),(1282,3449209),(1283,1720444884563509339),(1284,14161330326),(1285,140199679279254),(1287,1040442026653720711),(1288,1860056471401324566),(1289,118209446723734),(1290,139100368904340),(1291,1143998428126150782),(1293,314474553411886589506170372156),(1294,12987016787981905764384),(1295,711652310518341665),(1296,3449175),(1297,14130737436900431904790),(1298,14130737436900431904838),(1299,3449161),(1300,257520848090832965900827885576),(1301,257520848017045989606123896840),(1302,257520848090832965900962103304),(1303,9445881522749001547998),(1304,12987016787982039646225),(1305,623994323983129723818510745796),(1306,140754200363239),(1307,1139539361270243502),(1308,103367843513964111937658905),(1309,115461875466333),(1310,12617949348),(1311,62870046267194771252543621),(1312,8634116660276118233255),(1313,257520848017045989605989679112),(1314,299617157098853710880593018912),(1315,15200585535083281694728),(1316,851279847052804124),(1317,3023201),(1318,279807093712985204193264795680),(1319,2924873),(1320,103366241173637),(1321,99517749108884),(1322,66497856775238581375606917),(1323,9335097462319832473764),(1324,85768416796697),(1325,963862685005914137),(1326,117659019165721),(1327,98960341803033),(1328,15770918937),(1329,9445872513899673911470),(1330,1044961022799282309),(1331,139646432780313),(1332,127004800712744),(1333,29319661219450038192955414),(1334,9371909852130196578344),(1335,137455464104083),(1336,99136086640974748803276808),(1338,114852565098911132782731356),(1339,1544788004811014224),(1341,11806425149670160597009),(1342,702630265642000437),(1343,12618126954048994861126),(1345,12618036865013211799574),(1346,12617949317),(1347,107598567378292547061915721),(1348,14093884496544566927454),(1349,2150128559605231334346751075393563),(1350,1843241),(1351,3137895),(1352,1121531563320606945),(1353,2393596711475411674350242536931350),(1354,17047068830),(1355,708130115659367595909417508886),(1356,963857191877664901),(1357,138551150084252),(1358,567501386099662871),(1359,1144046262788087982),(1360,314470321470415540720478142508),(1361,108203214755541698256355366),(1362,12654934849062871531528),(1363,8412530547011920011396),(1364,15200626083974682902576),(1365,108203399286036679835312198),(1366,99517749035161),(1367,99517144924293),(1368,9076838540034976899143),(1369,135251875913751),(1370,1144031963700273247),(1371,4686036011203080978492),(1372,3088727),(1373,9371972920119112179817),(1374,299617157098853709230990049302),(1375,123705259261976),(1376,1855549574849921128),(1377,314474552120375782775898505247),(1379,12617949337),(1380,9445872513900143747260),(1381,8855401035659521876039),(1382,9076843046387410083975),(1383,9408924972660920205478),(1384,124807187701924),(1385,124806717800596),(1386,1080989268317249641),(1387,1080989263015518249),(1388,127005539614855),(1389,1720444884831887391),(1390,9372054003607793746068),(1391,1031423832416747653),(1392,135252078354582),(1393,9335183033458511675542),(1394,108203214782563847118823462),(1395,1589822351347335190),(1396,1724914395437727776),(1397,1080990362527146085),(1398,13208332683068834390054),(1399,38387896309791051716222998),(1400,4686035992509906411542),(1401,83571004407849),(1402,1148557008905412789),(1404,1080973868241920017),(1405,17181909224),(1406,1720444884832100455),(1407,1720444884832165982),(1408,950352440175247492),(1409,138553766912117),(1410,125356406153333),(1411,8412616116501197168692),(1412,9408924973760431595656),(1413,9408924972107674493094),(1414,1062977070912282825),(1415,810732055700734004),(1418,981897982155816976),(1419,106389641527147772022104089),(1420,6493974569610130817105),(1421,788217905451991176),(1422,126035128867289459990429732),(1423,107600485893721058859302980),(1424,1080994217999302821),(1425,77380587534779238151790760),(1426,1720444884563533915),(1427,123314603042287727034376258),(1428,111225344864159682825683021),(1429,1139514621720789020),(1430,1117018059497611305),(1431,12987079838376621506589),(1432,1080994217999442092),(1433,1153060607593251003),(1434,1026918033095172228),(1435,725166955476254736),(1438,119860593524800),(1439,13577312602188096593959),(1440,435807185773826451725500874887),(1442,14130629316420755996694),(1443,114852565098911131373150253),(1444,14020097521898996146236),(1445,14020088509750529450013),(1446,14093884496544902029359),(1447,479138177930515798609932275562850868928544),(1449,13134604256868827963428),(1450,14020088509750529368109),(1452,8117513251720191443078),(1454,980480551227314684194674253890),(1455,1720444884764835899),(1456,1157565308946219072),(1457,1157494381789184064),(1458,86441664311034065799340054),(1459,881448370657337264750505599044),(1460,108203214755541699463929863),(1461,108312969494662),(1462,32519705027659348935003224510071125509804759826468),(1464,9297974246605583335548),(1465,3088713),(1466,1720444884563640379),(1468,1148557009375543477),(1469,4686036011203685032030),(1470,72845418376549428609794188),(1471,2271899778577775274351287710793772),(1473,9076883579334148505775),(1474,124809335308436),(1475,981902380337037398),(1476,1585320401457225760),(1477,99135754586070623149162501),(1478,9335169515515287289976),(1479,9445872508951535780027),(1480,1026924081281597608),(1481,16710811672),(1482,314474553190431072933779046432),(1483,122408425186410819356295234),(1484,1148557009912430780),(1485,77078356174458872298643624),(1486,99515802632220),(1487,14093884498194169970782),(1488,1153061709319905485),(1489,72845455265533977341075596),(1490,107599010100150317097787465),(1491,1053941830553813149),(1493,1067478469435760772),(1494,12027664488512367419431),(1495,108203214755541699263078479),(1496,761188611106349120),(1497,14462814868921438027822),(1498,60450460408816211336028227),(1500,1720444885033271383),(1502,292183169190877666690411528214),(1503,515044718053547161499015979150),(1504,13872496543863466156105),(1505,12618126945802657652809),(1506,9445872513900143747292),(1507,38387564200847579160395849),(1509,12618126954048994861078),(1510,292183169190877664491052728342),(1511,299617157098853710880727236640),(1512,8855464068462723014696),(1513,13872496543863466238025),(1514,299617157098894243277373513760),(1515,111225344855152483302244369),(1516,37783285731457754636484630),(1517,1720444884228038750),(1518,14093884491596093464607),(1519,279807698175895011507852148768),(1520,1121523316177100897),(1521,1031427680908943508),(1522,9445881521099398504670),(1523,9371972909126613450884),(1524,8412530547011919970436),(1525,76473782516630371727483039),(1526,120960977502356),(1527,1139548160517439645),(1529,4686036011203013886025),(1530,8892375604550803300525),(1532,140754200436967),(1533,12986944724889504325663),(1534,7261830582517546880698291272876038),(1535,1544804499565822039),(1536,6235715653377287422097),(1537,9335137996365948010660),(1540,12987016787982039588881),(1541,1044962122512498852),(1542,4685968444013859700768),(1543,72845344589573134576918664),(1544,77380144848956864486310063),(1545,9150634525732254580777),(1546,127008962560169),(1547,12986944727638752886815),(1548,125906229469337),(1549,12148048029),(1550,1031423831812808851),(1551,135251071516819),(1552,711647912471830561),(1554,981897982155882520),(1555,1044962118485704840),(1556,99516138307731),(1557,125906229338245),(1558,1080990362527146057),(1559,12986944728737324982289),(1560,815249400700018821),(1561,8560068465856640852101),(1563,31133566520765789206003734),(1565,4888650045273936086626141507813508),(1566,309521886338924840860489351197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8a0f1c9651505 0x1c2c1f0833b01ea 0x29bc48188f11602 0x24b421b84450006) (w 0x1a2c49c855500c2 0x2bec3468913030a 0x17fc22487fd1166 0x186c2ab855904ea)) (q (w 0xab4151887d1132 0xe22487fd1166 0x2ff4030c6a90db9 0x19c3b480f703d3) (w 0x1d3c3d1805b00be 0x12dc19d84fb085a 0x11fc49683d30956 0x1740c285cd0c2e))) (q (q (w 0x244c34d890311e2 0x15542208437088a 0x35446885570aa6 0x1ff40f088b315f6) (w 0x226439b89450892 0x22cc15682a310fa 0xe00184490ffa 0x1db44a985e71341)) (q (w 0x11fc1a287b51442 0x10dc24b41e18c2a 0xe2c2d184af05fe 0xc29d852b071e) (w 0x7ae2ac85530cc6 0x81e1f0847f0949 0x268c3b887570d7a 0x8742c1861508ae)))) (q (q (q (w 0x156433181eb128a 0x14ac49684f50aa6 0x14fc47885351242 0x7ae001853b1272) (w 0x186419584010001 0xc842c284371206 0x1e145d284c30b66 0x1d544b089650ed2)) (q (w 0x61425587510e9e 0x13d4468854907c2 0x24b425b853f11e2 0x25042ae86071166) (w 0x24e429a892103d6 0x15642d184770c36 0xe2c001852b0a76 0x2bf2135c44b0c16))) (q (q (w 0x9b631b876f0f6e 0x160c13689a30439 0x250413589450c2a 0x14fc47884f503d6) (w 0x14d4490853b1272 0x7ae001852b125a 0x8762618a4f06b5 0xc43e863103d5)) (q (w 0x1ba2001c44b14c2 0x2a220f5c5610abe 0x2682135c615144a 0x9ac3da85e70eda) (w 0xcec2c186151512 0x9b63ab8a1c84d7 0xd82137c2170ad5 0x11fc5f9432b96e6))))) (q (q (q (q (w 0x120c2c6866e868b 0x9f408580dc870b 0x122c39640dd8812 0x7e00f84c68717) (w 0xf7418f8b670959 0x24f415888b2871f 0x1a921fec7fd0006 0x3ec355442d8806)) (q (w 0xcd423440f781ee 0x14c1a74433925a 0x10f631b8a888877 0x1d82225c4dd1241) (w 0xc7c1ad446988c6 0x12be22183fc892f 0xda61b8836909b1 0x1f5a1b8c4af1225))) (q (q (w 0xf4c1fb84ab030e 0x1fbc09144af86e2 0x12be25785cc89bb 0x7622a4c5e109c1) (w 0x11fc4af8bdb0866 0x157e4bf896506e2 0x154c2aa853d095d 0x254c21940d581aa)) (q (w 0x354478895f03b2 0xdc423f855f1272 0x1d5c3c7897f12ca 0x270c55640d58f32) (w 0x126c06a862f0c06 0x83410582751166 0xc49e861307fa 0xfa444c40d5928a)))) (q (q (q (w 0x356001893d01aa 0x82e45980030e19 0x16b42ff84091601 0x189c2ab8559028a) (w 0x82c13a83fd01aa 0xc49e88b30e32 0x82e03a86ec81ab 0x34e34f86bf01a5)) (q (w 0xff406a84391205 0x144428d844a81ab 0xc49e81e7125a 0x21f2106c0d509ea) (w 0x79c496820d0ada 0x35427a8003127a 0x1aac1a184288007 0x15a432840d581ee))) (q (q (w 0x83631d865083cf 0xdc641682ff1141 0xa7c31486271269 0x79e16c81e687d3) (w 0x27fa1fec2ff1071 0x38c50a44338006 0x1fac45c880f0897 0x154e0018ae2895f)) (q (w 0x282a2aac1cf09dd 0x18fc339455784ea 0x157e04880568ab3 0xe42257c4af110d) (w 0xe4619b833b0dfe 0x15862b7853109b1 0x224c44f89671135 0x1a54455456d9142)))))) (q (q (q (q (q (w 0x16c617f882e8b5b 0x2ea2e3c1070f19 0x1d3205dc12501fa 0x13422efc103020e) (w 0x1474268460b8bea 0xc107461f8976 0x24e0018092841f 0x1c8a31fc0030e7d)) (q (w 0xc35346838006 0xb9e00182e68d1b 0x28ca171c00305c5 0xc4f8468f8006) (w 0x1a9e0018a368d3f 0x2bd2354c00315b9 0xc58446b18006 0x36001800c8d7b))) (q (q (w 0x4235fc00313d9 0xc00940118006 0x1b260018b788027 0x2e6a369c003174d) (w 0xc5f546e78006 0x1bde0018a628ddb 0x2902139c00304e5 0x9342dc40038006)) (q (w 0x246a2cac5b30b2a 0x343ce43fd87fa 0x1c2e12b85b88e07 0x1d32170c6a305c1) (w 0x18ec17046a38026 0x4c008870285c3 0x69c2b984d28e07 0x14cc0f7470d8a66)))) (q (q (q (w 0x69c2b984d88e33 0x10c5fe47238a66 0x1ca604280348087 0x1a8a39bc5231815) (w 0x1362351c00d0022 0x131a39dc5330ade 0x6343df473f896e 0x63c3e047478312)) (q (w 0x13223a3c747100e 0x6ac39b44c98aba 0x1d860d184328e97 0xbf421982e313c5) (w 0xcd460a88e08f27 0x97c132820e8f83 0x224098820e8faf 0x4c6173814f029a))) (q (q (w 0x28f20a6cc15115d 0xbd4107414f8356 0x12dc5fe42e785f6 0x208660a89348ffb) (w 0x3400980110029 0x2244437890c9083 0x219654e87ea90b3 0x1f8406d80ed0f15)) (q (w 0x1f4c60e879e90cf 0x1e7e036807900ea 0x10cc3b082eb051d 0x9f41ed487d84ea) (w 0x165c13285ca9133 0x9d41ed48b38a52 0xf6c2fd88be91a3 0x1a9a481c52d11e3))))) (q (q (q (q (w 0x24864f7891385f6 0x244c51e81a305cd 0x24b63eb81f49227 0x1e3249cc62915c1) (w 0xb9a49ec10b021e 0x20724a0c27514a6 0x25164688933142a 0x7b24a0c9410fc5)) (q (w 0xf24acc6a7047a 0xf63148c15153e 0xf6c1b7827b1259 0x24b629e81c91206) (w 0x108a4b9c58b0b69 0x23c24bac33b154a 0x15bc30548f18a52 0x240a305cbc50a66))) (q (q (w 0x8a4107490393ea 0x6fc36d872c932f 0x27161ca835a9387 0x6740d58b53123d) (w 0x278e00e806093a7 0x27b6087810b11b9 0x16ae29585ab09dd 0x10ca2dbca4b0b6d)) (q (w 0x21124f8c1ed0442 0x2bc24fac2ff0902 0xa344ac49ff81f2 0xa44353878692b3) (w 0x28360c486ca9417 0x24b450ac52103e9 0x2a7c1e5820f04ca 0x14ac4b888bf0492)))) (q (q (q (w 0x188414f827b0bf6 0x28662958a34925b 0x2a243378be11129 0x28ce0d38a568cdf) (w 0x149a17cc2f9041d 0x70c0fa4527830e 0x1ac5a04a3584be 0x12e419b8a46946f)) (q (w 0x291e34a8bc49483 0x134a525c5831555 0x83a527c56f0a66 0x1a9c4668ad114ae) (w 0x23360f981f70476 0x38e07182e3052d 0x25ca466c1ab1199 0xdbc0e24973969a))) (q (q (w 0x68c1074a578fca 0x2986148829704ee 0x98c51b4a6385c6 0xf641a087a2946f) (w 0x158c2b243d988fa 0x29ce2f08b6c8acb 0x293c03a806d0635 0x6ac60e8533119a)) (q (w 0x293e25d8a4e94f3 0x285219cc61b0671 0x9ec4b883cb0fae 0x23c60e483db11e2) (w 0x27da50ac7d70425 0x7244964a818b02 0x2aae19d87ec954b 0xd3a07bc0f706f9))))))) (q (q (q (q (q (q (w 0xcf40d045a18b42 0x16ae0e485aa867b 0x25c22f7c5ef09a9 0x2b160e483db0cf6) (w 0xc5a56ec19d0235 0x14ac5624ae380aa 0x2bc62918c26958b 0x29de1f08a7712a5)) (q (w 0xcec4a985e11015 0x202e2c1847f04d6 0x16aa57ac3ef0a41 0x40c14f45ab8c42) (w 0x40c083873495ef 0x4ce099814a95fb 0xeea0a5c5350c65 0x2c260218b018db6))) (q (q (w 0x72445f836f03e9 0xd0c1a081a086df 0x2a0619a8a808343 0xb9c0d3826303d9) (w 0x6c1af4b1180f2 0x98c12e820e8037 0x2ce612c8bd69627 0x2a5a500c2591401)) (q (w 0x61c518413f827e 0xf9c12c85b71463 0x2cee4bf8bda952f 0x26825a0c2a70105) (w 0xc0444349a18c32 0x2d4607a84269687 0x19cc2c5858914e5 0x27da539c5590cea)))) (q (q (q (w 0x142c4a3423b8476 0x6cc26a4b57924a 0x14444864b5b865a 0xaa40414b6790ee) (w 0x2b5e56b8bd096db 0x1cda527c1ab149d 0x2492196c32d035a 0x15ec334473789b2)) (q (w 0x34008873496df 0x13f448e4b738026 0x166459e4b779246 0x7fc56485cb0c86) (w 0x6d42688225043e 0x22bc2b784bb09a6 0x145c28288ad116a 0x6d627a81d30a22))) (q (q (w 0x17220ffc5771165 0x83c59e859b07da 0x15bc5648b8f0c86 0x172c1b2823a8a2f) (w 0x145c353859b0b92 0x12ec0cd84d1064e 0x146c28288a7115e 0x820cdc56f09ea)) (q (w 0xbbc21940218c52 0xbbe2cf85c88477 0x2704193c5770865 0x206228bc68706cb) (w 0x2e0c10745cb82ee 0x48a459c5f50c8a 0x16245544b79831e 0x54a2c4c3d70972))))) (q (q (q (q (w 0x38452a41538b0a 0x29563c2870a8b0b 0x2a1a554c06911b9 0x183c5cf4a878a16) (w 0x1b5630086d49703 0x12225c1c6291705 0x18644d144898802 0x2e3e3008bd29347)) (q (w 0x16ba181c6150605 0x18541c245af8c2a 0x2ee20180ba870b 0x13225cdc60314e9) (w 0x181c53a44c98c0e 0x21560b9885494eb 0xe420ccc6190331 0x19b443243138626))) (q (q (w 0x219610184328723 0x15921b7c52d06dd 0x152c0f545658a96 0x68618781a083d7) (w 0x2a4a0a9c54d02a5 0x184c55e4a938c32 0x9ae27f826a957b 0x2902405c6191015)) (q (w 0x14a447843d787ae 0x66e0cd81b491e3 0x1eba06ac61901a9 0x28d42bd41b585da) (w 0xe9c199837506e6 0x8a40db8277041e 0x10642678b590012 0xa442fb86690bfa)))) (q (q (q (w 0xbb4078829708e6 0xe9e27d89a286e7 0xc4a267c18b146d 0x19b454e43138a9e) (w 0x113630e844c8a9f 0x1ac421985791731 0x1a9c33445fd8dce 0x2254226889a9347)) (q (w 0x29062468bda946f 0x10ea5acc5f50cd1 0x12a460a88f10796 0xa3c0d785528877) (w 0x265a564c2751592 0x1ac414789c1040a 0x1f824cbc27505fa 0x8125d3c17f030a))) (q (q (w 0x294c219420585ca 0x13725dbc2751753 0x2bba26ec275020a 0x7040fa4aef81f2) (w 0x27bc17286a70fae 0x95412886ea9777 0x2f463538a609793 0x20ea5e9c7cb10e5)) (q (w 0x1fe2415c82b0a22 0x21e25ebc7e70a0a 0x1f2e3e58bd30a1e 0x7fe34381ff0865) (w 0x21e644984f91129 0x19d24e4c9c9121d 0x76419a89f70b02 0x2f4e23f896512fe)))))) (q (q (q (q (q (w 0x10ea5f0c2b10fd1 0x1fe2429c8531206 0x83a481c7f709f2 0x23b2599c6a71666) (w 0x24725f5c50f09f2 0x2fae5f588eb0a06 0x166c3f2852104e5 0x3418d42738412)) (q (w 0x2dda290c0110026 0x17d43334aeb95d6 0xf6124803c96ef 0x22525f0c2a517c1) (w 0x2fa5f8c89b09fa 0x19743308b330382 0x53c17581ab09b2 0x23cc27e88ec817f))) (q (q (w 0x20c15687e897e7 0x16dc2554bf7850e 0x297e5fb8a5e8b6f 0x20a602c4411121) (w 0x1adc36e4a5f94be 0x2fdc52f87ea8d6f 0x301e2cd85d094bf 0x230e32088c312f5)) (q (w 0x24b24bdc1cd041d 0x22fa496c1c9158a 0x16ae29585ab00a6 0x83a5c6c46b1719) (w 0x16040cb4c0b847a 0x1d3c4fb896512fe 0x11fc3d184ab066a 0xb9c6198748832f)))) (q (q (q (w 0x20bc3e4810f0216 0x3d40cb816d0306 0x264c49689b107c2 0x14ac37a8a19116a) (w 0x724325841b116e 0xf8407a81969327 0x280c4c7892d1142 0x227451b852b1432)) (q (w 0x106c4c981850546 0x22aa4c9c1c909b6 0x297c4c988910546 0x28de3498a189327) (w 0x227460ec2a3116d 0x264e52f8993146e 0x2f84611c2ab110d 0x12ec0d68a649867))) (q (q (w 0x264e6198992986b 0x25fc23f895f17a5 0xc6c18b88be97a7 0xb9c0d28c269867) (w 0x30e6087810b1866 0x1cb201ec03d0951 0x109c4728401150e 0xe7e1cf8332987f)) (q (w 0x2f2e56d848d1795 0x1faa2afc06b0abd 0x1e2a620c99317c2 0x43c08587bd00e6) (w 0x65c3f181871872 0x1fac07a83e110aa 0x266449687f5100a 0x286451b8a030ffe))))) (q (q (q (q (w 0x3104400852b0dea 0x106c52f89930392 0x4400983149327 0x3072197c331065e) (w 0x7245e94a378556 0xcf2620c529183b 0xcf61b18361063e 0x13c2621c10b1865)) (q (w 0x2f844434c45891a 0x14ac4968afa988f 0x23cc28688ea925b 0xc440ec45138a26) (w 0x11c43814c49861e 0xac053470388d6 0x34a017c333005e 0x3fc47240d3861a))) (q (q (w 0x2cbc5ae4c4b8d4a 0x1faa5aecb890956 0x2ac42114c4d850e 0x313e622878e9563) (w 0x15a44cc1031131 0x15e1a484f3079e 0xd264af8ab10ce9 0x2ac606c80e90f19)) (q (w 0x264a465ca951195 0x110c4484c518886 0x8841e385ce98a7 0x1bdc2198a2f0cc2) (w 0x189c3208b3d0b3a 0x8ce140823298ab 0x108262bc3f10b9d 0x276a210c3ff0bce)))) (q (q (q (w 0x230c25e82f10582 0x3154235840712ce 0x2e84140823b074a 0xaac3f542c183fe) (w 0x22d41608b6c85e3 0x22721b2c8b506ca 0x18c47a43a58d92 0x12c04949678fb6)) (q (w 0x2e865d584188127 0xf1c2bb82210b9d 0x15de4d3842a878f 0xcba4d3cb411899) (w 0x182e5e2860b0c86 0x17f622485fd1009 0x1992321c66b05cd 0xa4414b85f71642))) (q (q (w 0x2c865918471082a 0x189c21983c7145d 0x176421043c78b3a 0x10945598aec945f) (w 0x2ace19d89650ed2 0x21f445582a51121 0x30441074b239236 0x17d43228a330fae)) (q (w 0x1fc2608c5330ade 0x10ca626c7f9074e 0x11bc40288c39186 0xac44434c558886) (w 0xac44024c598556 0x221c22182f098b7 0x317662c87ea85e3 0xd4262fc2e7105d)))))))) (q (q (q (q (q (q (q (w 0x24e12383d10126 0x24a1a8cc5b1175 0x182a049c38906fe 0x30b45f943d19822) (w 0x2b764b08adc8c17 0x7d25f9c66b1665 0x265c4434c1184d2 0x2efa616c49b16da)) (q (w 0x2dc05d45758aea 0x5c62588e50166 0x20bc0b483f916ba 0x11fc3258117095e) (w 0x1144059cc490eae 0x18b420d88a7110e 0x25fc2a8879912ca 0x20c288862f0f1e))) (q (q (w 0x2db430188bb08fe 0x1f2205bc613185a 0x58c0c684ab07c6 0x114405dc0eb09ba) (w 0x1d5c316841b110e 0x20c288862f0f32 0x2db430188bb08fe 0x229c05b8613185a)) (q (w 0x118425640b79156 0x126c05b44dd87ba 0x2dc24d88ac816f 0x2d765b68886816f) (w 0x20c15984470fd5 0x5cc60b40b7816e 0x2de24d80b6982f 0x2cf2616c49b1155)))) (q (q (q (w 0x15bc45d89c1078e 0x154c61587b09893 0x2f1444387eb0cd6 0x129c0fe89b698b7) (w 0x9845be41fd8c26 0x5a43e4882f012e 0xcec0fe816302fa 0x23431488af136a)) (q (w 0x2b2452986a90d4e 0x1ec4075866d08fe 0x2cf462482751856 0x66c44387eb095e) (w 0x115c239846b08e2 0x2db404182b318b6 0x2de24d80b70c96 0x30b20cdc261041d))) (q (q (w 0x265c45d40b7816e 0x2ec0594ac9910e 0x25944da875708fe 0x180c317878f0f32) (w 0x2d7445688b10fd6 0x2db404182b31592 0x2ce05b8ad70c26 0x2ee3f0817d0f79)) (q (w 0x108a059c49b0165 0x221a188c30f0622 0x1ac44434ac99656 0x2cae5b688bb15af) (w 0x2cac4e085790865 0x2f1a2bcc8bb0166 0x22bc135c26b0bc6 0x1a9c3d88939136a))))) (q (q (q (q (w 0xacc44387eb1856 0x2dc04188b516da 0x2ce2bc847f0166 0xacc4438ac70fd5) (w 0x2ce059886d16da 0x2ca05bc62909d5 0x3ac20c40b38936 0x3ac08286a88af3)) (q (w 0x2ce0598c2c9383 0x2b1e47280fd1895 0x2186239886117dd 0x1a420c84090eb1) (w 0x22c04280ad005e 0x4c41308ba3012a 0x21243ef847301ca 0x63c430402f904e))) (q (q (w 0x257c4a9406981ca 0x2564bf89650117 0x21865b1813188fe 0x15bc4538b0d115d) (w 0x179c0218424961b 0x129a595c9530676 0x1aa25aec47908b6 0x17c41ff8abd01ea)) (q (w 0x22b401983eb0c06 0x9d455680eb154e 0x175c0af84e2954f 0x1e3c1af862f03ae) (w 0xcec430831d0e3e 0x24e42f888af0832 0x26d461587b115c2 0x11fc3438613154e)))) (q (q (q (w 0xa44353865f16c6 0x9d415987eb01d6 0x221c32580830b52 0x2db424d849d0166) (w 0x146c58688ac82bf 0x57c27a85110a0a 0x26ea0afc0830936 0x221a271c47f0902)) (q (w 0x1a72282cb6d0936 0x18b428280eb176e 0x1fac24e80b302be 0x2ce24d80830566) (w 0x12ac253845b164d 0x1b6438d83ac82bf 0x25944a98b2b0802 0x22c45743ad8ed2))) (q (q (w 0x22e4bf89651882 0x100436d83850e59 0x25944a98b2b0bc6 0x14164bf85510ed2) (w 0x1f522a8cc411079 0x15440828c011882 0x1c6e34388c28aa3 0x3ac5dd48619142)) (q (w 0x20540728c00954f 0x2c3608284470f9a 0x2c9e44d89d917a1 0x30fa5bec1051801) (w 0x4bc3a44ba3866e 0x39450681050416 0x201a097c82f101e 0x169a105c7bf16fa)))))) (q (q (q (q (q (w 0x1e4274822d012e 0x2252116c5cd031a 0x306444344e98876 0x16a4045884c8b4f) (w 0x28364788934909b 0x525e3c0e516f9 0x2c4407480d9038e 0x1efe40387bf0416)) (q (w 0x2692588c6031159 0x2d8c45d82b50582 0x22d41be808b0dfa 0x74c325845b1162) (w 0x18bc3c78117061a 0xf5430980b31622 0x7fc45d42b588ae 0xeb445a88af0116))) (q (q (w 0x18bc3c781d30c96 0xad430980b31622 0x1d5c25584a71712 0x2c443178bd50f32) (w 0x310444a42b58c26 0xb060e988610a0a 0x17842198adb1419 0xc8421384c701ea)) (q (w 0x2b1c595891d0842 0x274c1be872d0dbe 0x45c18681d30836 0x1bf60ce80eb06a6) (w 0x176430189531239 0x1bf630986fd13a7 0x14a444c87391865 0x1e444e9862e8e73)))) (q (q (q (w 0x97c39c86fd12c2 0x9d45e88aad14a6 0x25fc16080eb032a 0x2cc30989650ed2) (w 0xad41528117061a 0x115c25583d51712 0x2b6c2c942c1894e 0x1d0c3b787b91342)) (q (w 0x1de448e89530e82 0x1e7c11786e30fca 0x180c0758bd1123e 0x17542eb85d9160a) (w 0x184c160878f0c5e 0x2e2408b830d0166 0x12ac1f183d507c2 0x3d44a288608583))) (q (q (w 0x25fc1d6842715b6 0x115c0e9864b12ca 0x180c1b9881a875b 0xeb43c7862f160a) (w 0x100422d8453139a 0xa9405986130582 0xb0625384ab056a 0x25942108b5111a1)) (q (w 0x1e3c0ce854112c2 0x18bc55681f50f22 0x9d403c825d0382 0x1f644ec8b270c06) (w 0x184c31689231136 0x2cac44a43ad8166 0x4141be88f10dbe 0x74c20d882d112e))))) (q (q (q (q (w 0x25941a98117061a 0x1b7c59544218ed2 0xb9c41f883d06fa 0x654101825f0e72) (w 0x74c21080eb17a2 0x1da44b28117061a 0xbc0ff86f28843 0x1d1c07a85510246)) (q (w 0x116c2138953139a 0x45c4b284210802 0x2df441d402f86a6 0x2c1430180eb0fa6) (w 0xb04017878f0c5e 0xf541f18457075a 0x129c5c483d307c2 0xd4c05986130956))) (q (q (w 0x2472017c2b5054a 0x109c4a980f511a2 0x18bc2ec8b050c06 0x1d3c3a98965140a) (w 0xbe0598613005e 0x12bc5b183651175 0x45c32585a90116 0x2cc588862f0f1e)) (q (w 0x22e01781690c26 0xf842398ba31351 0x48c07a87b1002e 0x203c3e480e500f2) (w 0x22c45688b1116a 0x45c186816902e2 0x1e444b0802f02c6 0x2c44317878f12ca)))) (q (q (q (w 0x22ea00bc6130166 0x157c17f833513ca 0x3a406c8749038e 0x20bc3e481051802) (w 0x2594017808b82fa 0x2c44317878f12fe 0x4bc00b86130166 0xbc0b180b3002e)) (q (w 0x20b45be87c6802f 0x2734105817d86e6 0x5cc0bf8187054a 0x5e059802f002e) (w 0x1e3c0fe84571099 0x1814457862f0676 0x192c53c88870876 0xd4c05986130836))) (q (q (w 0x169a017c017097e 0xbc45a8bd50c0a 0xbe00b80b30c26 0x17542ec8a2515fd) (w 0x15b404a878f0c5e 0x1f0427481fd08ae 0x106c32585a914f2 0xa9425f83530c26)) (q (w 0x226c4ec886e856b 0x306415287c08583 0x12ac3a789650846 0xb045ea83e10bb2) (w 0x184c01782a5056a 0xbe00b83530166 0x221a116c2690459 0x5a44e68ac917c6))))))) (q (q (q (q (q (q (w 0x2134239880e856b 0x1e3c0b484bf0c96 0x5cc15a86050c5e 0x184c0598017005e) (w 0xbc0b988b48583 0xcec0a642c18582 0x11cc07289a9066a 0x18bc16083e1101e)) (q (w 0x5cc0b482b50c0a 0x5c01780b30c26 0x58c045812e829b 0x18bc3c7897f12ca) (w 0xbc05986130c0a 0x5c05985a7029a 0x27340be87be8117 0x22c0bf8187054a))) (q (q (w 0x2cc00b802f029a 0x23aa017c9b5002f 0xc22045c603088e 0x12dc1dc855911b2) (w 0x2d740ce88ed11f2 0x2bf455683db0866 0x80c11788150596 0xdcc4f7819504ea)) (q (w 0x23ac44689d117a2 0xbc1528117061a 0x1e6c387897f0ed2 0x1e643ab879112c2) (w 0x2cc00b808b0c5e 0x18ba097c4470c26 0x184c097878f0116 0x2744437408b802e)))) (q (q (q (w 0xa940458447111a 0xbe00b80b3005e 0x5fc0c38b0d1069 0xbc22389b502e6) (w 0x24aa00bc0b3002e 0x2f42017c54d074e 0x2eca045c82d01d6 0xe9c57686e30472)) (q (w 0x74192412f805e 0x5a0a6c36106b6 0x2c044f4417d89c6 0x12dc2c38361071e) (w 0xf8419d83a715da 0xb06152817c856b 0xb0417f88650115 0x22e05980170902))) (q (q (w 0x283409784b7071d 0xc3420d85a911e2 0x1bda160c353022e 0xb9c1ed82030bee) (w 0xad4522893508ae 0xb044a5869d07c2 0x25843b487270eae 0x18bc3c8878f0f32)) (q (w 0x250c49481050c06 0x18b420d808b156a 0x2cc0e9849d0c26 0x11f423f8117061a) (w 0xeea15ac01708f2 0xd6c1cc814d0e2a 0x18bc3cc8727148a 0x8b43ef42c18c26))))) (q (q (q (q (w 0xcec16083d307c6 0x14cc2b7843b141a 0x12fc1a98117061a 0x2ad423f81051286) (w 0xcec410422d8836 0xf844a54365866a 0xc3411682c1071f 0xd944a184bf022e)) (q (w 0x275c437422d88fe 0x22c11686051142 0x5c23f80b3056a 0xcec24b812e845b) (w 0x16a43438be5107a 0x1c9c3c787690c82 0x8ec034412f8f32 0x20ec0978c21100e))) (q (q (w 0x5fc3208117061a 0x11f423f847705fe 0x1a6251848108f2 0x20cc19881ad0e51) (w 0x1b2c03c81230206 0x1efc07281631842 0x1a417f817f030e 0x5c24080b302fa)) (q (w 0x184c302862f045a 0x209c5e387de80d3 0x2ad40be817f030e 0x11fc059841b00d2) (w 0xdc2034c22d002e 0x61c4e6820b06e6 0x8b403489bb02fe 0x5c240847f0166)))) (q (q (q (w 0x22c22388f880d3 0x5e00b847f00d2 0x22e15280698fd6 0x2ca097c5371199) (w 0x11840fe417d90fa 0x7f6309833b0a0a 0x55c55082d70611 0x1c3c3ab84ab1712)) (q (w 0x163c317879b0f32 0x257c33a85d512aa 0x2d7c0fe8aff0f8a 0x74c309896512fe) (w 0x1f8403487fb061a 0x5f440280b306e6 0x55e00b808b0fd2 0xca402c89750fe1))) (q (q (w 0x14cc39d88cd063a 0x176430187f70356 0x184c0ab878f0c5e 0x1ffc059808b0fd2) (w 0x288c57f4157802e 0x7f631785d50bb2 0x3104468878f01ea 0x184c3ff81570ff2)) (q (w 0x1fa40be88050166 0x2b020abc0170116 0x1fdc301822d9676 0x2a5c3de807b025e) (w 0x184c13585830fe2 0x1e3c301862e856b 0xf427887f70583 0xad43fc88d101ea)))))) (q (q (q (q (q (w 0x5f440281570b52 0x2cc309808b0fd2 0x1a2045c069002e 0x1f8a0abc01717c2) (w 0xad6402817d85fe 0x5c045847f0902 0x1f841b981568117 0x5c034808b02fe)) (q (w 0xac444382ab00d3 0x12f44ed408b80d2 0xa440a786670822 0x19045b082750d62) (w 0x180c1ff8abc82af 0x53c25e88ad13b6 0xac413a86b10722 0x22c03480170166))) (q (q (w 0x244c417401789b6 0x33408c42d781f2 0x10940fa81a100b2 0x100c36389650a7a) (w 0x2af43cd878f114e 0x336309862f0f4a 0x180c45681ab0e31 0x1a9c3eb81c1019a)) (q (w 0x19a20d0c2d705ca 0x1f5c35f86450b86 0x180c0e380cd04be 0x53c06f88ad0e92) (w 0x2cbc16b81a113de 0x65403488bb101e 0x2e24059808b06e6 0x33645a84a708ae)))) (q (q (q (w 0x18bc2ec82d7084d 0x1d3c3a98965140a 0x1a40598613019a 0x2c4431740cd8116) (w 0x2cec03d878f025e 0xf9c45d88a70f92 0x33430984ab07c2 0x1ee04580b3002e)) (q (w 0x1ec3a78b3b1175 0xac44588017019a 0xac44dd401780d2 0x5c03dc47f0902) (w 0x1b2445a401780d2 0x13c43c781fc819b 0x184c06682d71176 0x33604580b300d2))) (q (q (w 0x22b200bc017115d 0x22ec01e84f10582 0x21f400b88d101ea 0x2cc30980cd0b52) (w 0x1ec03482b10116 0xdcc52c401780d2 0x5e03480170116 0x1ffa034c2ab17e1)) (q (w 0x22b203dc7f909fa 0x229a045c8af09f2 0x1ea066c8ad0a1e 0x5a0d0c60b088e) (w 0x140c45341fd8116 0x5c22382c1915e 0xeb6316845086cb 0xeb419480bf18b9))))) (q (q (q (q (w 0x127420d836503fa 0x7f600b84f50166 0x301a1b2c4470199 0x2e121d6cbf304be) (w 0x45406f8a6f06ea 0x7243148a0f03ea 0x170c4d1441191a2 0x2a54459841104be)) (q (w 0x310a208c62903fe 0x115c1d68411021e 0x1d3c45383d3094e 0x11fc60e850f032e) (w 0x22ec45680f502f2 0xdcc468880f0fd6 0x106c1b28993032a 0x7fc0e4801709ea))) (q (q (w 0x264a1b2c0b303fa 0x30d452784d110a6 0xd94208c56f0976 0x13d4059841b03fa) (w 0xa9443c41fd802e 0x1f4553801703fa 0x5c5f584f50166 0xd94158890286cb)) (q (w 0x22321b2c1fd002e 0xa94210c8950a06 0x2f8221dc1fd002e 0x10ee0fe843b088e) (w 0x1a9c3eb81c103dd 0x10ec0d5814f05ca 0x5c27a80b306ca 0x111c1528b0686cb)))) (q (q (q (w 0xd940fe80171326 0x22640838c3283fb 0x17042df443b89ea 0x7d45dd89591166) (w 0x14c0238a9513ee 0x7fc3148c33021e 0x2f420ffc1c911a2 0x18a40ff80df14ae)) (q (w 0x234421d8451032a 0x18b420d81fd032a 0xd9400b84f5093a 0x106c1b284110166) (w 0x7f600b84f50166 0x68419480bf00d1 0x13d40598aeb0c16 0x22b2034c1fd002e))) (q (q (w 0x7f400b88b50a12 0x5c2238ad4817f 0xac44f941a183fa 0x7f400b80bf0342) (w 0x28cc219803c817f 0x7f403480bf0976 0x5e059801709ea 0x259456d848d1785)) (q (w 0x5c455406992fe 0x1bbc05fc49b0167 0x7f622187ea8343 0x2ca0ffc9d71009) (w 0x20c462641fd83fa 0x160c21f86030c26 0x28e417d882e86cb 0xbc45f981571176))))))))) (q (q (q (q (q (q (q (q (w 0x16b42d481a1114e 0x2594059846f002e 0x7f4045862f0f1e 0x10fc30988ad0c06) (w 0xa04611408b8166 0x22ac23789c715ae 0x10fc4534157802e 0x55c45d8aab05e3)) (q (w 0x1da400b88ab116a 0x22b4301862f0f1e 0x7f40458aeb0c26 0x1a417388388117) (w 0x3ac5e88203135e 0x18bc3c782a51122 0x2c8c30180170c26 0x22c3fa8017121a))) (q (q (w 0x80e00b89c90342 0x1e2a208c69518a9 0x1a455f443b81e6 0x190c15287e888a7) (w 0x18bc3c784530fc6 0x180c34a846f0c26 0x22c20884430fee 0x110c10144118406)) (q (w 0x201434488c288a7 0x114e101846f08a6 0x110c3fb83650ffd 0xd96101841108a6) (w 0x80c1b2843f17d5 0xfb41f9800c8407 0x104602f8b8a86cb 0x3ee07d83430849)))) (q (q (q (w 0x7a21a1c40313f5 0x80a0f4c33b0a72 0x291a045c08b0562 0x16d2101c46f07a2) (w 0xa940fe425584aa 0x8b6309822c87a3 0x2162101c6950405 0x12fc3fa889101d6)) (q (w 0x5c0d0808b07a2 0x1f8a230c44308a7 0x2014135848d05ce 0x1fc40a782eb0d62) (w 0x11843ff87e9087e 0x6841e884530406 0x1ac40a743d18116 0x118615880b288a7))) (q (q (w 0xaac44384531175 0x114e0d0808b07a2 0x53c24682eb18bd 0x80c45a888704d6) (w 0x114c17882ab08c2 0x68404583d108c2 0x243a045c3d10562 0x22c3fc80170886)) (q (w 0x22c15888ae8407 0x171c468408b8406 0x1fd444881451132 0x2cc05f82b1054a) (w 0x22a00bc08b002e 0x2fca059c01718a2 0x55c45d40bf8412 0x3114417414583fa))))) (q (q (q (q (w 0x1e3c49082d702af 0x184c45686030c5e 0x5140fe81a10166 0xb5c08781568407) (w 0x180c317878f11a2 0x37c07988ad0e92 0x184c0fe81450406 0x5160d080b30116)) (q (w 0x2fcc1d683ef04e5 0x1a54237866b0a52 0x201435889c682af 0x2cc00b844308de) (w 0x18bc07a8c4e83fb 0x1fdc30188d11282 0x5c04586130886 0x80e0fe81a10166))) (q (q (w 0x18bc07a8c4f0fc5 0x1e2c30188d1021e 0x3ac06f80f30fee 0x22c30981fd0406) (w 0x51415881a10166 0x106c0ab80b2828b 0x1f2c56a80170116 0x5e00b843f028a)) (q (w 0x2b344b8824103e1 0x17fa001c003041e 0xc18a41458c52 0xe2f9827904ee) (w 0x5c0d0886f0165 0x134c32d814482af 0x28cc0d5874b0006 0x104c0a784bb0a46)))) (q (q (q (w 0x148c3a58c3502ae 0x22c00b81a10166 0x5e34888b68007 0x22bc453826b1169) (w 0x22dc4c3808b88fe 0x2ce00b864b1362 0xc0a2c449116d 0x21fc135888482af)) (q (w 0x106c43b887b14da 0xa1c224889c8343 0x9aa0abc00302ae 0x55c4d341f188fe) (w 0x1da40f441fd910e 0x17c3a781e992ca 0x186451684ab00b6 0x7c43ff42038676))) (q (q (w 0x20043428691100a 0x55c5fb81fc8483 0x220422487e682af 0xa0400183a483fb) (w 0x30dc0ea830884ef 0x74455980f50e0a 0x75c1b041d18be2 0x17240cc8a2707a6)) (q (w 0x129c2cf874f0ea6 0xfac22b8b8d0cc2 0x2dac10782cb03a2 0x30c41028a51155a) (w 0xfe413a800b0012 0x5fc13b894f08fe 0x15144008825116e 0x217c19d8917124a)))))) (q (q (q (q (q (w 0xc0ab81fd0a0e 0x2b4023808083ab 0x91c11e81911532 0x2fcc3de82e715c2) (w 0x115c1e983e30cd6 0x2acc3a784a70956 0x17f423f82750c42 0x1fd43fb87e102fe)) (q (w 0x106c0ea84490602 0x22da040c15710be 0x7f644081d5855a 0x20a16bc0810006) (w 0xb5c18083a5855a 0x253a040c1570102 0x22dc0bf8161132e 0x217c0018825128e))) (q (q (w 0x150c57d8003122e 0x1062040c1570102 0xb2c32f817f03a2 0xa4400488250066) (w 0x3ac1fc844b155a 0x9d40018881124a 0xb5e156880083a3 0x22044a7847f03a2)) (q (w 0x55c3488687122e 0xeb600180810166 0xb5c00189f503a1 0x55c48b88810d3a) (w 0xeb400180810166 0xab412087f483a3 0x74434281a10892 0xc04080b3075a)))) (q (q (q (w 0x68615683008103 0xc49884490ff2 0x150c57d41d190f6 0x24c40ab81d10483) (w 0x1fe20e8c0810006 0x7440598449055a 0xc040893110f6 0x1fc40d088728103)) (q (w 0x90400188f50892 0x20400188f502ae 0x112415687f082af 0x23d443981570166) (w 0x20637780030102 0xc44e8287116d 0x8f412380a88167 0x21541e983e30fb6))) (q (q (w 0xa4442280f50d4e 0x270411380290d52 0x200455680eb07f2 0xab44a7862904ea) (w 0xc44088b704ee 0xc47a80810166 0x3d442a88448167 0x265c354894f1382)) (q (w 0x18a444e880101d6 0x20445b8287055a 0x2cc4a383e11102 0x2ce00188f5122e) (w 0x200413a89d51751 0x192c4d8894f055a 0x55e14080031102 0x25944bf87c50001))))) (q (q (q (q (w 0x12ac18f83210e9e 0x1a720d0ca2907ae 0x55e0ab81d18cda 0x22740e882871361) (w 0x2cc001864b02ae 0xf8c58d87da82af 0x74607a8855023a 0x1aa44228227041e)) (q (w 0x270455687ef1862 0x18a413a83f913aa 0x227415682051002 0x1a1c00b894f050e) (w 0x23d444080b302ae 0x5e0408003122e 0x2012059c081089a 0x55e04182ad0dce))) (q (q (w 0x112404080171326 0x11244c94205802e 0x5a120c85f044f 0x26e213bc081044e) (w 0x1fc43ff83e104ae 0x2c841658083055a 0x9042248ba708fe 0x2cc10282770102)) (q (w 0x11243fa4205802e 0x81413bc877055a 0x281c5394205802e 0xf4613b8016875b) (w 0x1e1459281eb0e15 0xb343a7875512fe 0x16244dc84ab0b16 0x11fc12b83e10256)))) (q (q (q (w 0x1ffc3fb87e10c2e 0x55c289830d0fe2 0xdcc5d38083055a 0xf4422480811326) (w 0x5a059c0170166 0x19c0d0412b8892 0x264c3f5837314b2 0x11fc28983e10256)) (q (w 0x22b445888b50c2e 0x267c43688a71146 0x2cc00b80810c96 0x3d4278874e8257) (w 0x185c23f8ae10956 0x1b9c59088bb0d4e 0x1fac1f081790c3a 0x264c45388b5101e))) (q (q (w 0x5c09582410166 0x4ae00b84490102 0x22aa0abc301044d 0x5c05981570256) (w 0x20622080178102 0x7b200bc6ef002d 0x6a4071825d048a 0x2ce03c818f010a)) (q (w 0x7240d489f1052d 0x14ac5628afa81c7 0x55e0798ade8257 0x132c11483270af5) (w 0x1ac451e8b991096 0xb7405c41a195f6 0x2522120c17908c6 0x15aa122c9190d2e))))))) (q (q (q (q (q (q (w 0x179c211425d8736 0x12aa166cbaf0766 0x118c46a42dd830e 0xe9c0cf81528603) (w 0x1d044b0876f0236 0x178c31c84290e7a 0x15743038651041a 0x1d7c5d2833b0c32)) (q (w 0x1a0c0a541538f42 0x10bc02a834e833f 0x13b4277829f0b32 0xf4600188a8864f) (w 0xf5e109807f03e9 0xfae25d897b09e5 0xfbe32a85d50cad 0x26621fcc4ff0d99))) (q (q (w 0x2b4c53244298c5e 0x4d417944538366 0x51c16182f2826b 0xbce22c837c828f) (w 0xb861f782e10c9d 0xa421efc3df1651 0xa0416582db139a 0x118616980188503)) (q (w 0x125e0e682490041 0x26da251c2d50031 0x257c1ea83dd0242 0x5cc4be8855164a) (w 0x120421287430f72 0x18ec31c8564895f 0x12040cc874e8997 0x12dc0a944e397f6)))) (q (q (q (w 0x2f408a415389f6 0x1004243895289d3 0x14162958c2689e3 0x150e109826505cd) (w 0x15163b887270821 0x7cc4fe80751865 0x17322a8c8990392 0x1a7c34d85598afe)) (q (w 0xa44149865f057e 0x1d3c4b28425111e 0x115c54a8ab5094e 0x223c1f08a6a8abf) (w 0x294c44d882d111a 0x18c42af868b0866 0x1b4c5fb455f8d6a 0x29bc164864905fa))) (q (q (w 0x30c30e863309ca 0xe2410284751432 0xf2c35a83330832 0x14c1a7837f0016) (w 0x81650c80c5017a 0x814272ca5b0fe5 0x3d419a855f1432 0x106406183c50882)) (q (w 0x2c1e586b50666 0x1114029834f06fe 0x112450f80c5017a 0xc44740c38216) (w 0xcec1f087a2840b 0x157e1cc89c48797 0x137a2b5c97f0b5d 0x1e7226fc4e1175a))))) (q (q (q (q (w 0xac43a444e196da 0x15ee159878a8adb 0x1e2a2bfc2b111b9 0x162622185878556) (w 0x30ca2c5c4391849 0xd5426145a78a56 0x130e21b857e86ab 0xe341c383810b16)) (q (w 0x162e15988dc8aff 0xe341c3857f1679 0x1a3c4de457f8702 0x16b62d484f50a12) (w 0x23722dac2a70f15 0x2dcc22284470b0e 0x161e1c08387071a 0xe1c1c6844516e5))) (q (q (w 0x2e7420c45bf8702 0x28f22e3c45708c6 0x2c741f7819d0596 0x175e39985c98aba) (w 0x1e444b485a90d1e 0x10fc09d83190b8e 0x161c3ce85ad0c5e 0x1804309831b062a)) (q (w 0x15fc5c380030e9a 0xe345b985bf11ba 0x175a2f9c381070e 0x25a42e385f30a6e) (w 0x10fc317813b0f22 0x18043098b730632 0x237400185ad0e9a 0x2e1c18d83150b7e)))) (q (q (q (w 0xe341c083870afe 0x17222c3c5870f3a 0x111c2bd45ad92d2 0xe1c1c68b730b7f) (w 0x161e2c387310702 0x204a2e4c275137d 0xe345b98587088a 0x1cc22c3c381070e)) (q (w 0x14643bd89bd0e96 0xc541c684ff0a16 0x14662c38381070e 0x26f22ebc5350d1d) (w 0x1d4402c85ad033e 0xf843108a1d1456 0x16b60c28b3c833f 0x276c3a685c7033e))) (q (q (w 0xcec18d81f10eb2 0x11243c585a70ef6 0x161c18a83190a32 0xe041c3857f170e) (w 0x4ea0cfc275071a 0xe1c0cf85198882 0x2cf20cfc38d0702 0x1e2c0cf8731055a)) (q (w 0xe341c083870892 0x17ce0f88518833f 0x17ac08d82850ca1 0x2aac3b5896112d2) (w 0x18642ae86090c6e 0x78c0a9411b896e 0x3e417f883282a7 0x78c2248c2483c7)))))) (q (q (q (q (q (w 0xc2c2d3877b02a6 0xe341c3857f170e 0x192c2eb87330b0e 0x16a418d83150702) (w 0x67c3ce874905aa 0x78e2d3877a82a7 0x1ccc0a987590236 0xc6c2d4864b0bae)) (q (w 0xe1c2bf8b87062a 0x1e742c3838d0702 0x115c53b411b833e 0x168c0a58477118e) (w 0x202c3ac86410d0a 0x13fc2d484410276 0x2e1c0cf82270ef6 0xe341c083870afe))) (q (q (w 0x54e08d874d0b0e 0x54c30d85f30eb1 0x46c3a682270ef6 0xe041c3857f170e) (w 0x46e0cf8587071a 0x1b1439084a10d5d 0xeec352805b067a 0x100420185e308fa)) (q (w 0x176410e8321063e 0x157428583cb0bce 0x80a0a9c3e10676 0x28aa142c5e7083e) (w 0x1aac20c805b08ae 0xf640a9837d0192 0x11243c585ad050a 0x1cbc10e831f0642)))) (q (q (q (w 0x179c2ec81d30616 0x157428584010806 0xf842bf8b870676 0x175c39984410276) (w 0x46c3a685a90636 0xe041c383150632 0x54e0f18587071a 0x11dc2d682850795)) (q (w 0x1a1422485a30f16 0xf840f887590c82 0x46c0e9830b0b52 0x54c113877b09fe) (w 0xe1c2bf8b87033e 0x14642c3838d0702 0x46e1c08387071a 0x67c3ce84490b69))) (q (q (w 0x1e3a08dc11b0e62 0x25cc37441538ad6 0x119422e82d105be 0x46c2b688dc833f) (w 0x7242a341e38f16 0x4ea10ec4f309d6 0xcf622c82858886 0x4ec1f084790949)) (q (w 0x1e643ab833d0886 0x184c001874d171e 0xe041c3857f170e 0x161c08d88dd071a) (w 0x6bc270433d83c6 0x1594323822f041e 0x188c13882bb0bfe 0xc4c3bd87890a46))))) (q (q (q (q (w 0x1c540a6833b083a 0x11f41dd868f09ae 0x26f42ad85630eb2 0x194c3278207094a) (w 0x1cbc18d85a91736 0x180418c83150616 0x1e444b4878f0a2a 0x2e3c3cc87570e4e)) (q (w 0x2e1c30980030e9a 0xe341c083870afe 0xf8419e811b11ba 0x39420c42718b0e) (w 0x9c422b84631082 0xc3a68319062a 0xe041c3857f170e 0x78c08d88dd071a))) (q (q (w 0xe341c08387050a 0x148c3bd427183c6 0x1c540a6833b16da 0x158c4de83bb0d1e) (w 0xc6c2d483ef0aba 0x145418a830b0e5e 0x1294393879112d2 0x2e3c3cc875707c2)) (q (w 0x237430980030e9a 0xe1c2bf8b870236 0x5362c3838d0702 0x1d340a682d51679) (w 0x2e1c08d88dd0006 0xe341c083870afe 0xe341c08387050a 0xc1c170414d83c6)))) (q (q (q (w 0x16cc2dc8b55046a 0x6bc17c42858c9a 0x132c4de822f09ae 0xa141f7855b0aba) (w 0x4e423e84811066 0x11d41f084ad094a 0x3ac20c84430276 0x1cbc18d814d0f3a)) (q (w 0x180418c83150616 0x1d5c3c889690a2a 0x2e3c3cb87850f32 0x1d640f185870c26) (w 0xc3a682710c6e 0x15fc5c3811b11ba 0x5361c68381070e 0x9c618a83191476))) (q (q (w 0x5423185890275 0x15e43ce827101ca 0x1d340f1814d08ae 0x2e1c08d88dd0006) (w 0xe1c1c083190afe 0x7b200ac38d062a 0x25cc375411b838e 0x222a09dc2d105be)) (q (w 0x18dc36a82bd033e 0x25fc3c889690aba 0x5363cb87850f1e 0x1dd4073807501c5) (w 0x23fc4688899020e 0x38e30786111216 0x67e13a87611559 0x78e08181070ee9)))))))) (q (q (q (q (q (q (w 0xd341e280930325 0x92448489e70896 0x83c34f8795048e 0xafc24c8ab5088e) (w 0x23ec03686cb05ce 0x9d455681a30522 0x23fc27c819f1216 0x23f40ca81e311a2)) (q (w 0x2d3a049c0eb10de 0x13141dc8bdd164a 0x1da44bf87570612 0x1e3c3cc870f12c2) (w 0x18bc3ca879b0f22 0x5cc27c84b70c06 0x83c17d8ab5106e 0x24c3ba8c290586))) (q (q (w 0x242c0f188d111fe 0x68c47e82cb033e 0x6544378291033a 0x230447d80eb155a) (w 0xa9444780e304ea 0x24e24d82b10fe6 0x24c15884430fe5 0x38e288862e8127)) (q (w 0x7a20c9c53b1821 0x67e02f805b0c32 0x18c0df86b7011d 0x2d403041e980b6) (w 0xfc08c8411037e 0xf040f486c70e4a 0x1d0411c86d702b2 0x10ac61b8a930e8a)))) (q (q (q (w 0x212455a816d01f2 0x12dc27d833b05ce 0x24a40e9880511c6 0x110448d844511f2) (w 0x282a030c4371216 0x46412480c90da6 0x1d6c19a86c713ee 0x9d41f18c2f0f46)) (q (w 0x30c3ac40b582da 0x9240fa89f7008e 0x110448d820f1626 0x72421b892d0a56) (w 0xe3c25541e99176 0x1b1c035875b0326 0x32406f81190eb2 0x7a410482bf14c2))) (q (q (w 0x111447c80b50fbe 0x3d40e4852b1216 0x10dc55a88a1125a 0x246c173884902da) (w 0x2a042db40b58882 0x252c28583e10f46 0x7d43ef824b04d2 0x5b405a805900c6)) (q (w 0x72407a8849156a 0x111447c892d05ce 0x10dc48584411236 0x1ac0e540638a56) (w 0x1840318934816b 0x6ac0d481a31252 0x253c22488051142 0x2014533888480c3))))) (q (q (q (q (w 0xf7422f84ac80c7 0x112403080628397 0x15c42684061929e 0x7a624083ca80c7) (w 0x22ea104c449129d 0xf543d142718546 0x9c4402428588fa 0x7a2030c0610412)) (q (w 0xac445d420982da 0x18421c835084e3 0xaf625d88a48577 0x2122138c27100c1) (w 0x15e41738457182e 0x25843ab84c7063a 0x110c3c887991236 0x17c449a84b70c5e))) (q (q (w 0x111c35483db1576 0x6a413a8929142e 0x22840ff81ab0346 0x184c0ce849b054a) (w 0x242c00189510c02 0x9c440280610576 0x5a425340619176 0xe4c19241ff88c6)) (q (w 0xdfc1c4847484e3 0xb0e23f8b948577 0x20b2170c437111d 0x11dc24a84a70aee) (w 0x226c136877085f3 0x3442c0859d074e 0x1c0c406817905f2 0x2384461845708e6)))) (q (q (q (w 0x22443f48993112a 0x11044c784450892 0x10dc44786850c5a 0x221a068c893113e) (w 0x1a142f2826d97ee 0x34644f80d10892 0x1d9a17cc249041d 0x89c44a43078eae)) (q (w 0x1774113c89b03e2 0x227c4c680d11142 0x20437a82268617 0x34445086210616) (w 0xb8444f898d06a6 0x125c54f80208103 0x20460240d1885e 0x174411582f88103))) (q (q (w 0x16ba113c2bf0ba6 0xd544c542f9933a 0x1e843d387690ec6 0x19bc449430b896e) (w 0x1d3c4b4897f14ea 0x20431b82070ea2 0x142c1b142078c2e 0x4449832100be)) (q (w 0x25fc25c8a270cde 0x22243a7875312ca 0x185c1f08637112e 0x204103845908be) (w 0xc4e2cd868c840f 0x2732192cae912b5 0x17140fb433d8272 0x17c02d86a4869b)))))) (q (q (q (q (q (w 0x223428a889a80b7 0xd4621c888e80bf 0x22721aac2ff1059 0x110c5f0436398b2) (w 0xe4e24d889c871f 0x18ac13e810d053d 0x254c216872c8773 0x221a1ddc47f0b1a)) (q (w 0x11b409943c1855e 0x1fa421b83628267 0x180409643d98872 0x107612485a4825b) (w 0x107e5ed8a8f0fd9 0x302a166c3b10599 0x7b4110c2bf0442 0x10b6309862e8763))) (q (q (w 0x72429580510819 0x1c5c13840518352 0x8c10d84c104ba 0x86e0bf8c3c8047) (w 0x9cc1bf83c50ab1 0x17ec369825f038a 0x111429d843700ba 0x2da41dd405d8c3a)) (q (w 0x254c21283210802 0x28843b68ba5098e 0x18543d987b512c2 0xcec25b860708fe) (w 0x6a12ec4fb03c2 0x10420083bb0642 0x254c1d38425174a 0xcec12e84fb15da)))) (q (q (q (w 0x28843d9896108fe 0x12dc3da876d144e 0x10a427c89988037 0x1ed450286170c0e) (w 0x974017801a84bb 0x1ed43b6830d09b6 0x976287862e805f 0x109421185e70085)) (q (w 0x1552021c76912ca 0x12138c629068e 0xb144ef40058492 0x12ec31484090bfe) (w 0x37c14a427384ea 0x83c0d784d30456 0x9cc13a84bb039a 0x9d405e829e839b))) (q (q (w 0xa520e6c629039a 0xa560d784d30456 0x73414a8005041d 0x73613a84bb04e6) (w 0x101c19780630021 0x9d41a782c90bfe 0x12ec5c18bf5041e 0xc52031c5990c52)) (q (w 0x15ea139c4d514ca 0x1d3446e851b03f6 0x2dac2b785bb15f6 0x1cc439a859700c2) (w 0x9cc0d98319182a 0x73403184ef039e 0x134431484bb04ea 0x13bc0e7827316d6))))) (q (q (q (q (w 0x18a40e684bb00c6 0xc5c0d9827280c7 0x12ec27684eb039e 0x1d72164c629039a) (w 0x9cc0d98347802a 0xa5420984d48777 0x19f421985ff035e 0x73c4528005153e)) (q (w 0x73413a84bb0776 0x2372002c2c90c52 0x1cc42dd8afb0b7e 0x2d6c1948c3309a2) (w 0xb24002806304e2 0x162a002c1cd0976 0x13ac3c585bb15f6 0x1cc418b843909a2))) (q (q (w 0xeec0d581b316d6 0x12ec00281cd04e6 0xd2c2aa40638c52 0x12ec00280630c52) (w 0x30ac57b8ae2800b 0xab4440406384ea 0x147c24d88010367 0x139c31480630a46)) (q (w 0xb6c3f041cd800a 0x22dc159886c839f 0x148c28f81cd0fd6 0x18a400284e700c6) (w 0x83c12483ea80c7 0x9d44ef8a53058a 0x18a453780df00c6 0x126c3f540638976)))) (q (w 0xacc0ea41cd9002 0x2b6408381cd04e7 0x9d40418157068e 0x1428e85230a3e) (w 0x580c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3813588059840100953665745196412329075820142596),(1,16979533911),(2,15504023733),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496881),(11,1139536063473451095),(12,4685909879624235917343),(13,63639366473739561333462656788430659650),(15,881448370657337264748827418629),(16,1071984270166507670),(17,504463087085592613),(23,948300458099523999769880616984),(24,131957302001805),(30,1144046262251462825),(33,8377363110718388754013192211447848),(39,6494006103054195196039),(40,1121523312956350597),(42,135253286338695),(43,609136323133350497794323972231),(45,14647043593583743614985),(46,343046002966324820440256761756661417484385),(47,8855337974270226407476),(48,17047003262),(52,15237582618667453587487),(61,8855473066865884733464),(64,136901278269492),(65,1376296),(69,72544035579941407848849472),(73,117655865049153),(74,15237582618667923464265),(77,124825649627337670324174870),(78,12148048025),(79,9445818464107209556049),(88,4685981958111746572326),(89,6678482549341814923397),(90,8560329678483520364679),(91,1071984270166999238),(92,309521886338924840862301519904),(93,5756068777312087449624),(95,9445872508950931792053),(96,981886983952621719),(97,5050891984292289614898230561611828),(99,9298059812248247607377),(101,32038674249289998237229062),(102,1026930674324283456),(104,76775645027646454751617190),(105,1033125766064871882756),(106,8296352310013454361379438493581316),(110,10671595667),(113,13872496543863466139689),(123,2150158273491163044391430960373764),(125,12618036868861837647879),(128,14757530380152145592326),(141,792726454156722311),(144,2515281262251981717995589676318748),(149,1148554809680666774),(150,14020097521899533074492),(151,9335083936124767641736),(152,15237582618668124790857),(153,8080394567646874599564),(154,76169300279688057769386131),(155,12618036868861838041110),(157,37363895547520873333259524109595395623388837290013),(158,279805884528888644087987830792),(159,86441664509200145917911062),(162,10268639296),(163,1135028614817218715),(165,1153058410315161769),(166,513166913346809106055698241195081309110301),(167,125906699329705),(169,1697926886896574567),(171,125906229543045),(175,8276094662233603991441753449431069),(176,38387564200849228427763744),(190,140197933334552),(201,9187564009137426800776),(202,12148088965),(203,4706091006520444807941596649881622),(204,124825428261900238379884582),(205,1085469776657350801),(207,68623504908040331697814292929934729225),(208,1153061709319970997),(216,8707908163811694452869),(217,1116985074618212377),(218,139100368904339),(220,38387896309796550080167968),(223,1324083581899038726),(226,9076883578782177681577),(229,12987070831176427577376),(230,136350717378584),(231,5756068766864579731480),(232,22655226902111767235590881798879473669355505983519),(234,136347495243801),(236,12618144956902162448454),(238,8560081976655388745861),(239,1589840495839723614),(240,314474552969101674194794111049),(241,963854443031330902),(243,114852565098911131977130029),(244,279805582297411222430007156758),(245,279807395833728110513388732462),(248,4685981958111478079561),(252,99135939067026007887781958),(253,4259791343972711725669464348237928),(254,136350717116441),(255,12987070831177568083997),(256,1769972931565568044),(257,1159778962943774404862602389654696777102917657),(258,1139528365549494324),(259,480520077964882115499841735438510015807513),(260,279805582297411222429939998742),(261,51082871952001188873076752),(262,14020088509751603200059),(263,12483674284),(265,1044931881915957381),(266,14020088513049668231213),(268,107598678058756990325727277),(269,37783433390982036237852701),(270,5030646720749273539747878333382854),(272,1548465),(275,9445818460806795731120),(278,314473344264683521396938883159),(281,136350717378613),(285,140204712632477),(288,309521886338924840859684020249),(290,9482761497890326970464),(297,9187564043771103379480),(298,111225344864161882050142253),(302,13872496543863466139721),(309,4685981958111276752969),(310,98967322034228),(311,13429734148748914294833),(312,1044962122311213191),(313,16643334169),(315,1121519463792640065),(319,9335160511064274591891),(320,6678523079537558298685),(321,262472305979671133941301526556),(322,29319661214948090383171606),(323,11274821685),(332,63145550647122476797166260155119534116),(346,83571339673624),(349,1135030266232430748),(350,1044962122512515238),(352,1035937873579024448),(353,314474553190431071833931874336),(355,19948973304261589441044484),(358,886468435639809360009599000655),(363,1116976278525190185),(366,12986944728737795022865),(368,136901277958196),(369,103915996954781),(371,1409183),(372,118209446748295),(375,77380144848956864553672879),(376,15100084288),(377,1010196854899879905402200621122),(380,314474553374993101359086895207),(384,309519165702428374188352077853),(385,4686036006804967432240),(387,2924897),(389,63306876910825187903366614014541570121),(390,548888),(392,1540295950055694403),(393,5192920853160968421677524556570796),(394,108311694327940),(395,109411205955716),(396,116008275722372),(397,124804368744580),(401,1148554810687889640),(402,314474553264204522484668956704),(403,609139345669368582631536869542),(405,13909313449923613081608),(406,1040457421494231173),(407,125908712800453),(409,1026932878649892996),(412,140204444623017),(414,86321931657268),(417,12618104422856248205331),(418,38388007003775089955758153),(419,131951194325124),(420,63477573991950504935607605855303483479),(422,72846525433422369961312392),(423,963883583378350214),(424,98966314860596),(426,140199812562974),(428,1544804499565846615),(433,136351521865753),(434,1085487370991116421),(435,8117513258868225253510),(436,8707894637619850805385),(439,1040455772226846889),(440,98964502642718),(441,16980025501),(446,15053020595190753755202),(448,112709740839044),(450,14093884496543895789647),(451,113809252466820),(453,980486898419931577271290789954),(454,120406322233476),(455,123707138711617),(456,1148501473702182935),(457,1116991674909204532),(463,1026935627428962436),(466,11274821657),(467,13208364209366677250121),(470,4259926916113732481060309594765293313277313060),(472,851273249446985864),(475,5645374791625588056116),(476,14429765779),(477,72544109497576523344003206),(480,98964167098409),(481,68629144009654251201440942259461283910),(483,9445881522748665749693),(484,1144046262788169902),(485,279805582297442755326731616278),(488,139102583201856),(491,574464631013412292564383563910),(492,14429880372),(493,127005539770518),(495,111225344864159682825822285),(500,801732003204415590),(503,1711436585126035516),(508,99136086636478846428848196),(510,123153758814238),(518,12148048020),(519,1126035161940902037),(520,99135754586070623149301765),(526,139654084813006),(527,4685981958111746572358),(528,8486403092796035375156),(530,1540282755446259734),(533,12618009843414641926169),(534,1693419988130267223),(537,2089132),(541,6678405983749633261592),(542,14093884498193834369118),(549,139100368904345),(550,139104932995303),(553,1044961019779252357),(560,4685909879623765975069),(563,12618144951404268347417),(564,12987070831177568067609),(580,12618104421206980812825),(587,127558852403350),(589,11275280449),(593,4686035998006323879967),(596,130857387729065),(599,1416257950998119805747594665840023628153061398),(606,15436906723),(609,7932757550916841250841),(612,107599010140684363212816420),(615,6383334645262242160775),(622,12986944719391476154397),(623,59489565169092874325779411905010057288),(625,2109625643747527731878833028382751),(626,963862689435271233),(628,7895918115861831000198),(632,12618144960200965808201),(642,1121523312151003272),(649,1080989268317118505),(651,140204713058492),(656,124809201172684),(659,12986944727637813633041),(668,12618036865012607426579),(673,8892375571561427755141),(674,108504929688083999253274629),(676,108203399286036679835312166),(679,1148465738030456855),(680,1044962118485704857),(681,1139548706582134934),(683,140199880605846),(687,12101532537847171063878),(688,9335137994714801275044),(693,1860056473481912423),(694,657599221734514713),(698,42041724014258893791073901641265717390),(700,990907379897245849),(702,76171182140357687318487176),(706,66497856775238581711151237),(712,136905304703000),(713,13503584177088541343790),(714,61151911480016112704235382378603331625),(720,77077839584549018143350918),(725,75264155684703896891367575),(728,17113284638),(739,63475837468670134038831197),(740,1148555359101272245),(741,8264843959344669401113),(750,1139547611433148645),(751,1134991228871409788),(754,140754200338601),(759,1112516666678870180),(783,1085497268072390852),(799,1107985024806994068),(821,9445872508950931742893),(827,1139540462862303419),(828,141304157659354),(838,633901471333153050184327233708),(847,12483698853),(848,314474553079800153585719427120),(849,1135026966690889852),(850,1787965337157812228),(851,139100905971886),(852,1144049557430255764),(853,1842008532686258180),(854,7748447747163028619411),(856,140204712632501),(857,3547445),(860,3350799),(862,1148550411634155656),(864,12986944728737324933137),(866,2109568691251538281200733216997384),(867,3547417),(871,8053768216),(872,3547421),(873,99517749117085),(874,14020097521899533074524),(875,3547423),(877,3252519),(879,3350823),(880,38387896309796549140422687),(881,14499618272979467206722),(882,14794766178158820032578),(883,9408979025202096021672),(884,262470492037476332793191841836),(885,1842030525603495980),(886,9335178527112722555039),(887,1843368),(888,3350833),(890,139104932995241),(892,125906229502109),(895,14942340130748496445506),(896,14020088509750529499195),(900,2695489),(901,111225344855152482161532969),(902,1085493419445690537),(903,3547457),(904,140204444623079),(905,1031445275041407124),(909,140204713058524),(910,3318087),(913,1085493417432424617),(915,3514697),(917,13245334269153927553118),(918,14610298737421724516418),(921,1026900988382969956),(922,900800198816596040),(923,74962108724252676436459620),(927,107598678058758090038738980),(929,3514711),(931,725163654659670032),(932,80273342496832),(934,1134987379439861884),(939,3514721),(946,3481957),(948,3383655),(950,3449191),(951,3481959),(953,13208413752811003355174),(954,963850593599782998),(961,2535600817613557697238881398030353),(962,3481969),(963,1135006623846334612),(965,684627416702812184),(966,1008886589873487968),(969,1148517422124474516),(970,572025880273813598),(974,810728206269186100),(977,29319919505397767626555414),(978,36574286151890077655572502),(983,103366241001619),(984,84122774044736),(993,1139547611097506012),(1014,13208440776058035019846),(1022,7261830582517546880699940540317702),(1028,111225787599526599590420497),(1033,1117012568181407864),(1044,1148555905836744852),(1045,8412471989218493407262),(1049,711649014467035166),(1063,4612231011163079073852),(1064,9298185900393027739715),(1066,38386973832971928358608918),(1067,140204444623077),(1069,9150490359409638965264),(1070,74960817064825511073480744),(1071,140754468380829),(1073,1139547611433148585),(1075,6678405983748827086872),(1076,16710811712),(1079,125906229469332),(1080,1116976830361927800),(1093,14020088513050473963580),(1100,127004935659667),(1118,1044961022799282325),(1119,1044962122311188649),(1124,8523301078498788278405),(1125,1144046258627002512),(1127,9187509969790390550692),(1128,127005741097110),(1129,1031423831812767891),(1130,309519165702428384634585186336),(1134,1116972980930379896),(1136,8486403092793753395252),(1138,8052963399303364416785811996065796),(1144,8892371092703093792918),(1153,8486529178192438960152),(1174,1121523315170943126),(1180,127005741146262),(1182,1008893737839919200),(1193,12618036868861838114889),(1195,626473226892253885865344344117),(1197,1720444885033467998),(1198,6383316631413488566420),(1200,3416421),(1201,2353039321721917269672125079879748),(1202,3383639),(1203,9150485859658302169097),(1204,3416445),(1205,309520072655047512638869700640),(1206,309521886338974382107604516896),(1207,37783433323428041827393568),(1208,1071984270166614182),(1211,544759509646406076895413289100),(1212,12654610563498200170504),(1214,1720444885033213983),(1215,3383679),(1216,3137917),(1217,38388006981251043833643039),(1218,2576175539736601708340871393149008),(1220,136354877857879),(1221,108203214782563847118823494),(1223,98964100153396),(1224,16710697024),(1225,1139537711398584407),(1226,10268639304),(1228,8053653528),(1229,98966314745908),(1232,108202919607636519910301769),(1234,1148557009375428796),(1236,62644331797942882655582522572473442374),(1237,1724931989905735712),(1238,123155570753608),(1239,10268442696),(1241,2941271),(1242,10268246080),(1243,292183169190877664491053039648),(1245,8456241182),(1248,1144049557430329497),(1249,2150158270771006118235230095859718),(1252,8486529217774857560160),(1253,14020097521899197399100),(1254,84122639171612),(1255,5903665252851260727429),(1258,1116976830227611700),(1262,12987016787982039982112),(1263,12617949331),(1264,109413554888838),(1265,10883889788148015767558),(1269,139654620700759),(1270,1116980128896811128),(1271,12617949332),(1273,8855464059666629992472),(1275,1071984270166769830),(1276,1071984270166769833),(1279,4686035992509906411545),(1280,314470925933343356385858158609),(1281,140204713124072),(1282,3449209),(1284,14161330326),(1288,1860056471401324566),(1289,118209446723734),(1290,8892375580907477975173),(1292,140754200354985),(1293,314474553411886589506170372156),(1294,12987016787981905764384),(1295,711652310518341665),(1296,3449175),(1299,3449161),(1300,257520848090832965900827885576),(1302,257520848090832965900962103304),(1303,107602515179684354985713700),(1304,12987016787982039916561),(1306,8892375574860163776647),(1307,16643432473),(1308,103367843513964111937658905),(1310,12617949348),(1311,62870046267194771252543621),(1312,14093884491596093382687),(1313,257520848017045989605989679112),(1314,299617157098853710880593018912),(1316,851279847052804124),(1317,886403456061535570322036416582),(1318,279807093712985204193264795680),(1320,103366241173637),(1321,99517749108884),(1322,128452537784660947901095977),(1324,85768416796697),(1326,117659019165721),(1327,12080971928),(1328,846776247426293908),(1329,815247201408360596),(1330,1044961022799282309),(1332,127004800712744),(1335,137455464104083),(1336,99136086640974748803276808),(1338,14020088513050473963612),(1341,11806425149670160597009),(1342,702630265642000437),(1343,12618126954048994861126),(1345,12618036865013211799574),(1346,12617949317),(1347,13134590742770001485897),(1348,14093884496544566927454),(1349,2150128559605231334346751075393563),(1350,1843241),(1352,1121531563320606945),(1353,272378244514564324466885181462),(1354,17047068830),(1356,963857191877664901),(1357,138551150084252),(1358,567501386099662871),(1359,1144046262788087982),(1360,314470321470415540720478142508),(1361,108203214755541698256355366),(1362,9372067512759623164054),(1364,74959046177398833338679416),(1365,108203546837467422882717769),(1366,99517749035161),(1367,99517144924293),(1368,1008890439170834528),(1370,1144031963700273247),(1371,4686036011203080978492),(1372,3088727),(1374,36574286156393677283016726),(1377,314474552120375782775898505247),(1381,8855401035659521876039),(1383,9408924972660920205478),(1384,124807187701924),(1386,1080989268317249641),(1388,127005539614855),(1389,1720444884831887391),(1390,126036604642849102045700197),(1392,135252078354582),(1393,1107994921686679684),(1394,108203214782563847118823462),(1395,1589822351347335190),(1398,13208332683068834390054),(1399,38387896309791051716223001),(1400,1040457419346706568),(1401,83571004407849),(1402,72846082630499809720066185),(1404,1080973868241920017),(1405,17181909224),(1406,900804048248143944),(1409,138553766912117),(1410,125356406153333),(1411,8412616116501197168692),(1412,267898183872861566806644866236431474238642938836221975),(1413,9408924972107674493094),(1415,810732055700734004),(1417,102266461036689),(1418,981897982155816976),(1419,106389641527147772022104089),(1420,6493974569610130817105),(1422,126035128867289459990429732),(1423,107600485893721058859302980),(1430,1117018059497611305),(1431,12987079838376621506589),(1432,1080994217999442092),(1433,9445872497403442348204),(1434,1026918033095172228),(1435,725166955476254736),(1436,111225344855152483302383633),(1437,1860056472676524126),(1439,13577312602188096593959),(1440,11274723353),(1441,1139547611096154164),(1442,14130629316420755996694),(1443,114852565098911131373150253),(1444,14020097521898996146236),(1445,14020088509750529450013),(1446,14093884496544902029359),(1449,13134604256868827963428),(1451,9150666049822886010953),(1452,1139540463332327612),(1458,86441664311034065799340054),(1459,8412724196295184293984),(1461,108312969494662),(1463,626473226597592430477972045996),(1464,9297974246605583335548),(1466,1720444884563640379),(1467,1153060608063275196),(1468,5792966772361092276360),(1469,4686036011203685032030),(1471,2271899778577775274351287710793772),(1472,14093884498194371297374),(1473,1085495069049110703),(1474,124809335308436),(1478,1139547059999326328),(1479,13872514559911377379401),(1480,1026924081281597608),(1481,16710811672),(1483,122408425186410819356295234),(1486,99515802632220),(1487,14093884498194169970782),(1488,71637267518371770322288772),(1490,107599010100150317097787465),(1491,702645111263600673),(1493,1067478469435760772),(1496,761188611106349120),(1498,60450460408816211336028227),(1499,17114243220),(1500,1720444885033271383),(1502,292183169190877666690411528214),(1503,515044718053547161499015979150),(1504,13872496543863466156105),(1506,9445872513900143747292),(1508,15089945617330784911409),(1509,115465033918165533218562070),(1510,292183169190877664491052728342),(1511,299617157098853710880727236640),(1512,1139510223205376148),(1513,124830151204883445431672919),(1514,299617157098894243277373513760),(1515,8486258962214796730392),(1516,37783285731457754636484630),(1517,1720444884228038750),(1518,14093884491596093464607),(1519,279807698175895011507852148768),(1520,98966248038465),(1523,9371972909126613450884),(1524,8412530547011919970436),(1526,120960977502356),(1529,9445872508950931742894),(1531,98967322034241),(1532,140754200436967),(1533,12986944724889504325663),(1534,7261830582517546880698291272876038),(1535,1544804499565822039),(1536,6235715653377287422097),(1537,9335137996365948010660),(1540,12987016787982039588881),(1542,4685968444013859700768),(1543,72845344589573134576918664),(1545,9150634525732254580777),(1546,127008962560169),(1547,12986944727638753157151),(1549,12148048029),(1550,124830151204885094699114583),(1551,135251071516819),(1552,711647912471830561),(1554,981897982155882520),(1556,99516138307731),(1557,125906229338245),(1559,12986944728737324982289),(1561,8560329674633686073476),(1563,31133566520765789206003734),(1564,8560329674634558627976),(1565,4888650045273936086626141507813508),(1568,124830483246278421471043671),(1571,98966248038452),(1577,98966314942516),(1579,77380144857966262764306577),(1580,12080586777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b62031c16b100d 0x44c56c4295820e 0x294c21986a8858b 0x5bc41c42c984ea) (w 0xcbc268416f8fa2 0x104e13d869e87d7 0x154403e83db03ea 0x37c21d44298a5a)) (q (w 0x11de17f89c08877 0x7e2214c1c90851 0x25a42af86d5072e 0x18bc3cc87270f22) (w 0x78a0fcc6010c1e 0x3ac21d41e38212 0x11f60c785848877 0xf1a229c0f308a5))) (q (q (w 0x1a140d043c78d0e 0x89e11082268343 0xb32071c60301c5 0xcdc14242cd8c32) (w 0xc4618888e4850b 0x2f2a24ac61715dd 0xe5409044998c2e 0x90630482408243)) (q (w 0xc2a10ec6290439 0x18a4193430b89f6 0x536284814c864f 0xeb20cfc067033d) (w 0x8fc04c43ad96a6 0x24ca04cc0af014e 0xd1a057c8f70a06 0x298a11fc27d065a)))) (q (q (q (w 0xd1a196c629038a 0x118c4c144a1801a 0x12e631b8a74895b 0xece1da83b31701) (w 0x17ec13d870d041d 0x5c42408bce876b 0x227a0b8c61307ce 0xf9e3028b030356)) (q (w 0xc9e0e4836f064d 0xdbe3548aaf0bbd 0x2462236c46d0e25 0xdbc24d44c18886) (w 0x11244a688b901d6 0x18bc1f3849a86df 0x24cc05781310f1e 0x23dc4a8836f0c52))) (q (q (w 0x10e44848613088e 0x130445c8275155a 0x294c2198449129a 0x284a057c0eb04ea) (w 0x2ad4253413184ea 0x15a410c812c86df 0x2ee210cc96912c2 0xedc4d443e788fe)) (q (w 0xede3cc8757094a 0x1bfc3be83450b25 0xedc16683e107ba 0x179c20089a10472) (w 0x222444b89530332 0x1e3c3b489650676 0xb3630086191782 0x163456d86e50201))))) (q (q (q (q (w 0x178c19d850303f2 0x2fda080c4030802 0xede44381d30892 0xede1db83c11139) (w 0x6e20cdc2670335 0xc02133c173090a 0x305a180c17f05b6 0x27721e0c48115ce)) (q (w 0x11fc4438185040e 0x24b2103c4411122 0xab443584858b56 0x3052260c8870fd2) (w 0x1302263c12b085e 0x30c3ce44c1886e 0xbfc4fc8a9900aa 0x22840958a190cf6))) (q (q (w 0x14ac21b888f040e 0x224444383b710d6 0x17ec3f4888d0882 0x2c7a095c4490982) (w 0x109419081ef06ae 0x1f1c510831104d2 0x1d7c1f187b50e5a 0x65c5dc8bd912de)) (q (w 0x18dc30b847f183a 0x1a2c07a88a1050a 0x225c50c81c9125a 0x181c22088911112) (w 0x2fdc44785250102 0x110444887e9030a 0x10dc44d8893110e 0x130425a84bb0256)))) (q (q (q (w 0x2ee2095c449111a 0xf64447847f0036 0x11044488889112e 0x4ac44a888d0102) (w 0x10044db401b9126 0x3e41b8419788f2 0x226c0f48354896b 0x61425a8bf70672)) (q (w 0x110444884490fd2 0x4ac44a888d110e 0x6e00d82e11142 0xbfc41680f903d1) (w 0x221c2208891030a 0x7a442b889a83d3 0x37440641e98fd2 0x6e40e384630f3a))) (q (q (w 0xed4391829f0662 0x110444882fb05ce 0x77219cc0810c6e 0xf8c0d687c704d2) (w 0x43c08587a30f3a 0x224423f833901ea 0x12ba0eec52f0882 0x20b407c826708c6)) (q (w 0x81c44d826d03ba 0x18640f488a10c6e 0x204444889711c2 0x11243f48185111a) (w 0x225444384411122 0x1884170801b0256 0x2060d288c88037 0x18b400d8353131d)))))) (q (q (q (q (q (w 0x4ae4bf8bb88037 0x8120eec01b06c5 0xf9c1a841e98872 0x1804317878f12fe) (w 0x22840ee87e90c1e 0x227a103c01b113a 0x6c44e820703d2 0x1fa462981dd0fd2)) (q (w 0x143c4cd41e983ba 0x227458781ad1126 0x7a427a85510036 0xedc43581dd0fd2) (w 0x17c1da8b06840f 0x81c21483db092e 0xedc43581e909ea 0x6c44e81dd0fd2))) (q (q (w 0x148c0d3855083d3 0x106416d89cc840f 0x13242f0831d1116 0x25844b48457098a) (w 0x18bc2ae8791163a 0x223c1028613113e 0x10c2133c01b113a 0x99c1a5821d0d02)) (q (w 0x18a40ce81a50f3a 0x17c44d81e9110e 0x81c58288930852 0x7b2133c01b113a) (w 0x20243e380791626 0x227c31787970f0a 0x10e444782050c26 0x81c4498b0504ce)))) (q (q (q (w 0x2274214888d00be 0x221c50484330036 0x226c13d827d0bf6 0x136c33683e91616) (w 0x221c5f081c903d2 0x6c202fc01b113a 0x88c1b4807f0056 0x81c0f78af104c6)) (q (w 0x148c0298433034e 0x311a015c1c9182a 0x6c600d889d00ea 0x8143098783113d) (w 0x7743f48109111e 0x226c12582630f8e 0x224c0e486bd03da 0x7a402f802b160a))) (q (q (w 0x311a103c01b113a 0x81c0d88223961e 0x6c44e805f111a 0x2c3c0ee87e88363) (w 0x10cc02f81b1034a 0x20411141b183d2 0x227402f81b10866 0x17e0e481e90036)) (q (w 0x17c443801b0725 0x2061ea84aa80bf 0x4020d8c48d0f29 0x25940cc81d90082) (w 0x23845e087a50f1e 0x1844223888d0842 0xac43f4805f112a 0x223c23f88971112))))) (q (q (q (q (w 0xf64102889f0c02 0x1082020c01b113a 0x2254308862f088e 0x2274102889f0c02) (w 0x1045cf41018036 0x1fa4080878f12fe 0x225430882b108fe 0x81444f888f00be)) (q (w 0x10600d889d07b2 0x2274020838f1121 0xb32020c3710036 0x227c22b888f093e) (w 0x6c44e8439040a 0x1e643ab8c1717f6 0x180430885031782 0x6c44e8205113e))) (q (q (w 0x1044cd8439111e 0x316402f88950fd2 0xe3c00d889d1122 0x2a0a00dc01b113a) (w 0x1063088bc11572 0x117c25283970c9d 0x6e00d888680bf 0x232080c0f90849)) (q (w 0x37c5b8408d8746 0x76622288f68333 0xa5a0eec4371211 0xb220f4cad1117a) (w 0xac01e42058be2 0x292c544402b87b6 0x81e414801a807b 0x286a111c02f1771)))) (q (q (q (w 0x10dc47342678c6e 0x9ee316899884db 0x11fc5e685e30371 0x6e623181b8859b) (w 0x6a136c44504d9 0x4341a34195832a 0x184447f42e18226 0x13e43ca43398c26)) (q (w 0xd4628887948697 0x17c420481150d51 0xd8e057880286ab 0x23f21b4c00311f5) (w 0xed419343718006 0x147c5c185e50b82 0x1124401438f8976 0x121426380d08727))) (q (q (w 0x147c25d81c9182a 0xe5e220891881a3 0xe8e224800514bd 0x3440158271047d) (w 0x147c1d184a9071e 0x19ec57d402b8976 0xa8c3f940d18a56 0x6c4c988a9047f)) (q (w 0x87c5b742718d36 0x9c45e8828f082a 0x2bec11084410d36 0x17ec2fa841d06fe) (w 0x3441248a9f117e 0x9c621b852b0056 0x83c0dd82bf14c1 0x30cc08580bd152a))))))) (q (q (q (q (q (q (w 0x84c0f781f5008e 0x17ec1ed81c904e2 0x3441248a9f117e 0x28fa138c52b0056) (w 0x7d461988cb005a 0x41408e811f020e 0xf6c13885511132 0xf241e788bf0bf6)) (q (w 0x344124841d153e 0x232a068c52b0392 0x2b8c0fa802d014e 0x2264082811d023e) (w 0x8fa08fc1c90aa2 0x9c6220869b1326 0xafe00d852b15f6 0x264c1c7c4410d35))) (q (q (w 0x2f44f782bf1152 0x8842958afb022a 0xf940ba86c4857f 0x203c3e4850b019e) (w 0x1fac45a88a7115a 0x294c0a4801b04e2 0x1640138073004a 0x56c61c82e715c6)) (q (w 0x88415f810b02ba 0x47c07a833515f6 0x10bc1a783c5079a 0x1874295844500a6) (w 0x2efc0da838e804b 0x6440da869a819f 0x2a540dd80cf0966 0x7bc1eb83170216)))) (q (q (q (w 0x187408f80250426 0xf141bf8afb0392 0x14ac217834f079a 0x1fa012c053088a) (w 0x14ac28281ef04c6 0x142c09e40cf8392 0x229c45688ab023f 0xa8c3fa4149916a)) (q (w 0x24141e0884282b7 0x239c1e0883482bb 0x23f41e0883a836b 0x56c0ae81b5023e) (w 0x7d40b180590292 0xaec067821f12ba 0xccc44c841908ae 0xcd429581c9062e))) (q (q (w 0x33e222834f06fe 0x47e54c81a50aa1 0x2f452980cf0035 0xbfc060811f062e) (w 0x10cc501844105ee 0x3d41a78389004a 0x25c4029842f0bf2 0x3444fc84ed0042)) (q (w 0xac30e81c9088a 0x11e44b640258a56 0x93437440c18c72 0xc7c19b82df05a2) (w 0x4f44b580c1149a 0x143423181791486 0x181c2ae806707c2 0x430b8594819f))))) (q (q (q (q (w 0x1b8c4b287850ef2 0x12ac19b874f0eaa 0x34603383e1145a 0x5208fc0250ddd) (w 0x39c06b81e315b2 0xb64375413d84ea 0x2a5454d8b908293 0x57613a8ad9021e)) (q (w 0x1ebc1a3810f15b1 0x9d417d82e3150a 0x164415688b4836b 0x2d020ddc02510fe) (w 0x11243f841e3804a 0x93622487ea843f 0x78e0f18025050e 0x25bc190845901a1))) (q (q (w 0x11fc31b8a2912da 0xf84033855d0c0e 0x22b445888bb1172 0x136c15688a3114e) (w 0x34622280170a26 0x12ac3aa8a550fd5 0x20141f0855d08fe 0x3443f887f706c6)) (q (w 0x34622280170a26 0x3c406f815d0029 0x1faa00ac27517d2 0x4540da8a59174e) (w 0x2c00480f30592 0x5c22480d1002a 0x5622280830c3a 0x18b445482ad0d9d)))) (q (q (q (w 0x6c041801501a3 0x22b415687f6802b 0x1fc418087e082bb 0x33c40741b5855a) (w 0x1fac45188a71162 0x1b4c224815d036a 0x20c13a82fd088a 0x57615688b8819f)) (q (w 0x1b9c04180cf06c6 0x118c58e8780819f 0xb8c1f088170e16 0x103414888e7033a) (w 0x15743f9813d089e 0x23f448482ad0a1a 0x1b9c17e80cf1152 0x6c13a8083002a))) (q (q (w 0x94015843703c6 0x25a414c40158376 0x33e2ae860712c2 0x9409ec2771155) (w 0x56a00ac11f002a 0xc9a012c8ab0892 0x47e0e484ed0b82 0x27e44f780bd15c5)) (q (w 0x234413a85c10442 0x1ed4510842482b7 0xcb44be848d066a 0x2f4086878711f6) (w 0x56c0fa80470636 0x24f407a8839023e 0x9d40e4805111a2 0x187422685a9048a)))))) (q (q (q (q (q (w 0x149457d87111236 0x54012801b027a 0x54292861d1522 0x2f64bf83e6804b) (w 0x19ca02ec59b00b9 0x2fe400a413d8f66 0x2fa417d8a98836b 0x9d407886d30592)) (q (w 0x203c52c81b88377 0x22a40dd847f0c2e 0x74c153801b086e 0x22e431b802b0c3a) (w 0x45c00a81b50d22 0x1b4c5f341e3804a 0x84c5d881c50216 0x9a40c9833503de))) (q (q (w 0x28843e4880f084a 0x1d3c3da86c108d2 0x3d4620847f1772 0x10dc55288a90536) (w 0x1a2c292802b0c3a 0x29a401286911172 0x540da81e310da 0x47a0e2c24d1322)) (q (w 0x9d402882c50636 0x6d400a85250c3a 0x139208fc1c90772 0x1e1a0f1c1c5086e) (w 0x37c061c0c3065a 0x56c0fa80471866 0x9d402888d1023e 0x94292861d0036)))) (q (q (q (w 0x72400a81b50d22 0x43c2a18c3280a3 0x149455288370216 0x72400a81b50d16) (w 0x9402884a3086e 0x11240f14051838a 0x6d434881dd00a2 0x30c00d4051802a)) (q (w 0x464151874d0192 0x9a405a805900e6 0x17ec36087dd0326 0x1214361874f01ea) (w 0x1a2c0e48c41154a 0xe4c0c288f708fe 0x1a4429280510836 0x940e28015036a))) (q (q (w 0x2d41568882816b 0x540da86910726 0xa8c0e240b5838a 0xbd450a878a8187) (w 0x11243f1810b021e 0x6d434581c9154a 0x128c00a85250836 0x9402881c5016a)) (q (w 0xa1c0e240c38186 0x68c02e40c38186 0xac0dd8c1b0da6 0x9d40da8691004a) (w 0x112402ec0150c3a 0x23ac303821b102a 0x11fc20d81c50056 0x2d431b8051004a))))) (q (q (q (q (w 0x2e7208fc0c30036 0x56e13a82c915b2 0xc841ab801f0231 0xc44255805b0bce) (w 0x1d5c1a18427084a 0x1ed43dc86c71442 0x2f6439686730f76 0x25840ad80f5050a)) (q (w 0x207c303896f027a 0x11fc3f088111036 0x6e45d386370c2e 0x47c224805d174e) (w 0x2d431b80c30036 0x14420d847f0c2e 0x714012802b0c3a 0xab4402401f888a))) (q (q (w 0x7c45d8449004b 0xae00a81b50d16 0x11c1738a9900fd 0x1414478826504d2) (w 0x184222843703de 0x22140e484490a4a 0x6d4345801f0056 0x30a400d4015802a)) (q (w 0xae148801a803f 0x205a028c0eb0035 0x128202dc8a905b6 0x6a02ec0130022) (w 0x3c400d407f86e6 0x30e0678750816b 0x3ae23c845b1779 0x176235847100b9)))) (q (q (q (w 0x3c621e89811691 0x47e0c58105139d 0x6a09ec5c70035 0x11640cb415b94a2) (w 0x65e13c801a8327 0x6a0d1c1a30035 0xa4c00d41b5851e 0x6ee14b801a8373)) (q (w 0x6a076c0ed0035 0x35c00d40db81b6 0x37e06f801a81af 0x6a073c0e70035) (w 0x6a400d40f381e6 0x71613a801a8353 0x6a0eec28b0035 0x6ac00d41e385ca))) (q (q (w 0x6be0d7801a8357 0x6a109c28d0035 0xbac00d424585da 0x9d651e801a84e3) (w 0x6a13bc63f0035 0xb8c00d42799492 0xa1e206801a850b 0x6a145ca530035)) (q (w 0x1a9c00d428d8f0e 0xa46358801a851f 0x6a149cae10035 0x234c00d4297955e) (w 0xa6e4f7801a8533 0x6a15dc6d30035 0x1bb400d42bf8df2 0x7ee0fd801a858b)))))))) (q (q (q (q (q (q (q (w 0x6a16cc6ad0035 0x306c00d42df90de 0xb96335801a85c7 0x6a175c3670035) (w 0x278400d42ed90be 0xc7e615801a8623 0x6a193c5530035 0x155c00d43438896)) (q (w 0xd5e354801a869f 0x6a1b3c8670035 0x24e400d437391a2 0x53e0a7801a86ff) (w 0x6a1c7c7930035 0x2ccc00d43a3976e 0x4be097801a876b 0x6a05fc0bf0035))) (q (q (w 0x2cc00d43b797e6 0xa06140801a8167 0x6a1e0c4530035 0x172400d41a18342) (w 0xf262bc801a878b 0x6a1e6c9df0035 0xcb400d4005800a 0xb26164801a865b)) (q (w 0x6a1e7c4770035 0x10ec00d43bb8776 0x55e0ab801a87af 0x6a098c1310035) (w 0x27400d40af815e 0xd8e1b1801a813b 0x6a102c2050035 0x66400d41e983d2)))) (q (q (q (w 0x6e1aa801a8333 0xd5625b858309bd 0xf66087810b0ee9 0x15221f3c2fb1089) (w 0xb3c0a4440d8bb6 0x17642f1821a8293 0x27b424c8844883b 0x10864bf896501ea)) (q (w 0x1fca213c60304b9 0x6ac26c4429855a 0x14414d442f8a6e 0xe0c1fd80988537) (w 0x47c04289770712 0x63c005800901c2 0x241c08b8b928133 0x38404988a881c3))) (q (q (w 0x1fcc1598874823f 0xe2615288a88707 0x11d4290856f07d5 0xfee159808287d7) (w 0x200c5eb86011489 0x10ee19c80830566 0x2ec20380b508d9 0x8cc1fd8447184a)) (q (w 0x111421a84470876 0x111c22282328177 0x1a8c18c813c880f 0xfcc1b280110026) (w 0xfec3f0436587da 0x118c1fd83628877 0xd945f680b50876 0xca405d8457080e))))) (q (q (q (q (w 0xfcc1fb83d3088e 0xc1c140bb87da 0x2ee21a84470176 0x12ec30f85bd016d) (w 0xdac29883290176 0xaac15287ea816f 0x6ac1b2c4470177 0xd3426c436b816e)) (q (w 0x2dc1bb853106d6 0xac445540b78652 0x10fc05b84470fea 0x15cc0d784d8816f) (w 0x7361fd81cc869b 0xdae222844705be 0x256a1bbc365082a 0xe0e17388bb156a))) (q (q (w 0x2d621b5c36506d5 0x15bc2b084d10426 0xd941bb85310652 0x53c0e6436b86d6) (w 0xdac2198699044e 0xca405b8365069a 0x10fc2228531088e 0x1a6411381e8816f)) (q (w 0x192c1a6843f0866 0x7a629884450652 0xa1a113c0df0371 0x1d3a1b2c1190192) (w 0x60c23f84ab0256 0x1f6c219894f1332 0xd4c0f483d307ee 0x2dc483843f122e)))) (q (q (q (w 0x14c41a68435088a 0xab44cc412b8652 0x4ac0d5888106a6 0x2dc45b8445016e) (w 0x84c334412b888a 0xbbc14741838e26 0xfb401581e98cbe 0x17e40c18415171a)) (q (w 0x158426885f50bf6 0xca4095894d0ade 0x4ae22280b70a62 0x60e1a98a371331) (w 0x2de0958445016e 0x111c40081d510b9 0x1dc11983c08257 0x28dc4004233888e))) (q (q (w 0x37c14c81fc85df 0xde4119812b0306 0x6ca095c4471002 0x71457185ef0356) (w 0xca4007800906da 0x3e2238801116e 0x2e14204836d0775 0xca4007831105d6)) (q (w 0x14dc0d9400f816e 0x60e2238801116e 0x10bc09783a10af9 0xdec0fe80b70652) (w 0x111c40083290306 0xb5a007c00f0256 0x15f20c1c8b7088e 0x14dc217812f0756)))))) (q (q (q (q (q (w 0xca400781831102 0x28dc007c12b016e 0xb72095c4471002 0x114065412f87c6) (w 0x6141f08c0c8197 0x2d34118840c8307 0x4dc48341b38c2a 0x1cac3f6413791ea)) (q (w 0x1994598866683fb 0x46c023829e8467 0xf5c0d18265038e 0x189c0e2828d0866) (w 0xba41eb82c88237 0x734152862b038a 0x1e2a14cc7eb0c5a 0x8840f742dd832a))) (q (q (w 0x6ac29983d7038e 0xbae152814f05be 0x1da437f86dd0ff9 0x7e43c7845d0916) (w 0xcec12e8ab70f2a 0x8840f7853d0fe2 0x71c3f0811b100a 0xf5c05a8213006e)) (q (w 0x184415787fb061a 0x200c3fb86030ff2 0xf6c17589030006 0xa940e2862d039a) (w 0xb2c3f582990fe6 0xb9c0d887e28653 0xa2c0018803069b 0x20143f582a5038a)))) (q (q (q (w 0x240c19482c90c4e 0x18b40e683db05d6 0xa9414c87f3038a 0xd3440243298fd6) (w 0xca413a81a30866 0xbac48180031006 0x7341ed82990fe6 0x1fac15281c50c5a)) (q (w 0x10fc12e87f08533 0x12b43da87f5140a 0x46c3f1880512fa 0x2d4401810f0fc2) (w 0x18b40e6800307ae 0x180c14c87eb054a 0xa9405a81cf0c26 0x46e00188030fd6))) (q (q (w 0x53c3fb81c50056 0x1fac152862d039a 0xba408682dc839f 0x18b40e681cf0126) (w 0xa643f582a5038a 0xee4174878a839f 0xa3c00181c10126 0x9761528195038a)) (q (w 0xb76174810d0f15 0x18bc19a832d1205 0x1ed45028a21084a 0xe3c402897d091a) (w 0xbae30987f70c06 0x46c0e7825d0519 0x7143fb82dd0fe6 0x18b40e682a5032a))))) (q (q (q (q (w 0x1f8c17582990fd6 0x200c07a878b0216 0x1fcc08d81cf04ba 0x71414c819505ba) (w 0x1fac31681cd054a 0x13d40d8410b8fee 0xaec1c78a35100a 0x11c3f1828d038a)) (q (w 0x1fcc08d810b021e 0x65412e880305ba 0x71431681cd0fee 0x73c14c87eb054a) (w 0x71c02381f28217 0xb7c0d5853307ae 0x18b40e682990216 0x27ca085c7eb054a))) (q (q (w 0xb2203dc07b000a 0x46e0e2862b05ba 0x1e4408d842d0fe5 0x6743018803019e) (w 0x6e43fb82cb04ba 0x1ffc0e282df0056 0xa940ca810b00f6 0x46e31681cd0fd6)) (q (w 0x6c65a4898112f9 0x73e0d183b104e9 0x1f8c0d888050866 0x1408780470fee) (w 0xba43f981c706e6 0x11c0e741b1838a 0x714313829f0866 0x184c17c41cf838e)))) (q (q (q (w 0x1fe40e788050c02 0xc40182db0362 0x2d417487e10fe6 0x1ffc03d811b07ae) (w 0x73415281c50216 0xf0a03dc7eb0c5a 0x25941d9858d0916 0x53c041411b92fe)) (q (w 0x13b42d084ee8363 0x18b40708428839b 0x97637a8082839f 0x1fca0e7c8a9039e) (w 0xa6631680e114ba 0x22a431680e1047d 0x233a16ec1a1047f 0x7ac0de88fd0356))) (q (q (w 0x2dd40d985b3081a 0x1da44bf87850ce2 0x11ec3a787550496 0x13fc6068a1d17be) (w 0x239c1d783e102f2 0x111402e88fb102e 0x1fcc460844100fe 0x160c30a862d01c2)) (q (w 0x73c48282dd1216 0x115c14c801511fe 0x60c1738ab480bb 0x110422288fb11ce) (w 0x198c33388a90456 0x18b407087f300ba 0x241416e890b0b06 0x17600a88ff039e))))))) (q (q (q (q (q (q (w 0xf7c19f8b3f1385 0x1db43c287ed15ca 0x1ed43db847b0906 0xf840bc8671181a) (w 0x110403f88fb102e 0x3843f988c11202 0x160c30a81d30c5a 0x73c48282dd1216)) (q (w 0x13d431a801511fe 0x14fc473814b11fa 0xa6402e85ed0c66 0x115458b835480bb) (w 0x1b6436e86e30e3a 0x56411b83bd037e 0xa7c1ef80f502aa 0x1b5c3b687850eae))) (q (q (w 0x1edc3dc81bd008a 0x107c05887bb0f6a 0xb9c41b8ab517ba 0x9d447e81a309ee) (w 0x2404310814f038a 0x160c30a81d31182 0x61400a88ff120a 0x242c31680e10fe6)) (q (w 0xa6416e869311f6 0x11602e88a9039e 0x11c056808d0149 0x91c50081150f9e) (w 0x2ad40c880c50442 0x188414983d90bfe 0x23fc0d581dd097a 0x22a40c2890b002a)))) (q (q (q (w 0x23ec31680e10fe6 0x13a2046c1a90596 0xa4c1d882e7008e 0x23414386210382) (w 0x1964138828f048a 0x38402e8693008a 0xa640e789050c5a 0x19ca022c23f05ba)) (q (w 0x7dc041405d968a 0x2960d58082811b 0x20a062c12b1249 0x71414a406d80da) (w 0x4ae0f98082822b 0x23fa0a5c40f0371 0x14544984179802a 0x7041d8418389fe))) (q (q (w 0xa5c0ad8027051e 0x20ca013c1a9038a 0xaea059c8070166 0x1f8a0adc1c505fa) (w 0x1f820d5c17702ce 0x56c22181ab00c6 0x5ac3fa406385fe 0x201a0d5ca1f1072)) (q (w 0x20620d9c17f02e6 0xbfc0d983fd02ce 0x18e0ad80630cda 0x73e5d385cb0fe9) (w 0x7140eec28b05cd 0x5cc224891683e7 0x112442241f78886 0x20ca0fbc10503ee))))) (q (q (q (q (w 0x5ba11fc78d02e6 0x1e54057416f9842 0x6541b4848d16ce 0x18c0b9891b11f6) (w 0x8fc0fb831f0212 0x110c08281070206 0x2745b581fa832b 0x2bc4158abd07fe)) (q (w 0x2ad400186030166 0x20e441b883b02fe 0x5bc0fb81951092 0x41c081823f063e) (w 0x71407a8109020a 0x7ca059c44300c6 0x18841ab4195867a 0x300424d891703e7))) (q (q (w 0x20640bd87d100c6 0x14422180b3032a 0x20920cac4431072 0x61c0bf820b0936) (w 0x2cc0ca805103e6 0x1e424d41f780c6 0x1f341a287ce83f7 0x48c0c381fb0faa)) (q (w 0x111c21c8343015e 0xdfc04e806102c6 0x2cc0fb81c50576 0xf9c0ca805100c6) (w 0x1440f981c50576 0x6560fb80630166 0x7cc03c849b122d 0x5bc40c833d0246)))) (q (q (q (w 0x6540a8816702e6 0x18c0b184430166 0x546158807a8167 0x6143e841678166) (w 0x61c3fa416f8f7a 0x1a7c02741818302 0xa14044878d04ea 0xb9c17a80ed01b6)) (q (w 0x18840f9829f0526 0x9d206dc1c5122e 0x224267804f166a 0x3b41b38285057e) (w 0x7cc14f829305ce 0x36c0c288010c42 0x4e40318163038a 0x6040b781ab02ce))) (q (q (w 0xd9c0ee404f8166 0x772031c139038a 0x18c0c2893d01da 0x7140d5804f021e) (w 0x71415d404f8166 0x5ac400406385f6 0x13c0318441108a 0x2002027c0b302ce)) (q (w 0x73a031c82502ee 0x13c0b380630882 0x10dc422404f8166 0x111441a40638562) (w 0x20f4424883902c2 0x211400a81a10882 0x13c03188370006 0x1bd41d24063908e)))))) (q (q (q (q (q (w 0x12f413f820e8113 0xa3c13a814f0346 0x434205829306e6 0xe9417480271066) (w 0x211400188370c56 0x211c03188430112 0x10e43ba4027838a 0x1d3422488dd0006)) (q (w 0x22637a834680c7 0x5c3e1852f07d5 0xbb422084450112 0xe3400188130d22) (w 0x1d341a38381070e 0x18c3c587490546 0x18c261878a802f 0x5e00b87750e92))) (q (q (w 0x20a031c53d0105 0x54457408990c6 0x36e08883d88167 0x109a076c18102dd) (w 0x181c0f341118c26 0x58616a8280829f 0x8620b3c0150439 0x152c5bf416b8c06)) (q (w 0x5de31181cc82df 0x3020a6c60f0299 0x185c16640c188b2 0xf630a803c8303) (w 0x46a0cac66103d1 0x13f4116411b8682 0x10e30c80428357 0x20a00dc4050035)))) (q (q (q (w 0x98c04141cd8a76 0x7761328082839f 0x20a0d2c1a50105 0x14d404141a38346) (w 0x7a6299808283cf 0x20a0f9c5230105 0x14a404141f78a6e 0x82e134808283f7)) (q (w 0x20a10cc25f0105 0x1f4041407980f2 0x1d603a808280fb 0x20a039c0730105) (w 0x1bc041406b80d6 0x6a60d4808280df 0x20a0f2c1e50105 0x70c04141c18382))) (q (q (w 0x7260e480828387 0x20a0d3c1a70105 0x1dc04141ad835a 0x71e0e3808280ef) (w 0x20a0f7c1ef0105 0x7d404141ed83da 0x6de0e981b68107 0x13520e9c4330705)) (q (w 0x72427741f5814a 0x8b61578748843b 0x1e2c11fc1050245 0x189c03042459066) (w 0x98e152874884bf 0x2bea132c44911b9 0x7d43994269839a 0xf8c195862e83eb))))) (q (q (q (q (w 0x13d40fa427f8c02 0xc6c18a862f0222 0x7d630980170c02 0x2c543a380790489) (w 0x1e643ab8527182e 0x1e3409c822d03ea 0x110c22b84750e6a 0xe341c383c9088e)) (q (w 0x1d243ba83190702 0xc5413180510872 0x7d608b80170c96 0x99210ec6290439) (w 0x186c19141f583ea 0x1e2c1518748845b 0xab40e6424583ea 0x7d43c5834715f6))) (q (q (w 0x19e42ff42638e92 0x18841318319071a 0x5c325831b038a 0x15b400bc24511ba) (w 0x872131c1f50f16 0xd1c0fd831b062e 0x99615888b8843b 0x22e2021c33b0085)) (q (w 0x1f40414281854a 0xa5603e812a850b 0x262a14bc1c704c5 0x11243fc42998b1a) (w 0x86410742cd802a 0x50405142dd83ba 0x1ee43b8803c8147 0x5060e48082807b)))) (q (q (q (w 0x1b40f28c1f04c5 0xcec08041e580ea 0x23a16fc8f5120e 0x259c538403f807e) (w 0x102047c8f50fb6 0x200a174c33b1546 0x17ec1a442eb8006 0x72450880f5053e)) (q (w 0xbd64bf89650c52 0xbe6083810304c5 0x26b218ac2af122d 0x40c57143178a06) (w 0xc6e0d4809c8633 0x7cc25d81ad14c9 0x39c0d481ba835b 0xa7c209808281cf))) (q (q (w 0x41c08180168647 0xc562248314820f 0xa94194c0a50139 0xb7404f432b921a) (w 0x2a8401d82b906c2 0xe9c0a787fd0b02 0xee19d863715da 0xb6c096855b0656)) (q (w 0x1c9c3b4879112d2 0x1b7c33686990f32 0x46c4b284f106fa 0xc544d7833b03f2) (w 0x24444628153122a 0x1804309862f0f1e 0x112448b83691232 0xec0b7409f8836))))))))) (q (q (q (q (q (q (q (q (w 0xa0c36a8b470ab6 0x7e41be86df013e 0x18dc4d7833b09e2 0x1da44b2879112d2) (w 0x1e3c3cc87270236 0x54c48a866d0d32 0x2444309862f118a 0x245c1b489190c02)) (q (w 0x22ac18a841b0892 0xee2248917062e 0x1e3204fc0a5050d 0x45414f81030636) (w 0x243c0e48629038a 0xa94455412d8076 0x4b62248917025a 0x1d41318103183d))) (q (q (w 0xaa4002415380da 0x20e2071c0e3121a 0x25fc314897d079e 0x243c09680e30f1e) (w 0x106c1b489190076 0xaa422489170c26 0xee2248917025a 0xa54071c2250865)) (q (w 0x13d44e488e90392 0x1804309862f0222 0x245c20d83691232 0x243401d891b0892) (w 0x7ec03c8140825b 0x1dcc48a87d1121e 0x8d41188251049e 0x1c3c3b483090496)))) (q (q (q (w 0x2434096879b0f1e 0xb2c2248917013e 0xabc02780510536 0x20a096c449122e) (w 0x4b20a0c1c903f6 0x112448b88ab054a 0x11241528916825b 0x7e60e2816f9156)) (q (w 0x2bb40b7809f1219 0x7240e3890f1562 0x1da431381f9053e 0x1804309862f0f1e) (w 0x245c20d83691232 0x7e601d891b0892 0x7ec2cb81c90041 0x246c152834e8463))) (q (q (w 0x112448b88ab0076 0x6f40fc423581ea 0x243a0fcc0f5046a 0x1da40de81c905d2) (w 0x1804309862f0f1e 0x245c20d83691232 0x157c38042358892 0x1de410886e30402)) (q (w 0x10041df85930866 0xcec04d80410f4a 0x1c9c3c889690f1e 0x1804309862f0f32) (w 0x25c403a83188137 0x165c0a08231159e 0x8d404d890f03f6 0x246448888c503f2))))) (q (q (q (q (w 0x106c224891706d2 0x189c2d488ab025a 0x26e4d7803b1236 0x1f404681a70865) (w 0x243c4e4850311d2 0x20a03ec4f50392 0x26c27a807d02a6 0x246c22489170c4e)) (q (w 0x10cc48d407d8076 0x1f40ee803b0137 0x112448b88ab055e 0x24340b783288077) (w 0x112448b88ab055e 0x5840ce80ce80fb 0x1e4415281c5013a 0x245403e85090c5e))) (q (q (w 0x246430088ab0076 0x112448b83690c26 0x68c219403b8836 0x222c48d86350296) (w 0x13143b287a91692 0x12dc30381c50c42 0x243c27b84bf097a 0x1f62ae8917002a)) (q (w 0x88414f804703d9 0x37c0798017038e 0x1f40ce828704ea 0x5e0e289170c42) (w 0x9d418181a30135 0xab400b82cb060a 0x245c00a890f0546 0x5e01d87f50562)))) (q (q (q (w 0x28842228a3911d1 0x544878adb0f6a 0x734116891b0c6e 0x1fd41588917055a) (w 0x68c173407d8076 0x4b606f82628137 0x71449e829f038e 0x1f441c809b050e)) (q (w 0x245c15182ad0c42 0x3cc01d87f50562 0x1f441c809b050e 0xec3fa82a3055a) (w 0x8ac20b84d880fb 0x6c457d869b0866 0x24340f3809f014a 0x192c03e8915002e))) (q (q (w 0xa8c1588917055a 0xa3a00bc03b0fea 0x26c49e82750526 0x3cc143407d8c42) (w 0x123441c809b00fa 0x23a4044891504d6 0x24640d0891b088a 0x188400a890f002e)) (q (w 0xa8c15682b1122e 0x4aa00bc03b0fea 0x734116407d8646 0x26e11081ee8113) (w 0x18dc30a8aa10ce1 0x83c0d1808c8297 0x7ba024c1c30092 0x29426c41538346)))))) (q (q (q (q (q (w 0x5be197857103d2 0x98a024c04903dd 0x360098011001a 0x4603680750489) (w 0x4e19181a5052d 0x9d2036c27d0021 0x35c16441c38346 0x6a40dc40d78206)) (q (w 0x71c03581ec83df 0x71c089813083f3 0x70e13881c28227 0x8ca100c03b11f5) (w 0x190414881c30362 0x8ae5e4837c8423 0x2c6204bc0970019 0x70c219422d810a))) (q (q (w 0xa7411081ec8463 0x8d610087f48467 0xbdc00882dd0281 0x7ec0e480210206) (w 0x14c03e40218b2e 0x7cc15e81770096 0x12e0e486230976 0xbdc21982dd02a5)) (q (w 0x542029c1fb0392 0xaac11841038872 0x54e08184390fd6 0x118c4078a3702b5) (w 0x1e640b68757143a 0x22e417f8b8f105e 0x18b421c87eb02a6 0x22d445388af0c22)))) (q (q (q (w 0x2ea0a9c1031156 0x10d40a9415b8872 0x5de235800c82a7 0x3cc17081c503dd) (w 0x44c1dc8131043a 0xc4421841318392 0x7ba0f9c4050592 0x7cc086826301e6)) (q (w 0x18940ad81c50226 0x10e4159807a83df 0x7d20f7c1ef03e7 0x4c40a941f581d2) (w 0x4c60f7815b091e 0x14c25e867f0789 0x34202813102de 0x56c0f784930922))) (q (q (w 0xb5453e405383e6 0x203c0b4882e8263 0x25c05641538366 0x3204bc18b181e) (w 0x82c607809707e2 0x56e1058140812f 0x303204bc18b012d 0x5a624183d50b1a)) (q (w 0x23d20b7c5f70cd1 0x24c40c184f7018a 0x62e20d86ce818b 0x30320d9c06b04c5) (w 0x26ac1c241ef8b06 0x45c0c541f387aa 0x22d20c5c43705de 0x142c48e421d8546))))) (q (q (q (q (w 0xc2c4c2423189fe 0x157425c85830c2a 0x259c0ba8118848b 0xe544b141198fb6) (w 0x122c0fe41758732 0x5d2127c6370682 0x1d0c53f4175873a 0x114201ec03d03fa)) (q (w 0x8ec4d241fd893a 0x94643881228477 0x8fa138c07908fa 0xd4c4ca423f81ca) (w 0x460088122850f 0x28b2148c0950e9d 0xbd2149c33b0a0e 0x5fc255874f0542))) (q (q (w 0x8fa14bc3e108fe 0x1f6c3a3884500f2 0xbd43a78a3117f6 0x7c449883e108fe) (w 0x8fe41288f5120e 0x7c449882970542 0x22dc4f582ef128e 0x62c48388f5129e)) (q (w 0xa7c036807c852f 0x1b631481fb0392 0x48c04880d903e9 0xf4c0c68079015a) (w 0x4bc255824b0fb6 0x254382874f0612 0x24c447a894f08fe 0x1184422810500da)))) (q (q (q (w 0x253c45b817f05a6 0xbbc14b818b120e 0x62406e801080fb 0x9c2008c0e5020a) (w 0x11cc09787db031e 0x1a44a682cb0e9e 0x4442284a30032 0x253c23f88b701ca)) (q (w 0xbbc0c5890711ea 0x1f6a00cc07d104a 0x21c4097807502b6 0x24c417a806d0e9e) (w 0x22dc4f582ef0032 0x241c47a894f08fe 0xa4a00cc2970316 0x62032c06507c6))) (q (q (w 0x2aa200cc8b70542 0x61c032407180e2 0xbbc143801880fb 0x2d5a048c2ff0033) (w 0x251c47a81830096 0x724198854081b3 0x21c0f6808d006a 0x73c03c80e9034a)) (q (w 0x100c07f89e2806b 0x4dc1fc8043145a 0x120446d833b12a6 0x259447a83e1120e) (w 0x15c5c6816e810f 0x9f4114822511ba 0x21c41f481ed0bf6 0x1e421981cf006a))))))) (q (q (q (q (q (q (w 0xb4c3368a7b0fb6 0x7243ad870f0c4e 0x12c4928301129a 0x289c06c80871262) (w 0xf845fd874f0ea6 0xbbc048884502fe 0x241c45b88f50032 0x26da01ac9470316)) (q (w 0x15e0bf8463083a 0x1c6c5c683c70a2d 0xcec02b894d01d3 0xd401089311312) (w 0x120447a801905de 0x241c45b8091108a 0xd645b82a10316 0x22dc53d89571671))) (q (q (w 0x41600c8641128e 0x63c03c809904a1 0x4bc08287da825f 0x1d6c3aa870f0f0a) (w 0x44422817317f6 0x241c45b847301ca 0xf8401a8825093a 0xbbc06c88f5128e)) (q (w 0x4ba082c18b0032 0x23543ed845701ca 0x24c402589251012 0x1d545138785010e) (w 0x5cc5fd874f0ea6 0x253416a82ff108a 0x6417780d9020a 0x12740c58907116e)))) (q (q (q (w 0x251c1f08035104a 0x21e45b82a111ea 0x138a06cc4730475 0x2340f684f5037a) (w 0x13ec190873e820b 0x69c144892501a6 0x34e1778117033a 0x28b418e84fb0e6d)) (q (w 0x41402c81e506ba 0x178c328855b01a6 0x10cc21181dd0bd2 0x25844b48965144e) (w 0x3d407e80ff0d66 0x1d6c3a8874f0ea6 0x189c1f18c2f0f46 0x3644a682d50c12))) (q (q (w 0x24c419d8989116e 0x23d400c80870042 0x209400888450902 0x62c48382ef006a) (w 0x21c411687a281a7 0x1e4105812301ea 0x120406987db031e 0x4449888450676)) (q (w 0x241c47a80190042 0x209407280870316 0x22dc15082ef006a 0x5cc04888448033) (w 0xbbc22388b70032 0x6422189168033 0x7c44a8401985de 0x24244a481d91266))))) (q (q (q (q (w 0x7c440a4035802a 0x21e411881d104e 0x2012048c08b1175 0x110400c40d38892) (w 0x3f607087f281b3 0x1a022c0451211 0x1b641fc8403003a 0x25940218a2712a6)) (q (w 0x12ac01c874f0ea6 0xf8427f833b145a 0x760c588a8800f 0x6400a85b10121) (w 0xf2a01cc01d0902 0x5b42d84007800e 0x5404888a7000e 0x740598039176a))) (q (q (w 0x1bc13140398032 0x111401c404380ee 0x98a01cc8ab0032 0xa8c01c4077821e) (w 0x1d0c3dc895a8073 0xe410e40b3884a 0x112415a4039854e 0x6407e848108fe)) (q (w 0x3fe0c58039046a 0x5f41868173000d 0x1fe40f888050fd6 0x6400a84491332) (w 0x62c01c823501fa 0xa843f5400781fe 0x1c01c80190892 0x1c2c88018800f)))) (q (q (q (w 0x7ca003c0d90072 0x4cc04b40398906 0x72042c073010a 0x1a4445c401d8546) (w 0x25e00c800704d2 0x36600c8269000d 0x82c046801305cd 0x4c03981b28027)) (q (w 0x43c04282628027 0x3743e48b370026 0x1dc0094073901e 0x3743e4807301de) (w 0xa443604073901e 0x1de00a88af08fe 0x1cc41783591471 0x1c0e6862100ee))) (q (q (w 0x90400c8015115e 0x7445d847f0c6e 0x36434589911156 0x110404b80070032) (w 0x17d4601401d8032 0xa8c00e4073978a 0xfd4006401d854e 0x6400e82cc801b)) (q (w 0x1a4400e839280ef 0x3b2042c0070032 0x128c40140138026 0x743f5408d8fc6) (w 0x2ca04bc0190892 0x62c00e80fd08fe 0xc94017826e81b3 0x1bfc3bb895b04ce)))))) (q (q (q (q (q (w 0x64c161803908be 0x37406c80f50026 0x16a43fd87e10c42 0x18dc16a8609061a) (w 0x1864042847f00ae 0x127400381cd15f6 0x7407e833b0032 0x1dc00c84490316)) (q (w 0x6400e809701a6 0x4c224808c8027 0x25c57d869101a6 0x740038019039a) (w 0xbe15080968027 0x6400380890026 0x7413d4007805e 0x8d2003c0070032))) (q (q (w 0x640c5801d0882 0x145445a4007800e 0x6605d80068027 0x67a00ec2a5000d) (w 0x7ec5e9402f8bce 0x1de45788ab14d2 0x21645d80531151 0x22647d80531235)) (q (w 0x2cbc5cb80810dfd 0xfba040c17f09ba 0xf7422f835b0736 0x25e2388176811b) (w 0x1f8a05dc45f05e5 0x110c00c40d98902 0x37400e88aa81bb 0x48c04c87b081bb)))) (q (q (q (w 0x1e425280e508ae 0x1f243ab816302a6 0x12040b8879917aa 0x2b5441783e1171e) (w 0x8402582ff116a 0x127430288bb114e 0x37420d8019003a 0x6422380070c26)) (q (w 0x7400380031172 0x8600e8007010a 0x4c0d687b100d9 0x6400388a7019a) (w 0x1e3c3178447003a 0x1c307860505ea 0x6406e802108fe 0x4c21c88a88027))) (q (q (w 0x1f22009c019003a 0x1c02c807904fe 0x2de43e440218032 0x12043d28c2f01ea) (w 0x640728011105e 0x1c00988af0c0a 0x2a0c2f08b088023 0x234427865312a6)) (q (w 0x44407813108c6 0x45c458830d0042 0x4c457833b0032 0x1da44b2879112d2) (w 0x1e643ab87270f1e 0x460038605085a 0x229c00884430401 0x4c19c80190582))))) (q (q (q (q (w 0xc140801d000e 0x4600c8447000e 0x460088389000d 0xaa400884390031) (w 0x4241ab4007800e 0x2bc001811e8023 0xca2009c0070872 0x76c1af4019800e)) (q (w 0x1a4382871f0612 0x211200ec5070676 0x106418e801d058a 0x24c402789950032) (w 0x6bc19382cb000a 0xc7c4388205013a 0x1c14d80510892 0x197c2cf8c56803b))) (q (q (w 0x1f6c0cd801d012e 0x24c414781e300fa 0x265422480050536 0x1c23f80190ade) (w 0x7c40028930803b 0x7422388f5128e 0x253a00ec449000e 0x38400e80510746)) (q (w 0x80200ec449000e 0x51400c801d151a 0x1c05784390026 0x4c13288028027) (w 0x27c0ab812c803b 0x8600381c50226 0x6c405281f70135 0x4c03d404b800e)))) (q (q (q (w 0x1a4159802080d3 0x1a404983d080d3 0x237200ec01d0006 0x78c06f82190092) (w 0x27c0f48157051e 0x7c44a381c50362 0x1c052800f11ea 0x1a540f480728093)) (q (w 0xa3a034c007014a 0x123442281b105f6 0x3c47a893104d6 0x1c2378069128e) (w 0x26c0e3819880db 0x79c05281b1013e 0x7c44cc4073800e 0x21600a80798ff2))) (q (q (w 0x6c414782430135 0x23600381e7014a 0x200404cc1d50041 0x122057c01d0026) (w 0x2534009880103aa 0x12600e80af120e 0x12448b8a8d00d9 0x253426d80af120e)) (q (w 0x1c0024049803a 0x4c05781fc80db 0x2be003801d001e 0x842066c1d51001) (w 0x245c237868900d2 0x1244a780cd015e 0x4c4a6806d1262 0x1cc024c007003a)))))))) (q (q (q (q (q (q (w 0x1a6009880302ba 0x17743ff80851725 0x4c3fa801d0c42 0x7602480690882) (w 0x4c00e81a11009 0x4e00380690092 0x1a200ec08b1155 0x72036c049011a)) (q (w 0x545a1801d888a 0xab421b80450882 0x124034806d0026 0x68445d4073800e) (w 0x1b41568073000e 0x4e02480690026 0x89a024c11f0fe5 0x1b52034c007032e))) (q (q (w 0x2f43c7406d88ca 0x6600c807a80e7 0x1c31580510021 0x14c15787eb0023) (w 0x182024c0190092 0xa2c4578433068a 0x4c028809d136a 0x1ec00381c5000a)) (q (w 0x106c1578a8d046a 0x26a00cc0190092 0xbc1b24049838e 0x26ec54e81650082) (w 0x22bc45188b50ad6 0x1b1c40788a9114e 0x7a4317879b0f1e 0x98c0e380490096)))) (q (q (q (w 0x27c0ab8339016a 0x140e280210362 0x1a415880130c02 0x1c00c82b3014a) (w 0x98c02481b08043 0x1a401084f50782 0x1c00c82b3014a 0x174426683c88033)) (q (w 0xa4c16c83d3028e 0x48c130805900e2 0x1f6c412818f0576 0x1f402b89470b02) (w 0x1a6423f81f103c2 0x241c19d8a8d002e 0x253c008804f0c1a 0x22dc10282c90a0e))) (q (q (w 0x21c404f83a30516 0x14404e831f0536 0x23d4009864b1002 0x1449881c5001e) (w 0x264010c0070032 0x1c2453d402f8032 0x8840fc87db011e 0x12427a81e9128e)) (q (w 0x6c403482cb11ba 0x55c156804f014a 0x241c19d8021038a 0x24c400788f5005e) (w 0x22dc0038019000a 0x77c23440058032 0x1114002400f88fe 0x1a402482628033))))) (q (q (q (q (w 0x7140ab80a50362 0x2e4c0024021800e 0x140f38020805f 0x10600c88a68043) (w 0x2ca024c24d0009 0x1f8405a82c901ea 0x215c069847f00ae 0x8d4310827b0676)) (q (w 0x18640098437151a 0x1400a84490ff2 0x1c01082ad005e 0x138c0eb82928097) (w 0x201417f87e30902 0x12c3ff808507c2 0x8d413d87f90a0e 0x5402782ad005e))) (q (q (w 0x10dc546862d0892 0xbe00380050042 0x21a400240498092 0x1ee40e9404b805e) (w 0xb2407a84250e86 0x3c40780b5057e 0x22ec19d861908fe 0x2dc42b88a7115e)) (q (w 0x10dc31080150026 0x124025802f000a 0xbc45a8013800e 0xbfc104882e80e3) (w 0x5445780910722 0x640208071010b 0x1124024804b0026 0xbc455802f000a)))) (q (q (q (w 0x83a002c021151a 0x1c0da40138cee 0x8600381b88033 0x6ea015c0070055) (w 0x1c05a402f800e 0x12600380de8083 0xada025c00701e5 0x1c0e24071800e)) (q (w 0x23600382128117 0x9d2047c00713a9 0x1c13b4099800e 0x27e00382788137) (w 0xa32052c0070515 0x1c14740af800e 0x2d600382068167 0x7a05bc0070575))) (q (q (w 0x1c171401f800e 0x33600382e4817b 0x2d0a069c00705d9 0x1c19340dd800e) (w 0x396003834281bf 0xdfa076c00706ad 0x1c1da40ef800e 0x2fe00380be81e7)) (q (w 0x68207ec007076d 0x1c03f40ff800e 0x416003813c80ff 0xb22084c0070799) (w 0x1c1e7411f800e 0x276003809c8247 0x812096c00706c5 0x1c00d412f800e)))))) (q (q (q (q (q (w 0x14600380508037 0x9a098c0070329 0x1c08a4027800e 0x4ce00381a8822b) (w 0x68a027c007009d 0x1c14d4137800e 0x39e00380e6827b 0x70a06bc00701ad)) (q (w 0x1c0894145800e 0x1e003831a8227 0x241a0a3c3971299 0x22448b415782f2) (w 0x56e0bd8a7a8113 0xee3fa803b0111 0x3605483f10019 0x98a044c3f10261))) (q (q (w 0x82054c0490096 0xb9a098c04b0266 0x24c483415d828a 0x124086811e8127) (w 0x22c089813104c6 0x40c16b40498c56 0x40e024866d0022 0x1240818af3116d)) (q (w 0x22a2008c66d0022 0xba008c0110126 0x424131804b0266 0x2e9418381ca805f) (w 0x24e21b80108097 0xf8c378821704b5 0x1b8405d832504ce 0xb2c41b8ab50172)))) (q (q (q (w 0xac117803901b6 0x4c405b826d01da 0x2404460866d0082 0x18dc07087f3030a) (w 0x185447e80450c0e 0x1884045862d02ae 0x16a404988a9000a 0x71c05440398022)) (q (w 0x36c04d80b9853e 0xdbc04dc08b0262 0x272c3d587570c42 0x2e9c02d860708c6) (w 0x11407088fd102e 0x19b401c80931152 0xe600280110c5a 0x9b455a83e103dd))) (q (q (w 0x24140c286210136 0x22a407081570fe6 0xe4336862d086e 0x10dc47d40398022) (w 0x4201cc0110072 0xe6049803901a2 0x1bea022c0030259 0x254038874f0102)) (q (w 0x2cc0778931132a 0x1c09e8825020e 0x24ec45b880101ca 0xe423f812d008a) (w 0x18c142405b861a 0x23ac0e0821900e3 0x140458345016e 0x24e23f834a8103))))) (q (q (w 0x248c40d80810fed 0x180423f821b0126 0x98a040c0050c6e 0x454314800701ae) (w 0x2ee002891d0137 0x1ce30b8073084d 0x1cc57e80ef11d9 0x2dc0e0821900e2)) (q (w 0x2ba003c08b000e 0x26c49740718116 0x14405d8071000e 0x4cc14a40078c96) (w 0x204003807a80e3 0x1ce1a289b4800f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3813588059840100953665745196412329075820142596),(1,16979533911),(2,229),(3,2576175541247722039822066141954072),(6,72845824204910803681378440),(7,38388006990260991867199513),(8,16644038742),(9,9335115471767989502124),(10,2040039),(11,123151745474625),(12,12617924772),(13,9371896335837447749766),(14,75264487744117114831298624),(15,10335994003),(16,11946721428),(17,504463087085592613),(18,1143997876692066345),(19,711636915207782425),(21,12617924756),(23,12617564200),(24,131957302001805),(26,76776087826070365180756065),(28,15033426006),(29,1117015861346697240),(30,2576158207669025284393076144136262),(31,9961593105865477586959),(32,1286293),(33,110510717607976),(34,68177841807384),(36,1761320),(37,309516445619338758067617079328),(39,532513),(40,1253525),(41,17114521721),(42,135253286338695),(43,309520676712115436783514689565),(45,74961665529477359617769496),(46,314473646569839793368899731478),(47,940940819941250617650820399181),(48,17047003262),(49,132506789158952),(50,255044968012293730546609291281),(52,1343635),(53,79723788034088),(54,114852638899400974946377757),(55,110510113611816),(56,8560194564996067270696),(57,378848040028330139209087770688),(58,84121834528808),(59,1022611318495069246729939845160),(60,569498361938433771168663789592),(61,10201538584),(62,255044968012293730548219977745),(63,2072733),(65,1044931881714384936),(66,41377089642332342009731265615691776025),(67,628946083992553136999522557980),(68,76473450466225446781952145),(69,179),(70,12684927125),(71,136349710721144),(72,76775645018622205146882112),(73,38388007003775090224275543),(74,15237582618667923464265),(75,16980353230),(76,1540260),(78,1343641),(79,103915526291484),(81,5517013501037429796842939644780552),(82,11946795156),(84,1220742),(87,138550411755668),(88,4685981958111746572326),(89,16980091054),(90,140204578144404),(91,11946803357),(92,1107983374935564328),(93,84119485448232),(94,1343645),(95,1153060609002799291),(96,37783211994024354503122976),(97,106692315775973391331721252),(98,1117019159479066729),(99,9298059812248247607377),(101,32039153918680209994088487),(102,1153060609002799277),(103,126035128889807458127020068),(105,17181941917),(106,8296352310013454361379438493581316),(108,5829855727768268627992),(110,139104932995136),(111,139105066647702),(113,17114308773),(115,103364361756712),(116,1148557009845362808),(117,35666890756857257301090326),(118,139654486737044),(119,15503581334),(120,38388006967746293205286972),(121,1153060607593136300),(123,2150158273491163044391430960373764),(125,12618036868861837647879),(126,1153060609002799278),(127,17114833145),(128,12617996332615759814681),(130,7748515290160644759645),(131,84122774044792),(133,132501352685592),(136,1693419987123494985),(140,5679688767733557450794167292837908),(141,124826276911221665302241359),(143,16510009492),(144,307041169708493862060008423452),(145,16510083225),(149,1044926384022028328),(150,16912449560),(151,14161199252),(152,11946467368),(153,11074052136),(154,76169300279688057769386131),(155,11611185192),(157,37363895547520873333259524109595395623388837290013),(158,1540249),(159,86441664509200145917911062),(160,1085494515601571880),(162,16979959848),(163,138546787582048),(164,15089999660526313381934),(165,7748194943147648886139772580872236),(166,7646782895130054720405976321114141),(167,14020088513049668362285),(168,10201538625),(169,86871888371745),(173,11806425149670160572433),(174,16979845160),(175,8276094662233603991441753449431069),(176,801724854700613693),(179,72544330867513709645332678),(180,4685936918815461416992),(181,1032480380771010924905849700397),(186,287236245327364463160044789837),(192,4685909894469454659606),(201,37783285731457754636795936),(205,132503634845841),(207,8376892688969767052955846304800777),(213,38387859407310000103342167),(219,1026915284114505769),(223,1324083581899038726),(224,11745419304),(227,11208286248),(228,15503515688),(230,136905372803112),(232,22655226902111767235590881798879473669355505983519),(234,136347495243801),(238,132503030833192),(240,314474552969101674194794111049),(245,279807395833728110513388732462),(246,792724804889280552),(248,4685981958111478079561),(249,314473646016451016044577366048),(252,792723704102576168),(253,132506789404712),(255,12987070831177568083997),(257,1159778962943774404862602389654696777102917657),(261,132503030603816),(262,14020088509751603200059),(263,12483674284),(266,14020088513049668231213),(268,132503030849576),(269,37783433390982036237852701),(271,136902620020760),(272,1548465),(273,314474552710833743065242066968),(277,2292174755704676234238833057022001),(280,1035953266204942409),(281,851270499661053992),(287,2765583719557685010640451349657989040428089372),(290,2576175539736601690325922993635401),(294,16710631448),(295,38388006967746293205229647),(297,9187564043771103379480),(298,111225344864161882050142253),(302,139104932995112),(303,16577241214),(305,9798992004),(306,138546787590169),(307,38388006990271438637482044),(313,16643334169),(317,16710696984),(321,262472305979671133941301526556),(332,886403455877005073692398051398),(353,314474553190431071833931874336),(355,19948973304261589441044484),(367,6937198167393267421107041014636569),(371,1409183),(373,684615321202122776),(376,15100084288),(378,124830113842994546272297000),(380,10268893316),(390,548888),(393,5192920853160968421677524556570796),(402,314474553264204522484668956704),(409,1026932878649892996),(424,4686036011202879668265),(440,1139536064412590180),(446,15053020595190753755202),(453,980486898419931577271290789954),(463,1026935627428962436),(470,520010609877164609504432314570898726731812),(500,801732003204415590),(520,99135754586070623149301765),(527,4685981958111746572358),(528,124830741140387142250201175),(530,1540282755446259734),(533,12618009843414641926169),(537,2089132),(563,12618144951404268347417),(564,12987070831177568067609),(580,12618104421206980812825),(586,4686022481711024300057),(604,14020097521898996146268),(606,15436906723),(632,12618144960200965808201),(668,12618036865012607426579),(674,108504929688083999253274629),(679,1148465738030456855),(698,42041724014258893791073901641265717390),(712,136905304703000),(838,633901471333153050184327233708),(848,314474553079800153585719427120),(850,1787965337157812228),(853,1842008532686258180),(860,3350799),(872,3547421),(875,3547423),(877,3252519),(879,3350823),(888,3350833),(895,14942340130748496445506),(903,3547457),(915,3514697),(939,3514721),(948,3383655),(950,3449191),(951,3481959),(962,3481969),(984,84122774044736),(1022,7261830582517546880699940540317702),(1064,9298185900393027739715),(1066,38386973832971928358608918),(1069,9150490359409638965264),(1076,16710811712),(1080,1116976830361927800),(1197,1720444885033467998),(1200,3416421),(1202,3383639),(1203,9150485859658302169097),(1204,3416445),(1207,37783433323428041827393568),(1211,544759509646406076895413289100),(1212,12654610563498200170504),(1214,1720444885033213983),(1215,3383679),(1217,38388006981251043833643039),(1228,8053653528),(1241,2941271),(1242,10268246080),(1245,8456241182),(1270,1116980128896811128),(1275,1071984270166769830),(1279,4686035992509906411545),(1288,1860056471401324566),(1296,3449175),(1299,3449161),(1303,107602515179684354985713700),(1312,14093884491596093382687),(1324,85768416796697),(1335,137455464104083),(1347,13134590742770001485897),(1348,14093884496544566927454),(1349,2150128559605231334346751075393563),(1350,1843241),(1353,272378244514564324466885181462),(1356,963857191877664901),(1365,108203546837467422882717769),(1377,314474552120375782775898505247),(1381,8855401035659521876039),(1390,126036604642849102045700197),(1402,72846082630499809720066185),(1404,1080973868241920017),(1405,17181909224),(1430,1117018059497611305),(1437,1860056472676524126),(1444,14020097521898996146236),(1445,14020088509750529450013),(1451,9150666049822886010953),(1458,86441664311034065799340054),(1467,1153060608063275196),(1469,4686036011203685032030),(1481,16710811672),(1488,71637267518371770322288772),(1493,1067478469435760772),(1498,60450460408816211336028227),(1500,1720444885033271383),(1517,1720444884228038750),(1526,120960977502356),(1534,7261830582517546880698291272876038),(1535,1544804499565822039),(1540,12987016787982039588881),(1545,9150634525732254580777),(1563,31133566520765789206003734),(1565,4888650045273936086626141507813508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742937 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4443d88071114d 0x18a40fd878f053e 0x1cc45782f50392 0x22b445a87eb0116) (w 0x1423f8617000e 0x249423f8222800f 0x1d40954071800a 0x7ec14f88710266)) (q (w 0x1c449881c90c52 0x1c4a388010116 0x992003c03900b6 0x170c04140718006) (w 0x3f4017866900de 0xba039c0630166 0x17342e8806f0cba 0x1cc10c82490106))) (q (q (w 0x106c08b845100c6 0xba040c14501be 0x26e0e081c70166 0x6041e984570101) (w 0x57442280f910aa 0xe404d88b7030a 0x83c32280728103 0x10241ba841880e7)) (q (w 0x20c03780430152 0x114403180730432 0x10843a784a708ae 0x61408b847f0102) (w 0x22c0988145116e 0x253401c841b0136 0xe40038071128e 0x1404988ac8087)))) (q (q (q (w 0x29410c831280df 0x11a44078041016e 0x22bc03b81fb0e9e 0x192c01c847f00de) (w 0xac445a80050116 0x10c3258699000e 0x924346406f8cda 0x22c052864b00c6)) (q (w 0x2dc22880050432 0x22c01c841b0082 0x22dc303821b104a 0x1a640378925128e) (w 0x45c021864b0c6e 0xe423f866d000e 0x11241294007800a 0x9a021c591039a))) (q (q (w 0xbec200863d092a 0x22c09c80b70242 0x71c035808280c7 0x129c03180af0152) (w 0xf5404a820b0e9e 0x23dc27d8203018e 0x6140458445096e 0x249c49f88df1266)) (q (w 0x73400a847f1172 0x18e01c825d000a 0x1b5c35c803f02b1 0xf7411c874506fa) (w 0x2a4c21280eb15f2 0x80c0b48843186e 0xa7c27d82e701ea 0x51441188f31596))))) (q (q (q (q (w 0x22c31084450136 0x252403f84b7030a 0x24dc491892f116a 0x11fc30b806311ae) (w 0x1c20d8043002a 0x1fe201fc0050072 0x11fc021c7f70446 0x18e2248005002a)) (q (w 0xcec07a8bff0849 0x19b448e88eb01da 0x30ea035c0050082 0x99c00d81050ab6) (w 0x92404182fb008e 0xb2c16180ed0382 0x4c405b802b0432 0x10408b86170cda))) (q (q (w 0x1423f806b0c0e 0x73400a86210116 0x15a035c445030a 0x247440d88eb0676) (w 0x1db45fe406f800a 0x2a436e87b5006e 0x64c05786ff1772 0x13ec19d81f3096e)) (q (w 0x204440a881d103e 0x1bc303896f0436 0x614222806b0116 0x192c00a847f0c2e) (w 0x3da035c0630c6e 0x17c208842509e2 0x1e8438f874f1442 0x16345dc80950f6a)))) (q (q (q (w 0x229c27d833b03c2 0x22c44578607088a 0x18c03588ad1146 0x18dc00a803908fe) (w 0x53c12d405f800a 0x1bc40a487a1064a 0x163c57c837d012a 0x80c02581f30326)) (q (w 0x2b2c27a87ff03c2 0x13c57d844911e6 0x22d434d84b7088a 0x235c49b8923125e) (w 0x185c20d866d00be 0x1c00a803908fe 0x1401f86370c96 0x2fb4123800c800f))) (q (q (w 0x22404b400d84c2 0x19460987db001a 0x23d409e80b309b6 0x2112006c0050006) (w 0x24c417d80ef03a2 0xa422388f5001a 0x2cc0db8033005a 0x13c09e809d014a)) (q (w 0x22dc400808f0116 0x11fc0968003128e 0x360028039000e 0xa645b80031171) (w 0x1c01c800d055a 0x48c08e8976801b 0x4145f685f1025e 0x24019802d08ae)))))) (q (q (q (q (q (w 0x5840db82c30016 0x22c027809d014a 0x181c047821b104a 0x11fc15789251002) (w 0x2600286370072 0x244568351116d 0x3401c800708fe 0x260038273000a)) (q (w 0x91c0c885750b9d 0x3f4173819b0492 0x115c1e980cd017e 0x2543a784a70956) (w 0x1f4069804f0f7a 0x11243ff87f90d22 0x11fc0968445043e 0x2400a80070072))) (q (q (w 0x22e2005c007055a 0x2400588b501ba 0x11fc22480428017 0x2c00480150072) (w 0x3600382ad000a 0x3b417d8a99036d 0x10405e80a5016e 0x3c407808b0c42)) (q (w 0x2c00684490fd6 0xe430b841b0cda 0x1e0028009000e 0x2532004c2eb1001) (w 0x3244bc400b84ca 0x24941b88926801b 0x288407d400f800a 0x2c45ed81bf0f6a)))) (q (q (q (w 0x115c079822f005b 0x1d3c0af84a70dbe 0x514027847f1676 0x23d442d80ac8067) (w 0x3cc11e83e1048e 0x6443ed845707a6 0xb9c60484a70956 0xcc49882f50e9e)) (q (w 0x51446d893b104a 0x45c005800301a6 0x1a7423f861700b6 0x3c33680070b52) (w 0xe420d8029009e 0x19cc2ea83ac8017 0x1c14383897f12c2 0x274165819d0612))) (q (q (w 0x185c1868009027a 0x13c20d800f08fe 0xab40028257165a 0xe400380290016) (w 0x2ec30081aa8017 0x1423f89250fee 0xce23f8b7a801f 0x200410d8447047d)) (q (w 0x3c3038033116e 0xe423f86170836 0x3e0058637000e 0x249401fc2b11159) (w 0xb2c1334043800a 0x22c41280410056 0x157401988b70436 0x185c00780430c0e))))) (q (q (q (q (w 0x18dc003803908fe 0xabc456400f8016 0x99a021c005124a 0x22dc400808b02c2) (w 0x10c303855d0066 0x2492021c47f0c2e 0x752025c0050566 0x3c021804b0066)) (q (w 0x2e00580070072 0x247422281f111d5 0x1e2007c005002a 0xce31680150892) (w 0xf627b86170079 0xb436b823702b1 0x2f6c01386df0f76 0xb9c07a815f0162))) (q (q (w 0x51459d829f0e9e 0x205404586210136 0x7c403f844511de 0x11fc007803d061e) (w 0x5400e8038805b 0x3d442a8026803b 0x23b414f83e105ce 0x1114045809b028a)) (q (w 0x7401680150c42 0x106c01a807f14b2 0x2c01985a90cda 0x24200ec039000e) (w 0xcc00e8445055a 0x1c2d480390cda 0x8aa00ec00b002a 0x93c35088ef059e)))) (q (q (q (w 0x7c45da80f109ee 0x30a013c55d08fe 0xac0ce84ab0596 0x22c05e83e10462) (w 0x21c020802711da 0x61410d896f0182 0x181c2ae84450122 0x16a423f866d001e)) (q (w 0x140198637002a 0x2c0038039003a 0x2e0598012800f 0x22ac00380170071) (w 0x2e40764007800e 0x110c3fb400f8116 0x2da009c005000e 0x4a00bc08b05f6))) (q (q (w 0x2492009c005007e 0x1400380130882 0x9e0858800803b 0x4600384410021) (w 0x42016c443000d 0xbc4003403392fa 0x2bc08780a8806b 0xac02088248073)) (q (w 0x7a01ec2cb05b6 0x2a413180a5026a 0x1a00fc131005e 0x159c036403f887e) (w 0x12dc0b5814a8087 0x16e2468a108097 0x9a02fc5450ff9 0x49416340278886))))))) (q (q (q (q (q (q (w 0x1d1436b815502b2 0xcec16f8c370822 0x23d446d841b09f6 0x2bd44fb406381f2) (w 0x7ec0a0859b0ba2 0x16c38f80631262 0x8bc10c848d01f2 0x57407e8825108a)) (q (w 0x1a5423780d30136 0x2a34027841b003a 0x1c013803f0562 0x2a2c14140638022) (w 0x2d940808567066e 0x85436b8a210ca2 0x1eec3da84010f42 0x16c4c18ac300ba))) (q (q (w 0x123407c897d13fe 0x4430b8007093a 0x17600e86070c6e 0x1db420882990001) (w 0x2543da871f1442 0x7427d861712b6 0x1a92000c0110676 0x17e27d86db00be)) (q (w 0x1174232838b0001 0x2841b040018022 0x1b4451383090286 0x194c3d687a70e1e) (w 0x1ff44d9853880cb 0x19400086db00be 0x7b40fc80590fb6 0xcec09b81dd0192)))) (q (q (q (w 0x24c417380af09f6 0x7c3148037038e 0x5c4f68825001e 0x181c01e805d108a) (w 0x23d4031894d0c6e 0xac449d88db007e 0x743368131004e 0x1c54680110c2e)) (q (w 0x1c220804f0116 0x401687ea8003 0x41a98034803f 0xdc0548a2e804f) (w 0x354355802308ae 0xdf4168820d1696 0x10441af83610096 0x67c08d84f10a72))) (q (q (w 0x143c30384b70676 0x1e3c4bf896512c2 0x25a402187990e4e 0x7400881110f22) (w 0x18a401c800e8047 0x5c4078023115e 0x228c4588033105e 0x192c0458a8d0cda)) (q (w 0x229c088878f12fe 0x440008007004e 0xa400f88b7003a 0x1c22080010022) (w 0x5e01681508003 0x445a8001128e 0x1a000c0070882 0x114008401d8882))))) (q (q (q (q (w 0x18b400880290562 0x185c2a68670803f 0x8e008801f0c6e 0x22c0158041101d) (w 0xa609e87ea804f 0xb2c011814d004d 0x1e3c4b4897f1692 0x1424428862f0f22)) (q (w 0x4430b80010026 0x5c00f86010c96 0x9540654013800a 0x4a4093823703d6) (w 0x1b5c3c2815502b2 0x2c43dd87b70682 0x3142c18a41083e 0x236c49d80011262))) (q (q (w 0x1fc412804f124a 0x2407c88b7091a 0x51c0ae8845005a 0x440098007093a) (w 0x2345d04017800a 0x17d42fc8b770cc6 0x154023816703da 0x3c09880010b52)) (q (w 0x18a4124803f0cda 0x11bc0a280f3047a 0x1404d808b000e 0x28bc31a8494803f) (w 0x845d5819d0cc6 0x7c054801b0832 0x1c237802d0cda 0x1d7c01f808b0262)))) (q (q (q (w 0x1400880f900b6 0x56c1f280a2803f 0x1f6c4b3811904b2 0x1fc412804f0002) (w 0x1b0c35d870511ea 0x3e445b803f00b6 0x574422802d0012 0x4c003849d028e)) (q (w 0xc400540218022 0x12cc05680a7047a 0x16a4023804d0962 0x514003846f0002) (w 0x143368629001e 0xea425980aa8017 0x1064123839f0666 0x2a400d80b30442))) (q (q (w 0x7c010800b005e 0x5c01f88f516ae 0x19b4098815d108a 0x249404580010b52) (w 0x51c237802d0012 0x440098007093a 0x260038a8d000a 0xb2c3d98add0131)) (q (w 0x181c31b80f11512 0x249400080090aba 0x2d22005c0050026 0x1edc1be82830276) (w 0x5d424389690efe 0x2c3b587690ede 0x93c25b8aab048a 0x185c003849d0b06)))))) (q (q (q (q (q (w 0x18dc46d893b0022 0x2494004855d0c0e 0x4c00085a916ae 0x2a1c141400b800a) (w 0x119c244813f066e 0x28845a484b90202 0x1ed436b896112d2 0x25f424687bb0f66)) (q (w 0x27b408388451002 0x24c4314800f01ea 0x4c401f88f50016 0x185c003849d0cda) (w 0x236c49d808b0022 0x40048013124a 0x740038a8d000a 0x98c05a8a6e8003))) (q (q (w 0xbe412f811e800f 0x4c403d8051013a 0x1a004c0010116 0x22003c6270152) (w 0x8cc04c40098562 0xa7c0238433026e 0x4c405b8007038e 0x1e17e86270116)) (q (w 0x136c25e8009129e 0x39a005c0050002 0x4617c80750466 0x6413180470465) (w 0x2a64009c08b00d2 0xbfc09b80110092 0x24c40e483e90866 0x2c0458009129e)))) (q (q (q (w 0x4c400940098002 0x18840458061001e 0x12f400380010012 0x22ec0028009002a) (w 0x4dc00940098002 0x189c0e4829f0866 0x1a005c08b0262 0x14004800b097a)) (q (w 0x26d4004c2af000f 0x1ec400400b9332 0x1a005c27b0016 0xacc005400f8566) (w 0xab40054011800e 0x111445b4013800e 0x229a008c0110026 0x1c008800b055a))) (q (q (w 0x22c17e80b68017 0x404e80248023 0x403088bb000e 0x274071813c8027) (w 0x15c17f80d8802f 0x4430c833b0fc2 0x3fc3fc812d1726 0x5c3fa8801002a)) (q (w 0x26009800b0012 0x2600482ad000d 0x27a00bc0ff01d1 0x6609c802905fa) (w 0x120400c81ff101d 0x4b43cc87571376 0xec45480030222 0x22b4009862d00a6))))) (q (q (q (q (w 0x14000800b0012 0x6412688b68033 0x10dc45b40198012 0x10aa00ec4510037) (w 0x54c19d80af001a 0x19c045882f115e 0x22ac2a78007002a 0x22a400e801105fe)) (q (w 0x45c00780170036 0xd4c00980090032 0x2445a400d8016 0x445d400d801a) (w 0x1c546800c8003 0x140400a891c801b 0x140038b2d0a1a 0x1c5468008801f))) (q (q (w 0x33c0ce809c8013 0x3c01482cb0fd6 0x1400488ad001a 0x180c007862f0f22) (w 0x22a4001812d0c26 0x3445b800100a6 0xacc0028009115a 0x600488b7000e)) (q (w 0xe000800910d1 0x212002c4490001 0x143f5800b06a6 0xc00685a91156) (w 0x2001c0090002 0x30882 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h81 h91 h95 h96 h106 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3937,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),(R u57 Z2947 57)⟩,⟨⟨Z191,Z4031,Z191,Z191⟩,Z1288,Z2389,(R u95 Z3257 95)⟩,⟨⟨(R Z533 u27 27),Z4127,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u95 Z1599 95),Z2654,Z3598⟩,⟨Z794,(R u101 Z1890 101),Z2806,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z2188,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z369,Z4049,Z369,Z369⟩,(R u28 Z1405 28),Z2439,Z3318⟩,⟨⟨(R u108 Z606 108),Z4143,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1728,Z2676,Z3653⟩,⟨Z903,(R u101 Z1934 101),Z2849,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u108 (R u106 Z2261 106) 108),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1478 85),Z2560,Z3427⟩,⟨⟨Z688,Z4159,Z688,Z688⟩,Z1782,Z2694,Z3721⟩,⟨(R u91 Z967 91),(R u37 Z1974 37),Z2894,Z3897⟩⟩,⟨⟨⟨Z157,Z4006,Z157,Z157⟩,Z1218,Z2344,Z3204⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,Z1521,Z2616,Z3510⟩,⟨(R u95 Z770 95),(R Z1843 u44 44),Z2766,Z3776⟩,⟨Z1016,Z2028,(R u57 Z2923 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u121 (R u106 Z2100 106) 121),(R u57 Z2953 57)⟩,⟨⟨Z287,Z4036,Z287,Z287⟩,Z1313,Z2395,Z3293⟩,⟨⟨(R u91 Z548 91),Z4131,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1630 u31 31) u64 64),Z2658,Z3616⟩,⟨Z804,(R u101 Z1895 101),Z2814,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3961,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R Z2194 u44 44),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z402,(R Z4069 u96 96),Z402,Z402⟩,(R u28 Z1409 28),(R Z2459 u64 64),Z3325⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,(R u106 Z1752 106),Z2680,Z3661⟩,⟨Z923,(R u101 Z1938 101),Z2859,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 (R u85 Z1170 85) 95),(R u108 (R u106 Z2265 106) 108),Z3155⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R u95 (R u85 Z1488 85) 95),Z2567,Z3441⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,Z1810,Z2700,Z3743⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),Z2906,(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z172,Z4015,Z172,Z172⟩,Z1227,(R Z2354 u42 42),(R Z3209 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4105,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1543,Z2636,Z3524⟩,⟨Z781,Z1848,Z2771,Z3784⟩,⟨Z1028,Z2033,(R u57 Z2928 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u106 Z2150 106),(R u57 Z3001 57)⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,(R (R Z1337 u92 92) u122 122),Z2420,Z3301⟩,⟨⟨(R u91 Z557 91),Z4135,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2662,Z3620⟩,⟨(R Z826 u96 96),(R u101 (R Z1904 u69 69) 101),Z2829,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2222,(R u108 Z3095 108)⟩,⟨⟨Z406,(R Z4073 u96 96),Z406,Z406⟩,(R u28 Z1413 28),(R u108 Z2478 108),Z3333⟩,⟨⟨Z647,Z4151,Z647,Z647⟩,(R u106 Z1758 106),Z2685,Z3668⟩,⟨Z928,(R u37 Z1959 37),Z2875,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u108 Z2274 108),(R Z3180 u64 64)⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,Z1510,(R Z2588 u122 122),Z3458⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,Z1815,(R u37 (R u21 Z2720 21) 37),Z3759⟩,⟨(R Z985 u81 81),Z2009,Z2910,Z3909⟩⟩,⟨⟨⟨Z178,Z4021,Z178,Z178⟩,Z1235,(R u106 Z2372 106),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4109,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1547 u96 96),Z2645,Z3551⟩,⟨Z786,Z1854,Z2791,Z3791⟩,⟨Z1038,Z2047,(R u121 Z2937 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R (R u106 Z2168 106) u122 122),(R u57 Z3013 57)⟩,⟨⟨(R Z352 u69 69),Z4045,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u95 (R u91 Z1378 91) 95),Z2431,(R Z3313 u96 96)⟩,⟨⟨(R Z587 u44 44),Z4139,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u101 (R u65 Z1703 65) 101),Z2666,Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),Z2838,Z3863⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3972,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R u108 (R u106 Z2253 106) 108),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z421 1),(R Z4077 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1447,Z2511,Z3390⟩,⟨⟨Z671,Z4155,Z671,Z671⟩,Z1771,Z2690,Z3690⟩,⟨(R Z933 u81 81),(R u37 Z1969 37),(R Z2885 u64 64),Z3885⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,Z1202,Z2332,Z3188⟩,⟨⟨(R u106 Z489 106),Z4096,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1515,(R Z2593 u122 122),Z3500⟩,⟨(R Z749 u31 31),Z1831,(R u101 (R u85 Z2746 85) 101),Z3763⟩,⟨(R u28 Z1003 28),Z2019,(R u57 Z2917 57),Z3914⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,(R u121 Z1271 121),Z2383,(R u95 Z3241 95)⟩,⟨⟨Z519,Z4113,Z519,Z519⟩,(R u95 Z1595 95),Z2649,Z3570⟩,⟨Z790,(R u108 Z1864 108),Z2797,Z3820⟩,⟨(R u21 Z1045 21),Z2057,(R u121 Z2942 121),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3938,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1060 85),(R u57 Z2080 57),(R u57 Z2948 57)⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,(R u28 Z1290 28),Z2390,Z3258⟩,⟨⟨(R u91 Z541 91),Z4128,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u95 Z1603 95) u96 96),Z2655,Z3613⟩,⟨Z795,(R u101 Z1891 101),Z2811,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3957,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R Z2191 u44 44),(R u121 Z3036 121)⟩,⟨⟨Z379,(R Z4065 u96 96),Z379,Z379⟩,(R u28 Z1406 28),Z2444,Z3319⟩,⟨⟨(R Z612 u92 92),Z4144,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1734 u42 42),Z2677,Z3654⟩,⟨Z920,(R u101 Z1935 101),Z2855,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 (R u85 Z1166 85) 95),(R u108 (R u106 Z2262 106) 108),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1481 85),Z2562,Z3432⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,Z1785,Z2696,Z3722⟩,⟨Z968,Z1983,Z2900,Z3898⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1220,Z2345,(R Z3205 u122 122)⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,Z1532,Z2618,Z3517⟩,⟨Z777,(R Z1844 u44 44),Z2767,Z3778⟩,⟨Z1022,Z2029,(R u57 Z2924 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨⟨Z288,Z4037,Z288,Z288⟩,Z1319,Z2399,Z3295⟩,⟨⟨(R u91 Z550 91),Z4132,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1659,Z2659,Z3617⟩,⟨Z805,(R u101 Z1896 101),Z2815,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R Z2195 u44 44),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z403,(R Z4070 u96 96),Z403,Z403⟩,(R u28 Z1410 28),(R (R Z2460 u44 44) u64 64),Z3327⟩,⟨⟨Z630,Z4148,Z630,Z630⟩,(R u106 Z1753 106),Z2682,Z3663⟩,⟨Z924,(R u101 Z1939 101),Z2865,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u108 Z2267 108),Z3158⟩,⟨⟨Z465,Z4088,Z465,Z465⟩,Z1500,Z2580,Z3446⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,Z1811,(R u37 (R u21 Z2710 21) 37),Z3746⟩,⟨Z972,(R u101 Z1996 101),Z2907,Z3905⟩⟩,⟨⟨⟨Z173,Z4017,Z173,Z173⟩,(R Z1229 u96 96),(R u106 Z2361 106),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4106,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1544,Z2641,Z3525⟩,⟨Z783,(R u108 Z1849 108),Z2776,Z3786⟩,⟨Z1034,Z2034,(R u57 Z2929 57),(R Z3925 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u106 Z2152 106),(R u57 Z3002 57)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,(R (R Z1338 u92 92) u122 122),Z2425,Z3302⟩,⟨⟨(R u91 Z558 91),Z4136,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u37 (R u1 Z1678 1) 37),Z2663,Z3632⟩,⟨(R Z827 u96 96),(R u37 Z1906 37),Z2830,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),(R u108 (R u106 Z2250 106) 108),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4074 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1414 28),(R u108 Z2480 108),Z3339⟩,⟨⟨Z648,Z4152,Z648,Z648⟩,Z1761,Z2686,Z3670⟩,⟨Z929,(R u37 Z1960 37),(R Z2880 u64 64),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,(R u37 Z2284 37),(R Z3181 u64 64)⟩,⟨⟨(R Z481 u42 42),Z4093,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1512,(R Z2589 u122 122),Z3460⟩,⟨Z731,Z1818,(R u101 (R u85 Z2736 85) 101),Z3760⟩,⟨Z989,Z2011,Z2911,Z3910⟩⟩,⟨⟨⟨Z179,Z4022,Z179,Z179⟩,(R u57 Z1242 57),(R u106 Z2374 106),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4110,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1550 u96 96),Z2646,Z3563⟩,⟨Z787,(R u108 Z1858 108),Z2792,Z3810⟩,⟨(R Z1039 u92 92),Z2049,(R u121 Z2938 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),Z2170,(R u121 Z3026 121)⟩,⟨⟨Z359,Z4046,Z359,Z359⟩,(R u95 (R u91 Z1379 91) 95),Z2433,(R Z3314 u96 96)⟩,⟨⟨(R u108 Z595 108),Z4140,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u101 (R u65 Z1704 65) 101),Z2667,Z3642⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),Z2839,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3973,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),(R u108 Z2255 108),(R u57 Z3112 57)⟩,⟨⟨Z429,(R Z4078 u96 96),Z429,Z429⟩,(R u21 Z1452 21),(R u121 Z2516 121),Z3392⟩,⟨⟨Z678,Z4156,Z678,Z678⟩,Z1773,Z2691,Z3716⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),Z2887,Z3886⟩⟩,⟨⟨⟨Z150,Z4001,Z150,Z150⟩,Z1205,Z2333,Z3193⟩,⟨⟨Z491,Z4097,Z491,Z491⟩,Z1516,Z2594,Z3501⟩,⟨(R u95 Z756 95),(R Z1839 u44 44),Z2753,Z3764⟩,⟨(R u28 Z1006 28),Z2020,(R u57 Z2919 57),Z3915⟩⟩,⟨⟨⟨Z186,Z4027,Z186,Z186⟩,(R u121 (R u91 Z1274 91) 121),Z2385,(R u95 Z3246 95)⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,(R u95 (R u91 Z1596 91) 95),Z2650,Z3586⟩,⟨Z791,Z1867,Z2802,Z3823⟩,⟨(R u21 Z1049 21),Z2058,(R u121 Z2943 121),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1062 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z2950 57)⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,Z1293,Z2392,Z3291⟩,⟨⟨(R u91 Z544 91),Z4129,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u28 Z1617 28),Z2656,Z3614⟩,⟨Z796,(R u101 Z1892 101),Z2812,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3958,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R Z2192 u44 44),(R u121 Z3037 121)⟩,⟨⟨Z400,(R Z4066 u96 96),Z400,Z400⟩,(R u28 Z1407 28),(R (R Z2456 u44 44) u64 64),Z3321⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,(R Z1737 u42 42),Z2678,Z3656⟩,⟨Z921,(R u101 Z1936 101),Z2856,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u108 (R u106 Z2263 106) 108),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1482 85),Z2563,Z3436⟩,⟨⟨Z699,Z4161,Z699,Z699⟩,Z1787,Z2697,Z3724⟩,⟨Z969,(R u101 Z1985 101),Z2901,Z3900⟩⟩,⟨⟨⟨Z160,Z4011,Z160,Z160⟩,Z1221,Z2349,(R Z3206 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4102,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1533,Z2623,Z3519⟩,⟨Z778,Z1845,Z2768,Z3780⟩,⟨Z1025,Z2030,(R u57 Z2925 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u108 (R u106 Z2145 106) 108),Z2999⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1331,Z2401,Z3296⟩,⟨⟨(R u91 Z554 91),Z4133,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2660,Z3618⟩,⟨Z808,(R u101 Z1898 101),Z2823,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u108 Z2200 108),Z3052⟩,⟨⟨Z404,(R Z4071 u96 96),Z404,Z404⟩,(R u28 Z1411 28),(R (R Z2461 u44 44) u64 64),Z3328⟩,⟨⟨(R Z643 u5 5),Z4149,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1754,Z2683,Z3665⟩,⟨Z925,(R u101 Z1941 101),Z2866,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,(R u108 Z2268 108),Z3167⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,Z1503,Z2583,Z3449⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,Z1812,(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨(R u91 Z980 91),(R u101 Z1997 101),Z2908,Z3906⟩⟩,⟨⟨⟨Z175,(R Z4019 u96 96),Z175,Z175⟩,(R Z1230 u96 96),(R u106 Z2362 106),Z3211⟩,⟨⟨Z502,Z4107,Z502,Z502⟩,Z1545,Z2642,Z3546⟩,⟨Z784,(R u108 Z1852 108),Z2777,Z3787⟩,⟨(R Z1036 u92 92),Z2043,(R u121 Z2935 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3949,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1078 21),(R u108 (R u106 Z2156 106) 108),(R u57 Z3010 57)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R Z1339 u122 122),Z2428,Z3304⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,(R u101 (R u65 Z1692 65) 101),Z2664,Z3635⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z2832,Z3861⟩⟩,⟨⟨⟨Z87,Z3969,Z87,Z87⟩,(R u21 Z1133 21),(R u108 (R u106 Z2251 106) 108),Z3105⟩,⟨⟨(R u1 Z411 1),(R Z4075 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R Z1415 u27 27) 28),Z2488,Z3341⟩,⟨⟨Z656,Z4153,Z656,Z656⟩,Z1765,Z2688,Z3680⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u37 Z2285 37),(R Z3182 u64 64)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,Z1513,(R Z2591 u122 122),Z3463⟩,⟨(R Z747 u31 31),Z1819,(R u101 (R u85 Z2742 85) 101),Z3761⟩,⟨(R u28 Z994 28),Z2016,(R u57 Z2915 57),Z3911⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,(R u121 (R u91 Z1265 91) 121),Z2379,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R u95 (R u91 Z1591 91) 95),Z2647,Z3564⟩,⟨Z788,(R u108 Z1859 108),Z2793,Z3811⟩,⟨(R Z1040 u92 92),Z2053,(R u121 Z2939 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),Z2181,(R u121 Z3027 121)⟩,⟨⟨Z363,Z4047,Z363,Z363⟩,(R u95 (R u91 Z1384 91) 95),Z2435,(R Z3315 u96 96)⟩,⟨⟨(R u108 Z598 108),Z4141,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1712,Z2674,Z3649⟩,⟨Z883,(R u37 Z1913 37),Z2840,Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u95 (R u85 Z1157 85) 95),(R u108 Z2259 108),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1470 u31 31),(R Z2537 u81 81),Z3408⟩,⟨⟨Z681,Z4157,Z681,Z681⟩,Z1774,Z2692,Z3718⟩,⟨Z936,(R u37 Z1971 37),Z2888,Z3895⟩⟩,⟨⟨⟨Z151,Z4003,Z151,Z151⟩,Z1214,Z2339,Z3199⟩,⟨⟨(R u106 Z492 106),Z4098,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1519,Z2601,Z3505⟩,⟨(R u95 Z762 95),(R Z1840 u44 44),Z2764,Z3773⟩,⟨(R u28 Z1009 28),Z2022,(R u57 Z2921 57),Z3916⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,(R u121 (R u91 Z1277 91) 121),Z2387,(R u95 Z3252 95)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,(R u95 (R u91 Z1597 91) 95),Z2652,Z3587⟩,⟨Z792,(R u37 (R Z1888 u5 5) 37),Z2803,Z3824⟩,⟨(R u21 Z1050 21),Z2059,(R u121 Z2944 121),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z2951 57)⟩,⟨⟨Z285,(R Z4035 u96 96),Z285,Z285⟩,(R u28 Z1302 28),Z2394,Z3292⟩,⟨⟨(R u91 Z546 91),Z4130,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1620,Z2657,Z3615⟩,⟨Z797,(R u101 Z1894 101),Z2813,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R Z2193 u44 44),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z401,(R Z4067 u96 96),Z401,Z401⟩,(R u28 Z1408 28),(R (R Z2458 u44 44) u64 64),Z3322⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,Z1750,Z2679,Z3658⟩,⟨Z922,(R u101 Z1937 101),Z2858,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u95 (R u85 Z1169 85) 95),(R u108 (R u106 Z2264 106) 108),(R u121 Z3144 121)⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R u95 (R u85 Z1487 85) 95),Z2565,Z3439⟩,⟨⟨Z707,Z4162,Z707,Z707⟩,Z1801,Z2699,Z3742⟩,⟨(R u91 Z970 91),(R u101 Z1986 101),Z2903,Z3901⟩⟩,⟨⟨⟨Z161,Z4013,Z161,Z161⟩,Z1224,(R Z2351 u42 42),(R Z3207 u122 122)⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,Z1536,Z2630,Z3521⟩,⟨Z780,(R u108 Z1846 108),Z2770,Z3782⟩,⟨Z1027,Z2031,(R u57 Z2926 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3946 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 (R u106 Z2147 106) 108),(R u57 Z3000 57)⟩,⟨⟨(R Z323 u5 5),Z4040,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1336 u92 92) u122 122),Z2414,Z3298⟩,⟨⟨(R u91 Z555 91),Z4134,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2661,Z3619⟩,⟨Z814,(R u101 Z1901 101),Z2824,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3966 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u108 Z2205 108),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z405,(R Z4072 u96 96),Z405,Z405⟩,(R u28 Z1412 28),(R u108 Z2462 108),Z3331⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,(R u106 Z1755 106),Z2684,Z3666⟩,⟨Z927,Z1958,Z2869,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3987 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,(R u108 Z2269 108),(R Z3179 u64 64)⟩,⟨⟨Z471,Z4090,Z471,Z471⟩,Z1504,Z2586,Z3452⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,Z1813,(R u37 (R u21 Z2719 21) 37),Z3758⟩,⟨(R u91 Z982 91),(R u101 Z2000 101),Z2909,Z3908⟩⟩,⟨⟨⟨Z177,Z4020,Z177,Z177⟩,(R Z1232 u96 96),(R u106 Z2367 106),(R Z3232 u64 64)⟩,⟨⟨(R u106 Z503 106),Z4108,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1546,Z2644,Z3547⟩,⟨Z785,(R u108 Z1853 108),Z2790,Z3789⟩,⟨(R Z1037 u92 92),Z2045,(R u121 Z2936 121),Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,(R u21 Z1080 21),(R u108 (R u106 Z2158 106) 108),(R u57 Z3011 57)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,(R (R Z1340 u92 92) u122 122),Z2430,Z3307⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,(R u101 (R u65 Z1698 65) 101),Z2665,Z3639⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z2837,Z3862⟩⟩,⟨⟨⟨Z88,Z3971,Z88,Z88⟩,(R u21 Z1141 21),(R u108 (R u106 Z2252 106) 108),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z420 1),(R Z4076 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 (R Z1418 u27 27) 28),(R u57 Z2490 57),Z3388⟩,⟨⟨(R Z670 u69 69),Z4154,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1770,Z2689,Z3689⟩,⟨(R Z932 u81 81),(R u37 Z1962 37),(R Z2884 u64 64),Z3884⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,Z1200,Z2329,(R Z3184 u64 64)⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,Z1514,(R Z2592 u122 122),Z3467⟩,⟨(R Z748 u31 31),Z1824,(R u101 (R u85 Z2745 85) 101),Z3762⟩,⟨(R u28 Z997 28),Z2017,(R u57 Z2916 57),Z3913⟩⟩,⟨⟨⟨Z183,Z4025,Z183,Z183⟩,(R u121 Z1268 121),Z2382,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z516,Z4112,Z516,Z516⟩,(R u95 (R u91 Z1592 91) 95),Z2648,Z3569⟩,⟨Z789,(R u108 Z1862 108),Z2794,Z3816⟩,⟨(R Z1041 u92 92),Z2056,(R u121 Z2941 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z2183,(R u121 Z3028 121)⟩,⟨⟨Z365,Z4048,Z365,Z365⟩,(R (R u91 Z1391 91) u92 92),Z2437,Z3317⟩,⟨⟨(R u108 Z600 108),Z4142,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1724,Z2675,Z3652⟩,⟨Z901,(R u101 Z1932 101),Z2842,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1158 85),(R u108 (R u106 Z2260 106) 108),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 (R u85 Z1475 85) 95),Z2541,Z3412⟩,⟨⟨Z687,Z4158,Z687,Z687⟩,Z1775,Z2693,Z3719⟩,⟨(R Z957 u27 27),(R u37 Z1972 37),Z2889,Z3896⟩⟩,⟨⟨⟨Z156,Z4005,Z156,Z156⟩,Z1215,Z2343,Z3200⟩,⟨⟨(R u106 Z495 106),Z4099,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1520,Z2615,Z3506⟩,⟨(R u95 Z769 95),(R Z1842 u44 44),Z2765,Z3775⟩,⟨Z1012,Z2025,(R u57 Z2922 57),Z3917⟩⟩,⟨⟨⟨Z189,Z4030,Z189,Z189⟩,(R u121 Z1280 121),Z2388,(R u95 Z3253 95)⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,(R u95 (R u91 Z1598 91) 95),Z2653,Z3591⟩,⟨Z793,(R u101 Z1889 101),Z2804,Z3826⟩,⟨(R u21 Z1053 21),Z2064,(R (R u121 Z2945 121) u122 122),Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
