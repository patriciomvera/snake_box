import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136901614297257) (lf 132506789388457) (lf 92369580261406)) (node (lf 3557007381) (lf 15369543813) (lf 811091) (lf 15033172035)) (node (lf 29140078370853) (lf 132506252353741) (lf 8523849825) (lf 29140078370853)) (node (lf 15906218149) (lf 140202833862875) (lf 3490135) (lf 15906218149))) (node (node (lf 13221601413) (lf 139100906021045) (lf 2056427) (lf 12214255651)) (node (lf 47832447049751) (lf 13490495625) (lf 8121131061) (lf 15302459492)) (node (lf 1026919682631049348) (lf 1810581) (lf 3326211) (lf 1026919682631049348)) (node (lf 97318524493969) (lf 15504023779) (lf 3178861) (lf 97318524493969))) (node (node (lf 1140924423) (lf 2089143) (lf 62129856897071) (lf 117659019165736)) (node (lf 33537319477275) (lf 7315497029) (lf 16712130775) (lf 126458870415456)) (node (lf 1035927981531652230) (lf 2040033) (lf 3375401) (lf 1035927981531652230)) (node (lf 3959873587) (lf 57731273252903) (lf 3219847) (lf 3959873587))) (node (node (lf 113809185431687) (lf 1515681) (lf 7583965233) (lf 138550545711156)) (node (lf 2214830097) (lf 16040730831) (lf 16846119099) (lf 139653412798566)) (node (lf 8560118009301034107016) (lf 16980386013) (lf 3473719) (lf 8560118009301034107016)) (node (lf 846777897163571348) (lf 66527500754985) (lf 138548129792016) (lf 846777897163571348)))) (node (node (node (lf 1204359) (lf 16711622825) (lf 136905372803273) (lf 13423067166)) (node (lf 12147925139) (lf 56630687883271) (lf 2056439) (lf 15436636262)) (node (lf 55528088969221) (lf 132505178546321) (lf 8389599345) (lf 55528088969221)) (node (lf 3288719399) (lf 140202699612375) (lf 3375457) (lf 3288719399))) (node (node (lf 1105927) (lf 16980091061) (lf 68726792429613) (lf 15033172003)) (node (lf 963870386419851410) (lf 745551) (lf 8523817079) (lf 16107765872)) (node (lf 56628540153895) (lf 1761367) (lf 3383707) (lf 56628540153895)) (node (lf 11879686313) (lf 107598678076773038304280612) (lf 3482023) (lf 11879686313))) (node (node (lf 2751602697) (lf 12550856863) (lf 110621361578709332567638062) (lf 131952670539816)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 17114783927) (lf 136354475212896)) (node (lf 10920940888539839889416) (lf 14967087323) (lf 3522857) (lf 10920940888539839889416)) (node (lf 12148170899) (lf 9076870068535266394310) (lf 3539327) (lf 12148170899))) (node (node (lf 9346855575561) (lf 581699) (lf 1085498367919587504) (lf 117659958689846)) (node (lf 10805829789) (lf 16040714383) (lf 114852565098911132447113276) (lf 16913358972)) (node (lf 1925293) (lf 14832738461) (lf 3293509) (lf 1925293)) (node (lf 1499191) (lf 66528037642281) (lf 92369446043676) (lf 1499191)))) (node (node (node (lf 1409359877) (lf 33539064504349) (lf 8855486620552901755048) (lf 126454441230366)) (node (lf 3691175955) (lf 127008023060679) (lf 2056419) (lf 16643981379)) (node (lf 99517145063557) (lf 5839151123) (lf 1729451534465302640) (lf 99517145063557)) (node (lf 1450159) (lf 9371954918371161194654) (lf 3539297) (lf 1450159))) (node (node (lf 4764917767) (lf 139100905971885) (lf 132507057823917) (lf 16107044899)) (node (lf 153933775552520) (lf 1925325) (lf 8523800679) (lf 123159664394326)) (node (lf 100617059377319) (lf 12618104419007622332438) (lf 3408153) (lf 100617059377319)) (node (lf 132503030833297) (lf 128108474179749) (lf 3375481) (lf 132503030833297))) (node (node (lf 110512261111943) (lf 17114259631) (lf 140203907735759) (lf 13087703092)) (node (lf 10551960966121102983190) (lf 15906480269) (lf 1693419988264583272) (lf 15772450916)) (node (lf 128104984289445) (lf 9224371956933029675162) (lf 3375413) (lf 128104984289445)) (node (lf 33538661720085) (lf 9076870068535266164902) (lf 86871082516496) (lf 33538661720085))) (node (node (lf 7674638256168252850312) (lf 1859779) (lf 974965) (lf 15772074038)) (node (lf 15100813469) (lf 53331750395921) (lf 139104999932092) (lf 138554572243056)) (node (lf 128655344124076) (lf 53332690001999) (lf 3244363) (lf 128655344124076)) (node (lf 11437512780695877238806) (lf 128108608659625) (lf 13423050780) (lf 11437512780695877238806)))) (node (node (node (lf 10000343173) (lf 68723570810909) (lf 909419) (lf 138549069316126)) (node (lf 3691175943) (lf 14027399367) (lf 1859763) (lf 17046683715)) (node (lf 125905692565637) (lf 1728659) (lf 3195139) (lf 125905692565637)) (node (lf 1958063) (lf 12986944728738600452128) (lf 3539301) (lf 1958063))) (node (node (lf 13355901063) (lf 1532063) (lf 139104127590573) (lf 98967321215016)) (node (lf 32437673631771) (lf 1794243) (lf 7986798647) (lf 136353804124246)) (node (lf 127004935774343) (lf 1761481) (lf 3408159) (lf 127004935774343)) (node (lf 1466419) (lf 1044961022799544484) (lf 3473785) (lf 1466419))) (node (node (lf 1171471) (lf 1548473) (lf 8855513644349823500462) (lf 125356405981236)) (node (lf 53328528793629) (lf 7449731143) (lf 17114833147) (lf 139653278580836)) (node (lf 8560118009301034123428) (lf 15101305051) (lf 3522869) (lf 8560118009301034123428)) (node (lf 11363716796102272647188) (lf 66527500755045) (lf 13422952464) (lf 11363716796102272647188))) (node (node (lf 1946329107) (lf 15369576645) (lf 974931) (lf 139650191573046)) (node (lf 319523) (lf 114912858284177) (lf 14093884496544902529118) (lf 139654889193596)) (node (lf 12685025453) (lf 69825364451415) (lf 3178833) (lf 12685025453)) (node (lf 12416639157) (lf 136904835915945) (lf 131951865233436) (lf 12416639157))))) (node (node (node (node (lf 1106053) (lf 12416622761) (lf 136904835899593) (lf 98966650126366)) (node (lf 3556941829) (lf 8412634141899923931268) (lf 811059) (lf 15033983072)) (node (lf 55528357437477) (lf 132505178579089) (lf 8523817073) (lf 55528357437477)) (node (lf 15906349229) (lf 140202833862871) (lf 3539287) (lf 15906349229))) (node (node (lf 11074183301) (lf 139100906021021) (lf 1941613) (lf 1597475)) (node (lf 47832446984199) (lf 8560226109437932765320) (lf 8389566565) (lf 15436677222)) (node (lf 1368103) (lf 1613973) (lf 3350935) (lf 1368103)) (node (lf 132503030849705) (lf 1053968771944571074) (lf 3342701) (lf 132503030849705))) (node (node (lf 2751537159) (lf 1433759) (lf 69826438291535) (lf 123156577386536)) (node (lf 33537051025429) (lf 100344827939109294114897932) (lf 16712130743) (lf 15033262176)) (node (lf 1384489) (lf 2040009) (lf 3408169) (lf 1384489)) (node (lf 3691405331) (lf 108203214782563847118798886) (lf 3391869) (lf 3691405331))) (node (node (lf 96217938927759) (lf 12685090993) (lf 132507057856721) (lf 139650057355316)) (node (lf 6509830173) (lf 14027448463) (lf 2072701) (lf 16108052592)) (node (lf 10994736881380318609442) (lf 139103322218701) (lf 3506487) (lf 10994736881380318609442)) (node (lf 828761849185206420) (lf 66528037642341) (lf 139647641436176) (lf 828761849185206420)))) (node (node (node (lf 1597575) (lf 1116994424628740264) (lf 136905372803241) (lf 117658348077086)) (node (lf 10537312389) (lf 12027736546106338197510) (lf 2023651) (lf 1925187)) (node (lf 88255274378863047984037892) (lf 132506252353681) (lf 8389599329) (lf 88255274378863047984037892)) (node (lf 7449485359) (lf 140202699612319) (lf 3408225) (lf 7449485359))) (node (node (lf 4764803079) (lf 12684992669) (lf 110016824881924623630434348) (lf 15301640227)) (node (lf 963870386419851398) (lf 12175328519692063703106) (lf 8121147495) (lf 16644636792)) (node (lf 56627600613383) (lf 52232641372183) (lf 3178761) (lf 56627600613383)) (node (lf 132503030833321) (lf 107598678058756990325784612) (lf 3391859) (lf 132503030833321))) (node (node (lf 9740061023700435124228) (lf 17114292407) (lf 140203907735783) (lf 136350717116456)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 16577781943) (lf 138553498501216)) (node (lf 10920940892388331929608) (lf 16846135515) (lf 3195179) (lf 10920940892388331929608)) (node (lf 12550856883) (lf 9076870068535266394278) (lf 3178881) (lf 12550856883))) (node (node (lf 6493974569610265067656) (lf 1614019) (lf 1085498367919390896) (lf 123157516910646)) (node (lf 10805829777) (lf 8781650092566125265038) (lf 139105067180253) (lf 17046683755)) (node (lf 1532079) (lf 16980353181) (lf 3342661) (lf 1532079)) (node (lf 1396146124410372118) (lf 132506789404901) (lf 98966515908636) (lf 1396146124410372118)))) (node (node (node (lf 4630585349) (lf 68723570860085) (lf 9150634525732254580904) (lf 15771877406)) (node (lf 5838659603) (lf 127007083520135) (lf 2056403) (lf 16644595832)) (node (lf 125906229469349) (lf 6107586579) (lf 1729451534465237088) (lf 125906229469349)) (node (lf 1433767) (lf 9371954918370892693662) (lf 3375461) (lf 1433767))) (node (node (lf 11208302727) (lf 139100905971869) (lf 139104396091597) (lf 16643981347)) (node (lf 153933775536136) (lf 1695939) (lf 8523800663) (lf 126458199326806)) (node (lf 96218610196615) (lf 12618104422856248573974) (lf 3473689) (lf 96218610196615)) (node (lf 11879653521) (lf 130307497435301) (lf 3408249) (lf 11879653521))) (node (node (lf 110512261177481) (lf 17114259615) (lf 140203907735727) (lf 13423247412)) (node (lf 10551960966121102950414) (lf 8707854109071898083468) (lf 136905708339384) (lf 131956697071716)) (node (lf 128105521160357) (lf 1810525) (lf 3391797) (lf 128105521160357)) (node (lf 11363464594523139899412) (lf 9076870067985174806694) (lf 9663963152) (lf 11363464594523139899412))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 958563) (lf 131953610063926)) (node (lf 15100813457) (lf 62128917192721) (lf 139104060407996) (lf 139654083887216)) (node (lf 1417261) (lf 69825498701911) (lf 3293515) (lf 1417261)) (node (lf 1396180759362191382) (lf 136905372803303) (lf 123155772080156) (lf 1396180759362191382)))) (node (node (node (lf 11074084997) (lf 12685107381) (lf 1941739) (lf 139648580960286)) (node (lf 5838659591) (lf 13490512009) (lf 1126035161941164210) (lf 17047249022)) (node (lf 125906229436549) (lf 1810643) (lf 3227907) (lf 125906229436549)) (node (lf 1450033) (lf 1013431976714698912) (lf 3359079) (lf 1450033))) (node (node (lf 13356032135) (lf 2089147) (lf 8855504637150434525356) (lf 100066832859176)) (node (lf 50029725442067) (lf 1925339) (lf 7986667575) (lf 138552827412566)) (node (lf 127005875364007) (lf 2040023) (lf 3440927) (lf 127005875364007)) (node (lf 3691421747) (lf 1062975421309026468) (lf 3506553) (lf 3691421747))) (node (node (lf 25840603766799) (lf 1548465) (lf 1974385) (lf 15772057652)) (node (lf 2214846481) (lf 5302181903) (lf 16980599003) (lf 15772467302)) (node (lf 8560081976655523119240) (lf 139103322218715) (lf 3359031) (lf 8560081976655523119240)) (node (lf 11363716799950764670996) (lf 57731273498665) (lf 123154966773776) (lf 11363716799950764670996))) (node (node (lf 3556941843) (lf 13490495621) (lf 974899) (lf 1638467)) (node (lf 417827) (lf 132506252353743) (lf 1148555360443678942) (lf 417827)) (node (lf 15906250925) (lf 52232909938719) (lf 3244369) (lf 15906250925)) (node (lf 101717107974313) (lf 128108608430249) (lf 136349911810076) (lf 101717107974313))))) (node (node (node (node (lf 1204357) (lf 16711622837) (lf 136904835899561) (lf 100066161770526)) (node (lf 29139004465157) (lf 1630279) (lf 679987) (lf 15301640259)) (node (lf 29139809902597) (lf 132506252353737) (lf 8523817057) (lf 29139809902597)) (node (lf 15906218125) (lf 140202833862863) (lf 3440987) (lf 15906218125))) (node (node (lf 13221798021) (lf 12685058221) (lf 68727060930605) (lf 1638435)) (node (lf 118209782145159) (lf 647245) (lf 8389566517) (lf 1638507)) (node (lf 30239724216359) (lf 14832672917) (lf 3416479) (lf 30239724216359)) (node (lf 11879702673) (lf 1876069) (lf 3162479) (lf 11879702673))) (node (node (lf 1140924421) (lf 2089135) (lf 69826438291503) (lf 125355600674856)) (node (lf 33537319477269) (lf 14027432133) (lf 17114783975) (lf 15772418144)) (node (lf 22542605918217) (lf 136354475983048) (lf 3457321) (lf 22542605918217)) (node (lf 12282405043) (lf 108203214755541699262988326) (lf 3416479) (lf 12282405043))) (node (node (lf 113810124972175) (lf 103366442483872) (lf 132507057856689) (lf 13087719478)) (node (lf 53328528777233) (lf 16040714439) (lf 8389500989) (lf 16643981419)) (node (lf 1433773) (lf 139103322218653) (lf 3522871) (lf 1433773)) (node (lf 846776247694688404) (lf 62129454227497) (lf 86871887822876) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 1548475) (lf 132506789159081) (lf 123155906297886)) (node (lf 12147990677) (lf 127007486189767) (lf 2023635) (lf 16107044931)) (node (lf 99517413531813) (lf 8265082710607389065360) (lf 8389533793) (lf 99517413531813)) (node (lf 7449468943) (lf 140202699579599) (lf 3490145) (lf 7449468943))) (node (node (lf 4764852231) (lf 16980091053) (lf 139104396091621) (lf 15435874339)) (node (lf 153933775552532) (lf 1695949) (lf 8121147479) (lf 16913072252)) (node (lf 56628540203047) (lf 12617996332616565440534) (lf 3211535) (lf 56628540203047)) (node (lf 11879686289) (lf 107598678076773038304034852) (lf 3539315) (lf 11879686289))) (node (node (lf 92918464454791) (lf 17114292383) (lf 132507192058063) (lf 138549740404776)) (node (lf 1302559) (lf 13758931085) (lf 16577650871) (lf 139653010145376)) (node (lf 10920940892388331913224) (lf 14832853147) (lf 3244331) (lf 10920940892388331913224)) (node (lf 837769598330101906) (lf 8781695141208057757862) (lf 3309953) (lf 837769598330101906))) (node (node (lf 7674638247921714299016) (lf 1630403) (lf 1085498367650955440) (lf 125356540198966)) (node (lf 15100813471) (lf 1712209) (lf 139105000063196) (lf 17047576702)) (node (lf 1925295) (lf 139103053652125) (lf 3342663) (lf 1925295)) (node (lf 1396180759362289702) (lf 136904835916005) (lf 100066027552796) (lf 1396180759362289702)))) (node (node (node (lf 2483200005) (lf 33538661785629) (lf 1925227) (lf 131951999451166)) (node (lf 3691241495) (lf 127008023109831) (lf 2056371) (lf 16912449603)) (node (lf 125905424130181) (lf 1761491) (lf 3162371) (lf 125905424130181)) (node (lf 16040452263) (lf 9371950412022486253726) (lf 3391845) (lf 16040452263))) (node (node (lf 13355786375) (lf 139100905906333) (lf 139104396091565) (lf 16912449571)) (node (lf 1269787) (lf 1794255) (lf 8523800631) (lf 15772336214)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 3490073) (lf 127005338443943)) (node (lf 16174686377) (lf 1062977070778040516) (lf 3424633) (lf 16174686377))) (node (node (lf 95118293082253) (lf 17114194079) (lf 132507191861423) (lf 117659824472116)) (node (lf 1318945) (lf 1695823) (lf 8523833435) (lf 136354743648356)) (node (lf 128104447385737) (lf 68725987057741) (lf 3473717) (lf 128104447385737)) (node (lf 11363716799950764785700) (lf 1908841) (lf 92368640737296) (lf 11363716799950764785700))) (node (node (lf 1543675923) (lf 1459208065340948484) (lf 958547) (lf 136351656640566)) (node (lf 1008894837821505680) (lf 12396716465226540220432) (lf 2089087) (lf 138555109113976)) (node (lf 7315267629) (lf 53332690001951) (lf 3342667) (lf 7315267629)) (node (lf 12416639143) (lf 132506789404873) (lf 125354795368476) (lf 12416639143)))) (node (node (node (lf 13221568645) (lf 12685107357) (lf 1958123) (lf 11274616867)) (node (lf 5838921751) (lf 14027399365) (lf 8389599349) (lf 14362935382)) (node (lf 810742502202318980) (lf 1728661) (lf 3252619) (lf 810742502202318980)) (node (lf 26941189333009) (lf 1859683) (lf 3457383) (lf 26941189333009))) (node (node (lf 7305658333200028598407) (lf 1499311) (lf 9298226494919463764140) (lf 13087604776)) (node (lf 120407194837147) (lf 1053962173398220994) (lf 17114800375) (lf 139652339056726)) (node (lf 127005875298439) (lf 16711950551) (lf 3490079) (lf 127005875298439)) (node (lf 3959857203) (lf 1062977070777794724) (lf 3539321) (lf 3959857203))) (node (node (lf 9961593105863934074886) (lf 1548449) (lf 7584211053) (lf 131953475846196)) (node (lf 6509830175) (lf 14027448519) (lf 16980598971) (lf 136354877866086)) (node (lf 8560118005452542083208) (lf 16980353243) (lf 3408183) (lf 8560118005452542083208)) (node (lf 103915996881045) (lf 66528037642343) (lf 15771762704) (lf 103915996881045))) (node (node (lf 29139004465171) (lf 125907571875973) (lf 1007699) (lf 1638595)) (node (lf 811043) (lf 132505178595473) (lf 8523849849) (lf 811043)) (node (lf 12684992677) (lf 52232641437727) (lf 3359063) (lf 12684992677)) (node (lf 12416639145) (lf 136905372803301) (lf 138548935098396) (lf 12416639145))))) (node (node (node (node (lf 1597573) (lf 136901614280873) (lf 128108474212521) (lf 13087522846)) (node (lf 10537312403) (lf 56630687948871) (lf 111830139851395718072385586) (lf 15302418532)) (node (lf 55528894308389) (lf 123709085524113) (lf 8523751521) (lf 55528894308389)) (node (lf 1433647) (lf 123710025097375) (lf 3318163) (lf 1433647))) (node (node (lf 7231862348606289805445) (lf 12685058205) (lf 68726792429645) (lf 14362001443)) (node (lf 819742003734659206) (lf 745549) (lf 7852564533) (lf 1925320)) (node (lf 30239321546759) (lf 120960373522580) (lf 3547567) (lf 30239321546759)) (node (lf 16174686383) (lf 107598678076773038304280644) (lf 3211631) (lf 16174686383))) (node (node (lf 2751537157) (lf 2089119) (lf 110620845065368920025317422) (lf 15771959336)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 17114783959) (lf 131956428636256)) (node (lf 10920940892388331929636) (lf 104576584825608357357961242) (lf 3506473) (lf 10920940892388331929636)) (node (lf 12550840499) (lf 128108608413863) (lf 3383707) (lf 12550840499))) (node (node (lf 1187857) (lf 565315) (lf 1085498367919587536) (lf 13423263798)) (node (lf 6509830161) (lf 14966972559) (lf 8389369917) (lf 16644923512)) (node (lf 1532077) (lf 16980353229) (lf 3227973) (lf 1532077)) (node (lf 846777897163456660) (lf 66527500738601) (lf 10469269532) (lf 846777897163456660)))) (node (node (node (lf 106662426886276) (lf 1548349) (lf 9150666052579048063176) (lf 125354929586206)) (node (lf 12147925125) (lf 113812943986823) (lf 2023603) (lf 16107724912)) (node (lf 125905692598437) (lf 6107619411) (lf 8121098337) (lf 125905692598437)) (node (lf 11879702695) (lf 8265145767599913156766) (lf 3514795) (lf 11879702695))) (node (node (lf 2617434119) (lf 16980091037) (lf 132507057823949) (lf 1925155)) (node (lf 153933104447496) (lf 1679555) (lf 8121147447) (lf 17047289982)) (node (lf 56628540137479) (lf 12618104422856248672278) (lf 3375385) (lf 56628540137479)) (node (lf 16174686381) (lf 130307766132901) (lf 3252619) (lf 16174686381))) (node (node (lf 110510650499207) (lf 12282355871) (lf 132507192058031) (lf 139649252048936)) (node (lf 10551681742394114621454) (lf 15906611405) (lf 2039929) (lf 15301697636)) (node (lf 101716705222821) (lf 14967070875) (lf 3309867) (lf 101716705222821)) (node (lf 1482805) (lf 9076843046387410583718) (lf 85771570872336) (lf 1482805))) (node (node (lf 7674638256168252850316) (lf 1728707) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 10805813393) (lf 62128917192781) (lf 139105000063164) (lf 136355548954736)) (node (lf 1925307) (lf 1826911) (lf 3162443) (lf 1925307)) (node (lf 1396180759362289686) (lf 128108608659657) (lf 13087506460) (lf 1396180759362289686)))) (node (node (node (lf 4630683653) (lf 68723570810925) (lf 893035) (lf 136350046027806)) (node (lf 5838725143) (lf 7896134315035445444742) (lf 1859795) (lf 16913031292)) (node (lf 125906229502117) (lf 1794259) (lf 3187075) (lf 125906229502117)) (node (lf 1433743) (lf 1843297) (lf 3457381) (lf 1433743))) (node (node (lf 11208417415) (lf 1532087) (lf 132507057627309) (lf 17046683683)) (node (lf 17044376608787) (lf 1925327) (lf 7986798679) (lf 131955757547606)) (node (lf 100616656707719) (lf 1843415) (lf 3522841) (lf 100616656707719)) (node (lf 16174686353) (lf 1062977070778040484) (lf 3449251) (lf 16174686353))) (node (node (lf 918828892453707908) (lf 1144016572148727966) (lf 140203773452495) (lf 123157382692916)) (node (lf 2214846493) (lf 5436465223) (lf 8255135803) (lf 138553766936676)) (node (lf 6789194545579406164104) (lf 68725987057693) (lf 3506485) (lf 6789194545579406164104)) (node (lf 11363716799950764785684) (lf 62129454243941) (lf 13087408144) (lf 11363716799950764785684))) (node (node (lf 1220629) (lf 125907840344261) (lf 958515) (lf 138550679928886)) (node (lf 303139) (lf 132505178595529) (lf 8523735135) (lf 139654620758136)) (node (lf 11879686309) (lf 69825498701855) (lf 3539277) (lf 11879686309)) (node (lf 9076626847213796245654) (lf 132506789404841) (lf 126454307012636) (lf 9076626847213796245654)))) (node (node (node (lf 11074117765) (lf 16980091067) (lf 1925347) (lf 12080021539)) (node (lf 47832446984211) (lf 15638012101) (lf 8121131109) (lf 15034024032)) (node (lf 1026915284316102788) (lf 1810629) (lf 3293443) (lf 1026915284316102788)) (node (lf 11879702697) (lf 6913040483) (lf 3539303) (lf 11879702697))) (node (node (lf 1122313) (lf 1499295) (lf 1957999) (lf 13423149096)) (node (lf 981886983952621714) (lf 5436448837) (lf 16712130791) (lf 125359358771296)) (node (lf 819750800968704134) (lf 1843401) (lf 3309861) (lf 819750800968704134)) (node (lf 3557187603) (lf 1892455) (lf 3187075) (lf 3557187603))) (node (node (lf 87420906365063) (lf 1515697) (lf 7584194609) (lf 136351522422836)) (node (lf 53328528793617) (lf 14966989007) (lf 17114816731) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 14832853149) (lf 3424567) (lf 8560118009301034123400)) (node (lf 846777897163571364) (lf 62129454243881) (lf 136349106503696) (lf 846777897163571364))) (node (node (lf 1946329093) (lf 15369609413) (lf 1007667) (lf 14362894422)) (node (lf 1351717) (lf 132505178579145) (lf 8523849841) (lf 1351717)) (node (lf 11611185293) (lf 69825364418591) (lf 3473751) (lf 11611185293)) (node (lf 16711622839) (lf 132506789388489) (lf 139648446742556) (lf 16711622839))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bee11d824502e1 0xcb22cac5c50b29 0x15f4196c33308f2 0x2c4199c52f0a52) (w 0xcb237ec37508f3 0x171c2be46ff86ea 0xf1424181f08afb 0x1c0e2e3855a8e03)) (q (w 0x2b40f787058a5e 0x17142e147078376 0x15c030806c8b87 0x124c27d4709857a) (w 0x15f4297470b891a 0x1214197470d865e 0x6ec0f7470f88f6 0x13b2389c0a10e23))) (q (q (w 0x2040eb471589b2 0x1bfe04b86fe8e2f 0x5c238cc48909d9 0x194a38dc2390486) (w 0x1c7e32f871d8686 0x1c52390c4d909e1 0x8a43904723885a 0x95612a81708e4b)) (q (w 0x15fe2ce85a90afd 0x7b4393c7030aa1 0x1cae120861a8e53 0x13ba2c6c58f0b19) (w 0x1b440b8472d89b2 0x1afa397c10d0226 0x6a40b8473187b2 0x1cd60da82648e67)))) (q (q (q (w 0x76239bc55b03d9 0x11dc0e947398376 0x130435e41d383b6 0x10b427941db897a) (w 0x1cee24a84ee8983 0xaac2a785870ae5 0x7240f0473d82c6 0x224007473f8112)) (q (w 0x1d0e11484f08e83 0x6ec25787290e71 0x1d1608686fa8e53 0x13c23a3c4830755) (w 0x12cc37b47498466 0x1d3626e81708e97 0x154a3a7c17702e1 0x1a4c00747518b8a))) (q (q (w 0xdb421984f28d27 0x92e125817086db 0x5823a9c4bd09a5 0x108c2794755836a) (w 0x16d62db85b48eaf 0x58a3acc5c70b35 0xd84390454f8a9e 0xfec09c815e8eb7)) (q (w 0x6a4086816087f7 0x10d40d5846e8ebb 0x7bc292855c8ebf 0x128439c81bb0aa6) (w 0x181c0074525895e 0x133626681f68c0f 0xee23a0c08f0e81 0x3fc0a3476184f2))))) (q (q (q (q (w 0x1d9626c84fa8ec7 0x146a2afc5b70abd 0x16de000854d0b5e 0x1d9e110823102e1) (w 0x5c23b4c1bb03d9 0x1482111c223046a 0x163c2c045218a46 0x51a2c0c5630a47)) (q (w 0x5ec233476b820e 0x1604196476d88da 0x1c4e25d87128edf 0x1db6233876d0879) (w 0x64c09f820909a5 0x7d426947718076 0x7d61e384bf0ee2 0x1bf21e3c58103e1))) (q (q (w 0x1dc06446fd812e 0x14de29385368193 0x146e28e851b0001 0x10f228ec5290e6d) (w 0x1cde234846d058e 0x2c23b8c2ed08d9 0x7140ef47738092 0x152629385488eeb)) (q (w 0x5c22b2c5270ac9 0x149c2ac4777826a 0x15662db81628a4f 0xaaa2a6c54d02c5) (w 0x86c0b845718ae2 0xe2c05e83508b6f 0x171429840bd89be 0x5f40f0438b8aa6)))) (q (q (q (w 0x1de60dc81e48aa7 0x7ca3bdc439076d 0x2c225ac4b5012a 0x1454000477d8e0a) (w 0x16a42a245158a2e 0xcc2299c5330a2f 0x2640584545878e 0x1bf606e86fc8133)) (q (w 0x7aa3bfc4bb03e5 0x18120f5c1f308f6 0xa041dc41f3812e 0x1e0604180b288f7) (w 0x14a6294855b03e1 0x193a2adc077064d 0x18623c1c64106e6 0x171c2a04785848e))) (q (q (w 0x151625d85448b8f 0x75a2dbc2250b6d 0x15240a347878e4e 0x1e2e24183a88f13) (w 0xb1c234478d83b2 0x5dc0ef478f88da 0x1e460bd84ef092a 0x1aaa031c06300e1)) (q (w 0xfcc2694793867e 0x5dc0f34795897e 0x1242ec479784ca 0x8a437485b68f33) (w 0x87411581708f37 0x1e7608f81de843b 0x7da3cfc167038e 0xf1201cc0390076)))))) (q (q (q (q (q (w 0x9b43a041f78902 0x99411e821c8e83 0x1e8e11b81708f43 0x1b8a3d2c1af034e) (w 0x1c6a3d3c6a70812 0x16723d4c265035e 0x171c2cd459d8b52 0x1be41bf86188b37)) (q (w 0x16a42cb45c78d76 0x16a624a81e08b2f 0xcc23d2c7a504c9 0xd8427941f783ee) (w 0x3cc0d680708f57 0x6400d81e68f5b 0x1ec61f086a28f5f 0x13ba01bc037027d))) (q (q (w 0x13bc37447b3885a 0x1ede03b81e68f6b 0x1e5a3a7c1910e9d 0x71c3a74797844a) (w 0x1d3e13281e103ce 0x78a00ec01d0771 0x7240f144998932 0xffc182846c8f73)) (q (w 0x1ef616880568f77 0x16da290c5210001 0xf9c36947bf834e 0x8f42db47c187d2) (w 0x94412547c384ca 0x1f161cf83c28497 0xf122a9c55303c5 0x9443b347c7873e)))) (q (q (q (w 0x2ac00480a88f93 0x8b410f81708153 0x1d2e256874a8157 0x1e9212ac24d04a9) (w 0x9923dfc7c30f7e 0xeea3e1c225035e 0x13ba3e5c4ed0922 0x7843a784950836)) (q (w 0x140c37c474f8452 0x28433747cd8a12 0x5fc08f47cf8c22 0x107422c47d1803e) (w 0xe8e13883a288b3 0xa0a14bc26d052d 0x106c21d428384d6 0x10f620d843c8877))) (q (q (w 0xa2a215c4170855 0x1064224428b84d2 0x9d613382748893 0x42a223c419088d) (w 0x128439c410b81ee 0xfee02883fa8e73 0x1ca23aec2030eb9 0x2843bf47298942)) (q (w 0x1e4611887908eff 0x2384c00b0e11 0x1464000451f8a3e 0x58e2a581628003) (w 0xaaa28cc56f0555 0x15d4155454b8ae6 0xb0e2bb82c28557 0x121a1a3c585068d))))) (q (q (q (q (w 0x16b4243456f8b56 0x15be2e2856e890f 0x14f229ac58f0a69 0x16fc2d2453d8b1e) (w 0x14662df85188ae7 0x58a000c5c10001 0x16bc2b341638b82 0x15a62c385688acf)) (q (w 0x152a28fc5870a3d 0xacc007454b8b0e 0x9be137800e8567 0x3a135c26b001d) (w 0x9b400745758c46 0x9c6138800e84db 0x3a157c2af001d 0x18f400742b98572))) (q (q (w 0x1616343800e8aef 0x3a2c3c67d001d 0x1a6c007458f8d2e 0x16ae347800e8b4b) (w 0x3a2d6c67f001d 0x1a2400745af8cca 0x1706341800e8b7f 0x3a2e2c651001d)) (q (w 0x17bc00745d78bae 0x3600682bc801f 0xaf2003c0070579 0xc384400b8016) (w 0x17be083878c857b 0x752311c1070759 0x1a8231ec1070e8e 0x6f42ac465187ce)))) (q (q (q (w 0x74c0eb8105037e 0x1d442ca863c820b 0x34349463d894e 0x199637380070016) (w 0x1cf233ec1130f71 0xeac20b81750582 0x112c234467f8752 0x152a343c3f70d07)) (q (w 0x1bc21bec37d06f6 0x1b5a2a5c6d707c6 0x1962344c49d093e 0x1e8a347c49f0942) (w 0x69613281a5035a 0x6940d6c23d0155 0x1a5e1b584f0834b 0x7ba34dc273064d))) (q (q (w 0x65c03547098372 0x8c0ef473d8322 0x1e363cf81c70e8f 0x9943c8819102e2) (w 0x140437b479f8e9e 0xb3c0c0843a8f73 0x123c27784f103be 0x5ec3a647d38912)) (q (w 0x1e7a3a6c4f309e2 0x254384479f8452 0x8c0c0811e8e13 0x13c424a81df03c2) (w 0x1e340f047d589e6 0x1fc059478d838e 0x1f6609487c48faf 0x7ba2acc1c10ab1))))))) (q (q (q (q (q (q (w 0x1812048c0910386 0x1caa3edc679048e 0x1dd2395c7db047e 0x12140f747db83f2) (w 0x1f7e26e84f08fbb 0x2c2166c2cd00ad 0x9414147e1812a 0x125419c82cb03ca)) (q (w 0x23427884f3064e 0x13c218ac31506d6 0xd7433247e3859e 0x136439684f1059e) (w 0x1f9e03c851e8fcb 0x1ae43f4c3390d55 0x49c0f847eb8a1e 0x1c00585a48fdb))) (q (q (w 0xea431547ef8dda 0x1aba07ec0f701fa 0x2540f747f18672 0x1fd619c86b88fe7) (w 0x1bec3fbc4350e59 0x1fee21a86fa8ff3 0x10aa3fec23f0c31 0x105e20b85190b42)) (q (w 0x15e23ffc4350e35 0x10aa28cc2f50a32 0x14842b5457982ea 0x99c00b880184ea) (w 0x7140fc81e084cf 0x15bc07f87789007 0x1e122b7c5950752 0xce43564779812a)))) (q (q (q (w 0xc601883c4900b 0x6260c581890f89 0x13441d485970b71 0x62e24f84ab073e) (w 0x9d2403c2290ff1 0x89c2fe48098ad6 0x8a4401480b8452 0x203e12087f0901b)) (q (w 0x16f2017c02f0061 0x134405880318a6e 0xc5618a85fe9023 0x15ba409c2bf04e9) (w 0x1214241847f0452 0x15be285880488ff 0x91c20d87fb0c29 0x112c23647fb8e5a))) (q (q (w 0x205e1cf83a6902b 0x15bc11487fb0fe1 0x8a4396456f8a0a 0x19c440386729033) (w 0x1dd240dc6770cf2 0xbd240ec1f90452 0x18da153c2a9054e 0x1ffc27942a98482)) (q (w 0x79424a84f0903f 0x1be2411c2291043 0x1bec37c48258f0a 0x12ac3e348278dd2) (w 0x20a6012826a8f8f 0x1b62415c435023d 0x10c04c482d8a0a 0x20be00a81488133))))) (q (q (q (q (w 0x1c006800b0b09 0x1b5c40386d88b0b 0x20c6368850b0a0a 0x11c0a648338da6) (w 0x23c2c748358212 0x1a9c40f8608906f 0xeb240fc6ad0d52 0x8a43fd43ad81fe)) (q (w 0x20e612386f88ff7 0xc5241dc09503e1 0x203c40d43158ff6 0x108c23f81ee8ff7) (w 0x20143f882290e5a 0x1dc04a84af093e 0x16cc2b28537015a 0x12bc04a84d10b7a))) (q (q (w 0x141424f856f0ff6 0x1fda23fc7eb0a16 0xb3c396456f8462 0x1fde3c68170859f) (w 0x142c40583151049 0x11fc06e80e30fd6 0xc563f588330a0a 0x1f0223fc7ff08dd)) (q (w 0xc5618a83e71062 0x4ee227813b0795 0x34003800b0b59 0x201c35d47c18d6a) (w 0x1fee35a86b70a16 0x1fac3fd85050d79 0x1d9c3fb4315862a 0x176296805c8fd7)))) (q (q (q (w 0x185a296c4b90fb1 0x6bc37d47f7848e 0x89c04688028ff7 0x203e1b386648fff) (w 0x7aa40dc3150d55 0x136c332477d8efa 0x6dc184847e9063 0x206c18a87f488ff)) (q (w 0x1f6416c83c4862b 0x4a425c839f07b6 0xfd4225878e85b3 0x12d23fac7fb0fb3) (w 0x5c225ac0b10e0a 0x13741e783c9032a 0x13cc27884350922 0x12d604a84b4879f))) (q (q (w 0x1c1617b82ff0cc9 0x13ba40dc5010de9 0xcec18a483389ba 0x20fe22783d0907b) (w 0x5c43b3843509dd 0x20a600588289083 0x112c27d84910795 0x12441e4484387e6)) (q (w 0x210c22581f509f6 0x15942cf484387e6 0x147628e85408b3f 0x1fbe376800d0fdd) (w 0x5c2299c5330161 0x1bb2422c1af034e 0x211e20e842109f6 0x9922c5c58b0731)))))) (q (q (q (q (q (w 0x107c1d14849836e 0x1d1e3a381e08747 0x1cb222cc19908b1 0xd9c38a47e38fc6) (w 0x143435b47158866 0xc9619281e49097 0x814269850103b5 0x102434e41db862a)) (q (w 0xc5441e81db109b 0x1d1c41581de83b7 0x20ae244848f09de 0x8a4415884d09a5) (w 0x20f40a181db0d76 0x212c0edc315040a 0xc840f3484b907a 0x1cb43f1843b0302))) (q (q (w 0x814114884d89b2 0x213c28386bc909f 0x212c35d82290faa 0x20f410281db0d6e) (w 0xe9a0edc143062a 0x2540f54315884e 0x7d60fa83ca874f 0xecc193483d8792)) (q (w 0x212e21684ec8767 0x11ba0d6c1ad0f49 0x1f0c37d484f885e 0x20ae41587d290a3) (w 0x47a17cc2f900d9 0xc9a1d8c0250762 0x12fc2694853862e 0x215e1d083b690ab)))) (q (q (q (w 0x134a42cc57d065d 0xe841da485b87fa 0x1b407a485d87da 0x8bc1b5872090bf) (w 0x10b438c885a90c3 0x15fe2bf83c48e33 0x65c08f87af00d9 0x69607981a48f5f)) (q (w 0x7bc048812d0ab1 0x3ec0f6409183d6 0x274198455981f2 0x1e8e11e87a290c7) (w 0x16c239ac2030e69 0xe8424d48658e06 0x21a604080ac90cf 0x2ac28282450d31))) (q (q (w 0x21b62d884d090d7 0x115c437c28d0791 0x112c27d4871898a 0x60408e4873898a) (w 0x21de11784f290eb 0x79a43cc22f09e1 0x134243dc1130406 0x13ba43ec5950b66)) (q (w 0x10e426c887f845a 0x1e263c485988873 0x782440c2050e8d 0x6ec3f94883840a) (w 0x221e2b28712910b 0x1fcc068853d0ac5 0x116622c84fa9113 0x75a445c2790769))))) (q (q (q (q (w 0x1a62446c1bb094a 0x6ec0eb488f8a0a 0x224e19f867a9123 0x20ca44ac3e709a1) (w 0x12bc44a4833885a 0x225e0c8846a912b 0xd461c084df06a1 0x134a44cc3430cf5)) (q (w 0x1a2c3fc489b840a 0x227e17b846c913b 0x224c340889d111d 0x1a5443588990d22) (w 0x1a4444986810d16 0x224c340850b1132 0x1a32435c8990d22 0x224c340886b0a1e))) (q (q (w 0x11a2346c8990d22 0x21d41da486b88aa 0x47243ac4970772 0x1c3c0f8488f82fe) (w 0x44c0e381de9127 0x1cce0cf87329133 0x227609a81a302bd 0xf42450c4c50791)) (q (w 0x472451c44b098a 0xed40be88a5804a 0x1244453c3b702fb 0x10b426088a989da) (w 0x11dc23881ee9157 0x22b625084d088e3 0x12ec457c70f03dd 0x22c62be8703013a)))) (q (q (q (w 0x13b40c1820d02e1 0x35c43448b389e2 0x22de16b828a916b 0x134245cc3410c51) (w 0x189245dc0ad0062 0x8f40b848bd8686 0x13c427984dd0302 0x2034114881d0642)) (q (w 0x2242ba48bf8c5e 0x18dc28088b89183 0x22e645f86350482 0xaa445c84fd0c65) (w 0xcfc2858628917f 0x18da462c6331187 0x4343d148c78a0a 0x22fc31a862f103a))) (q (q (w 0x15bc3d987ea9193 0x136431787c904a2 0x15be287863084a3 0x232445f863504a2) (w 0x231c0fc88b90c66 0x1eaa3e4c8b90c66 0x1fae24f862b075e 0x3dc07c80490291)) (q (w 0x231e31781a50ba6 0x231c28b85b909a1 0x12a4464861d0fd6 0x8a440e82410c6e) (w 0xf5445c863303f2 0x1f2431488bf0c6a 0x1fae28286288f93 0x18a2018c0310165)))))))) (q (q (q (q (q (q (q (w 0x45c0b848cb866e 0x1d9c2168833076e 0x18c411e87c90c5e 0xf9c31583a107d2) (w 0x22e431983e10c5a 0x1eea3e4c8c90c3a 0x18dc31487fb0896 0x18d427e850b0f77)) (q (w 0xfa4318862f0f92 0x18ac1f0862d0c4a 0x18cc464861d07ce 0x18bc2db47c99172) (w 0x94431848cd847a 0x18cc282850f0c6e 0x1d6a128c8c91172 0x1d6e1288629119a))) (q (q (w 0x174c29a80490165 0x1e940d2854701aa 0x18dc2818631118e 0x1dc12886290eb6) (w 0x1f240e2862f03c2 0x18cc464861d119a 0x7e445f86351172 0x15842ce83c2834b)) (q (w 0x151e1b084ec84a3 0x13ba2e9c86503e1 0x1e961b1875b8876 0x1c005800d0ae9) (w 0x22e619f86248f93 0x13442de85650ab1 0x2740f848bf895e 0x232608b877a918f)))) (q (q (q (w 0x201a466c475065d 0x18a428286370c5e 0x15bc45e86331172 0x22e431488bd0c66) (w 0x233e20584d28adf 0x231a468c565118d 0x5c2463c0fb01f2 0x56409a85b71132)) (q (w 0x80c31781b50862 0xfc41d08113076e 0x20fe09a883e87e3 0x18d2469c3390c49) (w 0x22f4319856f0a12 0x1db246bc63111ab 0x18a422587d9060a 0x18bc27e850b0c6e))) (q (q (w 0x22f4319856f0c6a 0x18941f883f7036a 0x3e446885bc87e3 0x22f431984af01f6) (w 0x234c31381a50c42 0x142c3dd862a8fb3 0x1884317889509fa 0x22f4319849d034a)) (q (w 0x1874312856f0c6a 0xfc646b87d907e2 0x22623ddc44b0e6d 0x15d210dc2030436) (w 0xcc33e8499003a 0x18c4200815902c2 0x18bc10d873311aa 0x230200ec1130406))))) (q (q (q (q (w 0x564019801d0032 0x2354318840102c2 0x80c089821b0e66 0x1c0c43640198c5e) (w 0x18d424e88be803b 0x6960d286210ade 0x18b400c861d07c2 0x6645e863307e2)) (q (w 0x6922b7c4af09a1 0x18b400c862b07b2 0x6645e863307e2 0xc9a0d2c8c30c49) (w 0xd0c46243f184f2 0x114444f45758c4a 0x18b628282a88c4b 0x1d5a30ec3e70c39))) (q (q (w 0xdac2f34757841e 0x764107808109e2 0xc7c42e47d983aa 0x18e0d0806290bb) (w 0x1faa0d0c62d0c41 0x18b645e86331172 0x231c3f5c2410c41 0x18b431b85510e06)) (q (w 0x18b431b84d90fb2 0x15d431a80f701f6 0x187c45e86330942 0x12ec3f545758032) (w 0x15d62ba84b30c6e 0x18ca3e4c62f0f91 0x18da3ecc8bd0a06 0x18cc31785050ff2)))) (q (q (q (w 0x12bc0d047f9917a 0x115416287c88343 0x4740d1846908de 0x88c1db83b5004a) (w 0x130424884db046a 0x64317842d1096 0x7541078696846b 0x18cc25080f701f6)) (q (w 0xb1600c861f117a 0x18ac0fe861d01f9 0x21dc11a81ad0846 0x18c4314836501e2) (w 0x90431b85030a0a 0x22f431984a10c5e 0xb1207ec0190c3e 0x18dc26c85590e4e))) (q (q (w 0x3f431084af0c5a 0x232a07ec8bd0c66 0xb1426c86370a0a 0x189c07e85990a4e) (w 0x3f645e86330aea 0x8d6219830108dd 0x20407c87290fd5 0x22f431980fd0bce)) (q (w 0x18dc07b80190c3e 0x68445640f98c5a 0x22f431980190c3e 0x12a4154862081fb) (w 0x22f431988ad095e 0x1d442d980190c3e 0x128407b80fb03b2 0x6430f88bd0c66)))))) (q (q (q (q (q (w 0x179c43086368343 0x187c0d080810fb2 0x18c407c83d50032 0x75410787f88343) (w 0x18a407e85bd0a4e 0x128407b80fb1172 0x18cc0d080f907aa 0x6600c861f117a)) (q (w 0x18d207bc22f06d9 0x22f431981a50032 0x3e625e889a8033 0x210a07dc3d90f8d) (w 0x12fc41e40fd898a 0x69624f88948343 0x20fa154c3f71139 0x129c31142c587ee))) (q (q (w 0x62e1ec818a86db 0x218a254c4d90fc5 0x7e43df45598976 0x179e25385ee8aeb) (w 0xe4a2f7c4bb1125 0xf421c8c391056a 0x216a1c9c3cd0916 0xf6c29643cd897a)) (q (w 0x14b615887f487a3 0x207230ec3fd1155 0x129c1d5461f821a 0x1f9a310c39f020e) (w 0xeca03fc01900fe 0x13c427988210926 0xece046823306d6 0x1154311c00d1051)))) (q (q (q (w 0x54c0a7829d08da 0xb2c08f843b0506 0xc9c0f08171004a 0x125426e84db0302) (w 0x208427984210926 0xdac04682330e92 0x53e3d8863e804b 0x12ac1ec887d0c41)) (q (w 0x12e42b2876882a7 0x14740a342338252 0x4a425c83db0312 0xbc03a851e8313) (w 0x7641d581f1002e 0x15043a885950e06 0x1a340dd84a70a86 0xf6c08384b9073e))) (q (q (w 0x9d200bc0190252 0xea4017c0130582 0x52411985990756 0x129c2a78569002e) (w 0x6241cf812907b6 0xf4420c81070376 0xc4c24340178032 0x159c13a418989ae)) (q (w 0x2002141c2c10ae2 0x5d400b82830312 0x16641d583a90582 0xb6434684a70466) (w 0xac0a383d10832 0x4a41ed83c50292 0x5d600c839f0972 0x626261820109a5))))) (q (q (q (q (w 0x80621a81b108dd 0x8ce381857d0bdd 0x1b72141c40b0311 0x190a165c4ad096e) (w 0xb6633586c107a2 0x1bca189c09d015d 0x10663e686f109fa 0x183a243c82d0d7d)) (q (w 0x1b442c244d786fe 0x10d411884f28a3b 0x2c403a82668463 0xcba03ac0190166) (w 0xf9c32745438126 0x15a628786f28acf 0x254268886503dd 0x27c0e181f08ae3))) (q (q (w 0x69411985b08b0b 0x140435745ef813a 0x18a627e86ec8c4f 0xdde1bb83750d79) (w 0xddc30583730c35 0x142c28786f086ef 0x18ae28286f88c17 0x12bc334462d8a16)) (q (w 0x12ec35c462f895a 0x1b32317c62f0cea 0x13f4365463189fa 0x174407285e48c67) (w 0x36406f85ce81cb 0xbcc35440df81ca 0x1c00685d681cb 0x179a179c5dd0016)))) (q (q (q (w 0xdec19745d18b2a 0x15b4145437b812e 0x41600c81048517 0x14522ebc0190cfd) (w 0x6400045158032 0x148600c85208003 0x147a28dc0190a35 0x642a7451f8032)) (q (w 0x153600c854c8a9f 0x99a0b1c01902c5 0x6404842678032 0x2461a4838e8033) (w 0x10aa2eec51f0a9d 0xe7c31083a90582 0x14aa215c107094e 0x14fa025c04b0a2a))) (q (q (w 0x1d92085c10b0a3e 0x12fc370452b897a 0x2c2e0453f897a 0x18d6362800d000e) (w 0xf0a31bc5210555 0x15943ac81f10906 0x76233fc5bd0b62 0x6c0ac4697820e)) (q (w 0x60c065472982be 0x1ddc1c94749830a 0x75c00a810a8eef 0x2740f7401583aa) (w 0x1efe0dd84bb0217 0x1ba41f9850d0dc5 0xd0427788550c6a 0xaec15b82b10842))))))) (q (q (q (q (q (q (w 0x1f1e12d825f0836 0x1f2637181b50c8d 0x13ba3e6c3e307ce 0x1bb23ecc41b0842) (w 0x222a3f1c6710482 0x1f9e20f841b07de 0xadc158850b0c69 0x1f1c3f5c6e70576)) (q (w 0x1fd612d87d90dd2 0x15ba14bc035052d 0x1ad438987030b62 0x184c33888470706) (w 0x1bb41238241098a 0x1b9c25087f509fa 0x96c3ec86e90f8e 0x1b443f386a68feb))) (q (q (w 0x1b9c3fa87cd8f9a 0x142437447e78f8e 0x1fe612d87d88feb 0x19c2400c3eb0795) (w 0x77c3ba81b90216 0x15942a4814d01fe 0x1ad425684d10b7a 0x191c02487eb066e)) (q (w 0x66c0db81b505e6 0x97c15d82b70562 0x1ba424e87e70cb6 0x1b9c3e6825b0fb2) (w 0x1424371410b8f8e 0x96c3ec86e90216 0xf22085c7c70dce 0xe3a35ac3cb0076)))) (q (q (q (w 0xadc3768847048e 0x1c9c0ec47758576 0x1f3609487688f8f 0x1f9e1ee83e10f91) (w 0x77a3f5c129074d 0x196c0dc864702a2 0x97c44287f30fd6 0x42c36d84ab04b6)) (q (w 0x91c30982410ce2 0x42c36d84ab003a 0x1ed4314849d07aa 0x54612d841b0842) (w 0x3fc39784250751 0xfc022815d0032 0xbcc37180db0162 0x48c09781b3036a))) (q (q (w 0x7ac32d84830c8e 0x165444287f30fd6 0x16f42d985650a6e 0x184c338809509a2) (w 0x5bc0b682470482 0xaec12f868b082a 0x1b6c25582b1056e 0x1ba424e81510216)) (q (w 0x1fe437486290ff2 0x6608586db0fce 0x12f419d83410ee9 0x6437384ff0dda) (w 0x12e425887e2808b 0x196c440879c82a3 0x1c0c0f687cd0372 0x5a4094814b0a82))))) (q (q (q (q (w 0xcec3e0414b8c8e 0x130c3d384d282bb 0xe940a8814b0ce2 0x6d417986470092) (w 0x66c02286e3036e 0xac415b82bb04be 0x1f64374810b0db6 0x11612d80190dce)) (q (w 0x1141eb83db0f91 0x1bb2022c10b0db6 0x134c25e814b89fe 0x97c0da84050dc6) (w 0x1b4412d87d90dd2 0x54600c86e7008a 0x3fc3538403076d 0x51e20f841b028e))) (q (q (w 0x1c0c0f5809d02b9 0xac409481470a82 0x51e1ef82bb056e 0x51c33882410295) (w 0xc320a3c7d90dd2 0x119c1da829d0682 0x51c37181b707fa 0x11436881510c8e)) (q (w 0x42c36d80190dce 0xac420e819b04b6 0x6620f841b056e 0x1ba432d822909dd) (w 0x106c210849d0942 0x42e06d80b0808b 0x51e210841b0a8d 0x17ba0a5c5070c69)))) (q (q (q (w 0x1ec13341518252 0x5a63c483a882bb 0x5b6094809d03d5 0x18d20b7c5351169) (w 0x2040e9419b8a1e 0x96e04e823283db 0xed2145c5210515 0xcba158c3b7114a)) (q (w 0x1f742ac409f813e 0xaee19581ea856f 0x7de14480a303ed 0xbce3b5859b0f89) (w 0x752186c3430d4d 0x1a9a195c107094e 0x106c20e846907ea 0x103435343d78032))) (q (q (w 0x6420d841d08d2 0x91c3f586128807 0x11426885bd0aca 0x107400c846907aa) (w 0xc3437384ab0836 0x90433884030c8e 0x1b9a022c3d70db6 0x114376830d0a0a)) (q (w 0x472022c6e30d8a 0xc1435343d78046 0x106c20e846b008a 0x75200cc6e30032) (w 0xa2407d4045837a 0x49c28d412b8256 0x51c3fa41278a9a 0xc3437380190d8a)))))) (q (q (q (q (q (w 0x6f638781d8828f 0x100e049809b0a41 0xc34373850f028d 0xd9443b40198032) (w 0x4be09781f6828f 0x2ba0fbc12102b5 0x19da057c0430136 0x1c9433c430d8ffa)) (q (w 0x8a413243658cee 0x106e1208676882b 0xeb220ec0190f45 0xeb627988210846) (w 0x228a20fc011105d 0x113c1e9442187ea 0x112c1d088a0884b 0x6412544b187d6))) (q (q (w 0x11610980448497 0x1be4331880d0cf1 0x153626d87ee8a8f 0x223a2cdc3750c31) (w 0x8540e94613803e 0x112c40046298202 0x119a323c4c50742 0x12441da42e585ca)) (q (w 0xe841f583b48cb7 0x1a2e00c86fa8ce3 0xaf20b8c01902e1 0x6438d42bd8032) (w 0x1b1600c87448d4f 0x88a368c0190e6d 0x642db42238032 0x87600c821c8b6f)))) (q (q (q (w 0x1e8236dc0190ed9 0x643d446e38032 0x95600c82548dcf 0x2aa2bac0190ae9) (w 0x643b340ab8032 0x1e00c80068dd3 0x1d32376c0190f3d 0x6400546fb8032)) (q (w 0x3600c800c8017 0xf3a23fc01908fd 0x643fd43cf8032 0x1cbe00c88408e37) (w 0x211239bc019100d 0x6442847458032 0x6b600c81ac8e9b 0x1cca3b3c0191165))) (q (q (w 0x6431147338032 0x1dae00c87ba8c47 0x171200cc0190eed 0x342d745c5800e) (w 0x342c745af800e 0x3400585be8edb 0x1f0c35345bf800e 0x994112868a8eeb)) (q (w 0x6a60d4868a8eef 0x2c2e247778eee 0x6a413245c5801a 0x43c21883bc8353) (w 0x221c2de47898802 0x8a436281e68f3b 0x1c00685768f3f 0x1e86116868a8aef))))) (q (q (q (q (w 0x13743d241a98352 0x1e4439986fb0436 0x8a420a8735033e 0x99411b8732882b) (w 0x1e461cf83a8846f 0x1db6003800b0ed9 0x5c23d1c39f0755 0x22d20d1c1a30356)) (q (w 0x3b430247a5812e 0x25c06b88ba8f4f 0x5c23dac4ad0f53 0x3a124c24f0492) (w 0x3e003800d0016 0x93e182840d08d9 0x16ba2bbc00b0aed 0x108c1d445af8016))) (q (q (w 0x1e9e3d3866a8f77 0x16a611485a90e85 0x86c203873302c1 0x8b435347c58226) (w 0x1f6617d839a8f93 0x212c200842d0cb5 0x1b8c0cf821c8cb7 0x21520cfc0f1046e)) (q (w 0x43c3bd423787f2 0x1b8e22783ca87f3 0x2b22acc57f0ab1 0xe1c3ec457f813a) (w 0x136c2198664870f 0x1154235477b89e6 0x71c08681708fbb 0x134a0e3c1e103ce)))) (q (q (q (w 0xf0a3f1c7430912 0x11c2096c441025a 0x9dc1de43c38e06 0x12f44674441885e) (w 0x8ac22986d08fcf 0x122c1dc46d1843a 0x1fe61c580ac8feb 0x67a3fdc5650f7d)) (q (w 0xa14151419f83fa 0x10140c447fd807e 0x12dc25d866e8313 0x200620284d28cdf) (w 0x18de14482870c6d 0x1bda032c06500e1 0x10d420e48078482 0x20a629780ac9043))) (q (q (w 0xcba416c75902e9 0x64437d43c7878e 0x164c2a4882c8df7 0xe7c08383a90b32) (w 0x10e4345482d8376 0x1dce07387728873 0x20ae10282291055 0x179a082c6290209)) (q (w 0xe4a2f3c1d30eae 0x10d43454757889a 0x14e0298062905f 0x1a9a031c22d0241) (w 0x20fe277883d886a 0xedc11682291149 0x20bc3964841876a 0x2116226846c9087))))))))) (q (q (q (q (q (q (q (q (w 0x137433287050e8a 0x9dc452887f09b6 0xe8421683b5076e 0x20bc234484787de) (w 0xee2417c71b0896 0x11ba13ec27d0236 0x1d1413b862305ee 0xede1db83b509b6)) (q (w 0xee632183e70d7d 0x1ecc4198491076d 0x159c36c43b7885a 0x11a421686d88acf) (w 0x2ac327844f07ce 0x87c1ea8745105e 0x1b1c1f186be8c47 0x19641f3863887c7))) (q (q (w 0xedc1f386d88cb3 0xf5441786af0c9e 0x187e30f841c905f 0x7c21dbc3ff076d) (w 0x94623b847304a2 0x1b1c34f83b70d7d 0x1c005858688e7 0x25c3d34851801a)) (q (w 0xedc35747a7813a 0x113c12748558db2 0x21f622780aa90c7 0x1d5a43fc8330e89) (w 0xbdc4224757851a 0x199414683ce908b 0x13ae24484db09d6 0x684440c44f02e1)))) (q (q (q (w 0x68621a849109ba 0x1fba443c4eb09e1 0x5c2445c44b089a 0xfd4355488f886a) (w 0x1134437489387e6 0x225621987ee90df 0x1eca3c8c3db0f21 0x10b4244848b114e)) (q (w 0x48c1c9489987fa 0x215e1f58856913b 0xac627684910561 0x2c22c0c581065d) (w 0x22c4297489f8086 0x40608081d49147 0x1102010c0210599 0xfd43ab41d587fe))) (q (q (w 0x11061ed8620859b 0x15ba2c2c4bb0b09 0x80c3cf456f8942 0x1d5e10287e28c43) (w 0x4ea3cfc4a11121 0xfd4437413b8996 0x54e24f81528fc7 0x1f321bdc30f06f5)) (q (w 0x9a414547cd8972 0x1f1610187c48517 0x10523bbc2030eed 0x12e409644158406) (w 0x6861f981a0825b 0x1dd2097c4bb025d 0x9a431b47758406 0x94625c825084d3))))) (q (q (q (q (w 0xbca215c3db0855 0x2043da42f387b6 0x20b61ed882c8c6f 0x5d21e3c4bb078d) (w 0xecc0124175820e 0xece0768774804b 0x1b423bac4a71059 0x137444746d1845e)) (q (w 0x88c416c4f109e6 0xbdc22a846c8447 0xf162cf83c490df 0x4fa294c5290a5d) (w 0xfd41668845031e 0x15642418544831f 0x1e32166c09d0976 0x1d8c0f242218442))) (q (q (w 0xf1c11981b90a82 0x2842c0877e8ab3 0x14a2c0c4bb06fe 0x1ba40e340538612) (w 0x190c1f086c08b3f 0x193c1f086e08ec7 0x136c3f187ee8eff 0x1224371488f8912)) (q (w 0x16fc1f085769123 0x119c1ad836308a2 0x53c3bf83050e46 0x215a0a7c42d07aa) (w 0x1b820bec3a102fa 0x1b02182c6d907b2 0x1f7c0b8435b8e62 0xf6435143638dd2)))) (q (q (q (w 0x62391c6a10dd3 0x5ac22782a9052e 0x3400382708033 0x1244278416b8016) (w 0xa5e1a0869e84e3 0x41c3a885950bcd 0x1c3638680ac8bcf 0x6fc04987f903b1)) (q (w 0xcce19980ac8127 0x18722e8c7510ba1 0x1302398c42d10ba 0x1f7e1f5842d02fa) (w 0x215e1ae83670aed 0x217606b823f0c19 0x1c82452c36b10ed 0x211c1a247218f42))) (q (q (w 0x1d442be81bc908f 0x1b220dec5310a5e 0xfd423f48a78f26 0x1aba23fc5e30de6) (w 0xfbc3b045e3867e 0x1bec13246f38742 0x1ca40c081208df7 0xd74407412182b2)) (q (w 0x6460c88170901f 0x11ba0d0c1a109e1 0x82411b48ab9042 0xc3c26a8346846f) (w 0x8542a7434786f2 0x20f445242118422 0x1356253869686f3 0x14bc34bc7030f7d)))))) (q (q (q (q (q (w 0x22e61b087209167 0x9aa45ec3430d3d 0xa0413f800b001a 0xae015828a84d7) (w 0x107213fc0f10df5 0x26c44f42818e92 0x3c41408146913f 0xdcc458414786d6)) (q (w 0x9fe117827e8503 0xdac11781a110ed 0x22fe29780b08343 0xcbc19883710055) (w 0x7ce04e81f28057 0xcc61ae83670b89 0x13b419384350041 0xb9c1ca84db062e))) (q (q (w 0x6dc1cd807300e2 0xfc3cc830b01e6 0xc4404f402186c2 0xdc60928768813f) (w 0xcaa051c0a30fd9 0x1afc21181070f16 0x1a6a1cac84b09da 0xe6e2f3863d00ee)) (q (w 0x10b435f81070751 0x20f427945c58846 0x1f4042851e8c7b 0x1d4426a407d8422) (w 0x1c4c444855d0186 0x2aa061c0a10376 0x203a108c2650326 0x22a41db451f90de)))) (q (q (q (w 0x1d14055851f085a 0xede1ff83b7043e 0x129c179845d02d1 0x1bda0b4c39f020e) (w 0x15a2179c6ef0a0e 0x2b2179c2f30a0a 0x1176040809d1166 0x2b228fc1290465)) (q (w 0x2740dd81290a52 0x15a63d088428a53 0x1da6056838b0f3d 0x22b23c5c8b10b61) (w 0x6ec1f081290ba6 0x1fb6083818a8ba7 0x75a421c3b70da9 0x14bc3a8857d119a))) (q (q (w 0x38c04080ad0a62 0x2b2454c1bb013a 0x11d40eb48a39146 0x1d442be832f0e1e) (w 0x22d4459c5310a5e 0x1aaa460c0970102 0x1aaa3afc75f081a 0x203c20e875f05ee)) (q (w 0x210a3afc82109e6 0x15f438786ab09aa 0x22d4298852f0ea2 0x25c0e7864b0102) (w 0x22ce45980ac9087 0x5f621683eb02f9 0x1e9425381070379 0x211c04b80810daa))))) (q (q (q (q (w 0x6f632581cf0652 0x40b180850c51 0x13e40c684470b4e 0xcbc16d802d08fa) (w 0x148c2e480d3065a 0x2dc05c87510a7a 0x22242ae85630aca 0xb60dd80a10e26)) (q (w 0x38c05682810a5d 0x19d404e80858102 0xdac31e40b7847e 0x58e11f86748173) (w 0x25c0c6c0811165 0xb6e1ec88548503 0x18da223c79d0add 0x169e16d861b0942))) (q (q (w 0x1dc228fc0a10a3d 0xd741b383991116 0x12241e7462986a6 0x1bfc142862909e2) (w 0x14bc29b857d0b22 0xfdc0da80d90f4a 0x9c409a8890879f 0x17fc1b5822309e2)) (q (w 0x1caa1e7c3f7079e 0x2e42ff80e308ba 0x412066c0cd0f92 0x20445d80810136) (w 0x128426885bd0a4e 0x1efc0b785628ee3 0x90433a816f8142 0x91c43085fb0c2e)))) (q (q (q (w 0x211e04085288f3b 0x14a604080e30a51 0x19ca444c51f0c7d 0x17e430a824102de) (w 0x143c12388610ad2 0x8f4111479d8f3a 0x1e942ff889186d6 0x16c429b851f0cf2)) (q (w 0x193c3bf84d10b7a 0xca41bb86e10942 0x21bc2a6477f8c36 0x8bc07b822309e2) (w 0x83c140454d86d6 0x10342a685ff0b4e 0x1dfc0da834501ba 0xe5c19483770c36))) (q (q (w 0x174a2d3c6e10e96 0x38c3b845d3813a 0x8bc05585ff030e 0x1dc634c86eb041e) (w 0x141417980cd0b4d 0x188c3b845a78f3a 0x69c2a646238c9e 0x18dc2ff836b0446)) (q (w 0xd141fa8623105e 0xbcc3a583970652 0x1e7430d85a70942 0x364140454d8a0a) (w 0x83c11785ff0503 0xddc30d854d079e 0x1414179874b0652 0x141406685a70f3a))))))) (q (q (q (q (q (q (w 0x2b2066c79d05e6 0x21bc29b829f0ab6 0x136c3c886650b32 0x69c25381070926) (w 0x88c36a84f10846 0xdac11780f710ee 0x25c06e85fb076e 0xca43258843068a)) (q (w 0xede1b981cf072e 0xf3e050876f0e25 0x83c117818d0bf5 0x63630b80dd012e) (w 0x88c278886f1061 0x5bc2fd836b01ee 0x10340c6875f0cea 0xca41db81b5068a))) (q (q (w 0xede30b8373072e 0xb61b980d90059 0x8bc07b888710ed 0x13aa2a6c3f506d6) (w 0x203c27984f10866 0x6f40da818d108a 0xd141fa854d0bf6 0xca430b83b70dba)) (q (w 0x1bdc1b9874b072e 0x17ec4548162831b 0x17ea0b1c20f045e 0x6340b180b9016e) (w 0xbcc06686f706e6 0x11b205bc79d0e96 0x147c2d840cd853a 0x1e2c0d24163834a)))) (q (q (q (w 0x19cc32484390da6 0xdd432e880d0c42 0x228a0c6c50f0c2a 0x19ca0dec615012e) (w 0x63403b81bd0482 0x17e430a80d906ea 0x143c05b88610ad2 0x58e0b18854831b)) (q (w 0x9c41b184890849 0x6f611487430462 0x1dc24f887b0db1 0x14bc2d880ad09a2) (w 0xb6c0b1864f1162 0x58e0508229095a 0x16c42b2857d115d 0x12b40d2829d8b7a))) (q (q (w 0x18a403b85a885b7 0x22c42978589015a 0xede0da83f70406 0x20cc23488c91101) (w 0x10b41d083eb10fe 0xedc32782db0db2 0x8a405081630dc2 0x198c01285ff01b2)) (q (w 0x159c24f88ba82c7 0x107430f8117090e 0x151c40e8077012e 0x17fc06c81630cf2) (w 0xbcc1bb861b004a 0xca4271818d0cc6 0x141425680b7072e 0x12b414e84d082c7))))) (q (q (q (q (w 0x94433f84d0831b 0xa7604e877284a3 0xede101810d03bd 0x1d6407d82bb02a1) (w 0x6942de85b10aca 0xedc32780fb8252 0x8e4121872f092a 0x8e633182290d4e)) (q (w 0x1a9c08b83250775 0x13043d98491092a 0x8a411c86d9085a 0x12541db42398cc6) (w 0xaee114883f0d4e 0x2743b9847f0d5d 0x193c0d285bd0a6e 0xd741b3888a864b))) (q (q (w 0xfac260887f08d2 0x1b8419286d9085a 0x198c15d82290472 0x8fc33c4239848e) (w 0x2dc12382f30472 0x58e0b1850f0a0a 0xc9c1a2840d0199 0x2dc39b865e819b)) (q (w 0xc3c155423982c6 0x118417785210ab2 0xe64023807700f2 0x162404c80b1015a) (w 0x19d4094851f0a5e 0x1b9434883df0482 0xd4c11480d906ea 0xaae32580970e4a)))) (q (q (q (w 0x2c42ef803f00d9 0x614458852f0ee6 0x19d417382df02f6 0x115c12087650876) (w 0xaac36e84c50872 0x17ec06c83750c96 0x1c941b3872d004a 0x25c11487e505aa)) (q (w 0x2dc0b1865f0dde 0x61417c840e8557 0x55c34584390272 0x13403086c502c2) (w 0x23c07a86930366 0x18843bb82030112 0x8a439687e50556 0x197c01283970472))) (q (q (w 0x6ce0b18617016e 0x34c222844300b9 0x14f42e484f90002 0xc4402380430092) (w 0x12d42b1856508fa 0x25c09487eb0b02 0x1b402784128003 0x203c17e80611156)) (q (w 0x1074118811702fe 0x23c07a8693036e 0x203440e85750112 0x1a441df80010cea) (w 0x1763258617004a 0x804407844f06c5 0x224c184884508da 0x1dcc2ef81b70d56)))))) (q (q (q (q (q (w 0x25c1ba88b10a5e 0xbf4226846a80c3 0x6f420e880f086a 0x1a4c0db813d0072) (w 0x132c044808f01ea 0x7e440681c50aea 0x17436e80610cea 0x3641ba83970c96)) (q (w 0xe601285fb0c2e 0x8a4407877b0e85 0x18602682bc80bb 0xbac34980350579) (w 0x6640cb81c90222 0x71c0f081e702ca 0x95a01ac2b5055a 0xaf406cc16502ce))) (q (q (w 0x2240478693009a 0xab415a82fd006a 0x1cd407a861f00ba 0x8a401c81b50406) (w 0x1d2c17983910dee 0x941cb83290366 0xd605b81630cbe 0x6dc0324039848e)) (q (w 0x2c42ef803f01d6 0x1aac29787050ee6 0xad404e81290466 0xe641a981bc80cb) (w 0x14dc11985910246 0xb743cc80b10a5e 0x27417682f705fa 0x4f641e846a81d7)))) (q (q (q (w 0x1194142889d0465 0x1dcc27784790a5e 0x1d142ef84dd0092 0x1134075813d036e) (w 0x19d404e80650dba 0xdcc32580e3047e 0x1bdc15d822900ba 0x17ec01a803905e6)) (q (w 0x2dc0b1865f004a 0xe62a8832a806b 0x176202ec8a90bd1 0x284444852f0ee6) (w 0x2de45485e480cb 0x17c2075c8a90bed 0xa042f6413d9152 0x4f6337813d0c0a))) (q (q (w 0x1a8c07280650ba9 0x1c4c2b1858d0732 0x1844423860080cb 0x1bc06f80650bca) (w 0x10e4208875304c2 0x2ac396818502f6 0xd0c25d868b048a 0x5bc2e7406590c2)) (q (w 0x37e06f839901ca 0x1b406a803f0161 0x14d42c680df00de 0x1be05087130ac6) (w 0x204458855109a9 0x1bc2f286010c1e 0xd4c21c81bb0686 0x2ac396818502f6))))) (q (q (q (q (w 0xe3c17382df0d16 0x21843b3835d0652 0x1be1cb824509b2 0x2041f285d10a61) (w 0x17b43368097116a 0x37e33986050c76 0x192007c16f001d 0x37c22b82e905c2)) (q (w 0x914055872d0846 0x19643082410872 0x1c005800f0c0d 0x194295400f801a) (w 0x37c007835300de 0x90421c872d0846 0x12a426c876706ba 0x19643082450156))) (q (q (w 0x180422b85290c21 0xdbc1ba852b0bca 0x37c25d800f00ca 0xd7425484390482) (w 0x1cb421184d90ece 0x3e12288610156 0x199c04e88b1117d 0x179422e860480cb)) (q (w 0x55c01f806506ea 0x126c0e680090282 0xe8c1a1831b01aa 0x3c10482370352) (w 0x1d9c396818102f6 0x8ec34584390156 0x218426c8241048a 0x15a4267871f097a)))) (q (q (q (w 0x94c0e64009806a 0x8cc01c400f849a 0x22a4094809d0bea 0x2201cc1bb00ba) (w 0xe40754009848e 0xca41bb820f045e 0x149c20f84d48073 0x1dd43c885990a92)) (q (w 0x6ec25383db020e 0x21f41c940658252 0x8cc1968123050a 0xb2037c0a10afa) (w 0x1b64016c5f50d9e 0xfcc03785510656 0xe402e80b7077e 0xddc22d820f045e))) (q (q (w 0x1a340dd84bb0652 0x18040b785e88073 0x606e800080bb 0xddc29485ff0bca) (w 0x1be34684bb0652 0x20445a838b09a9 0x2740dd85f1016f 0xb430740df8c12)) (q (w 0x1bc1a180df0db2 0xb634684bb00ba 0x88c31f840910dd 0x4307406f8aee) (w 0xca41bb80650db2 0xa2a000c68d0976 0x2b404c807b0106 0x37416a88b10a5e)))))))) (q (q (q (q (q (q (q (w 0x18443e785bf079e 0x136c3a2806f0002 0x21dc278842309ba 0xb41b581a101ee) (w 0xddc22d81e90072 0xd0c31f40018652 0xe62be870e805b 0x1e9404b852f016e)) (q (w 0xe601c852e80df 0x1be03783430be1 0xddc03783430c11 0xd0c350406f8652) (w 0x18ea037c02d00de 0x10743334099883a 0xdac43b84350686 0x1eca000c00100de))) (q (q (w 0x4f41da820f0922 0xd0c0ff8731063e 0xff444c885b06d6 0xddc000861d085a) (w 0x27445140018652 0x1e0c2f4808101c6 0x1fe426a406f8652 0x17c405bc08101c6)) (q (w 0x2142fa40df8686 0x1bc04e80df0db2 0x199a037c3790376 0x1be0378343047e) (w 0x11bc23482e1000d 0x1ecc1168263023a 0xc7c1da83bd0922 0x226442d835d06ce)))) (q (q (q (w 0x21630e842d07fa 0x1c74042806f0001 0x13ba000c009006a 0x4840ac872900c6) (w 0x1be1b5887880c7 0x8cc29788690be1 0x1abc1b98667013a 0x122403783430506)) (q (w 0x84406a8123119e 0x6d403181b50412 0x82446784890816 0x21618f83b480c7) (w 0x20a206fc42d0e32 0x37c03140e58466 0x82420588cf0916 0x160a031c3430ca6))) (q (q (w 0x136c13540eb8ff6 0x207bc84b0cb6 0x6004803500c6 0x4a4032845f02d1) (w 0x7c424083c480c7 0xd0c35740658a8a 0x2409ec0350243 0x55e1a186a88013)) (q (w 0x401a80090a0e 0xb3424280648003 0x439b813c8013 0x79c1d7841080cb) (w 0x3e439683210686 0x4f610282290e4a 0x3e409e83ed1099 0xd410282290e4a))))) (q (q (q (q (w 0xd403281210002 0x118c3d780f480cb 0x13bc41f872f086a 0x220c0f384950fa2) (w 0x1f5444d87450642 0x94376882b0442 0x37a09ec229040a 0x4f41fe885b0916)) (q (w 0x1942838157040a 0x1960008035072e 0x8a43ab83211105 0x81c20588cf091e) (w 0x37e01a80650002 0x65c16882c710bd 0x5c421d81550486 0x13741db81df0e66))) (q (q (w 0x1d0c27986fb092a 0x8a410387d31136 0x10141908756827b 0x12543ad416390f6) (w 0xc842cf888302ca 0x81c012813d06ce 0x37c11481630452 0xe5c01a800100ca)) (q (w 0x1afc3f686c08003 0xd632b86c90c86 0x1dc04081470bfd 0x134410585b30bce) (w 0x1b642b3868f06c2 0x1bdc331864f0d9a 0x186a032c5690e96 0x19aa06fc5ff0c6e)))) (q (q (q (w 0x2042f3413d8482 0x134413f85b30bfe 0x1b642b3868f06c2 0x1bdc331864f0d9a) (w 0x19603285690e96 0x149c057c0af0209 0x22b404085bd0a6e 0x83c055814f030e)) (q (w 0x12841b087ab0fbe 0x193c37586cd0bfe 0x1d2c37b86630d32 0x19421688a50872) (w 0x124c1ca40658002 0x16542de85270736 0x9cc1b641058b66 0x51e2498423064e))) (q (q (w 0x41410784f109e6 0x16cc2ca85e700ee 0x1284259800109a2 0x3040098074820b) (w 0x16841a380bb0a2a 0x10ac09582c1082e 0x1a04360803502a6 0x16cc2ca85370b6a)) (q (w 0x7b410a85b10eb2 0xee426885bd0a4e 0x190c35f81070966 0xd632b86c90942) (w 0xdc439c80a300f9 0x119a03ec4b30376 0xbdc1fa839d0b8a 0x19ac26583450fc6)))))) (q (q (q (q (q (w 0x7b401a844d00fa 0x16cc2b285270b2a 0xca427184d10b7a 0x1b0c34084b308b6) (w 0x41c36484a10772 0xb5432186570d7e 0xd741b385f30c6a 0xee4082835306d6)) (q (w 0x195c36486430d7e 0x18fa01ac0650002 0x1eec276407d867e 0xe6c19584930906) (w 0x28e083859506c2 0x83c3d5814709e1 0xd842f380770146 0x20405740a38b2a))) (q (q (w 0x8bc05585f5030e 0x2be34286cf041e 0x28c05788210f55 0x16f42d985370a4e) (w 0xcfc347865109a2 0x1f4105833f0d56 0x2be03284b3006a 0x2bc05dc33f0ca5)) (q (w 0x31406140af806a 0x30e1bf88c08183 0x83c11686a70c02 0x17404c40c58966) (w 0x1eac37d843501da 0xd8413f85e9018a 0x16cc29380a280bb 0x2661f384d10b7a)))) (q (q (q (w 0x23042fa40a38966 0x1a9c051860f06fe 0x8b4117820f0966 0x183c0b7866c8147) (w 0x3b420e80990bea 0x28c3d586fb086a 0xd84259868f04fe 0x8202ec05d114e)) (q (w 0x22ec0588077067e 0xca4301809701ae 0x16f429b85eb09ea 0x1b9a010c4b309a2) (w 0x9fc01080ed0f92 0x197c31c86590d1e 0x2bc01a836100ba 0x1a7a010c0650002))) (q (q (w 0x18d422a846b05ee 0x19aa01ac35d06ce 0xdfc444805d883a 0x28e353860c8133) (w 0xffc26885b10132 0x128421684b30562 0x1d8c360822d0cae 0x2ac3a2803502fa)) (q (w 0x1b24239842d043e 0xc9a01ac3a508b6 0x1f7204cc3bb07ae 0xbec10f80ab0e8a) (w 0x124c26d809904d6 0x1eac276822d0922 0x84216803506c2 0x21ca010c00100ca))))) (q (q (q (q (w 0xbec44b40358702 0x632032c26b08aa 0x28416d40998142 0xb6427b8150815f) (w 0x31633586430d82 0x1d6406287e30689 0x10cc31a84d10b62 0x13cc24484db03f2)) (q (w 0xca43a187d504e2 0x1afc24f83b9095a 0x1b2439b86cd0452 0x262082c0210002) (w 0x1d1c08f409986fe 0x8a40e2881d03f2 0x4ae06b80a2823f 0xbdc0c781b70579))) (q (q (w 0xfc024869f0bb6 0x31404e812b0162 0x17cc321811f0cd6 0x16f429b8635004a) (w 0x127c26885b10eb2 0x12b400083b90d7e 0x1dc04b80ac828f 0x8fc406885d0c1a)) (q (w 0x58e07080b0829f 0x53c06287e30d3d 0x59c39784890922 0x14dc3ac814702ca) (w 0x18d426885bd0b62 0x17cc082835d06ce 0x127c1dc84ad004a 0x8439b86cd0d7e)))) (q (q (q (w 0x11ca062c0010d92 0x3141d2845b0452 0x1aba062c0210002 0x1d641e886e1111e) (w 0x15cc26884490b62 0x127c2e582d5030e 0x144c1b287ef06c6 0x138c32786d90ace)) (q (w 0x47c392845b0002 0x136c11482710462 0xdfc0c641058e86 0x3b60768386828f) (w 0x11b41ea81470c02 0x27424f82fb08aa 0x15dc31d83630e8a 0x136c26e82310c8a))) (q (q (w 0x18f430341478e86 0x53e0058007001a 0x124c41183b1064d 0x1a6c1d641698e86) (w 0x5ee3a184930452 0x138c04c833f103d 0x18120bec36108b6 0x5f42f687a90c7a)) (q (w 0x16cc2ca817b00ee 0x9424f83e709a2 0x10cc0a387250e96 0x8c408f82290f56) (w 0x35c386414786c2 0x3b4307417b86fe 0x1dc0be847502f6 0x115423683d502d2))))))) (q (q (q (q (q (q (w 0xd8c3a2809d05f6 0x51c2fa866d0a3a 0x8c408f8025020a 0x136c26e87250e96) (w 0x1eac21983610e86 0x229c06280210452 0x19419340ed8002 0xc8c3e540658926)) (q (w 0x8c41b1806503ba 0x212c26084db085a 0x3141b0802101da 0x196055882c8043) (w 0xa7c0ca827b03ed 0xc9c06683450542 0x12b406140c582ca 0x13c42f9820f0146))) (q (q (w 0x1b34062849300de 0x5940da83290e42 0x28e364865700ca 0x38434f80530bb5) (w 0x1a7a029c76901aa 0x22ec31a83d510de 0x13c4095843309b6 0x1834029820f09e6)) (q (w 0x127c256809d02de 0x1740328165036a 0x195c03281650d7e 0xf54371835a80a7) (w 0x170433580990266 0x9c4410860d0912 0x2e4037808b010e 0x14c2f9822f10ee)))) (q (q (q (w 0x28c03b85690d9a 0x19436486bf093e 0xbf403085c080a7 0x10cc044808f0c6a) (w 0x13cc2d484db01ea 0x80c15d87430e6a 0x59402980250452 0x1072029c1b500ca)) (q (w 0x264335405d82ca 0xd6c422869e80c3 0x1fec2de408787aa 0x2e625688ad0147) (w 0x183405c823f0cd5 0x1afc24f86570c6e 0x18d4043836b0be6 0x40da836706ba))) (q (q (w 0x183430f80608187 0x30c39b82bb0d9a 0xd741b38635010e 0x127c01081b500a6) (w 0x14e00086c90d7e 0x1861ae83670c69 0x21ac0b8408781ee 0x124426e83f90346)) (q (w 0x2aa061c401085a 0x30c3d981b510d6 0x14c2168401010e 0x1342029c0210002) (w 0x1aba043c4ad0146 0x37a051c30510c6 0x21c33c823f033e 0x1eac26d8894810f))))) (q (q (q (q (w 0x21c33182290e86 0x22e436c849f0146 0x21e1b08065036a 0x115412782450d5d) (w 0xd8403281b5010e 0x2641218602810f 0x1e7a051c36100ca 0x2e405140c58102)) (q (w 0x199a05cc68f0147 0x17405c80cd867e 0x13c205cc36100ca 0x214400c84db04b2) (w 0xcfc1ea81650e46 0xf5411a83610652 0xd8403280b9036a 0x660108053010e))) (q (q (w 0x127c04c82c50e45 0x2c0a7824f04da 0x224047851d0b5e 0x122426d84330332) (w 0x1d0c3d5823d0b52 0x6d400c82290406 0x14c043836100ca 0xf5405140198042)) (q (w 0x11540da82fb08da 0x174333836100ca 0x115412780870d1e 0x2660da836100ca) (w 0x22ec199849f09ad 0xa1433384ad013a 0x77c1598155007a 0x65c03b8089011e)))) (q (q (q (w 0x64c054849501aa 0x1d0c20a823d0b52 0x26411482030576 0x1154236824f07aa) (w 0x194043801905f6 0x840da83610652 0x66029879300a6 0x6442580c301ed)) (q (w 0x66010805306c2 0xcaa010c7210d99 0x157429287510182 0xdbc30687130142) (w 0x131422b8765048e 0x41c0dd80630d82 0x1b34120866b095a 0x177201ec6c90a06))) (q (q (w 0x1614097812d0382 0x15942be875903e2 0x62c2de85b10212 0xe7c24f84ad09a2) (w 0xdbc0c640538252 0x1b0426284570eca 0x10ec0b9809d00a6 0x195c114872d0846)) (q (w 0x17cc3618681007a 0x1afc24f83e310c2 0x184120866b06ce 0x1b1c28186cd0042) (w 0x8600086c90032 0x183201ec2470c19 0x19ac1f18247088e 0x1b1c28186cd0482)))))) (q (q (q (q (w 0x14e00086c90032 0x1dc06a87a71175 0x14c32b86210eee 0x127c12080210c86) (w 0x1b3425683e30d7e 0x1b2400c86c70a06 0x27400440218002 0x1b3421c80208013)) (q (w 0x436486c70a06 0x14e45c80218032 0x178a004c1290011 0xcfc35440638a06) (w 0x8400c805300c6 0x14e34b85508033 0x6600c87930041 0x192010c7870f7d))) (q (q (w 0xa1415b405d80ba 0x2625b800880c7 0xd0400c80011179 0x15f403140018032) (w 0x48c29783930e06 0x27425d877d0162 0x18e1fa88448033 0x212c26084911081)) (q (w 0x38c2bf4087885a 0x28e02384028133 0x1e02054c0470fad 0x99c26a40b9808e) (w 0x30e04e88688183 0x37e20382790545 0x15f411983c10659 0x2f618b80bc81db)))) (q (q (q (w 0xcb207bc0811175 0x150a04dc09b0512 0xc426841058622 0x42609281268063) (w 0x1b2c08fc33f0d59 0xf2401d813e824b 0x25445d41278796 0x4b619f869c8257)) (q (w 0xc209fc3370002 0x13ca0a3c04901c2 0x5ea0a7c435045a 0x1af20aac4b3012e) (w 0x59635b82410a06 0x1ae40b2836100b9 0x17619b83410002 0x1d92085c0490215))) (q (w 0x740f54165898e 0x5a6000881a803b 0x228205ec35f0179 0x3120b7c457052a) (w 0x4405640c58432 0x17b8162 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(3,119860593524869),(4,3837386685926659776553),(5,119860593524871),(6,119860593524883),(7,1148516873039765650),(10,419247151880939454853230208444748456411142),(11,886396201694690895436865437737),(12,71939646596699983496609800),(14,36574359997418663059963926),(16,35062058772539289297633300),(18,16980025501),(21,56826890396707472139193784530286747652),(22,16711483432),(23,178128199131145),(24,36574359997418661516312584),(26,9408965510005369086171),(27,819750800968704151),(28,1265563178176503830),(30,140202765713438),(34,11363757363134139375652),(37,19948751844240868136501252),(41,169880385413173),(46,16980385975),(48,1139533865859792992),(49,1085494517682479280),(50,139104395952302),(55,16980590749),(58,10330518992784327770118),(62,15100870696),(63,1823994134915096582),(66,1062977070778040541),(67,9335137996365947961512),(72,8265145769249180598430),(73,35062058741003645136044051),(76,10330613578273650876436),(77,1540287703718486023),(79,12618104422856248451091),(81,15089828501748629823497),(84,1261030437799829509),(85,16980091054),(87,36573732709031619284246559),(91,30528955852337957107376150),(92,1261037035473600517),(93,15100969012),(94,140202430685341),(96,6247232244784786599469680049668102),(97,10330568524685056933917),(98,11363757365882650009629),(100,8117414155484147056661),(102,15100985398),(108,139650191958174),(111,8449545644995675234440),(114,28412966742131483441545236),(117,188572083085365),(118,124825465155388385798840342),(123,299617157098853686687310258198),(124,140204444549301),(125,4464575992130506776617),(126,1148554810352263390),(128,93091568025196665124528169),(130,1540295950055694355),(132,2150098843603716459575852614696964),(133,1261030437732663313),(143,16913277052),(144,17047691390),(146,16912449632),(147,609138438975003871658447847592),(149,299617157098853687786821902356),(150,15101247574),(151,108211478896886720403791879),(157,8892375605650314944687),(158,140202765713462),(159,2072801),(163,299617157098853680090039091217),(165,8265123243004034801777),(167,139104395952301),(168,36573806527536961952342057),(169,4464575992129231691817),(170,4685864852971864694804),(171,16712073328),(174,342311508388257798),(177,1261023840058875912),(178,1148557009174118615),(180,1116962534630105175),(181,124809201172684),(182,1396172515172605993),(183,9408884439714182652111),(184,12483674284),(186,7261835529744121302002566739337220),(189,153933775552517),(196,136904567087273),(197,544994935452770340),(198,36574286156393677282795542),(200,12483698860),(205,8265123243004034752625),(210,1693419987123232809),(214,1139543209225412768),(227,6936804533563708219540),(233,1387141674136010772),(234,1085493418036633764),(237,1026920227353051177),(245,170427993604118),(249,100066162040855),(250,75264709141079201391853767),(269,125906632220841),(270,12685000861),(281,15237433991081509568534),(283,16711999657),(292,12282331295),(293,17114259628),(296,299617156877492785292129910806),(298,17114169503),(301,1860038328989442086),(307,342311506240749574),(308,262474421489161483201370275844),(310,109411205955716),(311,116008275722372),(314,178125984538628),(318,8560320698774204096645),(321,136905372393641),(325,3763487110841554223108),(331,16711745632),(334,10330613578273650974737),(339,1513271053555212304),(340,8892371076208741654664),(343,112709740839044),(345,113809252466820),(348,120406322233476),(350,4422080338314117699579800034803847),(353,130567973429475023482552332),(357,136354877857879),(359,1148557008033128636),(365,36573732709031619284246550),(370,8892393620597372477639),(377,139654621692001),(390,138546787041310),(393,1261055728110698504),(394,881451091183166767883663024196),(406,1540282755446259734),(408,1139532215585505332),(409,3468379737510031573012),(424,9408852908469007302810),(429,8486529217774857560160),(444,139104395452573),(445,1540295949854367775),(446,122407650373614628820762655),(453,2531609),(457,1071984270166769830),(467,170427993604127),(473,1085491217402503327),(475,846776247694762153),(481,227057003323414),(483,28412966863738020437475350),(486,1148554810352246968),(504,1031445275041407124),(509,8523301086745796616327),(524,139654890127481),(525,140204644991030),(526,1499308),(528,9408924972109151125670),(540,17114833125),(542,1135037413527748780),(544,13134545706772720951337),(556,77078245480486929828659406),(568,170432154492950),(573,1044961022799282309),(588,1022418282630906004),(600,1148550411634647238),(608,1139543212245614780),(614,7932928714643804045462),(618,11363649242107862130708),(651,3481897),(652,277330608654923736974124138512),(653,1787965337157812228),(655,124825391327875843876003871),(656,1842008532686258180),(657,3514711),(659,3547445),(662,1148550411634450633),(665,163279624388616),(666,3514649),(667,3547417),(670,3514655),(671,136905774579814),(676,3547433),(677,9298240002412830990441),(679,1819512527466643500),(681,828761849185280148),(687,3449143),(690,3547447),(692,17114833137),(695,1693419987324559413),(696,36574359997418663060062239),(700,13429788193594314162225),(702,3383639),(703,1261055728110796820),(707,109960961769604),(709,15348127970173423058976),(710,3514721),(711,1134987379439861884),(714,3416421),(715,3481957),(717,9297870650066969813079),(718,3481959),(722,1143994578694602878),(725,1080944183911415920),(726,963850593599782998),(731,12685058222),(736,1008886589873487968),(737,3416445),(739,9372081014208897974367),(745,36574359938862522055434281),(747,3969690553638714945877731433676775144420655140),(759,36573732709031619284246566),(773,138554572218465),(777,98967322140813),(783,139100503318697),(786,9408924972659309617328),(787,139651399524449),(789,1144052852139696225),(790,139654889152609),(791,136353804632183),(792,1144037459044016224),(793,1135030259923492960),(794,1008926177124515936),(803,1148550411634647206),(813,9335137994716076343465),(818,1117012568181407864),(824,1085497268072390852),(830,8449437547607555735699),(833,9408924974860010840240),(835,9408924974859943280809),(836,138553766912117),(837,2089132),(838,67),(841,1116972980930379896),(851,1409183),(858,9076870068535266394247),(872,77077913376036608451936413),(877,76171219038349435975893196),(884,1035937873579024485),(889,127008962584740),(893,1139531664621764768),(894,436896997308620808),(895,1540284404713701407),(896,7261870196598804012851693875413014),(897,3383607),(898,9150670547930928717944),(899,4353679328514165358612),(900,1396214298694836255),(901,140203706269907),(903,1540282755446104086),(904,1396180759362314262),(905,1396163716932083743),(906,140204713058509),(907,11363716799950764785693),(909,17114734769),(910,16711581748),(911,12080578612),(912,17114833116),(913,1035953272043544681),(914,140204712886453),(915,2548021),(917,8456159262),(921,12483698857),(923,140204713058485),(924,11363739315200122454036),(925,139104060145843),(926,788217905451991176),(927,103366442524819),(928,109413554888838),(929,139104999932085),(930,16174760113),(931,846777897163571333),(932,8744747577974843482260),(934,1148550408480137376),(935,1139511872942506132),(936,3416373),(938,8892375579807966331016),(940,3383655),(942,1044934630963486856),(944,1044961022799585444),(945,8486511172590022500448),(946,1148557009711120606),(947,139104999932078),(949,631425591254555267487008948396),(950,1135026966690889852),(953,1261061224729329681),(955,140199880630432),(956,1148556451766525975),(958,247718872373968904),(962,140204644991006),(964,1085493417432424617),(966,8412562077158187901096),(967,1085498367650930864),(968,107598678076772488547999780),(970,136905372786872),(971,828761848849629332),(972,109960826789897),(973,103915996954748),(976,17114833085),(977,107598678058758090038738980),(978,1261055727976570909),(982,8301971677009279041672),(984,1035937873579024425),(986,36574286156389825233788948),(987,846777897163456533),(988,1144050653183541345),(990,1067447680156934276),(991,170430141227061),(992,981902380337037398),(993,1085468677414166688),(994,1031434827734524040),(995,11474397260544529956884),(998,1396172513025105961),(1002,76472970796818191319736488),(1004,8892344075504718569632),(1005,103366375415972),(1008,1261038134381240328),(1009,9076883578784056991945),(1011,1148554810351878313),(1012,16644759672),(1016,17047412862),(1017,1396180759362289695),(1018,1112516666678870180),(1019,140204376522782),(1022,8560226109437797523465),(1023,12282405021),(1024,1121531562514907305),(1025,103366375415956),(1026,16913195132),(1027,136351723798648),(1028,224305472905220),(1029,103915996545052),(1030,139100503318676),(1032,36574359997418661516328968),(1033,178126320082948),(1034,9408924972660920287408),(1035,107598678076773038438522948),(1036,140204713017525),(1042,138546921832478),(1043,138550008856700),(1050,10920940921525859852293),(1051,9297974246605583335548),(1052,138549136441468),(1053,11437512780695877238815),(1060,1085470876638642321),(1061,1139548160853319900),(1063,8892375604549595537584),(1064,119860593524936),(1065,120960977502356),(1067,1139532215585407016),(1068,15237542081323005001750),(1069,1121531563320582328),(1072,17114833053),(1074,3088695),(1075,9224480049372071608498),(1078,1855549574849921128),(1080,9408884439714182586569),(1081,1148555360108077278),(1082,70126147096801536703266948),(1087,1139543212245352625),(1090,1396180759362314271),(1094,11363757332347545362452),(1096,139104395649181),(1097,132506789404792),(1103,1261055727171272711),(1107,16643981408),(1110,1693419988264484917),(1114,1261037034802487318),(1115,1468229559052197894),(1117,36574359997418661516328980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f618481b100e5 0x12fc1d083ed0791 0x12c401d864682ff 0x40610b81008077) (w 0x46e08d849908f5 0x1d52010c1bb0041 0x16dc0e341878816 0x432a418f8406)) (q (w 0x67e1f084d0832b 0x18d20d0c5030d25 0xcf40a541a38682 0x68415c82af0566) (w 0x16941c1819a8297 0xae415782b30296 0x29a0cdc33b0d26 0x66c19a82470482))) (q (q (w 0x9b40a585a5098e 0x14340d140a784de 0x42c785090cca 0xabc15980a70f82) (w 0x437a40a78572 0x66e04a87728297 0x68603d81070125 0x532090c1210ded)) (q (w 0xb8c035414d8a66 0x7fc42d41a380e6 0x142c37c41a98986 0xcfc28586cc8367) (w 0x8640e941bd8d5e 0xd3405f41c78102 0x40de86f8817f 0x4863f881210d7a)))) (q (q (q (w 0x6f6227829b0725 0xc24149804f0545 0x14fc0fa817e809f 0x3bc424417f8742) (w 0x7060e08108839b 0x21fa0e9c2ff109d 0x19c2055c1a70156 0x142c33041a7885e)) (q (w 0x7b6218867083bb 0x5920fac5050cad 0x37a0b2c451071a 0x197206fc051051e) (w 0x1414287866302ca 0xcdc0fa865e83ef 0x137c22c41f58676 0x1d9c0cc87648403))) (q (q (w 0x5e40c8419989b2 0x4c13a4179841a 0x64604481e48027 0x1f6a103c0a70b55) (w 0x83620e85b7022e 0x7b2107c61305a5 0x227c28d41ed84f2 0xfb40bf40a98152)) (q (w 0x1861b0806082ff 0xeda0bfc3bf02fd 0x12ec04f4211844a 0x46e047811a813f) (w 0x74a0c3c209030d 0xfd402741d387fe 0x83611e820c809f 0x67a10ac4bb0ba5))))) (q (q (q (q (w 0x1294080419f8956 0x5d60dd81748203 0x942049c07b0125 0x128407b42178972) (w 0x39604e80e481ef 0x87e36f83d90dad 0x88632683e90de1 0x756217820f03a9)) (q (w 0xd20d3c277034d 0xf9c326403589be 0x86438b420f8dae 0x43264223894a) (w 0x137c0d3876c845b 0x13540418174845f 0x167428b855d0ea2 0x8c60f881758ac2))) (q (q (w 0x16c42b287590e01 0xf84094819f0b7a 0xdd441242358956 0x11d423b83c706e6) (w 0x86c39981588473 0x20e2126c2030226 0x93e04e818d06e6 0x198412684010c15)) (q (w 0x72128c4a10d12 0x8e604e84af0472 0x944127859b0319 0x193404e82390246) (w 0x93e19f86ca831b 0x5f207bc0e301ed 0x10c4345417d80aa 0x95e0da868704a3)))) (q (q (q (w 0x216212cc29d0bc1 0x182c365426388ea 0x1b2c258862a84d7 0x1ab4107833f0536) (w 0x19341f086df0442 0x219c262862a84e3 0x214c2c7834b0392 0x9e41d0827d0e82)) (q (w 0x95437c427b862e 0x9561ba83730c32 0x25c33b82490c31 0x20412a8333013a) (w 0xfc41af85fd01c6 0x9ec330811d0046 0xa3435d876d062e 0x4941518339050a))) (q (q (w 0x7b40d3804f04e2 0x83c1ea86f304f2 0x1ab418483e10dbe 0x3a027c64d0442) (w 0x4744338619000a 0xa1413d83170dfa 0xec258822f0eda 0x1bcc1d08871098a)) (q (w 0x178402481a703da 0x19341f086df009e 0xf54110820f0d5a 0x138418b8866800b) (w 0x1f8c0b8876d0396 0x7b41d084cb0276 0x14315400f834e 0x1aea002c6ad049e)))))) (q (q (q (q (q (w 0x1635680050672 0x1be419f85050d95 0xd7c1f8404f8962 0x47407b80230bfa) (w 0xc5c365827b0cc2 0x19dc3b6809d067e 0x1bcc0f6800f034e 0xa3414986bb095a)) (q (w 0x3e002804f0522 0x13e007833f04d5 0x2ca07bc1c50999 0x10f2051c0ad0146) (w 0x1c7a059c18505a2 0xcc4390413b8a16 0x198c09d866103ee 0x4a09dc71f03ea))) (q (q (w 0x99c03a80a30ad6 0x6c3b04013913e 0x9a203ac49710ea 0x1bfc04b810502f6) (w 0xcb2051c37501ba 0x4ec0ca41cb812e 0x1c7432f865703ba 0x6560c287bc8277)) (q (w 0x7760da83f71029 0x80205dc0bb0275 0xb2402b413b856a 0x5e40cb873d00e2) (w 0x1d1202bc5b7044a 0x6d411480ab0f1a 0x2ae26087d480e3 0x5e634e833f0d61)))) (q (q (q (w 0x1f620fac6b70a1e 0xfac09341f7870a 0x49e262844b0742 0x1ac428585690d75) (w 0x5e2096c1f5025a 0x4b609686bd0a0a 0x7aa0bcc2290175 0x16f42b2809d0246)) (q (w 0x93420386ac83eb 0x425684d103ea 0x163c044867c83eb 0x46c12681610066) (w 0x86c39981f507aa 0x44e10180010226 0x16dc0c7873f106d 0x4d40de411b8406))) (q (q (w 0x6d41fd811b0552 0xf5410f854b0d5a 0x63436541358406 0x50c089833f026a) (w 0x84420e41138002 0x40898677038a 0x1a24203824c8227 0x435680010226)) (q (w 0x1b2c1d984188227 0xca437c85c706e6 0x4d4268418d8002 0x91c0c641bd8d12) (w 0x1ed42d8861904b6 0x4d434484ad037a 0x63c04685fd00ee 0x64c08941358002))))) (q (q (q (q (w 0xcc3e286ac831b 0x40c6811b026a 0x46a09ac1130246 0x4d433b8131026e) (w 0x1ed2089c0010226 0x1be4186815508ea 0x16dc40180770482 0x1433b87ff0bfa)) (q (w 0x22604488368237 0x46e33b823d0235 0x1bd4098c3430d59 0x1b2a08dc11b026b) (w 0x8340aac1db066e 0x193433b811b0d76 0x14bc1e188ba8237 0x274257809901c6))) (q (q (w 0x16ec23884d0831b 0x63e29785350e06 0x201435d818d0249 0x6f604685fd00ee) (w 0x1a9a0c7c4af031d 0x186402f83070f5a 0x35c01f86ad0bc2 0x63c2bf831301c2)) (q (w 0x17e04e818d0d96 0xfc39e801f00ad 0x63c08580b10bc2 0x25412e879b044e) (w 0x1a9c30c880b01ae 0x19340f081e30aa6 0x46c0de80050236 0x45c0aa401f800a)))) (q (q (q (w 0x90c35385b703ce 0x45c0f340578652 0x38612186a70b6e 0x1b2c2f080f30f2d) (w 0x171c1ba810b0d16 0x55635d80e10c32 0x1dc046805f0bf9 0x11d4344832f02aa)) (q (w 0x1c0c29185b109a2 0x2740f7818f0ac6 0x17e25788050d76 0x27430c80570d75) (w 0xcba02bc1ef0fe6 0x254402812d02aa 0x11d434480e10c32 0x14d429185b109a2))) (q (q (w 0x22402b85630e06 0x193400f81b900be 0x7e08d84af000a 0xeac1d482c10025) (w 0x13e1f7804e8027 0x16e40f8847709a1 0x5242a085170e06 0x4a411c4057895e)) (q (w 0x514009405f8d96 0x42a070c48103e2 0x18642f08095031e 0x9d20a4c0e901de) (w 0xa2c1d5856b054a 0xcb40a284810a42 0x17bc0a8832f013e 0x11c021809d095e))))))) (q (q (q (q (q (q (w 0x1ab40be85e08087 0x63c058819b007e 0x91c30c809501ba 0x1bc428286f90d16) (w 0x1b2c28785fd0292 0x47c002864d0236 0x5160948216813f 0x2c440882630a5d)) (q (w 0x16542be80428293 0x1a240d285b30b62 0x524356804f0dae 0x14326869506ea) (w 0x17a021c095095e 0x17e35d86ad067e 0x17c36f80430249 0x186406b88050d76))) (q (q (w 0x27c08d80050c9a 0xac24280e08087 0x159429b85950afa 0x16cc2d8804700f2) (w 0x69440888bb0b7a 0x1ab402786d70d12 0x1b7c08f86cb01c6 0x1a5435d805f013a)) (q (w 0x46c25780050c9a 0x141441c402b813e 0x10c01583370d96 0xc8437d402b826a) (w 0x702021c2290e9e 0x140435640478386 0xd04021869f009f 0x10e102874d0d5e)))) (q (q (q (w 0x17e114807104c9 0x2ec0ab83430085 0x1c61c4813a8087 0xe6204fc1290461) (w 0x5d43e640d785e2 0x90431340e18376 0x46e0ff81ad0d5a 0x5fa08fc33b0d39)) (q (w 0x94423441258896 0x47a09ac3fd0e36 0x88c2ab85350132 0x6ec10e85f10102) (w 0x32c1af88508133 0x17c403b80550606 0x1df411180ad0f32 0x25423787510a6a))) (q (q (w 0x10c42ae856301ba 0x91c34587cd0c12 0x114c228809904be 0x4943518129026a) (w 0x6ec35083cd07fa 0x1abc31f811b0cce 0x1641b780d28133 0x37404a806b01fa)) (q (w 0x38430480550d46 0xfc0db82470d16 0x182406e87e080b3 0x182202cc059048e) (w 0x1abc0cd806b848e 0x91c1d3860881a7 0x11403d80830212 0x1d442af84d50202))))) (q (q (q (q (w 0x176402c85390a76 0x6ec352867b01a6 0x16608386af094a 0x91c16f80910e91) (w 0x205407e84690676 0x224c225871b0ed6 0x11403b80170d46 0x1d443ac84d50202)) (q (w 0x133c02c85310a5e 0x129427181bb072e 0x5e08383a50d5e 0x17c405b809500d5) (w 0x14043578099002e 0x46c33381bb0c7e 0x5e021834302ae 0x824021c7e70c4d))) (q (q (w 0x5e1a18157002e 0x1663568001023d 0xd0c14b8343002e 0x1ae1a18296802f) (w 0x20e31f8107038d 0x50204cc2830ccd 0x56401980d38326 0x6ec0ec80ff030e)) (q (w 0x82414182370cce 0x386040840b036a 0x155c29a80c3023d 0x129c07080990187) (w 0x10b4042409981aa 0x30c11186ad1096 0x199c244848b0376 0x26435081891002)))) (q (q (q (w 0x216104840b01aa 0x1be269848900dd 0x1a7c03780430d59 0x102c04285f101e2) (w 0x3bc3cc40438412 0x14d411180b10be2 0x7c42ae85630ea2 0x3540dd809d0252)) (q (w 0xdec2eb406f896e 0x1d442ca857d008a 0x14c42978287033a 0x25c3b986fd029a) (w 0x3bc30485d90f32 0x129433d80d501d2 0x116083839f096e 0x155c2cb85350025))) (q (q (w 0x1142f880830aaa 0xf541cf81070342 0x130c0d484d30d42 0x1a74351806f0cce) (w 0xd0419d87950d3e 0x10c31f867b01aa 0x5c1308017094a 0x13a009c34300b2)) (q (w 0x10e1a0869f0002 0x205a022c12901c9 0xa9c28c8427057e 0x1e405483990af6) (w 0x17c407a835700ce 0x128c352867b01aa 0x13e34f860906ea 0x13c14e80ef0bb1)))))) (q (q (q (q (q (w 0xa1c29785890b26 0x4a4004825b008a 0x18241ba82410cce 0xf5435687950d46) (w 0xf34350863f01f2 0x1cdc3f383410d3e 0xd0c02180d50d5e 0x4c05d8205002e)) (q (w 0xd0c02186af048e 0x4e1a1811e8013 0x5e0ab80098012 0x10e0dd84b9013d) (w 0x11600083390d6d 0x114305833f0d8d 0x11600b86ef0d52 0x13e1ba80970291))) (q (q (w 0x1aca033c1f90175 0x1aba037c4ad0956 0x17435684fd0482 0x8a4055405d867e) (w 0x7a041c1f90c3e 0x18ca00fc6bb0226 0x1b32042c05d0a0a 0x9040d940998482)) (q (w 0x176042805d0132 0x17440683210105 0x20e022805d8176 0x4b2042c3390259) (w 0x435840998002 0x2ae160815c813f 0xbe0c5802f0f45 0x560eb807b0029)))) (q (q (q (w 0x2ea061c527038d 0x436540e183b6 0x2fe05f80c681d3 0x10f2063c45b002d) (w 0x7240c840f18306 0x7bc02381ea81f3 0x1c13740478d1a 0x115c1c6876481fb)) (q (w 0x9601280ba8203 0x3f2046c08d0175 0xd0c02c40fd8016 0x1ac286801680b3) (w 0x4009405980b2 0x2b41c5888c80d7 0x20410c80208213 0x44e42b84f08043))) (q (q (w 0x44a08dc2270175 0x193426c87a102ca 0x192c287850b0c92 0x142c1164113805a) (w 0xb432581130c82 0x1d1c05d41138c9e 0x496257812a823f 0x2ea095c43108dd)) (q (w 0x1f432141358f6e 0x1c9c06241138226 0x1414089413b910a 0x192a03ec07d0c86) (w 0x2ea016c07d005a 0x43405d407d8392 0x44e0ef80ba821b 0x2ea0a4c2250175))))) (q (q (q (q (w 0x79c05d414d83ca 0x23e04780ba82a3 0x2ea0aac2030175 0x7ec05d41118222) (w 0x5760e280ba82af 0x82a08bc1170175 0x73c08e4175839e 0x5f63ae80ba823b)) (q (w 0x2ea0bfc7c30175 0x1d3405d41838e4a 0x6263a180ba830f 0x2ea0c6c1cf10e9) (w 0x9f405d418f8eee 0x64e39f80ba8323 0x2ea0cdc1cf03a9 0x73c03a40f781ee))) (q (q (w 0x17e02f80ba80eb 0x2ea00fc01f0175 0x22405d40f981f2 0x67640c80ba8113) (w 0x13ea015c02b0175 0x2ee26384df0712 0x59c11580bf0195 0x10bc1ff83b4817f)) (q (w 0x2ac3d1416784ee 0xf6424f83a90e72 0x2435c40ab873e 0x9a004c6b7025a) (w 0x9e08c83bb030a 0x4820d0c0010d71 0xbdc06f41a58a0a 0xc6407e818d04de)))) (q (q (q (w 0x19da06fc3ff04f2 0x18c436541a98a16 0x12740a341ad8c5a 0x17cc2ed86430ec6) (w 0x142c01541478d96 0x13c10a872a8057 0x178400286df0092 0xb4282850b0056)) (q (w 0x1782002c06f025a 0xce400280e70a16 0x1619c80990612 0xa6400284b10349) (w 0x14140008826800b 0x9e40028789025a 0x3f2002c3390a16 0x17ca027c319062e))) (q (q (w 0x1dc04083f106be 0x39e34581ac8133 0xce404f82790f12 0x18320d9c33f000a) (w 0x51c01880bd01b6 0x190c02486cb093a 0x58a018c7630bb6 0xd7c33585f3013a)) (q (w 0x1dc04c83f10106 0x67c2de85370062 0x116c0d684b10d82 0x1ac425686350532) (w 0xce404f86cb093a 0xc242ed86430092 0xbfc17b804f000a 0x422002c1b3067e)))))))) (q (q (q (q (q (q (q (w 0x27c0734031813a 0x9e43c4833f0672 0xffc38d86248107 0x19ac12586308133) (w 0x1f8c05ec6c1042a 0x1d40b380fd004e 0xc6418b831d031a 0xffc13c848d092e)) (q (w 0xce404f86cb0d62 0x9e19f80830c86 0x6c151828d0179 0xffc13c8431023a) (w 0x1b2c0418643000a 0xcfc19c86b1013e 0x6c17282a280eb 0x11ba00dc3ff04f2))) (q (q (w 0x1d400d811d035e 0x6e041800507fe 0x67c2f980c30b79 0x69c0cd86c106d2) (w 0x1b2c24e800504f2 0x20c3218339013e 0x6bc0954075867e 0xd7c1f8808b023a)) (q (w 0x16f429381c70be6 0x141ff86c1033e 0x9c0418643093a 0x18d419c809f0d96) (w 0x6c19f80ff00ea 0x13f443986cc8117 0x8c1f883490696 0x18d404581ed023a)))) (q (q (q (w 0x1b2c07f801b00ea 0xcfc0418339013e 0x92c0d6401b804e 0xffc13c83bd0862) (w 0x1b0435882150cd6 0x20c321801b0de6 0x6e19f8339013e 0x124426f81670c69)) (q (w 0x9e00d805c8047 0x4a42de856503d5 0x27432186c1033e 0x9b403e849a80bb) (w 0xec2588191009e 0x8c02e83a1034e 0xffc013866b0132 0x27c365849d0d62))) (q (q (w 0x6c041833f0672 0x10c408b83bc8037 0x8d43fe80568047 0x1b043b1809d0252) (w 0x132426280ff0cd6 0x1ac4002801b0fea 0xce404f86cb093a 0xffc19f80830c86)) (q (w 0x27c365863104f2 0x1b7a00dc33f0672 0x142c015800f042a 0x6c1ff8001005a) (w 0x1a2a007c339025a 0x6b413c800f0f12 0x3e0428001067e 0x11ba013c31701bd))))) (q (q (q (q (w 0x40d4402b82ee 0x3c00d83390cd2 0x10c401583bc801f 0x92c00283ff04f2) (w 0x1600d81a5001e 0x1a2c007c1690ded 0x8c19f86c90037 0xd0c35c827907fe)) (q (w 0x682011c0050672 0xae19c8343000a 0x9e41de84310035 0x1ae419f86c907fe) (w 0x15e1a180050672 0x9042fd80210ce9 0x5dc237870506be 0x15c00784a50862))) (q (q (w 0x1ae4011802b0dea 0x1419f86c90672 0xc2010c3ff0686 0xae07182190102) (w 0x1b2400780210d15 0x1419c86b9067e 0x196c04340218686 0x6ec02981d88063)) (q (w 0x1dc252841d0cea 0x1ae40e9802707e2 0xc437a80ff0672 0xd0c00283ff0042) (w 0x45413c87890046 0x9040074027836a 0x6ec3e387cc801f 0x1b74252800f0cea)))) (q (q (q (w 0x4741f881ed00ee 0x1ae419f86c9031a 0xc437a80ff0672 0x8c13c83ff0042) (w 0x141a180270c96 0x8408c801a8043 0x1435c833f0d92 0x1ae2010c3390686)) (q (w 0xce419f86c90036 0xffc01083bd0862 0x16002834304f2 0x1ae400dc50d0295) (w 0x8e00d86c88043 0x1bba010c3390041 0x8c35c401b8036 0x143778339067e))) (q (q (w 0xc619f86c8804f 0x2022029c37b0145 0x58401640578a42 0x5e4167818280bb) (w 0x1f60a4868a80eb 0x2a041c43108d5 0x21ca043c36706ba 0x18d41c6816f0922)) (q (w 0x1a1c0ee83f7058e 0x22e22580bb0e36 0x124419a803707a5 0x21cc38582450482) (w 0x1314225838d052a 0x18d4296869e806f 0x112c05d808b006e 0xfc06a8018806f)))))) (q (q (q (q (q (w 0x19ac345817d031e 0x3242f9408b8482 0x12b409d80db01ca 0x48c04f86cb0d62) (w 0x148c19682850842 0xb404587110ac6 0x183405084ad05b6 0x2cc120866b0d62)) (q (w 0x11a41d2809f01e2 0x176c02c86c90896 0xdbc1fa88150612 0xd3c01b82470122) (w 0x18c31a84df10e6 0xde34f852d0e36 0xdc35f8257024d 0x8ca01bc2450482))) (q (q (w 0x164317408b8142 0x2194456409183d2 0x42d64099910a 0x163c2b482068143) (w 0x4fc28285c08147 0x28e05185a50b1e 0x28c332833b0141 0x163c15782b30572)) (q (w 0x28e206802c8143 0x1c42059c50502d1 0x131c03840bb895e 0x2f6262810080e3) (w 0x14a061c4af0ae1 0x6ac0164053896e 0x396086802c81bf 0xb2073c1b50059)))) (q (q (q (w 0xfdc01640fd8802 0x4260fe802c8203 0xb2086c1550059 0x144016404d809a) (w 0x446088802c80a3 0xb208ac1570059 0x4e401641178266 0x43e087802c8233)) (q (w 0xb208ec1370059 0x57c016412782b2 0xb60ad802c8257 0x282099c14302e9) (w 0x39c09540a18a16 0x28605085c0826f 0x286050833f0b0d 0x29c05080170d25))) (q (q (w 0x29e086801e8143 0x41c07380a300b9 0x3fc00286d7003e 0x19dc091808a803f) (w 0x39c0518109005a 0x41c03386768273 0x3fc00f813902da 0x414290856b005e)) (q (w 0x22ec01f80110136 0x1a5406e83751022 0x16f42b286d7012e 0x16c42be85b30b2a) (w 0x1a241df821f09a2 0x12dc19486ad000a 0x37c087802c8023 0xbe0848136803f))))) (q (q (q (q (w 0x1aa2033c1810d05 0x11ba082c6ad0a12 0xc0421780e701fa 0xf9c41a80568213) (w 0x1ec0df81d880af 0x142401b86c6826f 0xa4c08c83928273 0x4ee21b846a8233)) (q (w 0x13a209fc0df00b9 0x16542e183a903a2 0x50e240847d08ea 0xf7436380050d3d) (w 0x6b409c86c106b6 0x1a7c04280010d96 0x91c04c860c810b 0x266120866b095e))) (q (q (w 0x2f404c80610311 0x140c36684d9010a 0x1b1c28486cb013e 0x1594384811280c3) (w 0x13440a285bd021a 0x60421f849f012a 0x1a2c3b286bf0cd6 0x18d41c684390482)) (q (w 0x131c0ce807502f2 0x12ac04f82470c1a 0x22d443085f280eb 0x14dc120866b012a) (w 0x12ac03a88ad0b7a 0x183403086c100e2 0x1b2c366809f048e 0x21436385090a06)))) (q (q (q (w 0x27c19c869e80c3 0x17cc122821c80e3 0x16f4293807d018a 0x1274120866b09a2) (w 0xdc36084ab0d96 0x1594255871080eb 0xf204cc56f0b7a 0x1b0404c803d812a)) (q (w 0x4d40924095806e 0x1a2c06a860d01ca 0x2660868187048e 0xf409484ab0039) (w 0x1b0424e80950132 0x1b2c03a813d006e 0xde0a4841c803b 0x6b4042801d00c1))) (q (q (w 0xd740cc401d80e2 0x53a01ec4c70712 0x1c54006868b06ba 0x1a030c1650142) (w 0x1840b2803d0e2a 0x2a01ec001025a 0x1c5404381990712 0x4b401e8165098e)) (q (w 0x394345403d8002 0xb407f80aa80c3 0x28c08e802e805b 0x48c41d402f80a2) (w 0x1654123802d0c32 0x16f42d985650a4e 0x39c01483d90ade 0x12bc36b80510146))))))) (q (q (q (q (q (q (w 0xb601786770376 0xbe051844b0231 0x1b7c0168339014d 0x172016c005005e) (w 0x45c019817101ca 0xce1ba808a805f 0xb6285802d0d59 0x5ac1c480af0011)) (q (w 0x91c1b782df0c32 0x1e3c248867710e6 0x112c40a86b50482 0xec36b871b098a) (w 0xec1fa86ac8077 0x1c607d841a8077 0x1ab203ac50b0f09 0x21e36b8085800a))) (q (q (w 0x148402b85a30af1 0x149c16080b9026e 0x16f40c585370a92 0x3740a9819f020e) (w 0xa434a832901c2 0x22014c49f074a 0x1d4043802900e2 0x143c016803b0dbe)) (q (w 0xa600e803d0a16 0x3ec30c82530ced 0x1ab400286d70022 0xc2412c86768023) (w 0x14b41fa86db0482 0x14dc00886df0896 0x1a241f384d10b7a 0x12b435680050dae)))) (q (q (q (w 0x142c01e850f0012 0xf42858805003a 0x142c3564009803a 0x21410f40118146) (w 0xee2858778805b 0x4ac02e806701a5 0x37429a80b1007e 0x91c38886190ac6)) (q (w 0x19dc25780e70d16 0x18c00640578482 0x1ab410f80bf06be 0x1e3c21881850e92) (w 0x7c10f405d88d2 0xfc02e844b0282 0x30c29a85fd0162 0x18642b180770102))) (q (q (w 0x91413087110e0e 0x1284073868b048e 0x90433b81bb095e 0x7c06e8784803f) (w 0x90433b803b00ae 0xf401480090022 0x542008c01d0a16 0x1f400fc10d00c2)) (q (w 0xa428580110112 0x48400e803d0012 0x143c022801d0a0a 0xcdc0964009803a) (w 0x11ba008c0090002 0x7607e843101be 0x22014c3370011 0x44082403b867e))))) (q (q (q (q (w 0x3400580a0807b 0x1efc0664007800e 0x2426885bd0aca 0x1284014812d00de) (w 0xdf402d854e8017 0x36c16180d1019e 0x176410984e509ce 0x128400a86a50c12)) (q (w 0x2c4067804100d2 0x2d430485d901b6 0x14d429e835906a2 0x1c02782730ea2) (w 0xef42ae85630aca 0x2ec17682fb0616 0x424087801d0862 0x1c8c37481bb013a))) (q (q (w 0x2c1ea8667005a 0x1a34345824702e6 0x4b40048011007a 0xbc093400b8052) (w 0xf5404e88ba801b 0x23c0508667001a 0x7c07c80d500ee 0x8ec0a480e502fe)) (q (w 0x434053849d0d16 0xf400880e70016 0x2e014806f025a 0x1ab4381849d10d9) (w 0x274351812903d6 0x1bc00587b10cce 0x2e0088029025a 0x20543c782fb000d)))) (q (q (q (w 0x112c01a810101ce 0x56180813a801b 0x3cc3cc81f31021 0x3c4099826501aa) (w 0x20c096862f07aa 0xbec19b881508d6 0x112c01a8011000e 0x1a2c0d78247001a)) (q (w 0xf426780090016 0xc840fb400d8942 0x1254089814d04c2 0x52423588730302) (w 0x1c00682fb070a 0x112c34581af002a 0xf4004800b006a 0x13f435640098482))) (q (q (w 0xec00480110d5e 0x47405280f68013 0x39409f400b822a 0x461ae8006801b) (w 0x5637a85010d91 0x1a00ec501100d 0x1ee200fc36906be 0xcec3f44029848e)) (q (w 0xbe0a586b8805b 0x6c35c4035805a 0xd1200dc8a7005a 0x52a01dc02d072e) (w 0xb435c86750056 0xde401486f4807b 0xc400d803d0bf6 0x1ae2014c23f0d56)))))) (q (q (q (q (q (w 0x1c0c389403d801e 0xbc42c540418a5e 0xd54213804b0286 0x3b4029812f065e) (w 0x2c41ba857d0eb2 0x104056807b02f6 0x12a027c0dd012e 0x14c04d835501ae)) (q (w 0x25c0bd80b106ea 0x13c2c480eb01ba 0xd402080ad00f6 0x1b9434880050daa) (w 0x185c06e80970036 0xb2c36e803b0052 0x19d201ac02d0d72 0xd60168035007a))) (q (q (w 0x21cc1a780c90e0d 0x11a400f818509be 0x18943b586d10cca 0x17ec002852d0896) (w 0x18bc280802b0dee 0x185c06e80970cea 0x39c01d80a30052 0xd400086f50036)) (q (w 0x1bd400e802d0d72 0x7601686b90002 0x25c05b80390f49 0x109c060403586ea) (w 0x11043c8809b0e1e 0x14bc3a885950afa 0xe608384a70a62 0x3bc03980550839)))) (q (q (q (w 0xfc2ef8309036e 0x1bd401c80b10216 0x24c01a85fb1122 0x129c02181070cea) (w 0x6c36e80050daa 0x185c1ba80dd012e 0xec01686b90052 0x12400c4035803a)) (q (w 0x112c36881cd0bbe 0x1bdc2fd80050e36 0x19d409985010056 0x74014861701ba) (w 0x1bd400d803b1126 0xb435c80350002 0xc401686b9001e 0xdd43fb40018d56))) (q (q (w 0x602c8000800b 0x1a007c50d0089 0xd9c00840078606 0x600480008023) (w 0x6c406581a3003d 0x9c355401980aa 0x7619d801b8012 0x7600e8009005d)) (q (w 0x7600e806b0262 0x7200fc0c70035 0x6a007c01f001e 0x3c00d82970686) (w 0x6e06e87f6801f 0x54200ec0010225 0x4046401f8002 0xa6000808e804f))))) (q (q (q (q (w 0x5e2015c00102b9 0x4070402d8002 0xc6000811e805f 0x9201ac0010311) (w 0x40c940258002 0xee000805e8073 0x43201ec0010235 0x408840418002)) (q (w 0x12600080e48087 0x32025c00100f9 0x4005400d8002 0x600080368017) (w 0x1a01bc0090d91 0x282003c06d05fa 0x7a018c0390062 0x4018401f8086))) (q (q (w 0x6020802b0016 0xe40508029003d 0x10d439d801c8017 0xb402086a70092) (w 0x560048014803b 0xbf415e401f804a 0x46008836706ba 0x65c26d8195000d)) (q (w 0x44032803509e6 0x2c06c8003009a 0x39c020802d0002 0x7401d80f5003a) (w 0x13d4020801f05e6 0x5400486b90d92 0x3c00486c9005e 0x5c05980018026)))) (q (q (q (w 0x3a400040038a0e 0xc01b40018006 0x600084ff002e 0xd0400486ab067e) (w 0xa1421040018002 0x400486f68007 0x144006868a800f 0x104051804b0016)) (q (w 0x1c02280090d56 0x2401086aa800f 0x244534007800e 0x482003c059000e) (w 0x3c017400b8002 0x64345400d800e 0x2c42ef803f01de 0x6c013809d053a))) (q (q (w 0x1b72008c007007a 0x72c001c1230006 0x14bc2be825b0a3e 0x91c00286170022) (w 0x1442002c0070686 0xfd43b540018002 0x147c2c94011801e 0x40c00886dd0f22)) (q (w 0x128c27181730852 0x4600780070daa 0xb5c17a83db0629 0xe6424088b71026) (w 0x148c2c681cb065e 0x11c2ae85630b2a 0x24437283750022 0x177c0db809d0652))))))))) (q (q (q (w 0x1c36a84a30af6 0x41ab87f7001e 0x14842e6856b0ada 0x2b403c807f0152) (w 0x27414e889f02f6 0xd0c00285fb01c6 0x1bfa000c0070016 0xdd4019851f0006)) (q (w 0x14bc3fb80070afa 0xd0c006868d0002 0x1141a186750016 0xd0c36440018012) (w 0x2c12080090002 0x2400b86aa8003 0xc19f80010007 0x3c01780368003))) (w 0x240114003800e 0x1aac19f80010006 0x590012 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h36 h64 h81 h95 h96 h106 h108 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1429,Z2686,Z3963⟩,⟨(R u12 Z471 12),(R u106 Z1758 106),(R u57 Z2926 57),Z4085⟩,⟨Z894,Z2051,(R u64 Z3267 64),Z894⟩,⟨(R u85 Z1109 85),Z2411,Z3722,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1533,(R u101 (R u85 Z2746 85) 101),Z3985⟩,⟨Z531,(R u108 Z1859 108),(R u57 Z2950 57),(R Z4106 u36 36)⟩,⟨(R Z934 u81 81),(R u108 (R u106 Z2156 106) 108),Z3327,(R Z934 u81 81)⟩,⟨Z1214,(R u121 Z2516 121),Z3810,Z1214⟩⟩,⟨⟨(R u12 Z146 12),(R u96 (R u95 Z1586 95) 96),Z2813,Z4024⟩,⟨Z674,(R u37 Z1911 37),(R u121 Z3028 121),Z4134⟩,⟨(R Z988 u81 81),(R u108 (R u106 Z2261 106) 108),Z3508,(R Z988 u81 81)⟩,⟨(R u57 Z1248 57),Z2604,Z3868,(R u57 Z1248 57)⟩⟩,⟨⟨Z333,(R u96 (R u95 Z1638 95) 96),(R u64 Z2879 64),Z4048⟩,⟨(R u12 Z788 12),(R u101 Z1987 101),(R u121 Z3150 121),Z4153⟩,⟨Z1041,(R u106 Z2367 106),Z3577,Z1041⟩,⟨(R Z1337 u122 122),Z2656,Z3916,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1438 96),Z2690,(R Z3969 u36 36)⟩,⟨(R u106 Z495 106),Z1785,(R u121 Z2935 121),Z4090⟩,⟨Z899,Z2056,(R u64 Z3275 64),Z899⟩,⟨(R u21 Z1130 21),Z2420,Z3758,(R u21 Z1130 21)⟩⟩,⟨⟨Z88,(R u96 Z1539 96),Z2771,Z3999⟩,⟨(R Z561 u76 76),(R u37 Z1879 37),(R u57 Z3000 57),(R Z4110 u36 36)⟩,⟨Z945,Z2170,Z3341,Z945⟩,⟨(R u96 Z1219 96),Z2563,Z3830,(R u96 Z1219 96)⟩⟩,⟨⟨(R u12 Z158 12),(R u95 Z1591 95),Z2830,Z4030⟩,⟨Z722,(R u101 Z1935 101),(R u121 Z3038 121),Z4138⟩,⟨(R Z1013 u28 28),(R u101 Z2304 101),Z3515,(R Z1013 u28 28)⟩,⟨(R u121 Z1271 121),Z2641,Z3886,(R u121 Z1271 121)⟩⟩,⟨⟨Z354,(R u37 (R u1 Z1672 1) 37),(R Z2907 u128 128),Z4055⟩,⟨(R u96 Z806 96),(R u101 Z2000 101),Z3183,Z4159⟩,⟨(R u85 Z1064 85),(R u106 Z2373 106),Z3639,(R u85 Z1064 85)⟩,⟨Z1341,Z2665,Z3943,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1506,Z2696,Z3974⟩,⟨(R u12 Z515 12),Z1799,(R u121 Z2939 121),Z4097⟩,⟨Z923,(R u57 Z2080 57),(R u64 (R Z3286 u32 32) 64),Z923⟩,⟨(R u95 (R u85 Z1157 85) 95),Z2431,Z3764,(R u95 (R u85 Z1157 85) 95)⟩⟩,⟨⟨(R u1 Z103 1),Z1544,Z2792,Z4009⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u101 Z1892 101),(R u57 Z3010 57),Z4124⟩,⟨Z967,(R Z2194 u44 44),Z3433,Z967⟩,⟨Z1224,Z2583,Z3858,Z1224⟩⟩,⟨⟨Z177,(R u95 Z1597 95),Z2840,Z4037⟩,⟨(R Z747 u31 31),(R u101 Z1941 101),(R (R Z3076 u28 28) u44 44),Z4143⟩,⟨Z1028,Z2325,Z3563,Z1028⟩,⟨Z1305,Z2645,Z3897,Z1305⟩⟩,⟨⟨Z404,(R u101 (R u65 Z1704 65) 101),(R u57 Z2914 57),Z4060⟩,⟨(R u96 Z819 96),Z2026,(R (R Z3207 u122 122) u128 128),Z4163⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2387,Z3665,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R Z1365 u28 28),Z2677,(R Z3949 u36 36),(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1519,(R u37 (R u21 Z2716 21) 37),Z3979⟩,⟨(R u12 Z520 12),(R u108 Z1849 108),(R u121 Z2943 121),Z4101⟩,⟨Z928,(R u121 (R u106 Z2100 106) 121),Z3319,Z928⟩,⟨(R u95 (R u85 Z1170 85) 95),(R Z2457 u44 44),Z3783,(R u95 (R u85 Z1170 85) 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u95 Z1582 95) 96),Z2797,Z4017⟩,⟨Z621,(R u101 Z1898 101),(R u57 Z3014 57),Z4130⟩,⟨Z972,(R u108 (R u106 Z2251 106) 108),Z3462,Z972⟩,⟨Z1235,(R Z2591 u122 122),Z3862,Z1235⟩⟩,⟨⟨Z300,(R u96 (R u95 Z1633 95) 96),Z2855,Z4042⟩,⟨Z781,(R u37 Z1970 37),(R u121 Z3132 121),Z4147⟩,⟨Z1037,(R u106 Z2356 106),Z3570,Z1037⟩,⟨(R Z1312 u28 28),Z2649,(R Z3906 u36 36),(R Z1312 u28 28)⟩⟩,⟨⟨(R u12 Z460 12),(R u106 Z1752 106),(R u57 Z2921 57),Z4064⟩,⟨(R u21 (R u1 Z842 1) 21),Z2044,(R Z3237 u31 31),Z4167⟩,⟨(R u85 Z1104 85),Z2394,Z3689,(R u85 Z1104 85)⟩,⟨(R u96 Z1421 96),Z2682,Z3957,(R u96 Z1421 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1431 96),Z2687,Z3964⟩,⟨(R u12 Z473 12),Z1761,(R u57 Z2927 57),Z4086⟩,⟨Z896,Z2053,(R u64 Z3269 64),Z896⟩,⟨(R u85 Z1111 85),Z2414,Z3724,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1536,Z2753,Z3990⟩,⟨Z532,Z1867,(R u57 Z2951 57),(R Z4107 u36 36)⟩,⟨Z936,(R u108 (R u106 Z2158 106) 108),Z3328,Z936⟩,⟨Z1215,(R Z2537 u81 81),Z3817,Z1215⟩⟩,⟨⟨(R u12 Z149 12),(R u96 (R u95 Z1587 95) 96),Z2823,Z4025⟩,⟨Z677,Z1931,(R u121 Z3029 121),Z4135⟩,⟨Z989,(R u108 (R u106 Z2263 106) 108),Z3509,Z989⟩,⟨(R u57 Z1251 57),Z2616,Z3874,(R u57 Z1251 57)⟩⟩,⟨⟨Z334,(R u96 Z1643 96),Z2897,Z4049⟩,⟨(R u12 Z790 12),(R u101 Z1988 101),Z3158,Z4155⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2369,Z3578,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1338 u122 122),Z2658,Z3917,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1444 u76 76),Z2691,Z3971⟩,⟨(R u106 Z503 106),(R Z1788 u36 36),(R u121 Z2936 121),Z4092⟩,⟨Z906,Z2057,(R u64 Z3276 64),Z906⟩,⟨(R u21 Z1133 21),Z2424,Z3759,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1540 96),Z2777,Z4001⟩,⟨(R Z563 u76 76),(R u37 (R Z1888 u5 5) 37),(R u57 Z3001 57),(R Z4111 u36 36)⟩,⟨Z946,Z2188,Z3351,Z946⟩,⟨Z1221,Z2565,Z3835,Z1221⟩⟩,⟨⟨(R Z164 u36 36),(R u95 Z1592 95),Z2837,Z4031⟩,⟨Z723,(R u101 Z1937 101),(R u121 Z3040 121),Z4139⟩,⟨(R Z1014 u28 28),(R u101 Z2310 101),Z3519,(R Z1014 u28 28)⟩,⟨(R u121 Z1274 121),Z2642,Z3887,(R u121 Z1274 121)⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1692 65) 101),(R Z2909 u128 128),Z4056⟩,⟨(R u96 Z811 96),Z2009,Z3192,Z4160⟩,⟨(R u85 Z1066 85),(R u106 Z2374 106),Z3641,(R u85 Z1066 85)⟩,⟨(R (R Z1362 u28 28) u31 31),Z2674,Z3944,(R (R Z1362 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1507,Z2697,Z3976⟩,⟨(R u12 Z516 12),Z1801,(R u121 Z2940 121),Z4098⟩,⟨Z924,(R u57 Z2083 57),(R u64 (R Z3288 u32 32) 64),Z924⟩,⟨(R u95 (R u85 Z1166 85) 95),Z2433,Z3775,(R u95 (R u85 Z1166 85) 95)⟩⟩,⟨⟨(R u65 Z117 65),Z1545,Z2793,Z4011⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u101 Z1894 101),(R u57 Z3011 57),Z4126⟩,⟨Z968,(R Z2195 u44 44),Z3436,Z968⟩,⟨(R u96 Z1225 96),Z2586,Z3859,(R u96 Z1225 96)⟩⟩,⟨⟨Z186,(R u95 Z1598 95),Z2841,(R Z4038 u36 36)⟩,⟨(R Z749 u31 31),Z1957,(R (R Z3100 u122 122) u128 128),Z4144⟩,⟨Z1030,Z2329,Z3564,Z1030⟩,⟨(R Z1309 u28 28),Z2646,Z3898,(R Z1309 u28 28)⟩⟩,⟨⟨Z405,Z1712,(R u57 Z2916 57),Z4061⟩,⟨(R u96 Z823 96),Z2031,(R (R Z3210 u122 122) u128 128),Z4164⟩,⟨Z1076,Z2388,Z3668,Z1076⟩,⟨(R (R Z1366 u28 28) u31 31),Z2678,Z3952,(R (R Z1366 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1527 96),(R u101 (R u85 Z2736 85) 101),Z3980⟩,⟨(R u12 Z521 12),(R u108 Z1853 108),(R (R u121 Z2945 121) u122 122),Z4102⟩,⟨Z929,(R u108 (R u106 Z2144 106) 108),Z3321,Z929⟩,⟨Z1182,(R Z2485 u128 128),Z3784,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u95 Z1583 95) 96),Z2802,Z4018⟩,⟨Z625,(R u101 Z1901 101),(R u57 Z3015 57),Z4131⟩,⟨Z980,(R u108 (R u106 Z2252 106) 108),Z3463,Z980⟩,⟨(R u57 Z1239 57),(R Z2592 u122 122),Z3863,(R u57 Z1239 57)⟩⟩,⟨⟨Z308,(R u96 (R u95 Z1634 95) 96),Z2859,Z4045⟩,⟨(R u12 Z782 12),(R u37 Z1971 37),(R u121 Z3137 121),Z4149⟩,⟨Z1038,Z2358,Z3572,Z1038⟩,⟨(R Z1314 u28 28),Z2651,Z3909,(R Z1314 u28 28)⟩⟩,⟨⟨(R u12 Z462 12),(R u106 Z1753 106),(R u57 Z2922 57),(R Z4079 u36 36)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2045,(R Z3258 u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1106 85),Z2395,Z3691,(R u85 Z1106 85)⟩,⟨Z1422,Z2683,Z3958,Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1433 96),Z2688,Z3965⟩,⟨Z476,Z1765,(R u57 Z2928 57),Z4087⟩,⟨Z897,Z2054,(R u64 Z3270 64),Z897⟩,⟨(R u85 Z1112 85),Z2416,Z3737,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1537 96),Z2768,(R Z3993 u36 36)⟩,⟨Z558,(R u37 Z1873 37),(R u57 Z2953 57),(R Z4108 u36 36)⟩,⟨Z941,(R u106 Z2161 106),Z3331,Z941⟩,⟨(R u96 Z1216 96),Z2541,Z3818,(R u96 Z1216 96)⟩⟩,⟨⟨(R u12 Z152 12),(R u96 (R u95 Z1588 95) 96),Z2824,Z4026⟩,⟨Z683,(R u101 Z1932 101),(R u121 Z3036 121),Z4136⟩,⟨Z992,(R u108 (R Z2274 u76 76) 108),Z3512,Z992⟩,⟨(R u121 Z1265 121),Z2618,Z3875,(R u121 Z1265 121)⟩⟩,⟨⟨Z335,(R (R u96 Z1658 96) u128 128),Z2898,Z4052⟩,⟨Z792,(R u101 Z1996 101),(R u64 Z3173 64),Z4156⟩,⟨(R u85 Z1060 85),Z2371,Z3579,(R u85 Z1060 85)⟩,⟨(R Z1339 u122 122),Z2660,Z3940,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u95 (R u85 Z1475 85) 95),Z2692,Z3972⟩,⟨(R u106 Z504 106),Z1797,(R u121 Z2937 121),Z4095⟩,⟨Z920,Z2059,(R u64 Z3278 64),Z920⟩,⟨(R u21 Z1145 21),Z2425,Z3762,(R u21 Z1145 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1541 96),Z2790,Z4003⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u101 Z1889 101),(R u57 Z3002 57),(R Z4112 u36 36)⟩,⟨Z954,(R Z2192 u44 44),Z3384,Z954⟩,⟨(R u96 Z1222 96),Z2567,Z3841,(R u96 Z1222 96)⟩⟩,⟨⟨Z173,(R u95 Z1595 95),Z2838,Z4032⟩,⟨Z724,(R u101 Z1938 101),(R u121 Z3041 121),Z4140⟩,⟨(R Z1015 u28 28),(R u101 Z2311 101),Z3521,(R Z1015 u28 28)⟩,⟨(R Z1282 u81 81),Z2643,Z3891,(R Z1282 u81 81)⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1698 65) 101),(R Z2910 u128 128),Z4057⟩,⟨(R u96 Z813 96),Z2011,(R (R Z3205 u122 122) u128 128),Z4161⟩,⟨(R u85 Z1068 85),Z2375,Z3651,(R u85 Z1068 85)⟩,⟨(R (R Z1363 u28 28) u31 31),Z2675,Z3945,(R (R Z1363 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1517,Z2700,Z3977⟩,⟨(R u12 Z518 12),Z1808,(R u121 Z2941 121),Z4099⟩,⟨Z925,(R u121 (R u106 Z2093 106) 121),Z3317,Z925⟩,⟨(R u85 Z1168 85),Z2434,Z3776,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1546,Z2794,Z4013⟩,⟨Z618,(R u101 Z1895 101),(R u57 Z3012 57),Z4128⟩,⟨Z969,Z2222,Z3437,Z969⟩,⟨(R u96 Z1226 96),(R Z2588 u122 122),Z3860,(R u96 Z1226 96)⟩⟩,⟨⟨Z287,(R u95 Z1599 95),Z2842,Z4040⟩,⟨Z777,Z1958,(R u57 Z3117 57),Z4145⟩,⟨Z1031,Z2343,Z3568,Z1031⟩,⟨(R Z1310 u28 28),Z2647,Z3900,(R Z1310 u28 28)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1734 u36 36) u42 42),(R u57 Z2917 57),Z4062⟩,⟨(R Z825 u76 76),(R Z2034 u36 36),Z3211,Z4165⟩,⟨(R u21 Z1080 21),Z2389,Z3670,(R u21 Z1080 21)⟩,⟨(R u95 Z1372 95),Z2679,Z3953,(R u95 Z1372 95)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1529 96),(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R u12 Z522 12),(R u108 Z1855 108),(R u57 Z2947 57),(R Z4104 u36 36)⟩,⟨(R Z930 u81 81),(R u108 (R u106 Z2147 106) 108),Z3322,(R Z930 u81 81)⟩,⟨Z1188,Z2488,Z3789,Z1188⟩⟩,⟨⟨Z139,(R u96 (R u95 Z1584 95) 96),Z2804,Z4021⟩,⟨Z648,(R u101 (R Z1904 u69 69) 101),(R u121 Z3026 121),Z4132⟩,⟨Z982,(R u108 Z2255 108),Z3465,Z982⟩,⟨(R u57 Z1242 57),(R Z2593 u122 122),Z3864,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z323 u5 5),(R u96 (R u95 Z1635 95) 96),(R u64 Z2861 64),Z4046⟩,⟨(R u12 Z784 12),(R u101 Z1985 101),(R u121 Z3138 121),Z4151⟩,⟨Z1039,(R u106 Z2361 106),Z3574,Z1039⟩,⟨Z1331,Z2652,Z3913,Z1331⟩⟩,⟨⟨Z465,Z1754,(R u57 Z2924 57),(R Z4080 u36 36)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2047,(R u64 Z3265 64),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1107 85),Z2400,Z3716,(R u85 Z1107 85)⟩,⟨(R u96 Z1425 96),Z2684,Z3959,(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1435,Z2689,Z3968⟩,⟨(R u106 Z492 106),Z1782,(R u57 Z2929 57),Z4088⟩,⟨Z898,Z2055,(R u64 Z3272 64),Z898⟩,⟨Z1129,Z2417,Z3756,Z1129⟩⟩,⟨⟨Z87,(R u96 Z1538 96),Z2770,Z3997⟩,⟨(R Z559 u76 76),(R u37 Z1875 37),(R u57 Z2955 57),(R Z4109 u36 36)⟩,⟨Z944,(R (R u106 Z2168 106) u122 122),Z3339,Z944⟩,⟨(R u96 Z1217 96),Z2562,Z3820,(R u96 Z1217 96)⟩⟩,⟨⟨(R u12 Z155 12),(R u96 (R u95 Z1589 95) 96),Z2829,Z4029⟩,⟨Z718,(R u101 Z1934 101),(R u121 Z3037 121),Z4137⟩,⟨(R Z1011 u28 28),Z2299,Z3514,(R Z1011 u28 28)⟩,⟨(R u121 Z1268 121),Z2630,Z3881,(R u121 Z1268 121)⟩⟩,⟨⟨Z353,(R u37 (R u1 Z1666 1) 37),(R Z2906 u128 128),(R Z4053 u36 36)⟩,⟨(R u12 Z795 12),(R u101 Z1999 101),(R u64 Z3174 64),Z4157⟩,⟨(R u85 Z1062 85),(R u106 Z2372 106),Z3635,(R u85 Z1062 85)⟩,⟨(R Z1340 u122 122),Z2662,Z3941,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1500,Z2694,Z3973⟩,⟨(R u106 Z505 106),Z1798,(R u121 Z2938 121),Z4096⟩,⟨Z922,(R u57 Z2076 57),(R u64 Z3281 64),Z922⟩,⟨(R u85 Z1156 85),Z2430,Z3763,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1542 96),Z2791,Z4006⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1890 101),(R u57 Z3003 57),(R Z4113 u36 36)⟩,⟨Z956,(R Z2193 u44 44),Z3432,Z956⟩,⟨(R u96 Z1223 96),Z2580,Z3854,(R u96 Z1223 96)⟩⟩,⟨⟨Z174,(R u95 Z1596 95),Z2839,Z4033⟩,⟨(R Z745 u31 31),(R u101 Z1939 101),Z3052,Z4142⟩,⟨Z1026,(R u101 Z2317 101),Z3524,Z1026⟩,⟨Z1288,Z2644,Z3896,Z1288⟩⟩,⟨⟨Z403,(R u101 (R u65 Z1703 65) 101),(R Z2911 u128 128),Z4058⟩,⟨(R u96 Z817 96),Z2025,(R (R Z3206 u122 122) u128 128),Z4162⟩,⟨(R u85 Z1073 85),Z2382,Z3661,(R u85 Z1073 85)⟩,⟨(R (R Z1364 u28 28) u31 31),Z2676,Z3948,(R (R Z1364 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1518,(R u37 (R u21 Z2710 21) 37),Z3978⟩,⟨(R u12 Z519 12),Z1813,(R u121 Z2942 121),Z4100⟩,⟨Z927,(R u121 (R u106 Z2096 106) 121),Z3318,Z927⟩,⟨(R u95 (R u85 Z1169 85) 95),Z2435,Z3780,(R u95 (R u85 Z1169 85) 95)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u95 Z1580 95) 96),Z2795,Z4015⟩,⟨Z619,(R u101 Z1896 101),(R u57 Z3013 57),Z4129⟩,⟨Z970,(R u108 (R u106 Z2250 106) 108),Z3439,Z970⟩,⟨(R u96 Z1228 96),(R Z2589 u122 122),Z3861,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z298 u69 69),(R u95 Z1605 95),Z2849,Z4041⟩,⟨(R u12 Z778 12),(R u37 Z1959 37),(R u57 Z3124 57),Z4146⟩,⟨Z1036,Z2345,Z3569,Z1036⟩,⟨(R Z1311 u28 28),Z2648,Z3905,(R Z1311 u28 28)⟩⟩,⟨⟨Z459,Z1750,(R u57 Z2918 57),Z4063⟩,⟨(R u21 (R u1 Z836 1) 21),Z2043,(R u64 Z3219 64),Z4166⟩,⟨(R u85 Z1103 85),Z2392,Z3679,(R u85 Z1103 85)⟩,⟨Z1391,Z2680,Z3954,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1530 96),(R u101 (R u85 Z2745 85) 101),Z3983⟩,⟨Z528,(R u108 Z1858 108),(R u57 Z2948 57),(R Z4105 u36 36)⟩,⟨(R Z932 u81 81),(R u108 (R u106 Z2154 106) 108),Z3325,(R Z932 u81 81)⟩,⟨(R u96 Z1213 96),(R u57 Z2490 57),Z3792,(R u96 Z1213 96)⟩⟩,⟨⟨Z141,(R u96 (R u95 Z1585 95) 96),Z2806,(R Z4022 u36 36)⟩,⟨(R Z670 u69 69),(R u37 Z1906 37),(R u121 Z3027 121),Z4133⟩,⟨(R Z983 u81 81),(R u108 (R u106 Z2260 106) 108),Z3495,(R Z983 u81 81)⟩,⟨(R u57 Z1245 57),Z2594,Z3866,(R u57 Z1245 57)⟩⟩,⟨⟨Z331,(R u96 (R u95 Z1637 95) 96),(R u64 Z2874 64),Z4047⟩,⟨Z786,(R u101 Z1986 101),(R u121 Z3143 121),Z4152⟩,⟨Z1040,(R u106 Z2362 106),Z3575,Z1040⟩,⟨(R Z1336 u122 122),Z2654,Z3915,(R Z1336 u122 122)⟩⟩,⟨⟨(R u12 Z470 12),(R u106 Z1755 106),(R u57 Z2925 57),Z4084⟩,⟨Z883,Z2049,(R u64 Z3266 64),Z883⟩,⟨(R u85 Z1108 85),Z2401,Z3721,(R u85 Z1108 85)⟩,⟨(R u96 Z1427 96),Z2685,Z3960,(R u96 Z1427 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
