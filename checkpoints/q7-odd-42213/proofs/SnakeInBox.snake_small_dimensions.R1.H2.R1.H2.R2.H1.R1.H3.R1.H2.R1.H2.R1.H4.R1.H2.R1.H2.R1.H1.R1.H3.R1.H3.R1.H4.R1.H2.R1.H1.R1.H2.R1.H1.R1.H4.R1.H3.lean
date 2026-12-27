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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 745551) (lf 2056427)) (node (node (lf 9887797121271134789636) (lf 3539325) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 123709085573265) (lf 1007735)) (node (node (lf 3691241495) (lf 16643981347) (lf 3691241495) (lf 3691241495)) (lf 103915996995749) (lf 139103322218715) (lf 16846119099)) (node (node (lf 52229017165851) (lf 15772336214) (lf 52229017165851) (lf 52229017165851)) (lf 1532087) (lf 130307766132901) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3244383) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 5436448837) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 14430134419) (lf 2056403)) (node (node (lf 118209782210711) (lf 139649252048936) (lf 118209782210711) (lf 118209782210711)) (lf 1396180759362191382) (lf 69825498701915) (lf 1148555360443678942)) (node (node (lf 6509830175) (lf 131956697071716) (lf 6509830175) (lf 6509830175)) (lf 1548449) (lf 9076870068535266394278) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3457383) (lf 2617434119) (lf 2617434119)) (lf 128104984289445) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (lf 11879702673) (lf 16577650839) (lf 8121147447)) (node (node (lf 50029859676187) (lf 117659958689846) (lf 50029859676187) (lf 50029859676187)) (lf 8254873627) (lf 140202833862871) (lf 3227907)) (node (node (lf 1008894837821505680) (lf 17046683755) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6778560517) (lf 66528037642341) (lf 3260721))) (node (node (node (lf 2751537159) (lf 3482023) (lf 2751537159) (lf 2751537159)) (lf 1433773) (lf 16040714439) (lf 62129722499121)) (node (node (lf 3557007381) (lf 126454441230366) (lf 3557007381) (lf 3557007381)) (lf 3959873587) (lf 14967087323) (lf 16577650871)) (node (node (lf 51129237020685) (lf 15435874371) (lf 51129237020685) (lf 51129237020685)) (lf 12685107381) (lf 6510338081) (lf 3211535)) (node (lf 95119098552453) (lf 127008023044231) (lf 136905372803301) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 12175328519692063703106) (lf 68727060930605)) (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 132505178579089) (lf 1007715)) (node (node (lf 5838921751) (lf 100066832859176) (lf 5838921751) (lf 5838921751)) (lf 103915996881045) (lf 15101305037) (lf 114852565098911132447113276)) (node (node (lf 10551960966121102983190) (lf 139652339056726) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1499295) (lf 1062977070778040484) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 131951059927056) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433743) (lf 1810581) (lf 1728691)) (node (node (lf 963870386419851398) (lf 117659824472116) (lf 963870386419851398) (lf 963870386419851398)) (lf 9076626847213796245654) (lf 53332690001951) (lf 8523817073)) (node (node (lf 53328528777233) (lf 15435915366) (lf 53328528777233) (lf 53328528777233)) (lf 103366442483872) (lf 9076870067985174806694) (lf 3408169))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 7449747535) (lf 132507191861423)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 16711950551) (lf 7986798679)) (node (node (lf 87421711769747) (lf 12214689846) (lf 87421711769747) (lf 87421711769747)) (lf 12685107355) (lf 140202833862815) (lf 3293443)) (node (node (lf 811043) (lf 139654083887216) (lf 811043) (lf 811043)) (lf 15369543813) (lf 66527500738601) (lf 3473717))) (node (node (node (lf 2751537157) (lf 3375481) (lf 2751537157) (lf 2751537157)) (lf 1925295) (lf 16040714383) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 16846119067) (lf 16712130793)) (node (node (lf 121506840682651) (lf 16107044931) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021045) (lf 15101321377) (lf 3326223)) (node (lf 125905424130181) (lf 4765294601) (lf 1117024664621465828) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 1925325) (lf 110016824881924623630434348)) (node (node (lf 774704907479523460) (lf 86871082516496) (lf 774704907479523460) (lf 774704907479523460)) (lf 1433647) (lf 1728595) (lf 811059)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 123709890863261) (lf 139104999932092)) (node (node (lf 10805829787) (lf 15772418144) (lf 10805829787) (lf 10805829787)) (lf 2089119) (lf 1892455) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 14832771277) (lf 69826572574823)) (node (node (lf 6493974569610265067656) (lf 86871887822876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 1761367) (lf 8121131061)) (node (node (lf 1261025489326342152) (lf 12080472116) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 12416639145) (lf 69825364451415) (lf 8389599329)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 680003) (lf 7047274597) (lf 3162411))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 5302181903) (lf 8855513644349823500462)) (node (node (lf 12013723795) (lf 10603487262) (lf 12013723795) (lf 12013723795)) (lf 11879653521) (lf 6376104027) (lf 16712130791)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 122609976598687) (lf 3482023)) (node (lf 29139809902597) (lf 6912860231) (lf 7584161833) (lf 3408183))) (node (node (node (lf 2751602697) (lf 3473785) (lf 2751602697) (lf 2751602697)) (lf 3288703013) (lf 6510223437) (lf 1085498367919587504)) (node (node (lf 10537312389) (lf 12214255651) (lf 10537312389) (lf 10537312389)) (lf 837769598330101906) (lf 53332555816989) (lf 2056315)) (node (node (lf 121506840682637) (lf 16912449603) (lf 121506840682637) (lf 121506840682637)) (lf 16980091061) (lf 15504023779) (lf 3490067)) (node (lf 125906229436549) (lf 1477224662940811272) (lf 1117024664621449384) (lf 3424585)))) (node (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1794243) (lf 139104396091597)) (node (node (lf 17043571204103) (lf 100065222246416) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 1761491) (lf 2023651)) (node (node (lf 118208171532435) (lf 15771959336) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 16980353181) (lf 8523735135)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 17114259615) (lf 108203214755541699262988326) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (lf 101716168335525) (lf 15906480325) (lf 69826438291503)) (node (node (lf 7674638256168252850312) (lf 100066027552796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 12618104419007622332438) (lf 2023543)) (node (node (lf 153933775536136) (lf 138550545711156) (lf 153933775536136) (lf 153933775536136)) (lf 16711622837) (lf 69825364418591) (lf 1729450434685173856)) (node (node (lf 10805813393) (lf 16643981419) (lf 10805813393) (lf 10805813393)) (lf 1728707) (lf 62129454243881) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3260783) (lf 13355901063) (lf 13355901063)) (lf 385059) (lf 14966989007) (lf 7584211053)) (node (node (lf 1946329107) (lf 13087522846) (lf 1946329107) (lf 1946329107)) (lf 1466419) (lf 8255168603) (lf 17114783959)) (node (node (lf 51131384569883) (lf 15033172035) (lf 51131384569883) (lf 51131384569883)) (lf 33538661785629) (lf 9371950412022486253726) (lf 3383707)) (node (lf 55528357404677) (lf 56630687883271) (lf 128108608659625) (lf 3522871))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (lf 7315234853) (lf 6510223377) (lf 974965)) (node (node (lf 2080563219) (lf 15301640227) (lf 2080563219) (lf 2080563219)) (lf 11363716799950764785684) (lf 68725987057693) (lf 16980599003)) (node (node (lf 8117414157133615939724) (lf 123159664394326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 107598678076773038304280644) (lf 3227927)) (node (lf 1026919682362613892) (lf 647245) (lf 876643) (lf 3162443))))) (node (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 876623) (lf 1941613)) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 132505178595473) (lf 974947)) (node (node (lf 5838725143) (lf 16912449571) (lf 5838725143) (lf 5838725143)) (lf 103916265447589) (lf 123709890977949) (lf 2072701)) (node (node (lf 52228882882575) (lf 131955757547606) (lf 52228882882575) (lf 52228882882575)) (lf 1532063) (lf 128108474179749) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3277151) (lf 9463472261) (lf 9463472261)) (lf 819750800968704134) (lf 7315529805) (lf 130307497500845)) (node (node (lf 113809185431687) (lf 125353990062096) (lf 113809185431687) (lf 113809185431687)) (lf 1433767) (lf 1810643) (lf 2056371)) (node (node (lf 118209782145159) (lf 100067638165556) (lf 118209782145159) (lf 118209782145159)) (lf 11437512780695877238806) (lf 53332690034719) (lf 8523849849)) (node (node (lf 53328528793617) (lf 136354743648356) (lf 53328528793617) (lf 53328528793617)) (lf 1515697) (lf 8781695141208057757862) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3506535) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 1695823) (lf 132507192058031)) (node (node (lf 5570207763) (lf 126454307012636) (lf 5570207763) (lf 5570207763)) (lf 16174686383) (lf 9076798001593970114710) (lf 8523800679)) (node (node (lf 50031738740763) (lf 123157516910646) (lf 50031738740763) (lf 50031738740763)) (lf 11585104750433446281242) (lf 123710025162911) (lf 3252619)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 55530505150469) (lf 7584161893) (lf 3326257))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 1532077) (lf 13893165199) (lf 7583965233)) (node (node (lf 3556941829) (lf 15771877406) (lf 3556941829) (lf 3556941829)) (lf 3691405331) (lf 14832853147) (lf 9372063017957162926262)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107357) (lf 6510321745) (lf 3244303)) (node (lf 125905692598437) (lf 963883583311200390) (lf 132506789388457) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 1695949) (lf 68726792429645)) (node (node (lf 112711552868493) (lf 3178881) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 132506252353681) (lf 1007699)) (node (node (lf 47830836371475) (lf 11274838056) (lf 47830836371475) (lf 47830836371475)) (lf 846777897163571364) (lf 16980386013) (lf 139104127525053)) (node (node (lf 10551960966121102983182) (lf 125359358771296) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 2089143) (lf 1044961022799544484) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 7315496973) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (lf 1958063) (lf 1613973) (lf 1126035161941164210)) (node (node (lf 2214780949) (lf 123157382692916) (lf 2214780949) (lf 2214780949)) (lf 12416639157) (lf 69825498701903) (lf 8523817057)) (node (node (lf 6509830161) (lf 15772467302) (lf 6509830161) (lf 6509830161)) (lf 1597507) (lf 1908841) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 5436465167) (lf 140203773452495)) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 2040033) (lf 7986798647)) (node (node (lf 102815008792731) (lf 15772074038) (lf 102815008792731) (lf 102815008792731)) (lf 1532083) (lf 140202699612375) (lf 3326211)) (node (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (lf 1026932878448541828) (lf 7047258153) (lf 3506485))) (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (lf 1925307) (lf 8781650092566125265038) (lf 132507192107185)) (node (node (lf 10537312403) (lf 139648580960286) (lf 10537312403) (lf 10537312403)) (lf 12550856883) (lf 9224371956933029675162) (lf 16712130745)) (node (node (lf 121506572230797) (lf 16107724912) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021021) (lf 1013431976714698912) (lf 3522833)) (node (lf 99517413499013) (lf 7047012361) (lf 1080992019110461608) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (lf 96218610196615) (lf 1695939) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 9663963152) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 6107619411) (lf 679987)) (node (node (lf 47832446984199) (lf 125355600674856) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163456660) (lf 139103322218653) (lf 1139548160517701820)) (node (node (lf 122606352326799) (lf 131956428636256) (lf 122606352326799) (lf 122606352326799)) (lf 12550856863) (lf 108203214782563847118798918) (lf 3359007))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 15906513101) (lf 62129856897103)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 12618104422856248672326) (lf 8389566565)) (node (node (lf 153933775552532) (lf 15772057652) (lf 153933775552532) (lf 153933775552532)) (lf 16711622839) (lf 52232909938719) (lf 8389533793)) (node (node (lf 10805829777) (lf 139653412798566) (lf 10805829777) (lf 10805829777)) (lf 811075) (lf 57731273498665) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 92369580261406) (lf 12013756563) (lf 12013756563)) (lf 16174686377) (lf 8255152219) (lf 16712130775)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 140202699579551) (lf 3514795)) (node (lf 55528894308389) (lf 6912925767) (lf 8121032745) (lf 3424567))) (node (node (node (lf 335881) (lf 3506553) (lf 335881) (lf 335881)) (lf 4094042157) (lf 7583965261) (lf 1085498367919390896)) (node (node (lf 12147990677) (lf 1597475) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 68725718605853) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 16913031292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12684992669) (lf 1053968771944571074) (lf 3522835)) (node (lf 810742502202318980) (lf 1477237857080344584) (lf 1925227) (lf 3457353)))) (node (node (node (node (lf 1409392645) (lf 3277149) (lf 1409392645) (lf 1409392645)) (lf 127004935774343) (lf 1925339) (lf 139104396091565)) (node (node (lf 9961593105863934074886) (lf 9664225296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468943) (lf 1794259) (lf 2023635)) (node (node (lf 118209782145171) (lf 131952670539816) (lf 118209782145171) (lf 118209782145171)) (lf 1396180759362289702) (lf 139103053652125) (lf 14093884496544902529118)) (node (node (lf 2214846493) (lf 126459138850916) (lf 2214846493) (lf 2214846493)) (lf 1144016572148727966) (lf 108203214782563847118569510) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 92919941079177) (lf 13758931085) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795126800) (lf 12618104422856248573974) (lf 8523817079)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 105785658223678075989245982) (lf 3162371)) (node (node (lf 123705863938193) (lf 16644923512) (lf 123705863938193) (lf 123705863938193)) (lf 1859779) (lf 8121032807) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 16040730831) (lf 7584211025)) (node (node (lf 3556941843) (lf 117658348077086) (lf 3556941843) (lf 3556941843)) (lf 3691421747) (lf 6376087579) (lf 17114783927)) (node (node (lf 33537319477269) (lf 15033983072) (lf 33537319477269) (lf 33537319477269)) (lf 68723570810925) (lf 1843297) (lf 3178765)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3440955))) (node (node (node (lf 92368171745412) (lf 3375485) (lf 92368171745412) (lf 92368171745412)) (lf 7315234829) (lf 7583965201) (lf 958563)) (node (node (lf 3691175955) (lf 15435874339) (lf 3691175955) (lf 3691175955)) (lf 11363716796102272647188) (lf 68725718491165) (lf 16980598971)) (node (node (lf 8117414155484147122316) (lf 125358687682646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 107598678076773038304280612) (lf 3277079)) (node (lf 1026919682631049348) (lf 630851) (lf 1941739) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 745539) (lf 68727060930661)) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 132506252353741) (lf 974931)) (node (node (lf 3691175943) (lf 17046683683) (lf 3691175943) (lf 3691175943)) (lf 103916265447573) (lf 16980353243) (lf 8389615677)) (node (node (lf 10551681742394114621454) (lf 136353804124246) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 2089147) (lf 130307497435301) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 6241755205) (lf 139104127393965)) (node (node (lf 96217938927759) (lf 126453501706256) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 1728709) (lf 1859795)) (node (node (lf 819742003734659206) (lf 12080144436) (lf 819742003734659206) (lf 819742003734659206)) (lf 12416639143) (lf 53332690001999) (lf 8523849841)) (node (node (lf 2214830097) (lf 138553766936676) (lf 2214830097) (lf 2214830097)) (lf 1515681) (lf 9076843046387410583718) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (lf 128105521160357) (lf 5436465223) (lf 140203907735759)) (node (node (lf 5570256915) (lf 10469859356) (lf 5570256915) (lf 5570256915)) (lf 132503030849681) (lf 1843415) (lf 8523800663)) (node (node (lf 10404369013426366930962) (lf 125356540198966) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1548475) (lf 140202833862863) (lf 3260675)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 11953940561512599404548) (lf 62129454227497) (lf 3375413))) (node (node (node (lf 2751537159) (lf 3391859) (lf 2751537159) (lf 2751537159)) (lf 1925293) (lf 16040845519) (lf 111225344864161882050265136)) (node (node (lf 29139004465157) (lf 131951999451166) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 14967070875) (lf 2039929)) (node (node (lf 85837127663781805736280076) (lf 1925187) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16980091067) (lf 12986944728738600452128) (lf 3260687)) (node (lf 99517145063557) (lf 1035941177349128326) (lf 136904835899561) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 1679555) (lf 68726792429613)) (node (node (lf 95118293049477) (lf 3211649) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 1008921229322190992) (lf 1007667)) (node (node (lf 47832446984211) (lf 13087604776) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571348) (lf 15101304989) (lf 139105000063196)) (node (node (lf 10551960966121102950414) (lf 126458870415456) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 1433759) (lf 1062975421309026468) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 100344827939109294114897932) (lf 9298226494919463764140)) (node (node (lf 44533509529617) (lf 138548129792016) (lf 44533509529617) (lf 44533509529617)) (lf 16040452239) (lf 14832672917) (lf 8389599349)) (node (node (lf 2214764553) (lf 125356405981236) (lf 2214764553) (lf 2214764553)) (lf 101717107974313) (lf 53332689936415) (lf 8523751521)) (node (node (lf 88521357631633) (lf 131956831289446) (lf 88521357631633) (lf 88521357631633)) (lf 565315) (lf 62129454243941) (lf 3506473))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 6375989319) (lf 140203773452463)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 16644833494) (lf 7986667575)) (node (node (lf 120407194837147) (lf 131953610063926) (lf 120407194837147) (lf 120407194837147)) (lf 1532059) (lf 122610245099679) (lf 3350935)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 8121098345) (lf 3522869))) (node (node (node (lf 2751602697) (lf 3424633) (lf 2751602697) (lf 2751602697)) (lf 128655344124076) (lf 1712209) (lf 132507057856721)) (node (node (lf 12147925139) (lf 11274616867) (lf 12147925139) (lf 12147925139)) (lf 12282388627) (lf 1810525) (lf 16712016057)) (node (node (lf 88521223348365) (lf 16643981379) (lf 88521223348365) (lf 88521223348365)) (lf 12685058221) (lf 1859683) (lf 3358995)) (node (lf 125906229502117) (lf 5436383241) (lf 1117020816129425576) (lf 3375433)))) (node (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 1794255) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 92368640737296) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719375) (lf 5839151123) (lf 111830139851395718072385586)) (node (node (lf 84023517546408279781031942) (lf 126455112319016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 16980353229) (lf 139104060407996)) (node (node (lf 10671546511) (lf 136354475212896) (lf 10671546511) (lf 10671546511)) (lf 12282355871) (lf 108203214782563847118798886) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3391845) (lf 1006706695) (lf 1006706695)) (lf 10920940892388331929608) (lf 14027432077) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 92369446043676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 12617996332616565440534) (lf 8389566517)) (node (node (lf 153933104447496) (lf 131953475846196) (lf 153933104447496) (lf 153933104447496)) (lf 136901614297257) (lf 69825364418639) (lf 8121098337)) (node (node (lf 123705863954577) (lf 16107044971) (lf 123705863954577) (lf 123705863954577)) (lf 1614019) (lf 66528037642343) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 483373) (lf 7449731087) (lf 9372022478413690945710)) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 6241869851) (lf 16712130743)) (node (node (lf 33537319477275) (lf 14362001475) (lf 33537319477275) (lf 33537319477275)) (lf 33539064504349) (lf 8265145767599913156766) (lf 3547567)) (node (lf 55528088969221) (lf 5839052807) (lf 132506789404901) (lf 3473719))) (node (node (node (lf 92918464454791) (lf 3539321) (lf 92918464454791) (lf 92918464454791)) (lf 3288702989) (lf 5436448785) (lf 1085498367650955440)) (node (node (lf 12147925125) (lf 14362001443) (lf 12147925125) (lf 12147925125)) (lf 11363464594523139899412) (lf 68725987057741) (lf 8389615707)) (node (node (lf 8117288054694580748428) (lf 17046683715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16980091053) (lf 1876069) (lf 3277077)) (node (lf 1026919682631073957) (lf 1477237857751449608) (lf 893035) (lf 3490121)))) (node (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 9961593105864873598982) (lf 13087408144) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702695) (lf 1728659) (lf 2023603)) (node (node (lf 100615985488007) (lf 136350717116456) (lf 100615985488007) (lf 100615985488007)) (lf 1396180759362289686) (lf 1826911) (lf 17114816751)) (node (node (lf 53328528793629) (lf 15301697636) (lf 53328528793629) (lf 53328528793629)) (lf 1548473) (lf 128108608413863) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (lf 128104447402149) (lf 15906611405) (lf 110621361578709332567638062)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 14967038151) (lf 8121147495)) (node (node (lf 17044376608787) (lf 12214362166) (lf 17044376608787) (lf 17044376608787)) (lf 16711622825) (lf 140202833862875) (lf 3187075)) (node (node (lf 15100813469) (lf 16912449643) (lf 15100813469) (lf 15100813469)) (lf 1613893) (lf 66527500754985) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 14027448463) (lf 7584210993)) (node (node (lf 29139004465171) (lf 123155906297886) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 8255135771) (lf 16577781975)) (node (node (lf 51129505521685) (lf 15301640259) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810909) (lf 6510338141) (lf 3244301)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 132506789404841) (lf 3326269))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 101553901350691461298487312) (lf 958547)) (node (node (lf 5838659603) (lf 1925155) (lf 5838659603) (lf 5838659603)) (lf 11363716799950764670996) (lf 12839492372788972978204) (lf 17114816731)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 107598678058756990325784612) (lf 3375385)) (node (lf 1368103) (lf 745549) (lf 1958123) (lf 3244363))))) (node (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 876635) (lf 62129722662989)) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 123709085556881) (lf 974899)) (node (node (lf 5838659591) (lf 98967321215016) (lf 5838659591) (lf 5838659591)) (lf 101716973625493) (lf 14832853149) (lf 8389500989)) (node (node (lf 86441664234464075638292494) (lf 138552827412566) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1499311) (lf 1062977070778040516) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 7315497029) (lf 9298240007368016167116)) (node (node (lf 113810124972175) (lf 15771762704) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 1810629) (lf 1859763)) (node (node (lf 963870386419851410) (lf 13087703092) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282290327) (lf 69825498701911) (lf 8523849825)) (node (node (lf 6509830173) (lf 139653278580836) (lf 6509830173) (lf 6509830173)) (lf 12685090993) (lf 9076870068535266164902) (lf 3375401))) (node (node (node (lf 79187223900077411688054791) (lf 3178861) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 128104447385737) (lf 6376005711) (lf 140203907735727)) (node (node (lf 82814444134824463330082835) (lf 15771861020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 2040023) (lf 8523800631)) (node (node (lf 10404369013426501148690) (lf 126456051843126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107379) (lf 123710025097375) (lf 3285391)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 15369609413) (lf 8121032805) (lf 3391797))) (node (node (node (lf 1140924421) (lf 3252619) (lf 1140924421) (lf 1140924421)) (lf 1532079) (lf 14966972559) (lf 132507192107241)) (node (node (lf 10182836931262867980292) (lf 136350046027806) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550840499) (lf 14698569883) (lf 1693419988264583272)) (node (node (lf 85837127663781805736230924) (lf 1597547) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399665309) (lf 15101321425) (lf 3293455)) (node (lf 125906229469349) (lf 5436399685) (lf 136905372803241) (lf 3342661)))) (node (node (node (node (lf 106662426886276) (lf 3473751) (lf 106662426886276) (lf 106662426886276)) (lf 88859811120685952352403462) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 112711552966797) (lf 85771570872336) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 1080978823360118928) (lf 811091)) (node (node (lf 47830836371463) (lf 117659019165736) (lf 47830836371463) (lf 47830836371463)) (lf 828761849185206420) (lf 139103322218701) (lf 139105000063164)) (node (node (lf 10551960965571011592206) (lf 15033262176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 2089135) (lf 1062977070777794724) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 14027432133) (lf 1957999)) (node (node (lf 82209907356971112272592904) (lf 139647641436176) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1450033) (lf 120960373522580) (lf 8121131109)) (node (node (lf 1261025489326342152) (lf 126455917625396) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614297269) (lf 69825498701855) (lf 8389599345)) (node (node (lf 10805829789) (lf 136354877866086) (lf 10805829789) (lf 10805829789)) (lf 581699) (lf 66527500755045) (lf 3522857))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 7449731143) (lf 131407143362735)) (node (node (lf 10403111059) (lf 139648446742556) (lf 10403111059) (lf 10403111059)) (lf 16174686381) (lf 1794139) (lf 17114800375)) (node (node (lf 837756402579759250) (lf 136351656640566) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824091) (lf 140202699579599) (lf 3416479)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 5839118407) (lf 66528037642281) (lf 3359031))) (node (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (lf 1417261) (lf 6510223439) (lf 1085498367919587536)) (node (node (lf 99516339626117) (lf 12080021539) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 68725987057755) (lf 136905708339384)) (node (node (lf 121506840682645) (lf 16644595832) (lf 121506840682645) (lf 121506840682645)) (lf 12685058205) (lf 6913040483) (lf 3391763)) (node (lf 125905692565637) (lf 1477237857751449668) (lf 1117024664621465768) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 1925327) (lf 132507057823917)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (lf 7449485359) (lf 12470404365078690807826) (lf 2056439)) (node (node (lf 100615985488019) (lf 11275165736) (lf 100615985488019) (lf 100615985488019)) (lf 30239992635415) (lf 14832738461) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 138553498501216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 17114259631) (lf 108202919607636519910162470) (lf 3490079))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 14832738501) (lf 69826438291535)) (node (node (lf 7674638256168252850316) (lf 98966515908636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 12618104422856248672278) (lf 7852564533)) (node (node (lf 153933775552520) (lf 136351522422836) (lf 153933775552520) (lf 153933775552520)) (lf 12416622761) (lf 52232641437727) (lf 1729451534465237088)) (node (node (lf 15100813471) (lf 16108052592) (lf 15100813471) (lf 15100813471)) (lf 1630403) (lf 7584161895) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 876589) (lf 14027448519) (lf 1974385)) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (lf 16174686353) (lf 6376087635) (lf 17114783975)) (node (node (lf 33537051025429) (lf 14362894422) (lf 33537051025429) (lf 33537051025429)) (lf 68723570860085) (lf 9371954918371161129118) (lf 3358983)) (node (lf 55528894341157) (lf 6912794631) (lf 136904835916005) (lf 3506487))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 7584096337) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (lf 11363716799950764785700) (lf 53332555702301) (lf 17114833147)) (node (node (lf 8117414157133615939732) (lf 17047249022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091037) (lf 59930162274341) (lf 3211543)) (node (lf 1026915284316102788) (lf 1477237857751433224) (lf 909419) (lf 3539273)))) (node (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (lf 127005338427527) (lf 1679437) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 117657408552976) (lf 87420906365063) (lf 87420906365063)) (lf 1450159) (lf 14698602707) (lf 2056419)) (node (node (lf 118208171532423) (lf 138549740404776) (lf 118208171532423) (lf 118208171532423)) (lf 11437512780695877238806) (lf 53332690034775) (lf 17114718431)) (node (node (lf 2214846481) (lf 15772450916) (lf 2214846481) (lf 2214846481)) (lf 1548465) (lf 9076870068535266394310) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (lf 128105521160359) (lf 15906480269) (lf 140203907735783)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14430036119) (lf 8121147479)) (node (node (lf 32437673631771) (lf 13087719478) (lf 32437673631771) (lf 32437673631771)) (lf 1116994424628740264) (lf 123710025195679) (lf 3195139)) (node (node (lf 15100813457) (lf 16913358972) (lf 15100813457) (lf 15100813457)) (lf 6778626117) (lf 7047274537) (lf 3244337))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 14966972615) (lf 7584194609)) (node (node (lf 1946329093) (lf 125354929586206) (lf 1946329093) (lf 1946329093)) (lf 3557187603) (lf 104576584825608357357961242) (lf 16577781943)) (node (node (lf 33537050976269) (lf 15302418532) (lf 33537050976269) (lf 33537050976269)) (lf 11658900734476825231388) (lf 6510338129) (lf 3162383)) (node (lf 99517413531813) (lf 127007486173319) (lf 136904835915945) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 132506252353743) (lf 958515)) (node (node (lf 2080563207) (lf 16107044899) (lf 2080563207) (lf 2080563207)) (lf 101716973740181) (lf 15101305051) (lf 17114816699)) (node (node (lf 1302559) (lf 14362173526) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3408153)) (node (lf 30239724216359) (lf 647235) (lf 1925347) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20aa4e8c3d30965 0x5ca4e9c78110de 0x9b24eac283050a 0x20d24ebc385071e) (w 0x1a1425a483590fe 0x1d6440584b58976 0x276609b84bb8efa 0x10ec04949db8a52)) (q (w 0x277e29484b493bb 0x1fb44f0c8851015 0xfcc4f2c4b513c7 0xc7a4f3c3d30b7e) (w 0x21043eb85990d22 0x203c40887510ea6 0xf4c2df8205096a 0x22143e747518d9a))) (q (q (w 0xc744f5c77d13d3 0x27be16d813313db 0x168243ec87f10f9 0x2d24f8c69d0d4e) (w 0x27ce20e80950146 0x27d634d86a10e41 0x5d40be834902a1 0x27e64f0877c93ef)) (q (w 0x1bc09b89fb896e 0x1a1c34984b693fb 0x280616d831c93ff 0x1bdc3864a038222) (w 0x220e4428882940b 0x277a503c0e105f1 0x281449d49df8206 0x184c4964a099272)))) (q (q (q (w 0x1c32505c9351272 0x6dc4744a0d8d2e 0xe341364a0f932e 0x15bc2c94a118706) (w 0x1e3643f878c9427 0x239a50ac6f70e21 0x1fea50bc995036e 0x216c4264a1990f2)) (q (w 0xdc450a481b9036 0x286e4428826909b 0x28764208861101d 0xc6c50fc9e90f89) (w 0x288e1c588ea9443 0x286c4054a2591ae 0x20b6417882c9437 0xd0626e8341028d))) (q (q (w 0x9b226ec6f70e1d 0x289e0ef81e7133e 0x9b23a3c7470ec9 0xb4c1d44765858e) (w 0x28ae3e7831a9453 0xbd2516c2db05f5 0x262217ac2fd0cfe 0x1c5217ec6cf0da6)) (q (w 0x1a8c3874a2f8c26 0x1d4e3a9878e9463 0x1e3e50483710e29 0x10243db88251001) (w 0x85c1944a0984be 0x3b4174830c9467 0x28de0ef8312946b 0x1ee251cc3710e21))))) (q (q (q (q (w 0x28b23dcc25f0e9a 0x21fc4354a219442 0x1b045104a3b8f8e 0x77c4eb4a2185b6) (w 0x28fe348857c947b 0x2732520c37d0e21 0x1bec1364a438d8a 0x1de64338778948b)) (q (w 0x1f1a523c27d04d9 0x25bc0074a4990fe 0x292e30c871492df 0x20bc3e5451b8a36) (w 0x293e36786ee949b 0x1c52528c33b0ddd 0x21bc4364a538c06 0x2956442883c90db))) (q (q (w 0x97a52bc6f909d5 0x142c50a47b78f6e 0xc743a787d094b3 0x1ac451682db0f8e) (w 0x23640074a5b8d82 0x297627c816691b3 0x1aaa52fc6e10651 0x1f1c17a4a618e02)) (q (w 0x21523a7c74f0396 0x1fc2531c4091432 0x1bdc39047f190de 0x1f4e43787d294cb) (w 0x219c3a04887910e 0x29a600087b514cf 0x161c2c582870c55 0xda41bd826c94d7)))) (q (q (q (w 0x453387fc94db 0xb6c17b4a678812 0x29c6172830e94df 0x29ce36285270965) (w 0x9b253ac2db0635 0x1fb21b5c36b06fe 0x1d343a54a7793d2 0x1d6c43b87f88e97)) (q (w 0xa0c136474d8812 0xb94187830d0726 0x2046417881094f3 0x74c1184a7b8fae) (w 0x19d4140866e94fb 0x2a0653d84b494ff 0x1aaa501c6cd1405 0x29fc316434b8696))) (q (q (w 0xcf43774a7f8cde 0x16c15182231507 0x2a1419286ee950b 0x9b22cec59d0da2) (w 0x29ec18f4a858dfe 0x42416d84b5150f 0x276e08189da9513 0x2722545c82f0fe9)) (q (w 0x1d543c34a8d8e4e 0xea41b98a108f0f 0x1d040004a8f835e 0x1d6451547418e86) (w 0x28ae3bf81388e87 0x19c433a84330c59 0x2a4e2e583f29523 0x298254ac06d026d)))))) (q (q (q (q (q (w 0x1cc5494a61893e 0x2a5e172830a9527 0x1f623d7c7550f5d 0x85413647d98eaa) (w 0x52e0a581789533 0x97a3aac7550f99 0xcbc53847cd94d2 0x1ed63da825e94d3)) (q (w 0xfca538c6910635 0x172c4d04a9b80e6 0x2a7e0cc8138953b 0x9b23fec7fd0811) (w 0xd9c1364aa186c2 0x534275436786f2 0x1f1c43f877e86f3 0x1fba551c1390f8f))) (q (q (w 0xbc1864aa5906a 0x2aa6013807a954f 0x1fca555c2830619 0x2ab63c187f390c2) (w 0xc42069c0d305e1 0xcbc54b4aaf85b2 0x1cc03788949563 0x2ad631085889567)) (q (w 0x2ade36381010641 0x255cc9eb026d 0x1eaa39dc73d0e76 0x1eae3c1873d90c2) (w 0x2a12543ca870971 0x6844ed4a858c02 0x1e06437878093b7 0xc62437c6cd0641)))) (q (q (q (w 0x250218cc3210d0e 0x40c46b43218666 0xf8e1db83e29577 0x1f1c17d4abd898e) (w 0x4e2560c139157f 0xb6c18f4ac380d6 0x12bc1de83f0958b 0x2a263668a88958f)) (q (w 0x1bba564c3c90b15 0x172c1194acb865e 0x1f3c18f4acd83a6 0x21c05b47598eb2) (w 0x1e1452682f8959f 0x5f2568c679149b 0x2ab409b408d811a 0x2b560398acc95a7))) (q (q (w 0x2b5e48785271241 0x2b6624e82ed0d55 0x1e9a56dc39111d1 0x1f3e3e78add910a) (w 0x2a1a56fc14d02ed 0x286440f4a878d9a 0x2a8250cc53b0812 0x6642b54aa186da)) (q (w 0x2b8e265899295c3 0xbe2572c4cb132d 0x132c4cc4ae7943e 0x2bae21c858895d3) (w 0x20ca576c7af0461 0x1a442bd4aef910a 0x10cc3384af185f6 0x1eac09c4af38cea))))) (q (q (q (q (w 0x2bd603985d1046a 0x2bde2e880730469 0x2be61e985390969 0x2bee25c868f0b25) (w 0x2bf61d482cd13ad 0x1c3c351827d0615 0x27e40984aff8502 0x2c0e23d83f49603)) (q (w 0x2c1609f81411411 0x1bba583c7251389 0x2c2e3688b098bb6 0x1b442eb85710b49) (w 0x2c3e043817c961b 0x2a9e1728aa71561 0xc4a588c11b12dd 0x2a82589c3a904fa))) (q (q (w 0x9b258ac371137e 0xc2a58bc36306e6 0x98c1738b1983ee 0x2c760de83a89637) (w 0x2ab61fa8aad0261 0x2a5c064802f12dd 0x194a58fc2e5061a 0xa140be4b2188c2)) (q (w 0x2c9634785989647 0x2c5a593c9e307e5 0x9b2594c3a9070e 0xb3c1618b2b8702) (w 0x1c22597cb29165b 0x20bc41c4b318cb2 0x2cd640784b29667 0x2cde1d482cf1421)))) (q (q (q (w 0x20f2420c8611081 0xf342d4483d95ba 0x273c29c88e895bb 0x218441b4b39930e) (w 0x21861b68a10906f 0x2cee1d482cd1421 0x1a8c186486190c2 0x2cb659683a8967b)) (q (w 0x2cfe0fe83cd0b49 0x21a25a0cb250971 0x1c525a1c4b513c2 0x9c1894b458a16) (w 0x15c1114b47804a 0x2d2e15183271693 0x26fa5a6c6130e1d 0xf4c4c14b4f8e1e))) (q (q (w 0x202e577880a96a3 0x291a577c0d70625 0x13c2d24a47853e 0x2c4e1b68b1296a7) (w 0xc3418982e7148d 0x1fd41fa4b558752 0xa42c547f5905e 0x2d66353830a96af)) (q (w 0xc3a5adc47b07ed 0xba41874b5d8d4e 0x2d8621f809496bf 0x26ba3a5c74b0001) (w 0x1c944e64b63840a 0x2d9e03883f696cb 0x254a5b4c2c31541 0x2db64eb8b6b8e46))))))) (q (q (q (q (q (q (w 0x2dbe2e785c91341 0x2dc61d483871541 0x2dce4e482b9115d 0x2dd64a6811111c9) (w 0xca25bbc1f1061d 0x16525bcc2e50546 0x2aac1874b7b8ade 0x2df6015817c9557)) (q (w 0x16625bfc5670e41 0x1b241e98b818ade 0x2e161cb8a6c9707 0x2c7a599cb330f09) (w 0x14c0584b1f8246 0x240934b87809a 0xd9413641278252 0x1c8c49c412986ea))) (q (q (w 0xf342d489ae9713 0x2e362b8859e9717 0x290a3ccc7e10f31 0x4444a84a438d7e) (w 0x2da45964b8f91d2 0xb3c1d44b6996e2 0x1a7c2c64b7186da 0x1c3a5c9c70d1723)) (q (w 0xc345aa86a30bf6 0x1ca44e74b5586e2 0x4444a34b958e5e 0xa140fb4b9791c2) (w 0xb44ee4b998056 0x19562fe865493bb 0xf92328c5fd0ca1 0xeec2b943e5876e)))) (q (q (q (w 0xf2e1da83ca8ae7 0x189a329c5fd0ca5 0x17ec31446278bf6 0x18ae2fd862a8c53) (w 0x34a316c5fb0c59 0x1b5456540d3869e 0x2b2e2fe8b20869f 0x183a308c5f50c21)) (q (w 0x714106460f8bea 0x83e0e2820e841b 0xf1224bc3b1092d 0xebc1ed43c5875a) (w 0x7760e181dc87b7 0x18ea31ec5f70c79 0x1ac4516463b8bee 0x2a9e1978aa6945b))) (q (q (w 0x2742590c5b11705 0x1ac451049d18d92 0x2be60818af89443 0x2bfa437c11110dd) (w 0x6cc59d4aff86f6 0x1e3e381878e9677 0x29e2430c1b310c1 0x2c4f94a7996f2)) (q (w 0x2db64a58b6c93e7 0x23a4c7490001 0x1d14000473f8e7e 0x11e3ab80468003) (w 0x31a3a2c76d018d 0x1dc406347578ede 0x31e3b980c68edb 0x97a3b7c7b104bd))))) (q (q (q (q (w 0x1f6c1a1425f8f66 0x1dc63fc84088687 0x10223b9c7fb0811 0x200420447b18ffe) (w 0x102640184088f67 0x125a216c8050859 0x205426f44979012 0x1fe640b84de8fb7)) (q (w 0x1a5226fc81909bd 0x22143c9469590ca 0x11e44280468f27 0x1f6a3a2c8850e89) (w 0x21fc3ab47db910a 0x10b643f842c8eaf 0x1a523fcc87f0ff1 0x20bc3c2469590fe))) (q (q (w 0x1e5e41787968f0b 0x1e423b6c82f0ed9 0x1f843b547918fc2 0x31e3f080c68ed7) (w 0x1e723afc8770ebd 0x21dc40e479d90ee 0x1fee43b88528fc3 0x1dc23b7c8770edd)) (q (w 0x21e4424477190ee 0x1cfe43c873e8fff 0x1dca12fc87904bd 0x219c3d0477390f2) (w 0x1f8e43387e28f43 0x21623f4c8670fd1 0x216c3e0480190b6 0x642d80008f83)))) (q (q (q (w 0x1d9a3d8c85b0f61 0x20943f24767904a 0x1d2641287488fcb 0x1da23d9c8250f65) (w 0x1f7c3d247698fbe 0x1f763ef87dc8f4b 0x3a3e1c7df0f85 0xee400744138826)) (q (w 0xed61da800e8773 0x3a3efc8f3001d 0xeac007480392ce 0xede1db800e8757) (w 0x3a1ddc3bb001d 0x1064007440d881a 0x2016486800e8833 0x3a404c95f001d))) (q (q (w 0x25dc007481592e6 0x20664b5800e902f 0x3a40ec957001d 0x258c0074825927e) (w 0x21264ad800e905f 0x3a429c927001d 0x22ec0074859913a 0x36006841c801f)) (q (w 0x1072003c0070839 0xc4f9400b8016 0x216e0e98af0883b 0xbda432c1d30afd) (w 0x1f32433c1d3147e 0x74443bc2df05ba 0x219a43cc2f505f2 0x219e35b8a49106a)))))) (q (q (q (q (q (w 0x1c005800d12dd 0x44418e487f9376 0x227636f85a4910b 0xa2c38848bb8432) (w 0x28ec17c48f38c52 0x249e0f38b5e921b 0x17d413b84271411 0x24ba49fc57b0afa)) (q (w 0x18fc338495787a6 0xf543a0495b8bba 0x257e25b84b5092a 0xefc03e84750859) (w 0x2722216c60b09f6 0x269a23ac9a70b82 0x171c4a244fb8b8e 0x23ce479870c92c7))) (q (q (w 0x259e35686af1349 0x25ae35786b11259 0x26924b9c5c71259 0x4f43a249778b8e) (w 0x1f2441b857a8e8b 0xb041668b2a93e7 0xe1c0944a3b8752 0x1c425afca3b15e3)) (q (w 0xef42574b798a32 0x2e6e16c831c9707 0x2e7614f82a90161 0xb9c5cfc02f0615) (w 0xa7c1368b1b9636 0x2d565aa83a915fe 0xfda5d0c7271399 0xa1c3144ba388ee)))) (q (q (q (w 0xc2c5d3c43d174b 0x1a5c34e870f0e22 0x1c441408a449753 0x81c3e64a458e2a) (w 0xdc45aa42018402 0x2eae0808b9a96ab 0xc34017828703ed 0x1c5438886a30616)) (q (w 0xb9c58d830c975b 0xb34160826c9637 0x2ebe07d8740859b 0x24fe34882e1127d) (w 0x15bc31882050b29 0x18a435187129763 0x2e6404380890622 0x8145bd4bb382fa))) (q (q (w 0x2ede07d8a66976b 0x2ee6317851d0e41 0x218a3e6c2e10f99 0x46406a48638f0e) (w 0x3a40a482e90942 0x26ec16688aa81d3 0x22640dc88b89777 0x4ac5cd8310977b)) (q (w 0x4143a54b9b81ae 0x1a4030874a977f 0xb8407d831c9783 0x80c0ff87b90e96) (w 0x8dc11a81d5039e 0x2f16171831c9787 0x2f045e14bc781f6 0xe244734bc1978e))))) (q (q (q (q (w 0x268a5e4c94f1787 0x13725e5c5cf0b8a 0x25d42bc8bcd8c06 0x2f3e1d683b312ba) (w 0x2f464a9839111ad 0x288e5e883891445 0x2f4e46781b9115d 0x21fa5eac32b152d)) (q (w 0x1a4c18e4bd78a96 0x2f6e37d871097b3 0x12bc5d9828d13b9 0x1464079871302fa) (w 0x5f45cc83109767 0x2eca5eec51901e6 0x1dd25d9cbdd0d46 0xc41e54bdd8002))) (q (q (w 0x12bc35184390622 0x146407987110e2a 0x3640994bdf8932 0x8142cc4be181f6) (w 0x69c5d988ca97c7 0x1b1c5d84bb38332 0x2f9621e87109763 0x1c4421e850510fd)) (q (w 0x21fa5f3c6f709ba 0x1d225f4c5510a9a 0x218c3324beb81b2 0x1c84080862f026e) (w 0x1cc23b894f11ce 0x180c1c583910a9e 0x1bdc36c84dd17ce 0x12645d9872d139a)))) (q (q (q (w 0x195c1138735130a 0xc7a332c3711796 0x2c40b48638406 0x164a5d9c9c3000e) (w 0x2c25f6c56f0c62 0x2fc604f8bef810e 0x4da5f9c3891171 0x23e25fac06101fe)) (q (w 0x2fde0e181c90af6 0x4da5d7c105175d 0x48c40b4bf980e6 0x2ff6080831c97f7) (w 0x2f8409b80df177d 0x14545f44bbf8272 0x35c07b84af0986 0xfdc09c8137077a))) (q (q (w 0x1ea5f0c49900e6 0x2d41d2804b168e 0x118423484c3016e 0x153c1468a6508b6) (w 0x13745f385150c52 0x1cb44e686d9142a 0x261445583710932 0x199415782b90e6a)) (q (w 0x83a332c657044e 0xb41e54bff8ade 0x5f4257843b1803 0x141c43f4c0381e6) (w 0x46408f896e980b 0x2c460918b10980f 0x1cd4604c7331395 0x186c26e46658cca)))))))) (q (q (q (q (q (q (q (w 0xaea606c9d71817 0x299a12bc25704ba 0x186c4eb4c0f81fe 0x304e06b81389823) (w 0x18409b80410465 0x23a260ac7af0f0e 0x1ffc3de4c178712 0x108c60cc2bb0c22)) (q (w 0x211c3084c1b84ee 0x1a41194c1d8ee2 0x30762fa8c1c983f 0x2842610c37117bd) (w 0x9dc60e4c238c36 0xaec3b787ba983b 0x309600f857e8edf 0xc6a403c771100d))) (q (q (w 0x15e42bf86910452 0x21ac41a88750fb2 0x30a613b8610984f 0x30ae172832b0619) (w 0x254c36e863f14c9 0xc7a616c94d128e 0x1e1c3ec81370456 0x30c600f8138985f)) (q (w 0x1cfc0ea80690afe 0x2a4a619c0fb020a 0x95a549c3af075a 0x14ec50c88230f82) (w 0x30d60808ada84af 0xe2c4a88073026e 0x286261bc8750f0e 0xa4c18c4a19981e)))) (q (q (q (w 0x7140e18232981f 0x3fc0ea87409873 0x1cc09b823301f2 0x18fc3394c3b8ffa) (w 0x165c2bc89610c06 0xeb41d9896912ea 0x29544358835075e 0x2f74073459790d2)) (q (w 0x8cc5ff857c97bb 0x30b6616895097ff 0x1662512c3891449 0x289461640438086) (w 0xa5c1498b7a987b 0x1cfc0828c2e987f 0xaec3b787bd05c2 0x310e41b88709883))) (q (q (w 0x1af42b786e70af6 0xe2c4a44c458d5e 0x2c541894c479382 0xdc46064c498656) (w 0x240c48288ff1897 0x8a46224c4d91fa 0x18f41fe8b7b1852 0x21a452a8c3f0a76)) (q (w 0x313e35e86af0dce 0x314622684530b25 0x1f843fd8c4f989e 0xaec3de87bb0ffe) (w 0x1b9c4348a55187e 0x1f8635786bd0ade 0x1d040ea83c30af9 0x95e29d882104ae))))) (q (q (q (q (w 0xeb41fd8c29184d 0xc6c082869104ae 0xaec1498bc70632 0x207c41187ff0f82) (w 0x20d443a87d90a76 0x30a4619425790d6 0x1ef417087ff185e 0x10143c382bb0ede)) (q (w 0xf6c1fa43fb87fa 0x7543e0c74b0fd6 0x1cc11947eb845a 0xc6408287eb184f) (w 0x1ebc3ec8293178e 0x1b9c4398a8b10ea 0xfea3f5c6af0d82 0x95c20287eb080e))) (q (q (w 0x21ac41a88750fc2 0x95e35786c10dce 0x3ec39f806907e9 0x1ef41708c2f020a) (w 0xfd21fdc2bb0ede 0x309c4398a8b045a 0x100c22683fb0526 0x1ebc545825707fe)) (q (w 0x1b04373887510e6 0x313435787e1187a 0x1cc09c42578a3a 0x30c21ffcbdd07f7) (w 0x5941ff440380d2 0xffe20184db02cb 0x1e241ff814702c9 0x30bc07d84030e82)))) (q (q (q (w 0x15ec2bf86910766 0x1e1c3c88c15106a 0x1b04373887510d6 0x9c41398c45187a) (w 0x95c12a827704ea 0x147462686af05e6 0x4dc05f874a828f 0x59611681d50272)) (q (w 0x1f0c15d8293184e 0x312461642558812 0x1efc15d8291187e 0x4dc06b80bf0e82) (w 0x72c11681d50272 0xdc41b788cc84af 0x30404d818484eb 0x1ef43dd873f0ebe))) (q (q (w 0x30aa1ffcc4d0576 0xe2c4e7440586e2 0x30fc61684050f23 0x4dc06b806907fe) (w 0x2ffa1ffcbf50266 0x1cfc3ce80690786 0xf0e15d87bd0f76 0xf0c3e1c293184d)) (q (w 0x95412b83ff01f2 0x1e6441a8a5517ea 0x21ac43487870f5e 0x313435786e710ea) (w 0x12a43c74255988e 0xc2c01781f7050e 0xcac3c88371080a 0xbcc35e8c2d05ca)))))) (q (q (q (q (q (w 0x25d41c5893c84af 0xc2c01781f68787 0xcac3c88371080a 0x9c46228c2d05ca) (w 0xf0c12a826f04ee 0x2fe212ac22704ae 0x1b9c43a83ff8f0e 0x14b412a86c10202)) (q (w 0x158435781470a46 0x1cc4395851d0abe 0x10402141478cca 0x20044108c4e8087) (w 0x1ddc3bd87790ffe 0x4e405f8043022a 0x21a43c38a55026e 0x1af42b786e710ea))) (q (q (w 0x45628e86af187a 0x1d1c00d809d015d 0x95640f88230e7e 0xb84057815f0685) (w 0x2f743b187b5013a 0x101c43682b50e82 0x95429d84d909b6 0x1b0437388750ed6)) (q (w 0x21420afc2b10d5e 0x2bc308809d0ed2 0x75400f801b0afe 0x95429d83fd02be) (w 0x21d43b582b1056a 0x1b04373886b106a 0x11341fa409d8d5e 0x41407d8a93013a)))) (q (q (q (w 0x1e1c54581370272 0x1b04373887510e6 0x313435782f3022a 0x1f450c409d80da) (w 0x3e4057801b17ba 0x2fd409b81390306 0x1b9c43a87870ed6 0xbcc62383c304ae)) (q (w 0x147462686af044e 0x21d200dc09d00da 0x1b9c09b807d8f0e 0x57e3608101022b) (w 0x274291852d0036 0x15842af814700da 0x1cac39886af0cca 0x23a461088b08037))) (q (q (w 0x51e5ef88ce813b 0x9d404e8391139e 0x306c2bd409d834e 0x30bc607822d0d22) (w 0x60e3c387d9026e 0x23a212ac8e313ad 0x108c61442578aa6 0x1cc461b89ce8787)) (q (w 0x2abc18d43fd8e56 0x23aa203c1cb0452 0x952211c9c31422 0x310413784230722) (w 0x15fc2bd84030bf2 0x101c11982931836 0x1ebc3ec83fd06e2 0x21ac41a818301f6))))) (q (q (q (q (w 0x4e406b87310e56 0x1b0437388750f0e 0x95c4e742558d5e 0x1cc549825484af) (w 0x1cac04e88731516 0x1abc39886c10dce 0x96460d8bf684ab 0x20d4398825504b3)) (q (w 0x1abc36086e710d6 0x17ec60888e484ab 0x19d21fec4dd0722 0x15bc2bc44078c7e) (w 0x159423c825489b3 0x1b9c439882d013a 0x1cc43578a230d82 0x1d0442542558e56))) (q (q (w 0x14ee1078c2689b7 0x1e7c15d8271188a 0x306c3a0873f0f7e 0x1d1e0ea8c248ac3) (w 0x17e421087db1875 0x112c2bd857f0d12 0x4dc0c3822d0456 0x158406180c101f2)) (q (w 0x306c1fd874717ea 0x307a061ca930d5e 0x211c428873b02ca 0x11c423787fc830f) (w 0x1d1c5ee87410282 0x3e40c383c307f6 0xa542cb818d0316 0x30c12e82970526)))) (q (q (q (w 0x2fd42b2846d04b2 0x1e6441a8a8b105a 0x21a443987870f5e 0xbcc373887510d6) (w 0x30e0d086af055e 0x4dc0c5c0f90e7d 0x15f411681d504b3 0x1ef43ff8c29084e)) (q (w 0x20a441a82770576 0x976418878717ea 0xaec09b818b0f79 0x15ec138822d03aa) (w 0x2fd4414883504ba 0x2f3a0c5c8310f0e 0x137212ec97106e2 0x25444a9856186e2))) (q (q (w 0x8b409c80d71892 0x30a4213857d0396 0x20d441887870c06 0x312c4a645979052) (w 0x1da64a889531296 0x8b43bbcc131891 0x61c2cb857b0396 0xa4c14a818d01f2)) (q (w 0x1e643d7818b0522 0x1e1c5fa8829106a 0xdc45e6418b9062 0x62c481890517ee) (w 0x62e414883504ba 0x63212ccbf504b1 0x1cfc07c846f0136 0xdc454b45978342))))))) (q (q (q (q (q (q (w 0x50c26f47798656 0xaec3dd876f0ee2 0x1dc63bc89bc89bf 0x137c222844b008d) (w 0x1e4c2cb80ff0ee2 0x1d7c12c877d0f0e 0x108415d87bd0f76 0x9c4116822903aa)) (q (w 0x306c2bd85790396 0x2fd40b240478342 0x3e407f874082cb 0x5943be8793031a) (w 0x596425885103aa 0x100c39d80f917f1 0x1a43a044df97ea 0x63411980f901fe))) (q (q (w 0x1df43c187930e7a 0x212c0b2857d09be 0x1e420b2c3c3108e 0x15ec0e584df8ef2) (w 0x11c149829502ca 0x6840c5856504ba 0xa443de82ba808f 0x8b40ea877704b2)) (q (w 0x26a0b2c1cb04e2 0x9663b1818d0896 0x1d04060c0c10311 0x4dc099806904b2) (w 0x1e8c29d425997ea 0xca2225c0f90e92 0x8cc0fe853b8656 0x96407b844b00d2)))) (q (q (q (w 0x1f0c5fa876905ca 0x25d20b2c76902ca 0x1e640b242598716 0x11c41d87870f5e) (w 0x9640d0818b0aca 0xe2c48240478ed2 0x1af43b4804702cb 0x1ae434086830d0a)) (q (w 0x1e8a023c6af0186 0x8cc201820f0e92 0x1da426f81cb0afa 0x1b9c07c86830d7a) (w 0x21b45fa813704ba 0x20ac3c387af106a 0x30e35788311052 0x15920c5c2e50a75))) (q (q (w 0x1b40d080c308f2 0x1da40b280470562 0x15940368182808f 0x1e1c41a882d026e) (w 0x1b9c43a886b10e6 0x68402386c10202 0x1cc4395801b04aa 0x15fa00dc6af0cca)) (q (w 0x3062023c4250852 0x2edc61740c384ee 0x15fc34885f90806 0x11c60e8bf70af6) (w 0x2020c1c787182a 0x308c38a408182c2 0xc44351871082c3 0x214212cc37104ab))))) (q (q (q (q (w 0x9762fa8c290f72 0x2702212c4f101cd 0x202214c9bd109a 0x31043a080af0eba) (w 0x4e405f876b020a 0x272040c787026e 0x1da204ec72b0342 0x137c3b440af944a)) (q (w 0xa5614a818c8897 0x109420484f717b9 0x4143a580010eea 0x1e1c09b813901f6) (w 0x109636086e710ea 0x96426fcadb139d 0x4dc09c810101ae 0x1b0437388750f0e))) (q (q (w 0x1abc0e5822d0896 0x9d4615422d89da 0x83c119453b89e2 0x30c3ce806d0132) (w 0x30a414a8847031a 0x1a0c35e857b015e 0x1cf443980470dce 0x1e0c3c288350f26)) (q (w 0x266357877f0efa 0x2fe2061c405182d 0x100c3e040998132 0x158c34186bd0afa) (w 0x21c406186e717ea 0x35c05f88351516 0x4e43d487ad0e7a 0xea2061c6af0466)))) (q (q (q (w 0xc1c2cbc38b17a6 0x14ee278853b04ea 0x13dc13a832b0b2d 0x1b43a5853b0812) (w 0x13b421480c300d2 0x30e5118bf501f2 0x15ec20184db1851 0x21c437386830afa)) (q (w 0x1abc3d4873d106a 0x2fd406183f9184e 0x112c0c581fd055e 0x3dc51180f90dc2) (w 0x212c61440c38ed2 0x1a434187410af6 0x21cc02382330dce 0x1e0c3c288350e7a))) (q (q (w 0x3e406180ff0efe 0x3dc0c581fd1446 0x1abc3b486e10132 0xd7a04cc55d045a) (w 0x97442883430fba 0x135426982771852 0x10940c1874701be 0x1e1c09c804710da)) (q (w 0x1ebc11983170526 0x21d4435883507fe 0x30e35786c10dce 0x60e4df89d7139d) (w 0x60c1b88a150845 0xfd4228808104de 0x11c276842908de 0x8cc14983ff0202)))))) (q (q (q (q (q (w 0x206c27e40818f5e 0x2043a380df1852 0xbcc09c80c30802 0x2a2c3c384ed0852) (w 0x21ac41a804710e6 0x1b0435786e710ea 0x30a4538857a8103 0x3ec040822b030e)) (q (w 0x305441a804707fe 0x21ac3ec87870f5e 0x26436086e710ea 0x1cac357809d045a) (w 0x2412040c6650036 0x25d204cc903109a 0x2640408971109a 0x6e395801b09da))) (q (q (w 0x20635e856f0085 0x12ba04ec39911d1 0x15b42bd40c38932 0x62e35e8b80830f) (w 0xfd2116c07307e9 0xc41da431788de 0xd7e23c83f68687 0x7da00dc7310035)) (q (w 0x1cac4d343f98c36 0x34005880887ff 0x312c4d34401800e 0x267c398872b134a) (w 0x1994212c9a10807 0x1a411b401b8036 0x3d440a442983aa 0x4e43d582368897)))) (q (q (q (w 0x136e06b81cb09a7 0x1b9a27bca8b10e5 0x20d4438857d0d06 0x13f611b87a90e7a) (w 0x12ba29dc1af02a1 0x13f22aec49901e6 0x72c2bf44fd8d5e 0x72c12a84de8b2f)) (q (w 0xef43b484fd0202 0x4dc06b80c31856 0x2f543b444fd8272 0x8dc37381cb0d82) (w 0x1e0c3c2873d10e6 0x60a27ec6af09fa 0x1cac27e837106da 0x199400d80730e62))) (q (q (w 0xff61b883fc8307 0x300a27ec391139d 0x51a2fac8cd0932 0x1cac13a85f5142a) (w 0x60c0d381990e62 0x17d6080831e8307 0x2eca0a3c3fd028d 0x130c4d9850507ba)) (q (w 0x18fc2d443fd87fa 0x154e2a988e511c2 0x154c47585511765 0x10f41fe84e1097a) (w 0x1a9c35482e90e1e 0xdc4188869d0d46 0x72c0fe820509be 0x8dc11a80f701ae))))) (q (q (q (q (w 0x1e1c3d781370272 0x2bc36086e710ea 0x1012057c0730d5e 0xe2c4e7877909b6) (w 0xff40af876887fb 0x1cc43958073015e 0x60c357801b0cca 0x1b9c42088708037)) (q (w 0x57e1bd8c0a815f 0x9b20c1c43d09b9 0x51c26f43fd9636 0x69c332873104ea) (w 0x2da00dc01b0342 0x1544241819702d6 0x51e08f809f0016 0x5ae0538483016d))) (q (q (w 0x1ff200dc72b0035 0x10920cbc3db0fd2 0x2dba00dc6650036 0x6e00d85c90806) (w 0xf6e321821d0b41 0x34003800b1039 0x312c4c344039302 0x10964c089830e62)) (q (w 0x1994212872b1311 0x1264261401b8036 0xff653683fc884b 0x2d8a25ec7610135) (w 0x1a7c5a583190b52 0x2ed226dc2270e42 0x18fc4d784df8d96 0x130c42a863d09b6)))) (q (q (q (w 0xfd41df83cd0ee6 0x29543f98c0f07ee 0x4dc3be878313d2 0x26e408085230a5a) (w 0x1cc2e589c512da 0x136e28e89cd0db2 0x136c2a9c39111cd 0x253c4d184990abe)) (q (w 0x65a26dc9cd0716 0xfd41028203077e 0x1cf43f9823507ee 0x148c29681370f06) (w 0x65e03985cb0202 0x8145da883d0469 0x18bc31f89af0d96 0x239c2af81968a47))) (q (q (w 0x25b44dc84db0722 0x26141c5894f1346 0x65e332801b139a 0x136e3c187f307ed) (w 0x22ac296c13708f2 0xef447381b90202 0xdbc2ae83911806 0x13b427c88cb0932)) (q (w 0x6e428b8c028abb 0x1a2438445f986de 0x9dc13882730af6 0x9c643e88350d66) (w 0x1ef40c481430ee5 0x11c4138876f0576 0xa542b2847908de 0x1df43c087931056))))))))) (q (q (q (q (q (q (q (q (w 0x154c08081370efe 0x25b44dc89010aba 0x253c03989a30b96 0xb3c4eb41438716) (w 0xa561ee85a884e3 0x187434f86fd10fe 0x1b644dd89d70e42 0x21fc30e89d68577)) (q (w 0x19cc15d854b0a9e 0x7f4102846d135e 0x1cf441582350aca 0x148c13887830f02) (w 0x154a15dc9bb0b96 0xaec09b85238202 0x268c2e581430aba 0x27141c5894f00e6))) (q (q (w 0x50c62589ca8287 0x26144dd89cd032e 0x50e332801b138a 0x30aa0cbc3c107e5) (w 0x50a15dc36f01e6 0x1414388455d8e4e 0x26bc1ee887f0df2 0x1fb420f8a55176a)) (q (w 0xf345df83f50812 0x12645ef84c31196 0x172c4b689b91202 0x8ca342c0731346) (w 0x72c1028bb5107a 0x1a7436e8311135e 0x172c09c80d70d0a 0x299a342c0731346)))) (q (q (q (w 0x1fcc1fb83c1077e 0x3ec08286850f06 0x25b44dc890101ee 0x1a1603989a30b96) (w 0x303c114867f127d 0x20d44f48319063a 0x1a1409b877f0efa 0x172c4b689010e32)) (q (w 0x14bc5e486c700e6 0x14740a1852b0a42 0x26142ae89cb06e2 0x21fa114c01b1346) (w 0x17b432087478a2a 0x1c5433b86730df2 0x1d76508861b0e1e 0x89c157822908da))) (q (q (w 0x15744e583711376 0x14bc4738665138a 0x1022114c01b0286 0x1fcc5e083f7077e) (w 0x1df43c189e90e7a 0x240438c8685026e 0x268c2e5896d1372 0x1484295851d00e6)) (q (w 0x2f24114855f0d8e 0xdc40a189850a5e 0x8a600d855d1396 0x8cc0fe8b1f0651) (w 0x72c09c87830e7a 0xcac202877901ae 0x14861b886e105ca 0xfc10283c10f81))))) (q (q (q (q (w 0x2adc5e383f707ea 0x1e4c4f487f3031a 0x40409b877d0f06 0x14ae36380730b96) (w 0x5864dd84ed02c1 0x58447385630a55 0x186437c887f0886 0x240427687150e22)) (q (w 0x814119416192da 0xc444d781cb0a57 0x239c5f0869d0dba 0xfd406b8101079a) (w 0x1ebc3f88139026e 0x1594418882b0f0e 0x18ea2b1c0730b96 0x26c38d876710ba))) (q (q (w 0xf410281ff0d1a 0x220c0c68ab7063a 0x4dc3be879313d2 0x239a342c6c70202) (w 0x22ac16b86850eba 0x158c236847908de 0x8a4290894f02c2 0x50c2ae89cb06e2)) (q (w 0x26ec11385cb00e6 0x6c4e289851346 0x1e1409b41438cca 0x8a655c831882c3) (w 0x16cc5da844f0b31 0x113e10286cb0ade 0x2ada290c4ed0ac9 0x9b22aec13713d6)))) (q (q (q (w 0x1bec2d2859f054e 0x1c54388861b0d3e 0x1576080855c8ac7 0x3012342c7271395) (w 0xdbc24c8c030bf2 0x104c04180b68ebb 0x141c0a380a70906 0x1264601875d0bf2)) (q (w 0xb5c074836f1376 0x6ac46588e71156 0x50c0cc81a70342 0x199400d8985138a) (w 0x3a637d870e8037 0x4e20a1c4c70035 0x2a9c0fb41479666 0x169a2fcc32f152e))) (q (q (w 0x1eac11946658c86 0x29b430d870e8ebb 0x1c1e5475f84da 0x1d8e28a8a4a8ec3) (w 0x18fc390869f0b41 0x1a7c2cf47698bb6 0x1da431f859d0e42 0x1f6442247698bb6)) (q (w 0x1dc63a187a68ed7 0x1dde4e1800d1765 0x2a723bdc1010451 0x1eac09b478f8ba2) (w 0xb3c161826c8f27 0x180439089c28f3b 0x6e41d447ab8bfa 0x1eee1b783128f73)))))) (q (q (q (q (q (w 0xea459b82d7114d 0x26dc43088a88f7b 0x3400588188f7f 0x1ccc4a647c1936e) (w 0x88a3edc9510f87 0x1f762d2859f054e 0xc322b9c5ff0ae5 0xaac32847e1973e)) (q (w 0x13723f4ca650ca3 0x1dac18c47eb97ca 0x20063c388448fe3 0x281240dc08902f9) (w 0x100c40fc6190a2a 0xb1405280b69043 0xb160fe875c814b 0xc423aec7331305))) (q (q (w 0xc42411cb990d52 0x1c9c17e44ad895a 0x20a600d83390dde 0x1c9c415c38b1311) (w 0x40446d48478286 0x21461c882291097 0x22f446d836f0f79 0x6640d381a10356)) (q (w 0x1c9c42889888f7b 0x1cc4238941040a 0x1ef441485db12fa 0x1ef600d81430672) (w 0xc2a414c4a90809 0x1a7438787e107f2 0x1f3c11943f98d2e 0xc4c16c81cb0636)))) (q (q (q (w 0x1cc2548205061a 0x1bbc2d585db12fa 0x20a44a086c707f2 0xdc45d68c4b1312) (w 0x260411387bd130e 0x1ef600d83390286 0xc4a3aec1430eba 0x1fac31482870952)) (q (w 0xdc43e7c6f709ba 0x1cb44c448298672 0xdc45d68829108f 0x1ef44c1875d130e) (w 0x89c00d81430672 0x50e037835e8037 0x1acc1df860b0af1 0x1d7621c83ca86bf))) (q (q (w 0xc7a3dec7e5109d 0x1ed43a48baf0416 0x11142c947e58f6e 0x215431e44498892) (w 0xebc1d683ee9053 0x2e401180b690a3 0x77613c81dc8047 0x1f92436c1010631)) (q (w 0x16742d047e58d96 0x1b3c438c59f0b3b 0x24fe2c284ae9107 0x2cb250cc6130e19) (w 0x185c4eb4a2595e2 0x182e30587089497 0x243a533c04d16a5 0x170448d4a9d898e))))) (q (q (q (q (w 0x1d3403f4aaf9226 0x18cc1e885928e9b 0x2ae65b889d68c67 0x2ea2578c5bb1229) (w 0x160c0fb43f987f2 0x126c2574b1f8062 0x2d2e399891e9667 0x1622592cb2513a1)) (q (w 0x24825a9c61703da 0x173448d4b638e4e 0x2e7e36886ee9703 0x1bba5d9c5710b11) (w 0x15c42c34bb58bc2 0x7025dfc5d7176f 0xf4c25a4bc1816a 0xd8c1668a8e979b))) (q (q (w 0xddc28c8a14979f 0x175c2b8887097a7 0x175c3774bdf8da2 0x41c3a54be18da2) (w 0x1ff4204895f01fa 0x12d450e859297cb 0x184c5068bb497eb 0x6e416683a897ff)) (q (w 0x302e50e8598980b 0xaa40fb8b470169 0x2f3e5e78b3a968f 0x2bea607c06f16b5) (w 0x291a57dc9e114aa 0xfd2608ca970702 0x1bc5814c138fda 0x2d7e0df8b5e982b)))) (q (q (q (w 0x30662b785ad0af5 0xc745e382090f99 0x71c18d47cd8632 0x42425c4c1b838a) (w 0xfc4037889a983b 0xeb41d7846d0916 0x2cae1c38b2a87e3 0x291a514c3371451)) (q (w 0x21a260fc3a9069a 0x15c43554c2193d2 0xc3417483429847 0x38409943438626) (w 0xd0e1a184ae984b 0x179c4b08be31215 0xfbc23b89690bb6 0xecc1d683af0b56))) (q (q (w 0x25d2614c8410fe6 0x30b6094872b071e 0x15e2617c8690dcd 0x184c4ae86af0b8e) (w 0x30c61d983ad0c06 0x1c82619c48b0ad5 0x25c261bc6d70c7e 0x15f261dc6ad0a16)) (q (w 0x137261ec6e71886 0x13dc3734c418c26 0x310e1bb871489ef 0x2f8e1d983af17c5) (w 0xc4a623c3770e21 0xcdc1894c49983e 0x24fc5a24c4d83ce 0x20d443586e6989f))))))) (q (q (q (q (q (q (w 0x313e2858c4e98a7 0x1c3a62ac5190e25 0x2d1262bc6f706ea 0x188462b4c598c26) (w 0x2bb6576883a98af 0x20ea62dc3390fc1 0x27e40994c5d8eaa 0x131c4aa4c5f93be)) (q (w 0x318e19c830c98c3 0x280a632c2db17f9 0x31a64098c678fb2 0x2f8a635ca011249) (w 0x15aa5f1c6cb0b7e 0x1e5c3eb4c6d837a 0x1622637cbfd0312 0x188c0f94c718c26))) (q (q (w 0xebc6148b3498e7 0x31aa59ac6cd0762 0x204c37787d90672 0x149c5398109166a) (w 0xec41d784cb12b2 0x2cd64aa86d10d9a 0x4da63ac3030b11 0x19443904c7780de)) (q (w 0xec41d78c1c8ca3 0xb5433a4c798d9a 0x11dc317889b12d2 0xfbc2c9846d08f2) (w 0xeb61d983ad075e 0xece16d86b505f1 0x1b9a44dc72b12e9 0x1ca44b44c7b8ba6)))) (q (q (q (w 0x21442e6896898fb 0xbe21f8c46d07e2 0x14342b54c7f85b6 0x6f41b781769903) (w 0x32162a4856a9907 0x30c4643c2d30ced 0x17342e989691216 0x21a41f886e70b56)) (q (w 0x203c4f088350fe6 0x13144aa8c1d101a 0x24f436083b1075e 0x258416984069863) (w 0x16ac2e985bb1216 0x1fcc43483f10dce 0x25a44ba880f13c2 0x25543978723183a))) (q (q (w 0x1b041d883af098a 0xfc649e8c3112e2 0xdc44ba8a2f18f9 0x25c44ae8925109a) (w 0x1ab435786b11876 0x172437343f187e2 0x3a630980e89863 0x19ca618c6c11861)) (q (w 0xa343154c3b853e 0x3226145862a98fb 0xfc61f884cb12d9 0xfc44ac847710a1) (w 0x2552645c7f30b56 0x203c49e84c718f2 0x278463c4c8b9916 0x2a0a647c93d191b))))) (q (q (q (q (w 0x21442db89610da2 0x256423b8c8f0fda 0x1fb2541cc8b07e2 0x11dc2e88851191a) (w 0x256449e8a831216 0xc32428cc6107e2 0xc3a375c69d0dd6 0x79c541c58b0956)) (q (w 0xeb42d8895d1917 0x1a6434e86d112c2 0x2ea1d6ca510676 0xeb46354a518112) (w 0x1fcc40987d90212 0x31e44078c291082 0x24f41f889590d9a 0x18fc59a8974875b))) (q (q (w 0x2a4c4b0895d17be 0x21041d6890b17c6 0x12c463c880f0fe6 0xeb64288969127a) (w 0x3182428c3390ddd 0x259460643ad875a 0x19dc22d8670927b 0x256449e889a92c3)) (q (w 0x30b41d6896d07e2 0xfc44ac896512e2 0x256439883ad12da 0x226e1d6896d07e2) (w 0x256444d873512d1 0xeb61d6896d07e2 0x17b21f8c6490ce1 0xa6431e489b844e)))) (q (q (q (w 0x2a4e2858a04927b 0xca259ac2190651 0x15043904be38d4e 0x30b63d0820e9853) (w 0x162a630c28503e5 0x27fc18f4c6b8956 0x79c173830a98f3 0x1d9615e8764991b)) (q (w 0xdac32182bf0ce1 0x1b5c2cf4c8f8e2a 0x168c36e83e29923 0x1b5c2d34c938b42) (w 0xc40f94c958c7e 0x32662c38283192f 0x1c3434f8c9b8b12 0x83264ec613145e))) (q (q (w 0x327e2c985990532 0x18ca650c5711175 0x19e418e46338b6e 0x17344d64ca38cfe) (w 0x1ac43734ca58b76 0x32a64ff831c994f 0x27844f481090d9a 0xa2c1a2826c9957)) (q (w 0x2322656c7110e1a 0x1f02657c0e10a32 0xbc23e0c9b7000e 0x309217fc0cd05fe) (w 0x21dc17c4c258336 0x32c6311858c90ef 0x23da650c5d91941 0x1f43734cb38996)))))) (q (q (q (q (q (w 0x287425a4cb58266 0x9b250ec3d31642 0x1c5437d8287070e 0xdc43bc84a90e22) (w 0x23d265bc8fd080a 0x3b43ef4cb9898e 0x32f641e85949977 0x32fe03983d313b5)) (q (w 0xe2c48287271965 0x166265bccb71206 0x7240e286c907a6 0x1acc302857a9983) (w 0x330447d85d711f2 0x331631885949987 0x331e0e181c5184d 0x2402519c1231465))) (q (q (w 0x33260b28cb70e46 0x2caa665c73111ed 0x240c47e877903be 0x1cac4804ccd9992) (w 0x57c5a683fc999f 0x1bdc47e8b85072e 0xe5e39a88fe82bf 0x70c0e2806d0465)) (q (w 0xff647e8b5f1126 0x4e25c2c72b11ed 0x1ca447f407d80fa 0x334e391890499a3) (w 0x23b266ac4c511ed 0x24046668cd78ba6 0x23f45504cd9996e 0x57c47f4cdb870e)))) (q (q (q (w 0x24043958735120a 0x29620afcccd196e 0x29660af88f719b6 0x224c3c2806d0271) (w 0x2cb45af87ad0332 0x241439488ff07fa 0x35c0af88f714b2 0x336417288fd061a)) (q (w 0x240466688ed19b6 0xcac6648903196e 0x79c3098bb282bf 0x171c2dd88f911f6) (w 0x21042ca43fd8b56 0x142c38647ad8faa 0x2cb6354830e94b3 0x1b9c5afcc21063d))) (q (q (w 0x1c3a65bc1c7038a 0x143e2878cc98c52 0x1c005800d0fbd 0x17341fe88fe999b) (w 0x1f6460d43fd99ae 0x1b0466bc6e710ea 0x336e0af88f119b3 0x2d143098cd10131)) (q (w 0x336c35788f90a16 0x2661fe83710e06 0x26604c84cb1201 0x28721fec109063d) (w 0x1b4448288fb0a4e 0xc8a66dc1c50d9e 0x337659088450fb2 0x336c37785df11f6))))) (q (q (q (q (w 0x2a0a66fc1c7038a 0x79c37786990d3a 0x42466f88f90bca 0x23dc19d815f11e2) (w 0x23ea541ccb90132 0x1ae436586ef0bbe 0xcec0af88f11506 0x337e08484b49507)) (q (w 0xf4c66088431022 0x23d447d85270b7e 0x1b3c36986d1120a 0x23c419c8ce18dde) (w 0x23b404c88f702be 0x1cf46134ce39506 0x714084831f0faa 0x2a0c47681c3038e))) (q (q (w 0x23c43668ce30b56 0x1b2c60d4c2782be 0x175c3d388fb13d2 0x23c4039801b1872) (w 0x23b404c88f702be 0x309c67185ab1506 0x309e33e84b69507 0x1cac48288fd1895)) (q (w 0x2a0c480809911ee 0x23dc5418901072e 0x42465b40998132 0x23c43668cb8872f) (w 0x179c3774a8382be 0x32de39389049873 0x1f5441a88411985 0x16ac0e481c30fa2)))) (q (q (q (w 0x71454183fc9987 0x23d40af88f1038e 0x240c6618a83898e 0x330e26388f50132) (w 0x330442287d91505 0x330c47f85db11f6 0x2a0e2d584c711ea 0x330e0e381c507f9)) (q (w 0x33160e481c51989 0x42466d8c8b11f1 0x1a7434c84c711ea 0xce467088ed0dde) (w 0x23c454184cb11ee 0x32341364a8382be 0x162410a86171542 0x15c419b81e70496))) (q (q (w 0x23fc47c88ed05a6 0x16ac2e685c70ba6 0x335c541890111fa 0x26448186ad0d82) (w 0x57c4788a831202 0x199610a86649917 0x240a66bc0f70985 0x2a0c48080990e5e)) (q (w 0x338639788fe99b7 0x338e47c860517ed 0x324e2d184571925 0x3232672c63f1521) (w 0x4e2646c33706c2 0x2d5c3ef4ce7834a 0x94c026892716ba 0x336c47f85e30496)))))))) (q (q (q (q (q (q (q (w 0xcdc47e8c8d0eca 0x9465d47df83ce 0x94c125804d0fbe 0x1d9466d88ff0bc6) (w 0x23f419b81e7191a 0x2d5e4f48c2e8fbf 0x26448186ad19b1 0x16f404cc15f11e2)) (q (w 0x322c47d87df11da 0x1b9a0afca831202 0x16bc04c47df8d82 0x322c47d815f11f2) (w 0x18f204cca831202 0x11841f1415f94c6 0x23fa541c5a114c7 0x1c1c3998bf70bc2))) (q (q (w 0x132c47b86ef0b56 0x20d452481c305ee 0x71c04c88ef0d6a 0x181447f4c2f8daa) (w 0x17942f388f917ee 0x26447786b50b56 0x1ad46714c8b8dde 0x333265dc09911de)) (q (w 0x336647e85170a0e 0x9443208a6707c5 0x86465082d30b42 0x23fc47c88ed0ae2) (w 0x17342e385d311f6 0x93a66dc5ab0b76 0x6f402f8177183e 0xf341de84cd07e6)))) (q (q (q (w 0x307e10c8ca1095e 0x23e4671cb830af9 0x7240e188fd183e 0x336c04c88ef0d6a) (w 0x32ec47f4c1f9202 0x133265dc5dd0bb2 0x23ec65d8c1f0a1a 0x2a2c6638cc111da)) (q (w 0x21a443987af14aa 0x12c466d86e710ea 0x72434a8491106a 0x22cc17b835301ae) (w 0x30bc48082fb01c2 0x70c0e38a490d6a 0x334a60fc09911de 0x30bc4808c1f0db6))) (q (q (w 0x21d43d78cc68db7 0xccc48085d30dce 0x23b404c88ef0d6a 0x322a36dc6db0662) (w 0x1b4466388ed067a 0xe5c4808cc111f6 0x1f54420873d0d6a 0x2644778109063e)) (q (w 0x32da1cbc1c7038a 0xcf42d586ef0d9e 0x292c4ad4c1f9966 0x23fc47c890505a6) (w 0x17342e3872311f6 0x23f460f89010b76 0x284466c8b0e9497 0x2f7c46888930c82))))) (q (q (q (q (w 0x132c47b81a10356 0x240447d88ff0332 0x16fc2e8813711f2 0x23b403985cb0ba6) (w 0x1e141cb88fd1496 0x3841a987d71166 0xbec17b831f01ae 0x71436d88f10212)) (q (w 0x23bc35a81c3038e 0xe5e41a8a490132 0x70c0e3870505ed 0xe5c04c88ef0d6a) (w 0x174c65343979492 0xccc47689010db7 0x21ac04c88ef0662 0xff44784705872e))) (q (q (w 0x1f440e381c50e0a 0x86c1f143fd872e 0x19d464885a108fe 0x241436b863f04e2) (w 0x23b447c85710e46 0x16ec2e985c711f6 0x23dc2d584b111fa 0x23bc35a86e70e62)) (q (w 0x33841cb886b0132 0x241466288fa8e0b 0x23ea449c6cf0da2 0xe5c41f8cc11616) (w 0x292e382890107fa 0x23fc44983fd0ddd 0x20fc38289011496 0x331c4764893872e)))) (q (q (q (w 0x224c66088fb0bbe 0x24041cb883f0f52 0x1b5437748938e0a 0x1f4466188f11497) (w 0x1c1448083fd072e 0x220a1cbc8930b56 0x1cac0b243fd8c7e 0x224e2e488ec8e0b)) (q (w 0x18a2529c35314a5 0x22ca60fc43f051a 0x3843888c2f8a32 0x322e17b82fb06a6) (w 0x23e40708c2f1939 0x17442e5813511fe 0x1cf43c28cc700e6 0x330c08487d50fae))) (q (q (w 0xccc19e88f111da 0xe5c481809911de 0x149c1e98a889967 0x23c448288fb196f) (w 0x1bbc36a86cf0da2 0x23dc04c88ef038a 0x2efa659ccb30996 0x1a842574cbb894e)) (q (w 0x22cc28c8c55198b 0x3841a98603077a 0xbdc5fb857d01ae 0x20fc3aa883505f6) (w 0x23ec35b8b21108a 0x7142f285df11f2 0x23bc0e481c3038e 0x16ac1cb89030132)))))) (q (q (q (q (q (w 0x30bc38a483f9966 0xbdc30180e106a6 0x23e435b857b05f6 0x295466088fb0bae) (w 0x1ea43d38a49106a 0x71c41f88ed198e 0x26447781c90386 0x32cc2d583971206)) (q (w 0x1c1638288f08393 0x174c512833111d9 0x21ac66186e711e2 0x23f43e28a4913d2) (w 0x23bc35883971206 0x20fe0e489010132 0x5f43508c01095d 0x22cc3888a2f0a36))) (q (q (w 0xbdc06b80e106a6 0x23fc41fc83f05f6 0x70c0e381b70e52 0x23bc0e489010d62) (w 0xe5c481850b0132 0x70c0e3883e91db 0x23bc0e489010d62 0xe5c481850b0132)) (q (w 0x20fe0e4890119a2 0x22cc0708abf1849 0x2344081883f037a 0x1ac40e181c711da) (w 0x724480809911de 0x20fe0e48901170a 0x330c468c38b11e1 0x20fc48287c513d2)))) (q (q (q (w 0x20fc48286f71916 0xe5c48181c3038e 0x23bc0e489010d62 0x1b3446841c98132) (w 0x7260e486c5120a 0x32e21cbc5db07f9 0x23f466643fd8392 0xff43948900907f)) (q (w 0x19dc22d865491db 0x303448246558ce2 0xff448088fd0e56 0x1c16360870491f7) (w 0x19dc324842f107d 0xc40f982bf0ce2 0xdfc1b585890b0e 0x2864517869f0df2))) (q (q (w 0xdfe04c88fd0c26 0x71c17b835316f1 0xff448086b10386 0x2fda5bcc09911de) (w 0x180c47c83311126 0x6f4621837f144a 0x1cac47f88f70a26 0x23f41c589050e52)) (q (w 0x23bc1fe89010d62 0x171c5fb48938132 0x310c1bf860311f2 0x1cac47f88f70a26) (w 0xff448086b10e52 0x2de21bfc09911de 0x241437b8c1b143e 0x224c47886c106fe))))) (q (q (q (q (w 0x33521bfc3fd1202 0x2de437b89050e56 0x23d41bf883b0eaa 0xdfe1fe89010392) (w 0x224e30c84850ced 0x19d430d864904d9 0x224c41f847f0cee 0x23f439488ff0f3a)) (q (w 0x1be437d83fd1202 0x23f61fe8cce907f 0x20fc50c85c711f1 0x21ac65388fd11ee) (w 0x70c0e382fb1492 0x38435d872911fe 0x23bc358837f1166 0x142c1fe89010132))) (q (q (w 0x234241fc8fd11ee 0x22cc07081c51442 0x23bc1fe890106fe 0x20fc48281c30132) (w 0x23bc3828ca6838b 0xdfe1fe89010132 0x1b0435d816511e1 0x23bc1fe8901194e)) (q (w 0xbec524886b0132 0x240435881c3038e 0x59604c88ef07fa 0x23b44598bd31209) (w 0x264477816501c2 0x59647f81c50b56 0x7260e484c511e9 0x1d5417b835311f5)))) (q (q (q (w 0x72447b837f10ea 0x16ac35881c3038e 0xff44808165038a 0x146a04cc09911de) (w 0x264481416586ee 0x2640e48cca8133 0x31f204cc3fd1202 0x19841e141c3887e)) (q (w 0x71e3678850838b 0x62a0e4c6d71611 0x16bc040418b8b5e 0xdfe36b87688103) (w 0x30c21e1c6d110e1 0x1b4461143fd8d5e 0x1da63708a328e0b 0x2ec2332c5dd0cc9))) (q (q (w 0x16b45f6483f8b72 0x221636688849167 0x3112432c6b710c9 0x1bdc3f548d18b5e) (w 0x23b63668c1c8fd7 0x1fa2477c32b16d1 0x1b2457d47e98db2 0x216e35b885a91e3)) (q (w 0x323a47ac6cd18f1 0x1a642d348f78bba 0x1b3c5da45a38b46 0x137e2d984de8b4f) (w 0x3272459c6c31165 0x77c3bc48f98bc2 0x74c35b857c91f7 0xd6c3b748fd8ade))))))) (q (q (q (q (q (q (w 0x2faa47fc09906ae 0x24fa480c09901be 0x1c4438a82550d42 0x240e079837d0a32) (w 0x1a8425780310eb9 0xdf452082550e2a 0x2bc2482c51901e6 0x314c47e493f8ba6)) (q (w 0x5f250fc6bd0b5e 0x28ce38a8a21983e 0x2436358890d194d 0x81436587d914e9) (w 0x30fc3b882309483 0x1dc610286cb0b66 0x7c02180bf0e91 0x27a417d857d063e))) (q (q (w 0x1ea43d38a49106a 0xc541d682db0d6e 0x16cc0e986cb0ade 0x15f2021c099040a) (w 0x2906520883b07d2 0x1adc3db80430466 0x1b2c10285b30b32 0x74c16d87710ade)) (q (w 0x10e04c84df0bee 0x166411986b71481 0x15bc36582050b66 0x29060ed82fa8ee3) (w 0x2bc610380610465 0x2bee36a83350ddd 0x1c52584c6410785 0x278447a4b698872)))) (q (q (q (w 0x27e447648f593d2 0x125407e84b893f3 0x2bea5bcc6c907a6 0x31742be4b858bce) (w 0x16525d8c6b705f6 0x26ba538c29714e2 0x164a5f5c6bf0d92 0x2fde2b78bed87a6)) (q (w 0x2722600c1090269 0x2e565ca89c70e46 0x237a1ffc3ff1315 0x267c2004c0d8a72) (w 0x186c1bd87148803 0x307601c820c9837 0x2482617c0fd096d 0x1cd44e44c318b92))) (q (q (w 0x1b9c610831c988b 0xf4c25c4c538202 0x181c2bc4c558d92 0x3176347867d077e) (w 0x130a63cc6cd19b9 0xc7a24fc6d9093e 0x270a63ec10d05c6 0x14a44c44c8b8e46)) (q (w 0x149c4754c8f8a5e 0x271a647cc8f11b6 0x1b044a94c9d8e6a 0x30244e24cb38d76) (w 0x17342e389a09973 0x32763988c9c9983 0x1cc4661c72b139d 0x1afc3608940998f))))) (q (q (q (q (w 0x253c36689849997 0x1c8c4cc4ccd9996 0x334639989c4999f 0x6a644881a91161) (w 0x6a40ce81a3111d 0x1c00688588347 0x15aa0d4c8a70016 0x216a288c4850a22)) (q (w 0x14cc25b4cd3906a 0x1a942574cd58206 0x2c1604c8b048d4b 0x80243cc09910f1) (w 0x26439d42018132 0x604c80008e77 0x1d2a39fc0990e7d 0x2643a0474b8132))) (q (q (w 0x1d2604c87488e83 0x1ed23dbc0990f6d 0x26412f47b58132 0x257e04c895e84bf) (w 0x1dba504c0991411 0x2645ee476f8132 0x97604c825c97bb 0x1f925d7c099175d)) (q (w 0x2643e647e58132 0x2f9604c8be48f9b 0x155204cc09910ed 0x11b433b487789c2) (w 0x336e368894699b3 0x302670c7490f6d 0x17642d040bf817e 0x243a060c5710432)))) (q (q (q (w 0x1842674c97b03a6 0x2992675c57b084e 0x1b444d94ced8d9e 0x2c4244cef8d9e) (w 0x33c64c8800d000e 0x2c72679c74b0811 0x1a442ca4b1d962e 0x21a43ec8a55063e)) (q (w 0x10dc5b44cf590ea 0x2da60e982fa886f 0x33de12880270495 0x33e635d86bd1365) (w 0x33ee146828b02f9 0x1b7410d83e10b49 0x149428f87fc99fb 0xa5e14b863a99ff))) (q (q (w 0x2b7259ac6df1669 0x42418e4add83fa 0x340e16d86cd1a03 0x1b1429c8103096d) (w 0x176c39989b69a0b 0x1c3c5cf8cf1137e 0x105c20886010996 0xe7c1d185fb0836)) (q (w 0x26dc16989189a0f 0x342e2e085c91a13 0x34362fd86010e1d 0x270a687c1fd0b51) (w 0x26da688c94b0716 0x17346844d1385a6 0x1b7c0604d158ba6 0x10443988cf08183)))))) (q (q (q (q (w 0x345e4dd841b082e 0xe7c68689bf1a0e 0x346e02783e29a33 0x280c4f488690fbd) (w 0x252c3d585411302 0xe441c586d711c6 0x1ac468c87231386 0x34344df8d071376)) (q (w 0x17346894d19873e 0x267c2c48587192e 0x99468c85ab1a16 0x341c4dd85ff0bf6) (w 0x1cbc4df4d0b85e6 0x34661cf8d0c9a27 0x8da68ec5d50b41 0x34044a54d1f83a6))) (q (q (w 0x72c1858a9705b2 0x21d43ec87af046e 0x13144c086bf0dce 0x6a448c806d1a2e) (w 0x104415782d705a6 0x24cc1d1841b082e 0x34344df86ad1a16 0x341c4dd8d15073e)) (q (w 0x340439789b69a03 0x26ec1cf8d0d137e 0x16c2cf4d019a0e 0x341e2ff85fd0b42) (w 0x270c3d583910aa9 0x29d23d5c41b082e 0x16f46844d0b840a 0x8144364d158b6a)))) (q (q (q (w 0x2464120830a90db 0x2ff4436893305b2 0x1af41cf83a318ca 0xe2c4a58d011356) (w 0x1af45ab839111c6 0x1ab42d58d011356 0x17ec3008b4f1916 0x18242bd4b4f873e)) (q (w 0x93c3e681cb144e 0x67c09b805f00ce 0xb4416981a9136e 0x1a4448c81fd0416) (w 0x2ff443683191266 0x1f643c3883518ca 0x404373887510d6 0xe441c588e31296))) (q (q (w 0x25942f9826b04d2 0x104420b841b0746 0x2d3c68089ab0d7a 0x322c68c89bf0d5a) (w 0x26ac68a8d19137e 0x132c3d540679a02 0x1c944e186cf098e 0x3442135c0671376)) (w 0x8a22f9c6cb0d86 0x252c0cf8101040a 0x1b41c8838b11c6 0xc13))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(13,1026920227353051177),(17,7674638256168252850309),(33,886396201694690895436865437737),(35,107598678058756989990314020),(51,15772033145),(62,207260089483272),(64,13208413748962577801223),(70,66497856833787026402869381),(76,419247152002633912475140212974032112369668),(78,1148556455726514206),(82,72845455265533977341075596),(87,1616858794599284840),(95,10551960966121102942227),(96,1071983720276615337),(97,120960709066900),(99,130869245464505973024653331),(105,100067639189659),(116,1139543212245352635),(138,36574359997418661516328968),(147,117659959279767),(148,139103925936302),(161,1477237858892283921),(163,196264973205512),(165,66497856896837421320347788),(175,2555860942180513008015369606545454),(176,235847391821832),(178,139104395829405),(181,72845418376549429549342860),(193,1148557008033128636),(195,107602773289988398068310052),(197,13208413748962578186278),(203,12101532542244747280389),(209,711654512695975969),(212,981897982155816976),(225,138554573168781),(226,1639378441399312433),(227,140204444549301),(228,1148554810352263352),(238,10773389459995748507652),(256,2150190453584585897409895756611588),(262,10846928735012546469894),(263,10847144912193109417990),(276,247718872373968904),(278,1477237857751449641),(298,9335043396581295685780),(299,9298163434072474353694),(300,1139531664151838868),(302,307042983687456031321362907180),(303,1769972931565568044),(309,129204495556721),(312,140203907694769),(314,103915996545052),(330,74357719596934553157623974),(331,13503521126143398363185),(349,12282405021),(354,10367822327739895283720),(358,128655344148625),(378,1387141674136010772),(382,136905774579798),(383,837771247731761301),(395,12101532540046328512520),(396,170427993604118),(400,1121513967375269942),(416,1270082716897075218),(417,66498668558093459783843974),(421,1126035161941164219),(423,136904768413877),(431,13134644787616005505101),(435,1053946228801650845),(437,1139539361270186141),(444,75566055071195379098968221),(447,1148554810352263390),(459,1148554810352263394),(469,80273342496835),(470,1491011),(473,11363757332347545362452),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(481,1121527164670107874),(482,1459221259950268420),(485,125358017388676),(493,74357830281905344559374511),(497,117661570228358),(498,126457663250566),(504,8892393620597305114799),(508,76473671809121789301661864),(509,153934379614228),(510,1693419987123232809),(511,1144039664711049316),(512,1026940575633997924),(513,981902380337037398),(514,139100503318676),(515,9408924972660920287408),(516,15053020595190753755202),(518,112709740839044),(521,113809252466820),(524,120406322233476),(526,38884340957047103400135936313234882695),(529,139649520484382),(530,1108007568553853078),(532,10920940921525859852293),(534,15385147562957692182545),(539,139101979844796),(548,108203214755541699263078479),(549,9297974246605583335548),(551,13208332683068297371689),(570,9372026978707803414633),(587,1801489334743490578),(591,9408839397120100843670),(598,8154348193072454975652),(602,1540282755446259734),(605,1265563178176659478),(606,14462598659849064669190),(617,31433842382078812738453512),(620,107598678076773038438522948),(621,1265568675265019912),(622,140204713017532),(623,13208364209366676987945),(635,1481750805778169960),(637,1144039658134380649),(638,138549136441468),(647,626473226597592433227891966124),(648,8892344075503711551645),(653,1139543210634739869),(656,12987503176741796053024),(657,1148554252474834967),(661,89464348038150891455676424),(662,31435650284593026519146504),(669,8043618174189278814354),(681,140204376522782),(686,4685720713594600153096),(688,140204713017525),(689,5132058769069615777323930699219132),(697,15436906723),(715,107600485893723258083909700),(718,75264709141079201391853767),(721,1071984270166769830),(723,1148554810352246968),(761,15771557991),(762,11437512780695877238815),(764,75264044833085625088704680),(772,1148547104508289041),(773,940872213290279993158461399100),(775,13429734148748914294828),(776,13429788193594314162220),(787,1135039063399366860),(788,1080994217999302828),(789,1135039063399170220),(790,1135037413527748780),(793,13208400243661388660815),(797,13503521126143398363182),(798,13503584177088541343790),(808,77078245480486929828659406),(809,1144046262788145326),(810,76775681939149551442460846),(818,9076883578782177681577),(834,1135043454063018081),(842,126035018231867610875183154),(850,124809335308436),(877,1693419988264067113),(885,1121532109519233172),(898,9224493560170953719986),(925,1751936540138848260),(926,3481897),(927,1769950938648330244),(928,1787965337157812228),(929,1860051520981450790),(930,1022563257273840241868556894227),(931,9335169515515287289976),(932,1823994134176776196),(933,1842008532686258180),(934,2150158270771006118234128973406212),(935,1878091758349754388),(936,3800452665381587591190),(937,3514653),(938,3547445),(939,126033542186047456325828627),(940,15237542059880044871702),(942,130307430326404),(943,76473782548158315616444590),(944,8634103167071704154309),(945,139104395829436),(946,128655344148649),(947,3318031),(948,7932928714643804070023),(949,2941239),(950,129660319644891343849947155),(951,33853833920188962826453008),(952,886454532439467932373360123940),(953,14499618272979467206722),(955,1144034165945630846),(956,139100503318692),(957,247718872374042632),(960,3449113),(962,3514649),(963,3547417),(966,3416349),(967,131956697014313),(968,138550747054204),(969,163279624388616),(971,3514655),(972,3547423),(974,132506856145073),(976,3252519),(978,3350823),(981,1108014715983544446),(982,93998336402091954316001318),(983,3547433),(984,14794766178158820032578),(985,14942340130748496445506),(986,1783483730447679532),(987,1819512527466643500),(988,846777896827854993),(989,828761848245624980),(990,2990405),(991,8855265917228494487568),(992,1080983771162443888),(993,1080963974516449334),(995,2531609),(999,631425893449098663098131611829),(1001,3449143),(1004,3547447),(1005,1135039059707306038),(1006,609136625549358428175966994566),(1007,1693419988130267191),(1008,846777897163571333),(1009,3252549),(1010,421967749342159459622661963987299036446724),(1012,77078356133924276226678990),(1013,140204712763580),(1016,197366028484630),(1017,3481929),(1018,1932101420115869704),(1020,126035018123768025208995866),(1021,3187055),(1022,14610298737421724516418),(1023,3219821),(1024,2941209),(1025,80273342496875),(1026,756685010740740136),(1027,12433582936723997425730),(1028,1026900988382969956),(1029,2924887),(1032,3514711),(1034,1134987379439861884),(1035,1143994578694602878),(1036,1080944183911415920),(1037,66498484090639526938181777),(1038,963850593599782998),(1039,140204713058509),(1040,77078356138421278247338070),(1041,68916557090809215412502669),(1042,819735405523927094),(1044,14462814868921438027822),(1045,117660026126422),(1046,3514721),(1047,1035908187637710950),(1050,3416421),(1051,3481957),(1054,2941225),(1055,108203546837467422882455593),(1056,3481959),(1059,1144031960680374358),(1060,1008886589873487968),(1061,963857187447693335),(1062,140204712886453),(1064,136905708339381),(1065,810728206269186100),(1068,657604719426961424),(1069,881506399244266231986032812052),(1072,1053943480022458513),(1073,93696104699460626541625351),(1074,107598382910851808959569961),(1075,126034354072493372836585513),(1078,1396172513025007647),(1079,1396163716931960863),(1080,9187586565073144701154),(1083,8265145769249180598430),(1084,419247152002633912475140212974033521770502),(1086,3416445),(1087,1117012568181407864),(1089,9408961004756541432034),(1090,1396163716932059167),(1091,3137847),(1097,9335137996365679403184),(1101,1117020816129425449),(1102,8560329705973257527462),(1113,13208440776058035019846),(1117,8560329705973257527465),(1128,544994935452770340),(1132,711649014467035166),(1142,1540278906820018231),(1143,1085496165339144352),(1144,124825649627337670324174870),(1145,9335178533160573698252),(1146,15237433991081509568534),(1147,626470506366951372618804306077),(1148,76473745654667421699965096),(1149,1139511323186798761),(1150,107598235332395619655786537),(1151,309518863655278770685714219024),(1152,1823994134915096582),(1153,139103590326429),(1154,139103523217565),(1158,36574359943351278141587476),(1171,8449437547607555735699),(1182,13503584177088541343783),(1183,126455112474729),(1195,1035926876180766772),(1197,9408924974859943280809),(1199,983027758704023976657954193412),(1200,1085497268139319472),(1201,1026920778719633462),(1203,138553766912117),(1205,125356406153333),(1207,1116972980930379896),(1209,1026919679208005684),(1211,1135032458745421929),(1256,1540287703718486098),(1257,2892057),(1258,6383316631413488566420),(1259,17114677420),(1260,3468379737510031573000),(1261,436896997308620808),(1262,108313439240333),(1263,1540284404713701407),(1264,3383639),(1265,2810185),(1266,1481735960290443286),(1267,31133308234813112372609032),(1268,3383607),(1269,2547993),(1270,1265576370168545302),(1271,4353679328514165358612),(1272,1071984270166614182),(1273,93393799696301145501483044),(1274,140203706269907),(1275,544759509646406076895413289100),(1276,1265559329550417975),(1277,10367601645863683375126),(1278,35666780058375667755171857),(1279,1540282755446104086),(1280,1396180759362314262),(1281,1396163716932083743),(1282,140204713017564),(1283,11363716799950764785693),(1284,262470492037476332793191841836),(1285,8744567407048492089396),(1286,139104798736604),(1287,1134995625105686558),(1288,15704883359),(1289,108203214782563847118823494),(1290,140204712886460),(1291,1116981226327769118),(1292,1139548160853319900),(1293,2892119),(1294,3800484194429417340950),(1295,36574286151893924671037481),(1296,594282856124500891624589729940),(1297,8456159262),(1298,9335137997462439387296),(1300,1085470876437389472),(1301,228700566224904),(1302,11363739315200122454036),(1303,1139543212245614780),(1304,139104060145843),(1305,626470203840285489743847989396),(1306,103366442524819),(1307,6936804533563641110676),(1308,139104999932085),(1309,8633923004393367797905),(1310,1148546559988015269),(1311,107598678058756988312379428),(1312,93091568209844249846513669),(1313,139654620700759),(1314,9335106464568734785710),(1315,128655344148645),(1316,3416373),(1317,136904768422071),(1318,10367592619970448998420),(1319,140204444549304),(1320,62871706577752443885592712),(1321,139102985756733),(1322,3383655),(1323,9335052421375286984858),(1324,139105000063201),(1325,4464359792956691103764),(1326,703187724824897537175839735820),(1327,7932928714643804045462),(1328,9076816018191838306482),(1329,131406002446470),(1330,1148557009711120606),(1331,9076843046387410083975),(1332,1121496924677243028),(1333,623994323983129723818510745796),(1334,1139539361270243502),(1335,11363716799950899028004),(1336,7261870196598804012843447135625254),(1337,12618144956902162448454),(1338,1396180759362314278),(1339,2695479),(1340,609137228278080628430487077012),(1341,2810167),(1342,89464348029142593159110694),(1343,623994626362167588914137268428),(1344,1400671166997774358),(1345,609136625549358436973200851078),(1346,140204578291884),(1347,26297162157928486757777430),(1348,3468379737511575330854),(1349,3514697),(1350,1144046255136964705),(1351,1053943479686914205),(1352,623994626362167588914137006252),(1353,140204713017569),(1354,1261030437799772177),(1355,846777897297813668),(1356,8634116660276118233255),(1357,1477237857080344617),(1358,136900472651816),(1359,153942432579592),(1360,128655545508014),(1361,169876694138888),(1362,2924873),(1363,1121499673590669445),(1364,92370050818182),(1365,828761849185280148),(1366,31435023104301719649157128),(1367,8855464068462723014696),(1368,1121499673590669476),(1369,11275468809),(1370,9335097462319832473764),(1371,1396185707164516383),(1372,9408924973757277577376),(1373,819741999438938135),(1374,136903023714438),(1375,10367592616121956859924),(1376,35060804348895834004422664),(1377,153933775536133),(1378,11437512780696078565398),(1379,99140034721629315506159624),(1380,1044961022799282309),(1381,1144046262788087982),(1382,10920927384338228887560),(1383,62870636653085369849487502),(1384,10367606130769331109908),(1385,180871810433032),(1386,1333121018595975206),(1387,9371909852130196578344),(1388,1126035161940942995),(1389,140204644991006),(1390,9076870067985173766183),(1391,66499000599473590939918484),(1392,1013431976714698785),(1393,136905304703072),(1394,138555176222816),(1395,11474397264393022095380),(1396,139654687866976),(1397,8560320698774472663204),(1398,13171443669380897226788),(1399,846777897163456533),(1400,10920940922624901677063),(1401,1085498367650930864),(1402,4169180355983011217428),(1403,1333127615330197542),(1404,1540300898461999135),(1405,136904768413865),(1406,9408893423271118373009),(1407,1139511872942645421),(1408,1544752265850683400),(1409,12101573076290661130248),(1410,2150128559605231334346751075393563),(1411,1117024657507065976),(1412,9187564043776405815503),(1413,136905372786872),(1414,1121523316177813670),(1415,66497856833787026402869393),(1416,9150553435095270719608),(1417,828761848849629332),(1418,103915996954748),(1419,128655545450653),(1420,564557484216872361450959863940),(1421,8412562077158187901096),(1422,8634089637579110858909),(1423,1049447026616762533),(1424,1612345298226176038),(1425,66497856833789775383339156),(1426,7261949424761318277202483706642470),(1427,1544791851490902024),(1428,8633904989444632739997),(1429,15704973484),(1430,950360688592978068),(1431,8892384587008160563357),(1432,940872213290279999756806357052),(1433,120960977502356),(1434,8523224525002509721750),(1435,8892384589207250927775),(1436,9372081014208897974367),(1437,1053945679247040657),(1438,1130506872912519316),(1439,9076843046387409543207),(1440,7261949424761318277198634274832406),(1441,1697908742404227094),(1442,139104060448956),(1443,2542568098802359571436761745858609155130138764),(1444,819750800968704151),(1445,1134999472658194472),(1446,1139548160853319868),(1448,1080981565830127687),(1449,8892375604550803300525),(1450,76473192193773673628631200),(1451,1400686012485501032),(1452,1022420481855627428),(1453,12101573076290526912520),(1454,1022418282630906004),(1455,13909376486572957155350),(1456,1067447680156934276),(1457,1144006672718241832),(1458,1144050653183541361),(1459,12101532530699741241361),(1460,93091568209844249846685716),(1461,1144014369299832886),(1462,819749698571018294),(1463,1080989263015518249),(1464,1085468677414166688),(1465,9372026932528314458153),(1466,8855256897381701705751),(1467,8449437547608159715461),(1468,188023401275411),(1469,108203214782563847118823462),(1470,66497856797758229383905413),(1471,9408965512754617917649),(1472,1080956277666684968),(1473,120960373129285),(1474,136905372393641),(1475,6494006103054195196039),(1476,1135006070667681844),(1477,614092617205122999913261350983),(1478,9076870068535266418886),(1479,9297978755151536250903),(1480,1130533264211607716),(1481,9335115476717939490980),(1482,139654890127481),(1483,8486322015906839584791),(1484,125355601207437),(1485,767579650548917667905291952149),(1486,788217905451991176),(1487,136904768807096),(1488,1144050653183541345),(1489,12101573076292473487368),(1490,1080994217999302821),(1491,1080994217999442085),(1492,76473671863186975331123381),(1493,1396214298694836255),(1494,76472970796818191319736488),(1495,1787965339640979460),(1496,257522057164172478927826354196),(1497,1062977070912282788),(1498,1121531563320582328),(1499,1062977070912282820),(1500,1148555360442638431),(1501,1116994974048518160),(1502,819743646491574288),(1503,1121526065091354820),(1504,4543774787472993519448473048547464),(1505,136351723749406),(1506,1396180759362060307),(1507,170432221601811),(1508,136347495350302),(1509,1117018059497611305),(1510,1540287703718486038),(1511,1053943478546047121),(1512,100064014286878),(1513,17114833053),(1514,103366375415972),(1515,77078171589914098054824056),(1516,1396180761241378838),(1517,139102986404027),(1518,19949194611137382822494212),(1519,136905171460325),(1520,136904701681848),(1521,9076820502547864535190),(1522,56826890406610085869815128988211232772),(1523,9408979024650863870072),(1524,9150589481488032718968),(1525,136354877857879),(1526,108203214782563847118798935),(1527,53199119357155448965939336),(1528,435807185773826451725500874887),(1529,87421643833372),(1530,2393596711475411674350242536931350),(1531,108203214782563847118823511),(1532,153934379614230),(1533,76774722469722402436710526),(1534,1396180759362289695),(1535,9335174030110769250488),(1536,1261055728110698504),(1537,68916889231285583149793437),(1538,8633923005492946509969),(1539,9150553421901131186296),(1540,1135043453593198689),(1541,103669742931986839857840166),(1542,8412426936178380103767),(1543,1477242807164370961),(1544,8633923004393367969969),(1545,1855540226450571272),(1546,1477242807164387345),(1547,138550747037726),(1548,107598678099293235598630948),(1549,1139543211641315501),(1550,10846928735012546469897),(1551,131957302001805),(1552,3088695),(1553,9224480049372071608498),(1554,1261037034802487318),(1555,12618104435501102194710),(1556,9408965512754617917655),(1557,103366375415956),(1558,14647174191377277050886),(1559,12618104422856248672275),(1560,9371702663459204046949),(1561,8892344075504718184593),(1562,1148556451766525975),(1563,1148555360108077278),(1564,1121531563320213673),(1565,1085498367919390895),(1566,299617157098853713080018829348),(1567,108203214755541699464142895),(1568,1148557009375502524),(1569,139104060407965),(1570,1144046255204147297),(1571,139104999932061),(1572,70729097251989369488892052),(1573,1148557009375543477),(1574,1031427680908943508),(1575,76473007712836431771902100),(1576,108203214755541699263193167),(1577,36574359997418663060062239),(1578,1540287703248683030),(1579,140204712960173),(1580,1139543212245655740),(1581,1121499673456427141),(1582,13134590744420476936269),(1583,29319661174393151131140116),(1584,810740302977540228),(1585,1121499673456427156),(1586,1396180759362314271),(1587,1950106471098654751),(1588,1544782504635310111),(1589,1044961022799282325),(1590,1013431976714698909),(1591,292182261057477734345484746774),(1592,9335137996365948010660),(1593,71637304344289428509073540),(1594,71335183677961894706487477),(1595,153933775552529),(1596,31133566489222998084861974),(1597,1693419988264583209),(1598,11437512798288398827539),(1599,11363716799950899027988),(1600,1013431975908999325),(1601,8302025724603659403412),(1602,9408852908468268695711),(1603,1085497268139327657),(1604,1135039063399170237),(1606,125906632220841),(1607,1144031963700273247),(1608,9408911461862038323398),(1609,71939646596776409890603142),(1610,9408924972660920205478),(1611,887308094182588581),(1612,584377824689863841435209760933),(1613,71335183677961894706446504),(1614,138554572218465),(1615,59488916131983744046680402108340305926),(1616,1040457421293019305),(1617,170432154492950),(1618,131956831363177),(1619,1693419988264484917),(1620,103374595089852933274525718),(1621,227055460081719),(1622,1139548160383484078),(1623,9335133486711153532949),(1624,8449626711987856973988),(1625,139650191532151),(1626,36574359997418661516328980),(1627,38387195238940656766722086),(1628,1135043461646319713),(1629,1121526065091354845),(1630,89767096033440752204529702),(1631,463924093771915295),(1632,131956697145449),(1633,1144052852139696225),(1634,138003474841748),(1635,139654889152609),(1636,76473782543651418662207660),(1637,117659958976631),(1638,136353804632183),(1639,1144037459044016224),(1640,1117024657372807265),(1641,1032535084037082625523725967380),(1642,12618104421206981230623),(1643,9076798001593970114583),(1644,1085497268139065425),(1645,1121532109115932726),(1646,292184982837838967874278178838),(1647,1540282755446259767),(1648,262463237744553761983627837444),(1649,7221082575991346526734764930252836),(1650,5172638443557390542735124527972524),(1651,1261023839924658184),(1652,8412679160296561352741),(1653,495510279398004858354699315522464291061796),(1654,1148557009912447198),(1655,136905774579814),(1656,1008926177124515936),(1657,262470492037476332790507159556),(1658,933442456991607486040481513494),(1659,8560118009301034123397),(1660,139653412757623),(1661,8744747577974843482260),(1662,8560329705974398263431),(1663,119687567288493311217205314),(1664,15772475569),(1665,170430141227061),(1666,1540300897388216351),(1667,1108014716520554631),(1668,129204495450152),(1669,11437512807084491972649),(1670,16980467900),(1671,9076870067985174806567),(1673,138554236674161),(1675,136355214262397),(1677,117661570228361),(1678,74357830308926942525276326),(1679,89464348029142593159110664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb644998c5b1631 0x1e9c4f4831b1a16 0x24641328205046a 0x289e26384028f9b) (w 0x8dc3d389e115f2 0x17e4471893303a6 0x270c3e6894b0712 0x105c20882650c12)) (q (w 0x1b42ba85f30836 0xb5c16981a91232 0xe8c157826b136e 0x26ac20884170836) (w 0x26ec68689bf1a02 0x3422135c39f00ce 0x26ac13585ad0b66 0x1c944e1426b9a02))) (q (q (w 0x26dc37786cf0be7 0x26fc1d182d30bca 0x9ac4cf839f1a1a 0x289a2fcc0671376) (w 0x1e9c4f483190212 0x105c208820515ee 0xe2c2f946098836 0x34344df86091296)) (q (w 0x19bc265848c8be7 0x17cc4db82d70bc2 0x9ac4cf85f91232 0x34044d580671376) (w 0x10442fe82af073e 0x1c3a033c5fb082e 0x1ac44df893306e2 0x9ae2fd86010d5a)))) (q (q (q (w 0x29622f9c19f026d 0x33c22fcc6010bf6 0x105c20886098e5a 0x342a3e6c5f90836) (w 0x29663d389e90d86 0x104420b841b144d 0x2bb6576857a944f 0x9a44df8b151a19)) (q (w 0x1e9c4f483189633 0x316e2658990969f 0x1f2c645c7851849 0x243407088c69a03) (w 0x344639a8cf09a13 0xbd268ac50b1321 0x42447a4d1981c2 0x4dc03781a89a43))) (q (q (w 0x105c2088199037e 0x325c2c341a98836 0x17ec13284118b12 0xf242c642658bfe) (w 0x106e5ec88ec882f 0x278443a87d90212 0x1b646144bd990d2 0x802614c5fd0c02)) (q (w 0x2c92691c2dd05be 0x44c5a04b2587a6 0x1a741854b4187b2 0x349e03982369a4b) (w 0x2c964f08a551649 0x29f653e883d16f5 0x88a694c39d1a19 0x341e36885a11a0e))))) (q (q (q (q (w 0x341a694cd29137d 0x9a62ff82690bfa 0x19744198a5509bd 0x18142b78c1915da) (w 0x16e4132899f03a6 0x1ad413489ab040a 0xce419e89331232 0x19c44db8d291296)) (q (w 0xccc2fd85fd00ce 0x4cc0d38d1484cb 0x18c408488f10efa 0x16dc4e1898107a6) (w 0x26ac36786d301c2 0x24cc5cf86ef118e 0x2c64686870d06ee 0x19c44db8601137e))) (q (q (w 0x9942fd85fd00ce 0x1b3c39389c284d3 0x316c13482650dde 0x9a4525894a84d3) (w 0x278462a426584ca 0x19763a487a284d3 0x69c62d4a4b993e 0x1f2c3c280730272)) (q (w 0x267c0e980e105ea 0x9942ef85d71232 0x4245254c19918e 0x4cc031806b00e6) (w 0x29543c28b790272 0xbe43e287cb13c2 0x1aac36483d305b2 0x69c26384a31302)))) (q (q (q (w 0x16ac4b285ff0c02 0x1adc46380e104ca 0x316c60c89ab0ade 0xddc1b8893306a6) (w 0x18042fd870d1a1a 0x34a60e582f49a0f 0x129c3bf874f0b19 0x17fc2fd81a70272)) (q (w 0x24640398c5b118e 0x384683899f0bca 0x17ec386835304ca 0x24cc1bb88c70c02) (w 0x26da3a7cd0d06e2 0x341e13285e70e5a 0x81417b8b250f89 0x149c683891903a6))) (q (q (w 0x1adc16d82650b56 0x1f344db4d079a2a 0x267a3e6c2650bc2 0x252c4c087cd1a0e) (w 0x1b3c36a86d31386 0x30644d5874f0d72 0xddc1b883531266 0x17ec3008d0d0e1a)) (q (w 0x12c439387aa8c03 0x18044df8a270ab6 0x99613286e918b6 0x18062bc8aa507dd) (w 0xbda369c1cb046d 0xf923a7c1d30d6e 0x7c5ee405580aa 0x4d41fb82030336)))))) (q (q (q (q (q (w 0x2f1c6328319026e 0x21cc3ec87871516 0xff4360810110ea 0xe44039894b11c6) (w 0x175448c899f0716 0x9944dd896512b6 0x19cc23686710b56 0x7e03385fb0bfa)) (q (w 0x26ec1a983771a11 0xe2c4a547ab84ca 0x26fc68687ab05b6 0x345a3d5cb191266) (w 0x13dc1fa47cd84ca 0x260445383d300de 0x9ac3e68c290916 0x26ac35e87ab08da))) (q (q (w 0x16ac13289bb003e 0x17ec2fe86730ce2 0x1cac4dd401f80ce 0x264400f89c304ca) (w 0x13144c044f7936e 0x2e6a3e6c1090f57 0x35c1b7817d1732 0x24cc681898091c7)) (q (w 0x231c28688e3098a 0x4d40d48137034a 0x21d43c387d90f9a 0x7c4e186bb0dce) (w 0x1cc13289bb04d6 0x229c33885ab1232 0x17ec2fe86730916 0x1c8c58c41a980ce)))) (q (q (q (w 0x7f456689330f9b 0x6a44a586df0b52 0x2a2c11683cd09ee 0x1b9c43a88730f5e) (w 0x17744cf891900e6 0x270c35d85ff0baa 0x9944dd826b003e 0x19cc23686710b56)) (q (w 0x19c2fd89b70bfa 0x9ae1e987aa8353 0xfd22ffcbaf0f69 0x9ae4398a8b04d6) (w 0x26ec00f87cd1385 0x7ca3d5c9b704ca 0x9ac65347cd805e 0x229c03787ab1266))) (q (q (w 0x6a44d584f70916 0x19c433985ab08da 0x1aec03385fb0bfa 0x26ec4db801f1386) (w 0x149c66f401f84ca 0x15f40ee857880cf 0x77616e82f68353 0x11f2135c8ff0ede)) (q (w 0x1cc1fb447d900e 0x1ed4101874089ef 0x26442fc8d128bf7 0x17e613289bb003e) (w 0x17f607e81070e95 0x9944dd87350bf1 0x1641f1401f803e 0x9962898c4280b3))))) (q (q (q (q (w 0x22122fcc48b0ce5 0x1eae294811113fe 0x932403c20b1681 0x41c09a488583f6) (w 0xf6425c48a780c2 0x83a463c5fd0e96 0x83e11982370526 0x8ca471c06d046d)) (q (w 0xdc45d648ff808a 0x24ce34b85a49233 0x23724a5cc1712a1 0x254a4b2c1af037a) (w 0x1eda4c0c951109a 0xdc41d447b785c2 0x267e61687b49323 0x2caa4d5c38b12a1))) (q (q (w 0x180c2cb49b7803e 0x8da12ac71504aa 0x83a00ec015003a 0xac43da45978f3e) (w 0x73413982f48563 0x18fc2b88c909377 0xddc45c49bf8baa 0xadc15987b49387)) (q (w 0xac615a82b08567 0x1ed20eec35703b9 0x10144a942b583fe 0x2e4a513c9cf1276) (w 0x184c51783531a52 0x23fe01d88fe954b 0x12e402080370465 0xac630403791fe)))) (q (q (q (w 0x7341ac82f491ff 0x1db6086876c9633 0x1b5c2b8863f1a39 0xf5403283f29657) (w 0x250c3bc892a80cb 0x1a7c2c34b41932e 0x30a62ea85869833 0x7ca086c10d1789)) (q (w 0x15c46144bc58c42 0x275e00f89d69853 0x1072136c01f04d9 0x7c508441d803e) (w 0x28f600f8a3c9423 0x2a3a53cc01f14f1 0x7c5484a8f803e 0xdae00f836a9523))) (q (q (w 0x29aa1b3c01f06cd 0x7c5504a6b803e 0x2c5e00f8b169543 0x2ca253fc01f14fd) (w 0x7c59b4b29803e 0x23be00f88ee966f 0x2cea523c01f148d 0x7c0944b3b803e)) (q (w 0x29b600f8a6c8253 0x2d52003c01f000d 0x7c51d4b55803e 0x2bf600f8afc9477) (w 0xb32522c01f1489 0x7c00542cd803e 0x3600f800c8017 0x9c22b1c01f0ac5))))))) (q (q (q (q (q (q (w 0x7c3af4271803e 0x1d8600f87608ebf 0x2182616c01f1895 0x7c3ce4861803e) (w 0x2ae600f8ab88f3b 0x2cba512c01f1449 0x7c6244b2f803e 0x2f3e00f8bce9893)) (q (w 0x3012608c01f1821 0x7c6564c05803e 0x1d9600f87649897 0x339247bc01f11ed) (w 0x7c58e4c5b803e 0x7e00f8a98963b 0x28ca429c00710a5 0x344124a9986ee))) (q (q (w 0x3440a4c61800e 0x34005882e995b 0x1a7c3904cdf800e 0x31e09e80c699cb) (w 0x2842683c62f0ce9 0xdb44eb4d0996e2 0x275a689c3a91a1b 0x344e6898d15858e)) (q (w 0x259445f81b71161 0x3400588529a2f 0x345668a83a890a7 0xc4a68ecc6710e9) (w 0x201251ec371147a 0x275a402c007001a 0x345668a8d2b86ea 0x291464686fb0a1d)))) (q (q (q (w 0x28a415e8aff0eca 0x1d92287c3711322 0x4a24c8c3a90702 0x2bfe4c88a29870e) (w 0x32b2696c56f0af5 0x12e2656c0070016 0x9b2697c11307aa 0x3092698c2bf0596)) (q (w 0x6dc46b4d338206 0x40c0cd8cb49a6b 0x9b269cc6bf1a6f 0x3a1c9c3950726) (w 0x34ee003800d0016 0x1c4269ec2830e29 0x1bd43fc4d3f94da 0x31e16f80c68deb))) (q (q (w 0x31823fcc00b1009 0x1a9c45d48058016 0x180c2bd4c61966a 0x34d669a89429a83) (w 0x350e4a18405132d 0x2cf61b88b3d1471 0x2842191c1fd0645 0x351e1d48d45858e)) (q (w 0x15aa6a4c3751421 0x17746304d4b88fe 0x30663098c1898c3 0x92a6a6ca190bc6) (w 0x2c5a6a7ccf703f6 0x35464c88b29057a 0x2a0e2ef8a830b49 0x26da6a9cacb0b41))))) (q (q (q (q (w 0x35426aac2e51556 0x346c1284d51837a 0x35662ef8b9e9aaf 0x28426adc1e31569) (w 0x168251bc36f146e 0x121c43f4d5d8c86 0x302c4764d5f8902 0x358608481329817)) (q (w 0x352a6b1c54710fd 0x186443f4d658a8e 0x19ca6b3c7150df2 0x11545824d698c92) (w 0x35ae026896e960b 0x9b25f8c07517e1 0x10e43154d6d8c42 0xa441364d6f8b12))) (q (q (w 0xb9c0ef826c9ae3 0x2fc26b9c30d0626 0x1a5c37742c98592 0x8242ca4bf19472) (w 0xa0c1d446358c6a 0x2a0a6bac1b71422 0xe4446a4d7794ce 0x204c3ec8ca29af3)) (q (w 0x2c9e59388ec9af7 0x21fa26dc4db026d 0x264a6bec53d0a8a 0x34926bfc9970e4a) (w 0x1b3c61c4d8183ce 0xdcc3238a909b07 0x14a46bc4d85962e 0x225e03788969af3)))) (q (q (q (w 0x361e136801f1ab9 0x27c42308d311aad 0x86459a8c6105d6 0x41c031813485d7) (w 0x22ce1e988b293e3 0x162a6abc3d519e5 0x1f1c0994d898d32 0xf4c4788c129b17)) (q (w 0x1f646814c138c62 0x363e586898c9b1b 0x35426c8c19f1155 0x179457d4d518662) (w 0x1b2436689469b27 0x365e0a681749b2b 0x26b26ccc5e50ddd 0x2a0a6cdc5e70bbe))) (q (q (w 0x32844d74a838da2 0x35246a34d9d879a 0x367e1c589cc9a8f 0x186c4db4da18a72) (w 0x369623c83f49b47 0x158a0a2c145031d 0x251a0c7c66506d6 0x26826cdcd9b15f6)) (q (w 0x4ca6d3cb851b26 0x35145474da98efa 0x351e0db8d469a8b 0x29126d5ca550ee1) (w 0x2f844c54a45853e 0xf545434dad931a 0x1f646854daf8406 0x36ce5228b289b63)))))) (q (q (q (q (q (w 0x36aa5b3c47916cd 0x15ec41d88330f5e 0x275a6d5c56f03a6 0xddc50a4c5798ae) (w 0x298e53187dc9b6b 0x239254ac1ab1529 0x1e841594db78712 0x26da3d0c20f046e)) (q (w 0xdc41fc4db983da 0x2c6443c43f98672 0x24ec1b88c6290f3 0x248a6ddc6a30dee) (w 0x27526dec3390666 0x294c42d41498292 0x202c2bd485b85ea 0x27563648bec9017))) (q (q (w 0x4d2529c61b13ad 0xdd40fd4bed8f8e 0x370630d8a109b7f 0xdc464b4dc38e1e) (w 0x37162c3858906ea 0x7ca6e3c3711699 0x294c26e4dc98506 0x161c5e2858a9b97)) (q (w 0x268c2e189c4978b 0x373e02b85a49b9b 0x374648885c91315 0x942557cb6f155d) (w 0x30c44d34b6f8eca 0x24842e789c89863 0x264c2e0898a9ba7 0x24b42e489068b83)))) (q (q (q (w 0x354e6a985a49bab 0x26da6ebc10311cd 0x1eb418f48fb91f6 0x34d23d6c67f0cf6) (w 0x353a6ecc1090206 0xbd26a7c3310422 0x3a43ce4ddb8f8e 0x377e30c86769bbb)) (q (w 0x9b2584c69f1611 0x1a7c37d83c30c86 0x19043bb4de18c36 0x186c1364de38c7e) (w 0x1bec1ed87151bcb 0x19c21edc7110d3e 0x18643bb429d853a 0x34b62d98d2c9bcf))) (q (q (w 0x2d3214ec2a70539 0x184c34b86991936 0xc0f94c9b8bc2 0x104413e85889bd3) (w 0x37b60fe85a29bd7 0x74c4a987711365 0x2ece2ea8bb29bdf 0x12da6b6c6fb1ad9)) (q (w 0x18409b4a7b94f6 0x1c446b687149be3 0x34f455a4d6d86d6 0xef45e24d3d8c42) (w 0x37ce655877c978b 0x5420e6c1cd05ed 0x44c6d74df589ca 0x127e2a5849e9b5f))))) (q (q (q (q (w 0x317247ec5b311f9 0x1b3463e4c5d8b86 0x1f7e35887de98fb 0x28f2086c6cd0219) (w 0xce45f84a3d866e 0x31fe3588c7e97e3 0x304212ec27704b9 0x1abc50f4277873e)) (q (w 0x287e2498cd4873f 0x2fda520c6b71481 0x1b2c6854bf78d92 0x1db6171876c9823) (w 0x344a4c8c3311321 0xcdc2874cd5866e 0x344e0de8b2e8a1f 0x34ba063c0dd018d))) (q (q (w 0x1b2c31a40dd8d9a 0x2bfe1988afe8c6b 0x2c92697c5db1bc1 0x1b345ec4b258d92) (w 0x201e366880697b3 0x28da6f0c3371a11 0x1b2c3d64a37866e 0x2fd63648bf48f5b)) (q (w 0x29f2538c20914e1 0x38469c4a7d8b66 0x36ae2d98daa9bef 0x1dc2175c5dd05d5) (w 0x1b24463477183a6 0x63e2ee818e918f 0x16141a180030eb9 0x1a8c38986a9095e)))) (q (q (q (w 0x3cc1898519061a 0x240c482434386fa 0x9de195827686fb 0x1db2481c5b117ed) (w 0x6b4164476d892a 0xb260db8de0835b 0x329a482c6cb14e1 0x1adc6d54a718d76)) (q (w 0x36161bb8d8497ef 0x1c52600c0731801 0x16fc4d64dab8b02 0x1bec6f24de18ba2) (w 0xdac6f2c7110e2a 0x146c37c880486d7 0x1bc09c451b8e22 0x24bc58589349bf3))) (q (q (w 0x37f639e87709bf7 0x14fc6b14dff94aa 0xbac23080589ac7 0x247202cc0c11942) (w 0x1dac2cc40c187f6 0x1dae3ac877c85d7 0x2a1a650c1d105f5 0x4243668c0b0d22)) (q (w 0x8143f8883e9817 0xda61b48b1a8fe3 0x15c42eb864b1105 0x44453d886e907f) (w 0x21c2437c6cd0a72 0x15aa438c7770c9e 0x21fa0d8c1b11ac6 0x29b46b948838902)))))))) (q (q (q (q (q (q (q (w 0x174c2e3891294f7 0x2e062e98b809c03 0x32662b88c991765 0x380e4d385af1365) (w 0x9b208ec11d102d 0x266a5edca6d17b6 0xeea702c5c70b76 0x381e005800d000e)) (q (w 0x2732704c69f0e21 0x132c4954e0b8996 0x1cc0e98ac09c1b 0x2b06488898b1256) (w 0x74c524883510b5 0x27ee4fd813290b7 0xb7c07e8d8b05f5 0x12ee25d81329b17))) (q (q (w 0x2712669ca4919a5 0x32ec47c4e0f95c6 0x32645174e118c26 0x1fe264cc5d50c26) (w 0x1972709c5050a2a 0x2e8c10780fd0782 0x1ea43f788a7026a 0x1e8270ac0730efe)) (q (w 0x1e0c4f0873d006e 0x1a1c34982dd0efa 0x74c0398ac10272 0x132c4c5898f0d6e) (w 0x28ae42d8a2a806f 0x66c560c38911b9 0x14641bb8db29c2f 0xccc2658e17117e)))) (q (q (q (w 0x132c4a14db38332 0x2b8c01b8db31c33 0x1d9e3b387a29b67 0x2ca23d1c5191885) (w 0x34ac50a4b298372 0x268c5e5885a9c37 0x4d40818bc29c3b 0x1cc2e5885b0efe)) (q (w 0x247449b8c991346 0x19844324e1f8a16 0x1f241e0883707ee 0xb743cf82fb0e7e) (w 0x8dc3d0820f01fa 0x1ea43f788a7026a 0x387435b81d30efe 0x1cc4b689b91346))) (q (q (w 0x172466940fd8ba2 0x187c1e3858c841f 0x40c1c488d48cc3 0x291652283a88f43) (w 0x92c67b828703f5 0x1d1e28287469c3b 0x1c4214fc29f04d9 0xb46624d2f9a5e)) (q (w 0xdd46a781289c43 0xcc41ed82d300b2 0x2b2a02cc50b0dbe 0x38242d088bb0556) (w 0x1641d082190dbe 0x16657f850b1c36 0x34ea1edc33d1ab1 0x2b2245dc5050a2a))))) (q (q (q (q (w 0x28fa565c57103d2 0x76e0ed8a410782 0x257c2498c5d0ff9 0x37043d14a3f896e) (w 0x189444180ba9483 0x1c4450886f9051a 0x2da2441c50b168a 0x1e146004b698d6e)) (q (w 0x340a62ec91d0fae 0x388e3be8d4f93d2 0x2f12712c50b1c35 0xf8c2e883f30006) (w 0x383c2d083cd08c2 0x15c42eb8e11161a 0xf8a5e2c6d11316 0x16942d084610016))) (q (q (w 0x1be4257801f078e 0x15c434b86a10df6 0x117c2d44e0f8bb2 0x1a7c37c855908ca) (w 0x142c7074e278d2e 0x6d60da8c329c1f 0x1a8437c8761095d 0x38a60dd8c328ec3)) (q (w 0xed2570c46d15c1 0xf241e3800b001a 0x38b61dc84ae9c57 0x355a10ec21d06d5) (w 0x355e1fb83f5077e 0x38be03183d513b1 0x1c4451986211c1d 0x2912707c265037a)))) (q (q (q (w 0x1cfc2cb4e31837a 0x38ce67d89b68b2f 0x38ba6f8c1071be1 0x38cc1324e2f820e) (w 0x383a719c519037a 0x32aa707c51906ee 0xddc7184e358a4e 0xf2c0018abc9c63)) (q (w 0x184c33a86a508ae 0x2af615f8d5d0c32 0x2842697cd2f1885 0x22fc46e8d1719f6) (w 0x63c10a8abc9c6f 0x190c2ed86d111ee 0x1d820c7c51906d6 0x1c442b1867508ae))) (q (q (w 0x38440b283770586 0x14641b58643031e 0x132c2ed86d1117e 0x14641bb8d2e831f) (w 0x1d862e884f68ac7 0x205a47bc77d026d 0x389445f4abd85da 0x38cc4a94d2f919e)) (q (w 0x38e66978bd31332 0x2664707833f1c61 0xc546978bd30a32 0x42455d4d2f9c72) (w 0x141428a88529577 0x16a411f859e9c1f 0x12da11fc6970d3e 0x43c4af4e398926)))))) (q (q (q (q (q (w 0x7fc53a410f8e82 0x2ce04f80b29c77 0x2e0a089c11310c5 0x218e42d886701ae) (w 0x1d3a433cdc10e29 0x29245b44e3d85b6 0x280c63787d102ae 0x239a71fc11105b6)) (q (w 0xa8c0944e4190ce 0x29540214e438752 0x24d4396893a8087 0x29f432c8aec9c8b) (w 0x19662b781d30d6e 0x29f64e2872d1399 0x29f4576c72b1889 0x2d0e5a187de94fb))) (q (q (w 0x3840848e230265 0x8143b58132988b 0x372a723c10905b6 0x1f1c63f4e499a56) (w 0x21a2726c1331c97 0x39466538e4f9956 0x329a729c1a71889 0xb6c2de820516be)) (q (w 0x39561c5890896bf 0x29244f08c2705f1 0x384099877f0efa 0x309e16d8109034e) (w 0xbe272bcdf30265 0x278425b89ff0cfa 0x39663bf877d1492 0x396e08180e1184a)))) (q (q (q (w 0x4ca72ec9e115f1 0x13c46ab4e599cb2 0xfd42b283c1079e 0x172c038847916ce) (w 0x97c0728b1889e3 0xa6c31d88550e7e 0x114401f868b0e36 0x22240c684b5096e)) (q (w 0x4fc52487971022 0x1f443eb87d9027a 0xb6c0888a0318de 0x4cc71a877c807f) (w 0x253a09ec0e1034e 0x38472c413f8712 0x34743ef425f8206 0x2d9e3588df688a3))) (q (q (w 0x41e070810710f1 0x1f5a68ec3a11b95 0x4446818c8b9916 0x38d60708e469b97) (w 0x391e07081a71c8d 0xdaa72fc4791149 0x398628c836b870e 0x254a5a1c1111685)) (q (w 0x12c42664e63936e 0x398a733c55b1ccb 0x67412f4e6985b6 0x4445408a0284bf) (w 0x149c0ce803e9503 0x12443478ce2807f 0x338e42d877e833b 0x1d42735c0d71969))))) (q (q (q (q (w 0x27846544e6d8222 0x32a643a88690fb2 0x1b9a737c6bf07fa 0x1b9a654c6bf1952) (w 0xc2a3d6c7ad19ea 0x163267ac33703be 0x1a8c67a44ad895a 0x39c61b88dc31422)) (q (w 0x1eae4f489e10f55 0x12f2739c06f1155 0x1cfc0c686390c6e 0x1b43cb88890e36) (w 0x1a2c24a806900c2 0x21bc2ae87d70fb2 0x186081820510da 0x12f6655877d17f1))) (q (q (w 0xdc43a38d671471 0x25bc03a841c90df 0x306c59e80ed01ea 0x102c19b82d306fa) (w 0x359e4378483082a 0x39d613082630735 0x1aaa73bc1090ea1 0xf4c5404e798936)) (q (w 0x143ae4e7b91a6 0xbfc17884af1cfb 0x39fe61388b485ff 0x230a740cc271161) (w 0x3a040888751184e 0x97c45c4e7f9cfe 0x97e6ca8e7f11ae 0x22526ccc33d1b31)))) (q (q (q (w 0x159472f84791cda 0x397e50187d7105a 0x22c44708e3511a5 0xe9405b81a31cbe) (w 0xa0462b85eb149e 0xe3c09484dd051a 0x38d65e986cd13ae 0x159423c8dcb111d)) (q (w 0x17c09b41a38346 0x68c05b80b50332 0x280c3eb8785105a 0x1f145b441a38222) (w 0x234c46f80e11956 0x315c16d81a31162 0x1374146828109da 0x119c22c89d70252))) (q (q (w 0x312c28284b10aaa 0x156c1c786f717a6 0x1714669877e8347 0x25140818c2501c2) (w 0x253446b89091172 0x34ee6e58d3a88cf 0x192c234845b1c69 0x4a426e860308ce)) (q (w 0x2f4c1c58c57071e 0x2c69d88d89c6b 0x33b269dc00d000e 0x34ec27681a31c6a) (w 0x315c26e860308ce 0x1bdc62585050716 0x2f4c1c781290fd6 0x192c72388e08347))))))) (q (q (q (q (q (q (w 0x14a467688b111a6 0x1b3469d81a30a3a 0x1fac62b838b08ce 0x180c37b8c4b0a0a) (w 0xe3c5e9812909ba 0x119e65588f68347 0x274c2b24ced8212 0x40c07084770262)) (q (w 0x33b44a688d71172 0x22c462288d693a7 0x92402f89d30a52 0x1aac1788009044a) (w 0x34542b984a30332 0xa040d1833d07b6 0x312c26e84ed050e 0xe144eb8c570252))) (q (q (w 0x2f4c37b838b071e 0x35e425e41a38d9e 0x277a140c38b1246 0x11dc1e985651436) (w 0xa0448383db125e 0x6841c78c4b09da 0x35e446a89350206 0x2b420d1c6f70346)) (q (w 0xa0672c81330d0e 0x128e3be89e113bd 0x68e7338e490345 0xbc24e9c6cd184d) (w 0x33635584af019a 0xfa0d1c3910345 0x22d201fc8c1133a 0x18250dc8d31b96)))) (q (q (q (w 0x233c45880618342 0x1b342588c8f1c8e 0x2da2568c315075a 0x3846128c278f8e) (w 0x33b60d084bc988b 0x309c09b4d3b8212 0x35e603980e1034e 0x12c46478d3b1162)) (q (w 0x237a69dc10905b6 0x2b4469d89a7007e 0xc541d686cd1436 0x2b4673d8914807f) (w 0x2fdc4d3806111bd 0xeb436684b1191e 0x2e5c6764061862a 0x180c568806111c2))) (q (q (w 0xfc28c85631886 0x12c46478657062a 0x278457c8914807f 0x3094199877d1616) (w 0x234c45a89090206 0x1a4c53940619242 0x31144f089fe94e7 0x2b4669981030efa)) (q (w 0x2da25cbc8cf11d6 0x1df452489e114e6 0xf4c03981390efe 0x22c407081a714e7) (w 0x12c46478b97197e 0x2e5c65f88de972f 0x2c2a5cbc03f00c2 0x2b4445c4c458666))))) (q (q (q (q (w 0x2b444614ced91ae 0x33b41998b0b11c2 0x2514622899a95a3 0x1845cb8ad119db) (w 0x18601f84b1191e 0x235a568c9b71211 0x26dc5cbc947197e 0x158c621861b15a2)) (q (w 0xfe01f80610a32 0x161c1a9869f1699 0xccc70884a704be 0x178464d8bb50a32) (w 0x323c01f88f90c26 0x42472b403f8962 0x2b5c45a80e1034e 0x180c0c340618962))) (q (q (w 0x1f2433883c3106e 0x4a41d382f70c86 0x176c58586b706a6 0x29644208770830f) (w 0xc7c46788c10faa 0xb6c36682051c8e 0x35e4461425f8212 0x2c2445d47719336)) (q (w 0x61c6e087150e1e 0x176c0e98d790b96 0x269c09e88c0830f 0x42412f8771030e) (w 0x18652082db00c2 0x254a09ec3891211 0xe240d380e114e6 0x25120c3c13d17e6)))) (q (q (q (w 0x61e03081870712 0x1dba12fc6d519b5 0x8cc27882dd0526 0x1fcc4188b691376) (w 0x1e0c3c38a490e7a 0x4e426984f18efe 0x252429385cb00e6 0x3846c583ad12a6)) (q (w 0xe240e986b7034e 0x311446147718cae 0x1dc467648bb9172 0x18409e81871176) (w 0x116c00340619482 0xe9c0f986770ce2 0x163c34f8b4d06ea 0x141428a84a70b0e))) (q (q (w 0x184c2f08c9b176a 0x18401f413d91f2 0x40c25e403f827a 0x2f740a08cf280c3) (w 0x1e640988189017e 0x18dc1df83c10f0e 0x2fd44f38813040e 0x16cc0398af9143a)) (q (w 0x2c2c6fd89570ade 0x40c0d080611b7a 0x249449886571cce 0x1860d1893b0a4e) (w 0x22dc03981a708cd 0x42473b892f0ac6 0x61c1c48922830f 0x24ec293806111aa)))))) (q (q (q (q (q (w 0x4f401f8907125a 0x23aa01fc1a31cce 0x20f45664061997e 0x20d40ed41879642) (w 0x376c09c44bd9492 0x134c6c584f08c6f 0x74c35b80e10272 0x1c3a278c0730b96)) (q (w 0x38741258cf71b7e 0xb6c0848c788ee3 0x1464623483d92a6 0x24960848a1c9177) (w 0x4e40d9806f1131 0x2874070877d1576 0x249445c85b1164a 0x22ec5c2883d0a4e))) (q (q (w 0x6640fe8c390d2e 0x20f6169833d1c86 0x20f44a28cb7134d 0xb4c5c2877103fa) (w 0xcf461c86970bce 0x2ffc2538586907b 0x23d46d449318c26 0x230c084852701c2)) (q (w 0x195c41e8d9b1366 0x6640fe88bb07b6 0x1a6449887711c86 0xcf42f38c390d2e) (w 0x149c492483d85a6 0x24b449d89231bf6 0x24c43b881fd107a 0xb4c61c86970d32)))) (q (q (q (w 0x2e142f38657067a 0x23d66c68812907b 0x19a492cad307e9 0x19f44fc492d91ea) (w 0x353437c8e2a9377 0x1be450c49f99432 0x19042538e2b14b3 0x29ce3098bdf177e)) (q (w 0x68c733883d007d 0x2fdc32f8658807f 0x1a3c1754659840a 0xf4c175ca87063e) (w 0xb6c36685b9040a 0x338c600483d8212 0x6641de84da95a7 0x2b4c06b8a21095e))) (q (q (w 0xddc3d188bb0d42 0x269c6bc88cf0a32 0x1cc2e8810905b6 0x169256bc9c908ee) (w 0x1df41e689e90646 0x3840d38c01124a 0x1cc08482db0d9a 0x187c37c88708647)) (q (w 0x14643d18d6d1176 0x15c42eb8323119e 0x33bc2e8847715ae 0x2724733883d1366) (w 0x334a191c1a3007e 0x69c70a84d30cbe 0x197e0e9807301c2 0x1cf408187831529))))) (q (q (q (q (w 0x23ac4578b73046e 0xddc52281af0372 0x164432f88cf0a32 0x27244d385eb03a6) (w 0x1cc37785ab12ea 0x254c36a803f0666 0x68c4908e670646 0x26cc1c480608cbf)) (q (w 0xccc377865f0bae 0x248419189530daa 0x22a2191c1a31cce 0x6640dc83bd0a5a) (w 0x2b4c06b8a21095e 0x22ec350878f00e6 0x232428c83770f46 0x42416d89a11af2))) (q (q (w 0x149c6f98c008a5b 0x1e3e37c87c08cbf 0x35b445d861f0c9e 0x38469e88c90822) (w 0x2f7c2b8865f195e 0x14b473b89ad0bae 0x13c2296c91b0a4e 0x287c6ab44f1834e)) (q (w 0x1fcc23c80db01c6 0x1e0c4548cd313c2 0xf3c0dc877f0efa 0x276c5228603026e) (w 0xddc3d181030342 0x13c44648db70a32 0x13c603989b512d2 0x175c4d68cbf1b6d)))) (q (q (q (w 0x1bbc2d584f11342 0x14b44a686d50666 0x1b14293872d1236 0xc8e01f8e670646) (w 0x6e44ed806f115d 0xddc6a28a4511d6 0xf4c72988cf0a32 0x94416888ae89e3)) (q (w 0x26cc19e84f08a5b 0x323c25a44f187b6 0x4cc3be89e10712 0x40c511483d8962) (w 0x233c1688b2890e3 0x20f403780e1115e 0x2bfc0cc8871124a 0x11dc2db84f112a6))) (q (q (w 0xf6c4d9833d07a6 0x39141918e671392 0x24b2278c1a3007e 0xf6c4d684b116a2) (w 0x391419184f10e5a 0x20f6733803f0346 0x31a496c1031b6d 0xe2439f88e5092a)) (q (w 0x18c0358c1d0f3e 0x25344b480e10262 0x1bc6d240c78f0e 0x31c46481b91152) (w 0x204c40786390fe6 0x24b425a8a1d17ea 0x369c0cc85ab0ade 0x20f44a68aff15f6))))))))) (q (q (q (q (q (q (q (q (w 0x1cb41ed89ad16a2 0xc8c11384f10a4e 0x12c40d1803f1c8a 0x157c492403f9cce) (w 0xf4c0398751018f 0x1a4c17541a38212 0x16fc0d143239816 0xfc1be88cf034e)) (q (w 0x141428a877689e3 0x19043218a6d1c12 0x12d22afc5a30b4a 0x27842af83cd018e) (w 0x4dc114877d03fa 0x29cc4d380730b96 0x13c44d98cef0bb6 0x233c0d38e670212))) (q (q (w 0x2762278c03f06fa 0x306c1c940c7818e 0x31c07b8a790952 0xdf446781a700c2) (w 0x26cc1e985ab065e 0x1cc01f834f0bb6 0x399c27889530daa 0x31e01f8c2d1242)) (q (w 0x12a418985810bd5 0xdc442681c709ba 0x175c3e744f18672 0xdc442681c709e2) (w 0x13c601f8e670672 0xc4c2afcba50e1d 0x2eb428a84a91b76 0x18e61b8833905e6)))) (q (q (q (w 0x1de43cfc4a91b55 0x68c4a98a27069e 0x174431c8be11366 0x27240d3833906e2) (w 0x31c2788921119e 0xfc1be82f30e06 0x2d1c0e040c79cce 0x370c3af861b0cda)) (q (w 0xc4c3518b990e1e 0x21443ce84a918c6 0x2d541fc8369175a 0xda61b8833906fa) (w 0x17845da86991261 0x157a1fcc33906d2 0x12a463183130d46 0xdc419c8bad0a2a))) (q (q (w 0x25346dc877889e3 0x2f844d68de10346 0x232419c81a709e2 0x31c39683f91236) (w 0xfc1be8e670ab6 0x2fc42548c62818f 0x30e434e81a386e2 0x31c01f833b0bce)) (q (w 0x10cc5e0455f9cce 0x91c1c682a9087e 0xc2c3b2826d0c52 0x291435186fb19ea) (w 0x2ea44288a390e2a 0x2fc231cc3710676 0x19b662685e50952 0x318c13086a31991))))) (q (q (q (q (w 0x18e428a84a914f6 0x18e61b8833b06fa 0x31c2af83710cda 0xfe2ad8e67007e) (w 0x35c0708e33119d 0x1b9c19f886b10b6 0x269c618896b0a16 0x273449d89211332)) (q (w 0x23aa063ce491486 0x250a2afc8cf1bee 0x294c549466d8716 0x233c070885a8ebf) (w 0x142c3738e3110d6 0x26644d38c3112d6 0x290c4e6893b1242 0x21e2063c0c71c92))) (q (q (w 0x1e1c3aa87cf914e 0x329c070883d90ea 0xd4c094893f0522 0x1ac42858b451932) (w 0x24844e08999119e 0x290c4e6893b12ea 0x31c30987a318ae 0xef443240c7807e)) (q (w 0x21e63508603095e 0x229e298849313a1 0x75c04cc9f10131 0xd4c09482f50522) (w 0x38446981db10ce 0x171c48b890b1bee 0x24b41b588b4925b 0x21ac3c38755106a)))) (q (q (q (w 0xcfc2e386e710ea 0x244c4b5891d0a16 0x3504386436b923a 0x218c3a786a10d22) (w 0x218e0e988350a16 0xd4c5a288790e21 0x142c42d80d710c6 0x3843e74863906a)) (q (w 0xddc09488c10522 0x1f3e4ae899d06a6 0x1f3c43ccda31689 0x21ac3c3875510c6) (w 0x25ac2e986e710ea 0x15ec0e2822c8f9f 0x15bc1e98237106e 0x26bc3d487ef0f92))) (q (q (w 0x38470f885b05ea 0x1c0c1a983771196 0x172c03981d30d6e 0x268c44687ff10f2) (w 0xfc38187cf0e72 0xdac19f850b0cae 0x71606386c51cca 0x4dc0cd839511a9)) (q (w 0xddc09488b70f42 0x21e44838073067e 0x1b9c43a8787067e 0x71449b8dd512d6) (w 0x71606386c51cca 0x396a1b5c15b1c7d 0x284446983958a72 0x1e86362835306ea)))))) (q (q (q (q (q (w 0x186c0db8a1b15a1 0x22d43d08b45148a 0x218a3d0c50b1c62 0x1b9c43a886b0eaa) (w 0x1ffe36287cf8b92 0x237c29c8e5b1181 0xd4c3628a110ffe 0x25123ffc37506ee)) (q (w 0x1f3c46088df1b96 0x291430d81b7136e 0x25ac71887ff168a 0x3023e7c50b0d8a) (w 0x28443c288e70336 0xd4c1ba82f50f96 0x280c4a747ff81c2 0x3043be89b713d2))) (q (q (w 0x291430d8199142e 0x232c07087ff168a 0x1f3c4d18e3103a6 0x2fe23d0c50b0f42) (w 0x22dc46a81030336 0x1b1437388750f0e 0x1ffe6a48b368f9f 0x25ac71887cf036e)) (q (w 0x1e8449b89071baa 0xfc0e28e650a16 0x284446e41c5818e 0x1f3e2e98b668f43) (w 0x23741c48d031285 0x21d43ec87cf10c7 0x22fc35885d30dce 0x1b1449589951222)))) (q (q (q (w 0x19ca3e7c6130f46 0x1f34257487988ca 0x1e746b447cd8b1a 0x11fc496c3650252) (w 0x1a8437c87cd1c56 0x2d1438683750d3e 0x71430987cf0a16 0x30da063c03f018e)) (q (w 0x11fc61d41c58a7a 0x32a23e7ce2b0c92 0x81459049318222 0x24c629c893092bb) (w 0x1de419587e103ed 0x23aa4cec37105ca 0x1cc09b819b10ce 0x42437388750f0e))) (q (q (w 0x30c446789810d5e 0xdf43818921134e 0xdc460d899d109a 0x286e29c8ca893e3) (w 0x234c510c1b71ac9 0x192433a85ab1436 0x1e7408486af08fe 0x244c3fc890917b6)) (q (w 0x28e437c86fb1836 0x3443388d88ff3 0x39aa50dc00b000e 0x2c7c2574a538332) (w 0x29e651c86a104b2 0x1a841b88b8304a9 0x1e1c60042559472 0x235a568c6e710ea))))) (q (q (q (q (w 0x2b4445c8d3710ce 0x21ac41a825501ae 0xdf435785c90dce 0x18643fc884d1486) (w 0x306c4ce8371168a 0x66c4fd4ad78a16 0x288446f49fb8a72 0x35c568867d13f6)) (q (w 0x192433a85ab14f2 0x2f6c3ce810908fe 0x2b5c46089450802 0x26741be89f10ff2) (w 0x1bec4268a431836 0x18642858a390df2 0x39940638371168a 0x66c6f980c08ff3))) (q (q (w 0x21b44d740c18a72 0x35c0608e4093e3 0x11fc324867514f2 0x21bc4a78bdb0f3a) (w 0x1bec3fc89cd1196 0xdc44268a39133a 0x39942858c1b06fa 0x19f40ce47f9818e)) (q (w 0x7541e0857c833b 0x1f3c257499d8b96 0x12ac5c947cf8d42 0x306c5ed87cf0612) (w 0x286451786f90c26 0x399428580c70ff2 0x1f3e0948de4818f 0x26da1cac6bf0729)))) (q (q (q (w 0x363443a47f984c2 0x1afc53ccca71443 0x141428a8cf095a3 0x34c41f8826c95af) (w 0x184c34f86fb1ab6 0xfc40944afb8bc6 0x2bec5a683f185a6 0xd4c070890c9613)) (q (w 0x2c7e45d8711119e 0x2ca635f8a210dcd 0x254c1c48d510abd 0x1be46f3455f9652) (w 0x24ec1b88a39168a 0x269c35784fb0abe 0x240a2afc50b1c4a 0x269c4d986af015e))) (q (q (w 0x19d42d585dd071e 0x110c23f86490c7a 0x1cdc44587fb0abe 0xb4c32b803f0e06) (w 0x142c3e782910d7e 0x199c17f8e1c815f 0x1be424d870d0d56 0x69463b42ff8a16)) (q (w 0x24c41c688d48abf 0x31fa333c50b0f9e 0x2b44333473781c2 0x146a3fdc96b0ccf) (w 0x26228dc8b91386 0xd4c17a81d703b6 0x3846fb88d710ce 0x1e1c3aa88350a36))))))) (q (q (q (q (q (q (w 0x2524653887510d6 0x1f3c14886bf075a 0x1fec49189450a16 0x142c3e787f912d6) (w 0x14fc61988a28133 0x393446f8199034a 0x23041a980e1072a 0x42437c88bb0e22)) (q (w 0x224c28585c70802 0x25cc4b182d30b56 0x142c3e787f90132 0x2660638e65015e) (w 0x1abc49886651c09 0x20140058a1b076e 0x186407680f50802 0xe1c59e86970df2))) (q (q (w 0xdc419b8a39168a 0x2bc28587cf0132 0x199a04cc0c71cca 0xb4c23f86750b56) (w 0x100628587cf0c92 0x2be446b8d351ac9 0x251c653886913c2 0x25ac3fc84011246)) (q (w 0x16ac05786bf007e 0x192423f86750bba 0x1006169850b0f9e 0x32d425d86af1819) (w 0x2be228dc6bf0212 0x235c357856f1016 0xf3428d8945128e 0x104c0e5824700ba)))) (q (q (q (w 0x35c07680f50616 0x49c35181990552 0x143c1c38b3d0546 0xdc419b8e711472) (w 0x180c2d585dd0802 0x11fc32486730cea 0x12c43e780af0132 0x399406382d30a16)) (q (w 0x26629c8a8080bb 0xf4c04c838d11cd 0xc44240af8f9e 0x8542d183e31a36) (w 0x12c405789af0bba 0x24dc3e7826105a6 0x100650b856a824f 0x21fc04c851d090a))) (q (q (w 0xbfc2b783d317ea 0xa9c2b989af0dc6 0xb4c093862f0c86 0x253c08482671346) (w 0x12c428587cf0ff2 0xbfe3af89cd126e 0x15aa28dcdcb1195 0x239c6b181270cd2)) (q (w 0x1c344658dcb142e 0x224c43f86f91176 0x1d7c4e682ff0b56 0x1f3c3fc894f05a6) (w 0x26ba093c9370a16 0x19d44e685dd015e 0x49c23f8649071e 0xb4c3fc8937129e))))) (q (q (q (q (w 0x26ba057c50b0f9e 0x4c42ee877d1cba 0x192406b806f0cea 0x2aec455819908fe) (w 0x27347208387167a 0x39c46b3850f10de 0x2bc6168371066e 0xfc169805d0f9e)) (q (w 0x176732850b018e 0x1b9a057c3d317b1 0xf4c5fa412797b2 0x286457d89f885ff) (w 0x3994285805d0ccb 0x386c4cc405d818e 0x199e16d890c818f 0x296c524836b0e9d))) (q (q (w 0x237450181110fa2 0x192c53283910a3a 0xb6c32c898d0dae 0xe2c4a186bf03a6) (w 0xdae4ca87291332 0x18d432cc2e119c1 0x295418f8c7d100e 0x21a40ea87d913c2)) (q (w 0x1afc37388d110ea 0x18d6102856f0d5e 0x192c532851d1951 0x42431a898d0dae) (w 0x1374301862904de 0x25641b5892b06e2 0x17045e988bf131e 0x250c28a898b0d5e)))) (q (q (q (w 0x26640638ad70716 0x265402e89930e52 0xe4446e436b807e 0xe4422888dc8c6b) (w 0x26641c589430b82 0x265402e89930e52 0x376465a46e3807e 0x28f466a80d70332)) (q (w 0xdac48886e31256 0x17044c586af0716 0x264c39489990d7e 0xdae01f899500ba) (w 0x3602191c1090645 0xdaa371c371066e 0x264c394899918ae 0xdae02e803f132a))) (q (q (w 0x814191475f9c4a 0x8141e983228ff7 0x23240de8a989017 0x268442d80d701c2) (w 0x35c600894c90cf 0x24d448c82550656 0x21ac3c3883510ce 0x268435786e710ea)) (q (w 0x2abc35f850b1236 0x34bc7198dee90cf 0x216c06b80e1119e 0x254a42dc50b05e6) (w 0x95419580d71802 0x295442d893b1232 0x21a43c387af106a 0x1abc373887510d6)))))) (q (q (q (q (q (w 0x219c3948921134e 0x2abc35f850b007e 0x12c402e836b0ebe 0x1ac441e8ca684ab) (w 0x2e0441ec29101c2 0xd4c09488c9126a 0x1be438888bb1472 0x25a448d86bf0a16)) (q (w 0x1a843e6485b936a 0x1c341ba83710d3e 0x38ac30f87cd968a 0x216e285885b0f82) (w 0x4a4467883d1275 0x1c4445d8a3906a6 0x25d44e086bf0a16 0x2d141848dc8907b))) (q (q (w 0x12bc30f8661005e 0x1a8437c8e2b0eee 0x24846e9883d0d3e 0x1d7c12a885b0e52) (w 0x19861b5850b00ba 0xe5442dca1111c9 0xddc1b888c9126a 0x216a433c35306ea)) (q (w 0x24d4358885b9262 0x22164db894c90df 0x2e045a2862110de 0x8145a8832290df) (w 0x313c12c488b8962 0x224e28587110d42 0x193c10f83df0b51 0x26b44458884843f)))) (q (q (q (w 0x3d40768413043e 0x9b45c0886f1126 0x382431086970df6 0x27244338b450e22) (w 0x21be28586bf1236 0x1e1c3aa81070269 0x3843588ca710ea 0x4a4467893b0522)) (q (w 0x1afc1a9837706e2 0x398a083c9751382 0x329c43a87d91a06 0x2d1431086bf1276) (w 0xa464908073020e 0xf4c3fd89b71301 0x3b440b821f1366 0x9b4148889301ea))) (q (q (w 0x1cc0838b450c42 0x20f434b869f0df6 0x21bc39489211ba6 0x1c0c33082550ebe) (w 0x1afc1b5850b00ba 0x232439b8934820f 0xa462498cf284ab 0x18ce62a8b790c66)) (q (w 0x24d44a68df71b6d 0x38446746619192 0x20f61a98377121a 0xcdc2878a531679) (w 0x21be4d3893b0d5e 0xcdc4988d4711c9 0x1ca44d089350d5e 0x142c0848ad110de))))) (q (q (q (q (w 0xdac0838e250d7e 0x34cc467486f80ba 0x254c1c48d5111d6 0x25346a88660910b) (w 0x21d43c388850e52 0x1afc17986b1194e 0x24ec47d89528cc3 0x24d447d894c910b)) (q (w 0x21bc33088850e52 0x1741b581071c4a 0x221602e8cc110df 0x1be45a2861f0eed) (w 0x142c16d8b1f107a 0x79c351830a907b 0x222e1b883371472 0x1afc49d883d0cc1))) (q (q (w 0x2214445805d1c4a 0x20f61b5850b020e 0x228e6538a210cc1 0x1afc41e8729126a) (w 0x2214445805d1c4a 0x20f61b5850b020e 0x1f1246fc5cd1391 0xddc12a89319a9e)) (q (w 0x237c394893506a6 0x142c442888b107a 0x1741b581071c4a 0x1c4430f878e84ab) (w 0x36da3c7c50b168a 0x954464894d072a 0x24d43c7835306ee 0x222c41e88df0e52)))) (q (q (q (w 0x142c02e8e25110a 0x24ea12ac10706d6 0x17471286bf1146 0x142c083886f1116) (w 0x188442d439586d6 0x24d45a286b10cc2 0x222c1ca872910ce 0x142c0838e2510de)) (q (w 0x16821cac05d06d6 0x9b4652864f042a 0x1a5c37d8cc10c42 0x219c5a287111c12) (w 0xe542d588df0e52 0x142c02e82551c4a 0x202a083c10706d6 0x17c42cf42558d9a))) (q (q (w 0x268c48e87f1135e 0x1a7c34b89c50212 0x1be443f845f08ca 0xdac285805d11e6) (w 0xe56083875f139a 0xdc467a86291689 0x198628588f30d46 0x389c11f85691c85)) (q (w 0x222438d8631135e 0x198449b8d030fb2 0x119422f83950eca 0x2734521851d0a8e) (w 0x1bc4258875f138a 0x23cc37c887f0df6 0x41c1b5850b00ba 0x38c407088ca872b)))))))) (q (q (q (q (q (q (w 0xc5449b833f15a6 0x116c2cf4465923a 0x25bc50b83df0ad6 0x35c07a80ed0182) (w 0x2d14314828704b2 0x11941be83711196 0x24742f88255135e 0x21fc34f86971346)) (q (w 0x30628588f30df2 0x9664598d8d1089 0x16a46e584570801 0xddc00f864f1196) (w 0x8fa1efc3750252 0xea42b5845b08ae 0x6f428d8a16847f 0x26bc1ef823f0803))) (q (q (w 0x1d94330893704b2 0x1be443f83950182 0x23cc34b869f0df6 0x27344d1850b007e) (w 0x1741b5875f138a 0x189450840c1820e 0x11941b8823f968a 0x1f121cac9a30a16)) (q (w 0x232c07082f91956 0x8fc16d835306ee 0xe5428789370d6e 0x268c28e8559036e) (w 0x41c258836b0ebe 0x8fe060840f0816 0x232c655819b11ed 0x1cc473837d0a72)))) (q (q (q (w 0x2734285839508ca 0xe5648e81091346 0x3841efcae71a05 0xb6c1a983771196) (w 0x10cc200856a88cb 0xfc35b8465168a 0x304285823f1346 0x2ab211fc36b020e)) (q (w 0xa8c1558c131716 0x22ac136806f08f6 0x6640df862501ae 0x38245d48b3d0df6) (w 0xcdc51c850f168a 0xe5411f893706e2 0x273428581090182 0x1741b5875f138a))) (q (q (w 0x198c11640c1820e 0x210c3d78a8b046e 0x1cc45983d3108a 0x38471988ca847f) (w 0x74c11f80fd01ae 0x3044a789a30a16 0x1743af89c5139a 0x3f6083891d06d6)) (q (w 0x3f449b832b1231 0x3044a7836b0a16 0xf045ad40fd820e 0x20d44f087f3147e) (w 0x1dfc3be8783079e 0x24dc0708131155a 0x40c037847b11f6 0x285c46588ab1b42))))) (q (q (q (q (w 0x2bfc6a88199037e 0x26e44b6803f01fa 0x1d7c4e289a31486 0x3044a7805d06d6) (w 0x317468140c1820e 0xcfc71888cb01c2 0x24dc1b5850b062a 0x1b4c2c540fd820e)) (q (w 0xef42b686630f4e 0x279c17f8c1311e2 0x14746b188e70206 0xf4c318891d00e6) (w 0x304c57089d885ff 0xbfc5e18da10206 0x142c2c883d30bde 0x1d7c4e680730182))) (q (q (w 0x247402e836b138a 0x18844db42ff820e 0x368472d8353168a 0x25bc10f887e872b) (w 0x35b407580f10df2 0x15c428588bb1c66 0xe545e140f18dbe 0xbfc4d780f11196)) (q (w 0x290c49b80fd129e 0x41c1b5875f0182 0x95417f894e81e3 0x21fc136821f135e) (w 0x1be407a896f0c42 0x2d1470486970df6 0xdc451c889301da 0xdac060850b01e2)))) (q (q (q (w 0x1f32078c107123a 0x142c078861f078e 0x220a078c0c106d6 0x1bc45582d1073a) (w 0x15ac2368c1300be 0x285c4738d631a8e 0x271428583d30132 0x24ca07ec109139a)) (q (w 0xf3445d8d6d0546 0x142c6e580991196 0x2844473421f8ae2 0x356c10fc21f05ff) (w 0x3f44d785710bb2 0x142c4458937139a 0x2ab46098d9c81fb 0x40c070806f08f6))) (q (q (w 0x6fc50b88cb1156 0xe5657f8d510332 0x372c1228d4711cd 0x2e4c34f88cb0b0e) (w 0x187c1e3870d04ca 0x24dc1ca894f01fa 0x142c01f80f11116 0x27143af89cd06d6)) (q (w 0x306060810700ba 0x24dc69e821f129d 0x268c445857100b2 0x16dc2e1891d135e) (w 0x271428584b10ba2 0x1d7c4e680c10b56 0x16602e836b020e 0x1b144ae8db11089)))))) (q (q (q (q (q (w 0x3063fc87ce80bb 0x2b4c06b80e1031d 0x3044a1805d131a 0x262c48883691256) (w 0xc8c0fe877080bb 0x30e44c6869707a6 0xcf41ed8bf11286 0xb0c02e85e7170a)) (q (w 0x1b1401f80590f9e 0x3c629d817a80bb 0xddc002802d1466 0x38425788bf0796) (w 0x1be437d86a101ae 0x2b4c6d940fd91e6 0x24ac0e9823f01fa 0x264c4c5891109e2))) (q (q (w 0x16470d899900ba 0x2be443140fd807e 0x211442187d91022 0xf6c495898d1166) (w 0x1744c980fd0c72 0x262c02c8e1b1332 0xfc06340fd807e 0x22ec21b8cc4818f)) (q (w 0x35c07088bf06ee 0x13c44958ad3020f 0x31c02e80591222 0x26320c7c03f1316) (w 0x18e41ed892b04b2 0x1744c98059031e 0xfc4c580fd018e 0x16440838db2831f)))) (q (q (q (w 0x244427885eb1256 0x250c36a83330dde 0x87e57c8ac0820f 0x263445988431022) (w 0x250c083823f87b6 0x31c02e8993031e 0xfc4c5805901fa 0x240c38c84b480bb)) (q (w 0x20443ea884107a6 0x2afc60040c78fae 0xb6c0e980e101fb 0xfe4083c92b0d6e) (w 0x7f4175418f9222 0x68c495877105b6 0x263434b869d07a6 0xf6c2f382d31872))) (q (q (w 0x1b34084818f067a 0x12f439f418f9316 0x61c09c82070efe 0x1adc0e980e11b16) (w 0x664039892b131a 0x289448883f91616 0x63c4a18b850666 0x1b943818739111a)) (q (w 0xfc4c5895900b2 0xf3420d41878cae 0x14640c388be831f 0x13c40834187807e) (w 0x2372083c98b1222 0x340a0d1c3911b96 0x24ac0d18999018e 0x41c1ed8639131a))))) (q (q (q (q (w 0xfc4c580590212 0x17ac2c88036818f 0x1b5437789931222 0x8fc49589430666) (w 0x12a4202892b01c2 0x250c1c58e171332 0x22fc4c58059018e 0x1740c389930a32)) (q (w 0xcf447c4037807e 0x1762f08bff17e2 0x2b5c58483f90279 0x1762f0861300ba) (w 0x28bc47c869f18e9 0x17843098a1917fe 0xfc02e8058818f 0x2f144c64107806e))) (q (q (w 0x1fcc18f81fd040a 0x12c43be878313d2 0xb6c36689110dca 0xf346c7413d9256) (w 0x38dc29c80990ea2 0x1e8c6b689990546 0x35c07088bf17a6 0x15d4084813d1802)) (q (w 0x61e495891100e6 0x68e1c4810311b9 0x1fcc116865b11e2 0x81e1e9877d0f06) (w 0x8fe0708e170271 0x8fc45f83871ad9 0x250c1998dad040e 0x264c4888073030e)))) (q (q (q (w 0x16401b8575020e 0x30020c3c03f1256 0x24440398109027a 0x36b4103823e827b) (w 0x38409e89430666 0x1cc0c38519117e 0xdc2ba80591256 0xfc48881071326)) (q (w 0x4f636487fa820f 0x350c5a0879f069d 0x36b41e9813d1286 0x41c17983710672) (w 0x15d402c87031222 0x1e82083c03f006e 0x356c49588bf1b96 0x1a5c34c86e31176))) (w 0xcf46c986ef1286 0xdc02c81070bca 0x37807e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(13,1026920227353051177),(14,10920940892388331790341),(15,1040433780048076967),(17,7674638256168252850309),(27,139103254151255),(31,16979337303),(33,1022569606016082725675769102377),(35,107598678058756989990314020),(42,126457663250575),(44,16980574295),(46,9335174030110769283168),(48,76772619284166429219938345),(50,12101532534548031938567),(51,12618144956902162350135),(62,207260089483272),(64,13208413748962577801223),(70,66497856833787026402869381),(76,4685864846376405737503),(78,1148556455726514206),(82,72845455265533977341075596),(87,207264854761527),(89,62870046294216368882516103),(95,10551960966121102942227),(96,139104395952311),(97,120960709066900),(99,9335174030110769250472),(102,5071211535724672334564730135298228),(105,100067639189659),(110,1540278906819895303),(116,1139543212245352635),(120,4462669911486872354917104068214924),(126,287228385280165408339990446100),(134,170430141227027),(135,8052963399303364416781961356525572),(137,93696104843578564000686087),(138,36574359997418661516328968),(142,76773541770015293968515198),(147,36574359997418665207709751),(148,16980091054),(158,3837386685926659776553),(159,136350113136694),(161,1477237858892283921),(162,47525620721578902583925415900747022350),(163,196264973205512),(164,52292129844540398049067155),(165,66497856896837421320347788),(175,2555860942180513008015369606545454),(176,235847391821832),(178,139104395829405),(181,72845418376549429549342860),(193,1148557008033128636),(197,13208413748962578186278),(199,103374595454657697231069206),(203,12101532542244747280389),(206,107602515179684354985713700),(209,1008906928288096279),(212,59156568563266547544185103954687098884),(214,6383334645262242160775),(216,614086269680406192556596240504),(218,8892344075504718176401),(225,138554573168781),(226,9408965510005369086171),(227,140204444549301),(228,1148554810352263352),(230,93091568025196665124528169),(237,881506399539414137165385465861),(238,11363757363134139375652),(256,2150190453584585897409895756611588),(262,10846928735012546469894),(263,126034981293335217824931860),(270,76473450461721295787974813),(271,103371422542624374026666071),(276,247718872373968904),(278,1477237857751449641),(298,468430991934283817),(299,9298163434072474353694),(302,37480832969660160073408558),(303,136905774383158),(306,139104060448925),(308,1860043276791988246),(309,419248647587067170928275128061873673764880),(310,12483674284),(312,17114734769),(314,103915996545052),(315,12282405041),(320,28412966764657727915606036),(328,2150150844642001512495151921020932),(330,74357719596934553157623974),(331,13503521126143398363185),(334,1085497268139057319),(335,12483698860),(344,14610298719827592028177),(345,14610330271413866733609),(346,119687567112830932631232551),(349,12282405021),(354,10367822327739895283720),(356,1085491217402503327),(358,12483698833),(378,1387141674136010772),(382,136905774579798),(383,136350985551902),(395,12101532540046328512520),(396,170427993604118),(400,1121513967375269942),(401,35667149065317487313608742),(416,1270082716897075218),(417,139100570427549),(421,1126035161941164219),(423,136904768413877),(431,13134644787616005505101),(435,103915996954781),(444,75566055071195379098968221),(446,16980025501),(447,1148554810352263390),(457,12282331295),(459,1148554810352263394),(463,4464575992129231691817),(469,80273342496835),(470,1491011),(473,11363757332347545362452),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(481,1121527164670107874),(482,1459221259950268420),(485,125358017388676),(493,16711999657),(495,35062058772539289297633300),(497,117661570228358),(498,126457663250566),(504,76473450484245892605386921),(509,153934379614228),(510,1693419987123232809),(511,1144039664711049316),(513,981902380337037398),(514,139100503318676),(515,9408924972660920287408),(516,15053020595190753755202),(518,112709740839044),(520,71335183677961894102401192),(521,113809252466820),(523,1062975421308764293),(524,120406322233476),(525,103374595089849083842977814),(526,4422080338314117699579800034803847),(529,139649520484382),(530,1108007568553853078),(532,10920940921525859852293),(534,15385147562957692182545),(548,108203214755541699263078479),(549,9297974246605583335548),(551,13208332683068297371689),(552,4464580488031405252639),(563,3468379729263694364680),(570,9372026978707803414633),(574,2271892347914856037619194541916176),(587,1801489334743490578),(591,1148538315932745878),(593,1265564827444101151),(598,584376917884796147473245946020),(602,1540282755446259734),(605,3468379737510031573012),(617,31433842382078812738453512),(620,107598678076773038438522948),(621,3837283092687319384072),(622,140204713017532),(623,13208364209366676987945),(635,1477237857751433257),(637,1144039658134380649),(638,138549136441468),(647,1139534412930949280),(648,8892344075503711551645),(656,12987503176741796053024),(657,1148554252474834967),(661,89464348038150891455676424),(662,628943664443673846871621615632),(669,8043618174189278814354),(681,140204376522782),(686,4685720713594600153096),(687,153933574225937),(688,140204713017525),(689,1139547611097522333),(697,15436906723),(715,402911604467305548626650698080924291088388),(718,75264709141079201391853767),(721,1071984270166769830),(723,1148554810352246968),(736,8855464099249048592480),(761,1261024939570503688),(762,11437512780695877238815),(764,8892402629996791070865),(765,17613609726801645310645872814238875652),(766,1842020080779714564),(767,262463237744594295481530769412),(768,287234733948715503539704086596),(772,8265123243004034801777),(773,940872213290279993158461399100),(775,13429734148748914294828),(776,13429788193594314162220),(787,1135039063399366860),(789,1135039063399170220),(790,1135037413527748780),(793,32704912723339956213678530688331546029275207483396),(794,140202765713438),(795,2213847999418753777672),(796,76473745650163272585224361),(797,13503521126143398363182),(798,13503584177088541343790),(808,77078245480486929828659406),(809,1144046262788145326),(810,76775681939149551442460846),(812,2150098842696874529921138170052612),(814,1328598175166021636),(815,4685909891718528180244),(818,1139543212245614761),(819,36574359943351278275829780),(822,140202765713462),(834,1135043454063018081),(842,126035018231867610875183154),(850,124809335308436),(877,1693419988264067113),(885,1121532109519233172),(890,126035128804232467466305562),(898,9224493560170953719986),(923,11363739317949035880477),(925,1751936540138848260),(926,3481897),(927,1769950938648330244),(928,1787965337157812228),(929,1860051520981450790),(930,1022563257273840241868556894227),(931,1139547059999326328),(932,1823994134176776196),(933,1842008532686258180),(934,2150158270771006118234128973406212),(935,11363649245956354228265),(937,3514653),(938,3547445),(939,126033542186047456325828627),(940,15237542059880044871702),(942,130307430326404),(944,1477242805553758249),(945,139104395829436),(946,12483698857),(947,2416911),(948,7932928714643804070023),(949,10367601624420723245078),(950,15827698258648691277843),(951,33853833920188962826453008),(953,14499618272979467206722),(955,1144034165945630846),(956,139100503318692),(957,247718872374042632),(960,3449113),(962,3514649),(963,3547417),(966,3416349),(968,138550747054204),(969,163279624388616),(971,3514655),(972,3547423),(974,16174760113),(977,16980476061),(978,3350823),(981,1860039978256883743),(982,299617156877492785292129910806),(983,3547433),(984,14794766178158820032578),(985,14942340130748496445506),(986,1783483730447679532),(987,14905446623357811671084),(988,846777896827854993),(989,828761848245624980),(990,2990405),(991,8855265917228494487568),(992,1080983771162443888),(993,1080963974516449334),(995,2531609),(999,139104395952302),(1001,3449143),(1004,3547447),(1005,1135039059707306038),(1006,609136625549358428175966994566),(1007,1693419987324559413),(1008,846777897163571333),(1009,3252549),(1010,421967749342159459622661963987299036446724),(1012,77078356133924276226678990),(1013,140204712763580),(1017,3481929),(1018,1932101420115869704),(1022,14610298737421724516418),(1023,1139543209225224351),(1024,2941209),(1025,80273342496875),(1026,981897982156128310),(1027,108211478896886720403791879),(1028,1026900988382969956),(1032,3514711),(1034,1134987379439861884),(1035,1143994578694602878),(1036,1080944183911415920),(1037,66498484090639526938181777),(1038,963850593599782998),(1039,140204713058509),(1040,77078356138421278247338070),(1041,68916557090809215412502669),(1042,819735405523927094),(1044,14462814868921438027822),(1045,117660026126422),(1046,3514721),(1047,1035908187637710950),(1050,3416421),(1051,3481957),(1055,1148554809681158351),(1056,3481959),(1059,1144031960680374358),(1060,1008886589873487968),(1061,963857187447693335),(1062,140204712886453),(1064,136905708339381),(1065,981897982156111924),(1068,657604719426961424),(1072,101167217762449),(1074,107598382910851808959569961),(1078,1396172513025007647),(1080,69275071463447),(1083,8265145769249180598430),(1084,8892393615649570152624),(1086,3416445),(1087,1117012568181407864),(1091,3137847),(1099,98965710602249),(1101,1117020816129425449),(1102,8560329705973257527462),(1107,1540300898462031959),(1117,16980590749),(1123,1012738319093439253098075930628),(1128,544994935452770340),(1132,711649014467035166),(1135,1144046255204147305),(1137,10920940892388331913233),(1142,1540278906820018231),(1143,132503433552032),(1144,124825649627337670324174870),(1145,9335178533160573698252),(1146,188572083085365),(1148,76473745654667421699965096),(1150,13134545706772720951337),(1151,98967322140813),(1152,1823994134915096582),(1153,1612349146651205719),(1154,108210298305266000844955695),(1158,36574359943351278141587476),(1170,3837283093786831011848),(1171,8449437547607555735699),(1174,9335137998563561824445),(1176,169880385413173),(1182,13503584177088541343783),(1183,126455112474729),(1189,138546787041310),(1195,1035926876180766772),(1197,9408924974859943280809),(1199,983027758704023976657954193412),(1200,1085497268139319472),(1201,1026920778719633462),(1202,88521222914078),(1203,138553766912117),(1207,1116972980930379896),(1209,1026919679208005684),(1211,1135032458745421929),(1224,103366375317664),(1230,13134604253569889935365),(1231,262474118076966323544475885574),(1237,140204644991030),(1243,1499308),(1245,1265575822560378935),(1247,1148550411634647238),(1256,1540287703718486098),(1257,29319919505386771503816733),(1258,13208364209916567371863),(1259,2089132),(1260,3468379737510031573000),(1261,436896997308620808),(1262,108313439240333),(1263,1540284404713701407),(1264,3383639),(1265,2810185),(1266,1481735960290443286),(1267,31133308234813112372609032),(1268,3383607),(1269,2547993),(1270,1265576370168545302),(1271,4353679328514165358612),(1272,93700901641088209661534239),(1273,93393799696301145501483044),(1274,140203706269907),(1275,544759509646406076895413289100),(1276,9335137994716076425385),(1277,314472436500268002424314314772),(1278,35666780058375667755171857),(1279,1540282755446104086),(1280,1396180759362314262),(1282,140204713017564),(1283,11363716799950764785693),(1284,262470492037476332793191841836),(1285,8744567407048492089396),(1286,139104798736604),(1287,1134995625105686558),(1288,1409183),(1289,108203214782563847118823494),(1290,140204712886460),(1291,1116981226327769118),(1292,1139548160853319900),(1294,3800484194429417340950),(1295,1540295949854367775),(1297,8456159262),(1298,1139543209225412768),(1299,9371612591466857545780),(1300,16980091063),(1301,5131994354776955975576180448460808),(1302,11363739315200122454036),(1303,1139543212245614780),(1304,139104060145843),(1305,626470203840285489743847989396),(1306,103366442524819),(1307,815244451958202516),(1308,139104999932085),(1309,846777897297641617),(1311,3969998171224803875597914686909064761143640068),(1312,139104395452573),(1313,139654620700759),(1314,1139531664621764768),(1315,12483698853),(1316,3416373),(1317,3991994021096221501340137090413146846458331140),(1318,10367592619970448998420),(1319,140204444549304),(1320,62871706577752443885592712),(1322,3383655),(1323,9335052421375286984858),(1324,1139543212245614811),(1325,4464359792956691103764),(1326,703187724824897537175839735820),(1327,7932928714643804045462),(1328,9076816018191838306482),(1329,4990064567963310287404147288637574),(1330,1148557009711120606),(1331,9076843046387410083975),(1332,1121496924677243028),(1333,76171182117838041390874820),(1334,139100905971886),(1335,11363716799950899028004),(1336,1693423287000694837),(1337,1139547611097522405),(1338,1396180759362314278),(1339,2695479),(1340,4464643547774184775733),(1341,9334881263145949929620),(1342,139654621692001),(1343,76171219038349435975893196),(1345,75264155684703894810968198),(1346,140204578291884),(1347,26297162157928486757777430),(1348,3468379737511575330854),(1349,3514697),(1350,1144046255136964705),(1351,101166882218141),(1352,76171219038349435975631020),(1353,140204713017569),(1354,1261061224729329681),(1355,846777897297813668),(1357,1477237857080344617),(1358,136900472651816),(1359,153942432579592),(1360,12685058222),(1361,169876694138888),(1362,762647537650246963435265237012),(1363,1121499673590669445),(1364,92370050818182),(1365,828761849185280148),(1366,31435023104301719649157128),(1368,1121499673590669476),(1369,11275468809),(1370,9335097462319832473764),(1371,1396185707164516383),(1372,1148550408480137376),(1373,100066162040855),(1374,9371770246591545376894),(1377,153933775536133),(1378,11437512780696078565398),(1379,99140034721629315506159624),(1380,1044961022799282309),(1381,1044962122512277637),(1382,10920927384338228887560),(1383,62870636653085369849487502),(1384,544992735355396149),(1386,1333121018595975206),(1387,1139533865859792992),(1388,1126035161940942995),(1389,140204644991006),(1390,9076870067985173766183),(1391,66499000599473590939918484),(1393,136905304703072),(1394,138555176222816),(1396,139654687866976),(1397,8560320698774472663204),(1398,139654083846241),(1399,846777897163456533),(1400,10920940922624901677063),(1401,1085498367650930864),(1402,4169180355983011217428),(1403,1333127615330197542),(1404,1540300898461999135),(1406,1148521271421829265),(1408,1544752265850683400),(1409,12101573076290661130248),(1410,18445188565120529758305334745335291919),(1411,1117024657507065976),(1413,136905372786872),(1414,1121523316177813670),(1415,66497856833787026402869393),(1416,9150553435095270719608),(1417,828761848849629332),(1418,103915996954748),(1419,12685000861),(1420,11363433064927097757716),(1421,8412562077158187901096),(1422,1013411083040702621),(1424,1612345298226176038),(1425,66497856833789775383339156),(1426,15237479035876493942822),(1427,31435281412782840919547912),(1429,1148550411634647206),(1430,950360688592978068),(1431,1085468677548277917),(1432,940872213290279999756806357052),(1433,120960977502356),(1434,8523224525002509721750),(1435,1085470876638642335),(1436,9372081014208897974367),(1437,103366442344593),(1439,9076843046387409543207),(1441,299612925046751744395705753631),(1442,139104060448956),(1444,819750800968704151),(1445,1134999472658194472),(1446,1139548160853319868),(1447,163281168023574),(1448,1080981565830127687),(1449,8892375604550803300525),(1451,1400686012485501032),(1452,1022420481855627428),(1454,1022418282630906004),(1455,36574359938844929735073814),(1456,1067447680156934276),(1457,1144006672718241832),(1458,1144050653183541361),(1459,4464580488031270854685),(1460,11363649242107862130708),(1461,1144014369299832886),(1462,819749698571018294),(1463,8560127020898335375496),(1464,1085468677414166688),(1466,8855256897381701705751),(1467,8449437547608159715461),(1468,188023401275411),(1469,108203214782563847118823462),(1470,66497856797758229383905413),(1471,9408965512754617917649),(1474,136905372393641),(1475,6494006103054195196039),(1476,1135006070667681844),(1478,9076870068535266418886),(1479,9297978755151536250903),(1480,1130533264211607716),(1481,9335115476717939490980),(1482,139654890127481),(1483,69519949954306081099792425),(1484,125355601207437),(1485,767579650548917667905291952149),(1486,788217905451991176),(1487,136904768807096),(1488,1144050653183541345),(1489,12101573076292473487368),(1491,1080994217999442085),(1493,1396214298694836255),(1495,1787965339640979460),(1496,257522057164172478927826354196),(1497,1085497268072390820),(1498,1121531563320582328),(1499,1062977070912282820),(1500,1148555360442638431),(1501,1116994974048518160),(1502,819743646491574288),(1503,1121526065091354820),(1507,170432221601811),(1508,136347495350302),(1509,1117018059497611305),(1510,1540287703718486038),(1511,101165741351057),(1512,100064014286878),(1513,17114833053),(1514,103366375415972),(1515,77078171589914098054824056),(1516,207263780880439),(1517,1139531664151920812),(1518,19949194611137382822494212),(1519,136905171460325),(1520,136904701681848),(1521,9076820502547864535190),(1522,56826890406610085869815128988211232772),(1523,9408979024650863870072),(1524,9150589481488032718968),(1525,136354877857879),(1526,169876023050248),(1527,53199119357155448965939336),(1528,1139547610493452469),(1530,272378244514564324466885181462),(1531,3984960646211910934569),(1532,153934379614230),(1533,76774722469722402436710526),(1534,1396180759362289695),(1535,9335174030110769250488),(1536,1261055728110870548),(1537,68916889231285583149793437),(1538,846778996876353681),(1539,9150553421901131186296),(1540,1135043453593198689),(1543,1477242807164370961),(1544,1396172513025105961),(1546,1477242807164387345),(1547,138550747037726),(1548,9335183037310225391812),(1549,1139543211641315501),(1551,131957302001805),(1552,3088695),(1553,9224480049372071608498),(1554,1261037034802487318),(1555,10367525062127546343444),(1556,1085497268072390852),(1557,103366375415956),(1558,140204713058485),(1559,12618104422856248672275),(1560,9371972902526926135401),(1561,8892344075504718184593),(1562,1148556451766525975),(1563,1148555360108077278),(1564,1121531563320213673),(1565,1085498367919390895),(1566,299617157098853713080018829348),(1567,108203214755541699464142895),(1568,1148557009375502524),(1569,139104060407965),(1570,136905372786871),(1572,6936804533562768580756),(1573,139104999932078),(1576,108203214755541699263193167),(1577,36574359997418663060062239),(1578,1540287703248683030),(1579,17114833125),(1580,1139543212245655740),(1581,631425591254555267487008948396),(1583,29319661174393151131140116),(1584,72846303919357355160314006),(1585,1121499673456427156),(1586,1396180759362314271),(1587,1950106471098654751),(1588,1544782504635310111),(1589,1044961022799282325),(1590,1013431976714698909),(1591,292182261057477734345484746774),(1592,9335137996365948010660),(1593,71637304344289428509073540),(1595,153933775552529),(1597,1693419988264583209),(1599,11363739317949035880468),(1600,1013431975908999325),(1601,8302025724603659403412),(1602,9408852908468268695711),(1603,1085497268139327657),(1604,1135039063399170237),(1605,1400648623250972694),(1606,125906632220841),(1607,1144031963700273247),(1608,9408911461862038323398),(1609,71939646596776409890603142),(1610,9408924972660920205478),(1611,887308094182588581),(1613,76473745681695617137934504),(1614,138554572218465),(1615,59488916131983744046680402108340305926),(1616,93091567993669817861308421),(1617,170432154492950),(1618,131956831363177),(1619,1693419988264484917),(1620,36574286156393677282795542),(1621,227055460081719),(1622,1135026966690889852),(1624,8449626711987856973988),(1625,139650191532151),(1626,36574359997418661516328980),(1628,1135043461646319713),(1629,1121526065091354845),(1630,89767096033440752204529702),(1631,463924093771915295),(1632,131956697145449),(1633,1144052852139696225),(1634,138003474841748),(1635,139654889152609),(1637,117659958976631),(1638,136353804632183),(1639,1144037459044016224),(1640,1117024657372807265),(1641,126034501659974902867107860),(1642,140199880630432),(1643,9076798001593970114583),(1644,1085497268139065425),(1646,292184982837838967874278178838),(1647,1035947774888738918),(1650,1148553160883462366),(1651,1261023839924658184),(1652,8412679160296561352741),(1653,495510279398004858354699315522464291061796),(1655,136905774579814),(1656,1008926177124515936),(1658,846776247694762153),(1659,8560118009301034123397),(1660,139653412757623),(1661,8744747577974843482260),(1662,8560329705974398263431),(1663,119687567288493311217205314),(1664,1391641423996231702),(1665,170430141227061),(1666,1540300897388216351),(1667,1085495067505197167),(1668,1085468677414060191),(1669,11437512807084491972649),(1670,17114308789),(1671,9076870067985174806567),(1672,8265123243004034752625),(1673,1085491217603944605),(1674,1148557005549805728),(1675,88517128732700),(1676,1387141674136010781),(1677,117661570228361),(1678,140204713058465),(1679,89464348029142593159110664),(1680,1860038328989442086),(1681,2150190453584401461496005454520324),(1682,1112492474403037348),(1683,1333122667527872548),(1684,1387199398966370324),(1685,17114833085),(1686,107598678076772488547999780),(1689,1261055727976570909),(1691,299617157098853705378940821524),(1692,36574286156389825233788948),(1694,9335097462319832858797),(1695,1139548159443640494),(1696,107603142224867673034735652),(1697,8264956577926615924790),(1698,101166412456093),(1699,1139534413132275871),(1700,16980091039),(1701,8892344075504718569632),(1703,227054990057525),(1704,123707340431517),(1705,628947897750361596845895303334),(1706,101167352160404),(1707,3657466509564609364549745593785629328673931268),(1708,136904701313193),(1710,74357830281905344559308966),(1711,9150598490336890331256),(1712,1261055728110796820),(1713,9150598493085333971064),(1717,9150337241971252297848),(1719,623994323909329235073576566948),(1720,12483657775),(1721,6936804533563708219540),(1722,1013411083040628895),(1723,5050929127934815293999836757803145),(1724,30528955852337957107376150),(1725,188574096351254),(1726,9408956494009484279928),(1727,1135039062526124128),(1729,1148554810351878313),(1730,77077913376036608451936413),(1731,609139345669368582630597296297),(1732,1112516666678870180),(1734,238050106335285),(1736,1116971880478416927),(1738,126456051982423),(1739,66499000473372251483439244),(1740,136905708314793),(1743,136351723798648),(1745,139104396091575),(1750,9187487456185803374688),(1751,3210102794234831904775),(1754,140204712886429),(1756,125906363785381),(1758,136901613240372),(1760,139104396091551),(1762,76473265998789109008015528),(1763,1139548160853319861),(1766,1117024664285020265),(1767,74357498236005667501695111),(1768,8412724196295184293984),(1771,1116979577060253719),(1774,1139543212245352625),(1775,9335137996364538552496),(1776,131956831232041),(1777,8892407130847169839230),(1780,810742502202318983),(1781,71335183677961894102442152),(1782,1071984270166769703),(1784,1261055727171272711),(1785,154487692648503),(1786,1004404982089474194),(1788,153933775536145),(1790,128461576666737416499273769),(1791,128463605808585524549951529),(1792,125355600846953),(1793,9371981942711529709673),(1794,126459139006569),(1795,124809201172684),(1796,139103456428220),(1797,139653077254264),(1798,136901278040116),(1799,1139532215585505332),(1801,1139532215585407016),(1803,1008906928287653917),(1804,136901412257846),(1805,17114833116),(1808,1130524462682316933),(1809,154487222624309),(1810,17114833121),(1812,8892344075504718160017),(1813,125908712800453),(1814,8117450179332826775684),(1815,51682885238791),(1816,1139534415548317853),(1820,12618104422856517148694),(1821,11437512780696078639145),(1822,11363649245956488470569),(1825,1139511872607019168),(1828,17114833137),(1829,10367615137968720093204),(1831,207264250781751),(1832,36574359943369972121002037),(1834,140199007273000),(1840,139104395649181),(1841,139649520484406),(1843,16643792983),(1844,1144008871808245811),(1847,36573732709031619284246550),(1848,1139543209023971487),(1849,136349106503689),(1850,139650191958174),(1852,1126035161941237938),(1854,130307430326419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2634488833d1615 0x170c2d885cb1326 0x41e01b8059007e 0x264c3098cbb018d) (w 0x24442df85d1131a 0x264c2db8dac818f 0x262c063805d067a 0xdc02c803f020e)) (q (w 0x246c2db8914806f 0x132c01b403f9bc2 0x1a4c62a403780b2 0x27a44f0818e80b3) (w 0x4dc0fe877d0b46 0x17608486cd0452 0x952063cc1b17b5 0x341c5bd41078b7e))) (q (q (w 0x28bc34f8dc4830f 0x12ca0c7c6131432 0x43a103c3af0762 0x5f2085c95f0216) (w 0x17f2087cc031046 0x3940ed423f80d2 0x76e1e78a3e81cb 0x19d2122c1e3136d)) (q (w 0x240c4d442599bc6 0xa6441442eb8bee 0xbac4818b210ee6 0xfbc00c83c485d7) (w 0x36c3a5401987ea 0x3cc51b436981c6 0xdae47588cf1276 0x253208bc1170239)))) (q (q (q (w 0x10bc2c3411d8b9a 0x173446443958866 0xec62dd89b2875f 0x2a6a1fcc5bb125d) (w 0x255c5ec440187a6 0x11960708cb4886f 0x30ba0cbc06b032d 0x2de452544bd892a)) (q (w 0x142c33244f187a6 0x15a60cd81368a37 0xae447145f18206 0x168402d83e28bef) (w 0x76c25a46298b3e 0x2404561874883b7 0x199613380c68cc3 0x93220bc1f1082d))) (q (q (w 0x295427842a18542 0xccc5f044f193c2 0x1b8e07a8b768da7 0x1b9a38cc4cb131d) (w 0x19045c6407d80fa 0x1d4607187408e73 0x1fa2fdc1ff0bf5 0x109c307407f8856)) (q (w 0x111c34784b2884f 0x348c17b442b8892 0x2ebc18f42318462 0xb6c06d80e30bf6) (w 0x167c02d82228967 0x1b1c632460f8b42 0x15fe2e2857e8ebf 0x25043b8c1011969))))) (q (q (q (q (w 0x22ea3b9c6e5199a 0xe1c3b9478f8df2 0x1d7450c89830b9a 0x66c00280cb095e) (w 0x9b445e88db029e 0x1c441a4870d0516 0xd24145826d071a 0x1ac4388870d09d6)) (q (w 0x22f4494849b01c2 0xdc3c785010df2 0x131428086f91472 0xd261ba8714829f) (w 0xae457a47738c36 0x1e8626589848f3f 0x1f36362810313f5 0x260c1c587291311))) (q (q (w 0x1fe628580c08fe3 0x1cc5668293046d 0x1fe43f8429383a6 0x13142658037130a) (w 0x33dc03c82508fe3 0x1fee23086728ff3 0x1a1c34189f316d1 0x83e107886b194e)) (q (w 0x17ca405c6bb1311 0x17244bd482380da 0x2992414c90f130a 0x2d5c18c483d8db2) (w 0x218e01b868490b7 0x219e32583dd1921 0x21be091811b0769 0x4ca39bc35d0e6d)))) (q (q (q (w 0xc8a441c137002a 0xf66366820b07b2 0x2e20ecc1d90af5 0x175c2cf4885837e) (w 0x2caa445c6d10ae2 0x732446c9bf00b6 0x2d7456441cd86b6 0xec2cc489383e2)) (q (w 0xe604081370072 0x1284176811b01a9 0x3562eb858a8103 0x12d2250cbe314cd) (w 0x228e4f088f11772 0xd7c62a84d705d5 0x111c41a89e114aa 0x4dc492877f0efa))) (q (q (w 0x16c42b7859113b2 0xb6c1ef444787a6 0xcdc5508d7287bf 0x1d9464685e889af) (w 0xcdc124824f05a6 0x17a601b8928849f 0x5f2459c6131765 0xf5c2cd48e38a1a)) (q (w 0x1b9a1ebc6cb0416 0x1fd4421459b8b7a 0x115c1f247f588f6 0x23de1e784b487cb) (w 0x23ee3e28dff0f91 0x19623f2c9050fc9 0x220c5e3831d00c6 0x19663c087d3026e)))))) (q (q (q (q (q (w 0x194a3c0c72912dd 0x1f4e2d2859f054e 0x240e1728aa118c5 0x1822482c4cb19e1) (w 0x106420684130992 0x150468844c98f02 0x103420984c9102e 0x1506263896f0832)) (q (w 0x130c1c8838b0249 0x132440b86d90a82 0x2412092c3b9076e 0x2054397887f0e66) (w 0x104c0928403006e 0x18ca092c419081a 0x132636489e114aa 0x33ec2c682831645))) (q (q (w 0x182631889d48a83 0x18ce340868b0971 0x272a340c6fd1cf1 0x36c39f4781806e) (w 0x4346818bdc8e7f 0x492482c315075a 0x254a3e0c7c1000e 0x1b5417e8cef04aa)) (q (w 0x24662ed867484ab 0x1d040848cff096d 0x255e01b89ce9267 0x4c40378861115d) (w 0x25760d381090f0a 0xf04264c4c905d5 0x257441c857d077e 0x114c33e8493191e)))) (q (q (q (w 0x295447888ed096a 0x16444ba89c113c2 0x4241e985b10ade 0x1ccc4e744539312) (w 0x179c4e486391073 0x323a31cc4cb1332 0x84c50e826d0706 0xb4431c825103fa)) (q (w 0x4c402f806f115e 0xcec01984530efa 0x131c4c48109134e 0xe0e2658999034e) (w 0x2fd43fc8861191d 0x2724548862f054e 0xdc415e89cf0e66 0x15bc19d863909ae))) (q (q (w 0x26241e989a70b62 0xc342658999098e 0xe0c40b80ed05d2 0x131c4c481090676) (w 0xdac0d08c5e854f 0x132c4cc893b054e 0x131c4c4810907a6 0x18bc6478bf4854f)) (q (w 0x22bc2f3867510c2 0x11b423b84791392 0xe0e4c483d30676 0xc8c0fe863916dd) (w 0x269c2d8833b00be 0x131c4c483d30d92 0x114e06b84d704ce 0x15f406f83bf0991))))) (q (q (q (q (w 0x314433e849306d6 0x23b425a89df100e 0x1fb441a89e114aa 0xe0c22983f50fde) (w 0x25d44e084d7057a 0x164426589991276 0x1b244d385b10ade 0x131c4c4810907a6)) (q (w 0x13c2153c2a701ae 0xe0e03580630d92 0x1bc10687670135 0x2fc32e409b80c6) (w 0xf40988197041a 0x115404d87870fe6 0x203c14c8799031a 0x277c50e8bf51026))) (q (q (w 0x23ac64781a10206 0xf4c15389530726 0x89c4ba856f0b62 0x26242658999134e) (w 0x69c1b5403d898e 0x35644d9409b8342 0x79c0f281df007a 0x273449d81cb0676)) (q (w 0x2fe39989c8807b 0xdc2ed820d939e 0x132c37789891332 0x273418186d1098e) (w 0x4f46aa8952854f 0x131c4c485bf07a6 0xc0c18482a71366 0x23aa153c921139a)))) (q (q (q (w 0x3dc08b81310946 0xc0e3be8130822f 0x23ac6478103164a 0xca40fe83891312) (w 0x3cc46781a7022e 0xcbc553830d01ae 0x95409e895305ca 0x132c4cc85bf07a6)) (q (w 0x248403984c71312 0x1ccc58589c8822f 0xc1c4cc8037139e 0x95626389890996) (w 0x176c1b5c339173d 0x1b344f681368727 0xb6417289530212 0x262419c8073061a))) (q (q (w 0x26cc12a8921098e 0x1e4c11b4255822e 0x14941e789d888a7 0x22bc19c8b3a88ab) (w 0x132c4cc82550356 0x233c1a1883884ab 0x20c429084ae8687 0x17c426d8787077a)) (q (w 0x6840398c630d52 0x128e23b85d10206 0x20c42b284f912ad 0x128c06b81310f0e) (w 0x40c0d080730686 0x26644e484771242 0x1df21a1c9b31616 0xcbc09b89530f56))))))) (q (q (q (q (q (q (w 0x323c0d081030686 0x1cc08b825511d6 0x132c26389991312 0xf7439c41179242) (w 0x9f4143865484ab 0xdc41c432f84c2 0x128e26389888687 0x24ec01e82a7022d)) (q (w 0x160c0fc403d939a 0x81456241178062 0xbf467789530212 0x3f2153c6b90daa) (w 0x32fc51140fd85b6 0x26cc278c1070993 0x7cc1438bbf0a43 0xbcc01784ab03f2))) (q (q (w 0x131c4c484cb1332 0x117405846399242 0x378c338445d8176 0x1976143827d065e) (w 0x176c54780611365 0x1ccc4e4865d0dda 0x131c4c485070a2e 0xd7431b476784fa)) (q (w 0x1d9c46780e1034e 0x72c01b81f5139e 0x2624265899905e6 0x1d9e4908073098e) (w 0x292417a835d12ad 0x3840d381390efe 0xad418f47ab80e6 0x1b3408480fd0966)))) (q (q (q (w 0x2ed4199895305b6 0x27a415387331392 0x1ad44ba89c10efa 0x21c2153c35706b6) (w 0x1cc15381370212 0x1f1c09b42a7939e 0x2ed215ac10914de 0x254c259c6d50666)) (q (w 0xa9c39989c9056a 0xa9e4e786b500e6 0x29aa3fcc333179d 0x2f7c2eb85711bc6) (w 0x41c3fc8952900f 0x23ac45788071366 0x145c15381a10356 0x1eac46785190a0e))) (q (q (w 0x26640e584a70ece 0x248426389890996 0x126c4038520854f 0x131c4c48921095e) (w 0x1ce424686768a43 0x136c1e685d11392 0x40c4ed89b319de 0x22bc475806108f2)) (q (w 0x5f40cc81b9035e 0x161413e8283050a 0x14841de8c97022e 0x1cc26389891332) (w 0x18542c340619242 0xf1c35280bf0bc2 0x1864e7899900c2 0x5f425784e70a75))))) (q (q (q (q (w 0xa0c002803102f6 0x2e640fa81f904c6 0x72c3d588cf00c2 0x132c4cc892105e6) (w 0xa9c31c84c71312 0x27342638989006e 0x82c3b5813680c3 0x26ec15a40bf80c6)) (q (w 0x2f3a08bc109026e 0x6ac46788af067a 0x28420facae9034e 0x2662105cb3b0506) (w 0x132c13ec9c90e66 0x1bc08b8953170a 0x273c1ae820b115e 0x26cc4c483d3006e))) (q (q (w 0x72c19e83db098e 0xcf46a2411783ea 0x52208bc117119e 0x5260d6881701d6) (w 0x6b608c811f102d 0xf403081171399 0x131c01b8988822f 0x179c13e41f5939a)) (q (w 0x14b213ec6ef0996 0x2a2402f806f03fa 0x132c4cc8c8f13b6 0xf6c4d983d311d6) (w 0x254c3748989067a 0xcf4263827d0daa 0x1844e681f5139e 0x340201ec03d022e)))) (q (q (q (w 0x1860708a2d0202 0x1a1c232824509f5 0x30943bf8a4905f6 0x1844a980e10d62) (w 0x8f419441178396 0x145428286a30cba 0xe1c6d187cf0e1e 0xd4c1ae89cf136e)) (q (w 0x33ac5d841f58662 0x1b9c34386830e62 0x9bc0f189a709f6 0x213c4db86b10396) (w 0x20dc3c2886b0cc2 0xbd43e487cb1492 0x3fc4c486e103ea 0x45c07b810301f2))) (q (q (w 0x2bb432b806112a6 0x23ac07081cb12ea 0x6fc6fc88ae822f 0xb4c4db82830752) (w 0xbd43e587850662 0x26643f889cf06ba 0x2e540e580e1022e 0x45e08b89990fe2)) (q (w 0x23ac08b806112a5 0x33f449041178396 0x16ac1d885d30ae2 0x24840f4881683eb) (w 0xea20fac5d303ea 0x4e411b8199055e 0x108a11ec7870f5e 0x19fc5fe42458336)))))) (q (q (q (q (q (w 0x254c65988eb0dce 0x1df44f489b71422 0x8f443a82450272 0x248446781f500e6) (w 0x3cc07683070612 0x35c0e581e703da 0x28bc4e741f5807a 0x8f6372873114fa)) (q (w 0x8f4122c4c51331 0x178c1f8427d8952 0x29f44e7861313f2 0x1b9426289990e62) (w 0x9f414181f30952 0x7d601e81f5005e 0x14aa13ec731139d 0xfc44fc42a780e6))) (q (q (w 0x1b9453e823d031e 0x24ec68c88ce831f 0x8f61a9837106ee 0xabc16a8d271241) (w 0x1cc40c789ce860f 0x266401e8585094e 0x184c13e418f898a 0xec446f8c2909cf)) (q (w 0x131427389988a43 0x68421144e7807a 0x15942368c868a57 0x18c02081368a5b) (w 0x28b406d87508083 0x215c3d28041193e 0x164c14c863d10be 0x314426183cd0b32)))) (q (q (q (w 0x20b4295852d0a3a 0x21cc3c3875514aa 0x24ec653887510d2 0x25d411381e703c6) (w 0x195c27684990396 0x8cc1028e628083 0x10449080730396 0x15b461489b319f2)) (q (w 0x148427385870d32 0x13144cc818f0186 0x2d32020c03d03ea 0x292439889cf047a) (w 0x266401e81cb0f52 0xcbc0204299898a 0x161c614869f0532 0x9f2020c18f09ce))) (q (q (w 0x10453e418f8a2a 0x13144cc803d0dca 0x233c28c827c8083 0x266401e81a70533) (w 0x1042c180c3098a 0x178c53e44e783ea 0x21d43d782a71242 0x371c4e745218b56)) (q (w 0x329c3988a7d1276 0x1b844d989530a42 0x72c34b86b90dba 0x13144cc803d0dca) (w 0x130a295c0410b56 0x1924339845908ae 0x3774074877704da 0x273c0f6850506e2))))) (q (q (q (q (w 0x329c3988a7d1276 0x266401e84990dca 0x30c2c085ab098a 0x14ac0fa80410b06) (w 0x1cc070807c8a57 0x1ac4490852d919e 0x273c51385e30a32 0x16ac372873114fa)) (q (w 0x72c35e852b0a42 0x13144cc803d0dca 0x7d402085830186 0x175453e44e789ce) (w 0x63c27345218dca 0x160c06185211366 0x266401e81f50082 0x2d7c4904041898a))) (q (q (w 0x7c40f489531276 0x1af407b81ad0242 0x1cf41538a26831f 0x4543c186ad0d62) (w 0x7d40e58073026e 0x6842dd86bd01ee 0xf4020818f11d6 0x2fea0fac4c51332)) (q (w 0x31944a944e78236 0x329c43a87d909ce 0x24840f381e91276 0x16ec0c788eb03ea) (w 0x63e020803d0d7a 0x34435586fb04f9 0x33f42d28817003e 0x12640f481e30bb2)))) (q (q (q (w 0x13042628999007a 0x26cc2b88041097e 0x373c3ee41f5831e 0x14ae2b889990a42) (w 0x148409b82c50b49 0x14ac09088eb0342 0x7d449085d300e6 0x12fc0c789b30ae2)) (q (w 0x266402080f70982 0x10601e81cb098a 0x63e03987931599 0x2484258801b03f1) (w 0x12c400d41f58082 0x4e43438c2683f3 0x233c07081a700fa 0x30c39889cf0a32))) (q (q (w 0xbc0fc893b00e6 0x269c35781f50062 0xf40208c311242 0x7d6039807c805f) (w 0x2662017c02f0489 0x1a445fe41f984fa 0x21ac3ec88350afa 0x32cc47586e710ea)) (q (w 0x1abc43781ad12a6 0x2ff447541ad877a 0xc1c0d980ba848b 0xfbc02f84771392) (w 0x50c45783cd07e6 0x2d40c980ba84fb 0x90416a87d28327 0x91c11d85a48483)))))))) (q (q (q (q (q (q (q (w 0x9f426182410326 0x22bc4d986dd048a 0x50c348856d0ade 0x1ebc41a8a8b0afa) (w 0x21d443588730fb2 0x12640e586c10dce 0x50e4cc83bd0d5e 0x26cc67c856f1879)) (q (w 0xcc459a41938d5e 0x130c1f0881705da 0x1b840c983890aae 0x10bc0d6814312a6) (w 0xf2c205840f0876 0x12640e584c509f6 0xc601883bd134e 0x50e4d38e030325))) (q (q (w 0xf20c9c56f1761 0xc601780410062 0x318459a83e11579 0x32cc67c81ad95da) (w 0x9060f089b68477 0x8ee65983310476 0x8ec122c24109cd 0x8ee26289991966)) (q (w 0x9144db81e10359 0x6b619884c51332 0x35c07082990185 0xb64172893b05f6) (w 0x1abc37388750eaa 0x1cd42778610848f 0x1ff4427851d0aca 0xf443a487410986)))) (q (q (q (w 0x166405e83cd07ce 0x26dc0fe881704de 0xe412383290ed2 0x1e1c24c89751382) (w 0x20b44348a5510ea 0x1b8435786e710e6 0xefc468856f0662 0x5240fd40398782)) (q (w 0x233c17988af11d6 0x69c04d81ab0342 0x269c0e580390332 0x50c122824109f6) (w 0x26640e581ad1366 0xbc018823b098a 0x26a01cc03d0082 0x107440b409b9402))) (q (q (w 0x77c0f28337146a 0x1ddc07084831276 0x14642828515119e 0x1bc06b88af095e) (w 0x26c08a813300be 0x8f416987870fb2 0x72c37388750eaa 0x24ec0708a2c8137)) (q (w 0x23ac5208e71119e 0x29f44e7809b0202 0x1d5401c89530e62 0x266411d86e710ea) (w 0x126437281cb098a 0xc427d89a70d5e 0xbe01e8041005e 0x30c2018c1df136d))))) (q (q (q (q (w 0x15c444e40399b72 0x32406781728083 0x3841ae82f48137 0x3262718150817b) (w 0x33e4678199022d 0x1b6a08bc283136d 0x72c05e8a4910d6 0x248401b89cf0d7e)) (q (w 0x1e1c43881348287 0x35c03986db10ea 0x233c28681bd02fa 0x1afc49088ff0286) (w 0x26420a1c93b062a 0x50c1c48d51019e 0x273c3988999022e 0x33e4c4893b006e))) (q (q (w 0x262401b88ef1729 0x6cc4574117819e 0x34dc03e88eb00da 0x30aa0a1c1990d7e) (w 0xe40a180d70742 0x273c3568921022e 0xaec4678989006e 0xf40678031019e)) (q (w 0x34dc4674031805e 0xb6418680d701e6 0x1b9c43a87d9063a 0xdc4e786ad0d7e) (w 0x284447584fb0212 0x254c0178989007a 0xcdc0ef81e70062 0x16ac54884748073)))) (q (q (q (w 0x1a34023860a819f 0xec3a5831d0812 0x3643ec883510fa 0x2f6429b853301be) (w 0x34dc08a887510d6 0x66c06786e71952 0x270450882ab11d6 0x273c35686bf12ea)) (q (w 0x233c1a989a70212 0xe455082bd06de 0xc44a981e703be 0xf40178989006e) (w 0x122c04940398396 0x9b4321867515e6 0x35c0be8177069a 0x233c0de850d14b6))) (q (q (w 0x29ba01dc35306ba 0x1ab41d8803b1262 0x16ac0848037139e 0x72c16987311332) (w 0x78c0f48037139e 0x24ec01b84fb172a 0x1afc01c893b14f2 0xc44a9802f1312)) (q (w 0xd5c2fd4039807a 0x73406d80e30077 0x1d5418f8a2d14de 0x11e16d86ad0fb2) (w 0x24ec02388750db5 0x1afc0e589751382 0x24840848037139e 0x33e27f8b32808f)))))) (q (q (q (q (q (w 0x273c35686bf18f5 0x248208bc921006e 0x143408741438ba6 0x2a54467899906de) (w 0x1332087c9210abe 0x6b605d81498916 0x2aa40248149016d 0x43c45781ad1732)) (q (w 0x336427b410f9732 0x5262ea83bd0b0a 0x6b64c4803703f1 0x6b4067848b04b1) (w 0x30a430a85d5115e 0x26641b788e2835b 0x157c54a8093119e 0x30a430a81ad0156))) (q (q (w 0x43c0f681f10292 0x45415780d70332 0x1cc6938c011366 0x1afc37281cb020e) (w 0x42401b89cf0d5a 0x21d43d787871242 0x11c08b88731516 0xe45ca89890286)) (q (w 0x262401b803112a6 0x349a017c03d005e 0x10841e240318ba6 0xf60e981928073) (w 0x38aa023c57101a9 0xb4c12540ab8a9a 0x125414840d5866e 0x20d42be869503aa)))) (q (q (q (w 0x33bc2ce888a821f 0x178c33b41178ae2 0x10c442941438c2a 0x12d20a4c4e108b2) (w 0x4244f08d21167e 0x6b615680a88327 0x214a0eac3450735 0x33942d441f98a12)) (q (w 0x24e426385e88477 0x906155826c847b 0x214a122c4891bbd 0x902123c47f090a) (w 0xd1433b86750516 0x9662f48b888483 0x1ccc11e427d8962 0xa46393893a8507))) (q (q (w 0x24da14cc5ad09b1 0x32fc46a42838506 0x9c4483892f151e 0xb1649b85e70392) (w 0x1bbc16282831269 0x24dc70689370d9e 0xa0c70642c59252 0xb842fd4283926e)) (q (w 0x1a7c5bf8918860f 0x24bc1cb863f04e2 0x36f449486cf020e 0x24dc162833d120e) (w 0x5e21cdc283126a 0x155414683a509ca 0xe44338814908b2 0x15c454889191b0a))))) (q (q (q (q (w 0x18fc1bf82710bb6 0xfbe11e8703072e 0xe6c1f78107125d 0x36f44948283126a) (w 0x24dc162833d120e 0x24da162c937098e 0x18fc02e439b898e 0x241c0398107125e)) (q (w 0x24a419e8dbd0dda 0x132c49581a70736 0x24d449b82c5116e 0xe2c491405d8506) (w 0x360c4978907020e 0xa0c49a805d0392 0xa441cd8929126e 0x2a4202ec937047a))) (q (q (w 0x8f658b83730c86 0x6bc59b82c3162d 0x9bc1834283951e 0xa46508831d0632) (w 0x17649b805d1c19 0xb1616181291bb9 0x30a212ac6dd04a9 0x24e21cdce2b0c2a)) (q (w 0x1b8426143ef8e62 0x11a40d641218242 0x1ac0318740835b 0x24ec41e893880c7) (w 0x142c495872b0e62 0x383c2f4845b0292 0x26fc44683e28293 0x10ee1fc8973085f)))) (q (q (q (w 0x24d40a4872f1271 0x11a427f824688d3 0x11a4398892a88d3 0x52602e81491272) (w 0x20f2234c72b1255 0x95223ac6450a9e 0x46c19442558baa 0x17e208dc6e105da)) (q (w 0x11d449a42ed85ae 0x12fe39587351276 0xde2234c469126d 0x141c6cb43798a0e) (w 0x138e0d58c768983 0x52a04fc09f016d 0x52e16082cd162e 0xb0626384c508d1))) (q (q (w 0x2992166c6fd0ca1 0x11a637b8c4b0556 0x7e2273c2a90151 0x38c39f41f989fe) (w 0x10ae222842a89ef 0x9fe1a2827f053d 0x22f214fca431015 0x1116494834581c2)) (q (w 0x15dc21387bd0071 0xbaa010c02104f2 0x3fc3a042798b22 0x3b418840f981f2) (w 0x162c56483b481ff 0x109e092881885d7 0x15aa175c2eb03e2 0x148623683ed153e))))))) (q (q (q (q (q (q (w 0x2f52295c1ed1961 0x14ee4db8aa103da 0x155632586810015 0x188c2abce2b0b0d) (w 0x155c63980468aef 0x15f62eb85711c56 0xd222c1c0e119cd 0x175c08b43498c4a)) (q (w 0x62c49e8a12822f 0x114482418b8d7a 0x2f646b083191106 0x21d43c387d90212) (w 0x13fc284887e808b 0xa7e372829e8b0b 0x2b2a2ccc50b15ad 0x9ec03f459d8bb2))) (q (q (w 0x45e2c8811680ff 0x224a13dc36d19e9 0x126c1bc45ad81ea 0x14ee1c3853a86f3) (w 0x38c2089c6cd0225 0x1af42cd45f98a26 0x73635a81cc8b37 0x1822200c5bf0801)) (q (w 0x9fc12045fb8b6e 0x10ae364842a8483 0xf2153c5bf054d 0x6e40a5403d8b66) (w 0x182636587ac8297 0xc8a085c2070215 0x1ac423243238d92 0x39635b80e488cb)))) (q (q (q (w 0xe0a05fc105017d 0x1abc107438380e6 0x76e10381da841f 0x2692103c5bb1361) (w 0x251a305c9b10b5e 0x7c06a46118b76 0x15c45a981e7191a 0x156c68b856a81ab)) (q (w 0x71637e81c48c73 0x11aa31ec271080d 0x17344e3446b88fe 0x19862e688e48cbb) (w 0x1ea340c5d3123d 0x281a002c0050012 0x2d32341c6b506ba 0x5e235cc6131722))) (q (q (w 0xccc59746e9810e 0x1cfe01b891e8e73 0x343a3a4c5cb1a3d 0x131c4c347518d3e) (w 0x1da65a78af68ecf 0x1dae3ea88411bf9 0x13aa3c9c103182d 0x92a0a6c14d0a06)) (q (w 0xcdc0f38c8d0eca 0x259c0f3893889d7 0x69c23245038d62 0x24e42f184ea8f4b) (w 0x23a23d5c6b112ce 0x185c4eb47ad8342 0x26923dec2d312b6 0x17442e589c7176a))))) (q (q (q (q (w 0xf8e1f187dc8f93 0x21cc25b867d0dcd 0x2e3c73747d393c2 0x2c545ea47dd92a2) (w 0x201e1728a5e8ff3 0x19f433c8527096d 0x81459589b08cf3 0x8fc09c480b83fa)) (q (w 0x10fc316423f8266 0x1240d64819851a 0x17241bc0b70176 0x383c70d483d8e62) (w 0x24ec41e8939097e 0x17225fc05d0582 0xb04494483d8e5e 0xc5e1e78316909f))) (q (q (w 0x1b344f489e10835 0x176372805c8837 0x8b2438c83f085d 0x9f449d48838ba6) (w 0x24ec427805d126e 0x24e441e893484fb 0xe2c13e483d8bd2 0x213e08184b484fb)) (q (w 0x24ac1f784bf0bd1 0x2d821f7c05d126e 0x1774203428d851a 0x13411244bf85a6) (w 0x9f421b89229127 0x24e45058a92886f 0x17449b86ad0d5e 0x13141f7489d87de)))) (q (q (q (w 0x25c0ab818491c7 0x1e6443e846b0e12 0x2f6443a886b079a 0x180c0cd86e71a72) (w 0x19cc46a85ab0de2 0x22dc13886750e42 0x143432283910a8a 0x1b04276814903f2)) (q (w 0x227402e893707de 0x9f449181090cae 0x16ac44b8114812f 0x9c433a8199037e) (w 0x11fc32285450ad6 0x17449b83ef0d82 0x195c44e827d1246 0x55e30e89d68293))) (q (q (w 0x91c42981858ce6 0x10dc13881c50c7e 0x5241f786c10dce 0x24dc2f48939012e) (w 0x238c494810900ba 0x9f44918657113a 0x10ec49b41f99276 0x25c0a481f900ba)) (q (w 0x9f449189290212 0x24ec47185e91272 0x1741fc8936812f 0x52421b86e68293) (w 0x248c02e89370d82 0x1b5c32b889d04fa 0x24ec4718929012e 0x25c12c82c1012f)))))) (q (q (q (q (q (w 0x50a02ec05d126e 0x67c08a4097890a 0x17441e414380de 0x52620a82cc80bb) (w 0x15202ec8e300b9 0x10d404a405588c6 0x9fc1548b9d0172 0x1e7204acaa106da)) (q (w 0xb4c1b882c51636 0x91e2d7897c83f3 0xc6a12cc72712f1 0x262213ec1ff0fb2) (w 0x142c4c387230722 0xe445fe88da8583 0x1741a98666859b 0x2f4c4268a15088a))) (q (q (w 0x1fc466589410a16 0x1ca44c485cd12f2 0x1cd439789870637 0x15146a543ef9306) (w 0x208429e814e87f3 0x53e1f7850b07f2 0x121431f82710309 0x18bc176889e830b)) (q (w 0x105608084df1046 0x33a402e88ef1282 0x21d43c3897b11a2 0x243c2cd886914aa) (w 0x10563c38414886f 0x8c43a082b1113d 0x11140718af10112 0xb7c16e82f50882)))) (q (q (q (w 0xe7c3a78ce9077a 0x10544a088ef00ba 0x295421b87070c1a 0x21d443487af0eaa) (w 0x25544bf890f0b36 0x25f40ab897b0b5e 0x15ac2a488db030a 0x53c4c386ad090a)) (q (w 0x1c7c339418587de 0x15ac0ab818505a6 0xb320abc3ef090a 0x1f7c43a87d905b6) (w 0x332c4a08cd500ba 0x7144be85af0716 0x55c1fc840312f6 0x30fc0af418587de))) (q (q (w 0x8d41af84df089e 0x21a43d7883514aa 0x814038887510d6 0x16bc0c2890f0b36) (w 0x2504665889f0ade 0x7141c58c3312fa 0xfe420184cf0a7a 0x195c4aa897f02ae)) (q (w 0x261c356871707de 0x100a038c97b029e 0x55e23f843109fe 0x1d5428686831179) (w 0x16bc16d87df10ea 0xe2c4be805d1282 0x261c0ab84bf19aa 0xe2c030894082af))))) (q (q (q (q (w 0x143416088bd11b6 0x25ec038815719d2 0x2fe2030c3ef029e 0x22f446d819b0202) (w 0x21d43c3850d0582 0x174477894107fa 0x1c40ab890f00c2 0x1864bd83ef029e)) (q (w 0x1c61c8886d11b5 0x18fc2b885d50c1d 0x2a8402e41578dae 0x21b4610859a82bf) (w 0x2504487815712fa 0x16ec0a1889e830b 0x178c4be86770916 0x185c08081850f7a))) (q (q (w 0x250466588db0f3a 0xe2c1c8838513ae 0x261c3568061071e 0x261a030c3ef029e) (w 0x1844bc87311c92 0x140452c406187de 0x178c04b83f10806 0x25e1b2879d0c26)) (q (w 0x25e04b85c712f5 0x1b9c04b85d3121d 0xd1463f8a4910d6 0x2504358835306ee) (w 0x22ea04bcc590fe2 0x21941de814f998a 0xd1428982650c06 0x1d5441a8b6901ae)))) (q (q (q (w 0x20a41fe887510d6 0x1b94487809712f6 0x25e3f8894105b6 0x236c3ef8c210ebd) (w 0x1f3c4bd838d0b8e 0x250404b850b0a36 0x16a42f640978fe2 0x11fc6a5867508be)) (q (w 0xb0c15184030556 0x31c30c86970df2 0x2d1451c8a2f1c12 0x17428783710a16) (w 0x1c8c4bc8987012e 0x1844c4829f0e56 0x91a030c6e507de 0x1a5c4bd88291b0e))) (q (q (w 0x28bc7048c1b0cca 0x16ac37283711472 0x174645875e812f 0x22f471280971312) (w 0x6dc46d8101037a 0x142c3f8894100c2 0x31e0808464812f 0x28bc4bd86af0285)) (q (w 0x664063805d06e2 0x6fc44f81bd117a 0x6dc46d81011996 0x142c3f8894100c2) (w 0x34740304097812e 0x25c4bc872b1312 0x260c39a831a812f 0x7b44144097812e))))))))) (q (q (q (q (q (q (q (q (w 0x17416c830b04f6 0x29244f4873717fa 0x32d4099877f0efa 0xe8408086ad0dca) (w 0x250466589d7074a 0x236c39189890716 0x25e40de88bd036e 0x66404b89870e62)) (q (w 0x20a408a40c780c2 0xc4c48781ed00da 0x31c06b844509ae 0x275c4a08ccb0202) (w 0xe841d2838f0716 0x262435681990dca 0x6dc46d81bd0e46 0x1cc44bc81bf113e))) (q (q (w 0x1860308097130e 0xeca063c37100b9 0x2a8458b805d088a 0xe1c3fc418586a6) (w 0x4240fe83188463 0x26c2123c8750fb2 0x91c27585d9015e 0x91e01b86bf0dce)) (q (w 0x13440a80ed124d 0x16ac2d684eb04a6 0x79c6468765048e 0x112a123c337006e) (w 0xcdc55084d7146a 0xb9413d89b684cb 0xfd432d859284f7 0x23b440787f31082)))) (q (q (q (w 0x93c4e3895100be 0x19f428187ab0462 0x81c35f86e50cf6 0x93e01b89b107a6) (w 0x79c123823112a1 0x49c4a84231806e 0x81c1e9824f04f6 0x91e01b86bf1362)) (q (w 0x2e52127c5d909d5 0x2ce429389970592 0xac601b84b1139e 0xb064b389770dcd) (w 0x992127c24f048d 0x26c4164c21b042a 0x93c0fe8a8707a6 0x424118867f0cfa))) (q (q (w 0xe441584231806e 0x34e443488e91a42 0x25dc4b386bf0582 0x135c07988cd01ae) (w 0xac465442c1806e 0x233469c88e90722 0x259c26b80d701e6 0x424164824f12ee)) (q (w 0xb3601b827b12a2 0xac216ec1091951 0x254416682dd071e 0x93c4b3897704f6) (w 0x91a127c0370592 0xb0213dc24f0546 0x91c0fe827b0462 0x85c1324231849e))))) (q (q (q (q (w 0x91c11889510422 0x34e2108c037049e 0x273c4a587cd0cfa 0x2a8461580d70716) (w 0x1a044a882bb119a 0x91e076844a8463 0x8c64a883870461 0x2692127c72d139d)) (q (w 0x14ec4d88527143a 0x91c1c58221139e 0x1e4c0fe83871206 0x9964e584cb132e) (w 0x1cc1e9846d1559 0x16cc1d481c1016a 0x265c1c488cd034e 0x2c2c4e3427b8996))) (q (q (w 0x12c13d89b10e5a 0x91c4d28b9900a2 0x14ec13b87f901ae 0x273c130836d1556) (w 0x9941c589b70652 0x132c36a8793132e 0xcac48f82311396 0x8c64a882bb05ca)) (q (w 0x99600d84c5132d 0x254411889870a76 0x202c3a14231923e 0x32743be867f139e) (w 0x1cc09c807d0e56 0x13144cb801b034e 0x233406b86c10962 0x328c373427781e6)))) (q (q (q (w 0x1df43c289e910e6 0x261c0848c0104f7 0x9de06b86c104ee 0x300413dc6c104f5) (w 0xac04a42b18212 0x4dc456805f173a 0x2c541b7827b1046 0x9d40cd81010742)) (q (w 0xc3c5558a1111d2 0x1a04118891f061a 0x1a0448f823104ee 0xc4c0f68264812b) (w 0x12c41c68a111542 0xaee13d8bf884cb 0x23a2160c1010336 0x99613b82c104ca))) (q (q (w 0x6c0f689d71985 0x131407989970626 0x12c41328275119a 0x2a840f6831284cb) (w 0x2c4a13bc38d1422 0x275c4cb88ad037e 0x23a459c85291046 0xac213bc98704ee)) (q (w 0x259c25b827701ae 0x204443486e70cfa 0xc7413d87d713d2 0x1b0413289870212) (w 0x1a0448f809505b2 0x2cac64e40958462 0xc7c33c81fd139e 0x19fc4b389e913c2)))))) (q (q (q (q (q (w 0x2fe408a89b10efa 0x4243608073020e 0x15c42ea8b5284cb 0x4040d082ba84ef) (w 0x1cac4e7839111d2 0x1a0448f8231132e 0x275c5088b388563 0xc7416c8311050a)) (q (w 0x21d443487d91956 0x22b2160c9870212 0xe4404388e91046 0x9dc50842c993ae) (w 0x12dc5ca8b391362 0x1f5c40882c9020e 0x1b9c33e89671946 0x5f4360827b0582))) (q (q (w 0x4240de80f30a1a 0x233415884c5130e 0x8c4340891f04ea 0xac6102860884eb) (w 0xaea160c107130d 0x23a40cd88e90202 0x9d41188681123e 0x261c08482ba8593)) (q (w 0xaee48f82310d02 0x2e541cd8e6f1349 0x121c2b5851d0a92 0x261c0848cad0a12) (w 0xa42166c2c11362 0x1e1c60080d901be 0x26941fe88750fb2 0x1b0448f8971137a)))) (q (q (q (w 0xb244c382310212 0x70c2c6429184ea 0x284405b81ed04ee 0x129c14885710746) (w 0x151c24080a70ad6 0xb044d882c9012a 0x694456891f0462 0x2e52148c2750576)) (q (w 0x14fc2b5848b0722 0xb2414882cd09fe 0x694456891f0462 0x992148c2750576) (w 0x261c1488997034e 0x9d41188681123e 0x265c39584fc84cb 0xe941648265098a))) (q (q (w 0x2f844e54265812a 0x271c39684fc84eb 0x20d44f081da8523 0x136c3bf877d0782) (w 0x23a40d0852917f2 0x2c2c4e384770522 0x1b443e48275134a 0x26f403981071362)) (q (w 0x4243668339123e 0x9944e584cb132e 0x93c4e342318462 0x272c1188766849f) (w 0x31ac189423184ca 0x141c56f426596b2 0xa462a78bd684eb 0xea215dc2e3060d))))) (q (q (q (q (w 0x5220fcc37103f2 0x1c9c4d841498a96 0x8dc0e6826a8583 0x1e1c3d78755152a) (w 0xb2601b895084d7 0x28441c686170ca9 0xe9c11e42cd8746 0xb763358dea847b)) (q (w 0x160a16fc63f022d 0x22ea183c6830f8e 0x14fc0a6431b8d2e 0xdc39889c6829b) (w 0x21345d38312873f 0x1721b8c37109ba 0x10f4316432b8656 0xfbe0708cd28747))) (q (q (w 0xfc635f86bd12f9 0x205a20ac8ef00b9 0xb5c44244378e46 0x184c16286768877) (w 0x39f4078443d8baa 0x1a842748351095e 0x84404a40f182f6 0xe2c4cc4095930e)) (q (w 0x25e01b80968423 0x11a1a8c03712f1 0x7cc2eb85711ade 0x113e2bb88048897) (w 0x131c22fc0371281 0x11ae3688d9888c7 0x133e54286fd089d 0x98c22782f11cf1)))) (q (q (q (w 0xf8c00480030896 0x11ac23186d1099e 0x193441f871705be 0x131c2eb85710786) (w 0xf0e393895285bf 0x118c4a88e1905be 0x113e263894085bf 0x175c368885105bd)) (q (w 0x131c4c142df8da6 0x133e6bf899888d7 0x250a26bc4cb12f1 0x13764a684cb0e66) (w 0x118e26e846312a1 0x1376293852917a1 0x132c4c9838b1519 0x11ac01b89c708c6))) (q (q (w 0x137e5518b6888d7 0x2fe2274c01b00b9 0x11aa275c8e90342 0x307c07844fd8e66) (w 0x146445d87a31466 0x35c4c3844506ee 0x140e07088cc8a03 0x1cb441580370f21)) (q (w 0x11ac263846309fa 0x13f6392898688d7 0x131c5a58037121d 0x144e39688388a1f) (w 0xdc4cb451b806e 0x32606481728aef 0x118c3818d7f0421 0x25e2231c46b0996))))))) (q (q (q (q (q (q (w 0x265c01b85b3898e 0x118e265846b08c6 0x17a64a1846b988a 0x5f21a7c34f00b9) (w 0x132c2f4436786ce 0xf346f6818e8bd3 0x288c0d089db0206 0x176c4a9863f00e6)) (q (w 0x17a416f894508c6 0xb7e22785e90e4e 0xb7c2f4c85100b9 0xb7e36884630bb6) (w 0xb2416f83db1211 0x18b2164c46b089e 0xba407f42df8516 0x113e28f8e3881ff))) (q (q (w 0x2724265851b1331 0x11ae19c87ba88c7 0x9843218bdf1521 0x9f4135451b8bb6) (w 0x24ca135c6b505b6 0x1941fb819d08e2 0x9ac3fb88131076 0x74c07e80db01c6)) (q (w 0x1b3418a83ad0b96 0x19635a810900e6 0x146c13687010695 0x185c6f182dd0da2) (w 0x15c408b8589078e 0x12944908065134e 0xf6c4e789990956 0x214402e80370996)))) (q (q (q (w 0x1b4423186570bb6 0xef401789c10592 0x262213ec4a70946 0x132c26389990686) (w 0xd0e079846a85bb 0x6741df8daf1265 0xb6c18a83ad00ca 0x3f407180db01ae)) (q (w 0x9ac41d88130d6e 0x1b3403981d30b96 0x6ac4fe40658212 0x355c457851f0926) (w 0x378c53f846d0906 0x19428385170eee 0x38c13587f7062e 0x3f44e788cf01b6))) (q (q (w 0x74c36680371af2 0x1cc08482db0d6e 0x132c02e89891332 0x27242ed8851098e) (w 0xf6c49085cb05ba 0xb2418a83ad0da2 0x9f402389a71382 0x23dc5f240fd805e)) (q (w 0x5f40c8817a833b 0x1c120bdc517011e 0x16820c8c6fb05de 0x9ae00f826d0542) (w 0xeb418e82bb0631 0x115c11d427d862a 0xd6c01d42a18c96 0xbdc01dc315075a))))) (q (q (q (q (w 0xbbe6868afc85bb 0xd2e2aa840f0af9 0x11a231c26305e2 0xc04389446b95d6) (w 0x1be4282849b1846 0x128e084884a8603 0x264c4c189db11c9 0x147e00383b88a0f)) (q (w 0x1f022bec01b121d 0x15f44bc45a18016 0x168600685a08bdb 0x11ae2eb857108d5) (w 0x1826325854f14c9 0xc7413e86911339 0x66462481728c9b 0x228403982b908a6))) (q (q (w 0x301448885ab1732 0xb9c1ed885117c2 0x3cc1a1830d0396 0x264c19c86d106de) (w 0xb24084805d0726 0xae40d284528cab 0x20d44f4864c8cb7 0xadc326c77f0efa)) (q (w 0xbbc0cc8453026e 0x264c4c78d7f01fa 0x1cc16481090d9a 0x228402e83930672) (w 0x4241c989930cb6 0xb242d58655117e 0x262c359891100e6 0x177c01b82310bae)))) (q (q (q (w 0x19342f8445380ba 0x1cc16481090d9a 0x19342af465b8d66 0x196c46e88611142) (w 0x262c3598453039e 0x175c48880370462 0x1744c783390bbe 0x22fc16481090d9a)) (q (w 0x17436888510caa 0x6a229c4cb0b66 0x17419c845317c2 0x1ccc4c3401b953a) (w 0xf6c00d45b39306 0xdae1b5805c8037 0x1a3c23883e7021d 0x27fc25b85650d16))) (q (q (w 0x14a41ea89e11062 0x11543bf877d0f0e 0x2fe435988e50a0e 0x246c4d087bf00e6) (w 0x43e258855b136a 0x8c41c987331191 0xf6c229801b006e 0x1ccc11843e780ba)) (q (w 0xf6c229801b006e 0x2f1c3a0445580ba 0xefc4f48cab19fe 0x136c3be82030782) (w 0x1cc5fc84790452 0x26d448d89a1021e 0xf9c0d384f908aa 0xe4c19c8315075a)))))) (q (q (q (q (q (w 0x16ac16481090d9a 0xdac01b82310bae 0x1741ed84530036 0x1f5c0cc8160821f) (w 0x2acc523831d0752 0x318c58d82d9180a 0x43c1b780f30686 0x4241ed836b0bae)) (q (w 0xb2419c801b0d9a 0x11e4454401b80ba 0xf3c4f28316821f 0xdf402e41618a4a) (w 0xc5e079805c8463 0x8ea1a1c10109d5 0x106c65583cd0a3a 0x2fe4114877d03fa))) (q (q (w 0x147a11dc0730212 0x13842d0436b8016 0xdf637b87eb0e22 0x260a1c9c6c714e9) (w 0x137a1f3c0370e5a 0x114e22288bd034e 0x243c03983e71482 0x25ec16482db07b6)) (q (w 0x236c00d82f3006e 0x6c01b82c90ebe 0x14021f3c03709ae 0x243c5b484450ac6) (w 0xf9c3e88a4907b6 0x25ec38182c905b6 0xf9e00d82f3006e 0x1464039845312f1)))) (q (q (q (w 0xf6c70d890f0a16 0xdc4bd82c905b6 0xf9c07e801b05e6 0x8e46f4822287cf) (w 0x193c5f08445961a 0x11c201862108c2 0x129c2828515177e 0xdc5ef82c9062a)) (q (w 0x114e1f3801b05e6 0xc54230864f0889 0x111600d82f30592 0x15c4001859d07c5) (w 0x187c1a3855488ab 0x194c502846906fa 0x15c469e86d104da 0x1be461144db8bae))) (q (q (w 0x187c20145078936 0x99c17885070aae 0x8e4541800909b6 0x34f4222845503e6) (w 0xb2418a86d117c2 0x15c400d82f3006e 0xf9c5398bdf0bae 0x1d84487423988a6)) (q (w 0xed43ea821b0fe6 0x9b40fe81910726 0x118432780fd161a 0x11dc5ef82c9107e) (w 0x132c4bc8a731306 0x2ad4564801b006e 0x12941de85710bae 0x6461f38239008e))))) (q (q (q (q (w 0x2417883650e21 0xb2418a86d107c6 0x175c2b8801b05e6 0xd1c1be86528727) (w 0x35dc135426784ce 0x295c1c98267003e 0x100c37c850701a6 0x11c55a84a50322)) (q (w 0x29cc229823908d6 0xf9c2b885d717be 0xdc16483150da2 0x4d200fc01b05e6) (w 0x137a023c7d70f0a 0x131c00f419180e6 0x2da4095831e803f 0x1ea43d38a4913d2))) (q (q (w 0x4ae03982db159a 0x168211ccbed16d1 0x386c133c5050a2a 0x38c034823884d7) (w 0x1d5416e831e868f 0xb7635a82db0fb2 0xd04384806f00fd 0x439d878b0eb6)) (q (w 0x40407d81050026 0x4e40998a5d02c6 0x1d543c287531102 0x1a0c1ae84f90f96) (w 0xb6c18a83ad0d6a 0x69c00d80e10592 0x1fe03982388027 0x1fc0c780db0075)))) (q (q (q (w 0x41616d81010342 0x1dfc0828a491c79 0x4040d0834717f2 0x21c407e410585b6) (w 0x261c39987271306 0x131c2658979003e 0x236c082890e8473 0x3f40e48391067a)) (q (w 0xb2439987271306 0x25fc00f89870036 0x8e44bd84cb12f2 0x11841a54239898e) (w 0xbc41308b0d1aa6 0x7c001844b04c6 0x298c004801b05e6 0x15c411c84b10bae))) (q (q (w 0xd0616483150da2 0xd2e09987c70765 0xdf60708bed0d05 0x3841c9c35d07bd) (w 0x100e0cd834a87cf 0x1c2401d812b031d 0x1d041e787fd09a2 0x1a243478daf0972)) (q (w 0x76c432857b077e 0xb74409883b1102 0x1fc1a381d301b6 0xb6c18a83ad0c0a) (w 0x174435a81090d9a 0x112c004846285bb 0x2641f845507c6 0x262c2b885d7022e)))))))) (q (q (q (q (q (q (w 0x263c1ed891105ba 0x1ccc39280fd0996 0x6c17983150da2 0x8e4258801f0592) (w 0xe4428941178cae 0xc7c3eb878509d6 0xb6c113834103fa 0xb2408486cd0036)) (q (w 0x2b945ef82390cae 0x247a16ec01f022e 0x7c08b82dd07b6 0x45c2898ae485bb) (w 0x20d42bf4341803e 0x355c30383bf0fde 0x44c22787410ffa 0xc541d689e913c2))) (q (q (w 0x170c0b084770d9a 0x1df41c884ea8227 0x74c06d83410226 0x247c039807f068e) (w 0xb744d286b707b6 0xb6c08b8ae5137a 0x8e4084801f0036 0x1eb411d407f8592)) (q (w 0x18fc1ed8391123e 0x2b9411c82c90da2 0x44e00f807f138e 0x23a427589eb0ebd) (w 0x9d43208cac822f 0xf3411e841f0b46 0x19c2b881fd033a 0x27840c98d21089e)))) (q (q (q (w 0x4243668315075a 0x5860d78527137a 0x5ec043816b1959 0x146c58b82751422) (w 0x1df454a88ad05ae 0x233408b81af02c2 0x197c06b80e301c2 0x3f41ed8b0b123e)) (q (w 0x2b944e385db0226 0x42400f801b0da2 0x44e03f82c90472 0x1fc2ed85df1235) (w 0x5863938112822f 0x2ecc0cec6171421 0xbdc71e81cb1316 0x44c35a82c905b6))) (q (q (w 0x5841ed89110036 0x1904307423b81fa 0x28440bd838d19e2 0x9d4095898b0ae2) (w 0x244418a83530076 0x8ec07180db01ae 0x29243c28135026e 0x1b4436687d10fae)) (q (w 0x1cc1be8d17117e 0xb6c08483db1222 0x8e408987190996 0x5840bf82c90036) (w 0xb2400d8d0301fa 0x58403f8ae30472 0x176c571403b81fa 0x3f40b0807f0076))))) (q (q (q (q (w 0xa5c3a4898a8077 0x13dc31788551116 0x22240398c010e36 0xf3c488873d0f0a) (w 0x1f5c3ec83cd07aa 0x14e404c83db0faa 0x164439388dd0ebe 0x1b3400d8315075a)) (q (w 0x1bcc03f82c90472 0x132c01d811301fa 0x4141c888e48077 0x2684265899301fb) (w 0x176c2eb8117136a 0x44c03f82c90036 0x26d407e41178076 0x6c01d83db1236))) (q (q (w 0x3f603f81130592 0x26842b8800917bd 0xbcc18a86d101fa 0x45c03f84b1003e) (w 0xec1ed82c90036 0x19446040098472 0x13940bc88b5118a 0x1164703881910ee)) (q (w 0xe9433a8af30ce2 0xdfc1388391073a 0x21c41cb81c90c7e 0x156c00983db0012) (w 0x12c400f82c90036 0x8e401d811300fe 0x20645c34009822e 0x19c42b38459091a)))) (q (q (q (w 0x9c41d2867515e6 0x325415183db0446 0x1f5c40884b5079a 0x1a7c61b851d1a06) (w 0x21c41cb81c90c7e 0x12c400f801b062a 0x8e401d82c90212 0x1fc0048ae3022e)) (q (w 0x4e19d805c8013 0x17200dce130e21 0x12c454e401f86de 0x1961c888d28077) (w 0xce4177407f93be 0x22540dc8d0300ba 0x204c3ec878709c6 0x2448a83d300fe))) (q (q (w 0x1fe488890f0212 0xd7c0c68b0517e9 0x20cc3ca85290312 0xe4420d865911a6) (w 0x247c104856f04de 0x3924191891313ae 0x242c42885ab0bc2 0x42436486cf122e)) (q (w 0x2448a83d3034e 0x17407089ee81fb 0x1fc45a81a701fa 0x2448a86c91222) (w 0x3954265890f0212 0xce402e403b8076 0x1044197858880ff 0x245da85e10d32)))))) (q (q (q (q (w 0x244401d8b6281fb 0x247c01b8a9c8077 0x246a01dc4cb0076 0x132c488803b0a1e) (w 0x7b41b6830a8077 0x34ac23a801a8227 0x1cc448d891f0dee 0x6e01d891d0e6a)) (q (w 0x6c48787310e7d 0x6e490803b123a 0x45e0dc82d714a1 0x4d2095c7e100b9) (w 0x1cfa0b0c06b01c6 0x1dc20bdc90f0e5e 0x13140bd41898d82 0x6c488803b123a))) (q (q (w 0x1afc081814282f7 0x1cfc356892100ca 0x247448884c5121e 0x19600d88950076) (w 0xe2c59582a302ad 0x22d20e4c93f1c02 0x54446981730be2 0x275c1c283910516)) (q (w 0x14024807b004a 0x206405d80b700be 0x18fc31e82ed0baa 0x6fc2458037038a) (w 0x21d43c3806505ae 0x5ec48d81c90dce 0x1cfc35686bf1242 0x6c48884c5121e)))) (w 0x2c03b123a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(2,127004868329512),(3,119860593524869),(4,2040039),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,136901614182452),(12,99143871166988698312605766),(13,92367433244712),(14,10920940892388331790341),(15,12684861492),(16,504463087085592613),(17,7674638256168252850309),(23,17047003262),(24,1333132013376708644),(27,2072663),(28,1459221260285812740),(29,16711483432),(30,31133566403653505653219348),(31,131956831748201),(32,8560329707622524969126),(33,1022569606016082725675769102377),(34,1697904891965734940),(35,170975534678024),(42,15436669071),(44,1540287703248429078),(46,1474612),(48,14362288214),(49,218257487446025),(51,12618144956902162350135),(56,93701159823438303788982313),(62,36574359997418661516312584),(63,16711622708),(64,968374535534575763),(70,66497856833787026402869381),(74,9298122884637088776313),(75,16980295801),(76,4685864846376405737503),(77,6936696433976968110220),(78,1148556455726514206),(79,62870636594538024132509831),(82,72845455265533977341075596),(85,8449613206687204286623),(87,207264854761527),(89,62870046294216368882516103),(94,1387177408263913501),(95,4353895502396998811655),(96,139104395952311),(97,120960709066900),(99,16980090932),(100,4482878044082744748514611005898892),(102,5071211535724672334564730135298228),(103,123709756571796),(105,100067639189659),(106,8892375605650516254889),(110,1540278906819895303),(114,107605761608481291773386757),(116,1139543212245352635),(120,5091471663012079678852608587628684),(124,1787965338030366724),(126,628948804481637809261374767272),(127,103366241058963),(130,309517050082244038691222003743),(131,56630687752233),(133,119998505701174801837842436),(134,170430141227027),(135,1080943082923106385),(137,1031425481885761709),(138,36574359997418661516328968),(139,8892267504960976068744),(141,968375087236694163),(142,1080963974248079414),(144,8191322758108935544991),(146,80273342496881),(147,36574359997418665207709751),(148,16980091054),(149,846777896961876020),(158,3837386685926659776553),(159,136350113136694),(161,36574359997418661449220113),(162,47525620721578902583925415900747022350),(163,196264973205512),(164,9408947495057036632279),(165,8117364616987958976652),(166,9224385467181551575197),(167,1139531665158414484),(171,77077913371533558110601384),(175,12685000756),(176,153935184838661),(178,139104395829405),(181,72845418376549429549342860),(189,92367433375784),(193,1148557008033128636),(194,93095184168065989614420023),(195,59487841446556514229839341388693282854),(196,36574286156372233114869780),(197,60819442221795472521859221434713882694),(199,3726481016212118831126),(200,3726481021160122482708),(201,1022612829947960112727198457911),(203,1477237859160735749),(206,132507057823903),(209,1008906928288096279),(212,59156568563266547544185103954687098884),(214,131402243891334),(216,614086269680406192556596240504),(218,8892344075504718176401),(225,138554573168781),(226,1148550411634614491),(227,140204444549301),(228,1148550407405903977),(230,11363757328498919055401),(234,1144018221416169630),(236,881448370804924729788666847237),(237,59157582688701210552422921164468436996),(238,11363757363134139375652),(250,36574359997418662120390676),(252,1139543209225396384),(256,2150190453584585897409895756611588),(259,1135033558257049705),(261,101166144020625),(262,1144052859924365409),(263,299614134341569281547066179604),(264,123157584265312),(270,76473450461721295787974813),(271,103371422542624374026666071),(276,247718872373968904),(278,1477237857751449641),(280,16979828788),(286,623994626140793147029099847837),(287,123622995624126564679286804),(288,132506722107581),(290,9335137996364336988305),(291,1135006621899997308),(295,1144052859924349025),(298,1085494519158989007),(299,9298163434072474353694),(300,1008923972799012950),(302,37480832969660160073408558),(303,136905774383158),(306,8560320677882342318244),(307,139104328851662),(308,1860043276791988246),(309,140204713050318),(310,12483674284),(312,17114734769),(314,8080520668986331078804),(315,1085494519158710445),(316,59485508672314747789346716269643661378),(317,1265578022724362262),(318,767558491579571867796048625668),(319,1548465),(320,28412966764657727915606036),(321,132503500480669),(326,130302598029444),(328,9408956492909435781240),(329,10920940921526195445801),(330,74357719596934553157623974),(332,107598678099293235598630980),(334,1085497268139057319),(335,139652339015799),(336,77078097838970448727629990),(339,1333122118241820708),(344,36574064795469738422902806),(345,14610330271413866733609),(346,287228385464641857925272567816),(349,262463237633895815541051154436),(352,1135033558458220641),(354,139104396026033),(358,76775681921134053354315935),(367,1135037413527748797),(373,72544109497576523344003206),(374,1085498367919530129),(375,1148519072197247121),(378,1387141674136010772),(382,136905774579798),(383,136350985551902),(384,626472017524212379006811938981),(385,1855500640139247624),(387,4611924736697375531016),(395,10537312308),(396,170427993604118),(397,16980566173),(400,1121513967375269942),(401,3837386685926659776550),(405,12416639028),(407,9372031484513433788581),(417,693322590156178302557533577247),(418,963856087936049173),(420,139102986543277),(421,37781145719973125566939156),(423,136904768413748),(424,139103255052384),(431,13134644787616005505101),(435,66497598583873594096517260),(436,1842008535035191302),(437,981900731069595794),(440,77078356133923174164635796),(444,1126021967331451037),(446,4611924736697375571976),(449,1022569908321504767206054346761),(457,37783211899425670033547284),(458,1044961022799651021),(461,8892371100950639263949),(463,1080930438539386967),(465,1135037413527888044),(469,80273342496835),(470,1491011),(471,1080949680596918300),(472,1144040757646008425),(473,11363757332347545362452),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(481,1144014369299636278),(482,1459221259950268420),(485,125358017388676),(491,13208364209916567019527),(492,468430991934283783),(495,4280036471257237463060),(498,126457864577158),(499,4612208483816610111517),(503,126034501659974902867107869),(504,126458199482487),(508,9408924968811891384480),(509,153934379614228),(510,1693419987123232809),(511,1144039664711049316),(512,1477237308465381417),(513,309503145738019844095079530516),(514,139100503318676),(515,9408924972660920287408),(516,15053020595190753755202),(518,112709740839044),(521,113809252466820),(522,132503433379892),(523,1062975421308903557),(524,120406322233476),(525,1860034479557894166),(526,4422080338314117699579800034803847),(529,139649520484382),(530,1108007568553853078),(531,131951194325124),(532,10920940921525859852293),(533,108211478896886720404004943),(534,15385147562957692182545),(535,9408924972111030304974),(539,9371603588666186768505),(541,8892344067803103477896),(542,1139543212379906256),(547,20937876512142583823452365227420729352),(548,108203214755541699263078479),(552,4464580488031405252639),(558,7637744768020833730696),(559,139102583701558),(562,36574359943347428441432086),(563,3468379729263694364680),(564,1148557009710989532),(570,1148557009375387855),(574,2271892347914856037619194541916176),(587,1801489334743490578),(591,1148538315932745878),(592,4990047236498794649552538305634439),(593,117658347823127),(598,584376917884796147473245946020),(601,136905372770487),(602,1540282755446259734),(605,3468379737510031573012),(606,1540295950055694355),(607,1148550411634475177),(608,8080394567646874599564),(612,4649043430668579029033),(615,1144052859925168224),(617,31433842382078812738453512),(619,136903559741526),(620,107598678076773038438522948),(622,819708464871432246),(623,30527332525343723378343944),(625,153938137628689),(627,113260302033030),(628,1026874047126208553),(629,84634105243674109198802966),(632,567510184407785513),(637,1144039658134380649),(638,1135024762365288534),(640,72543961856044646663897109),(641,1134992876326264853),(648,8892344075503711551645),(656,84633109407777280519348244),(657,1148554252474834967),(661,8449626711987857039533),(662,42206153234066712885195257872606634016),(669,15369429173),(672,567044850418962585529831628948),(681,140204376522782),(683,8707908163813708087502),(686,4685720713594600153096),(687,153933574225937),(688,140204713017525),(692,1261024940040306696),(697,15436906723),(699,123153624596567),(702,8412679167448890220630),(705,1261037034668171272),(706,1117016417478754424),(715,402911604467305548626650698080924291088388),(716,139103053660256),(717,1693419988130258985),(720,131956026753228),(721,1071984270166769830),(723,1148554810352246968),(726,1044961019980849285),(729,1135039061854789718),(736,8855464099249048592480),(756,136905708339252),(758,8412724221587978780758),(760,1261055726500159496),(761,1261024939570503688),(762,11437512780695877238815),(763,10920981455571303825425),(764,139103321915549),(765,13208440776058034995287),(766,1842020080779714564),(767,262463237744594295481530769412),(768,287234733948715503539704086596),(772,9408979023553030185167),(773,9298194966416557285481),(776,1035927977974374454),(787,1135039063399366860),(788,74357719601440902302318798),(789,1135039063399170220),(790,1135037413527748780),(793,1540298698364862486),(794,140202765713438),(795,2213847999418753777672),(796,8302034753246812422172),(797,13503521126143398363182),(808,77078245480486929828659406),(814,1135039055815188585),(816,1080950780108546078),(822,140202765713462),(833,1387177408264028189),(834,1135043454063018081),(842,126035018231867610875183154),(850,124809335308436),(860,9335137994714465665188),(877,1693419988264067113),(881,1031425481885761669),(884,66497856833787026402918545),(885,1121532109519233172),(890,126035128804232467466305562),(923,11363757365882650009629),(924,1121528810648633501),(926,3481897),(927,92367298945064),(928,1787965337157812228),(930,1022563257273840241868556894227),(931,1139547059999326328),(932,10920927384338698674184),(933,1842008532686258180),(934,2150158270771006118234128973406212),(936,9261373541367915528231),(938,3547445),(939,126033542186047456325828627),(940,15237542059880044871702),(942,130307430326404),(943,1396185707164639263),(945,139104395829436),(948,4169211885028894883862),(949,11474338740137988890665),(950,15827698258648691277843),(951,33853833920188962826453008),(953,139104395952301),(955,1144034165945630846),(956,139100503318692),(957,247718872374042632),(960,136347764326487),(962,3514649),(963,3547417),(966,3416349),(967,16980336797),(971,3514655),(974,16174760113),(975,4169148829135949430801),(976,123709420404822),(977,16980476061),(978,36574359943371619106529302),(983,3547433),(984,14794766178158820032578),(985,14942340130748496445506),(986,1783483730447679532),(987,14905446623357811671084),(988,846777896827854993),(990,1148550411634647209),(993,1080963974516449334),(999,139104395952302),(1001,1059801499683804273550593548310),(1004,3547447),(1005,1135039059707306038),(1006,5111617878051666037553989532966953),(1007,1693419987324559413),(1009,3252549),(1010,32704555895081730669069113375939151433695290867716),(1012,77078356133924276226678990),(1013,140204712763580),(1017,3481929),(1018,13245271208860653330440),(1021,8892393607403165769904),(1022,14610298737421724516418),(1023,1139543209225224351),(1024,2941209),(1025,80273342496875),(1026,981897982156128310),(1027,7932928714644005372054),(1028,1026900988382969956),(1029,631425591254541697852643811367),(1032,3514711),(1034,1134987379439861884),(1035,1143994578694602878),(1036,138554371768461),(1037,66498484090639526938181777),(1038,963850593599782998),(1039,140204713058509),(1041,1261030437732663313),(1042,819735405523927094),(1046,3514721),(1047,1035908187637710950),(1050,3416421),(1051,72240992360230262313984140),(1056,3481959),(1059,1144031960680374358),(1060,1008886589873487968),(1062,140204712886453),(1063,1540282755446259743),(1068,657604719426961424),(1069,36574359997418663059963926),(1072,101167217762449),(1073,1116962534630105175),(1075,9408884439714182652111),(1079,968382234062151812),(1084,8892393615649570152624),(1086,3416445),(1087,1117012568181407864),(1089,1477247203600285737),(1090,8301971678658546483336),(1091,3137847),(1094,1148550411634647175),(1097,1035927981531652233),(1101,1117020816129425449),(1105,8377266591295115421459993787416598),(1107,1540300898462031959),(1113,1139543212379906212),(1117,16980590749),(1123,1012738319093439253098075930628),(1132,711649014467035166),(1135,1144046255204147305),(1144,124825649627337670324174870),(1145,9335178533160573698252),(1146,188572083085365),(1148,76473745654667421699965096),(1149,11400551763843150684201),(1150,13134545706772720951337),(1152,1823994134915096582),(1153,1121496924677324948),(1158,36574359943351278141587476),(1170,3837283093786831011848),(1174,9335137998563561824445),(1189,138546787041310),(1197,9408924974859943280809),(1200,1085497268139319472),(1201,1026920778719633462),(1202,88521222914078),(1203,138553766912117),(1207,1116972980930379896),(1211,1135032458745421929),(1230,13134604253569889935365),(1231,262474118076966323544475885574),(1237,140204644991030),(1243,1499308),(1245,1265575822560378935),(1247,1148550411634647238),(1256,1540287703718486098),(1257,29319919505386771503816733),(1259,2089132),(1260,3468379737510031573000),(1261,436896997308620808),(1262,108313439240333),(1263,1540284404713701407),(1264,3383639),(1265,2810185),(1267,31133308234813112372609032),(1268,3383607),(1271,4353679328514165358612),(1272,93700901641088209661534239),(1274,140203706269907),(1275,544759509646406076895413289100),(1278,35666780058375667755171857),(1279,1540282755446104086),(1280,1396180759362314262),(1282,140204713017564),(1284,262470492037476332793191841836),(1286,139104798736604),(1287,1134995625105686558),(1288,1409183),(1290,140204712886460),(1291,1116981226327769118),(1292,1139548160853319900),(1294,3800484194429417340950),(1295,1540295949854367775),(1297,8456159262),(1298,1139543209225412768),(1300,16980091063),(1301,5131994354776955975576180448460808),(1302,11363739315200122454036),(1303,1139543212245614780),(1304,139104060145843),(1306,103366442524819),(1308,139104999932085),(1309,846777897297641617),(1312,139104395452573),(1313,139654620700759),(1314,1139531664621764768),(1316,3416373),(1318,10367592619970448998420),(1319,140204444549304),(1322,3383655),(1328,9076816018191838306482),(1330,1148557009711120606),(1331,9076843046387410083975),(1332,1121496924677243028),(1334,139100905971886),(1335,11363716799950899028004),(1336,1693423287000694837),(1338,1396180759362314278),(1339,2695479),(1341,9334881263145949929620),(1342,139654621692001),(1348,3468379737511575330854),(1349,3514697),(1351,101166882218141),(1352,76171219038349435975631020),(1354,1261061224729329681),(1355,846777897297813668),(1362,762647537650246963435265237012),(1365,828761849185280148),(1366,31435023104301719649157128),(1368,1121499673590669476),(1371,1396185707164516383),(1372,1148550408480137376),(1373,100066162040855),(1378,11437512780696078565398),(1379,99140034721629315506159624),(1380,1044961022799282309),(1382,10920927384338228887560),(1383,62870636653085369849487502),(1384,544992735355396149),(1386,1333121018595975206),(1388,1126035161940942995),(1389,140204644991006),(1390,9076870067985173766183),(1394,138555176222816),(1399,846777897163456533),(1401,1085498367650930864),(1403,1333127615330197542),(1404,1540300898461999135),(1406,1148521271421829265),(1408,1544752265850683400),(1409,12101573076290661130248),(1411,1117024657507065976),(1415,66497856833787026402869393),(1416,9150553435095270719608),(1419,12685000861),(1420,11363433064927097757716),(1422,1013411083040702621),(1424,1612345298226176038),(1427,31435281412782840919547912),(1429,1148550411634647206),(1430,950360688592978068),(1431,1085468677548277917),(1432,940872213290279999756806357052),(1437,103366442344593),(1441,299612925046751744395705753631),(1444,819750800968704151),(1446,1139548160853319868),(1448,1080981565830127687),(1452,1022420481855627428),(1454,1022418282630906004),(1458,1144050653183541361),(1459,4464580488031270854685),(1460,11363649242107862130708),(1461,1144014369299832886),(1462,819749698571018294),(1464,1085468677414166688),(1466,8855256897381701705751),(1468,188023401275411),(1470,66497856797758229383905413),(1474,136905372393641),(1479,9297978755151536250903),(1480,1130533264211607716),(1481,9335115476717939490980),(1482,139654890127481),(1483,69519949954306081099792425),(1485,767579650548917667905291952149),(1488,1144050653183541345),(1489,12101573076292473487368),(1493,1396214298694836255),(1495,1787965339640979460),(1497,1085497268072390820),(1498,1121531563320582328),(1499,1062977070912282820),(1501,1116994974048518160),(1502,819743646491574288),(1508,136347495350302),(1509,1117018059497611305),(1510,1540287703718486038),(1513,17114833053),(1514,103366375415972),(1516,207263780880439),(1522,56826890406610085869815128988211232772),(1523,9408979024650863870072),(1524,9150589481488032718968),(1525,136354877857879),(1526,169876023050248),(1527,53199119357155448965939336),(1528,1139547610493452469),(1530,272378244514564324466885181462),(1531,3984960646211910934569),(1532,153934379614230),(1534,1396180759362289695),(1535,9335174030110769250488),(1536,1261055728110870548),(1537,68916889231285583149793437),(1539,9150553421901131186296),(1540,1135043453593198689),(1543,1477242807164370961),(1544,1396172513025105961),(1546,1477242807164387345),(1548,9335183037310225391812),(1552,3088695),(1553,9224480049372071608498),(1554,1261037034802487318),(1557,103366375415956),(1558,140204713058485),(1562,1148556451766525975),(1563,1148555360108077278),(1564,1121531563320213673),(1565,1085498367919390895),(1568,1148557009375502524),(1569,139104060407965),(1576,108203214755541699263193167),(1577,36574359997418663060062239),(1579,17114833125),(1581,631425591254555267487008948396),(1585,1121499673456427156),(1586,1396180759362314271),(1587,1950106471098654751),(1588,1544782504635310111),(1590,1013431976714698909),(1591,292182261057477734345484746774),(1592,9335137996365948010660),(1599,11363739317949035880468),(1600,1013431975908999325),(1601,8302025724603659403412),(1602,9408852908468268695711),(1604,1135039063399170237),(1609,71939646596776409890603142),(1610,9408924972660920205478),(1613,76473745681695617137934504),(1614,138554572218465),(1616,93091567993669817861308421),(1618,131956831363177),(1619,1693419988264484917),(1620,36574286156393677282795542),(1621,227055460081719),(1622,1135026966690889852),(1625,139650191532151),(1626,36574359997418661516328980),(1628,1135043461646319713),(1630,89767096033440752204529702),(1631,463924093771915295),(1632,131956697145449),(1634,138003474841748),(1635,139654889152609),(1637,117659958976631),(1638,136353804632183),(1639,1144037459044016224),(1640,1117024657372807265),(1643,9076798001593970114583),(1646,292184982837838967874278178838),(1647,1035947774888738918),(1652,8412679160296561352741),(1655,136905774579814),(1656,1008926177124515936),(1659,8560118009301034123397),(1660,139653412757623),(1665,170430141227061),(1666,1540300897388216351),(1668,1085468677414060191),(1669,11437512807084491972649),(1673,1085491217603944605),(1674,1148557005549805728),(1675,88517128732700),(1677,117661570228361),(1681,2150190453584401461496005454520324),(1682,1112492474403037348),(1683,1333122667527872548),(1684,1387199398966370324),(1685,17114833085),(1686,107598678076772488547999780),(1689,1261055727976570909),(1695,1139548159443640494),(1696,107603142224867673034735652),(1697,8264956577926615924790),(1699,1139534413132275871),(1700,16980091039),(1703,227054990057525),(1707,3657466509564609364549745593785629328673931268),(1710,74357830281905344559308966),(1711,9150598490336890331256),(1713,9150598493085333971064),(1717,9150337241971252297848),(1720,12483657775),(1722,1013411083040628895),(1725,188574096351254),(1726,9408956494009484279928),(1729,1148554810351878313),(1732,1112516666678870180),(1734,238050106335285),(1736,1116971880478416927),(1738,126456051982423),(1740,136905708314793),(1743,136351723798648),(1745,139104396091575),(1754,140204712886429),(1760,139104396091551),(1766,1117024664285020265),(1768,8412724196295184293984),(1771,1116979577060253719),(1776,131956831232041),(1777,8892407130847169839230),(1784,1261055727171272711),(1785,154487692648503),(1786,1004404982089474194),(1793,9371981942711529709673),(1794,126459139006569),(1796,139103456428220),(1797,139653077254264),(1803,1008906928287653917),(1804,136901412257846),(1805,17114833116),(1808,1130524462682316933),(1809,154487222624309),(1812,8892344075504718160017),(1813,125908712800453),(1814,8117450179332826775684),(1815,51682885238791),(1821,11437512780696078639145),(1825,1139511872607019168),(1828,17114833137),(1829,10367615137968720093204),(1831,207264250781751),(1832,36574359943369972121002037),(1834,140199007273000),(1840,139104395649181),(1843,16643792983),(1844,1144008871808245811),(1849,136349106503689),(1850,139650191958174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24541e98bd91ca9 0x1ab40e486e7000a 0x131448786bf0e7e 0x6c488803b123a) (w 0x160bd891b1242 0x6e36081010285 0x24a012caef00b9 0x6bc13a84c106e6)) (q (w 0x13c1f24065881e 0x1540438acf0162 0x2c6391800480ab 0x247c01b84c5121d) (w 0x2c6265891d0162 0x2c4488872b0009 0x2c63238c3a800b 0x16002803b1239))) (q (q (w 0xd9a01dc2e900b9 0x7ac02e40f381e6 0x5ee0ef805c82e7 0x1720e4c2f305e1) (w 0xc3c02e41df8616 0x8e6186805c83d7 0x17211dc36100b9 0xc4402e427586da)) (q (w 0xb26189805c852f 0x172077c0ef00b9 0xc1402e40ed81da 0x3d607a805c85bb) (w 0x172174c33700b9 0xcb402e41e583ca 0xb96172805c85e3 0x172173c2e700b9)))) (q (q (q (w 0x7b402e41e783ce 0x7c60f8805c83db 0x7ca17bc2f3067d 0xbcc0fd41f385e6) (w 0xc16184805c83f7 0x172184c37b00b9 0x2ac402e430b952e 0xc3e534805c861b)) (q (w 0x172069c2f301a5 0x2aac02e431196e2 0xcb6536805c8627 0x17219bcb5900b9) (w 0x2e6c02e433996ba 0xcfe202805c8677 0x1721a0c77900b9 0x300c02e434797aa))) (q (q (w 0xd9e615805c86c3 0x1721b6c84d00b9 0x218402e436f985a 0xdfe55c805c86f7) (w 0x1721cbcc6300b9 0x28e402e43db9906 0xf9617988f887c7 0x172202c6eb00b9)) (q (w 0x349402e41c7838e 0x11166a1805c8823 0x326a225cbf100b9 0xbcc066444f85e6) (w 0x114e256805c819b 0x17222aca7b00b9 0x16b402e4417882e 0x11ae684805c88c7))))) (q (q (q (q (w 0x172252cd3f00b9 0x28d402e44ad9206 0x136e29d805c89a3 0x17206ac0d500b9) (w 0x14ac02e42eb85d6 0x141e371805c89ef 0x172285c80700b9 0xbcc280450f965a)) (q (w 0x7e60fc805c8a03 0x17204ac09500b9 0x3fc02e426584ca 0x91e123805c81ff) (w 0x172289c56100b9 0xdc402e427784ee 0xbbe177805c86e3 0x172180c30100b9))) (q (q (w 0x17b402e451b8afa 0x3f617980fc8a3f 0x172089c11300b9 0x1844c2405d81e6) (w 0xbce0e5829681e7 0x160a0cac19509cd 0x12ac0be452580de 0x14ee39989788a57)) (q (w 0xb6c18f8e3b0bfd 0x4bc0aa87568aab 0xf5c1598baf0e82 0x1654347807315ee) (w 0x1ae44c185b90c62 0x25544bf81cb03a2 0xc8410286cb05b6 0x244be833d121e)))) (q (q (q (w 0x1cf43e8807f06aa 0x1f5c3c287d51082 0x25ec004897d054e 0x1fc19082db16d2) (w 0x1f5439e833d121e 0x55662b8988825f 0x16e43188cbd0465 0x178419781f28467)) (q (w 0x19ec11989830d72 0x440e8806905f6 0x244be82050d96 0x2da44bd81550e2e) (w 0x243c03f832105b6 0x30645a64069867a 0x4bc2aa42338bc2 0x1b2c4aa897f06aa))) (q (q (w 0x2c64004897d040a 0xb6c5b4897b02aa 0xcf4487807f0642 0x1cb44bc406980d2) (w 0x55411989830996 0x2da44bd839d094e 0xc8403f82db068a 0x162a097c33d121e)) (q (w 0x19ec17d81cb0dda 0xb6c3ea88410b2a 0x16e470482050d96 0x25ec11989830c62) (w 0x1fc38a860317ee 0x25f4190833d121e 0xddc50a89890012 0x8cc06b814e8467)))))) (q (q (q (q (q (w 0x1b2c03f851914ea 0xcf44878321040a 0x2e8a119c00912fa 0x1cc4c18a7514ee) (w 0x25ec4bc83e5007e 0x14643018bf70996 0x1b2c03f83450f46 0xcf44878321040a)) (q (w 0xfe1de800912fa 0x132c0398ba312f1 0x25f41f289830b72 0x1fcc1de890f0012) (w 0x1fc28c82b38faa 0x4bc15943d7867a 0xfc01e897b07ae 0x243c190807f05b6))) (q (q (w 0x244be83bd067a 0x1fc53a87d11492 0x243c19082050d96 0xf6004897d067a) (w 0xcf448780710641 0xfe4c4800912fa 0xfc3b5815512f5 0xcf4487832100fe)) (q (w 0x1a201fc00912fa 0x165433d82f906a6 0x2a944c185b90c62 0x8cc45e8345025e) (w 0x1dac524884112f6 0x1fc16d87d10faa 0x243c19082050d96 0xf4004897d067a)))) (q (q (q (w 0x1b2c03f8a75007e 0xcf44878321040a 0x29d201ec00912fa 0x1a63e2803f93d2) (w 0xc8410286cb00fe 0x244be833d121e 0x11b40ce867680e3 0x163a097c9830bc2)) (q (w 0x4bc1fb83bd033a 0x72c60887d50fe6 0x1cc004897d0b7e 0x1fc251833d121e) (w 0xabc4c185e10642 0x27a452a87e4825f 0xa9c17d87a701c6 0x25544bf812f03ba))) (q (q (w 0xb6c03881cd0d6a 0x16fc03f803d130e 0x244be833d121e 0x1e9a07dc32101f6) (w 0x3ec11a812f807e 0x16fc03f82050d96 0x243c039800912fa 0x1e9a07dc321067a)) (q (w 0x33a456a81dd0086 0x73435a820512f6 0xb32021c90f05b6 0x4dc0d088db0722) (w 0x260c2f084cb12f2 0xc7c3eb878500e6 0x3ec10286cb05b6 0xf44c380710086))))) (q (q (q (q (w 0x1fc004897d0642 0xc7a021c33d121e 0x132c29d4047808e 0x10c01e898700e3) (w 0x3ee0718ca0807b 0xd4c1bb834505f1 0x128c5478344833b 0x2bdc09b8139055e)) (q (w 0x1f543eb873d0f0a 0x1e7c44f423380e6 0x236c0d781b3068a 0x1b2c01e82330bea) (w 0x244be820505b6 0x67427e42338332 0x1654157867b0752 0x1f5439e884115ee))) (q (q (w 0xb6c365863114ea 0x244be85b9040a 0x6120cec03d0466 0x236a0c2c3a9071e) (w 0x1e9c4f485f50722 0xb6c0c282af15ee 0x61462b8986830b 0xf4119819d1312)) (q (w 0x244be82050d96 0x135a0c2c22719d2 0x8ce4c3819d8e4e 0x169c5da8989089e) (w 0xf467481851306 0x4bc1534185844e 0x244be82050d96 0x1a5c6cc412f830a)))) (q (q (q (w 0x261c1a285011176 0x5563968154830b 0x1b2c1028069025d 0x29d2034c00912fa) (w 0x27a4004897d0d96 0x82c44f42358f8a 0x1e140fe85250496 0xf416987cb046a)) (q (w 0x82e034890f0bce 0x18dc0fd83531699 0x33dc02f81cb065e 0x1df20fdc2510496) (w 0x6cc44f8525007e 0x69c0fd81fd1c86 0x1a0c4c38d4712f2 0x244be86cb0416))) (q (q (w 0xb4c367869705b6 0x1a448785e7007a 0x27ba01fc345117a 0xfc46d84a30336) (w 0x25f436588bd068a 0x22ec119403f8012 0xbf434b8983007e 0xfe26b82fd0e5a)) (q (w 0x1aaa0fdc0e107bd 0x162a105c6ff05ce 0x1b6421242338672 0x1384218887e846b) (w 0xace5b58950855f 0x1b6437e854b0e41 0x4442948a1c859b 0xc8634e81ea85fb))))))) (q (q (q (q (q (q (w 0x2fba197c0d703d5 0xf5e13188ab1776 0x98c1b980c902f9 0xf9652681328193) (w 0x360a13fc27f0ce1 0x23ec0974425807a 0x132c1c589410a3e 0x25f44bd8425121e)) (q (w 0x2614004803d0b4e 0x3ca212c98300c2 0x1a64a0890f00d2 0xf45da84cb0a3d) (w 0x6dc235444f9306 0x1a422780f288d7 0x113e01b898481e7 0x129e6638ccf132d))) (q (q (w 0x135e55d84a31281 0xdae24e849b06d5 0x27321a5c1090695 0x275c4e644e190c6) (w 0xd74070834a89fb 0x1ad41ef434b834e 0x147e30b89b68a03 0x265429dc7330f01)) (q (w 0x8fc6f883688aab 0x158658389ca847f 0x206a0b9c173052d 0x131422745178a2e) (w 0x158e26280970996 0x12ea2becbcd1309 0x120c011457f8212 0x4044f74023814e)))) (q (q (q (w 0x160e36380a78342 0x1403b807512dd 0x11f43f180188b2b 0x12a438840198ffa) (w 0x101634b84050b3b 0x1a5c4db8c3901e5 0x1dcc32b80430e22 0x33a403986368b5b)) (q (w 0xfc4a045c3800a 0x69c2e18b851872 0x31c1bb8345117a 0x10c5ff85ad06a6) (w 0x16b626589790cae 0x12a401f80c7072d 0x2e1461c89410d3a 0xfe2d686570086))) (q (q (w 0x1c2c1a280fd0b85 0x10c2128353018e 0x69c01f85ad0cae 0x10e2658979117a) (w 0xd640728d2315a9 0x292441a873d0322 0x1dfc3c1897b0b86 0xd1403481390966)) (q (w 0x16fc039895512fe 0x22f4004897d000a 0x101419f80f280d3 0x69c02180690952) (w 0x132c4bc8657117a 0x16b428c803f0b5a 0x146450a8846807f 0x260c1bb85f912f2))))) (q (q (q (q (w 0xfea021c03d007e 0xd1409787cb0f0a 0x1a40aa851a80d3 0x69c01f8983000a) (w 0x158c02188bd12f2 0x260c1c588468087 0x25042b18979007e 0x128c4f740438086)) (q (w 0xe2c4a083910d96 0x34540cc800912fa 0xfc021803d030a 0x12a422a403d8e06) (w 0xf4009838f094a 0x25e201ec0430dee 0xfc4c1872d0ac6 0xdc201ec03d1312))) (q (q (w 0x94c002403f86de 0x1406a88088087 0x16ec2e985c7105e 0xb22034c4270b56) (w 0x31c11c40d5803e 0x31c0c1836c81cb 0x3f60f3800481e7 0x7aa097c2c30751)) (q (w 0x11dc08741558076 0x16ac5db89ae821f 0x60e1178237040a 0x19ca0c2c27513ad) (w 0x141400541e78c2e 0x115c33a422f8a2a 0x26fc31f842f04e2 0x2bcc67842378baa)))) (q (q (q (w 0x19ca129c2550baa 0x33c431287730862 0xb34138847513ae 0x1a7c61b433f8c7e) (w 0x33c41a2c54f10ce 0x256c25f85dd0866 0xe5e31f82cd04e2 0x1a7c2618b490b51)) (q (w 0x30dc4fa838f0716 0x1b5c31f854f07ba 0x122400d88a087f7 0x18744a188dd0ce6) (w 0x1ab44eb838b0722 0x94c6e8833f132e 0x33c4004899504e2 0x18fc166839707f6))) (q (q (w 0x30dc3a8831884a7 0x2f6428e87d9079a 0x171c3738ca910ea 0x1ab435f86d70c7e) (w 0x244ca8351132e 0x25e41c888dd0222 0x4461c5894304a6 0x4444c587bd02ad)) (q (w 0x33c2088c38f0716 0xa3a0abc5510a9a 0x17344d74253859e 0x143402e433f8b6e) (w 0xc5c0be405d810e 0x31946108ca6872f 0x1016659895307f7 0x2daa217c48b0ce9)))))) (q (q (q (q (q (w 0x258c08e8611046e 0x253222ac45f12a2 0x32c6fa8e290e5e 0xdcc043817902fa) (w 0x22e444c8bbd0a1a 0x5fc0818b670286 0x25045b682630d62 0x332c22a845f12a2)) (q (w 0x3212065c4cb129e 0xdc40e4179836e 0x53e28c814e84c7 0x117e40a8e49084d) (w 0x20542b1872b1091 0x98a22fc45f102e 0x106422f887f098e 0x98e40a840d0826))) (q (q (w 0x1036002833d1871 0xf2028c0510329 0x1cac4314195806e 0x117e39a853a8833) (w 0x55a157c459055d 0x1b0450041578a86 0x52636c81488947 0x77221dc48b0875)) (q (w 0x102c1cd41dd8d6a 0x129636b86088737 0x2b1208bc489022d 0x172c14944bf8d82) (w 0xa8622c82a08527 0x62a05fc6cb017d 0x1b04629418b8b5e 0x3c6078817c8a37)))) (q (q (q (w 0x1229dc5e70009 0xb2c00242c7858e 0x7860f080048597 0x120bdc17b0009) (w 0xb4400242bd857a 0xb4e169800485a3 0x122a1c5e50009 0x1764002454d8bc6)) (q (w 0x170e2ee80048b5b 0x1219ac3350009 0xcc4002433d867a 0xba617480048663) (w 0x1216ac2d50009 0x1dc00242bf857e 0x1d603a800480ef 0x120f2c1e50009))) (q (q (w 0x84c00242f185e2 0x85610a80048427 0x1210dc21b0009 0x78c00242198432) (w 0x7a60f4800483c7 0x12121c2430009 0x4c0024217842e 0x92e12580048027)) (q (w 0x12124c2490009 0x934002425184a2 0x88e1138222800b 0x7ca0fbc22703ed) (w 0x89c2f741f3844e 0x175e11385ea849b 0xbda03dc22700f5 0x1c9c40b4227844e))))) (q (q (q (q (w 0x1766398826285ef 0x176e2ec84c51091 0x162a21bc9bf086d 0x131c4b745dd81fa) (w 0x1c8c13145db8bb6 0x178e16982508bbf 0x2a22f2c2190b49 0x191c0df80b70722)) (q (w 0x19dc33a88171032 0x104c13187030e46 0x2122054c4270916 0xa8c11144138bb2) (w 0xa8e2a685dc8447 0x167a2ecc6df0bc9 0xeec213863f076e 0x179621385c3102e))) (q (q (w 0x98c3918391102d 0x20222f3c4cb12de 0x16ec2e3882f046e 0x98c3918ca7102e) (w 0x176c40e86bf084e 0x19cc2a6862c8bd7 0x2ec0d680870cea 0x45c169848b0876)) (q (w 0x67c02f807310b2 0x4cc09a800f0332 0x17ac43a87871a66 0x109c2f388d90206) (w 0x176c40e82630e06 0x38b22f3c4cb12de 0x179e2f380d7076a 0x1d5439b838b1049)))) (q (q (q (w 0x1c8c40b85eb10ea 0x25bc2f3850d001e 0x104c007c2630996 0x179e39382628827) (w 0x10322f5c1071445 0x179c40b86cf09e2 0x104c4b78009105e 0x21242ed881d084e)) (q (w 0x1b5c2f2400f801e 0x2a44143824a8827 0x179631781fd0ce2 0x14ec0098a4f05ed) (w 0x41c0078263084e 0x212217bc009105e 0x205a17bc2f70996 0x98c39385e78716))) (q (q (w 0xbdc41284cb1092 0x131c40e42f792de 0x177c17bc96f05ee 0x177c20988168bbf) (w 0x174c2d7882f0827 0x42420d45af85ee 0x231c42f45df87a6 0x295413c818b0926)) (q (w 0x17b64f08b7907a6 0x17f409a855f01cd 0x11f43d884090eea 0x11242f6872b114e) (w 0x65c2ef838307ea 0xeac1e98b7906be 0x1e1c00781251006 0x2784435883510ea)))))))) (q (q (q (q (q (q (q (w 0x15bc4398a8b14aa 0x1b9c4348413105e 0x1afc13186ad0b5e 0x39e17b85db103a) (w 0x2094092c7230bcd 0x19ca1d5c2f704c6 0x2ec31f84139032 0x1b94381807b1136)) (q (w 0x109c2458723102e 0x98c3988849037e 0x1cc442480a905ee 0x205c1dc820b0f3a) (w 0x109c00783bb0e46 0xbdc131880901ce 0x208c1c888d880f7 0x21d43c3807b10b2))) (q (q (w 0x1afc35685af0dce 0xeac084880901ce 0x1c8c40b85db103a 0xc6203dc2f704c6) (w 0x1ec36b882f040a 0x21d43ec8723102e 0x98c35685af0dce 0x202407382f70d7e)) (q (w 0x176c40e83ab0212 0xbdc092826280f7 0x20bc1db84368153 0xa8c0548825020e) (w 0xbdc2ed881d00f6 0x109c1da83bb001e 0xb5c456407b84c6 0x11fc320855f0cea)))) (q (q (q (w 0x13fc2868cad119a 0x35ec68240a98a12 0x9ea073c67d0212 0x49608489c70b9e) (w 0x190416b841302d5 0x157c65685d5115a 0x233428484ff0152 0x2a60cc8c810ad6)) (q (w 0x5340328e210981 0x157c09a88cd01ae 0x32b445684ff00de 0x11fc242848b06d6) (w 0x26c447489970152 0xba404a40a98332 0x42413d8136829b 0x14e413d80a884c7))) (q (q (w 0x42457289cb0a3a 0x1e143e943ab930e 0x32b21dac6bf0efa 0x2a42a3853f0736) (w 0x39c253872b11d2 0x1c5c35f86e712ce 0x1ca44e381071362 0x261c1da8e4f130e)) (q (w 0x53435f8e508153 0xbea054c9870152 0x5e0718135002e 0x39e16581e30009) (w 0xb4c4db81e30495 0x46c2ed43b58662 0x2eca08dc0270486 0x174c1da42438c2e))))) (q (q (q (q (w 0x178a1dac65d12ee 0xafc13643b78662 0xf4c42742bf8596 0xf1c2c743bb930a) (w 0x176408e44378c2a 0x14744278193079a 0x1b5c0bc8c6d0cc2 0x278465285d30b56)) (q (w 0x185416986768327 0x174c2d58449890a 0x239469983ae8a8f 0x1c8c46f81790326) (w 0x64e3e287cb0f0a 0x16be51689b70239 0x29bc0a883890239 0x12bc1a98363093a))) (q (q (w 0x16bc06b817502fa 0x64c05e88c9037a 0x1ab40e186230396 0x161c2c583950bba) (w 0x26b401b8571138e 0x17342e985471306 0xf1c262840f0b76 0x2c5a08ec5ab0a12)) (q (w 0x6f40be86290556 0x38425788cb0d36 0x1424262840b01ae 0x3f42c3861f0386) (w 0x16ac1e385710b16 0x103c1cd89c50ba2 0x2ea0a8c4cb023a 0x66402f8e7305a2)))) (q (q (q (w 0x1f2c3c28133026a 0x5d616d810905f6 0x26144db894f02a2 0x188c0e18395098a) (w 0x162c07e86b50396 0x103c1cd89c50ba2 0x15c42c3861f1396 0x47426583c70b56)) (q (w 0x16fc22489c482a3 0x4740a889af067e 0x19da08ec4cb0b56 0x13f20a8c2d30a9a) (w 0xcc44a741938bf6 0xd4c16d816d0752 0x2f417a82fb1196 0x21143aa86b501ae))) (q (q (w 0x261438689cb0326 0x2c0a0b6c56d0d3e 0x1fd21b1c8ab1ce6 0xb440c988ab1ce6) (w 0x11262b683d3058e 0x39cc1ae81a50c6d 0x23c04588cb1156 0x35c4e5844902da)) (q (w 0x47434f86a50e1a 0x14241e384c5130a 0x10fc21a8151138a 0x67c492416d8996) (w 0x239c4558e7308f6 0x275c2ac44499422 0x40c22481bf0ad6 0x16340f18a1111ce)))))) (q (q (q (q (q (w 0x474207840b02da 0x13144c289af07a6 0x5444e28509078e 0x5b6265843f086a) (w 0x2ab408481031791 0x22ac73981a508f6 0x35c047808b1196 0x239c0bc89cc8893)) (q (w 0x14741dd85478e4a 0x20441b181bf0ad6 0x2e4c42189cb1516 0x15b435284490326) (w 0x27140b681cb0b1a 0x47421f843502a2 0x13144c289af07a6 0x5b62658509078e))) (q (q (w 0x139c0c9c17916c9 0x185430f89c51396 0x2ec05b844100ea 0x102c0df82d1090e) (w 0x10fe2658509078e 0xbfc4f08af909f9 0x2732273c9af0893 0x1a642b686510bf6)) (q (w 0x11042c68b910ace 0x2954273862303c6 0x102c32b83630fda 0x542273c9af07a6) (w 0x22120a8c4850c2a 0x24417b80a100ea 0x57c00f80ed057a 0xcdc19c81130a0e)))) (q (q (q (w 0x3f4174858d0d4e 0xf1c284844102da 0x357c21a84e68123 0x261408e840f0122) (w 0x271428483c7098a 0x1fb2048c4cb02a2 0x26bc1e983630892 0x187c0e18623087e)) (q (w 0x4740a889c50122 0x24626584c5130a 0x253a04fc14b013d 0x26bc08380a1936e) (w 0x188c26584c5130a 0x72c2fb41138122 0x9343fb858f0f5e 0x52e455865706c6))) (q (q (w 0x15b429288010b25 0x232c2c683470c5e 0x23c14282890ce6 0x121422089b7059e) (w 0x474455814b138a 0x41c4a783d317d6 0x13144c289af0122 0x44c2658509078e)) (q (w 0x110404589b6811f 0x253c089808f090e 0x13144c28091020e 0x132c4d78509078e) (w 0x15246eb89d8811f 0xa942d440918a3a 0x2dc34d8d1b055a 0x57c1d384af0176))))) (q (q (q (q (w 0x12405b411385ba 0x1c9427e40498176 0xf1c27b85631396 0x23c1cd89c50ae2) (w 0x4da0a5c4cb081e 0x1cc4c281091c46 0x5b61c5894e82a3 0x132c262814b02a2)) (q (w 0x103c1cd89c516ca 0x13144c280371396 0xad20a5c4cb011e 0x5f404f83531ce6) (w 0x12741dc81bd13ee 0x35c07084af1196 0x26dc35a894f02ea 0x188c0e581e91396))) (q (q (w 0x17742c5861f0386 0x52c2d68557072a 0xf1c26289850816 0x103c1cd84cb0a12) (w 0x2c9a04fc08f0ae2 0x16943f383cd078a 0xee4019821b0e96 0x12bc34d8491093a)) (q (w 0x35c09680e301b6 0x1ad44b6898502ea 0x72c0f489cb0142 0x162c30f81c30c46) (w 0x16b42ab83950bba 0xf1c2ba841f0816 0x38e2b8840f0736 0x2d92096c19b0a8d)))) (q (q (q (w 0x103c1cd89c50716 0x13144c280371396 0x1e9a0a5c4cb011e 0xae40e581831a9e) (w 0x357c21988ab0b1a 0x7ca0a8c073081e 0x163422082850056 0x12740c989f68057)) (q (w 0x70c4e589c5095e 0x60e7118c0082eb 0x544015817501ae 0xb6c084837d1196) (w 0xdc4e5814b129e 0xe6c4e28571130a 0x38c0398199081e 0x131408e808f013e))) (q (q (w 0xae2658509078e 0xc5c071c12d1195 0x232c0d288aa823b 0x143c14b801f0226) (w 0x44e0cc84af0d52 0x66c45580b311cd 0x5f2059c199034a 0x299c05988cb003e)) (q (w 0x12740f8858100f6 0x47425781130d36 0x102c30f81c31396 0x664207839b138a) (w 0x23c0158571013e 0x14241e384c50996 0x22ac0cf85468167 0x103c1cd89c50112))))))) (q (q (q (q (q (q (w 0x110404784cb013e 0x38c1e385090166 0x27c207839b138a 0x23e04785090996) (w 0x694465801f072d 0x23c6af84351156 0x66401585631396 0xae284840f013e)) (q (w 0xc5c06a408f8996 0x2ce0f08248813f 0x35639781111325 0x1c52071c19515c9) (w 0x7a456441138862 0x19ca08ec5ad0ae2 0x84c124412d8c3a 0x8642e182508297))) (q (q (w 0x12e422684b682a3 0x64e29d8a4e82eb 0x18a0f4cbed05e9 0x75c2bd406396f2) (w 0x44a0ebc6b50c1a 0x33c430c866f04fe 0x1bdc61b863f0a96 0x315c2e04113894a)) (q (w 0x3544cb83510226 0x4a438740d58b56 0x33c437c86690c86 0x184c12a83950ce2) (w 0x15c42538351087a 0xb4c4c6898b01aa 0x16ac2e985bb0b8e 0x263406a89988227)))) (q (q (q (w 0x44c4c985b50e52 0x21d43ec8c6481ab 0xe441fd88dc8227 0x7ce1c589430d82) (w 0x12940f9859907c5 0x1ca44cc86f701aa 0x264c397899706a2 0x1f645d581de83e7)) (q (w 0x1b9c158887505d2 0xa1c31786af0202 0x275c532898b1286 0x33c42a78c570716) (w 0x1b6428980f3018e 0x1af41a8839111ba 0x30945e988be81e7 0x1e1c1c589430202))) (q (q (w 0x1af40798ca710ea 0x23740f9898d0292 0x265c4cc83510722 0x3544c9872f0e52) (w 0x1abc08986e681e7 0x2d344c5836f0d82 0x1bdc1c888dd1a56 0x3f2089c0f301aa)) (q (w 0x66c229813700e6 0x2d3445f869f0d46 0x262c1188613145e 0xc042ab41498d5e) (w 0x22cc2b885d504aa 0xc20f9c6dd0c26 0xa5c17481cb0456 0x62408a80d701ca))))) (q (q (q (q (w 0x31c11888bf0336 0x1f6418e82d90f5e 0x40436086e710ea 0x1b9c43a87d9156e) (w 0x1b04080827b0292 0x115c3fd4149818e 0x12a40b988488457 0x8ac261811f0232)) (q (w 0x1bec2cc879d1422 0x1c3c38a86970d46 0xd4424c80c71b82 0x55a0b9c14911ba) (w 0x31c1a881730ec6 0x8a0a4c14911ba 0x46445088490366 0x8ac2618525023e))) (q (q (w 0x1a5c37d81570f3a 0x1c5438785150b32 0x370452088bf0932 0x22fc0708c7f06a6) (w 0x1d543af88dd1482 0x29c443a87d90f0e 0x35408989990292 0x130a011c35101e6)) (q (w 0x8ac241811390f2 0x1dcc30d85990233 0x228407b82d3136e 0x3842928c2503ea) (w 0x126435886e10336 0x1aec1c488dd06a2 0x47e53888750f0e 0x250c08f8e61117d)))) (q (q (q (w 0x11d42cc8a14823f 0x52408f89988293 0x3544a183511452 0x7d208fc02301e6) (w 0x26dc4c5817b0d5e 0x6644cc86bb09b6 0x10541a080d706de 0x8c4a1811f088a)) (q (w 0x8e38180f301aa 0x1cdc45f838f162d 0x1b9c43a8755030a 0x265c356838b1286) (w 0x47e088898d0d7a 0x21d43ec86bd1401 0x40431a41498fbe 0x4444c6814902af))) (q (q (w 0x5ec01281888293 0xe444eb819911ba 0x216a012c2e906fe 0x940ab82050d7a) (w 0x4444c686ad0292 0x964cb811f0cda 0x3ca08fc275136d 0x8c25380d5004a)) (q (w 0xcb421880b08047 0x1bdc30c87eb0e1a 0x152c2828468804b 0x14143b940b18db2) (w 0x1ec40f800d13ae 0x207c00340d588ea 0x18406a84750162 0x152c00540b1806e)))))) (q (q (q (q (q (w 0x1b6440f822f08d2 0xdc03080b108ea 0x3560bd89d68163 0x134136817b0085) (w 0x40412b40f38426 0x12c09b8149846a 0x3cc128805f009e 0x1b9c10588750f0e)) (q (w 0x126436c89670ae6 0x10c026824a82af 0xdfc0cc815701fa 0xe2c174814d12a2) (w 0x52425f415785a6 0x25440fe805700b6 0x8d400d82568293 0x13c03a804b115a))) (q (q (w 0x21d43ec814904a2 0x16ec1c589510fbe 0x2f643ef41498d62 0x52421283d31356) (w 0x319447441498b76 0x1b9c43a87d90722 0x5ce35885bb0d7a 0x5240d9c33112a2)) (q (w 0x1af42c882d302ae 0x1cc439587350b76 0x1cc40d982e88293 0x6ce35e8c6482af) (w 0x62c2768c510ac9 0xef41f683e9095e 0x24043cd885d0352 0x6cc1bf81b9119a)))) (q (q (q (w 0x1f6441a8a55105a 0x21d4435886910e6 0x45406b8015115a 0x4040c4801b0dce) (w 0x16ec35e89710342 0x12641c589510ade 0x2d0c4d540158066 0x10940a683d30a52)) (q (w 0x259c4d285bb002a 0x5242a6815715b6 0x56398872b0e6a 0x3254143804f0009) (w 0x170c10d8c5b0ce2 0x544d8863f111a 0x1f7200ac73105a6 0x269421285290716))) (q (q (w 0x63a0a4c17f111a 0x254427481a10202 0x12c44d281fd0442 0x2674080827c82af) (w 0x21d443587d9106a 0x254413786c107fa 0x16a42b6838b13ae 0x26f40a483e102ae)) (q (w 0x259c4d286d70c7e 0x2b6a0a4cadb111a 0x19fc3ac41578e62 0x40427581150efa) (w 0x1cc1c58951040a 0x5fc2de86bd0342 0x540ab81491362 0x8c05887310e6a))))) (q (q (q (q (w 0x5260bf8342802b 0x19fc4b3880b0be9 0x6843be811513d2 0x174c03986c10292) (w 0xe2c4a88adb0202 0x52601180b10e62 0x6ca0abc17b0495 0x1af465388750fb2)) (q (w 0x26ac3988172831f 0x5ce39885c31362 0x25da0d4c7311869 0x182a0d9c6710c2e) (w 0x6cc31f822501ce 0x146c3c2813700be 0xe3c50088e90fae 0x1ac416989d70722))) (q (q (w 0xe2c4a882db0d82 0x39c0d08ada81cf 0x5cc1c589510352 0x1cc405880150292) (w 0x35416440e78046 0x91c0c280d585d2 0x52400a873101ce 0x269a00ac0230162)) (q (w 0x1a1c67c84df1166 0x1cc2e986b103ea 0x39e01680f08163 0x14640a786130eba) (w 0x233c45d83770f46 0x23aa0a4c0d701c2 0x69c0d088cf1482 0x74c0a4820e82e7)))) (q (q (q (w 0x180c30983ff0b92 0x1cac00a84a70f46 0x38405841a98046 0x5cc01781a9119e) (w 0x8c3958015094e 0x1a7c35184528163 0x13a45a68613145e 0x129c01b80b1018e)) (q (w 0x8c3958015005e 0x77c351859c8163 0x6a606382e90592 0xcc42d587df12a5) (w 0x32ca0d9c249000a 0xe046b8420f936e 0x62407c89530f6a 0x24341aa83590846))) (q (q (w 0x4427d820f0f4a 0x38435889c112ea 0x2b640074011919e 0x120c0c4841d12a6) (w 0x17c03788af0846 0xb4c27d820f00fa 0x1ddc46780e10d62 0x1a7416c86a70022)) (q (w 0x8866d18cb28023 0x1b844a981890845 0x130a0c4c0e10d62 0xf7433a822588b2) (w 0x1aac2b985c31bc6 0x13ec23280f70312 0x14143bb80110442 0x1c3c388861b0c32))))))))) (q (q (q (q (q (q (q (q (w 0xb4c0b98499169a 0x2c40d488bb119e 0x542538097005e 0x2432008c0230e56) (w 0x380a0c4c0e11cd2 0x16ac14e82150c26 0x254c72581388443 0x92c002833100be)) (q (w 0x83c0c485ab0442 0x441a9812906ea 0x5cc45d88cf01c2 0xbc05881a905a6) (w 0x8c3958015094e 0x16ac63884fa8023 0xf742cf420f8d3e 0x1f3a110c7771bc6))) (q (q (w 0x88428a8af30c86 0x233c29288ae8443 0x61a117c165048a 0x1445781fd0906) (w 0x52403e805f00de 0x1b9c4348a5505a6 0x1e1c11787770d62 0x26cc67c86e710ea)) (q (w 0x5cc63883ff0442 0x2c40d486b105a6 0x83c37c869f0d2e 0x129c04b802f0022) (w 0x61e011872b002a 0x62a089c22b0225 0x108c1f480f910ae 0x44c301861b09b2)))) (q (q (q (w 0x1a5c4ba84430906 0x1bc45780f700d6 0x233c1a9818880d7 0x14540b283490e2a) (w 0x295403587770c32 0x32d44358869106a 0x33e40a486e700fa 0x15342e183ff1366)) (q (w 0x4437c820f030e 0x2c416981a90d62 0x1cd4017849902e6 0x1cac00a84a7012e) (w 0x8546ae40118046 0x31c38740158b86 0x10e41b280cc80d7 0xdb44798a050e22))) (q (q (w 0xb6428d40b18dee 0x239436c86f70d56 0x268435784990722 0x129413540cd929a) (w 0x15cc1c580cc81f3 0x25c62b8cc101f2 0x1cd400889c9193a 0xafa008c0230e56)) (q (w 0x8e33786731136 0xdc04bc4c500c1 0xb2c33b40cd8022 0x420b9c54d0c2e) (w 0x10ac2f64187898a 0x2a2c1af819707ea 0x20d44f08a550706 0xf4c435886910e6))))) (q (q (q (q (w 0x2f920c4c56f0b76 0x63c474418b933a 0xbba0c7c9b112a2 0x2bc4a84197837e) (w 0x2bc4a6420f9362 0x329c107872f135a 0x3340c3806107e2 0x2d4409340af994a)) (q (w 0x1cbc35689ad129a 0x131403083f1029a 0x32940668011015e 0x26c40838950815f) (w 0x26b4083894c824f 0x61c03081270e5e 0x2e52057c0cd015e 0x2be05780cd0716))) (q (q (w 0x25441c88b8f0945 0x1f7c43a87d9019a 0x3345ca865d12a2 0x14aa107c18700c2) (w 0x34cc1d7850d037a 0x16241e381c31912 0x1e142b881e30b16 0x11443eb85ab1982)) (q (w 0xe445ba88e50946 0x83c397894d13ae 0x2bc0668b950022 0x92a0e1c18700c2) (w 0x3d403485ab0436 0x239406a80ff0036 0xe44163817b04ea 0x25340cb88a913ae)))) (q (q (q (w 0xba404a872f0d5a 0x2e5400881870386 0x2542034c0af019a 0x2be03080cd15a2) (w 0x2bc3978d031299 0x333436d88750fb2 0x174c372818700c2 0x17446640af80d2)) (q (w 0x23a441185f1115a 0x6644eb8391071e 0x25440928109026e 0x1314030806900e6) (w 0x440668b95015e 0x208c3b7801c80bb 0x239417082bb03fe 0xe4418e831904de))) (q (q (w 0x1e1c3d78c0113ae 0x1b9c08488750fb2 0x1cbc35689b5129a 0x1314030805d199a) (w 0x1b941d680690ba6 0xe2c0668b950022 0x3a00ec0cd172a 0x3e003800d0016)) (q (w 0x226a02ec1bd0a21 0x11fc322867503ce 0x340c0658a2280d3 0x4437388750fb2) (w 0x61c03083f10e2e 0x1bc2f940af8d62 0x16ec065c8e1114a 0x128c24587d70f0a)))))) (q (q (q (q (q (w 0x1154702810902e6 0x744eb8391015e 0x2be0c380610022 0xf4c03788a30605) (w 0x18444a388991576 0x3ce079824a824b 0x3cc2d581091969 0x3d403d86a3024a)) (q (w 0x3fc0ef819901ae 0xc440cb841101aa 0xe141c8827502f6 0xba40a686ad13ae) (w 0x33400882d3015e 0x61c1f88061003a 0x33c06b8520815f 0x33e1de84ff0a7a))) (q (q (w 0x2aec4118a1f0031 0x2014284817911ae 0x1084236842b019e 0x295454584011106) (w 0x21cc0c4878713c2 0x166c1e9887510d2 0x25244a889470d5a 0x7432b80cd0ab6)) (q (w 0x441f883ad0e2e 0x61c03080af0ba6 0x13fc29e856a8033 0x230c02e8cde819f) (w 0x32a42f880cf0a3a 0x1ab403981bf0916 0x41c4d888e10196 0x1a400c810904f6)))) (q (q (q (w 0x174c4eb8391059e 0x1b940c38061015e 0x6600e80cd0022 0x34005800700f5) (w 0x2bcc005c47f000f 0x7142e182d3080e 0x1214096400d8c7e 0x1cc55d811480d3)) (q (w 0xb7c11383a90332 0x79c0308ccd0b56 0x11fc26284070ce6 0x18fc0e280cd001e) (w 0x275c1678391001a 0x7437280110032 0x12a41fc400f8d62 0x1a8c0ef8297074a))) (q (q (w 0x9d43398c37050e 0x1c007847f0a8a 0x18fc4eb82cf00d2 0x740088019038a) (w 0x1c8c103400f8716 0x6600780cd0762 0x1c8c034c40511d5 0x3c00c80cd031e)) (q (w 0x25443918a22815f 0x5fc26280611a06 0x329c43a87d9015e 0x3c67c80cd0022) (w 0x33415940af8032 0x40413d855e8197 0x440938096819f 0x41c04b40d5819a))))) (q (q (q (q (w 0x4406a87231366 0x53204bc00f0196 0x3560668011098a 0x66c16c832f0265) (w 0x23ac4678bfd0202 0x11ac04f87d90f0e 0x1c8c373802f10ea 0x25c17480d50d5a)) (q (w 0x7400880cb015e 0x25e00c800f19f2 0xa2c14488370045 0xe044db83890a9a) (w 0x6fc2458a3b0482 0x344c4668525115a 0x7d2011c2d30662 0x440cc81bd0a06))) (q (q (w 0xe2057c6b1019a 0x2b4018874903a2 0x1ff423e823f0fc6 0x220c210842b0812) (w 0x1841e988a70802 0x2a2c0118073098a 0x1e1c3d789e114aa 0x329c43a886910e6)) (q (w 0x273c4b889bd1362 0x334008855b0dca 0x3c67c801d0cae 0x288a011c0970032) (w 0x1314030803196ce 0x441988d13119e 0x1c8c04b8315003a 0xe600780190046)))) (q (q (q (w 0x1a4c24980fb17c9 0x8438440ad93a2 0xd7434180bd0d1a 0x15ac64084ed119e) (w 0x11b421580ad0a3a 0xf4c20088830842 0x195c00884c500c2 0x27044ba86b1003a)) (q (w 0x1d5401187231366 0x2784435887d10ea 0x21cc545886914aa 0x3c67c8019194e) (w 0x6f429640218072 0x1c8c01c80210332 0x33e400886b10046 0x26da00cc019001e))) (q (q (w 0x8608f834702f6 0x44011c4c50129 0x6404b832b019a 0xbc1d081de8073) (w 0xb9401c8723082a 0x7404b80190656 0x2b440304019801e 0x18bc21788ac8073)) (q (w 0x1a2c09b871b033e 0x26429c8d0507d6 0x1f5c40887850212 0x25668187d91112) (w 0x23a450881e30485 0x18401c8977012a 0x273c35d8011098a 0x642e1800f019a))))))) (q (q (q (q (q (q (w 0x1f204ac01d05a6 0x35d407088e90336 0x92c1da805f119a 0xcc410c81511a26) (w 0x170c169809512a2 0x1ac400c801d0022 0x3c06689cf0d76 0x17541928040812b)) (q (w 0x165c0e989a50083 0x12f41e683d5165e 0x14e442788cd02c2 0x642c88b670206) (w 0x1e1c030807312e2 0x21a44f088750f5e 0x131401c89510db6 0x3c4e786bb015e))) (q (q (w 0x2542e98011003a 0x131401c894b019a 0x33400880950ba6 0x140fe84be8073) (w 0xdf43e2805f13d2 0x6ca04ac2db0e6e 0x19d464985a3009e 0x1c8c0078643042a)) (q (w 0xb4c00c85c30072 0x12ac0bb4097803a 0x25c1368b17069a 0x185c04a88cf0a1a) (w 0x13ec2b88bb30b16 0x4246c68875194e 0x44262802f00c2 0x642e180390e46)))) (q (q (q (w 0x32c659801d05a6 0x1bc1834095801e 0x6f40df88cf115e 0x4406582db012a) (w 0x25601c8723001e 0x384475819b0c6d 0x233c0e58d7506ba 0xedc689824b00be)) (q (w 0xb4c04a83310432 0x3c00e80110b86 0x25601c87230032 0x1a0c467828300d1) (w 0x1b6c16d88750eaa 0x1b9465980cb044e 0xe4391800f003a 0x269a034c0950ba6))) (q (q (w 0xf542cb81d30082 0x38a428e84b5079a 0x4d40a180db115e 0x1434475810302c2) (w 0x642c88b2f0712 0xe439189750d62 0x1a418a80730ba6 0x21d43d7878700c2)) (q (w 0xa7c36d886913c2 0x3c008801d098a 0xc44674097812a 0x442628061012e) (w 0x174c00780390e46 0xc60348315012a 0x1f2034c2cf136d 0x22bc07083070d0e))))) (q (q (q (q (w 0x6640de81bf119e 0x2542e980730062 0x4435880390e46 0x15c45484031801e) (w 0xea40af8643002a 0xba416985c30622 0x1f601880d48073 0x324c2d1804f04a1)) (q (w 0x90434c8643042a 0x170c1d4803902be 0x1e201cc2e905a6 0x10c12580290436) (w 0x170c2b880fd0546 0x8640ab89b68053 0xa427d801b12a6 0x23ac01c81bf115e))) (q (q (w 0x1f4356872308d6 0x442e182d305d2 0xc400c801d019a 0xeac0544029801e) (w 0x156c030810904c6 0x4400c8591003a 0x273c01480730ba6 0x32c262800f019a)) (q (w 0xc4008801d082a 0xcac0114039801e 0x8e06680310022 0x22b401180cf0195) (w 0x6f40df8a0f119a 0x3c066855b0072 0x8e01485d30022 0x3004017833b0089)))) (q (q (q (w 0x233c00f818700c2 0x21d43c387d90196 0x1c8c20a8cb30dce 0x174c01186ad003a) (w 0xe600780310052 0xbb2022c2770845 0x57c32180a51032 0x22bc24580450676)) (q (w 0x30042af813711d6 0x131403081090be2 0x640668039005e 0x1e1c3ec80cb00e6) (w 0x105465986e710ea 0x8c356801d0e46 0xc400880290ba6 0xbc1854019801e))) (q (q (w 0x254c195838702be 0x6fc47588af0036 0x1ab43918019036e 0xc401485d30046) (w 0xc2a007c011001e 0x48c285401182f6 0x4200cc2f1042e 0x1682008c2f10612)) (q (w 0x12405c80890146 0x121c24085a08037 0xd14003401b8036 0x1a00ec63f059a) (w 0x8e23a8025059a 0x18fc2e18af30039 0x10e4644402585a6 0x3bc5be82968053)))))) (q (q (q (q (q (w 0xe61738a608063 0x116595888d0445 0x310401186470659 0x1d403b84268047) (w 0x1862828006809f 0x1aac26180d10391 0x29942b9838508c2 0x126436c86f718ae)) (q (w 0x4042b4407d8fd2 0x315c2b980b0812b 0x1b6440f851501f2 0x1a04bc38b0932) (w 0x19c434f8649072a 0x207c14840a38cee 0x1622052c6d908d2 0x150c37740a98b5a))) (q (q (w 0x9541cd887e815b 0x2ae2a880aa815f 0x2c62408487000d 0xbda05cc4c51329) (w 0x6ec22e801b0106 0x224003401b809e 0x6ec6af801b0176 0x184c051401b809e)) (q (w 0xe1c136404f9432 0x1c4438a86fb0c42 0x254c6da88b88113 0x23f403981468147) (w 0x265438b8a7c8177 0x13b41bb8a2f017b 0x115c66b8bf88197 0x20ec33a878708b2)))) (q (q (q (w 0x3362c88d2d1136 0x3344d7821d0529 0x239c43f81a10c92 0x1f3c52081650f3a) (w 0x38243c786e10932 0x1bec3d1860306ee 0x74c53e89a31176 0x13b406589a30d6e)) (q (w 0x24b2065c717132a 0x38ac437822b044a 0x286455286f90792 0x13b45178613058a) (w 0x292453e86e10932 0x1c5c03981390efe 0x1cc2e58a2a819b 0x334068c9a3019f))) (q (q (w 0x32c46581a701c2 0x32e263899509da 0x4043eb87851529 0x6e447388ab0ebe) (w 0x13b41bb8a45035e 0x301c11584c2819b 0x1be41e48e2b0156 0xb1450c8aa5141a)) (q (w 0x29f4055c4990c26 0x4e4473877f1492 0x69c38b80730b06 0x69c07080d101c2) (w 0x253c11380cd1196 0x131c4ca84ed0196 0x1c5c5178a7c8197 0x30453e40cd86ee))))) (q (q (q (q (w 0xd400040c18e2e 0x5c0c68137092e 0x1e143cb84d5018a 0x1f5c63786951492) (w 0x1d7c080856f0fa2 0x239c4d7852f0342 0x25b43e78a41002a 0x1a5c1bb84ed1c12)) (q (w 0xb6c35b88bb0de2 0x3044a78a7d0d8e 0x13b425880cd1346 0x13a000c9950e2e) (w 0xb4c50c854d0df2 0x13b453e80178f9e 0xbe201ac9950e2e 0x1f446378a4902b2))) (q (q (w 0xb6c363875f0202 0x131c05e404f81c2 0x3163b98a108183 0x314473852f009d) (w 0x265405081a709da 0x268c35b80011196 0x3043b980cb006a 0x23ca000c4c709da)) (q (w 0x29401acc57012e 0x13b400089cd0dee 0x26543428001898e 0x234508404f898e) (w 0x2360d78283047a 0x25e1b981b90dd1 0x272c050c7271329 0x26540008cb8814b)))) (q (q (q (w 0x21c24640c1898e 0x19c4147843708b6 0xdcc30b81e302e6 0x3164eb854d05a6) (w 0x404204836913dd 0x21fc028849e8197 0x6e408b805507ae 0x249402f806f1ce6)) (q (w 0x32c221846f07a2 0xb6c08086cb017e 0x25b44dc838b129e 0x68401289af05a6) (w 0x39ca028c39111ce 0x2492066c05f022e 0x2fc06583d108de 0x68416d81010d96))) (q (q (w 0x13d402889d6817f 0x3144d185b109de 0x44e584f91196 0x30401289af132a) (w 0x146263804f139a 0x253c05f8045135d 0xe2c039896d1372 0x5b205fc39111ce)) (q (w 0x2fc060c9a3020a 0x13d41c888e71372 0x27340288cb909de 0x265400089cb009e) (w 0x9c457940bf898e 0x26bc00ec63f003a 0x32e405f85ab0b7e 0x402789cd00a2)))))))) (q (q (q (q (q (w 0x626284c7132a 0xd2027c3311a25 0x271439689cd0dee 0x253c1c58a7c806b) (w 0x32e401a899480a3 0x153c03e4035932a 0x99c028831514fa 0x29f201ac035132a)) (q (w 0x30244ca803501f2 0x1d1a01ac9c5132a 0x5c2a6861312c2 0x1a5c261401785a6) (w 0x1d1c3878be90456 0x1f3c30d80f70a2a 0xe3450889ef0252 0x160c47380518932))) (q (q (w 0x232c0d380e10d96 0x11d45f3407d85a6 0x1f44e680bf9a56 0xf9429189cc80fb) (w 0x272c35a835d0e4e 0x232c07081a700fa 0x4643a3407d85b6 0xb4c4db87730c36)) (q (w 0x2ca062c4990dc2 0x2c4403b89b7064e 0x70419882d3018a 0x1de1988a250712) (w 0x272c059c7271b3d 0x26bc03e894f00ee 0x14203bc035132a 0xb4c1c4894f0d8e)))) (q (q (q (w 0x26540d38025139a 0xd403b88cb01c2 0x70403a811a80a3 0x8640a88a250496) (w 0x1f62e182d30662 0x239c03e8583129d 0x232c070899500a2 0xd403b8025139a)) (q (w 0x1dc01289cd0d0a 0xd2028c035132a 0x277203bc0511482 0x1dcc07883cb0106) (w 0x22ec3d18017029e 0x5941bb80d70a32 0x1b2c01289ae802f 0x160c03ec0a7139a))) (q (q (w 0x14400b807711ce 0xca200bc995006a 0x784588807b042e 0x5a4518828f0102) (w 0x1dcc30d816f02e2 0x1b841988a25136e 0xb4c1bb8017129e 0x2e8200bc051006a)) (q (w 0x5c4e589950722 0xd5c1ad87b480ef 0x1f6393807c8103 0x138c3be89e918c9) (w 0x8d2041c1011156 0x145c06482910136 0x275c1b9808700aa 0x1f406b80830372))))) (q (q (q (q (w 0x944d786cb05a6 0x1dc4738727139a 0x272c0288035132a 0x2cc4a74051802e) (w 0x265400b89cb00a2 0x22ec07383ca802f 0xddc5178c430186 0x89a028c1650a32)) (q (w 0x1560d787ff0712 0x4843618d0b129d 0x2bc5f4822b135e 0x2ac28285150e8e) (w 0x1dfc5248613058a 0x1cc09c877d13d2 0x1de05f89cd0932 0x268c0c882db027d))) (q (q (w 0x5043a6407780ee 0x18dc0b1816703a2 0x1dfc5248b190f1a 0x94a03ec0e10272) (w 0x2c4413681ef010a 0x3a43a381130c92 0x12643098673145e 0x1d22041c2d70dc2)) (q (w 0x172c1f7829304ba 0xd4c1aa80831346 0x11bc23c88ab00fa 0x15944a7846d08e2) (w 0x1dc473852f0b06 0x26e400080bf139a 0x1cf43bf865712da 0x4e43c388310f06)))) (q (q (w 0x1c0c07081a700e6 0xecc0b689cc8003 0x44e5835d0e4e 0x1cc09c877f1492) (w 0xd446580e1034e 0x33a000c995002e 0x239c06b89a30342 0x1540288519145e)) (w 0xd400b899506ee 0x18002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9335169517164352700469),(2,8560081975006121230376),(3,14631420108),(4,2040039),(5,1085491219885859020),(6,1148550411634614312),(7,121),(8,1139511322648936488),(9,136901613223976),(10,9076883578784056729640),(11,9150593985082022076456),(12,968374534258720808),(13,41210936204776179090470946564966645800),(14,1148550411701772503),(15,12684861492),(16,12281348136),(17,9408979020804116897844),(18,1148550411634532392),(20,1135039063399112893),(21,1117018616770437240),(23,17047003262),(24,66497856856305024539598900),(26,9150666047630238220341),(27,2072663),(28,9076816018191838306356),(29,12013690932),(30,139104932773974),(31,9408979013654270869556),(32,8892371100949296914615),(33,8560118009300698333224),(34,9408924972111030042665),(35,35665341045680542270521352),(36,7674638256168252833927),(39,1085491217536622632),(44,1540287703248429078),(46,1085491220154261661),(48,139103053660364),(49,14648255082228632535049),(50,8080390062947131588740),(51,12618144956902162350135),(52,16174735537),(53,139105000063028),(56,1121513963348959318),(58,79723788034088),(61,9798992004),(63,16711622708),(64,14610384314609596538926),(68,1139536614571606199),(70,41875570502413332156247463025712464005),(71,125909182554232),(72,5172628535200966648382453318942728),(74,1261038134314115080),(75,990887036314665105),(76,4685864846376405737503),(78,1148556455726514206),(79,101166076895284),(80,1117015861414043768),(81,9335043393279068913692),(82,1135043460572635256),(84,8707903660214080274472),(86,1121531562514907176),(88,123709689569425),(92,136353871233120),(93,31133566403653505049165844),(94,1117024664016642168),(96,42374172967764340336766364061129842719),(99,16980090932),(101,160630891283237110836833438252282880974854),(102,9150670540780612812809),(105,100067571884085),(110,1540278906819895303),(113,136903559970912),(114,1139511872741081140),(116,1139543212245352635),(118,10000425012),(121,574460400068223070638363279400),(122,10000310324),(125,11363716796102272688133),(126,125905154768936),(131,56630687752233),(133,119998505701174801837842436),(134,170430141227027),(135,131951059804241),(136,1148550411634606176),(142,127008962027560),(143,12685074484),(147,9298194941127789568041),(149,846777896961876020),(151,1085470876638765216),(158,3837386685926659776553),(159,136350113136694),(162,47525620721578902583925415900747022350),(164,9372085532649784254485),(165,55617081744406991669878824),(168,72846303856306410151280680),(170,828752501322965044),(175,12685000756),(176,153935184838661),(181,72845418376549429549342860),(182,140204376522806),(186,12618104419007622406166),(189,95118829191208),(193,391843407708102676),(194,17114308660),(197,266422067352978160102576436574580945201902159617605673),(200,3726481021160122482708),(201,1148554810351878184),(202,16980582614),(203,1148541612386820148),(206,1121513963483275350),(209,1008906928288096279),(212,139099227193384),(214,131402243891334),(216,614086269680406192556596240504),(218,8892344075504718176401),(226,1148550411634614491),(227,140204444549172),(230,11363757328498919055401),(234,1144018221416169630),(235,107599010100150317097590829),(236,881448370804924729788666847237),(237,59157582688701210552422921164468436996),(238,1387177408666705956),(239,846777896962129972),(242,90718635196456),(244,2213847999418082689032),(245,828760198978109492),(246,125905692565556),(248,125905155432500),(249,9335137995816192106548),(251,1026915284114505769),(252,1139543209225224244),(253,4280036471257237463069),(256,2150190453584585897409895756611588),(261,9408947487359112798260),(262,1144052859924365409),(264,123157584265312),(265,96218475716648),(268,127005875298344),(271,103371422542624374026666071),(275,1116994424627699753),(276,247718872373968904),(277,1085497266461532336),(278,1477237857751449641),(280,16979828788),(281,70126147029240944149037108),(282,1148539965200187542),(283,1148550411634647254),(284,846777896961998900),(285,12685107252),(286,623994626140793147029099847837),(291,1134989028707237940),(292,6789194543930004275240),(293,8560118009300832780328),(295,1144052859924349025),(298,1085494519158989007),(300,1008923972799012950),(303,136905774383158),(306,8560320677882342178868),(308,1860043276791988246),(310,12483674284),(312,17114734769),(315,1085494519158644788),(316,59485508672314747789346716269643661378),(318,767558491579571867796048625668),(320,28412966764657727915606036),(321,132503500480669),(326,130302598029444),(328,9408956492909435781240),(329,1333121018596024361),(331,846774597487591476),(332,107598678099293235598630980),(336,9408947490107824922790),(337,8892362092100639424552),(339,1333122118241820708),(343,1117015317967151224),(350,11879702568),(352,1135033558458220641),(354,139104396026033),(355,11879686184),(356,846777896022474804),(360,11879456808),(361,16174686248),(362,132503030603816),(370,12282388532),(372,12415565864),(373,72544109497576520995094580),(374,1085498367919530129),(375,1148519070787838004),(377,846774596413063205),(382,31133566534276586880155679),(383,136350985551902),(386,103914923008052),(390,1121499673590530100),(391,1121496923536261172),(393,828760199582089268),(395,10537312308),(396,170427993604118),(397,16980566173),(400,1112490274037334068),(401,3837386685926659776550),(405,12416639028),(408,12416639016),(410,136901614297128),(412,1022418281489924148),(414,16711622696),(415,136354877808745),(419,103366375276596),(421,4612122915423690072093),(423,136904768413748),(431,13134644787616005505101),(432,68916889231285581740482612),(433,99141067442044476886679622),(435,103366375145524),(436,1842008535035191302),(437,14161658060),(440,77078356133923174164365364),(444,1126021967331451037),(445,101165741252660),(446,4611924736697375571976),(447,1148550408479965236),(457,37783211899425670033547284),(461,1085494519159013581),(463,1080930438539386967),(465,1135037413527888044),(470,1491011),(477,103372308125947652242915359),(481,1144014369299636278),(492,468430991934283783),(493,8302025711409318494260),(495,4280036471257237463060),(497,139104999931956),(499,4612208483816610111517),(508,9408924968811891384480),(513,309503145738019844095079530516),(516,15053020595190753755202),(518,136905708412968),(520,1112492474402897972),(521,76171219038347235610198157),(522,132503433379892),(523,1062975421308510260),(524,136347965464663),(525,1860034479557894166),(526,4422080338314117699579800034803847),(530,140202094755926),(532,10920940921525859852293),(534,15385147562957692182545),(541,1085491214986363016),(547,20937876512142583823452365227420729352),(549,1139547610493452340),(551,139104865665144),(553,584376917884796147473044504628),(559,136347025940567),(561,1044961019980455988),(563,3468379729263694364680),(565,1085491217603747892),(591,1148538315932745878),(592,4990047236498794649552538305634439),(598,1121496924207349812),(601,136905372770487),(602,1540282755446259734),(605,3468379737510031573012),(606,1540295950055694355),(608,8080394567646874599564),(612,4649043430668579029033),(615,1144052859925168224),(616,103366442246196),(617,31433842382078812738453512),(619,117659959279639),(621,15369429044),(622,819708464871432246),(624,1144050652847808599),(628,1026874047126208553),(632,567510184407785513),(640,4612077864584009392148),(651,7564011834922329342097),(655,132507057823927),(669,136905372803112),(672,567044850418962585529831628948),(673,136904835899432),(678,132506789388328),(681,140204376522782),(682,1117015860944183383),(686,4685720713594600153096),(687,153933574225937),(688,1135043461646377080),(689,2072801),(697,15436906723),(699,123153624596567),(702,103372308125947652242915350),(703,3468379737511575158804),(706,1117016417478754424),(714,9150242665829321605160),(715,402911604467305548626650698080924291088388),(723,1148554810352246968),(726,128108608659496),(729,1135039061854789718),(737,132506789404712),(747,1080992019110461481),(750,8560320698773867495464),(754,5111763977345266581832408299274279),(756,136905708339252),(757,567510183736320030),(760,1261055726500159496),(761,1261024939570503688),(768,287234733948715503539704086596),(787,1135039063399366860),(789,1135039063399170220),(793,1540298698364862486),(795,2213847999418753777672),(796,8302034753246812422172),(797,13503521126143398363182),(822,140202765713462),(850,124809335308436),(890,126035128804232467466305562),(924,1121528810648633501),(926,3481897),(930,1022563257273840241868556894227),(932,10920927384338698674184),(933,1842008532686258180),(938,3547445),(943,1396185707164639263),(948,4169211885028894883862),(950,15827698258648691277843),(951,33853833920188962826453008),(957,247718872374042632),(960,136347764326487),(962,3514649),(963,3547417),(971,3514655),(976,123709420404822),(983,3547433),(985,14942340130748496445506),(987,14905446623357811671084),(988,846777896827854993),(993,1080963974516449334),(999,139104395952302),(1004,3547447),(1005,1135039059707306038),(1017,3481929),(1023,1139543209225224351),(1032,3514711),(1036,138554371768461),(1041,1261030437732663313),(1050,3416421),(1056,3481959),(1063,1540282755446259743),(1086,3416445),(1087,1117012568181407864),(1091,3137847),(1097,1035927981531652233),(1105,8377266591295115421459993787416598),(1117,16980590749),(1144,124825649627337670324174870),(1146,188572083085365),(1170,3837283093786831011848),(1202,88521222914078),(1231,262474118076966323544475885574),(1243,1499308),(1245,1265575822560378935),(1257,29319919505386771503816733),(1259,2089132),(1260,3468379737510031573000),(1261,436896997308620808),(1263,1540284404713701407),(1264,3383639),(1265,2810185),(1267,31133308234813112372609032),(1268,3383607),(1271,4353679328514165358612),(1272,93700901641088209661534239),(1278,35666780058375667755171857),(1279,1540282755446104086),(1284,262470492037476332793191841836),(1288,1409183),(1291,1116981226327769118),(1294,3800484194429417340950),(1295,1540295949854367775),(1303,1139543212245614780),(1304,139104060145843),(1309,846777897297641617),(1313,139654620700759),(1316,3416373),(1322,3383655),(1331,9076843046387410083975),(1342,139654621692001),(1348,3468379737511575330854),(1351,101166882218141),(1366,31435023104301719649157128),(1379,99140034721629315506159624),(1380,1044961022799282309),(1382,10920927384338228887560),(1386,1333121018595975206),(1390,9076870067985173766183),(1394,138555176222816),(1404,1540300898461999135),(1406,1148521271421829265),(1408,1544752265850683400),(1411,1117024657507065976),(1415,66497856833787026402869393),(1422,1013411083040702621),(1424,1612345298226176038),(1432,940872213290279999756806357052),(1437,103366442344593),(1448,1080981565830127687),(1483,69519949954306081099792425),(1488,1144050653183541345),(1509,1117018059497611305),(1513,17114833053),(1522,56826890406610085869815128988211232772),(1530,272378244514564324466885181462),(1532,153934379614230),(1536,1261055728110870548),(1539,9150553421901131186296),(1543,1477242807164370961),(1546,1477242807164387345),(1553,9224480049372071608498),(1563,1148555360108077278),(1579,17114833125),(1587,1950106471098654751),(1588,1544782504635310111),(1590,1013431976714698909),(1591,292182261057477734345484746774),(1600,1013431975908999325),(1604,1135039063399170237),(1621,227055460081719),(1631,463924093771915295),(1634,138003474841748),(1638,136353804632183),(1640,1117024657372807265),(1646,292184982837838967874278178838),(1655,136905774579814),(1665,170430141227061),(1673,1085491217603944605),(1675,88517128732700),(1681,2150190453584401461496005454520324),(1683,1333122667527872548),(1684,1387199398966370324),(1696,107603142224867673034735652),(1700,16980091039),(1707,3657466509564609364549745593785629328673931268),(1713,9150598493085333971064),(1717,9150337241971252297848),(1726,9408956494009484279928),(1732,1112516666678870180),(1736,1116971880478416927),(1738,126456051982423),(1743,136351723798648),(1766,1117024664285020265),(1776,131956831232041),(1785,154487692648503),(1797,139653077254264),(1803,1008906928287653917),(1804,136901412257846),(1805,17114833116),(1809,154487222624309),(1812,8892344075504718160017),(1813,125908712800453),(1815,51682885238791),(1843,16643792983),(1849,136349106503689),(1850,139650191958174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe2c4a7804513e1 0xd41c888e7002e 0x5b201ac77d13d2 0x5c01a8bf90202) (w 0x26541c888e70342 0x27341c888e70182 0x26e400089cb0e4e 0x62628995002e)) (q (w 0x12405b81ad05d9 0xe244db82890516 0x5e24581bf1476 0x284201ac2d10491) (w 0x2b2024ca8f058e 0x131c0004051867a 0x92c44980428003 0x348c39e8ad480ab))) (q (q (w 0x6441e082730f06 0x2ec31b84d30272 0x261203bc07303a6 0x158203ec00109c2) (w 0x273403e89950ac6 0x39cc0d2813080fb 0x1e044c240839156 0x17ca04dc001010b)) (q (w 0x1e1404388ab1ce6 0xdcc3eb80d702fa 0x275c68183df11ce 0x1ad40fd40a78722) (w 0x29a055c001130a 0x29e00089850212 0x1ad405588cb037a 0x2b607084028157)))) (q (q (q (w 0x261428681fb1195 0x426640af8002 0xa3c61186268167 0x72c37e849b01a6) (w 0x2c42438087012e 0x67c52488ab05f6 0x27bc47382c70fa2 0x1b5c1c889d71a06)) (q (w 0x253c08482db199a 0x14346368001130a 0x1c0c00089850306 0x17ca04bc94f0d6a) (w 0x1f5c4558e730f0a 0x275c68188e7010e 0x25c06b817d0722 0x1474059850d037a))) (q (q (w 0x26144a7810900fa 0xd7446583530002 0xf3c06540b18136 0x27f471780910926) (w 0x25b44558e73033e 0x253c0848ccd1372 0x15244738001130a 0x6a059cd7d083e)) (q (w 0x145c075822705a2 0x14f46be80b315fa 0x31ba00dc1bd00fa 0x275c47380871b22) (w 0x5dc0be813b0722 0x6f400d809701ae 0x2bc055401b8a1a 0x1ad403e80b1010f))))) (q (q (q (q (w 0x117c4ca89af0136 0x253c4e28001130a 0x1ad4043807c812f 0x6c4654087929e) (w 0x25c043835306ba 0x26544d7809b00fa 0xb6c66689c508be 0x44c2894f0212)) (q (w 0x6c1c5807c8037 0x21e2a9807c8037 0x232c0de850d014d 0x261408486b5015a) (w 0x18c1fa40978002 0x106c3eb87ed1022 0x20450484731a06 0x14dc04b835706b6))) (q (q (w 0x26e44b680870a66 0x824084809b00fa 0x6c2db83d30646 0x261422f8995129e) (w 0x15f2031c9c50002 0x424031808191ea 0x253c00d8001130a 0x2a200dc07d0716)) (q (w 0x1a4c13440638ae2 0x4227407d8efa 0x4d420d877c810f 0x102c23f81b0812f) (w 0x20c03e837c8137 0x38400089851ce6 0xdf403e8134814f 0xb5c00b833100e6)))) (q (q (q (w 0x6c4c280e1014e 0x1ad41f3407d8002 0x3346b18e28814f 0x147404040a99ce6) (w 0x10644ca817f0c72 0x192040c001130a 0xde4662848b005a 0x12146b1887f0982)) (q (w 0x2a404b80d70102 0x29c465850d0136 0x10644ca83d30036 0x285c09f8001130a) (w 0x272c0bf89cd0832 0x44c289af010e 0x156c266402d8722 0x1ad41c940818002))) (q (q (w 0x2a47118134810f 0x272c04388cb0a1a 0x400d8985006e 0xa0c4654087929e) (w 0x6c039822706fa 0x232054c94f05b6 0x21fa046c5c3023a 0x26c02e8e2900ca)) (q (w 0x20640be40658a1a 0xe6c242823d0cee 0x2340328d630a7e 0x38446582830a1a) (w 0x44c2803701ae 0x21c00d85c305a6 0x261401b89cb0152 0x265450b83890002)))))) (q (q (q (q (q (w 0xb60bf802d0102 0x1964e682371345 0x26140168109027d 0xd74056402d8002) (w 0x35c3f98ac6810f 0x39cc09b80970f06 0x3204714836b08da 0x6c28683f900ba)) (q (w 0x6f41e98099139a 0x261408180871196 0x272c01688e70002 0x17604089950ac6) (w 0x1746be80cd0121 0xf4c04c89cd0036 0x261408180871196 0x272c01688e70002))) (q (q (w 0x17604089950ac6 0x320428e8c690775 0x40c04388cb037a 0x158c4e58001130a) (w 0x1740cf88ab0916 0x2044ca802d11ce 0x2be46cf405d8036 0x384041877d13c2)) (q (w 0xcc402780171196 0x40c4d7805d129e 0x44c2802d11ce 0x6c1698081132a) (w 0x96c14d8144809f 0x42c3c488570c76 0x58450f84bd0e36 0x1df43cb88111112)))) (q (q (q (w 0xf3c65587d70fb2 0x40c04c80870ebe 0x128202ec5390de6 0x92c01380790096) (w 0x1b7c10c8151002e 0x290c02e894f0662 0x164400685c3139a 0x44c282d3009e)) (q (w 0x6c01688e70cae 0x2044ca85631396 0x9c41c78b1c802f 0x21c02e88cb139a) (w 0x253c6668227020e 0xb447381030cae 0x272c00d8001130a 0x5c04089950ac6))) (q (q (w 0x6f42a089b6804f 0x802025c50d0d4a 0x74c50e81d703ba 0x36c02589a30ade) (w 0x20d40b0813501ae 0x20341de87870eaa 0x14e457c89e71026 0x16fc03989b912da)) (q (w 0x272c013807d1196 0x5c04089950ac6 0x261401688e70206 0x9c4d78d9f0002) (w 0x74c29c80648097 0x66c1ae81e90502 0x239c081801b01c2 0x272c0008985005a))))) (q (q (q (q (w 0x1cc04089950ac6 0x344a027c04b002e 0x172c1af40418082 0x2f9434780411346) (w 0x27fc50f84b701f6 0xf3c524883513c2 0x27643bf877d079a 0x6c4dc896d026e)) (q (w 0x158c4e586b50206 0x5c0398081132a 0x13c465804b004e 0x239c4e685391486) (w 0x1060008985005a 0x13e2ea851f0ced 0xa4c1ea81cd133d 0x77425a89ff159a))) (q (q (w 0x1e0c52489e10e7a 0x74c039877f0efa 0x2f94347835e80cb 0x20d44f08a1f096e) (w 0xf542cb87a90f4e 0x172c0398103079e 0x73434881d680f3 0xa4c3a481dd0ede)) (q (w 0x20343d78755106a 0x36c03c884f1026 0x172c0328161026a 0x122c02789a303a6) (w 0x14e4020819f1156 0x26e44b689cd1486 0x239c081801b0cae 0x272c0008985005a)))) (q (q (q (w 0x1cc04089950ac6 0x16440138315002e 0x1a4013838b0096 0xbe200bc01b004e) (w 0x1df452489e100b2 0x2c3a00dc1350efe 0x275a013c9d7073a 0x50437a402d858e)) (q (w 0x158c4e540418a66 0x1624163862a8097 0x1c9c127404f8086 0x24084894680b3) (w 0x5c000819480cb 0x133c02c820c80d3 0x1cb44e3405980d2 0xcf46a48b3a80f3))) (q (q (w 0x20600085b280fb 0x27ba043c34b1361 0x69c070808d8212 0x2403480811b2a) (w 0x20603487db002e 0x206040838b00b1 0x20446487331199 0x29c336408180d2)) (q (w 0x25e445f806915ca 0x20400b80590002 0x20601b824e80b3 0x16602c84cb002d) (w 0x261a048c55b01c5 0x6544d8403d807a 0x1cb407140978012 0x26c04089988137))))))) (q (q (q (q (q (q (w 0x319c4a8409b807a 0xf4c4ef838b1026 0xcf40248ae511d2 0x16404b809b17a6) (w 0x26e0008017007a 0x25e00b8001012d 0x41c4a1872d0145 0x2242eb86ee8147)) (q (w 0x22ec34b80a30666 0x54c00483770a32 0x32fc39685ea8113 0xf402c808915ca) (w 0x25c00b809b0002 0x2240ca89c68113 0x40488001002e 0x2463998089802e))) (q (q (w 0x22204bc00112f2 0x1ccc4c6409b8e4a 0x1bc49240a38012 0x1db43eb40a78356) (w 0x6041b4874b063a 0xf041df80cb0812 0xb6c29b85330206 0xa6420d88328153)) (q (w 0xe2c4a183d90152 0x263c4ac86c90d6a 0x237408186050b56 0x250a054c3d30092) (w 0x2a41c5884f18d2 0x1bbc4c588dd07a6 0xcf436780510092 0x26c05180911332)))) (q (q (q (w 0x5c0448059012e 0x277c634894c812f 0x1244e488e50716 0x1645a8833d0e4e) (w 0x5c00489ad0112 0x25c4c980011306 0x250c39282108093 0x25e4004898d020e)) (q (w 0x5c04480010122 0xe244a640598092 0x32fc4728de1027a 0x26b45a88009135a) (w 0x44c180170012 0x12602480591326 0x12202cc1071365 0x142024c0170996))) (q (q (w 0x6744c440898d9e 0xf432b8091884a 0x25e00b80490002 0x230a04dc26100a9) (w 0x149c4e980a39176 0x26344d8869704be 0x12400b8009081a 0x26ec09a40a9812e)) (q (w 0x6e08483d30036 0xcf43ff81990afd 0x228445688910a4e 0x2ae04b8049002e) (w 0x7f43aa8d290009 0x149c0338a891026 0x2b9403e88dc800b 0x1bc05582d5000a))))) (q (q (q (q (w 0x14ec04c801b00be 0x2a41e980170092 0x6544a84005812e 0x1600280170002) (w 0x6e36a83350ddd 0x1bc0d5852713b1 0xa0a033c88f117e 0x22ec47440ab867a)) (q (w 0x19c20680ab0d2e 0x42407080170092 0x19e04b83d30132 0x5c055807d1199) (w 0xcf43dc407d8092 0x1f447488b106ee 0x5c04c806705aa 0x38404b83d30092))) (q (q (w 0x22e418d840c80cf 0x14070806712a2 0x5c024853b0036 0x1944f740058152) (w 0x1f60048d95128e 0x12ec30d8a1109ad 0x25444a184dd0e1e 0x403e83d3011a)) (q (w 0x2404b8d950092 0x28c4d8407d802e 0x254445d88b8811b 0x1f4070808d00ce) (w 0x10341d486970332 0x6c00482d3067a 0x12400283530a76 0x7f40234005802e)))) (q (q (q (w 0x92c16d810900be 0xbc4a981490086 0xb4c19e8193139e 0x25c6ca80490a76) (w 0x14ec00d80170012 0x132c00b8049000a 0x2ac4614005802e 0x263402e808711c2)) (q (w 0x12432b80170012 0x11e04b86c50e06 0xd741d487271a2d 0x2ac45f405d86a6) (w 0x1404070872711ba 0x11c1e9809900ba 0xcf402482d3012e 0x1c9c4a14047802e))) (q (q (w 0x12429d801b008e 0x23aa023c005002e 0x17c46789db0156 0x254c1e980430696) (w 0x64c6778999005e 0x14ec169833d081a 0x6c04b80170092 0x1400b80490a76)) (q (w 0x221c38d4005808e 0x5c26580048037 0x40ca8126800b 0x25c00280170012) (w 0x41c70c40018e4e 0x176265898c808f 0x19e00b80090002 0x5c04b80470009)))))) (q (q (q (q (q (w 0x25a000c00100ce 0x5c00489471c46 0x6841c888e080cf 0x26cc032806717f2) (w 0x400280170012 0x1404b84f1012e 0x2402e80018002 0x5c0008047002e)) (q (w 0xb02000c005012e 0x24265898d00d2 0x1c9c4744047802e 0x140008cbf0712) (w 0x1960238069012e 0x19e081853913b1 0x38445f873912ca 0x142df807300ee))) (q (q (w 0x25644c7809707a6 0x5c00084b31316 0x385c45f40698092 0x132c03481990e72) (w 0x19402380010092 0x12240034047802e 0x241c589b28093 0x19602380170002)) (q (w 0xc5404b84c90009 0x1603280470002 0x5c00084cb0421 0x2622000c005008e) (w 0x12140054005884a 0x5e28a80608017 0xe4000c00f0001 0x541518e2b04da)))) (q (q (q (w 0x1b742b8827704aa 0x55403d40158002 0x92c021804d048e 0x3f42a682d308c6) (w 0x9a01cc00105d2 0x40f940278a1a 0x18600081a8808f 0x19600784c71395)) (q (w 0x19400080fd00c1 0x130c60388e680c3 0x19cc10282af0aba 0x9b41c38649129e) (w 0x69c20b845303da 0x232c34b869f0456 0x1ac51889af002e 0x28bc4e6823101d2))) (q (q (w 0x184c0118047058a 0x265403980c70932 0x2f2011c0010ac6 0x19403080230ac6) (w 0x315c4e64023801e 0x131c032800f0046 0x8c00780848047 0xe4044824e808f)) (q (w 0x27201cc04715ca 0x8c01e8127197e 0x11c00489b115ca 0x12cc09340618072) (w 0x1844e780790012 0x11c01e8ae50072 0x8c02381950046 0xbca01cc7270047))))) (q (q (q (q (w 0xa42c5404785b2 0x8c38185ad00c6 0xc62014c00101fa 0x2b22030c41b15ba) (w 0x9a032c00103e2 0x40cb81bf062e 0xc740ff87b6804f 0xc541d687b30632)) (q (w 0x124c279804080d3 0x102406f874a8083 0x3b40f5406b81b2 0xba404f403b8076) (w 0xe44ca40778002 0x26c4eb4079801e 0x1e44e682e905a6 0xc544e2854d002a))) (q (q (w 0x1ccc000800f01fa 0x13140078023132a 0xea00ac00f130a 0x35ac125403b8002) (w 0x153416984630086 0x407e82e90076 0xd8c02f803480f3 0xba43be87ed026e)) (q (w 0xc8c0fe841b0002 0x42419f89af07a6 0x1044533804e806b 0xa42ee82eb0872) (w 0x1c0c2b885ad00c6 0x3f4174803b0046 0x165412440298002 0xc8c45581fd05a2)))) (q (q (q (w 0x26bc01a83d3034a 0x232c4e28029067e 0xba403b80790076 0x407e800f002a) (w 0xa626280a0802b 0x1cf418f8047054d 0x1b2c3be878313d2 0x68409b8001040a)) (q (w 0x27341c888e70202 0x265418b80730052 0x4465801f098a 0x175400e8ba08053) (w 0x540118029135e 0x334400784c5132a 0x3c01184c5132a 0xe443bd88e6803b))) (q (q (w 0x1cc0118727139a 0x3c102801d034e 0x114668401d802a 0x744d78039139a) (w 0x261400a83150046 0x3c4c280b9001e 0x1a014ce67003b 0x38a433a84e50c82)) (q (w 0x5f404982d70916 0x19400f81bd07b6 0x26bc2b882770baa 0x143400a801d020e) (w 0x3c0148995011e 0x2c1c003c001062e 0x1da201ac00f0046 0x123c15082b903fa)))))))) (q (q (q (q (q (q (q (w 0x35f40138c6d1156 0x271401a89cd0dae 0x2654286808f000e 0x41c4d781090052) (w 0x1e0078015003a 0x9e29c8df30129 0x1c465827705fe 0x1cc00e8107135e)) (q (w 0xa6000800f002a 0xc5401480451399 0x5400e8107135e 0x8c5838029801e) (w 0x66c2a94035801e 0x1c741b58c228073 0xc7403082d90c96 0x27a436b85710d9a))) (q (q (w 0x1df439989950056 0xd44e68039026e 0x1c4658029138a 0x740848107135e) (w 0x8c00a800f00e6 0x560008196800f 0x92c231804d00f5 0xec2a682d30086)) (q (w 0x136a00ec00101fa 0x3c003894f0002 0x239c0cc8066800f 0x4195846b082a) (w 0xae26380068053 0xce41e38c890b11 0x401187030466 0x195c0158090806b)))) (q (q (q (w 0x3ca01cc0070046 0x10e11d815f057a 0xe401580711305 0x142015c0070046) (w 0xd601a84ab1b12 0x400380130039 0x17a43938cee803b 0x8c2f0801d020e)) (q (w 0x76000802b000e 0x4c2a1803504c9 0x400e800701fa 0xae083802a806b) (w 0x1ccc4d64035806a 0x24011801d006a 0x10c03d401d800e 0x150c01d826508c6))) (q (q (w 0x400380fd0026 0x2400e805d0056 0x169c1e14013800e 0x4c003807f0046) (w 0x4c01187c30002 0x1e00380131c32 0x4e4d68cbf11c9 0x1e00084db000d)) (q (w 0x4456837b11d1 0x8e00081de803b 0x1fa015c0010471 0x419540358002) (w 0xee00082968073 0xc5a021c0010591 0x407640458002 0x13600080f4808f))))) (q (q (q (q (w 0xc12027c00105c9 0x406340518002 0x18e000830c80bb 0x57a032c001061d) (w 0x41a740678002 0x1e6000841480e3 0xd1a03ec0010625 0x41b0407f8002)) (q (w 0x21e0008366810b 0xdfa044c00109d1 0x4095408d8002 0x24600083e2811f) (w 0x71a049c0010461 0x422540958002 0x26600084ac812f 0x7e204dc00109a1))) (q (q (w 0x41b8409d8002 0x286000837a813f 0xbba00fc001003d 0x423540a38002) (w 0x2ae000820a8153 0xfa056c0010641 0x4174403f8002 0x2c600080e4815f)) (q (w 0x5ea059c00103c9 0x40c240b78002 0x4600080108173 0x62010c0010041) (w 0x408f40198002 0x600080308177 0x2612018c0af0151 0x7c01540bd820e)))) (q (q (q (w 0x2fe57289ca8057 0xea2060c00f1329 0xb600f81bd005a 0x12605a84830091) (w 0x23e04d808f00f5 0x11e023804d00f5 0x2bc16380b70491 0x2ce0598042816b)) (q (w 0x13c00c80bb011d 0x1340594019815e 0x114015404d80f6 0x13604d804c8057) (w 0x2dc30d8a310045 0x13e02e80af1422 0x24c03dc00f0149 0x1414241841c811f))) (q (q (w 0x12200bc0170a2a 0x1c5415486f9051a 0x1d400b87cf0122 0x640268e750006) (w 0x13c16980af00ba 0x29f4027809d0382 0x265438b80af011e 0x22403d800f130a)) (q (w 0xe003800f132a 0x96401e4017898e 0x1064001c003002e 0x25c25480b0802f) (w 0x17945fa4019806a 0x2874169853b007b 0x49c1e9856f0b62 0x2040ca89a51362)))))) (q (q (q (q (q (w 0xc5401a80090962 0x149c38b80070212 0x2872027c0170006 0xf4c2b785b1007a) (w 0x1c9c027403d800e 0x1b5400c8950809f 0x66206853b0d3a 0x271c4a68011136d)) (q (w 0x35c58040118032 0x23a4043810315f2 0x1e40cc83890742 0x12c40ca89b1024e) (w 0x253200cc0730012 0x4400c85d700e2 0xc00b80070012 0x463968727009e))) (q (q (w 0x5e00885770005 0x2c8200cc0110181 0xf4c52a88f10bca 0x12ba027c0070b62) (w 0xef403e86770746 0xfd41f980d708da 0x13c3be87ed0262 0x28445081a500de)) (q (w 0xac29c88bf11ba 0x14ec34d869d007a 0x424083840d05a6 0x264c01a80170e06) (w 0x26342d8800307a6 0x64008898b0012 0x278410f402b800e 0x19ca01ac0030022)))) (q (q (q (w 0xb0c15581cb1a82 0x4c406b809900ca 0x20cc116846d0346 0x1cc01a877d0fda) (w 0x1b5403c840d0332 0xf4c2d8802b1286 0x64004898d0ade 0x5c35980031326)) (q (w 0x1c9400380111316 0x462658003802e 0x5e003800f1346 0x6f400f812f1639) (w 0xa00cc2d3015e 0xe4689402b898a 0xac00787a0806b 0xdc05f402b8006))) (q (q (w 0x75201bc0030ab6 0x6fc21d83a90552 0xc54013805f1ce6 0xc447382d30e2e) (w 0x6600180191196 0x2bc00c8021129d 0x7da00cc02b001e 0x5f4000803b050a)) (q (w 0x2a2000c007008a 0x1aa400040218072 0x6f400f850d010a 0x1cc0134001800e) (w 0xac00180011196 0x3c473894f0032 0x9f4317801a803f 0x1c24301860d05da))))) (q (q (q (q (w 0x22ac06f815b02ba 0x1df42af8c01026e 0x26e43628cab10f6 0x1acc379894f0212) (w 0xac00b85631396 0xc03980011196 0x76200dc019001e 0x1a43a586910c1a)) (q (w 0x27a4204810d063a 0x1df41018835085a 0x6942af82290efe 0x1cc2e586b30212) (w 0x5ac3208412804f 0x122c16b81b50b0a 0x14d429880271156 0x1b1400b801b0a3a))) (q (q (w 0x158c4e5896d1372 0x2f44d780011196 0x253c001801f036e 0x3c01584b10032) (w 0x10b40c5401b800e 0x278425b868f079e 0x1dfc3be88350082 0x22ac03688230052)) (q (w 0x272c46581bf0d66 0x40c2b1803500f2 0x5c00188e70a72 0x26e400c802b0d8a) (w 0x8400d800f12da 0xc265801b0006 0x5e00789c48007 0xaa001c0110006)))) (q (q (q (w 0xc392800f006e 0x269c0c989a08007 0x460018007067a 0xc00cc00f1399) (w 0x7e05b89d68037 0x22c148402180ee 0x14c24f82350092 0x9b405a805b00ae)) (q (w 0x2bc026838f00ea 0x942b980ab05a6 0x1c24c801b0db2 0x841c881c10172) (w 0x96057801b011a 0xd7c2b2846f04f1 0x20d40208841104e 0x277c406880f13c2))) (q (q (w 0x9426640278a52 0x962ad800f138a 0x272c04f84a91c35 0x195c00d8733000e) (w 0x96012800f015e 0x39cc26284471309 0x66450b89af0202 0x23400a804b001a)) (q (w 0x253c4e28995015e 0xeb400d800f1346 0x360038003004a 0x3740ba806b0261) (w 0x1fb4347878713c2 0x69460785790fee 0x1d12014c10900de 0x1fcc6ab82e3092a))))))) (q (q (q (q (q (q (w 0x2ab43be8783079e 0x6944d189b90106 0x1c08488ab00de 0xcc05c804c8057) (w 0xc605784090e96 0xf3c0ed89e306c5 0xac06c80310a6e 0x26e402080290782)) (q (w 0x195c6e686050d66 0x20d400d810908f6 0x1c45589a3085a 0xae2a9801a8053) (w 0x37c1df83cf0061 0x303c60a8a1f01b2 0x1dfc3f7880d0262 0x2614084802b0052))) (q (q (w 0x373403784c5199a 0xb445588cb034a 0x265405780150096 0x3c4dc89a3129e) (w 0xeb4012800d0cae 0x6c1c580070036 0x92c1098046801b 0x103416980ad00aa)) (q (w 0x3419e80090a76 0x12a43518090802b 0x273c02e80430046 0xc017800d067a) (w 0xbc00a89c90e66 0x2ec03140158006 0xc006802f002a 0xfa00ac0031332)))) (q (q (q (w 0x3419e8e1b0952 0x7c021401b800e 0x29a00fc00d067a 0x9608488a9021e) (w 0x94050802711c9 0x8446481a709f2 0x145a8801b138e 0x26b44c9856f098e)) (q (w 0x64c0048011129a 0x5404a85ab067a 0x4600183ad001a 0x6c4d287331315) (w 0x2d2012c007002a 0x7417e89d703fa 0x35c556805f00de 0xf4c04a85ab003e))) (q (q (w 0x261c08480091362 0x69c006833d098e 0x2e4010801b119a 0x9423b801b12a2) (w 0x7a00ec733002a 0xb6466e40278742 0x2dc05a802303fa 0x1b2c006833d13ae)) (q (w 0x19c028814a8047 0x8e02380750046 0xef406b8cc51145 0x30543008aad0fda) (w 0xf4c2b7847b00de 0x28c01180268053 0xa4011c8a105a2 0x42404a85ab0d9e))))) (q (q (q (q (w 0x263419e84c712f2 0x2fc30286b30012 0x5400d800d0dca 0x28c450402789da) (w 0x5419e8199034a 0xd4c598402b801a 0x2784478801f0c66 0x1fbc3f684a910fa)) (q (w 0x16ac3678c150052 0x1acc1e9800d012a 0xac01380230c0a 0x25e405f88bf0212) (w 0x9400e8943131a 0x24263801b0042 0x3400a833d0dca 0x132c00a838b0022))) (q (q (w 0x1c044400d801a 0x2400c4011801a 0x26644a9808900b2 0x560068003000e) (w 0xbc00a80bb00fd 0x14a423340158006 0x253c47380198342 0x238200dc4b109ae)) (q (w 0x2403981070032 0x12c426b8b97001a 0x1cc00d800d0012 0x3c0088391001a) (w 0x131c08380048023 0x250c4ca8111131a 0xc00a800f0022 0x4600a838b001a)))) (q (q (q (w 0x1c00681070111 0x241cf89c48033 0x264c0448019135a 0x66003800d0022) (w 0x271400483990025 0x25344e48089001e 0xc00889930032 0x182008c007001a)) (q (w 0x18fc36b8c370d3e 0xc0078e0a8027 0x27a400940198022 0x253c05e89ae8027) (w 0x1df200dc00d0996 0x18742f88d7d0026 0x239c33988cb13ae 0x9c400581090002))) (q (q (w 0x18fc0e2894f0722 0x14007801b0012 0xc0068073098a 0x62002c0110032) (w 0x5a002c0050716 0x1600880050996 0x17142dc80091335 0x2e003800d1796)) (q (w 0x3400380890181 0x4400785548023 0xefc0344011800a 0x198c1fa83f7079e) (w 0x4e006800b056e 0x349c21481cf04f9 0x27a439e87f30026 0x1dfc3be87830082)))))) (q (q (w 0x424039800b0be2 0x253c6668553001a 0x232c02589a31372 0x273426289850002) (w 0xc00780050022 0x27341c58007001a 0x252000c003001e 0x2400286570bae)) (w 0xe00680070002 0x400184cb0029 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h12 h28 h36 h64 h81 h95 h96 h106 h108 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z272 u5 5),Z3879,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),Z2046,(R u57 Z2919 57)⟩,⟨⟨(R u12 Z518 12),Z4011,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1319,Z2358,(R u121 Z3150 121)⟩,⟨⟨Z728,Z4128,Z728,Z728⟩,(R u96 (R u95 Z1580 95) 96),Z2580,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u37 Z1906 37),Z2797⟩,⟨⟨Z332,Z3909,Z332,Z332⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z557,Z4033,Z557,Z557⟩,(R (R Z1366 u28 28) u31 31),Z2385,(R Z3258 u128 128)⟩,⟨⟨(R u12 Z784 12),Z4144,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u96 (R u95 Z1635 95) 96),Z2642,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3789,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1028,Z1957,Z2838⟩,⟨⟨(R u1 Z411 1),Z3953,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1216 96),(R u108 Z2206 108),(R u57 Z3003 57)⟩,⟨⟨Z622,Z4055,Z622,Z622⟩,(R u21 Z1467 21),Z2414,Z3321⟩,⟨⟨(R Z825 u76 76),Z4160,(R Z825 u76 76),(R Z825 u76 76)⟩,(R u36 Z1728 36),Z2658,Z3548⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3830,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z2875⟩,⟨⟨(R u12 Z471 12),Z3974,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u57 Z1248 57),(R u101 Z2304 101),(R u121 Z3041 121)⟩,⟨⟨Z689,Z4089,Z689,Z689⟩,(R u96 Z1527 96),(R u64 Z2445 64),Z3384⟩,⟨Z921,Z1811,Z2684,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u37 (R Z1888 u5 5) 37),Z2768⟩,⟨⟨Z288,Z3886,Z288,Z288⟩,(R u85 Z1110 85),Z2053,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z522 12),Z4018,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1331,(R u106 Z2366 106),Z3183⟩,⟨⟨(R Z747 u31 31),Z4132,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u96 (R u95 Z1585 95) 96),(R Z2589 u122 122),Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R u37 Z1913 37),Z2802⟩,⟨⟨(R Z352 u69 69),Z3914,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u95 (R u85 Z1169 85) 95),(R u108 (R u106 Z2156 106) 108),(R u121 Z2944 121)⟩,⟨⟨(R Z563 u76 76),Z4040,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1391,Z2389,(R u64 Z3269 64)⟩,⟨⟨Z792,Z4148,Z792,Z792⟩,(R (R u96 Z1658 96) u128 128),Z2646,Z3509⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,(R u37 Z1961 37),Z2842⟩,⟨⟨(R u65 Z434 65),Z3957,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u108 Z2255 108),(R u57 Z3013 57)⟩,⟨⟨Z645,Z4059,Z645,Z645⟩,(R u85 Z1481 85),Z2418,Z3325⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4164,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u106 Z1758 106),Z2662,Z3568⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3858,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z2888⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,(R u121 Z1271 121),(R u101 Z2322 101),(R u108 Z3086 108)⟩,⟨⟨Z701,Z4095,Z701,Z701⟩,Z1533,(R u108 Z2468 108),Z3390⟩,⟨Z925,(R u36 Z1822 36),(R Z2694 u100 100),Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,Z967,(R u101 Z1892 101),Z2777⟩,⟨⟨(R Z294 u69 69),Z3897,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1129,Z2064,(R u57 Z2927 57)⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,(R Z1339 u122 122),Z2370,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u95 Z753 95),Z4136,(R u95 Z753 95),(R u95 Z753 95)⟩,(R u96 (R u95 Z1589 95) 96),Z2594,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1011 u28 28),(R u101 Z1933 101),Z2811⟩,⟨⟨Z400,Z3940,Z400,Z400⟩,Z1188,Z2170,(R u57 Z2950 57)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4044,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,(R u96 Z1425 96),Z2394,(R u64 Z3276 64)⟩,⟨⟨Z807,Z4152,Z807,Z807⟩,(R u37 (R u1 Z1677 1) 37),(R u36 Z2650 36),Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,(R u37 Z1971 37),Z2855⟩,⟨⟨(R u65 Z446 65),Z3961,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1225 96),(R u37 Z2278 37),(R u121 Z3027 121)⟩,⟨⟨(R Z670 u69 69),Z4063,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),Z2426,Z3335⟩,⟨Z897,(R u36 Z1771 36),(R u36 Z2666 36),Z3574⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3862,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1077 21),(R u36 Z2022 36),(R Z2907 u128 128)⟩,⟨⟨(R u106 Z503 106),Z3985,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1282 u81 81),Z2333,Z3105⟩,⟨⟨Z712,Z4099,Z712,Z712⟩,(R u96 Z1539 96),(R u121 Z2516 121),Z3408⟩,⟨Z929,(R (R u36 Z1840 36) u44 44),(R Z2699 u100 100),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u101 Z1898 101),Z2793⟩,⟨⟨Z305,Z3902,Z305,Z305⟩,(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z2936 121)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R (R Z1362 u28 28) u31 31),(R u106 Z2374 106),(R u64 Z3219 64)⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,(R u95 Z1598 95),Z2618,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1017,(R u101 Z1937 101),Z2824⟩,⟨⟨Z404,Z3945,Z404,Z404⟩,Z1201,(R Z2194 u44 44),Z2999⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4048,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R u96 Z1433 96),Z2401,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨(R u96 Z817 96),Z4156,(R u96 Z817 96),(R u96 Z817 96)⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3822,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1049 21),(R u101 Z1986 101),(R u64 Z2861 64)⟩,⟨⟨(R u12 Z460 12),Z3968,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1235,(R u37 Z2290 37),(R u121 Z3037 121)⟩,⟨⟨Z681,Z4085,Z681,Z681⟩,Z1517,Z2434,Z3341⟩,⟨Z902,Z1785,Z2677,Z3579⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3868,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u21 Z1083 21),(R u36 Z2029 36),(R u57 Z2914 57)⟩,⟨⟨(R u12 Z513 12),Z4001,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1311 u28 28),Z2345,(R u121 Z3137 121)⟩,⟨⟨Z721,Z4124,Z721,Z721⟩,Z1543,Z2562,Z3425⟩,⟨(R Z933 u81 81),(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u37 Z1880 37),Z2753⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,(R u85 Z1107 85),Z2047,(R u57 Z2920 57)⟩,⟨⟨(R u12 Z519 12),Z4013,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1325,Z2359,Z3158⟩,⟨⟨Z742,Z4129,Z742,Z742⟩,(R u96 (R u95 Z1582 95) 96),Z2583,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z983 u81 81),(R u37 Z1908 37),Z2798⟩,⟨⟨Z333,Z3910,Z333,Z333⟩,(R u95 (R u85 Z1166 85) 95),(R u108 (R u106 Z2144 106) 108),(R u121 Z2941 121)⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,(R Z1367 u31 31),Z2386,(R u64 Z3265 64)⟩,⟨⟨Z786,Z4145,Z786,Z786⟩,(R u96 (R u95 Z1637 95) 96),Z2643,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3791,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,Z1958,Z2839⟩,⟨⟨(R u1 Z415 1),Z3954,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1217 96),Z2222,(R u57 Z3010 57)⟩,⟨⟨Z634,Z4056,Z634,Z634⟩,(R Z1470 u31 31),Z2415,Z3322⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1731,(R u36 Z2659 36),Z3551⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3832,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R u64 Z2879 64)⟩,⟨⟨(R u12 Z473 12),Z3976,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3050⟩,⟨⟨Z694,Z4090,Z694,Z694⟩,(R u96 Z1529 96),(R u64 Z2449 64),Z3385⟩,⟨Z922,(R Z1813 u100 100),Z2686,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R u101 Z1889 101),Z2770⟩,⟨⟨Z289,Z3887,Z289,Z289⟩,(R u85 Z1111 85),Z2057,(R u57 Z2924 57)⟩,⟨⟨Z525,Z4020,Z525,Z525⟩,(R Z1336 u122 122),(R u106 Z2367 106),Z3204⟩,⟨⟨(R Z748 u31 31),Z4133,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u96 (R u95 Z1586 95) 96),(R Z2591 u122 122),Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u37 Z1915 37),Z2803⟩,⟨⟨Z353,Z3915,Z353,Z353⟩,(R u95 (R u85 Z1170 85) 95),(R u108 (R u106 Z2158 106) 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z566 12),Z4041,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u96 Z1421 96),Z2390,(R u64 Z3270 64)⟩,⟨⟨(R u12 Z795 12),Z4149,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1659,Z2647,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u37 Z1962 37),Z2849⟩,⟨⟨(R u65 Z437 65),Z3958,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1221,(R u108 (R u106 Z2261 106) 108),(R u57 Z3014 57)⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,(R u95 (R u85 Z1484 85) 95),Z2420,Z3327⟩,⟨⟨Z883,Z4165,Z883,Z883⟩,(R Z1761 u100 100),(R u36 Z2663 36),Z3569⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3859,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1073 85),Z2009,Z2889⟩,⟨⟨(R u106 Z492 106),Z3980,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1274 121),Z2325,(R u108 Z3088 108)⟩,⟨⟨Z706,Z4096,Z706,Z706⟩,Z1536,(R Z2485 u128 128),Z3399⟩,⟨Z926,(R u36 Z1828 36),(R Z2696 u100 100),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,(R u101 Z1894 101),Z2790⟩,⟨⟨(R Z296 u69 69),Z3898,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z532,Z4026,Z532,Z532⟩,(R Z1340 u122 122),Z2371,(R Z3209 u122 122)⟩,⟨⟨Z759,Z4137,Z759,Z759⟩,(R u95 Z1591 95),Z2615,Z3460⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,(R Z1013 u28 28),(R u101 Z1934 101),Z2812⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,Z1189,(R Z2191 u44 44),(R u57 Z2951 57)⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4045,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,(R u96 Z1427 96),Z2395,(R u64 Z3278 64)⟩,⟨⟨(R u96 Z811 96),Z4153,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u37 (R u1 Z1678 1) 37),Z2651,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R u37 Z1972 37),Z2856⟩,⟨⟨(R u65 Z449 65),Z3963,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1226 96),(R u37 Z2284 37),(R u121 Z3028 121)⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,Z1500,Z2427,Z3337⟩,⟨Z898,(R u36 Z1773 36),(R u36 Z2667 36),Z3575⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3863,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u21 Z1078 21),(R u36 Z2023 36),(R Z2909 u128 128)⟩,⟨⟨(R u106 Z504 106),Z3990,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1288,Z2339,(R u57 Z3106 57)⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,(R u96 Z1540 96),(R Z2537 u81 81),Z3410⟩,⟨(R Z930 u81 81),(R (R u36 Z1842 36) u44 44),Z2700,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3746,(R u1 Z40 1),(R u1 Z40 1)⟩,Z972,(R u101 Z1901 101),Z2794⟩,⟨⟨(R Z323 u5 5),Z3904,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1145 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z2937 121)⟩,⟨⟨Z554,Z4030,Z554,Z554⟩,(R (R Z1363 u28 28) u31 31),Z2375,(R Z3237 u31 31)⟩,⟨⟨(R u12 Z778 12),Z4141,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u95 Z1605 95),Z2619,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1018,(R u101 Z1938 101),Z2829⟩,⟨⟨Z405,Z3948,Z405,Z405⟩,(R Z1206 u32 32),(R Z2195 u44 44),(R u57 Z3000 57)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1435,Z2408,Z3317⟩,⟨⟨Z818,Z4157,Z818,Z818⟩,(R u101 (R u65 Z1704 65) 101),(R u36 Z2655 36),Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R u101 Z1987 101),(R u64 Z2867 64)⟩,⟨⟨(R u12 Z462 12),Z3971,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1239 57),(R u37 Z2291 37),(R u121 Z3038 121)⟩,⟨⟨Z683,Z4086,Z683,Z683⟩,Z1518,Z2435,Z3372⟩,⟨Z903,Z1791,Z2678,Z3593⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3873,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u21 Z1086 21),(R u36 Z2030 36),(R u57 Z2916 57)⟩,⟨⟨(R u12 Z515 12),Z4003,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1312 u28 28),Z2349,(R u121 Z3138 121)⟩,⟨⟨Z722,Z4125,Z722,Z722⟩,Z1544,Z2563,Z3427⟩,⟨(R Z934 u81 81),(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u37 Z1882 37),Z2764⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,(R u85 Z1108 85),Z2051,(R u57 Z2921 57)⟩,⟨⟨(R u12 Z520 12),Z4015,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1326,(R u106 Z2361 106),(R u64 Z3162 64)⟩,⟨⟨(R Z745 u31 31),Z4130,(R Z745 u31 31),(R Z745 u31 31)⟩,(R u96 (R u95 Z1583 95) 96),Z2586,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R u37 Z1910 37),Z2799⟩,⟨⟨Z334,Z3911,Z334,Z334⟩,(R u85 Z1167 85),(R u108 (R u106 Z2145 106) 108),(R u121 Z2942 121)⟩,⟨⟨(R Z559 u76 76),Z4036,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u95 Z1372 95),Z2387,(R u64 Z3266 64)⟩,⟨⟨(R u12 Z788 12),Z4146,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u96 (R u95 Z1638 95) 96),Z2644,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1030,(R u37 Z1959 37),Z2840⟩,⟨⟨(R u1 Z424 1),Z3955,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1218,(R u108 (R u106 Z2250 106) 108),(R u57 Z3011 57)⟩,⟨⟨(R Z643 u5 5),Z4057,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u95 (R u85 Z1475 85) 95),Z2416,Z3323⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4162,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1737 u42 42),Z2660,Z3563⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3835,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z2882⟩,⟨⟨Z476,Z3977,Z476,Z476⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3052⟩,⟨⟨Z695,Z4092,Z695,Z695⟩,(R u96 Z1530 96),(R Z2457 u44 44),Z3386⟩,⟨Z923,(R Z1814 u100 100),Z2688,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,(R u101 Z1890 101),Z2771⟩,⟨⟨Z290,Z3888,Z290,Z290⟩,(R u85 Z1112 85),(R Z2059 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z528,Z4021,Z528,Z528⟩,(R Z1337 u122 122),(R u106 Z2368 106),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z749 u31 31),Z4134,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u96 (R u95 Z1587 95) 96),(R Z2592 u122 122),Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,Z1931,Z2804⟩,⟨⟨Z373,Z3916,Z373,Z373⟩,(R u85 Z1171 85),(R u106 Z2161 106),(R u57 Z2947 57)⟩,⟨⟨(R u12 Z576 12),Z4042,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1422,Z2391,(R u64 Z3272 64)⟩,⟨⟨Z805,Z4150,Z805,Z805⟩,(R u37 (R u1 Z1666 1) 37),Z2648,Z3514⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u37 Z1969 37),Z2850⟩,⟨⟨(R u65 Z440 65),Z3959,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1222 96),(R u108 (R (R Z2274 u76 76) u100 100) 108),(R u57 Z3015 57)⟩,⟨⟨Z648,Z4061,Z648,Z648⟩,(R u95 (R u85 Z1487 85) 95),Z2421,Z3328⟩,⟨⟨Z894,Z4166,Z894,Z894⟩,Z1765,(R u36 Z2664 36),Z3570⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3860,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,Z2897⟩,⟨⟨(R u106 Z495 106),Z3981,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1277 121),Z2329,(R u108 Z3098 108)⟩,⟨⟨Z708,Z4097,Z708,Z708⟩,(R u96 Z1537 96),Z2488,Z3401⟩,⟨Z927,(R u36 Z1831 36),(R Z2697 u100 100),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 Z1895 101),Z2791⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1132 21),(R u57 Z2080 57),(R u57 Z2929 57)⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,Z1341,(R u106 Z2372 106),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u95 Z767 95),Z4138,(R u95 Z767 95),(R u95 Z767 95)⟩,(R u95 Z1596 95),Z2616,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1014 u28 28),(R u101 Z1935 101),Z2813⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,Z1194,(R Z2192 u44 44),(R u57 Z2953 57)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4046,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1429,Z2399,(R u64 Z3281 64)⟩,⟨⟨Z812,Z4154,Z812,Z812⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1046 21),(R u37 Z1974 37),Z2858⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,Z1227,(R u37 Z2285 37),(R u121 Z3029 121)⟩,⟨⟨Z674,Z4083,Z674,Z674⟩,Z1506,Z2430,Z3339⟩,⟨Z899,(R u36 Z1774 36),Z2674,Z3577⟩⟩,⟨⟨⟨Z173,Z3864,Z173,Z173⟩,(R u21 Z1079 21),(R u36 Z2024 36),(R Z2910 u128 128)⟩,⟨⟨(R u106 Z505 106),Z3997,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1309 u28 28),Z2343,(R u57 Z3111 57)⟩,⟨⟨Z719,Z4101,Z719,Z719⟩,(R u96 Z1541 96),Z2541,Z3417⟩,⟨(R Z931 u81 81),(R (R u36 Z1843 36) u44 44),(R u37 (R u21 Z2710 21) 37),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨(R Z326 u5 5),Z3905,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2938 121)⟩,⟨⟨Z555,Z4031,Z555,Z555⟩,(R (R Z1364 u28 28) u31 31),Z2382,(R u95 Z3252 95)⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,(R u96 (R u95 Z1633 95) 96),Z2630,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1019,(R u101 Z1939 101),Z2830⟩,⟨⟨Z406,Z3951,Z406,Z406⟩,(R u96 Z1213 96),(R u108 Z2201 108),(R u57 Z3001 57)⟩,⟨⟨Z619,Z4051,Z619,Z619⟩,(R u96 Z1438 96),Z2411,Z3318⟩,⟨⟨(R u96 Z819 96),Z4158,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1712,Z2656,Z3546⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,(R u21 Z1052 21),(R u101 Z1988 101),(R u64 Z2868 64)⟩,⟨⟨Z465,Z3972,Z465,Z465⟩,(R u57 Z1242 57),(R u37 Z2296 37),(R u121 Z3039 121)⟩,⟨⟨Z684,Z4087,Z684,Z684⟩,Z1519,(R u64 Z2438 64),Z3375⟩,⟨Z904,Z1808,Z2680,Z3604⟩⟩,⟨⟨⟨Z262,Z3874,Z262,Z262⟩,(R u85 Z1103 85),Z2035,(R u57 Z2917 57)⟩,⟨⟨(R u12 Z516 12),Z4006,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1314 u28 28),(R Z2354 u42 42),(R u121 Z3143 121)⟩,⟨⟨Z723,Z4126,Z723,Z723⟩,Z1545,Z2565,Z3432⟩,⟨Z936,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,(R u37 Z1885 37),Z2765⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,(R u85 Z1109 85),Z2052,(R u57 Z2922 57)⟩,⟨⟨(R u12 Z521 12),Z4017,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1328,(R u106 Z2362 106),(R u64 Z3173 64)⟩,⟨⟨Z746,Z4131,Z746,Z746⟩,(R u96 (R u95 Z1584 95) 96),(R Z2588 u122 122),Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R u37 Z1911 37),Z2800⟩,⟨⟨Z335,Z3913,Z335,Z335⟩,(R u85 Z1168 85),(R u108 (R u106 Z2154 106) 108),(R u121 Z2943 121)⟩,⟨⟨(R Z561 u76 76),Z4037,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u95 Z1384 95),Z2388,(R u64 Z3267 64)⟩,⟨⟨(R u12 Z790 12),Z4147,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u96 Z1643 96),Z2645,Z3508⟩⟩,⟨⟨⟨Z113,Z3810,Z113,Z113⟩,Z1031,(R u37 Z1960 37),Z2841⟩,⟨⟨Z429,Z3956,Z429,Z429⟩,(R u96 Z1219 96),(R u108 (R u106 Z2252 106) 108),(R u57 Z3012 57)⟩,⟨⟨(R Z644 u5 5),Z4058,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1478 85),Z2417,Z3324⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4163,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u106 Z1755 106),(R u36 Z2661 36),Z3564⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3854,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1066 85),(R u101 Z1999 101),Z2886⟩,⟨⟨(R Z484 u42 42),Z3978,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1268 121),(R u101 Z2320 101),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z697,Z4093,Z697,Z697⟩,Z1532,(R u108 Z2466 108),Z3388⟩,⟨Z924,(R u36 Z1819 36),Z2691,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3721,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z962,(R u101 Z1891 101),Z2776⟩,⟨⟨Z293,Z3896,Z293,Z293⟩,Z1128,(R Z2060 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z530,Z4024,Z530,Z530⟩,(R Z1338 u122 122),Z2369,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z750 u31 31),Z4135,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u96 (R u95 Z1588 95) 96),(R Z2593 u122 122),Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R u101 Z1932 101),Z2806⟩,⟨⟨Z375,Z3917,Z375,Z375⟩,Z1182,(R (R u106 Z2168 106) u122 122),(R u57 Z2948 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4043,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1424,Z2392,(R u64 Z3275 64)⟩,⟨⟨(R u96 Z806 96),Z4151,(R u96 Z806 96),(R u96 Z806 96)⟩,(R u37 (R u1 Z1672 1) 37),Z2649,Z3515⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u37 Z1970 37),Z2851⟩,⟨⟨(R u65 Z443 65),Z3960,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1223 96),Z2276,(R u121 Z3026 121)⟩,⟨⟨(R Z665 u69 69),Z4062,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1490 85),Z2425,Z3331⟩,⟨⟨Z896,Z4167,Z896,Z896⟩,(R u36 Z1770 36),Z2665,Z3572⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3861,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1076,(R u36 Z2016 36),(R Z2906 u128 128)⟩,⟨⟨Z502,Z3983,Z502,Z502⟩,(R u121 Z1280 121),Z2332,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z710,Z4098,Z710,Z710⟩,(R u96 Z1538 96),(R u57 Z2490 57),Z3403⟩,⟨Z928,(R (R u36 Z1839 36) u44 44),(R Z2698 u100 100),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u101 Z1896 101),Z2792⟩,⟨⟨Z300,Z3901,Z300,Z300⟩,(R u21 Z1133 21),(R Z2086 u42 42),(R u121 Z2935 121)⟩,⟨⟨Z550,Z4028,Z550,Z550⟩,Z1355,(R u106 Z2373 106),Z3211⟩,⟨⟨Z772,Z4139,Z772,Z772⟩,(R u95 Z1597 95),Z2617,Z3465⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),(R u101 Z1936 101),Z2823⟩,⟨⟨Z403,Z3944,Z403,Z403⟩,Z1195,(R Z2193 u44 44),(R u57 Z2955 57)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4047,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u96 Z1431 96),Z2400,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R u96 Z813 96),Z4155,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u101 (R u65 Z1698 65) 101),(R u36 Z2653 36),Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1048 21),(R u101 Z1985 101),Z2859⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R u96 Z1228 96),(R u37 Z2287 37),(R u121 Z3036 121)⟩,⟨⟨Z677,Z4084,Z677,Z677⟩,Z1507,Z2432,Z3340⟩,⟨Z901,(R u36 Z1775 36),Z2675,Z3578⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,(R u21 Z1080 21),(R u36 Z2028 36),(R Z2911 u128 128)⟩,⟨⟨Z512,Z3999,Z512,Z512⟩,(R Z1310 u28 28),Z2344,(R u121 Z3132 121)⟩,⟨⟨Z720,Z4102,Z720,Z720⟩,(R u96 Z1542 96),Z2560,Z3424⟩,⟨(R Z932 u81 81),(R (R u36 Z1844 36) u44 44),(R u37 (R u21 Z2716 21) 37),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,Z981,Z1905,Z2796⟩,⟨⟨Z331,Z3908,Z331,Z331⟩,(R u95 (R u85 Z1157 85) 95),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,(R Z1365 u28 28),Z2383,(R u95 Z3257 95)⟩,⟨⟨(R u12 Z782 12),Z4143,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u96 (R u95 Z1634 95) 96),Z2641,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1024,(R u101 Z1941 101),Z2837⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u108 Z2205 108),(R u57 Z3002 57)⟩,⟨⟨Z621,Z4052,Z621,Z621⟩,(R Z1444 u76 76),Z2412,Z3319⟩,⟨⟨(R u96 Z823 96),Z4159,(R u96 Z823 96),(R u96 Z823 96)⟩,(R u36 Z1724 36),(R u36 Z2657 36),Z3547⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u64 Z2874 64)⟩,⟨⟨(R u12 Z470 12),Z3973,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u57 Z1245 57),Z2299,(R u121 Z3040 121)⟩,⟨⟨Z688,Z4088,Z688,Z688⟩,(R Z1526 u32 32),(R u64 Z2443 64),Z3382⟩,⟨Z920,Z1810,Z2682,Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3875,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),Z2045,(R u57 Z2918 57)⟩,⟨⟨(R u12 Z517 12),Z4009,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1317,(R u106 Z2356 106),(R u121 Z3144 121)⟩,⟨⟨Z724,Z4127,Z724,Z724⟩,Z1546,Z2567,Z3433⟩,⟨Z941,(R u37 Z1878 37),(R u101 (R u85 Z2745 85) 101),Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
