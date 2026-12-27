import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1597603) (lf 548869) (lf 548869)) (lf 12819243183) (lf 114912724066449) (lf 974951)) (node (node (lf 17043571204103) (lf 117660629778496) (lf 17043571204103) (lf 17043571204103)) (lf 4228358203) (lf 119311441764553) (lf 3260675)) (node (node (lf 981886983952629915) (lf 16913358972) (lf 981886983952629915) (lf 981886983952629915)) (lf 680003) (lf 123710025162911) (lf 3375433)) (node (lf 30239724216359) (lf 972891882211819716) (lf 68726792429645) (lf 3383707))) (node (node (node (lf 565253) (lf 16643981347) (lf 565253) (lf 565253)) (lf 106114751783057) (lf 14295916691) (lf 2040054)) (node (node (lf 434195) (lf 15301640259) (lf 434195) (lf 434195)) (lf 35738221912093) (lf 14967087323) (lf 3408153)) (node (lf 10671546511) (lf 117111478853765) (lf 1013431976714764496) (lf 3473749)) (node (lf 8486322024707295297670) (lf 1695939) (lf 16040714415) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 3959873587) (lf 103366625961301253300994070) (lf 68727732019293)) (node (node (lf 5838659591) (lf 136352864600136) (lf 5838659591) (lf 5838659591)) (lf 139100905906333) (lf 123709890978005) (lf 3457321)) (node (lf 319523) (lf 56630687883271) (lf 1062975421309026468) (lf 3457381)) (node (lf 483375) (lf 14832738501) (lf 974931) (lf 123155772080156))) (node (node (node (lf 4899282953) (lf 105565330604086) (lf 4899282953) (lf 4899282953)) (lf 103366241173668) (lf 5973401685) (lf 1024121)) (node (node (lf 188425) (lf 125359358771296) (lf 188425) (lf 188425)) (lf 106115691372703) (lf 8265136760400524181660) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 8486466157489704943750) (lf 57731273498665) (lf 3359091)) (node (lf 11879686309) (lf 14966972559) (lf 1859763) (lf 117658348077086)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 14027399313) (lf 7986798647)) (node (node (lf 927828394321764486) (lf 12885778496) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819341499) (lf 136903762043081) (lf 3416479)) (node (lf 12684861595) (lf 1728707) (lf 1008928926708973726) (lf 3490121)) (node (lf 56628540137479) (lf 972891882211819656) (lf 15906676909) (lf 3211649))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 11879686313) (lf 1744981) (lf 2056315)) (node (node (lf 696349) (lf 1925187) (lf 696349) (lf 696349)) (lf 139101174472891) (lf 14698569883) (lf 3522841)) (node (lf 15100797085) (lf 125907840311429) (lf 8634112179769926238370) (lf 3473751)) (node (lf 26940786663433) (lf 1925339) (lf 16040960177) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 103367511432038389123694614) (lf 139105067049149)) (node (node (lf 47830836371463) (lf 125358553464916) (lf 47830836371463) (lf 47830836371463)) (lf 4362592315) (lf 121510733455517) (lf 3244331)) (node (lf 1368227) (lf 118211393167559) (lf 108203214782563847118798886) (lf 3408231)) (node (lf 1925293) (lf 15906480269) (lf 811091) (lf 136349911810076))) (node (node (node (lf 110512261111943) (lf 116560447045686) (lf 110512261111943) (lf 110512261111943)) (lf 11437260579116744491030) (lf 66526426882121) (lf 991297)) (node (node (lf 17044376608787) (lf 136354475212896) (lf 17044376608787) (lf 17044376608787)) (lf 864796144299262110) (lf 53332690001999) (lf 3375425)) (node (lf 125905692598437) (lf 99135164195684672269221896) (lf 66527500738633) (lf 3539315)) (node (lf 11611185293) (lf 53331750412305) (lf 8121131109) (lf 15771877406)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 5839167571) (lf 16712130743)) (node (node (lf 221203) (lf 13422362691) (lf 221203) (lf 221203)) (lf 12819325083) (lf 136904298930377) (lf 3383707)) (node (lf 990895282651873420) (lf 55531042054213) (lf 1843297) (lf 3293515)) (node (lf 127005338443943) (lf 745549) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 106114751733905) (lf 990910679573217476) (lf 1007707)) (node (node (lf 3557007365) (lf 16912449603) (lf 3557007365) (lf 3557007365)) (lf 106115557138605) (lf 53332555817045) (lf 3359007)) (node (lf 12953297041) (lf 8412670170696942895236) (lf 107598678058756990325784612) (lf 3318163)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 130857723101360) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 6863008549520194945170) (lf 9076798002144061571222) (lf 139104999932092)) (node (node (lf 118208171532435) (lf 136353669906516) (lf 118208171532435) (lf 118208171532435)) (lf 4362592287) (lf 123709890928797) (lf 3375413)) (node (lf 29140078370853) (lf 118210990497927) (lf 1108016365720846534) (lf 3539303)) (node (lf 1532067) (lf 7449731143) (lf 2056439) (lf 92369580261406))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 11437512784544503480342) (lf 6510288981) (lf 8389402689)) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1441187619047702576) (lf 6510338079) (lf 3547567)) (node (lf 99517413499013) (lf 114912455614661) (lf 893035) (lf 3449251)) (node (lf 8707709976289488437388) (lf 12396576851988690042896) (lf 8389566549) (lf 11275624488)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 35737416572945) (lf 5839151123) (lf 1117028512710705334)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 9224227824150620029082) (lf 1117015867454554312) (lf 3293455)) (node (lf 86441664369572064459407374) (lf 117111747322053) (lf 15101321437) (lf 3293521)) (node (lf 127005875364007) (lf 1695949) (lf 7449927727) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 7084346957107568115856) (lf 120960776315076) (lf 16980598971)) (node (node (lf 5838659603) (lf 123158724870216) (lf 5838659603) (lf 5838659603)) (lf 139101174472861) (lf 68725987057749) (lf 3309861)) (node (lf 105563720745104) (lf 56630687899719) (lf 130307497435301) (lf 3514795)) (node (lf 792726454291169416) (lf 100344827939109294114897932) (lf 974965) (lf 13087506460))) (node (node (node (lf 2751537157) (lf 12080472116) (lf 2751537157) (lf 2751537157)) (lf 103915996995749) (lf 1777753) (lf 909375)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 4228309023) (lf 139103053717709) (lf 3359031)) (node (lf 55528088969221) (lf 127008023044231) (lf 1108016365720617126) (lf 3244399)) (node (lf 4094042157) (lf 16040730831) (lf 2056419) (lf 10603749406))) (node (node (node (lf 42333143965709) (lf 12885450816) (lf 42333143965709) (lf 42333143965709)) (lf 1107989974220161174) (lf 6510288969) (lf 3187075)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 106115624304816) (lf 6376054815) (lf 3342661)) (node (lf 8412490009117514285188) (lf 119311039013061) (lf 1958123) (lf 3187075)) (node (lf 7449485359) (lf 15101206735) (lf 991351) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362659) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 15101206733) (lf 974935)) (node (node (lf 9961593105863934074886) (lf 123158187999296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094124083) (lf 136903762043093) (lf 3293443)) (node (node (lf 981886983818403986) (lf 138555109113976) (lf 981886983818403986) (lf 981886983818403986)) (lf 811075) (lf 123710025097375) (lf 3408201)) (node (lf 30239321546759) (lf 7969930299079227113608) (lf 13429788191944845393964) (lf 3441023))) (node (node (node (lf 11074084997) (lf 16644333688) (lf 11074084997) (lf 11074084997)) (lf 12953460911) (lf 14698602707) (lf 16712122584)) (node (node (lf 696339) (lf 15302418532) (lf 696339) (lf 696339)) (lf 68723570810925) (lf 14832853203) (lf 3424537)) (node (lf 8191210140077751713934) (lf 125907571875973) (lf 1859683) (lf 3490133)) (node (lf 1384489) (lf 1794255) (lf 131407143362735) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 3691405331) (lf 103367511432038939215151126) (lf 8389501021)) (node (node (lf 5838921751) (lf 138551887888456) (lf 5838921751) (lf 5838921751)) (lf 7084401006900703232156) (lf 139103322218715) (lf 3506473)) (node (lf 417827) (lf 98530627489893313900199942) (lf 129757741613220) (lf 3506533)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 974899) (lf 125354795368476))) (node (node (node (lf 79791760605864921497911300) (lf 12214362166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12617949348) (lf 53332287348809) (lf 1024097)) (node (node (lf 5972877321) (lf 126458870415456) (lf 5972877321) (lf 5972877321)) (lf 106115691307167) (lf 9298167940976811278492) (lf 3391803)) (node (lf 88255274414894044026257412) (lf 1646665) (lf 66527500755017) (lf 3391859)) (node (lf 12685025453) (lf 8781650092566125265038) (lf 1728691) (lf 123155906297886)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 15101206673) (lf 7986667575)) (node (node (lf 11879456905) (lf 15772155968) (lf 11879456905) (lf 11879456905)) (lf 12685107379) (lf 123709622493385) (lf 3482023)) (node (lf 14832345243) (lf 1859779) (lf 1008928926708908190) (lf 3539273)) (node (lf 88859811084653856798556166) (lf 972891882211803272) (lf 16980484301) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 102762974726248130400632900) (lf 1024123)) (node (node (lf 434181) (lf 1597547) (lf 434181) (lf 434181)) (lf 103916399665309) (lf 16846119067) (lf 3244315)) (node (lf 12953313425) (lf 125908377182341) (lf 1876069) (lf 3490135)) (node (lf 10920940892388331929636) (lf 1053962173398220994) (lf 15906513073) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 12550856883) (lf 122609976533143) (lf 139104127525053)) (node (node (lf 47832447049751) (lf 126458065109076) (lf 47832447049751) (lf 47832447049751)) (lf 35738356211743) (lf 139103053766813) (lf 3309867)) (node (lf 1466531) (lf 127007486189767) (lf 108203214755541699262988326) (lf 3424615)) (node (lf 1433763) (lf 1695823) (lf 811059) (lf 138548935098396))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 11437512784544503578662) (lf 5973401673) (lf 794689)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 860289795624386718) (lf 6510338135) (lf 3408193)) (node (lf 99517145063557) (lf 99135754527523827993837576) (lf 66527500738601) (lf 3252619)) (node (lf 15906218149) (lf 44535388905489) (lf 8121131093) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 6107603027) (lf 16577781975)) (node (node (lf 679955) (lf 13423370312) (lf 679955) (lf 679955)) (lf 16845889723) (lf 1008925627905638600) (lf 3490055)) (node (lf 1302559) (lf 55530236715013) (lf 6510338129) (lf 3342667)) (node (lf 100616656707719) (lf 647235) (lf 9298226494919463764140) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 12953460905) (lf 120960776315090) (lf 1007675)) (node (node (lf 10182981059645553131524) (lf 16913031292) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 106115557138589) (lf 53332555816989) (lf 3490079)) (node (lf 15100780689) (lf 8412670172895966150788) (lf 107598678076771388835266596) (lf 3375457)) (node (lf 97318121824421) (lf 6241755205) (lf 130857723101360) (lf 100066027552796))) (node (node (node (lf 2751537159) (lf 123157382692916) (lf 2751537159) (lf 2751537159)) (lf 1482805) (lf 9076770979996205891734) (lf 1139548160517701820)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (lf 4228341815) (lf 139103322218701) (lf 3391797)) (node (lf 55528357437477) (lf 127007083520135) (lf 1108016365720846502) (lf 3178861)) (node (lf 1925307) (lf 5302181903) (lf 2023651) (lf 98966650126366))) (node (node (node (lf 756683911430455428) (lf 15772074038) (lf 756683911430455428) (lf 756683911430455428)) (lf 93696104730988573316399126) (lf 66526426865737) (lf 8120967233)) (node (node (lf 10404369013426501148690) (lf 138553766936676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953575613) (lf 6376087639) (lf 3178821)) (node (lf 125906229502117) (lf 110514274869385) (lf 909419) (lf 3473785)) (node (lf 1433647) (lf 12396644407632502292496) (lf 7852564565) (lf 12080021539)))) (node (node (node (node (lf 73733) (lf 1925155) (lf 73733) (lf 73733)) (lf 11215908654132681342992) (lf 6107586579) (lf 2039929)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 1794139) (lf 3326223)) (node (lf 10671579287) (lf 125907840344261) (lf 15101321433) (lf 3342673)) (node (lf 127005875298439) (lf 1679555) (lf 13503516619794991923246) (lf 109960827043856))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 1761367) (lf 16846119099)) (node (node (lf 3691241495) (lf 125357748158536) (lf 3691241495) (lf 3691241495)) (lf 103915996946589) (lf 53332555767837) (lf 3309863)) (node (lf 123155906789520) (lf 47833655336967) (lf 129757741859012) (lf 3539297)) (node (lf 92919873962120) (lf 14027432133) (lf 958563) (lf 109961632350236))) (node (node (node (lf 2751602697) (lf 15772057652) (lf 2751602697) (lf 2751602697)) (lf 103366241173668) (lf 53332287348821) (lf 778303)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 106115691405495) (lf 121510330736797) (lf 3408183)) (node (lf 55528894341157) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3285391)) (node (lf 7315267629) (lf 14966972615) (lf 2056403) (lf 13087522846))) (node (node (node (lf 112709673787525) (lf 13087801408) (lf 112709673787525) (lf 112709673787525)) (lf 1107986125593821334) (lf 8120967257) (lf 3195139)) (node (node (lf 120407194820755) (lf 16643981419) (lf 120407194820755) (lf 120407194820755)) (lf 1597507) (lf 123710025195735) (lf 3211591)) (node (lf 8412526037914533249156) (lf 114912455598217) (lf 1925347) (lf 3219847)) (node (lf 7449600047) (lf 14027448465) (lf 8121147495) (lf 12885426211))))) (node (node (node (node (node (lf 1106053) (lf 13423108168) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 14027432081) (lf 974903)) (node (node (lf 113809185431687) (lf 125357211287616) (lf 113809185431687) (lf 113809185431687)) (lf 4228341787) (lf 123709622509769) (lf 3326211)) (node (lf 981886983952621714) (lf 1614019) (lf 122610245099679) (lf 3424585)) (node (lf 56628540153895) (lf 936859236700815496) (lf 16980484325) (lf 3506559))) (node (node (node (lf 13221568645) (lf 16912449571) (lf 13221568645) (lf 13221568645)) (lf 11879702673) (lf 14430134419) (lf 16712122584)) (node (node (lf 237573) (lf 15435874371) (lf 237573) (lf 237573)) (lf 95509714830349899919622172) (lf 16846135515) (lf 3473689)) (node (lf 10671595665) (lf 125908377247941) (lf 6913040483) (lf 3359063)) (node (lf 26940786663461) (lf 1925327) (lf 1076488969238724782) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 103367511405016791359471638) (lf 139105067180253)) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (lf 9298010295745849426076) (lf 123709890977949) (lf 3522857)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1892455) (lf 3539301)) (node (lf 1433773) (lf 13758931085) (lf 1007699) (lf 126454307012636))) (node (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (lf 1499191) (lf 66526963769431) (lf 1024065)) (node (node (lf 153937533648904) (lf 15033262176) (lf 153937533648904) (lf 153937533648904)) (lf 105015911309471) (lf 1826911) (lf 3195197)) (node (lf 99517413531813) (lf 40136939708425) (lf 66527500754985) (lf 3473779)) (node (lf 15906250925) (lf 1712209) (lf 1126035161941164210) (lf 125354929586206)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 8265082710607389065360) (lf 16712130791)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107355) (lf 136904298930389) (lf 3514795)) (node (lf 121508719730843) (lf 1613893) (lf 1008928926440472734) (lf 3162443)) (node (lf 100617059377319) (lf 647245) (lf 16980484269) (lf 10939924496))) (node (node (node (lf 882795696314450053) (lf 105564391079976) (lf 882795696314450053) (lf 882795696314450053)) (lf 12953460909) (lf 121510599237843) (lf 8389615707)) (node (node (lf 696325) (lf 16643981379) (lf 696325) (lf 696325)) (lf 139100906021045) (lf 9224371956933029675162) (lf 3277083)) (node (lf 15100797073) (lf 7822338331541218279556) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 10920940888539839889416) (lf 1679437) (lf 15973843152) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 12282388627) (lf 9076798002144061571270) (lf 139105000063196)) (node (node (lf 47832446984199) (lf 14227955796) (lf 47832446984199) (lf 47832446984199)) (lf 4362592311) (lf 123709890928845) (lf 3326251)) (node (lf 1859747) (lf 113812943986823) (lf 108203214782563297027211302) (lf 3457383)) (node (lf 1532079) (lf 5436465223) (lf 679987) (lf 10603487262))) (node (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 11437512784544503578646) (lf 8120901719) (lf 8389599329)) (node (node (lf 50029859676187) (lf 126459138850916) (lf 50029859676187) (lf 50029859676187)) (lf 1581121) (lf 53332690001951) (lf 3506497)) (node (lf 125906229469349) (lf 99135754527527676485877768) (lf 57731139051561) (lf 3375481)) (node (lf 15906349229) (lf 53331750395921) (lf 8121131061) (lf 138549069316126)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 5704933395) (lf 16577781943)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 12550824091) (lf 1117015867454570708) (lf 3178761)) (node (lf 10551960982613777399830) (lf 55531042086981) (lf 6510321745) (lf 3391821)) (node (lf 127005875314855) (lf 745551) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 2617368583) (lf 116559507521576) (lf 2617368583) (lf 2617368583)) (lf 11879653521) (lf 118761551708356) (lf 8255135803)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 139101174472885) (lf 68725718605853) (lf 3522847)) (node (lf 15101075613) (lf 1630279) (lf 107598678076773038304034852) (lf 3408225)) (node (lf 97318121808009) (lf 7315497029) (lf 15973613744) (lf 105563585773596))) (node (node (node (lf 4899020807) (lf 125356405981236) (lf 4899020807) (lf 4899020807)) (lf 3557187621) (lf 9076798002144061472918) (lf 139104060407996)) (node (node (lf 100615985488007) (lf 123159664394326) (lf 100615985488007) (lf 100615985488007)) (lf 34638307647519) (lf 123709890863261) (lf 3473717)) (node (lf 29139809902597) (lf 127008023109831) (lf 1071983720075411622) (lf 3342701)) (node (lf 1053944579064430754) (lf 14027448519) (lf 2023635) (lf 100066161770526))) (node (node (node (lf 900799099506311300) (lf 136351656640566) (lf 900799099506311300) (lf 900799099506311300)) (lf 855784546461073558) (lf 5973385289) (lf 1729450434685042752)) (node (node (lf 87421711769747) (lf 15772467302) (lf 87421711769747) (lf 87421711769747)) (lf 12953575601) (lf 52232909938719) (lf 3227973)) (node (lf 125906229436549) (lf 114912455614601) (lf 876643) (lf 3506553)) (node (lf 3288719399) (lf 123709085573321) (lf 7852564533) (lf 12080930868)))) (node (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 106114751783081) (lf 14430150867) (lf 13872496543863466164312)) (node (node (lf 945853788618670227) (lf 15033172035) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738222026781) (lf 6376104027) (lf 3277077)) (node (lf 10671579279) (lf 112713432342661) (lf 15101305049) (lf 3375445)) (node (lf 6715398561535624495238) (lf 1794253) (lf 16040911055) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 52232641470535) (lf 1135045110511911098)) (node (node (lf 5838725143) (lf 126457259802696) (lf 5838725143) (lf 5838725143)) (lf 139100905971885) (lf 53332555702301) (lf 3375401)) (node (lf 1335331) (lf 56629748359175) (lf 129757741858980) (lf 3375461)) (node (lf 96768366002312) (lf 14832771277) (lf 958547) (lf 116558702215196))) (node (node (node (lf 4899086345) (lf 136351522422836) (lf 4899086345) (lf 4899086345)) (lf 12617949362) (lf 48934106603593) (lf 7449862207)) (node (node (lf 819742003734659206) (lf 136353804124246) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115691405471) (lf 139103053717661) (lf 3473719)) (node (lf 55528894275589) (lf 8486430125394151096454) (lf 66527500755045) (lf 3309935)) (node (lf 7315234853) (lf 16040714439) (lf 2056371) (lf 109961766567966))) (node (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107989974220062870) (lf 8120901705) (lf 3227907)) (node (node (lf 120409073901723) (lf 16644923512) (lf 120409073901723) (lf 120409073901723)) (lf 565315) (lf 123710025195679) (lf 3227975)) (node (lf 8412526040113556504708) (lf 119310502109321) (lf 2056427) (lf 3416479)) (node (lf 7449468943) (lf 123709085556937) (lf 8121147479) (lf 12886237248))))) (node (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 15101206729) (lf 7986798679)) (node (node (lf 113811198828687) (lf 126456722931776) (lf 113811198828687) (lf 113811198828687)) (lf 94905178124558541550665754) (lf 136904298930391) (lf 3350935)) (node (lf 10478164998020038606860) (lf 1630403) (lf 122609976598687) (lf 3457353)) (node (lf 56627600613383) (lf 972888033719779464) (lf 15906676941) (lf 3539327))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 14698569875) (lf 2040024)) (node (node (lf 434205) (lf 15436636262) (lf 434205) (lf 434205)) (lf 106115557187765) (lf 14832853147) (lf 3490073)) (node (lf 12953313437) (lf 117111747289221) (lf 15504023779) (lf 3408215)) (node (lf 22542605918217) (lf 1794243) (lf 16040960209) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 12550840499) (lf 103367511432038939215052822) (lf 139105067180221)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 139103053766869) (lf 3162411)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 108203214782563847118798918) (lf 3359079)) (node (lf 1532077) (lf 15906611405) (lf 1007667) (lf 10469859356))) (node (node (node (lf 110510650499207) (lf 109963377180726) (lf 110510650499207) (lf 110510650499207)) (lf 34638307581975) (lf 6510288983) (lf 991329)) (node (node (lf 1269787) (lf 15772418144) (lf 1269787) (lf 1269787)) (lf 105015642808479) (lf 6510338139) (lf 3350935)) (node (lf 95119098552453) (lf 99135754527527676485877828) (lf 57731273269289) (lf 3506547)) (node (lf 12684992677) (lf 53331750412361) (lf 8389599349) (lf 126454441230366)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 1728595) (lf 16712130775)) (node (node (lf 188435) (lf 138551351017536) (lf 188435) (lf 188435)) (lf 16845873339) (lf 136903762026697) (lf 3547567)) (node (lf 14832345229) (lf 55530505183301) (lf 1004422578034032798) (lf 3244363)) (node (lf 96218610196615) (lf 630851) (lf 15906480301) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 11879686289) (lf 121510599237829) (lf 8389615675)) (node (node (lf 696373) (lf 16644595832) (lf 696373) (lf 696373)) (lf 139100906021021) (lf 1810525) (lf 3522845)) (node (lf 15101075615) (lf 8412634141899923931268) (lf 107598678076773038304280612) (lf 3391835)) (node (lf 10920940892388331929608) (lf 5436448837) (lf 15973843120) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 8191327264458147414166) (lf 139105000063164)) (node (node (lf 100615985488019) (lf 15772319828) (lf 100615985488019) (lf 100615985488019)) (lf 4362592303) (lf 139103322218709) (lf 3178801)) (node (lf 1351717) (lf 127008023060679) (lf 131407143297191) (lf 3506535)) (node (lf 1925295) (lf 6375989319) (lf 111830139851395718072385586) (lf 10940039198))) (node (node (node (lf 110512261111941) (lf 125356540198966) (lf 110512261111941) (lf 110512261111941)) (lf 11437512780695877238806) (lf 53332287332425) (lf 8389599297)) (node (node (lf 10404224882845128286226) (lf 15772450916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362592305) (lf 6510338127) (lf 3522881)) (node (lf 125905424130181) (lf 99135754527527676485861384) (lf 66527500509225) (lf 3408249)) (node (lf 15906218125) (lf 53331750363153) (lf 8389566565) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 6107619411) (lf 16577650871)) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (lf 16845856923) (lf 1117015867454570696) (lf 3211535)) (node (lf 10551960982613777367054) (lf 97926090784102505085681668) (lf 12986944728738600517712) (lf 3178833)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 7449927759) (lf 9664225296))) (node (node (node (lf 4764852231) (lf 117659019165736) (lf 4764852231) (lf 4764852231)) (lf 12953460881) (lf 120960574963908) (lf 16980599003)) (node (node (lf 3691175955) (lf 117661166649416) (lf 3691175955) (lf 3691175955)) (lf 139101174472877) (lf 53332555767885) (lf 3178789)) (node (lf 15101075601) (lf 47834058006599) (lf 125909316706469) (lf 3440993)) (node (lf 96768366002340) (lf 7315628109) (lf 15839396016) (lf 10469531676))) (node (node (node (lf 22541129293829) (lf 126455917625396) (lf 22541129293829) (lf 22541129293829)) (lf 11363716799950764785700) (lf 9076798001593970114710) (lf 909407)) (node (node (lf 118208171532423) (lf 125358687682646) (lf 118208171532423) (lf 118208171532423)) (lf 4228309039) (lf 139103322218653) (lf 3522869)) (node (lf 55528894308389) (lf 118211393151111) (lf 1108012517094375590) (lf 3211631)) (node (lf 3288703013) (lf 14966989007) (lf 2023603) (lf 105563719991326))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 1107989974220161190) (lf 8120901717) (lf 3162371)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 12953559217) (lf 6376054863) (lf 3293509)) (node (lf 6641602578041397330052) (lf 119310502125705) (lf 1941739) (lf 3539321)) (node (lf 4228259887) (lf 14027448521) (lf 2023543) (lf 12214255651)))) (node (node (node (node (lf 303109) (lf 1925283) (lf 303109) (lf 303109)) (lf 11879702697) (lf 14698586323) (lf 16712122584)) (node (node (lf 237587) (lf 15033983072) (lf 237587) (lf 237587)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 12819095707) (lf 125908377215173) (lf 15101305041) (lf 3391829)) (node (lf 8486285992611741450374) (lf 1925325) (lf 16040911023) (lf 117657408552976))) (node (node (node (lf 79187223900077411688054791) (lf 15771959336) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3557187603) (lf 103367511432038939215151174) (lf 2072701)) (node (node (lf 3691175943) (lf 15772221512) (lf 3691175943) (lf 3691175943)) (lf 139100905971869) (lf 68725718491165) (lf 3408169)) (node (lf 303139) (lf 56630687948871) (lf 125909249589412) (lf 3391845)) (node (lf 96768365985928) (lf 15906513101) (lf 958515) (lf 117658213859356))) (node (node (node (lf 40134926016521) (lf 138550545711156) (lf 40134926016521) (lf 40134926016521)) (lf 12148162724) (lf 66526426882133) (lf 14093861976347205419070)) (node (node (lf 963857191810515078) (lf 138552827412566) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115691372719) (lf 139103053652125) (lf 3506487)) (node (lf 88253503491431971867082756) (lf 8486466154191170060422) (lf 57731273498697) (lf 3482023)) (node (lf 7315365933) (lf 16040845519) (lf 1859795) (lf 116558836432926))) (node (node (node (lf 1171471) (lf 116561118134336) (lf 1171471) (lf 1171471)) (lf 9076653868811560468630) (lf 123709622509781) (lf 3252619)) (node (node (lf 837756402579759250) (lf 16912449643) (lf 837756402579759250) (lf 837756402579759250)) (lf 581699) (lf 123710025162959) (lf 3342663)) (node (lf 1368103) (lf 119311039013001) (lf 1941613) (lf 3359103)) (node (lf 11879702695) (lf 14027432137) (lf 8121147447) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241619c8463087d 0x9d613a85d704f9 0x98a13ec24504f1 0x1044221490782d6) (w 0x242e3be873e9213 0x110622385c10881 0x39434f86910e4a 0x17062768467088f)) (q (w 0x243627684670881 0x1c92487c2b304b9 0x244e38089118f02 0xce42b3836b0882) (w 0x152c2e5826e922b 0x1a343a686df122f 0x1104394872b0d16 0x182c19c8567030a))) (q (q (w 0x1a363c086d88d17 0x60413549198d3e 0x1b240b081c305ae 0x19f433c867f0d6e) (w 0x58630280030cee 0xeac03e80850119 0x246e20f8432810b 0x39422189110d3d)) (q (w 0x110a48ec05d08d6 0x10ca48fc5c30b9a 0x248e32689218bb6 0x32c492c23d04d9) (w 0x1dfe3c0877e924f 0x113e22785d508a9 0x10d222ac4ff0692 0x2f448649298642)))) (q (q (q (w 0x217c2c28854921b 0x234c2c288c89257 0x24be15a864e925b 0x1fb2498c5d10c99) (w 0x23ac4478933825e 0xb7417181d4926b 0x21f4247887e926f 0x1e0438e4939911a)) (q (w 0x4bc446493b8e4a 0x173a49ec8e90fd6 0x1ca23b0c6910ec2 0x25063a6893f8ebe) (w 0x1c7a4a1c68d0da1 0x161429d49458efa 0x252630b8278928f 0x11424a5c34f08a5))) (q (q (w 0xc64218494d8a02 0x5b447781d4929f 0x113a4a8c14702ca 0x1574470495386a2) (w 0x1ba634686e892ab 0x7524abc5d704b9 0xc6421c4227844e 0x256e36c826a92b3)) (q (w 0x1952312c6110c49 0x1774327495d8b0a 0x1b2c398871092bf 0x188a388c1c3072e) (w 0x230445b89618c1e 0x2596331890292c7 0xbe24b3c24904b9 0xd4400b49698466))))) (q (q (q (q (w 0x25b615a865092d7 0x1b360e186870d99 0x14c24b7c41d0865 0xafc32849718b96) (w 0x25d631c81d492e7 0xe224bbc4dd0865 0x1b4a4bcc3870776 0x22bc00b46d38efa)) (q (w 0x162c32a48af9046 0x1c824bec4df12f7 0x114a4bfc7410ebe 0xafc12e498186a2) (w 0x26160c682749307 0x6ea4b5c30712d5 0x19524c3c1470292 0x1e043a349898afe))) (q (q (w 0x26362c285ac9317 0x14824c7c6370959 0x1b2c0e1499189a6 0x264e33488828d97) (w 0x25ca0cbc1970379 0xf742d2499589ae 0x26661e185ac932f 0x266e2c682290b6d)) (q (w 0x1f3e3e787db002d 0x260a3edc61704f5 0x8cc0de499d848a 0x2686306861e933f) (w 0x9aa4acc4db12b1 0x1a3c39649a3859a 0x14fa4d2c6e10892 0x18ec2f249a7863e)))) (q (q (q (w 0x26ae275843e9353 0x1c124d6c48f0c3d 0x1dac33e47058ee2 0x26c600186c9135f) (w 0x26ce15682bd03a9 0xe5c00189af0e1d 0x26d63068620935f 0x97a4dbc23d04ad)) (q (w 0x180c4d549b9848a 0x1c7c3be87029357 0x3dc26584ac9377 0x26fe11e826a937b) (w 0xb040ea49c18c0a 0x1a1c34249c3855e 0x1a1e124809c8d0b 0x1cfc21585c90a59))) (q (q (w 0x752344c6890e3e 0x97c12e82e503ce 0x14ea38fc24504fa 0x1caa39fc42b061a) (w 0x271e36f89c58e72 0x27024e4c24b03a9 0x18dc2f249c1859a 0x2214188887c9397)) (q (w 0x16d40f285ac939b 0x2746241861e939f 0x249a4e9c9c70881 0x273c2c949278c16) (w 0x271c13749cf8b5a 0x30c11e844113ab 0x170605e85c093af 0x1aa24ecc7390e11)))))) (q (q (q (q (q (w 0xc4421546a98d1e 0x277605487b093b7 0x19f633f867d0005 0xbe233fc69112b5) (w 0x16b2348c20503fe 0xf942d6440d881a 0x26ee4dd836a92b7 0x16bc2da83bf0b25)) (q (w 0x27862b6836a93bf 0x3924f1c3e50b69 0x13c43f049e580b6 0x108c4d449e789d6) (w 0x278603089e093d3 0x27ae426831110a9 0x5240cc89c904f1 0x27b6122825a9393))) (q (q (w 0x1b82362c68f0d89 0x6440ea46e18d1e 0x1a3e34786d693df 0x27b236bc9b10385) (w 0x1b240e149b182e6 0x27c6030836a8d93 0x752387c70f072d 0xaac0ea49f3854e)) (q (w 0x222c3da82ab8576 0x27d607b84ac8577 0x1eea4fbc90b0e05 0x79c12e49f98152) (w 0x268e30289a293f7 0x1c1a4fec66b108d 0x2bc4ee47078ebe 0x27fe11d826093bb)))) (q (q (q (w 0x2806030805d0f1d 0x9c2501c5910a79 0x20b2502c6050176 0x19dc0014a078cd6) (w 0xb6450246778cf2 0x1b063af86c08cf3 0x27542224a098d4a 0x182c061823d1417)) (q (w 0x283e335888e941b 0x1a8a508c0bf01c9 0x92c14c46a38ee2 0x9c42e182689427) (w 0x9c605e87d484d3 0x275a2e1c66b10fd 0xcac29f49d78c16 0x55c2b681ac942b))) (q (q (w 0x28661958438942f 0x286e39c87430a69 0x1b6450ec7810d79 0x282e3058a0a8db3) (w 0x111250fc41d08a1 0x28863058273138e 0x14f24f9c2b113e5 0x10d2511c53f0786)) (q (w 0x1e0439e4a25883a 0x28a62e5852e944f 0x28ae16c80cb1441 0x28b61aa834b0925) (w 0x189a517c061035d 0x12443114a318922 0xce427c84409467 0x17242a34a3588d6))))) (q (q (q (q (w 0x4bc3ea4a37888a 0x28ee05487b29473 0x97251ec48712c1 0x101c1c14a3f848a) (w 0x12343114a41890a 0x1c00280de9487 0x291e27f844c948b 0x1132524c47f1449)) (q (w 0x114a525c42309f6 0x293630b80d3084a 0x1e6a527c0d3115d 0x27ca528c06100b6) (w 0x1d3a529c2b51202 0x9ea384c7090e72 0xdaa52ac04d009e 0x17242a54a5793ee))) (q (q (w 0x244e489836a94b3 0x9ca52dc5270aa5 0x1e0c36e865f0b8e 0x1d2c3a687710ebe) (w 0x1ce43a7854a84e7 0x1114510872b0b96 0x9cc2a4472b8c0e 0x1d2e39c874284e7)) (q (w 0x193a3b8c97f0a59 0x1d7c3a647838afe 0x1d1e50e87469443 0x287646f84f90fd9) (w 0x1d02391ca1b0e45 0x177412e47418ebe 0x12bc50dc6510ebf 0x1e0c29a4a5d8856)))) (q (q (q (w 0x98c12e814f0bba 0x297e0cc82768f07 0x287a530c9110ed9 0xc342984a1f88fe) (w 0x2996011826294c7 0x299e2b785651179 0x2402534c5850c9d 0x198446f4a6b8c9e)) (q (w 0x29be33088d294db 0x11142988a270e49 0x1c9629283390622 0x23e2513c6611185) (w 0x198443b4a718cc2 0x29d62f0825a94e7 0x16d253bc5e104bd 0xf2403e4a79880e))) (q (q (w 0x1a1634280028793 0x1caa53dc19b04f5 0xa241744a7d8672 0x29fe332888c85d3) (w 0x9da540c17504bd 0x81413d4a838412 0x223a102c24504fa 0x14942a44a858cc2)) (q (w 0x2a2630a8a5e950f 0xba2545c61504f9 0x97a174c27d040a 0x1bc437749fb93f6) (w 0xce4292854a8ddf 0x81438f82e8951b 0x2a32174c24504ba 0x24fc484471f8c0e))))))) (q (q (q (q (q (q (w 0xc7c0bc474d8e9a 0xe2249fc25f086a 0x1d2c3534a8d880e 0x2a3e23588c08e97) (w 0x2422548c04b04ed 0x19844134a9388ba 0x2a5e2678432952b 0x75254cc66110bd)) (q (w 0xb1254dc2b70552 0x154254ec1c5039a 0xce421f4a9f8a4e 0x2a8e17082749543) (w 0x2a3235ac6f10d69 0xc444794aa586a6 0x7a40bc4aa79186 0x9420f4c147004e))) (q (q (w 0x15f431e42518296 0x16962bc85a48c7b 0xd721b0c30706c1 0xc2c294435d860e) (w 0xd6e183835a8a53 0xcb2199c3050665 0xc14197432d860a 0xcc61828330865f)) (q (w 0x67222ac48508a9 0x5240d0419d8292 0x67e0a4819e8343 0x164a1afc30706bd) (w 0x51c0bc45938aee 0x5de0a3817682f3 0x5f20bdc14702f5 0x15e44cb417d828e)))) (q (q (q (w 0x2aa6308827c932f 0x18824e8c60f13a1 0x15c42c14aab8c22 0x62e0a0818a8b07) (w 0xd1a1a1c2ff0685 0xbfc1a2434785fe 0x57e09f815e868b 0x166a18bc2fd062d)) (q (w 0x4fc0b1459b8ae6 0x65e034819682c7 0x28ca15dc7fd0575 0x157c38f4a338c1a) (w 0x241630389048e3f 0x28d2244c48912c1 0x18544e44a35817a 0x9ce30482729393))) (q (q (w 0x1c92042c0110109 0x4fc0b047258c0e 0x5863418002827f 0xa33dc67b0005) (w 0x1a4c01f40038d02 0x70e36381c2807f 0xe5a143c6e3050d 0x1c4c1cb46818e1a)) (q (w 0xee638a83b8872f 0x173a24fc72f093d 0x1da42e746838ec6 0x1b1e3b385ce8d27) (w 0x1ac22e7c7650b9d 0x1df414346b18f02 0xee63be83b8850f 0x1a0a24fc77d093d))))) (q (q (q (q (w 0x1ce435346838efa 0x1ace39c86b28d4f 0x1aba01fc739007d 0x1de40e146af8de2) (w 0x1a063bc86808387 0x19ea371c77b0dc9 0x1dac37a467b8ef6 0x1bc63b586fc8dcb)) (q (w 0x1a62001c75b0005 0x1cc437b46998e62 0x1bde39887188deb 0x1a6a0b0c73102c1) (w 0xe8400b469b8dce 0xc2618480168743 0x5a182c305002d 0xbec00b46e79156))) (q (q (w 0xc1e183801685f7 0x5a185c30b002d 0xe9c00b439b8736 0x1bf64188016874f) (w 0x5a386c8a3002d 0x225c00b47139126 0x1c6643d80168e2b 0x5a397c8b3002d)) (q (w 0x219400b47319136 0x1d6e45380168e73 0x5a3b1c89f002d 0x1e6400b47659096) (w 0x5e3dc80168ecf 0xeaa00ac0150755 0x2c1d547699002 0x4600883aa8017)))) (q (q (q (w 0x14a21d5c81f0ed1 0x20743734529829a 0xbee3ff82fa8dcf 0x1bf2185c14d0615) (w 0x205438646fd8fe2 0x1c4e40287128e1b 0x1c6238ac8090e29 0x209c39747198ffa)) (q (w 0x1cc640687308e5f 0x1d6a39cc7f90e71 0x20443b1475b9032 0x1d963fa87648ec7) (w 0x5a3b3c78d0ecd 0x272413a40178f5a 0x21600280848ed3 0x14d2392c55f0e49))) (q (q (w 0x25c412b476b82ae 0xc84184477982ae 0x133c21984390842 0x15bc2b588ba8ef7) (w 0x101c18f838a8efb 0x27ec01181788f03 0x242c3bc478d84be 0x22ba3bcc5f50da6)) (q (w 0x23f40058011002a 0x1ee630a85568f33 0x249a400c6e104d9 0x92412f480585b2) (w 0x11a445a481d82da 0x17a4464481f88be 0xed438848318bd6 0x14bc298857103b6)))))) (q (q (q (q (q (w 0x213419c88569097 0x106419d867c90cb 0xee243dc4430882 0x12fc187807907d6) (w 0x5ac12f40798b02 0x23242b488b48773 0x17f422f8908897f 0x179c2f488f29127)) (q (w 0x226e1fc8520912f 0x227e2f485ed10a9 0x228e426856910a9 0x229e47985691185) (w 0x22ae36a87410a5d 0x10da459c47111a1 0x1bcc18b4971861a 0x105420989ae8de7))) (q (q (w 0x2ab6514826c9393 0x1724131814f0a61 0x251448585f30856 0x19440f28974955f) (w 0x91c12e41e58caa 0x8ac11081d492eb 0x8ae05b867c8443 0x2ac62e582411095)) (q (w 0x2a1a559c5db08a5 0x90436b4ab5830a 0x2ade0d6826b02b2 0x18dc28284231379) (w 0x1094068809c937b 0x2aee05f86849573 0x2af607280ad0146 0x2afe02c80530d09)))) (q (q (q (w 0x9b2560c0a3157a 0x1b343428241016e 0x5640a981830302 0x9b2561c1b1035e) (w 0x2b0a562c0b70486 0x9e255fcac5157e 0x91406c8ac385c2 0x2b1e43a87eb0c2e)) (q (w 0x982564c5cd04d9 0x18e43284acb829e 0x1a76001869c959b 0xcba1e2c3c500f9) (w 0xf0c1308acf8056 0x10cc21b85dd0902 0x107426e86510caa 0x2b4e0c2854a95a3))) (q (q (w 0xf043cc4ad58a4a 0x2b6626c894e95af 0x2b6e28385050f31 0x10ca56ec09f02c1) (w 0xd243cc8adf898e 0x107456c8adb089a 0x4400a871895c3 0x6945584ae38016)) (q (w 0x184188836e95cb 0x2ba60c1826e95cf 0x392115c0bf0455 0x2ec1364aeb80c2) (w 0x254e06b895295db 0x2bbe20e84810865 0x27c07280a51575 0x2b862408ae09577))))) (q (q (q (q (w 0x10dc22b84d915b5 0xdbc072830d016a 0x107457088c100c2 0x2bce35a811495e3) (w 0x22ba4c0c0d71301 0x293a57ac0d101ae 0xbf42154a4f81b6 0xe40d64af78602)) (q (w 0x1b14354805301ca 0x2bee05487b495f3 0x15c434087530b05 0x86c0e186ce95fb) (w 0xfc434087168437 0x184c1a7844c8d03 0x1c5e0ed85828d9f 0x8418b86850df1))) (q (q (w 0x12042284aff85fa 0x53c4ff4b01883a 0x27fe485852f0d06 0x26ca581c6850dfd) (w 0x2c160a485790412 0x2c1e06d80d30e5d 0x2c260fb81f504d1 0x152a059c69d0165)) (q (w 0x7d4543469d8076 0x1d043b941f583f2 0x17ec292861d0a5e 0xacc3e541f98bd2) (w 0xad451f4b0b856a 0xe601c869c961b 0x187407286a90eed 0x2c3e2e5826c8d3b)))) (q (q (q (w 0x172c2e382b513fd 0x149429649ff8b9a 0x2c4e15a89ec9623 0xe461ca839107e1) (w 0xe5618b834706d9 0xfc613085dd0ca1 0x12c41ca4b15856a 0x1a1438786f90dfe)) (q (w 0xedc29643958cfa 0x2c661a78550962f 0xe1258dc41d086d 0x15fc3264b1d8812) (w 0x2c86030836c963f 0xdba591c02b0609 0x16340bc4b2587de 0x2b2e5658af8964f))) (q (q (w 0x6b2508c0531421 0x44386401f803e 0x252a57cc00b002a 0x2a1a594c41d0902) (w 0x185c13e4b2b8bf6 0x2cbe4ec8774965b 0x294e15a882714a5 0x2c8a598c1270209)) (q (w 0x222c5714b23828e 0x2cce0a7853495c7 0xebe1d783b10d11 0xec6339866d111d) (w 0x15d62b885750a59 0x1dca59ac0bb04dd 0x75259bc61d1442 0x541834b3992ea)))))))) (q (q (q (q (q (q (q (w 0x84c10a86ca9677 0x167c0cc8552967b 0x2c0088730967f 0xbe25a0c8db002a) (w 0x2bbc4684b4385be 0x24fa5a2c4af0972 0x24fe494824913f6 0x185c1a880db08a5)) (q (w 0xcd44dd842a968f 0xc44228844f081e 0x230446884990be6 0x2ce64d98b389377) (w 0x2d2626f84cb0f31 0x113a34bc6970105 0x22325a5caf515b6 0x2ad25a6c6670cd6))) (q (q (w 0x1d1c0d74b4f8c12 0x1a94383836e96a3 0xcd4189836a96a7 0x2dc05f84570cfa) (w 0xacc51f4b55816a 0x9bc120871096af 0x1c1c0d78b55042e 0x1a7c352868d0d82)) (q (w 0x12f438783971576 0x4ac0bf87c90f4a 0x21c2d0820f024e 0x7543cc81f30446) (w 0x176c31c8637126e 0x19442c5858d0ba2 0x208441184af0caa 0x11e445688fd11f6)))) (q (q (q (w 0x194210bc0610ada 0xd543cc8637098e 0xeb44c58ab511ee 0x2aec1b683970e02) (w 0x2b4422b87c9066a 0x23ec41089bb083a 0x184478856d115a 0x1d1c0d644bd9182)) (q (w 0x53c0c28ab51377 0x175c309826111ee 0x184478856d097a 0xc3c4d744bd9182) (w 0x1a94383836f0626 0x2d405b80bf097a 0x15b445688fb1042 0x12f6460806111e2))) (q (q (w 0x2c240d285bf1561 0x242c346826904da 0x12f407286a10d3e 0x2084288865b0cae) (w 0x1842b68479115a 0x1fac5638605042e 0x139427784e709e2 0x23043318903056a)) (q (w 0x199c47888dd169a 0x2ac609587a4935f 0x2d3446089af07de 0x26be33384f10fd6) (w 0x2afc1b7830f072d 0x1a9434686c10e0e 0x195c25e80e50d3e 0x23ec41085110cb6))))) (q (q (q (q (w 0x23c42b68479115a 0x13bc27288c100c2 0x26bc289860509ce 0x1fac5638605042e) (w 0x139427784e709e2 0xad447888c111ba 0x199c5a686631206 0xecc1898394897b)) (q (w 0xdbc1b68037030a 0x1c1c08b8679158a 0x1a7c35286b10d1a 0x11e416c80bb01ca) (w 0xe5630280610ada 0x12cc1d9c1270f91 0x1e641e58adb042e 0x194432a86370b16))) (q (q (w 0x14541ca4217895e 0x1e641e582170fd6 0x1954328858b0c6e 0x22b447d8821095e) (w 0x6b210bc60511ba 0x23dc0a78395830a 0x2bc42eb861304c2 0x2ec19a88d10fd6)) (q (w 0x1c14072836d15ce 0x1cec39b86a90d8a 0x1842b684790a2e 0x1a643ae859a8967) (w 0x6042e380830cbe 0x19e41368035030a 0x1ac4346877f022e 0xb6405d80e50d3e)))) (q (q (q (w 0x4ac3f540358c0a 0xf9c3d280350a27 0x21d410b84b307de 0x240c15a84bd161a) (w 0x230423c80610cc6 0x2d3433388dd11e2 0x85e2788ac6806b 0x23421f3c05b1561)) (q (w 0x2fc580867d015a 0x22b441080b5016e 0x5644dd854a8967 0x2dc05f86850686) (w 0xf8a25ec1850a4a 0x1684043834907ee 0x18e431b81d50f32 0x1954328858b0b1a))) (q (q (w 0x2b9228ac8fd1046 0x9a455f826d0302 0x1a94485868d0d82 0x12cc56086a10d3e) (w 0x23ec410870f072e 0x1c8a259c5f3115a 0x984215857f029e 0x176c2f1840f0c9e)) (q (w 0x2b2421546998be6 0x1a8434f89450d1a 0x1a6422b80b501ca 0x1f244de87990692) (w 0x12cc1d683150152 0x196c57088d10be6 0x85c30284e709de 0x1fac15a8515095e)))))) (q (q (q (q (q (w 0x12f2259c4e509e2 0x12f638783970de2 0x1b8413585bf13fd 0x195c55a87510e92) (w 0x15fc0c286050cb6 0x1744309864f11ee 0x198c48182b50966 0x2b5a10bc8dd042e)) (q (w 0x22bc04e8435094e 0x113c2eb834906a2 0x24a45778af51602 0x116423888d1083a) (w 0x240c15a8514813b 0xeca259c4af168a 0x240c57088d10152 0x158447b86130cc6))) (q (q (w 0x1fac1f3809d042e 0x237447884e509e2 0x85e01a8b4d0cce 0x158455a83d10a95) (w 0xece0c286090a4a 0x90412182d50dad 0xb5605d8b3504d2 0x54c0d581db0a5d)) (q (w 0x242c59a82d50b7e 0x1d443a486e10d8a 0xf4605487c885ab 0xf9e3318b0d1205) (w 0x21d2273c4af0a2d 0x107436743e787ce 0x2c9c13044ef8902 0x11342e885d70c9e)))) (q (q (q (w 0x10cc26387990692 0x198c48182b515b2 0x68c20e84811252 0x91c01582608d33) (w 0x16342c581d50666 0x16d42db83850b3e 0x4c43e44723869e 0x1bfc1a144bb8976)) (q (w 0x262c56083b30a96 0x149439d87330d52 0x1d242a5475d830a 0x17cc3408343075e) (w 0x1c6c1c886ff0a4a 0xecc16a85128723 0x149445688fb1042 0x28c34243af830a))) (q (q (w 0x1d7428b83af0722 0x1c8c47b81850976 0x23443318903056a 0x20844118699075f) (w 0x23c445688fd11f6 0x85c1f3860506c6 0x14c02c805111ba 0x1e942048b4d046e)) (q (w 0x12ee01a866700b6 0x1bfc08b869b0105 0x166436f83430d66 0x9cc33c83b30a96) (w 0x23dc292818505aa 0x23443f584ef05b2 0x12ec23880e3013a 0x23c445688fb1042))))) (q (q (q (q (w 0x85c1f3860506c6 0x199c46e8b4d006a 0x20e02d805300b2 0x115c06e81210119) (w 0x108c00380050052 0x16741e187990666 0x13bc1c285b50b6e 0x158447b8613069e)) (q (w 0x1e9411b84090106 0x994478805100b6 0x23745a6803507ce 0xcd422740838cce) (w 0xd243cc44bb816a 0x144e2e88637089a 0x1a0607289190cf1 0x113c5a580b50fd6))) (q (q (w 0x194426387990692 0x240c15a8ad90a26 0x13bc47b81850cc6 0x144e20e84811252) (w 0x155c2a8820903a9 0x19442c685d90c72 0x16743cc46998caa 0x177c21184df0aa2)) (q (w 0x2d405484570f92 0xf4234dc61301ca 0x162c2ce87990996 0x193a38dc5b70b6a) (w 0x5fc31c85590b52 0x8b411181af03aa 0xf9428b49af8422 0x1b044d787370e36)))) (q (q (q (w 0x12bc34d86a50d46 0x208c309834f0d32 0x1a024d7c2b511fa 0x90407746818176) (w 0x2884318849f0b9e 0x152c4e484bd0e92 0xf2c1c8834307da 0x1ab44de84df0f32)) (q (w 0x2a400186ff0f92 0x284405180ad157a 0x22b447d882101ca 0x14942f9860511ba) (w 0xe0c286810fd6 0x2b1413480bf156d 0x6b42cc865902a6 0x1a344c586c1156a))) (q (q (w 0x145c001869f0d4a 0x181445688fb1042 0x1aa45084003830a 0x1454001873b0eba) (w 0x61434087eb0966 0x240c15a89af11ee 0x208428988d10cc6 0x18141b188dd115a)) (q (w 0x244581834281df 0x45c08a8159006e 0x288435981ad0a96 0x1b7436f85970d82) (w 0x14940c2867904e6 0x13bc16c80bb11ee 0x11c404e88d10fd6 0x2374456882101de))))))) (q (q (q (q (q (q (w 0x2ce204ec60506c6 0xf9438d822d0446 0x1a6c35187370a2e 0x240c15a8699095e) (w 0x13bc46884710cc6 0x158447b8613069e 0x208c1f38083013a 0x199c46e88f111fa)) (q (w 0x20e10b8035169a 0x1f204ec34f0711 0xf842d9808d0b1a 0x2b6c263850b07be) (w 0x240c56c89770866 0x107424089290cc6 0x102411b88dd0a22 0x23ec4108823075e))) (q (q (w 0xd8c47888ad11fa 0x85c04183e70c0a 0x14c02c805111ba 0x1e942048b4d046e) (w 0x1f601a866700b6 0x198c48182b50e45 0x158447b809d0902 0x1e9411b840900fa)) (q (w 0x23f4411805100b6 0x23745a6803511e2 0x165432f407d8cce 0x5fc13685590b8e) (w 0xb64340868d0efe 0x2bd407287eb0d3e 0x12044948453016a 0xd3c3098605083a)))) (q (q (q (w 0xfdc1ff879881df 0x1fac0bf86808723 0x162c2d48adb0ab2 0x88c0ea86390c9e) (w 0x12841c8871b045a 0x198c48182b50d32 0x184c1a780ef11a2 0x2592077c8fd1046)) (q (w 0xebe20e848115b2 0xc39d8acb0eb9 0x193c32a85dd095e 0x198c48182b50b16) (w 0x1fac56d83af11a2 0x23dc2b081850d02 0x22b4410807d01de 0xf9c302836311e2))) (q (q (w 0x2d3401a82170106 0x19ea001c66711ba 0x45437d87c901d2 0x240c359834312ee) (w 0x198c36f83b30a96 0x1fac16c867905aa 0x158429281850256 0x1e94204809d11ee)) (q (w 0x164029805b01c6 0x22b447d882100a2 0x107422c860506c6 0x1f646e847111a2) (w 0x1042da823700e5 0xe44285809d07be 0x240c15a8699098e 0xd3c2298af50cc6))))) (q (q (q (q (w 0x23f441185110c26 0x1b5a071c41d1252 0x54c04f80eb006e 0x152c08a811702b2) (w 0x1b0451086b3035a 0x9cc36e86df0b32 0x1fac16c80bb0cf2 0x2b644bb8adb0f92)) (q (w 0x14940c286631206 0x1f407188f70ac2 0x116423888d1083a 0x20c1f386050006) (w 0x68c5a68035042e 0x23c445688fb1042 0xcba001c66711ba 0xd621984350782))) (q (q (w 0x18e4327407d800e 0x38e2cf85588107 0x1a9436082ef035d 0x26cc2c6864e81df) (w 0x13406e421783aa 0x2c8a139c451089a 0x2c19742d58022 0xd0e335886085df)) (q (w 0x10cc21a83c105dd 0xebe26c897a85df 0x9a21f3c6e10ea1 0x1af2238c0e51232) (w 0xafc1f844b38cfe 0x10742418432897b 0x6145a8854a89bf 0x144e2b085250c12)))) (q (q (q (w 0x75228aca0901c9 0x96a2e3c22d0446 0x18822e7c14b028e 0x1a6e001867f8c1e) (w 0x1e8a351c90b0a59 0xd4459d46ad846e 0x182456946fb8692 0x1c8e20e89288e37)) (q (w 0x6723a4c31d0715 0x1d762ab85510412 0xe02294c57b0a51 0xe023bfc389004a) (w 0x2d413449198666 0xc742008382935f 0x129431e431d80da 0xd4406d844e8803))) (q (q (w 0x26ee2128308894b 0x22024dec2e714bd 0x189a4ffc69b0cd6 0x2ec3f04a09891e) (w 0x297e36c81ac9423 0xad455ac9570c41 0x1a6c33188df156f 0xd1a001c00313fe)) (q (w 0x17459243478dfe 0x11ec23c88c08d37 0x2aee57b889493ff 0xcba55ec3350899) (w 0x53c0dc4abf8786 0x8ac0c4826e9583 0x62636586c902c2 0x1ae032806b0e31)))))) (q (q (q (q (q (w 0xbfc17e83671121 0x62630481888457 0x9d2562c31f02f1 0x210a563c17f016a) (w 0x19a44204acb8cc2 0x2b5e267843895a3 0x210a56dc5850c99 0x185453d4ae18cca)) (q (w 0x2b96188836a94f7 0x14b2573c5870b6d 0x199c41c4af18afe 0x11441ed835c9603) (w 0x20cc2b1883c9607 0x2b161908ac49613 0x2c9612f89fb02f1 0x14f2482ca591209))) (q (q (w 0x276a52cc58902e6 0x149c29e49db8be6 0x2cd6293853a964f 0x114a541c20d1505) (w 0x2b1421c4b39883a 0x18445488aa89677 0x12c0cf4a91848a 0x2e406086849553)) (q (w 0x2d16387839710f6 0x2d2e22089410a8d 0x16145a8c9310c41 0x2d662ee864c96ab) (w 0x255a5adc9410a95 0x2abc3814b5d856a 0x122c18f843096bf 0x2cee2458b3a96c3)))) (q (q (q (w 0x97a5b1c47f12dd 0x262c51b4b3b9676 0x7fc0cf4a379222 0x12343124b6584ea) (w 0x2da6267865496cf 0x2ce25b5c4070b6d 0xfd42904b6d81b6 0x30c2224b6f89fe)) (q (w 0x2dce02e879696e3 0xbfc1f2840b06d2 0x2dcc0724b7585fa 0x1a343b64b738266) (w 0x2de629385e496ef 0x1e5a5bdc2cd04d9 0x8c43cb4b7d8256 0x2dfe028805d037a))) (q (q (w 0x21e25c0c6631139 0x17c457b4b838cd6 0x92459144b98972 0xcba57bc26304ba) (w 0x22c25c2c007103a 0x101c2904b8792da 0x12a424784329713 0x11845b84b8b894e)) (q (w 0x2e36305830105fe 0x3dc5c7c0a90f6d 0x1124579872c9723 0x1f6406584f915e7) (w 0x39c18082ff1722 0x2c8a5c8c2cd0c16 0x20bc21b825f170a 0x9a411e81851092))))) (q (q (q (q (w 0x1cb43708b8584da 0x224423580c316e2 0xb345c888951716 0x12a41ce830105fe) (w 0x2df25c8c60b094e 0x123444e84eb123a 0x2e1416c87d90866 0x30c5b8872d0dc2)) (q (w 0xbfc5c5889108d6 0x129c254839d0602 0x22945c888790c16 0x21225bec5d70c1a) (w 0x1f6416c8927121e 0x1b8405487b701ee 0x225443c8b8d0e5a 0x18344528b9116fa))) (q (q (w 0x19fc44c86210bae 0x198445840f790c6 0x12ac3308b8696fb 0x19844564b85894e) (w 0x12142904b8781ee 0x29c3db4b8b880e 0x22c432882b91723 0x212425384ab170e)) (q (w 0x2e1607b88ad170a 0x14b25c3c6671139 0x161445085e90ad2 0x2e4e18182fd0afe) (w 0x22425cac66910f1 0x19a44564b97880e 0x2e1443c80f71733 0x2e161a5855081ef)))) (q (q (q (w 0x2c625cdc16d04c5 0xbfc5794b198c26 0x2c17d4af38602 0x2e7e1fc8b9d802a) (w 0x17ac45884cf1129 0x15bc1b54ba18bce 0x2df25d1c2fd05fe 0x7ac0bb4ba5899e)) (q (w 0x2ea615c8654974f 0x2b4a4a5c6131295 0x1942569c30305fe 0x100c5cf4bab8572) (w 0x9240b582fa973f 0x10da5d6c25d04c6 0x22745d08b690a72 0x5d417d809b0cce))) (q (q (w 0x22c415a85eb112a 0x2ebe2f488a10bce 0xbec26e832b086d 0x178c12382490206) (w 0x225415a8baf04c2 0x17a42f588b11142 0x26545c34baf8bce 0x177412382490206)) (q (w 0x2ec615a80f704c2 0x11dc44e8ad71129 0x1dbc30e845908f6 0x20bc2b585311216) (w 0xbf417d8b2302d6 0x9725d9c14f0606 0xad44508bb30132 0x2ed618f84349767))))))))) (q (q (q (q (q (q (q (q (w 0x11dc23e88951122 0x4bc0804bb788b2 0x195432784d70c72 0x2eee1aa875c9773) (w 0x2ecc2c28bb9170d 0x2ebc2ff82b51762 0x2ebe5be886301ee 0x2edc44a841d1131)) (q (w 0x2df25d8c47708da 0x2e4c4484bb38572 0x1d8444e848b0e7a 0x176c31486670866) (w 0x22c426e86510caa 0xc0c1808bb30cc2 0x218c11e8b910bfe 0x18a65d788490bda))) (q (q (w 0x162c3b0c77f1231 0x24665b58407090a 0x18a45d9c0af1129 0x2e5a314cbaf1092) (w 0x20043964b7596ea 0x18a63148b949003 0xa3408281290205 0x10cc2ed8651172f)) (q (w 0x2bca5d7c48d099e 0x2272579c0cb09da 0x2ebe5d78bb78cd6 0x18e45dcc1290209) (w 0x2e3c5cb84d70ca2 0x2ebc44a8b83113a 0x21e431488ad01ee 0x194431c8b30972f)))) (q (q (q (w 0x2e5c07b82b90216 0x2ebe0538848972f 0x40c14a828d04ba 0xa5607b8b970f6e) (w 0x2e425cbc0a91129 0x194412e88490216 0x182c57940998132 0x2e462468b9695e7)) (q (w 0x25325cbc5d10c41 0x136426f494d890e 0x2ef611e8aec89bf 0x2eda04ccb970131) (w 0x4063078101129a 0xafc4a6c0af1091 0x137c44a8101177f 0x114422983db002a))) (q (q (w 0xa3404a809b1152 0x2efc5c741018c1e 0x404241889509bf 0x2edc5c88a968203) (w 0x2e4626f88950f6e 0xb2c2468af31139 0x3d408687d90866 0x226426f88951722)) (q (w 0x39e04d80e70202 0xae415a8baf0f6d 0xa5404c80e710f2 0x18a445680f710c6) (w 0x10cc1e084348133 0x2645c088b081cf 0x18242b38ad28133 0x3de4548b9e81eb))))) (q (q (q (q (w 0x2292080c6651161 0x2dcc3db410d936a 0x2dc439686a90152 0x123444c88950186) (w 0xc0417f8459090e 0x181451888910c4e 0xb2e1a78898852b 0x18a445682950131)) (q (w 0xb645de409990c6 0x137e09a87b6852b 0x10e2314c48d0c4d 0x12345d94af3899a) (w 0x1134026845096e7 0x1edc15f8a5c9703 0x2e7e35986de9723 0x14fa5d7c5850a79))) (q (q (w 0x12c2294bb3865a 0x21240548b908097 0x116417e830116e6 0x2e3439389451162) (w 0x1c944504b73913a 0x175c12f814f02da 0x30c18085f10c42 0x1ca451080f5105e)) (q (w 0x22545c680af1092 0x12444488459091a 0x2ede2eb825e9723 0x22845dec16d0c42) (w 0x20bc5c88b730be6 0x288405780f51092 0x22544488b8d0e52 0x189c44e848d0922)))) (q (q (q (w 0x1740724b8d914a 0x22644da8b8c977f 0x14ea5c6c8630cfe 0x119c5b84bc1863e) (w 0x2f0e305830105fe 0x2f1618082ff1355 0x1edc55ac2bf1569 0x2bc05488b11092)) (q (w 0x2dc439389450972 0x189c22c848f112a 0x2264305830105fe 0x12e65c688630cfe) (w 0x3d43a789c51355 0x3d6231830105fe 0x16d25e2c4631789 0xfbc2ca8797046a))) (q (q (w 0xbfc1b3854707ca 0x6f25e3c30305fa 0x16d42ca854d02fe 0xfbc3cb823500ca) (w 0x288418182ff07ca 0x15363058bc50e52 0x21e23cbc2331705 0xa3414889c105f2)) (q (w 0x5b40b481d51092 0x6f40df817f031e 0x157c45088a90ffe 0x15341b480510f2e) (w 0x1b843838a21178e 0x20bc5e2872d0e52 0x12e4448846301ea 0x182c04c82fd05fe)))))) (q (q (q (q (q (w 0x2294431867f1132 0x2b6207acb8d136a 0x40a148c41d0902 0xe2a2a6c6390956) (w 0x199c456479787ee 0x129c21949c181ea 0x3d45cc44a78952 0xa3409780fe9707)) (q (w 0x133c5c188790ca2 0x342a689c1113a 0x2e3c44a40998132 0x4d443c40998132) (w 0x22b404c854d8cd2 0x2664e0889d01ea 0x27062e885db1701 0x2e0e08a8b9f04d9))) (q (q (w 0x2e8a5c6c50112a5 0x2e3e2b7861d165e 0x3d4456809916f9 0x2a42a687b68133) (w 0x122c2a6c89501eb 0x225405484de9733 0x2e4c11985b689bf 0x2dd430e856f105e)) (q (w 0x244448587070eda 0x22645b887270e52 0xc0417f84df08fe 0x224443184590bfe) (w 0x2df433488791732 0x212415a895c89bf 0x17b45d088b11142 0x21e426f85e70bd2)))) (q (q (q (w 0x19bc43c44df8cd2 0x22c42c289229727 0x11f40308b8f0bce 0x10840228308971f) (w 0x2d844d380230702 0x22442038781063e 0x17fc2a687ff171e 0x1edc09a8b92971f)) (q (w 0x10c03a47b78152 0x8cc09b81bf036e 0x269c50a866f10f2 0x161445887b7112a) (w 0x2e3c417816d0a7a 0x3da3dbc86309be 0xc7c21c40f78022 0x2e4e0b6825e971f))) (q (q (w 0x177c07a84331129 0x2e8a3dbc4df0f6e 0x19e25ccc89100c2 0x2b4c0c287510dc2) (w 0x22544b78898973f 0x25be26f847708da 0x2b4e2ff8b3715a5 0x2cde18082ff16e1)) (q (w 0x242c298814f0375 0x13c44c8b370e4e 0x2b4c4178a8d06a2 0xbf455288a50aba) (w 0x2a962f485ff0606 0xf6e1b083db0a41 0x14ca5d1c2331729 0x16d42bf854f1582))))) (q (q (q (q (w 0x101c18182fd16d6 0x2a945468ba307b6 0x2cdc393890b0876 0xf6e2f485ff080e) (w 0x20bc299c56b0c39 0x2cdc488876d07b6 0x2c8a1edc5e90bfe 0x13ec0df83c3002a)) (q (w 0x22a45d1852116d6 0x2b4c4178a8d0692 0x1574203809d114a 0xf6c44c809d114a) (w 0xf6e20385e9154a 0x16da552c4210865 0x2a9419983c31746 0x94203806905f6))) (q (q (w 0x1edc450896f07b6 0x252a560c86309be 0x225405a8899083a 0x244407a80e516e2) (w 0x22943bb876d0d52 0x20bc2b58ad30c3a 0xbfc1ed80511582 0x22842f485ff0602)) (q (w 0x218c26f896f0f6e 0xe045b882ca81eb 0x1874452876d1222 0xbfc417856b15a6) (w 0x101c2f485ff0602 0xbec552854c8597 0xb2c1c5806900de 0x137c431840701ea)))) (q (q (q (w 0x3d64b787b71142 0xfca165c5ff0c39 0xe4c35c86f700ba 0x57a1c7c511071e) (w 0xdac0ee838f1732 0x2764298852d0456 0xb2c3b787751216 0x25bc07a88910ad2)) (q (w 0xbfc3db88a10bd2 0x218c18182fd0002 0x2e9455d400184a6 0x17fc30e876f128a) (w 0x2eb207acba1095e 0x16d40cb859f13e6 0x147c45487ff0466 0x2244452882f172a))) (q (q (w 0x3d42b4855d0ad6 0x171a07ac8630002 0xad42db864f0c72 0x21e433088b10b0a) (w 0x147c07a88a10cd2 0x3d600088a90ffe 0x20a0afc0111739 0x22a407b40838b0a)) (q (w 0x133c08040f787f2 0x8ae2ff85328203 0x22920afc8a902bd 0x225444c84ef173e) (w 0x11f423b846d1122 0x17fc28c812f0fb2 0x15ac43180f50002 0xbf6450882f172a))))))) (q (q (q (q (q (q (w 0x2eb2181c47701e9 0xf744f98a8d00d2 0x273c0af88790b42 0x133c26084cd0202) (w 0x22a43ff8303112a 0x137c00082fd0a3e 0x40623e88908003 0x2252000c0f50002)) (q (w 0x2ec400042fd88ee 0x117c30e400181ea 0x10845da40f58bd6 0xe3e27d898e8607) (w 0xe4e000894d1129 0x107c3308a971161 0x16d21edc39309be 0x5fc51543f38b42))) (q (q (w 0xf8417987d9041e 0x88c2d085210a06 0x162c54d80f702be 0x107432686511132) (w 0x22c443c8a970bb6 0x1ffc17f86610cd2 0xf6c11e83011152 0x218c000884909be)) (q (w 0x3de1c98ba50726 0x1b6a1c9c34b0701 0x2e9417e43db8d06 0x14841fa81008a3f) (w 0x269440245338a3e 0x13fc3ec88990196 0xbfc29984e50a06 0x14ce42485ff0602)))) (q (q (q (w 0x4022a6c46d01ed 0x57c33088b10522 0x14cc2a6889909f6 0x218c26f800101ee) (w 0x15362ed864c8203 0x1ae61dd83bf0862 0x1ae40af841f131d 0x14cc080852116fa)) (q (w 0x407b851f0132 0x1562000c86309be 0xbf204cc613069e 0x22b2000c0f70002) (w 0x43207bc0010c4e 0x121c44c88b11722 0x445680f710c6 0x17640f08a028203))) (q (q (w 0x26cc041864f03aa 0x16142d685b70406 0x228445487ff16ea 0x40431f8b730be6) (w 0x1ca438380af1092 0x226444a860b16e2 0x3dc22c8487091a 0xbfc2888001115a)) (q (w 0x189a000c8630602 0x2e4c45040f78926 0x18344528bc70abe 0x111a080c6210bae) (w 0x13ac335887916fe 0xbfc1808a0d02fe 0x1c1c51081011092 0x224423c8bc30e52))))) (q (q (q (q (w 0x182c000889d0972 0x20ba080c8630186 0x1cb4354810115d6 0x11e44318bc30186) (w 0x444e84b91122 0x43615f895c8203 0x406080867f1131 0x4044568001170d)) (q (w 0x16dc1ec85ae8003 0xfdc18f83808203 0x16842d7415f8692 0x12e6211845085fb) (w 0x169226fc5df0a75 0x2e9c29d451f8406 0x1872299c5df0a7e 0x185c13f46b98ede))) (q (q (w 0x14b42578b1e8def 0x95612a86828f6f 0x10c23ecc4a10a15 0x8340ea47ff899e) (w 0x1ae648586b8900b 0x98207cc0f90531 0xf0c1994299857e 0x9ba417c3810efe)) (q (w 0x5438a4863923e 0x224646780110016 0x113c22883591375 0x91c12d48998c26) (w 0x87411348a182da 0x64410f81bc844f 0x22a630a8276914b 0xe2c1ee804506c1)))) (q (q (q (w 0x69c1b5494d8702 0xe5a4b7c71f0672 0x2ca21dbc3b7093a 0xb5c388449d8c26) (w 0xac0bb498f85a6 0x26ee29d81e7134b 0x19342ec8a0d8a7a 0x2efa515c58512ba)) (q (w 0x1ed255dc8610186 0x16e41364ac1857e 0x10843434ad38b7e 0x130c211838e8d0f) (w 0xfd41fe8010871f 0x2ca62f6861c963f 0x182c48fc91f04d9 0x2cde488868d0186))) (q (q (w 0x2dce2ec82b90c9d 0x1fda4a7c4cd129d 0x10445b84b758c0a 0x123436f8807138a) (w 0x205c40789a30672 0x50c0a0860d0cd6 0x24224d1c60b08b2 0x180c27586c7138a)) (q (w 0x5140a1841108b6 0x2df651e880e8d8f 0x1102392c4110e49 0x2dfe19c871f1282) (w 0x170603083390b81 0x50430383390a95 0x12043914b87828a 0x2e4618885308e47)))))) (q (q (q (q (q (w 0x203a5cac6691041 0x2c344124b998cce 0x2e7633486610ff6 0x20825cfc6611049) (w 0x296a5cecaab173a 0x16145934a5b8332 0x204c40b816d1743 0x15225d1c5690ac6)) (q (w 0x19325d2c6dd1442 0x178c12f4ba7899e 0x2dde5bb826e975b 0x2ec60a181410c3a) (w 0x2e8e5d1856f0fdd 0x122c4b685db152d 0x2f0e33487fb099e 0xcd41a7854b102d))) (q (q (w 0x1f342428501089e 0x30c05d898b1016 0x18745d8876d016a 0x2f0c40384770bd6) (w 0x1fdc2ff81450282 0x4bc3e64bc5973a 0x1fdc2ff8bb10176 0x2da23e6c47d173a)) (q (w 0x17a440388130b0a 0x2f1440187cd0bd6 0x1f3633487fb056a 0x1f345d18bc31005) (w 0xbe440285b49763 0x1fbc11384070b1a 0x200c40d813d0ad6 0xad432a87cd1746)))) (q (q (q (w 0x19a43fd896d0c72 0x4f42c28812827b 0x19a43fd82b50caa 0x135c05487aa827b) (w 0x4f65d88807027a 0x1744313851d12d9 0x4f441087cd8c42 0x12444d18802900b)) (q (w 0x28f431386211016 0x2e743fb88050ff6 0x2dfa09ec13d1042 0x504306881709d6) (w 0x204a40dc621100b 0x1fdc061881b177a 0x4f44078479173a 0x268e33f880a9037))) (q (q (w 0x2754221481b9036 0x30c20884eb1747 0x1164247880b100e 0x206c40186270912) (w 0x2e743fb81430282 0x188240dc13d101e 0x5b45d74bb18bee 0x206e5d8881a9787)) (q (w 0x27145d8c0c30881 0x159c19c8b870e9e 0x24225c3c4eb08b2 0x123c40380c313aa) (w 0x205c2758b871006 0x17dc307860d1016 0x504313862108b2 0x5cc50149d58286))))) (q (q (q (q (w 0x2e744ea87f6970f 0x206c3f7813d101e 0x208409e8b989037 0x12045da413d9036) (w 0x2e745ba481b883a 0x4f4331882496eb 0x1c9c5b84b7d96fa 0x18ac2f884110d06)) (q (w 0x189c22c848d100e 0x2e743fb81450286 0xce45ba813d104a 0x26d440b8a311006) (w 0x1b1a0a1cb7d1016 0x201c2f8862b0186 0x20945ce87f71412 0x203c5be880b027a))) (q (q (w 0x2e4c40941458286 0x200c23180c3100a 0x175c5be880b028a 0x203c4ea87ef0c42) (w 0x50e5ce87f70286 0x50c410813d173d 0x38e0c880e2827b 0x22820a1c421127d)) (q (w 0xf741ad4145854e 0x59c0df46838aa6 0x4f405787f282cf 0x1fbe26b86508d8f) (w 0x20163638629100d 0x13ac405c33913ad 0x1fdc40b88031027 0x18443068459091e)))) (q (q (q (w 0x1fcc0a086210c4e 0x203c3638807027a 0x10bc59a4141900a 0x1fde2ed84368d8f) (w 0x1eaa401c1411729 0x1fcc09a87ab814e 0x200c3fd8b99027a 0x296a0a0c1411042)) (q (w 0x5044d148038c2a 0x201632c85488283 0x1fea403c02b0659 0x199c334880f026a) (w 0x16da0a0c1411042 0x1eaa3fdc58b0806 0x4f609e87f30282 0x29a20a0c5f91651))) (q (q (w 0x11fc54b47ab8572 0xae44be47f3883a 0x205e2428b8c901f 0x2caa3c0c48b0f01) (w 0x18544de48218aba 0x3d62fe80f4904b 0x2db2115c5e90455 0x12040af493f8c2e)) (q (w 0xede2b883b682bf 0x1dea4d1c4c71235 0x17d43b5477b8916 0x7e62ae81f88ed7) (w 0x1a6a0a1c0130285 0x182c5b8469b88f2 0x27562428b6e937b 0x1a22392c45d0e49)))))))) (q (q (q (q (q (q (q (w 0x181c51b46898be6 0x218e3058862946f 0x143252dc9fb1675 0x1562284c5090746) (w 0x2d3a286c5550ba6 0x108403e45558ac2 0x15662f9872480fb 0x1c962b2856b11d9)) (q (w 0x2cae4208069115d 0xe5a589c1651625 0x14c2258c4b1096e 0x12de29281570bea) (w 0x2b7609e80a515b9 0xb52086c4d70219 0x1d7c4b942d5802a 0x2c223afc4dd057e))) (q (q (w 0x1ae425b4a6794ce 0x1b5a2fdc5fb0aba 0x7dc140808f0072 0x26fc13781ab04ae) (w 0x8f437086c50d1e 0x7de09e81850c12 0x7dc0d581d904ad 0x61411e86c50d1e)) (q (w 0x7ec25981aa83ef 0x614304856103ea 0x23c0b041f58aaa 0x14c413780210072) (w 0x1afc35e890b0d1a 0x994000823d0bea 0x15840ab86090a4a 0x7da010c13d030a)))) (q (q (q (w 0xe613280010036 0xc5c31684150d25 0xd941da871702c2 0x14c4297884b003a) (w 0x6ac01980390e8a 0x1bd43a98021035a 0x42fa86cb0386 0x15842a583b304ca)) (q (w 0x7d42928609030a 0x15542b98157047a 0x106c3494021827a 0x272434941c38c6a) (w 0x2bf4372862f062e 0x7d609e83b50e1e 0x1a4c33b84130de5 0x840fa86350386))) (q (q (w 0x14bc1b283b503b6 0x17d401c87450a62 0x15cc1d982650002 0x6b401981ab0aaa) (w 0x18240c285610a96 0x6b20e1c13d0a4a 0x16da0fac18700a6 0x2ee20fbc58d045e)) (q (w 0x7a40bc8111000e 0x7ee2ee898283d3 0x25ca117c4d70f69 0x14c21b2c6370996) (w 0x262c383874112de 0x10444ed871d0e42 0xece2f9852508ba 0x2b8a209c3c30ca9))))) (q (q (q (q (w 0x26cc34c84d9098e 0x5fc286859f0b3a 0x1834346891110c6 0x39444383350d3e) (w 0x1ff4030868b088e 0x220c23384eb1116 0x274444080c30c52 0x218a20acaab10c2)) (q (w 0x21f220dc68d1222 0x105641684151412 0x5fc0b6871f1109 0x278a259c1bd037e) (w 0x157c5a5836d0b2a 0x1ac40e88850a4a 0x1e5411a84b300a2 0x1aa43838a211576))) (q (q (w 0xce4220872d0e52 0x2824306887d110e 0x182c06184150c42 0x220c44084eb08ce) (w 0x2aac430862913a2 0x1ac054887e80d7 0x201a035cab50f6a 0x2d5429d853d0782)) (q (w 0xa0c13544158b0a 0xce42a342818502 0x238c2aa88388507 0x149414144b390da) (w 0x15ce33388e08a8f 0x2be2317c4eb0885 0xaf432a463591de 0x122c29046938b1a)))) (q (q (q (w 0x2e422146b9880e 0x181c19c84448daf 0x1c7c1f3826e8dcb 0x90c13746f38c16) (w 0x75c0b146f5818e 0x8ac20d876c82c7 0x3d20ebc46d0186 0x230a07ac89314c2)) (q (w 0xcbc21b47178cc6 0x17f42ff886a8e83 0x15dc3368a6a8ea7 0x218e33088ea8f2b) (w 0x4400580150ecd 0x11fc3ff47678f46 0x104022844e8fff 0x184c1a78a4a9307))) (q (q (w 0xb6406582689393 0x2f427a844293c7 0x298637f83449497 0x4f427984f70e21) (w 0x29ae05e80e48e23 0x19da425c13d1095 0x4f433d4677827a 0x1a1609e86848cf7)) (q (w 0x58233ec13d0cf9 0x4f43654161827a 0x1b3609e86cc8d97 0x21ea364c13d0d91) (w 0x4f459e487b827a 0x86e09e821a956b 0x2bfa059c13d0165 0x4f40c44abb827a)))))) (q (q (q (q (q (w 0x2be609e8b448313 0x16da09ec13d131d 0x1aec0c5498f87ca 0x24408a418b82c2) (w 0x16942d8408f811e 0x9c08281108123 0x7842d84027800e 0x19dc34a410583d6)) (q (w 0x443b1406380c6 0x1a5647380150016 0x26aa35dc685072d 0x172c2a4446588ca) (w 0x1b844d5c98b04de 0x114257ec7770eda 0x1146212861701a6 0x2bfe20385850b6d))) (q (q (w 0x1382209c3c10825 0x2c2632786550c6e 0x2cee0de8023036d 0x234259ec0af1169) (w 0x1ef25a2c47d08ea 0x27ba5a7c0af014e 0x2db628689ef8292 0x40a52bca570a59)) (q (w 0x242204dc09b0952 0xd7422744a988c2 0x73416148999132 0x11cc4624b6f838a) (w 0x9b240fc81f116e 0x2dc611e860b0186 0x180c27c80bd0885 0x2df6119883e96eb)))) (q (q (q (w 0x15dc2bc84070b59 0x14ec403853c971b 0x2e4e2bd8577073e 0x24025cac56f16f9) (w 0x1141ad4b998cda 0x2e7e1bc853a973b 0xd125dcc46d0c39 0x26fa378c70f0de2)) (q (w 0x199c34a4bc5830a 0xea41d2839f178f 0x15e411b840c9793 0x10362bb83a5073e) (w 0x28125bec56516f9 0x16c3564a05830a 0x15ec2bb8bc08d5b 0x10342468b929783))) (q (q (w 0x14ec2d6862706f2 0x10362bd85770af2 0x1b0c4ec847d06dd 0x84445f805f0362) (w 0xea41d282370ece 0x53c29d830d073e 0x16b41f2857b0a7a 0x2e6202fc5790aee)) (q (w 0x15dc2be84e10c9a 0xea41cf83a50d2a 0x1384159879489c3 0x17c5c68bc10d2a) (w 0x72429d853d134a 0x20fc2bd85770afa 0x23f41cf83a9074a 0x24bc42d405f881a))))) (q (q (q (q (w 0x15f42f385ed1202 0x2df402f44e18aee 0x21ca02fc40d11fa 0x10360bf818504ee) (w 0xa0a02fc05f11dd 0x6140eb46c38b96 0x67e0cf827683af 0x10323cac185035d)) (q (w 0x21ca206c617048a 0x55c42d840d0f2a 0x10362b081b1035e 0x233a356c6ad107d) (w 0x19844808477174e 0x103436087730c3a 0x84433388e70d5a 0x158417a85770afa))) (q (q (w 0xea45a08601107e 0x17c2f4839f074a 0xb4c0ef8020881b 0x180411e8bc504ae) (w 0x1af44c5868d0da6 0x55c35f890b0a5e 0x233a010c5610a4a 0x9e20efc9d1015e)) (q (w 0x2d022bec2771552 0xe7c1d283a903be 0x1a520efc40d11fa 0x2d042958a3d0006) (w 0x1e561cf83a50752 0x20fc3ca81df10b5 0x77e20688fd00be 0x18445488245033d)))) (q (q (q (w 0x9a432e8a86833f 0x1af4346898b0836 0x1584061805b035e 0x1164206c1850c02) (w 0x21cc11b87670c4e 0xe7c0e78211033e 0x151417a83a9074a 0x67e0ef805f107e)) (q (w 0x1e564ab866114a5 0x91413e8aa904ed 0x24be32e82689203 0x8dc3b3846d0819) (w 0xea41d2839f0422 0x67c47e81df00be 0x1e52206c83f10e6 0x23f42068901039e))) (q (q (w 0x151417a81cf033e 0x1b1435681b0833f 0x1584108861d0eee 0x17c0ab85f50c02) (w 0x11b40cf885b107e 0x2aac47e41df83be 0x6aa0efc1df081b 0x21cc0c286ad8042)) (q (w 0x216c2fa815703be 0x17c2b08211033e 0x2d0202fc233107e 0x11f423688bf1632) (w 0xea41d2839f0af2 0x268447a419f8af6 0x11640cf88fd00be 0x23d20cfc05f11ea))))))) (q (q (q (q (q (q (w 0x1fa20efc05f136a 0xcd42864767825e 0x23f45c68bc68f2b 0xe7c1d283a903be) (w 0xe96061841a873f 0x20fc02e82310f45 0x2e540cf8b2106da 0x23f2118c1df11fa)) (q (w 0x1d9a1d4c1df1792 0x18743bb86e10cf2 0x15440bf861510e6 0x13840cf857b0a1a) (w 0x15e402f88f50bf2 0x77c47e88bf172a 0x256c118405f8752 0x15dc30e877513b2))) (q (q (w 0x15e42fc84e1033e 0x77c47e88bf172a 0x17e1cf805f066a 0x29820cfc6a9177d) (w 0x17344de41df8d0a 0x269429d423184de 0x31c221439f8a7a 0x17c334888a8753)) (q (w 0x23bc4a8853c89c3 0x15ec2bb81d3039e 0x30c56489bc83a7 0x1db448887770dc2) (w 0x13844da88fc8af7 0x1e8e20e87fe8ecf 0x10323f4ca63086d 0x256c1b3440d89c2)))) (q (q (q (w 0x216c0e9855f0622 0x1ca4370870716e2 0x21cc16689bd0e5a 0x22fc2088339081a) (w 0x121c24888cf11b6 0x222c2bb8579091a 0x23d427088fd00be 0x19ac47341d38ece)) (q (w 0x17c44581d3081b 0x74e27088fd0c4e 0x74c3b3c4590c4d 0x1ab20e9c4e111fa) (w 0x15840c281570bea 0x16b4205840c89c3 0x72411c85770af2 0x74c02f888b039e))) (q (q (w 0x72619c890480bf 0x96a0e7c0bd088d 0x13c02541d38bae 0x24444c581c88097) (w 0x1036027835c8393 0x17c2bb85790b5d 0x14b44fb836680bf 0x55c2fa82568aef)) (q (w 0x1ab62758bb08af3 0x6c23ffcb2f06d9 0x19f210ac153042a 0x8c241fc6c90306) (w 0x8c606180330062 0xb3e16782c90d95 0x6b242dc4d71751 0xe60ab85250072))))) (q (q (q (q (w 0x6ba439c17d0371 0xd161a28033007a 0x222e18a8b170855 0x2b0225ec4d70979) (w 0xad450d48bf856a 0x131426a8ae2919f 0x135609a87ae898b 0x236e43b8aa30fd9)) (q (w 0x239e09381350fc5 0x58e0d68163035d 0x20a2477c669108d 0x4bc3e848f5815e) (w 0x2406203838091fb 0x752482c19b0aad 0x9ec16d82df0292 0x2cca4a8c05f04f2))) (q (q (w 0x27de32a83f10afe 0x2a1200fc01b003d 0x167c2ad4a618cd2 0x8f40a8813e94c7) (w 0x7640d5413f82ae 0x6ae1668267054a 0x7663d982b910c1 0x99e47084d70f85)) (q (w 0xa9645c84d70f75 0x220a2a1c5850a85 0x1eac3d8422f845e 0x2a162ec853a8f57) (w 0x2120eac05f03a9 0x17c49b408580be 0x1da602f8768926f 0x270a4efc05f13bd)))) (q (q (q (w 0x17c15549c380be 0x27ce02f89f28557 0x2a6a4e7c05f139d 0x17c4d94a8780be) (w 0xba602f82e89367 0x792005c05f0015 0x17c11041e580be 0x4602f80108443)) (q (w 0x1a6200ac05f0029 0x17c10b469980be 0xbbe02f82ee842f 0x1bea2e3c05f0b8d) (w 0x17c11346fb80be 0x2a4602f8b1e844f 0x2db216ac05f05a9 0x17c4f74a9b80be))) (q (q (w 0x27be06a827480bf 0x2a8e00580150e71 0x2c554c0150e5d 0x2b061fe83f51522) (w 0x98a564c5950b69 0x1b9215dc0a90576 0x4bc3d4493b9276 0x14f2473c8e70f82)) (q (w 0x97a58bc1690b12 0x277258cc14b028e 0x2cbe4298b1f826a 0x1bf600580150df9) (w 0x2112599c5250a5d 0x445544b6d815e 0x2bc4294aa98016 0x2e3619d844496fb)))))) (q (q (q (q (q (w 0x21525c9c5250a61 0x3345c64b95815e 0x2e6611a81bc971b 0x2e9e10f822903a9) (w 0x4d43eb41b98372 0xb940ea4bb18252 0x17744ca42e585ce 0x3d606180f49783)) (q (w 0x1bf224fc62d093d 0x44551462d8022 0x2a8e16d81d48dfb 0x8cc5e4c2f91686) (w 0x1ed25e5cb13056a 0x2f36430888f133a 0x22a25e7c57f0a5d 0x2a44734bd1832a))) (q (q (w 0x1ed45e0825c91cf 0x220c44780a9117e 0x28e443648e791ce 0x21b458688ea9473) (w 0x8cc4a68a789783 0x27be0c989ee97a7 0x198427c866711cd 0x2f5609787d291cf)) (q (w 0x199c4738853108e 0x2c343d948e789f2 0x2f0405481350f96 0x239c333866101ea) (w 0x2a43308bcc97af 0xb944c240f581ea 0x3d215ec2bd1366 0x211a07ac8e717ae)))) (q (q (q (w 0x3d4473c853163e 0xb7c55140f58cce 0x2f3633388829547 0x1a125ebc66710a5) (w 0x222a5ecc0a3015a 0x222e48589450a4a 0x3d6057866901e9 0x2f6e19c8913087d)) (q (w 0x2a1656d85851509 0x2f7659d817d036d 0x22ba5efc3f70b49 0x1c7a5f0c0d5019e) (w 0x155a4a0c6e51282 0x199448146838d06 0x2f9605487c097c7 0xba25f3c0a90f51))) (q (q (w 0x2fa612289fb12a2 0x2e620b4c1691405 0x167c2a94beb80e2 0x2fbe028836a97db) (w 0x2d6c4de4bf18e0e 0x63e0c781bc96b7 0x1e625f9c5030f31 0x2fd632a86370b16)) (q (w 0x276a5fbc5a10b65 0x22ba49dc4111276 0x16440ea4bf98086 0x280e50181d48b23) (w 0x143a5fdc3c10659 0x29d45014bfd873a 0x6fc0ff89b31142 0x25fc52e48a18376))))) (q (q (q (q (w 0x22823c1c5f30f06 0x6ea450c16d130e 0x198c43641bb82fe 0xd9c2ca895a92ff) (w 0x28ea1b3c3390a8e 0x256e31085d1132a 0x1eec0fdc1fb1329 0x7ec3e14a038152)) (q (w 0x5940ea4a758152 0x2ffe12e8263048e 0x1a40c742ab8556 0xaac124821d0e5e) (w 0x2c2c3e5825d120e 0x26f20c7c0a91632 0x2adc441421d866a 0x30065cb896c8557))) (q (q (w 0x215c43289130dc9 0x53c0dd4c03909a 0x6ee20885591282 0x2fea3b8c7710855) (w 0x174c5d7853b02de 0x18fc4958b550c42 0x1edc2154c058a56 0xae442347b78be6)) (q (w 0x168453c4c078f62 0x2e9c0ea87991813 0x195431c86370b16 0x101c4cd88230ca2) (w 0x2e3419d89129817 0x2d4c072433b8c16 0xeec0b7832c9227 0x19342ec853b0a7a)))) (q (q (q (w 0x2e3609a8a7e96a7 0x2234606c13507a1 0x23a4608c665181f 0x26741e84c1381ea) (w 0x21d460980f51206 0x3056555899d81ea 0x28ea51cc0bd1471 0x21844368c17826a)) (q (w 0x21da60acc150cca 0x3054555886d12b6 0x2f2c446495b933a 0x208c33189030cd6) (w 0x2aac4cec0f510ea 0x19ac55b88609797 0x26745e5866310ee 0x190c351495b92b6))) (w 0xd9c2bf87708c87 0x1c744c583110a4a 0x10444ed87210e0e 0x6cf))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1026920227353051177),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1333122667058085893),(16,89767022214937607485693993),(19,544759510679549850211432243333),(26,8412688192243150422148),(28,4828598669015099560052797649971023293461110822),(31,129659876868988179732037639),(37,9076770979996205637767),(47,1040433780048076967),(49,178283314408939000453610389508),(53,1139547607808778304),(60,126035128835749417312296977),(62,1026939476592099475),(65,139103590383803),(66,4422080338314117699579800034803847),(71,1288081174635470867),(72,8707899145068238733486),(76,1071983719337238694),(77,116010960257179),(78,8523368657784785150088),(89,25389877416327517323706372),(113,1108012515215138985),(115,118761551708365),(119,84930876043463644256976904),(122,66527433515093),(123,1121519466880598216),(124,75564874335441879278280851),(128,15839387824),(130,130855843766437),(134,1139536614907093149),(158,262470492037476332793527459884),(159,421967748591690496340153399992239440052228),(160,1693419987324829749),(161,7969952817076222886035),(162,1031430430090764457),(175,1031442526463713481),(176,1823994134176776196),(177,6004316231099598000573751083728900),(179,792728653515522181),(180,1139536614974136489),(187,810742502202318980),(188,1026915284316102788),(189,1026919682362613892),(190,1026919682631049348),(196,421967749342159459622661963987299036446724),(197,252559716987521837668862312452),(199,76169743096133514473472085),(203,1040442026653720711),(206,819750800968704134),(207,1950107022062174225),(208,1035927981531652230),(213,3523920656295416308767243135123811084408160279),(220,6862949995027451101320),(221,3428063973841384418826050276499478),(225,59488956659663841706005026728650768388),(228,8376927351593283010995480424947750),(231,3468384250458057990152),(233,135802303979684),(234,102266259734690),(235,36573806527536961952342057),(236,9334903781686459678748),(239,252563344724350999821138575364),(242,9335043396581027332258),(244,37887561966790434683153743409923268765),(250,10920940922624901677063),(251,139102180974737),(252,4464598511229095051300),(253,139103321890973),(258,1107986125795221654),(266,89464348029149190027550728),(267,9335178503470605254818),(269,32038895664264827462058000),(270,12618469211127530799159),(272,869296994543485073),(275,869296994543542434),(277,13872496534515737878569),(279,9335047902374241239068),(280,846844682976048207787150352391),(296,837769598330101906),(298,1032478869355459468289500422181),(307,9335079443514820132892),(308,1396149973036613654),(312,819741999438938135),(313,609133602681357536392912289938),(314,104465886920854),(318,1107989974220185750),(320,11437512783995016241190),(321,886400735498763035597200875593),(323,126035017979635242799349786),(328,1139528917520589001),(330,1396180759362314271),(332,1139510223473770653),(338,9335047906772287815708),(341,9335174020761698172992),(349,7084364971505540046912),(350,626454788375702785757317161110),(357,13872496542763149099063),(359,1819512527936544812),(362,981897982156251301),(370,860288145685758111),(372,9076662876011016503446),(375,68916815471344631917691080),(381,80273342496835),(382,129756265054383),(385,1031443076219478163),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(395,11953868503918762827780),(398,7969916788280344584325),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(413,2109588502523850122465329180377095),(417,105565330874422),(418,6612798422729536300421297610293289),(419,15053002578593220976646),(429,963883583378350214),(430,1035941177416278150),(431,1035945575462789254),(432,1035945575865442438),(434,139102919237789),(435,19608465954864194456971188339949084745),(455,1139534415481462938),(456,1117012568382709880),(457,8523368653936427344068),(458,89464348038150891455676424),(459,15053020595190753755202),(461,923326993851793540),(463,8707894651362471149736),(464,932334193106534532),(466,15237433991633413005350),(467,986377388634980484),(468,846786653651262990050518294547),(469,119860593524899),(471,139102516781244),(472,138551350992993),(473,2109625644956638050465994297081897),(475,15053034108739421585474),(476,99517749076101),(482,887303695062114436),(484,1067447680156934276),(488,136349911810133),(493,93998484012079937745469490),(499,2941239),(504,1139531664621740196),(505,114363102265519),(512,138555311235258),(518,1035941177416278183),(521,139101979844796),(522,9335174023513498091720),(525,124825059259460919339827222),(544,12617996333166656798742),(547,3468384250458057916424),(551,999917878962077846),(552,999917878961954963),(554,1013428127551529110),(562,12618117935304398225478),(568,3246906210388898136072),(580,16711868617),(590,1040449725718405270),(591,126035128804232467466305562),(594,8191327264457543311495),(595,120411020501147),(596,12618104422856248696854),(600,123314344747336099095494722),(601,886434589627921210525738639456),(603,107598235332395619655786537),(604,9076798003793396162710),(605,999917878961037335),(606,1139534412930908317),(607,8412670170691841892436),(610,8302030241949530955840),(618,1013416030305058844),(623,129757741736132),(624,3800484172986658979881),(627,12987503176741796118608),(631,1040453574143418569),(644,123160269340830),(646,130857387475110),(649,31133566412661804285370376),(650,163283382485000),(655,131407076245681),(660,15436906723),(665,8449559153044570308740),(673,139103590449316),(675,886400735498763035597402202185),(678,139104060408019),(682,13208364209366676987945),(684,31133566489239492302766102),(697,125359358943332),(698,13134604256868827963460),(699,19275996696640531701773554442528407620),(700,11363649245956354228265),(701,113945612326644795832778807),(702,74357424264358147099312296),(705,1639378441399271468),(712,9335119980315284979874),(713,1135037413527748780),(717,1648378493358686254),(722,131407076245678),(736,3800466176181677662239),(737,116561118240852),(739,106115355779234),(743,12617949347),(765,299616552156315041901262053417),(786,16711876791),(788,16711950549),(790,981897982156013608),(791,103367511445549738097262614),(794,1026940575633997924),(798,138555311210682),(801,1032479775975983161421356310596),(827,1751936540138848260),(828,170427993604127),(829,1769950938648330244),(830,1787965337157812228),(831,2040023),(832,396347006328758280),(833,74357461319992925010313350),(834,1842008532686258180),(835,959366236768223379),(836,1032474637598514425730978979908),(837,255044061096568090691153240086),(838,3383607),(839,3547445),(840,106115489980583),(841,139102986346669),(842,1008926177124515936),(843,14462598659849064669190),(844,76473634929162033890295970),(845,12101532540045925842961),(846,36574359997418665274425352),(851,3514649),(852,3547417),(854,12618009843965538910263),(855,3547421),(856,3383583),(857,3514655),(858,3547423),(860,1013431976714739913),(861,262470492037476332790507159556),(864,3481897),(865,886400735498763035596462563379),(866,3547433),(867,8707903660213745164501),(868,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(871,8523395679932775022793),(873,3416373),(875,103367511432038939215151123),(876,2548009),(880,3547447),(881,3219773),(882,103366958002694580072947734),(883,80273342496875),(884,2629943),(887,3547457),(888,2150187984958800258232302042628102),(889,255046176679795867854066466838),(890,11437512798288398827539),(891,7932955736241568268438),(893,65894390187793823386845316),(894,981897982156128310),(898,3449161),(899,3481929),(900,2941257),(902,1026900988382969956),(903,14610298737421724516418),(904,262472003526792244406432153644),(905,900800198816596040),(906,954843394345042004),(907,138551887667272),(908,864771401797632064),(909,108202698242201285109932073),(911,13208332683068834390054),(913,118211795820677),(914,1035953266741813289),(917,17282053251296826546188019068156821526),(919,1134987379439861884),(920,963850593599782998),(924,819735405523927094),(927,6896603642159452267358795009269842),(928,68916889244808478203641988),(931,2941225),(932,7969930301278451204229),(933,2924825),(934,108505446165401113207676950),(937,117659958976631),(941,1035908187637710950),(942,74357461319984127709347974),(943,139102516584605),(944,68916741666351189388239046),(945,1008886589873487968),(946,810728206269186100),(947,2039897),(948,1040435979809554582),(949,107598382910851808959569961),(952,19275996696640531701791573239889805380),(956,126034354072493372836585513),(957,9335065928324670046342),(958,1026930674324283433),(959,972891882211819653),(960,1031448024021803144),(961,5131915149886374635483264969228356),(966,1026920232789541001),(970,130857387212871),(971,972891332455989384),(972,1117012568181407864),(977,1139534415213011140),(981,76473782494092579695919132),(987,484618587817305862075757153863399555874884),(988,1040455772025577638),(998,1139547610023469237),(999,711649014467035166),(1004,1008928926910234782),(1005,968374537145335958),(1012,7221082576900328287710876795682852),(1015,1139548159779242141),(1017,139103322169557),(1019,138003474981060),(1021,139103322087600),(1023,113945095817806883876028424),(1024,12654997893409333985302),(1025,1071983720276615343),(1026,108203214755541699262930982),(1027,954875284611965093),(1029,255044061096568090691153338406),(1031,139101979811997),(1033,255044967790932801663034368038),(1035,1013428127148531847),(1037,125908511531209),(1038,125906229469331),(1039,963886881912594521),(1040,13208413752811003355174),(1042,1040432131183337631),(1047,71637267500358471861739718),(1048,125358553636981),(1055,17613609726801645310645872814238875652),(1061,3969690553638714945877731433676775144420655140),(1069,1139540463197888669),(1073,138553498476640),(1074,8486403092793753395252),(1081,564555066070044689668406050948),(1085,65969876167093161339265914265216925700),(1093,8458052038247732569181269674049613),(1096,981901280825409620),(1097,12618117933655130808342),(1099,138553766912117),(1100,4503229787095005882048728666259588),(1101,1013431976714764495),(1103,125356406153333),(1104,1139536611954204808),(1105,8412616116501197168692),(1106,127005338443912),(1107,9298185943824139755625),(1108,1040435979809603750),(1109,93393799696301145501483044),(1111,1116972980930379896),(1113,1117009263874285657),(1119,1139514621720789020),(1127,139102986444981),(1133,76169447826614099730939934),(1139,810700715189600308),(1143,105565196853300),(1146,98967321485352),(1150,1013416030305058846),(1152,1013428676904665284),(1154,9076838540037124972679),(1155,103366241099909),(1156,103367511432038939215175702),(1157,3416421),(1158,1540284404713701407),(1159,106115020243101),(1160,3383639),(1161,31435318297265438351081480),(1162,2089320948503085798949074168365064),(1163,7261870196598804012851693875413014),(1164,626466576952123676612821041328),(1165,120960977666261),(1166,35666780058375670506635281),(1167,6937351642940008283642415571984406),(1168,138003475005653),(1169,1139540462862532821),(1170,11437512784544503603222),(1171,11437373172956055117855),(1172,972894631594893445),(1173,1067452076055625780),(1174,1067469668241670228),(1175,11437481277489053745174),(1176,139104798736604),(1177,1135030814108516382),(1178,1134975282261262366),(1179,869299742987010207),(1180,8006751685094735937600),(1181,255046176864330880180107681814),(1182,1116958684728524830),(1183,7969961830873688367239),(1184,255046176716752421241219235862),(1185,2548021),(1186,3416405),(1187,139103590695108),(1188,968378385771675798),(1189,8523368657784919367830),(1190,72241804197143180798927044),(1191,8302007727800893153481),(1192,9076667379610442629270),(1193,8191327264457543114887),(1194,8412724170455587283040),(1195,16577429685),(1196,972894631259349149),(1197,6678482520200327110710),(1198,139103590645948),(1199,139104060145843),(1200,16711876823),(1201,972887478728573000),(1202,138555109081185),(1203,12617949331),(1204,106115624304809),(1205,7933005284632488460420),(1206,1139548159443738805),(1207,487338849888236706186831970438570788069413),(1208,120960574963781),(1209,1139548159443640477),(1210,12617998517),(1211,1139529467276443805),(1212,972890232944377992),(1213,139102986543292),(1214,139101979771037),(1215,123157517148214),(1216,74356907868128918866485383),(1217,999917878961578119),(1218,855784546259771542),(1219,11342733448),(1220,139102986403949),(1221,3383655),(1222,139104194699472),(1223,15839133777),(1224,9335065933273479381197),(1225,123158188204128),(1226,1139548159779184797),(1227,131407076188334),(1228,130855844028613),(1229,139102180974761),(1231,106114214838408),(1232,16711999704),(1233,139102919524565),(1234,887308094182588581),(1235,1031448573777617060),(1236,9076816018191502762162),(1237,8377402724799867251619418779992086),(1238,136905708183753),(1239,1396198901773951014),(1240,1031427681043259565),(1241,1139514621721690274),(1242,2040039),(1243,11363716799950899028004),(1244,12282405028),(1245,71335072983966311997833381),(1246,12617969311018801217591),(1247,11437512784544503603238),(1248,1130525566757953671),(1249,1139514621251829917),(1250,3514711),(1251,2810167),(1252,8523409192380991725769),(1253,9335160511064878760114),(1254,8412616123095850721344),(1255,1135037963283595468),(1256,16711868629),(1257,11474298200596664598550),(1258,1013430876867518665),(1259,28413003779752412666306598),(1260,3514697),(1261,102762421323925919114084425),(1262,12080873557),(1263,1135037963283333292),(1264,99135643847059385736527913),(1265,1396163716931960863),(1266,1261056276927004689),(1267,117658348167263),(1268,9076816018191838306482),(1269,8412616116498780954676),(1270,103366375415972),(1271,855784545857036423),(1272,99135754527523827993837609),(1273,869298644079460514),(1274,75566055071195379098968221),(1275,7221164283057729943135951023546436),(1276,109961632456776),(1277,12148162733),(1278,105565196656692),(1279,136352864411737),(1280,92368641007625),(1281,9335065921176501657672),(1282,11437445230550092947487),(1283,105564391350312),(1284,16711852233),(1285,217903744076384856869003640854),(1286,8707894651363075195048),(1287,138551351017569),(1288,963857187447693335),(1289,9224227824150620070042),(1290,1031448573777313925),(1291,89464237222577360865640456),(1292,1031445275444158597),(1293,139102986404021),(1294,1135024764445753439),(1295,9076811516241478590614),(1296,3481959),(1297,125909249663140),(1298,118761685950660),(1299,138551887863880),(1300,107598678076773038303895588),(1301,1139536614571540648),(1302,8523404687681584226503),(1303,10920940906132697063462),(1304,16711950537),(1305,136904701649097),(1306,1540287703248609311),(1307,1022571721747150195846537592854),(1308,7121262920366465400855),(1309,100066027806774),(1310,16711950551),(1311,12617965749),(1312,8302003217603390636168),(1313,136905708282069),(1314,117658348609669),(1315,74357239914028594649227462),(1316,123709488275652),(1317,103367511418528140333039647),(1318,972895730301067411),(1319,9150553435095270719608),(1320,109960826789897),(1321,869298644079460476),(1322,1107994922022486151),(1323,19275996696640531701773550594036367368),(1324,125909249466541),(1325,68010194880092556976603304),(1326,6896645719727638112269359454502980),(1327,11474343210751126437896),(1328,16913006713),(1329,9076838540037124907174),(1330,103366240837765),(1331,1035937876733272169),(1332,139105000005820),(1333,1261056280014086152),(1334,138552827387990),(1335,138552693170260),(1336,138553901129830),(1337,138550679904310),(1338,9335079445719279239253),(1339,15235195044),(1340,130856984846512),(1341,1040432131183132807),(1342,17282053251296826546201529867038933014),(1343,136352327770232),(1344,125906229543045),(1345,1108016912255041711),(1346,139103590645956),(1347,1139516821281816738),(1348,1040435979809603759),(1349,1040435979809628310),(1350,1013428676904665224),(1351,1117002666804453463),(1352,1013429776953188487),(1353,103367511432038389325045782),(1354,16912769145),(1355,1139534415280120018),(1356,138550545686580),(1357,8781690619463803961513),(1358,1135011022027219100),(1359,1108016365720871110),(1360,846786653983331405525146026057),(1361,869299743725289634),(1362,120960776315027),(1363,9298185943824139460677),(1364,1135026966690889852),(1365,2039991),(1366,484613600473864605426766289015946265002006),(1367,8458230324885248585012813404741700),(1368,1116998821131255824),(1369,9261373529272213880982),(1370,14905446628855839596585),(1371,139104932602037),(1372,968371787091099795),(1373,3099395317541934088198),(1374,9076798002144061571143),(1375,1067478469435760772),(1376,9298172442926567202940),(1377,9076667379610442522774),(1378,7859218307238809895077),(1379,104465885880343),(1380,13960085615),(1381,138549740380200),(1382,139102986404027),(1383,1026932878649893029),(1384,136350716665896),(1385,1396180210076278806),(1386,886400735277397602011667947561),(1387,1139534415280120004),(1388,9335025395928628043977),(1389,139105000005852),(1390,222655534047238),(1391,1139531116745236690),(1392,138549739921448),(1393,981897982156210240),(1394,812120101569158107083049582600),(1395,125908041703600),(1396,93696104699460626541625351),(1397,1261056279074643990),(1398,11437512784544503578655),(1399,120960709206217),(1400,107603142224867673034735684),(1401,1013428677710028996),(1402,9150553421901131186296),(1403,108314513285254),(1404,3813588059840100953666047759917634908878028804),(1405,105563585945664),(1406,933442456991607486040481513494),(1407,1139536614907257008),(1408,123156577591336),(1409,4990042280206309504225034221305990),(1410,1139542110049312935),(1411,9298127387684947132540),(1412,76473265962750964663812252),(1413,869298644079050780),(1414,139101174423733),(1415,11437512804885938495510),(1416,107598678076773038438522948),(1417,9334921796642577686697),(1418,1139531664957284516),(1419,125909249401001),(1420,1482915),(1421,120960709206212),(1422,905332389907144840),(1423,123708011610197),(1424,99135754527527676485877801),(1425,108312969494662),(1426,1026920232789540996),(1427,129757876101284),(1428,13872496543862660726837),(1429,74960817064825511073480744),(1430,968378385771700374),(1431,869293690572152884),(1432,8043649713130565755026),(1433,107598678076773038438522916),(1434,129757876101316),(1435,15237433991633413062711),(1436,9076770979996407218326),(1437,96768366002309),(1438,116561654906933),(1439,1108012517094252719),(1440,981902380337037398),(1441,869298094457880751),(1442,136353669652553),(1443,7969961829224622252167),(1444,9335169515514481582200),(1445,19608344260406572436277187413438677014),(1446,16644571233),(1447,14228357173),(1448,139104932954332),(1449,626468994951359376459520606377),(1450,139104932896988),(1451,106115154485405),(1452,139104060407987),(1453,19608222563471558921442954922405847078),(1454,139104798384309),(1455,6673378279763901587705455291572292),(1456,8449622216635707965641),(1457,123709823836373),(1458,69520245214845237038596230),(1459,136904298897591),(1460,1139540463198052540),(1461,129757473218736),(1462,100067638419510),(1463,864795044384989340),(1464,1396163717401862197),(1465,1139540463332106397),(1466,1540279456911474719),(1467,13909376486572957155350),(1468,9224480049372071608498),(1469,11437512786193771020310),(1470,123157382692949),(1471,255046176938117856474140295190),(1472,9076798002144061571207),(1473,292182261315754679271159971862),(1474,9076870067985174880457),(1475,1139536614974202029),(1476,1013431976714764489),(1477,1013431976714756297),(1478,1117016413183123576),(1479,1031445275444158665),(1480,881448370657337264749968695332),(1481,107598678058758090038738980),(1482,125356405981269),(1483,2056441),(1484,92919873806472),(1485,125906699329705),(1486,963883583378350217),(1487,8707894651364954480841),(1488,139103724937380),(1489,2393557092557860895833533362520086),(1490,93998336402091954316001318),(1491,102266461036706),(1492,1139540462862344349),(1493,1139548159443738781),(1494,14161453220),(1495,139103590695076),(1496,123705594740766),(1497,69219342056134121580953732),(1498,1031443076219551945),(1499,16577372324),(1500,13872496543863466164311),(1501,609136323133386549133479051398),(1502,136904567070889),(1503,1261056279074488337),(1504,8265010639264086229046),(1505,1139536614974202025),(1506,93696104915640006664953897),(1507,1008926177124515961),(1508,7121289989798959087778),(1510,123158188204096),(1511,107603142224867673034735652),(1512,1040435979809603753),(1513,4665511347147453021144332090482857),(1514,1013416031110463518),(1515,123157382897716),(1516,224855832674310),(1517,19608222563470349995623340293432573960),(1518,8412526042313049579686),(1519,1076486768806142126),(1520,9150409306713055330424),(1521,138555109081153),(1522,123155772080213),(1523,86871888273438),(1524,1107986125795115158),(1525,110512261349521),(1526,1108012517094187174),(1527,99136972084698533400723524),(1528,128453423210353290887348292),(1529,74961702855362755492569208),(1530,76473819473163965187981432),(1531,1062963875161702575),(1532,9150337241971252297848),(1533,995412079304810628),(1534,1004420378473898142),(1535,846776247426293922),(1536,1139547609687924917),(1537,313093011918249256068177403744641647558664),(1538,626472923960237088608303259700),(1539,9334903780586948034588),(1540,1013423729102160047),(1541,626472621581244261708644819064),(1542,1117016415599001685),(1543,1117016410699767872),(1544,1117016411035598933),(1545,9150148067694406721621),(1547,1013416031244951606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a43e482bf0f05 0x1a8e07a84110622 0xcb42ec84d315b5 0x22842a18baf004a) (w 0x230435188f102da 0x9607a89030852 0x240c15f84d71815 0x3d4474802507a2)) (q (w 0x19ac012cc1308c2 0x17cc1888a5c8d47 0x1c745cd88f08e3b 0xe2a38ec2b51182) (w 0x241c4b383911656 0xc341e881a306ca 0x2e6c47885f314ba 0x12a439389450e3a))) (q (q (w 0xad422d841109d6 0x1444214843b092a 0x240c351888d0186 0x182c07a80250cc6) (w 0x2fbc0dd402592b6 0x1c1c19c88f3154e 0x104446186e50e52 0x11840618bbd0723)) (q (w 0x199447588f91462 0x190c393445b936a 0x6ec5f88728892b 0x2a43e283390dca) (w 0x280c06183110822 0x124c4ca8459136a 0x174431384290876 0x2a43e146438c42)))) (q (q (q (w 0x124c4ca86430d47 0x1744313843b0852 0xafc4ab46438c42 0x18843218a3117ca) (w 0x116c31085d31786 0x1f1222dc95b004a 0x221c09a86438152 0x26f424a83908e3b)) (q (w 0xce429283670186 0x10442f983110e3a 0x4d435143678c16 0xd9e1b388850723) (w 0x21f424ac13513f1 0x26d45188bbd06ce 0x243a1b3c62708b2 0x220c5f286210bae))) (q (q (w 0x256c012845b06ce 0x300428e82aa86cf 0x116c1b3862700d6 0x5b40e942ab804a) (w 0x198c0c7888e83a7 0x10a431384930cd6 0xaac28880250876 0x18845ae806a831f)) (q (w 0x63c22dc66b06cf 0x6ea012c0250556 0x104442b8c0300a2 0x63e4f58855109a) (w 0x6ee05481350f61 0x217c331866511cd 0x30c0c742ab804a 0x214c5188c05031f))))) (q (q (q (q (w 0x26d431384590cd6 0x217455588450852 0x17c5f646a381ea 0x1b0c136405f83aa) (w 0x1cb439486e11442 0xaaa361c60b0dca 0x63a351c0250d46 0x63e07a885d1462)) (q (w 0x6fc02186910341 0x15fc297814f036e 0x242c4ee82b90c9e 0x13ac06184a90e4e) (w 0x17cc292818f10a6 0x2aac422860b10aa 0x17444da88570466 0x211c31384590c42))) (q (q (w 0x3d442e82ab0d46 0x2e7c2db418f804a 0x63c60285850343 0x8cc31086270ba6) (w 0xaac21486a3108e 0x9607a802510ba 0xe1c1c583d506c1 0x13dc19f8b4a831f)) (q (w 0xb345b842ab8c06 0x12a652a8306870f 0x1a8e06780d50e5d 0x9fa390c6e116e1) (w 0x198c474478385ce 0x228605780248f63 0x220a473c3ff0b6d 0x6da483c6650cc6)))) (q (q (q (w 0x21da487c1470292 0xcfc35d495b9556 0x2004484433f8682 0x267611e8b7a9003) (w 0xabc4e18ba705f9 0x20c5d38100855f 0x752080c585055e 0x9fc2f0824b17da)) (q (w 0x2daa157c61505ca 0x2a9e32a8a5d85ee 0x1f225bdc13511d1 0x16345e44b9f814e) (w 0x3c408c4bc98466 0x251448587b681e3 0x1ede0a38bae8233 0x70a5e5caab10d9))) (q (q (w 0x55409f4bef9316 0x5562e88a68827f 0x95a5f8c9b511c5 0x2f14169813f0356) (w 0x8f437086c50d1e 0x1cf43628bee827f 0x14940ab852f0e8a 0x27ac1d941ab847a)) (q (w 0x211a1d9c36310aa 0x1024564406b80d6 0x27943c88549046e 0x1a2c34f85cb109a) (w 0x30c0c2841b1746 0x1a2e09b8a508a93 0x2502564c12f0fc9 0x211442681850186)))))) (q (q (q (q (q (w 0x1474311494190ae 0x30c3a685488c47 0x180c2088857108a 0x18443068b5d09d6) (w 0x9722a4c0af0c42 0x1524414874d856a 0x18842eb88a1015e 0x2fbe3f789dc8a93)) (q (w 0x2fbc602c2b913b9 0x2fbe2e88b5d10a6 0x304e27c82d91001 0x2bc2a48bef0c41) (w 0x9dc348857c8a93 0x3056057806a97df 0x181c14145498a92 0x30662ce850c8507))) (q (q (w 0x194260dc3330709 0xadc0be4c1d8c6e 0xbe42c68936983f 0x8cc0d04c218c9e) (w 0x2d7442b41a18b0a 0x308e310860d015e 0x197a612cb5d11e9 0x2f642ca83970c62)) (q (w 0xf941f480810b6a 0x145c08b8791062a 0x12bc16381310856 0x49c32882f90fa6) (w 0x8cc2f989dd0572 0x251439686b50822 0x1e1448887330e4e 0x30c2758909138a)))) (q (q (q (w 0x30940578367108a 0x184400085f70ba2 0x15243108c230ac2 0x214c518884c862b) (w 0xc54057836707d3 0xc562a48c230abe 0x174442a80a90f55 0x188418a80af16ba)) (q (w 0x2bc4234315982a 0xd9c05788588857 0x16742da4315862a 0x18c60658c128a93) (w 0x269419682b70825 0x161429d853d0056 0x7fc28647ab8a4e 0xc8c0ba853e9213))) (q (q (w 0x2696209832c8647 0xfdc2db4b5d82ea 0x18dc2e3831b05aa 0x1df216ac53d0a76) (w 0x2382609c8330f56 0x161460ac8390ad6 0x308e2da85af080e 0x1fc42b58baf1029)) (q (w 0x22a240ac147029a 0x89c0de4c258496 0x176416a4987930e 0xb562c28a690106) (w 0x171c5b5866711c5 0x1c942c282d50552 0x20a2613c819107a 0x2d72614c8550ad6))))) (q (q (q (q (w 0x1eac29e853b056a 0x299c41d85270b0a 0x5bc4d2853a96bb 0x26962938baf0b0a) (w 0x1f763ee82d50fc9 0x29a425785d90e7d 0x1faa39fc58512ba 0x21d4093823b0c62)) (q (w 0x180c1e88b0d04ba 0x30ae18a80af10ba 0xad4616c0af10b9 0x30b2615c3151856) (w 0x2e941374c2f862a 0x1faa5d2c5bf0b76 0x2c4c5514c31825e 0x301615a8c049627))) (q (q (w 0x1fe443382d510dd 0x30d616a88e09867 0x4bc3ee4c379172 0x68c60988bc8fbb) (w 0x68c40a4c138aca 0x213416a8c28902b 0x1f0a61cc8150346 0x30dc39f856b026a)) (q (w 0x15ac2f584110cce 0x1c9c4a280f5102a 0x2c3461980c31126 0x2bc61c856b0152) (w 0x13e43ee4c3381ea 0x205461984eb186e 0x308a619c0f50ad6 0x68c61385c70b3e)))) (q (q (q (w 0x199c2148c13102a 0xad454380f50aca 0x3d440a8c330552 0x2cbe0578b2e902b) (w 0x2a426a4c138cce 0x2054333883909ab 0x2fb453c88e29847 0x91c0ea8691041a)) (q (w 0x97415281650bc2 0x2a4467895704c6 0x28e2152c23305f2 0x15741524a398186) (w 0xe4461b4c2781ea 0x1c9c4a28c270e7e 0xbe45898a391126 0x17ac2088c230466))) (q (q (w 0x243a39fcc130cce 0x1cfc3f888938466 0x23f441c473f902a 0x28e62758b2e921f) (w 0x1f7461b4b2f8e7e 0x13e4152890e8fbb 0x2cbc07a855d09d6 0x13ac27c88150fba)) (q (w 0x99c46742a58e7e 0x28e2133c0a91736 0x30ac39f82a50b9e 0x1cfe2cf8a78854b) (w 0xa923eec18d17b9 0x167c54342a5980a 0x24ac11989a50b5e 0x18fc3fa88a310ae))))))) (q (q (q (q (q (q (w 0x15a42b18b5d015e 0x10a461780f50ade 0x27da40ac2a506c6 0x251448589db095e) (w 0x171a487c3110be6 0x199c13349458106 0xad41b1842916ba 0x30ac07a85690ade)) (q (w 0x2b8a133c2a5102a 0x29a42d786370b3a 0x14ec0f381e10826 0x1614293853d073e) (w 0x15ac2b28885110e 0xd2c60c41e18346 0xa96133842a83cf 0x2d405e82af0fad))) (q (q (w 0x6cc15d42af8ffa 0x16740f385b50322 0xd944be8ae307ee 0x15220d9c0a90f6a) (w 0x6cc44342bb87ee 0xa942b5882d0aba 0x223407a856910fa 0x2f320d9c267062a)) (q (w 0x26cc2cf821f14f2 0x20b415287fd0366 0x221c2b4887d0ad6 0xc5444680f50aba) (w 0xfdc2d641b384ce 0x18dc0ea8ae30b3e 0x16143fe8a690106 0x16bc1b889088857)))) (q (q (q (w 0x10ac4d9859f0b5a 0x149c5c3853b0636 0x15bc2b2887d110e 0x6e2215c5850ffa) (w 0x16bc2db8b0506f6 0xab42b1821f10fa 0x149c53488871366 0x5b42a1853d0bb2)) (q (w 0x22142c2842b105a 0x223407a87fd0366 0x6ce152831504ce 0xd2c34c41b98cd6) (w 0x208c31b86450f32 0xa96265865084cf 0x752133c5d104cd 0x2cfc32a82ad8b1a))) (q (q (w 0x2e1218ac5d90c72 0x7fc2d7437b8b3a 0x15262cf8bed0857 0x9fc10481ff0b69) (w 0xfa2322c1d505ca 0x2cca1f4c0af0372 0x16842d646998ac2 0x10ae104842a902b)) (q (w 0x29a21f4c3e91859 0x16142e885d3141a 0x194a4d2c6211213 0x1432265c6370996) (w 0xcd42bb49db82fe 0x7524fbc3e50afe 0x176431c8a0d967e 0x135c18a87ee9473))))) (q (q (q (q (w 0xc5630887f513ba 0x1494257898914ad 0xc5442b88650766 0x15b42f9836313d6) (w 0x111a18ac06110aa 0x13e405e8989866a 0x6642cf87d30a1a 0x1fd44ee89c30252)) (q (w 0x13dc5ec83b6960b 0x14945ed8a570182 0x215c4328c030766 0x1843018315160a) (w 0xd8c4f588490822 0x21542b685f310a6 0xc544da8940862b 0x10440dc80af10aa))) (q (q (w 0x201a18ac3e906c6 0x176429d853d0826 0xc521d9c58514d2 0x23a218ac8f5134a) (w 0x17641cf43b78372 0xc5461643e995b6 0x15fc4558256862b 0x140c29048078536)) (q (w 0x18e42c848ab87ea 0x23d64e384428b23 0x19524a0c05301c9 0x16464e186510b22) (w 0x1e0a4e3c6071541 0x172c08c47838332 0x104454988010e4e 0x164208cc60b0622)))) (q (q (q (w 0x54412b459189ae 0x1e0e30a878282a3 0x27221e2c0290789 0x9141dc4801890a) (w 0x12de2b084b69393 0xb2a37ac60b0de9 0x18144ce42cb8bda 0x1ede0a687b6933b)) (q (w 0x17ea4f5c615167d 0x105c52545fb8bd2 0x151e30385469497 0x77a52bc6091789) (w 0x119c35641df85fe 0x24ee22e893a8d5b 0x722549c5cf17fd 0x182c2bd41c98c0e))) (q (q (w 0x1bc617f86f08af7 0x18c219fc2ff067d 0x18245d246318c16 0xba658c82e89543) (w 0x2d2a48ccaff1231 0x182c1184b058c0e 0x1dc62f987708463 0x2e8a0d5c5610355)) (q (w 0x157c4b74b2f8c16 0x70e0ab81c292df 0x259a57cc46b15f1 0x157c2a34b33857e) (w 0x862fa80208a8f 0x10520d5c5f50355 0x148220ac6210ba6 0xab259fc4fd0986)))))) (q (q (q (q (q (w 0xab632886550c72 0xfdc1f94b4b9386 0x25f431b86fc970b 0x87c2db4ba38ca2) (w 0x26d442b4b5396a6 0x262c36081c2974b 0x6e623081b8978b 0x177413f4bcd91d2)) (q (w 0x13f45f94bdb8ba2 0x87c59d8be097bb 0x208c4d982bd031a 0xff41fa800a857b) (w 0x16b42cf89b297e7 0x5d419684030826 0x16142938b270a76 0xf9e1f3854a8827))) (q (q (w 0x79c15d81ff0339 0x11261a0844897ff 0x300e0028bff0015 0x79c5ff80430709) (w 0xfdc6018333145a 0xcfc2798442945b 0x1b6c36f888b138a 0x6142b0872b04d2)) (q (w 0x26d42f988e30e57 0x182c472841111c2 0x2f92445c1b3059a 0x18844ab82bf0cd6) (w 0x301622c8c038366 0x182c5ad85cb1415 0x301418a4b5b8186 0x55430f4c0588b2)))) (q (q (q (w 0x30c15f886d1116 0x20e443680ad0146 0xc5455581b917ca 0x5565e68461180a) (w 0x7a20dcc0a90f59 0x19541f8863903d6 0x135c4ca82bf06ca 0xfc65558a3a83d3)) (q (w 0x1eb60aa831503d2 0x15fc36d8b0f0ee1 0x1944327890f095e 0x8943c547718622) (w 0x244c1f283eb0b6a 0x1c3c3b889b30b3e 0x104408c84f709e6 0xb3413280010c16))) (q (q (w 0xc443e380c30366 0x60412086c88233 0x1afc134826d042a 0x191c2a443eb8db6) (w 0x17641f5890f1366 0xc4419d867d0232 0x1843e387c30ada 0x2b405480a30186)) (q (w 0x994000860b0822 0x6e430681b3059a 0x1eba08cca3313f2 0x7a408c833b8152) (w 0x1f142f9872a8233 0x28c06187c70f86 0x182c20880ad0152 0x32c47a89e28147))))) (q (q (q (q (w 0x28a056c60b09f2 0x1eb4166833b0232 0xc540d9815503d2 0x4660fd83f08147) (w 0x29f21f5ca5f04d1 0x1f121f8c1850ace 0x28c44fc83f10826 0x104421480a90186)) (q (w 0xcec0d982cd0372 0xc540aa8119021a 0x30b4051c4610146 0x4640f481548233) (w 0x217208cc0a307a2 0x4361e880af021a 0x28e08c80a302aa 0x4660d9866b16f9))) (q (q (w 0x157c5d241559462 0x21340518025172a 0x2d4a0f4c0af02aa 0x135c214863f1256) (w 0x27743fa85910a56 0x28c057815503d2 0x300c08cc4610232 0x4645188a0282ab)) (q (w 0x30c2ac41e982aa 0x28ec0a7864314ea 0x17442eb899504be 0x26d45de86211556) (w 0x7a4051811902aa 0x4661db80a38ece 0x30b20aac9b31525 0x7ec08c41e98146)))) (q (q (q (w 0x118405183d103d2 0x4663be88328147 0x1c9441d855d1079 0x117c33481b283d3) (w 0x15a441d40a38146 0x20ea08cc77d0232 0xcb20d9c5690ade 0x9e20fdc3710776)) (q (w 0x2c9a18ac5d30bc2 0x215a196c5271376 0x238a1b8c8550aba 0x2b340ea43b792aa) (w 0x157445e43f19366 0x158c476445f8ad2 0x2a6a22fc45f1176 0x7342cf88a5173a))) (q (q (w 0x54005830a8a93 0x176432845598022 0x22d452188b88b23 0x4a43de46479182) (w 0x231a387c8c70fbe 0x1932392c8d11466 0xcb44ae472b8c6e 0x136431647718b0a)) (q (w 0x10844bb477d898e 0x1f1e26e8ba88f5b 0x215e26184d31121 0x5f2445c527134d) (w 0x23b60db8b3b03d6 0x23d626384d90f31 0x1e62487c20103a9 0x24ae2ed863715b2)))))))) (q (q (q (q (q (q (q (w 0x25561198bc90b6d 0x26ee26784d70f79 0xa7614e82a10d95 0x2b62150c3bb065d) (w 0x1b222a6c58b0a9a 0x8dc2da49e390f6 0x28ce2d1855a9407 0x2e3a521cbb10f69)) (q (w 0xe645fe4a5f8916 0x29f62458a9694eb 0xc12547c46d151d 0xc941d58011002a) (w 0x6645a54a9b8656 0xcc0ef4acd8292 0x77e09a87bc8067 0x27d24a0c0c11281))) (q (q (w 0x27d626e8637083e 0x68c0c5803101c9 0x1aa423682650002 0x8f4061860304de) (w 0x1ddc3708b7105ae 0x111c2cf87948063 0x2d2c56680bd09f2 0x191c4dd870f00c2)) (q (w 0x1ef440488c70e4a 0x13a401946478146 0x125a019c443088a 0x30c13844e98642) (w 0x19f4064887a84e3 0xea620c83a88193 0x1c3e16b8181137d 0x15e23cac0cd15d1)))) (q (q (q (w 0x23842bf81571452 0x1de24ddcadb0c9a 0x8f42bc497192e2 0xfa615b83e89453) (w 0xbe42db858d1545 0xc7c26f8bb495b3 0x107c21844df8b0a 0x2c40e14ae9898e)) (q (w 0x8f436e86c11442 0x2d4e1eb85b2961f 0x15940c28b771651 0x2b1c2204b77847a) (w 0x1c1c38087290392 0x2b1e15c8b9e8393 0x2e7c26e89210ca1 0x16141964921958e))) (q (q (w 0x2b1e0bf88ec865b 0x166c3ab80b10cf5 0xdc2e2865f03fa 0x45c220844307a6) (w 0x3a435989c50f0e 0x249c5c186df0dc2 0xde11e82d90196 0x2c65a686671241)) (q (w 0x88c31b8b850f31 0xae44078b4b0ca2 0x29c24b87c909ba 0x3a641185110876) (w 0xb6406589d3124d 0xde275803687a7 0x1d5e20785c90fd1 0x2d34058866701d1))))) (q (q (q (q (w 0x3a61bc85b48163 0x16441f885d114c5 0x1fa615a896d0d26 0x1db43708911123d) (w 0x247e2fe861d0eee 0x24865508afd0c39 0x1774493c16504b5 0x8cc4b48c21126e)) (q (w 0x3a424b49d3856a 0x2302074c4370866 0x1a5a531c7a500ba 0x19ec08b85990b2e) (w 0x16c35987870cbe 0x171420c805900a6 0x2b434086df0dc2 0x2f416c8185140a))) (q (q (w 0x23d41fd8ad88b33 0x8dc17c8aa30d26 0x22b42cc88750276 0xad43f5875f1046) (w 0x167c1f845999082 0xaec2da81f711ea 0x18411b88c10812 0x1a7c4f280e50f4a)) (q (w 0x13b441182d9166e 0x2c3443a41f7817a 0x21042cc88f703ee 0x7de3f584ed0a22) (w 0xad447a8bf512d9 0x22bc022808489db 0x82c124816b07c6 0x97413181c5041a)))) (q (q (q (w 0x16661d183991526 0xbae0e281c705d5 0x4ec27683fb0b31 0xad40fb823312d2) (w 0x10ec3018b4d0a12 0x21743af84670a22 0x2ac20fbc0b10cce 0x61420d869f13ca)) (q (w 0x12bc3f445098186 0x106c39d817f0a2e 0x2944072869f0d52 0xf941fb83fb07aa) (w 0x276c20d45998186 0x2794223869f066a 0x16d411b87a500b6 0x142447b859d0b32))) (q (q (w 0x210458688750186 0x2d344e984ed09d6 0x199c411885d03ee 0x15e2058c4670162) (w 0x1c55f41f78da2 0x166605387ae8a13 0x7da2e2c0a70f89 0x61406187c30836)) (q (w 0x7de11e8599014e 0x20cc33dc33907a5 0xdc3e246978fa2 0x22ea01bc5f70fce) (w 0x171233dc7e50cf6 0x279c14d82b903ee 0x1b1400f41f78876 0x55c0d586990e8a)))))) (q (q (q (q (q (w 0x7e0c285f50ac2 0xdc50486970cf6 0x194432784dd0afe 0x174421d89e703ee) (w 0xde30880010c1a 0x1eca0d5c0a703b1 0x194426e81f7814e 0x174430880370356)) (q (w 0xde4d2862105da 0x1b2410d80570cf9 0x1e5438781db05a6 0x7c4df81ad0dea) (w 0x842708561161e 0x411e860b030a 0x70a02bc15704ca 0x158451081ad00b2))) (q (q (w 0x1f0c36e802102ae 0x182c0c280a704de 0x17120d5c0c3047a 0x49c2cc81ab136a) (w 0x188430881f68357 0x269401b81270356 0x2cc07686ba806f 0xc4c35a8115011e)) (q (w 0x61c32c8597061e 0x2dfc58289150e5a 0x14942b08061146a 0x28245d2884d10ca) (w 0x119c05180bd136a 0x13ac42488590162 0x27940958790811f 0x30c0c2841b0d3e)))) (q (q (q (w 0x72459040b3974a 0x21942b0879107de 0x2e94170812b109a 0x2cc42289b51412) (w 0x2154275808f0fa6 0x119c4d280371052 0x19ac44240378162 0x2ce3358886811f)) (q (w 0x19ac275880b10f9 0x26d450480b3030a 0xdc50380b108ce 0x1f5c2e0887c830f) (w 0x201c32841ab8cd6 0x9fc5ed823b16b2 0x1d1c50b41c98bea 0x29c3da45c18e3e))) (q (q (w 0x72405a84468c1b 0x183426e8b4b05ce 0xce403085c102fe 0x19ac27587fd10fa) (w 0x18444d684670356 0x158429281570162 0x1374335860c8357 0x281c0d5808f1456)) (q (w 0x6ae01b81870686 0x167c15789890a19 0x13745a58acd038a 0x21f403080a70f6a) (w 0x2cc33584eb0ffa 0xd0c30889ad0356 0x281c0588467030e 0xde01b89fd006e))))) (q (q (q (q (w 0x6dc59d8c1f0c9d 0x13745d5418791da 0x2dfc05387ba8357 0x2aac27581f70186) (w 0x18842e881ab1412 0x204c45d41c982fe 0x61c0bf81c910de 0x17441198a091556)) (q (w 0x10bc29d41c98c42 0x17120fbc58516aa 0x7dc0d589b50392 0x18842e886270ba6) (w 0x13ac0618b7e8393 0x21544228ba5109a 0x7dc0c3817f0392 0x189c31085d10ba6))) (q (q (w 0x72655582331412 0x2c1439686590e41 0x14942af83390d5a 0x18320fbc0c309d6) (w 0x24e430f85d512ee 0x28c047866b03ee 0x119c0e483430c36 0x23e05880371556)) (q (w 0x2b6c54286371535 0x183426e810103ef 0x72404787b70cd6 0x23e058803708ce) (w 0x72404789b50165 0x27f4058803708ce 0x2c423380370392 0x9bc2e483e6806f)))) (q (q (q (w 0x3bc238408f9416 0x173404740b381ca 0x116c01b408f96b6 0x176c4dd40378162) (w 0x242c3bb868f12e2 0xc343b540b18ede 0x3be2ed857f086e 0x2c414d86510caa)) (q (w 0x1932058c76f1216 0x15e42ed85cb179e 0x55c48584cf12e2 0x2da407786508393) (w 0x242c26781c90536 0x180c0588bb881df 0xdc60a88e11072 0x72605387c08163))) (q (q (w 0x23a444f80b109ba 0x1662058c03710a6 0x1a3c07742af826a 0x2a5a173c7770ede) (w 0xb9c5dc4343883e 0x1f0a1f3c56b05cf 0x4d41f3842f814e 0x2e7a1f3c603113e)) (q (w 0xabc1f3845b826a 0x103c53e868a855f 0x13e405e844301ca 0x24443bb86a90fa6) (w 0x180c236861d0eda 0x20a4614889f025e 0x2c605882af10ba 0x214a157c7ff0c39))))))) (q (q (q (q (q (q (w 0x16143e383e78392 0x2a1c2e38bf688cf 0xfa45b445c18552 0x2c42c28467099e) (w 0x264c47440b1806e 0xb9a1f4c0b1006e 0x786416888503c2 0x17f41f480b10cd2)) (q (w 0xb9e05888ef113e 0x1fac5ee89f5173d 0x1a84460806114d6 0xd0c4b884590916) (w 0x2302233c41f099e 0x107c233856d14fa 0x2174420829b07d2 0x1b4c07744678b16))) (q (q (w 0x2e7c42e40ef8bea 0x86409987a48c1b 0x4a43f582d105e2 0xa6c07786eb0c1a) (w 0x1836446885d1082 0xe240ff808b0471 0x122c0f3834b0576 0x15b42b088c111ee)) (q (w 0x119c3cc83f90c1a 0xfa4058858b0b1a 0x8442db42399082 0x210446080610362) (w 0x119c245892a88cf 0x193431b87990806 0x122c491460d899e 0x55c30683f908ce)))) (q (q (q (w 0x23c407786bf099e 0x2e7a306c84110ba 0xdec49542c18582 0x158446088f70916) (w 0x17442ec860d0ada 0x210447882390c9a 0x8e61f484cf05ce 0x227c33481e1108d)) (q (w 0x2a3c0308a6a83c3 0x1fac53e82e79182 0x1a8405387c90252 0x99c460460d9082) (w 0x3bc34c856d11ee 0x17d40ab860d1216 0x784420885d11e2 0x180c2bf858b0bb6))) (q (q (w 0x2c411c8b690ca2 0x27c2077c3e9099e 0x1dd44ec8437061a 0x17b419c84690c3a) (w 0x211c416888710fa 0x2d843b88a670cd2 0x7862678adb0bb6 0x21d417886e914ad)) (q (w 0x8043f5827705a2 0x16cc094821103fe 0x75454d85a107f2 0x208c14d82c3086e) (w 0xb04446885d1082 0x18dc0f0885d11ee 0x180c2e885db0c72 0x2b6c4ae877116b2))))) (q (q (q (q (w 0xfa426780ef0b0a 0x61438f40b18162 0x12cc32b81d681df 0x75e436883911c6) (w 0x23a433488cf1105 0x2120f0c0b1006e 0x1e841fb8bff046e 0x144030805b1172)) (q (w 0x21b40eb80c301ca 0x1a543af8839161a 0x1db44c587770d52 0x19a4441846d0c3a) (w 0xdc60a88e10bd2 0x2bac45c42018bfa 0x21b40eb80c306f6 0x85c2e885d9161a))) (q (q (w 0x262c10081c5038e 0x18743bb876d0d52 0x131c26c869508da 0x17f441c881103c2) (w 0x220c47085e9182a 0xdc47480b10cd2 0x75e17e81d4838f 0x1a5413081731022)) (q (w 0x25742ee863709b2 0xad453489450106 0x71c4c985851022 0x71e058803711d2) (w 0x32c27c82d9123d 0x80626788ce83c3 0x2c00a812f0f9d 0x80405842398022)))) (q (q (q (w 0x140c0914201838e 0x2bac43e4267810e 0x18743bb86a914fa 0x53c32d8aac8583) (w 0x193412f84430afe 0xb042ed85e3081e 0x242c3bb86e1099e 0x18743b689110ede)) (q (w 0x15ac23680c30bfa 0x2c443086690bd2 0xb060e38669105a 0x17642918af10c99) (w 0x6642cf86150ab6 0x278419c8335110e 0x10dc245830d10fa 0x1f5a1f4c4cf152e))) (q (q (w 0x13e419a83e3010e 0x1116221844509ca 0x2f43eb82e504cd 0xfe42d08445016a) (w 0x26c326858b15c6 0x133c2ed840f083e 0xb041f481cd0ffa 0x1dd4485891113b2)) (q (w 0x17a430e876f0eda 0x1ff4442856b07e2 0x17f42368669105a 0x71c26786930ebe) (w 0x212a160c2010162 0xbc42e58241034a 0x9b456984f709e6 0x242c3468b370dda)))))) (q (q (q (q (q (w 0x11c4350869f0d4e 0x23042b6806101ca 0x30c45684590916 0x2b3c12f43e9859a) (w 0x2b5c2f1858b14b6 0x11162678a971246 0x19e11280670119 0x286c14d83e90889)) (q (w 0x7cc478884110ea 0x133c349882307e2 0x1b221f4c88d0c06 0x45443d821501d6) (w 0x1a9435889110d82 0xb4405e82e70d3e 0x15b447d88ad09f2 0x278a08ac8c100c2))) (q (q (w 0x864178865b0592 0x1bb409682150f4a 0x1a9435389110d82 0x23ec45680e50d3e) (w 0x1d5a164c0610ada 0xbc44e381a50b7a 0x1c7c2a382cf0cae 0x242c488898b042a)) (q (w 0x1c0c38086ef0d8a 0x23dc19c89e10e16 0x2e4060878302c2 0x4543f582c9016a) (w 0x6401582630536 0x7cc47d88ad065e 0x15b41868245111a 0x2104460806111e2)))) (q (q (q (w 0x56436084668173 0x7cc17381150d4a 0x23c442088c10ada 0x1fac5f086448183) (w 0xc9c32685d10182 0x122c05c858b0806 0x1f2454b843708b2 0x208c1f881cd0ebe)) (q (w 0x223430184cf0d26 0x80416083e9048a 0x23205cc0b1038e 0xf841088051078a) (w 0xbc45358ad70272 0x1bbc354848b0d72 0x110c052872d022a 0x1fac27c82d1017a))) (q (q (w 0xfe43e4888d099e 0x354412835e8183 0x21c35c826707c6 0x10ec0608bdd05ca) (w 0x180c0f988f11082 0x103c10083e9048a 0xa6c0e6875f0136 0x1e642d083f90ca2)) (q (w 0x107c2ed864d0b16 0xb0441183f10172 0x2c40e384cf0d26 0x4e41f080668137) (w 0x14843bd88ab078a 0x26c22c8a8f15ae 0x19342c5879907f2 0x1d7c05c85db083e))))) (q (q (q (q (w 0x133c349882307e2 0xb0405881c70402 0x564189853080cf 0xfe440a409b8ada) (w 0xfc42ed84371536 0x1a4c33487fd0173 0x257415a86370b0a 0x133c058806715b6)) (q (w 0x208c05c40c1838e 0x161456d86370182 0x71c267869300ce 0x2a1c15640678162) (w 0x82419088728163 0x10dc074849706fa 0x72205cc1c50866 0x10ec05c85db0356))) (q (q (w 0x214c40880b10466 0xaec45c40b9919e 0x3064708569076e 0xf9a06ac0a710a5) (w 0x21b2074c03709ba 0x1f8c589846d03c2 0x3a415a89d312d2 0x131c26c86950182)) (q (w 0x204403382330172 0xdc47488e10bd2 0x2e601b88e91326 0x30626384d90d29) (w 0x2e9c0eb40e983ee 0x16142ec863902d2 0x8cc17e8a86822b 0x454534899302d3)))) (q (q (q (w 0x23a405c858501d2 0x2e603380371022 0x179430c81910a19 0x14291825106b6) (w 0xc34197852d000e 0x107c326857f086e 0x734267839d0c6e 0x162c20185b2834b)) (q (w 0x8cc53c81a50472 0x18dc476864c834b 0x62401841c7899e 0x15d45b880a105a6) (w 0x5740ad8437061a 0x193414d85db04ae 0x71c11c858b16d2 0x1a3c48581a50412))) (q (q (w 0xb2c3bb876f0dc2 0x8cc21d81e1047a 0x227c26780b103e6 0x2f52018c2650002) (w 0xc4564415b83c2 0x11b444f815b03c2 0x1ecc0ec8ba28063 0x56e26782ed014e)) (q (w 0x5760e282330fb9 0x574018815b1089 0x117a018c4cf0162 0x17120adc1c50a92) (w 0x56c09a8a790b3e 0x56e119843b0aba 0x18d431b81ab085d 0x56e11987fb02b6))))))))) (q (q (q (q (q (q (q (q (w 0x56c451873f06e1 0x133c05882330062 0x133c46780670172 0xfe41f940318172) (w 0x133c058803102b7 0x224c05c80670466 0x13e41e9403180ce 0x62622d885c82bb)) (q (w 0x2c40c4815b09d9 0x19c11980311046 0x1d02018c0b9099e 0x9ba0adc0ff000e) (w 0x14b42e585250316 0x27c1188437061a 0x1b8406180e5014a 0x1dbc48587770d52))) (q (q (w 0x17f430e876d1222 0x27d43da41898bd2 0x7843eb80a709fa 0x38e30a80e2834b) (w 0x1ed444383351696 0x29c51a81c78882 0x139427e87d7017a 0xb0a0ebc4690ffa)) (q (w 0x75c256828d0212 0x19442c681a510c2 0x133c31b841f0c9a 0x2ca43b689110bd2) (w 0x21f42b4884708d2 0x1fea0d2c5fd110a 0x162c3268639174e 0x133c0d28ae303af)))) (q (q (q (w 0x153457141a58ffa 0x133c0d2848b0686 0x21844e48740834b 0x21f42b485e903c2) (w 0x27bc38c41d9910a 0x62443089c905ca 0x1f5c27e84ad01f6 0x107c326857f03b2)) (q (w 0x21e40d1839d0c6e 0xfc40f9875f0f6a 0x15a426786930ffa 0x2b8a0c4c88510fa) (w 0x87c23681890ff6 0x69434987fd07e2 0x2fac09c4189899e 0x1fec1048ae3167e))) (q (q (w 0x624245840714f2 0x1d7c34983f1043e 0x133c33487fd034a 0x6964e181388313) (w 0x29e410f823503ca 0x2f40e3886083b3 0x13e40f08a35014e 0x2ca43b689110ffa)) (q (w 0x290a0e3c5fd08d2 0x133c42381c7014e 0x221443e85690bd2 0xfc410f83f2838f) (w 0x133c0e381e58d26 0x62433487fd07f2 0x22ac1ef81d8838f 0x1ff40e3848b0d72))))) (q (q (q (q (w 0x62626781890cd2 0x10ec287851b1345 0x71c0eb8bdc838f 0x21d20ebc823099e) (w 0xce459b88f701c6 0x29ac223869f066a 0x2d2c09987a500ba 0xb4405e80a70f92)) (q (w 0xb0a071c82309f2 0x1934328828d0b1a 0x133c31b841f095a 0x18e44cd81d483b3) (w 0x100c5b4864d16de 0x133c0ec87990b16 0x38c3f581291046 0x2234267885d03ae))) (q (q (w 0x2e20ebca8f1182 0x1fec5ee41c7838e 0x208c1f8821f038e 0xc40c481d70d26) (w 0x71e03380b9099e 0x18dc20f815b0959 0x7343af87fb0f32 0x1a4c41183f1043e)) (q (w 0xb34238415b899e 0x5fc0c688750186 0x47c3d2820f00ba 0x2a3c460812d023a) (w 0x1a4c41183f1043e 0x30c0cf875083b3 0x14942af82830f4a 0xaf447b812d10ea)))) (q (q (q (w 0x19440ec85950b3e 0x230431b841f095a 0x1a4c41183f1151e 0x1fec3cc419f899e) (w 0x87c0e3815b033e 0x133c0eb869307e2 0x62444688f11046 0x56e01880670172)) (q (w 0x19342c5891b0f31 0x133c0ad848b1256 0x19c05c80310312 0x2d2c10f85b482b7) (w 0x133c1ef80a70f92 0x67e411885d07f2 0x38c3f58129173d 0x21740cf852108b2))) (q (q (w 0x56c1fc888d099e 0x2e401881891182 0x195c51b40e380ce 0x67e07284470d3e) (w 0x208c26781e501c5 0xfe401880670312 0x692071c0b902b6 0xf7c53c821f046a)) (q (w 0x122c60586b91156 0x624411815b01c6 0x2e426780670062 0x2b6c08a81f68063) (w 0x2e426780310f6e 0x30c047403180ce 0x23e15a81d280cf 0x19a05cc18500cd)))))) (q (q (q (q (q (w 0x1482071c1850672 0x4fa0adc48b07fa 0x1d4437980cd018e 0x8f4077818500ae) (w 0x722063c5f50c06 0x2a8c17c80cd8572 0x20440588223038a 0x21b40638bf081df)) (q (w 0x20e455b885301de 0x2384472889d0c7e 0x5fc0c340c785da 0x11642e8833900ce) (w 0x3004436862111c6 0x31c55589b50c4e 0x19d411187890dc6 0xc430d863f0162))) (q (q (w 0x180c17680371022 0x3be5988110818f 0x31e01b80c71171 0x4fe59b869f14d5) (w 0x26d41f5818511c5 0x62641c885302ae 0x9b428685cd0439 0x238c34689110b3e)) (q (w 0x3940bf81850d3e 0x62434983f10166 0xb3423580c300c2 0x238440880311072) (w 0x62630580371106 0xce42a386570881 0x1b7c4e286dd1442 0x214c5b88bf1034b)))) (q (q (q (w 0xdc061846b0062 0xee43a041c7859a 0x71c31085d50bae 0x31c0c4888311c2) (w 0x2f2c01b88b90062 0x2d42063c0370062 0x31e06380310b16 0xdc018836701a9)) (q (w 0xc3c09e826c81ab 0x26f44f085cd082e 0x167410a850d066a 0x1a3448886c10e0e) (w 0x61434f86a511c6 0x18405980e502fe 0x182c1e588e5113a 0x4f601b80c308d6))) (q (q (w 0x554325821f05f9 0x20e40e3862112ae 0x3044088031027a 0xc406a8bcb006e) (w 0xdc26e87c111c2 0x31e01b88b9018e 0x29a206ac3671349 0x30406a811502d2)) (q (w 0x1614408888316aa 0x238c36389a081ab 0x18406180b3030a 0x2d54555886d08d6) (w 0x3542c288b91072 0x2ce01b8031018e 0x214c5e185d30c41 0x40406ac7c1014e))))) (q (q (q (q (w 0x204401880b301d2 0x2e2059c0c7006e 0x282405940b98c0e 0x157c5f840b38062) (w 0x31e0598031006e 0x45641c856717e1 0x454408810101d1 0x31c470811501aa)) (q (w 0x2ce0598031006e 0xdc0598a091171 0xeac18440378062 0xc431480368167) (w 0x234421d80f68063 0xc405188c70cce 0x31e09787de806f 0x20c401b80d583c2))) (q (q (w 0x10ec468881f0ad2 0xc405188b51192 0x40605381de81d3 0x213a08ac0a30062) (w 0x21a408a813d961a 0xc4051803701d2 0x35605180d481d3 0x3a40aac66910fd)) (q (w 0x3a601880a311a2 0x5a62bd8659146d 0x626235860b01c5 0x6220e3c9b51195) (w 0xc446488350ada 0x13e409f41d38146 0x75e34983f0827f 0x3a445a81d3038d)))) (q (q (q (w 0x73a0e9c0310146 0x4a43ef41cf89f2 0x29c3de8339039e 0xdc235883500c2) (w 0x7660518031116a 0x14440ec86471195 0x20d405386110c36 0xdc0e9886908d6)) (q (w 0x28c01888b501d2 0x81405a819e83b3 0x232c51f83391366 0x1840ec884f136a) (w 0x74c434861108d6 0x22d440488350ada 0x3a405180311192 0x18842e88186833f))) (q (q (w 0x6944ce41878466 0x1bcc0bf818710fe 0x21a411e82531192 0x71c01880a31556) (w 0xc455588690186 0x1e720e9c46b0146 0x111c48e80511732 0x9b42e686c30cae)) (q (w 0x5fc3e6887f059a 0x11640618067034a 0x181c555862710d2 0x26d446583390abe) (w 0x74c42780310146 0x67c05180311192 0xc445a803701d2 0x159c0c440678146))))))) (q (q (q (q (q (q (w 0x207c2fe80e281d3 0x20d445a856f0876 0x1eaa071c0310146 0x29c09e41898826) (w 0x62446580e310d2 0x20242c2885b0f7a 0xc4468803700ce 0xc446881550146)) (q (w 0x242431140e38146 0x16dc2d682031366 0x2d541d9885707f2 0xdc03388090b0a) (w 0x38e01880a301c6 0xfe442b872b1121 0x161411987fb0b6e 0xdc03380a30313))) (q (q (w 0x28c0aa803101c6 0x105446840378062 0xc40518067006e 0x1b140c28038806f) (w 0xc433388c68073 0xfdc44840678146 0x16dc15c880f0996 0x15c108857f0f7a)) (q (w 0xdc46684e1003e 0xc405182ed106a 0x38e516889080af 0x203c07186370549) (w 0x268405387bd0572 0x2aac43480571196 0x19c4688ab7109e 0xc405180371192)))) (q (q (q (w 0x1ef4053884e80cf 0x202416a82b9056a 0x19c01b80a30062 0xc405188c70b86) (w 0x231c33388d080cf 0x1942071c0a30062 0x18c15c83ed09ce 0x29c05587bd067e)) (q (w 0x1ccc20b841901ca 0x106c59783410d3e 0x61c11e817f13ae 0x30c2758367109e) (w 0x2aac22c85d110d2 0x26d431386211196 0xd8c466889501c6 0xc405188c7006e))) (q (q (w 0x18e17680670346 0x188431385d30341 0xdc031866711a2 0x19c01880a3118e) (w 0x28c01888c70b86 0x18c23680d480c7 0x20d4464856b1062 0x213a033c0310146)) (q (w 0x1c9455b88cb00ae 0x144401b806711a2 0xc405188c900c6 0x4f408a806280af) (w 0xc4051805710d2 0x2bfc1118a8680af 0xc4404805705aa 0x55403180370146))))) (q (q (q (q (w 0x234202bc0a30062 0xdc02b80679462 0x15e051803100c6 0x208206ac66900cd) (w 0x2ca43b6898b158e 0x11b411985fd04a6 0x21a2071c8c90aba 0x4bc56c87df03c2)) (q (w 0x1574071884f056a 0x101c41888c91012 0x8cc53c859516d6 0x15c334887f08da) (w 0x28c018803700c6 0x167c42b80b081c7 0x29e407188cb0576 0x2024334887f0466))) (q (q (w 0x18c01b80a30062 0xc4051806700ae 0x21fa033c063006e 0x15c033818901aa) (w 0xc4051803700c6 0xde18c86948063 0x15e17f8301087d 0x22a2031c8bf180d)) (q (w 0x173c3fa40678336 0x21ec06280c881ab 0x32618f8384818b 0x14ea071c42b133d) (w 0x309208ac3bf0776 0x27c209ec98705b6 0x23f441641558672 0x122c267854c830f)))) (q (q (q (w 0x67e56e829c8313 0x1161c580450701 0x6861fb83ff0015 0x11020d2c4190dad) (w 0x1db20e9ca370cba 0xb6c509416982d2 0x7440e681d683b3 0x5d4195854083a3)) (q (w 0x7862ce8a9e83bf 0x20fa0f2c663118d 0x1e0446141818302 0x7de47588d311e6) (w 0x154c2a8804f0339 0x8063028294809f 0x254146810901fd 0x87632882158236))) (q (q (w 0x2342118c4c31711 0x15fc2bb42359346 0x17cc188855f0a4a 0xcd4478864d11ee) (w 0x113c5a28adb0c26 0x8c408d88c10972 0x10a405188dd071e 0x14841f28637046a)) (q (w 0xaba11ac6270986 0x12e422785f7066a 0x20c425f838f0236 0x1e74462805d168a) (w 0x18dc4d188b515b6 0x8d4018861b07ca 0x101c2618521025a 0x1efa11ac4c30a42)))))) (q (q (q (q (q (w 0x3c0ea42398152 0x184c206835d041e 0x8e41d184b9089e 0x47411885ab0b4e) (w 0xc407e811b023e 0x7b429082350252 0x18dc261864d0ca2 0x3f41c7823881fb)) (q (w 0x3f611a81290062 0xd72084c1090ca1 0x85407f844f001a 0x220207fc651051a) (w 0x2bc428411d8cd2 0x18dc084838e823f 0x28c08f41098986 0x3f409c89730212))) (q (q (w 0x130c290840b0c6e 0x47c4b68b1e823f 0x12e208fc4c30c6e 0xe8c07f8613043a) (w 0xe3c07e84c30c6e 0xc446240fd8212 0x426018888081ff 0x47c07e834301fd)) (q (w 0x3f62618521080e 0x47e2c682b70ca9 0x214410ac0a70f7d 0x1e7402e88b4843b) (w 0x8d6018880c8463 0x213a128c3490899 0x87212bcb0d0202 0xc412b81350fe6)))) (q (q (q (w 0x2d14460421d961a 0x2614543425788ee 0x10a412b426785e6 0xa0e1888b1084af) (w 0x8e2146c3dd0b65 0x12141284239826a 0x1dfc184425189fe 0xd2412884a508a2)) (q (w 0x13fc30b848507ea 0x87458689dc852b 0x1bec480421d826a 0x4400a800b060a) (w 0x15ac46b429d890a 0x2242156c83711ba 0xd72157cb410146 0x3f215ec3d50022))) (q (q (w 0x140406e40fd89f6 0xb0e09780dc8583 0x1bec18284851201 0xe22164c48501fa) (w 0x2a4400884ff1306 0x121407e86fb0592 0xeac16184548593 0x3f410e82c9001e)) (q (w 0x1044bc42c3890a 0x2aca164c351090a 0x162c32682cb8ba2 0xb241a8848509a6) (w 0x2c5405787648593 0xb241cd8715028e 0xb0e16184d30522 0xb0a164c4770c39))))) (q (q (q (q (w 0x121407e80150016 0xb4600280dc859f 0xc12172c03112c9 0x392173c0db01a6) (w 0x11ec45942f18036 0x18e415480f885fb 0x546151815081f3 0x2852151c5e301cd)) (q (w 0x1132180c17514ee 0x1132187c5d70bc6 0x2b92189c3070612 0x199438c433f88e6) (w 0xd0e33487188683 0xd9e43580a310d1 0x2a4a1b8c24b0b8d 0x5342ab438f93e6))) (q (q (w 0x184c1a783b38292 0xc442843b9901a 0x2400983408777 0xc44134341801e) (w 0x5240078682877f 0x241a14149829a 0x1c621e2c013001e 0x3c00480130cde)) (q (w 0xf86333881087a7 0xf9e0a68147134d 0xfa63fa82b501a9 0x288a1f5c667115d) (w 0x1fd20a6c14d028e 0x52c05781b90532 0x2f1436a4299828e 0x1fd21f6c23d0da2)))) (q (q (q (w 0x13445b143f19632 0x133426083aa87e7 0x104e330872e881b 0x2e02215c4ff1701) (w 0xc45f1442f89f6 0x240a222c88d087f 0x14540d844518062 0x7861aa81e08363)) (q (w 0x14ca22fc02b0871 0x161c29d4467863e 0x119e2338bb488d3 0x12964a8824b03a9) (w 0x12b61ee83df089d 0x291a1cac0610729 0x2ca2259c61306aa 0x164c5b544cb88fa))) (q (q (w 0x13b6210843489cf 0x284055829f0301 0x1a3c13789b702a2 0x28611e85e70dc2) (w 0x12e20a8c3cf0de1 0x11e4575418189f6 0xf3e11981b6853f 0x10ca23cc34f1201)) (q (w 0x163c47344b98992 0x556235815489e7 0x13de1cc83a309c5 0x13f637d83490015) (w 0x211a192c32515e5 0xc442f45038cca 0x113c34689ae8a2b 0x6bc28dc3350d7a)))))))) (q (q (q (q (q (q (w 0x10641ed41af8a26 0x2142121c2430dea 0x27821edc5150cfe 0x14942b3854b0e12) (w 0x12340dd884e8833 0xeec54c41bb8c4e 0x145636c86788777 0x6ec429866307b5)) (q (w 0xdc417c41bb90ba 0x14b60d3853086e3 0x25122a0c3ff15cd 0x7822a3c223150e) (w 0x161c59a41e18c26 0x6ee0dd85028a93 0xb52281c5891669 0x34c13d454d950e))) (q (q (w 0x32213dc617049a 0x2a62064c069069a 0x186c0dd4575952e 0x2f5c42e41bb87b6) (w 0x15d42c3c1bb0aef 0x15d60dd885d083a 0x15d4241847f0aed 0xa240f1890e8907)) (q (w 0x7600e831683c7 0xc5e30a83531209 0x5cc29e81ed13d9 0x26a22bac52706a7) (w 0x27ac55481d5084e 0x109e30a882706f6 0x25c51f82890ed1 0x15de12286150bca)))) (q (q (q (w 0x15dc147c28f147d 0x25c13f457783aa 0x200c31e820d0bca 0xe742bb81cd0332) (w 0x91430a8827084e 0x149c18b83230e5e 0x83413f41cd8aea 0x83630a81991006)) (q (w 0x2a2a144c289147d 0x179204bc289012e 0x149c30a8097051e 0xd4c0ea4097848a) (w 0x25c00985270332 0x14f40f682608513 0x2a0c0ea428f82e6 0x25c1448553051e))) (q (q (w 0x91429386150026 0x19445fd853a812f 0x8344d985851472 0xc5c0cd87b9009a) (w 0x149c5c382450c2a 0x1c540518730841b 0x2e82106c097041a 0x19844574289828e)) (q (w 0x223a1a9c72f051f 0xa2441344278cd2 0x168c1ad87b88aef 0x9844d981991006) (w 0x83400281750646 0x1ee2106c2450a4e 0x149c30a819b14aa 0x2aac1474261848a))))) (q (q (q (q (w 0x25c13085898e5e 0x8361228a81041a 0x98655586611045 0x83610685778aee) (w 0x420a4c3e70291 0x179420f8a9b08d2 0xd6c026827f0526 0x29640ea82450a9e)) (q (w 0x8340a4852713d6 0xd4a026c59d0c2a 0xc12149c19b02ea 0xa4a1a9c53f142a) (w 0x66c1a985851556 0x149c04b804d0aae 0x14ec30a820d0292 0x155c0cd83531646))) (q (q (w 0x52404b8527009a 0xd4a026c615041a 0x15440cd830702ea 0x52404b85270aa6) (w 0x1d8a0cdc615041a 0xe0424582938cc6 0x14ec2c285a7039a 0xc5c191831f060e)) (q (w 0x8340a4819b009a 0x13604b85270c2a 0x5d40b98a390b11 0x10742f2809706a6) (w 0x18542938245009a 0xd6448241498aee 0x1674005419b8c2a 0x16220e6c3050652)))) (q (q (q (w 0x14fc29d81750b0a 0x15d40ea89e9039a 0x155c2a883b30332 0x66c04b82450c2a) (w 0x28320e6c527009a 0x14fc194800b13d2 0x18542ba830702ea 0x149c0cd8097048a)) (q (w 0x25e02681cd06aa 0x240a3814d1765 0x5240e6834f012e 0x136293804d0336) (w 0x22da04bc4231395 0x2a3c46e846d08fa 0x2a8c4f989b0828f 0x53606d8a7a8293))) (q (q (w 0x23720e6ca9b0a75 0x10d2106c8d10146 0x13343164317883e 0xc7c28143298982) (w 0x1304266879886a7 0x124103819c86b3 0x154428683e30c2a 0x30626780c08093)) (q (w 0x56a0cec2b1124d 0x182c1d4415b899a 0xea6245894e86b7 0x3e21d9c6111585) (w 0x108c21740f985ba 0x10be242847885bb 0x1e520a4c2df0291 0x15a419f44798c16)))))) (q (q (q (q (q (w 0xa0e2f98282867f 0x2e42164c5eb0591 0x159c0aa45038be6 0x70e11e81c282ab) (w 0xaaa11ecb1917d1 0x174451c42ab8b2e 0x153e0e287dc8a77 0xa722abc60916ed)) (q (w 0x159c1ca429d8756 0x90e3058242872b 0x3122bac6091241 0x158401c405780ae) (w 0x230c2b188f88073 0x23e42ae88f2818b 0x1626057885e8aef 0x15222cbcaa317a1))) (q (q (w 0x7fc02745498636 0x210a027c5b10aa6 0x273a2a9c8f30ad6 0x2a43e545a39332) (w 0x28c3308a61026a 0x16c61fc83e28b57 0x1716461856f1085 0xa722e7c6610189)) (q (w 0x10bc0f088010636 0x39405f8bd8853b 0x179402a8bd88bcb 0x1796551827680ab) (w 0x223443f85ab1101 0x17ac239861c8bcf 0x6b400d83ec8be7 0x55c0c28021136e)))) (q (q (q (w 0x5b40fd804e8037 0x149c309855102ea 0x110a027cb35164e 0x30c30589bd02a2) (w 0x7ee33488f682a3 0xfb651e803111b1 0x270422683fd06b9 0x176c2e883990a42)) (q (w 0xff627f889a86bb 0x4d444383ed03f5 0x261458b81d483f7 0xc5613c824b062a) (w 0x24c1378abb0a59 0x30c0a885cd0b92 0x210a029c06100a6 0x2ef42c440938062))) (q (q (w 0x230c469855f11e6 0x28c44da88f91142 0x18a446f884311a6 0xf043b04151947a) (w 0x28f446f43c18702 0x70a0a8c15101d2 0x1b7451086c10156 0x54451888c28387)) (q (w 0x5444da88f882a3 0x262c48b415192b6 0xfb63bb876d0dc2 0x11f446989291185) (w 0x206c469452d88ee 0xd7a2c4c5eb112e 0x217a181c00d0606 0xd34053872f1502))))) (q (q (q (q (w 0x13442f18aa90f96 0xc941818bb50982 0x16ac469848b14be 0xc0e46f81511206) (w 0xc9620f84c116c1 0x1872181c5450605 0xc0c44b857702d2 0x30c3038545066a)) (q (w 0x237c0a8890308da 0x30c0e9857a82d3 0x74e30e876d1222 0x30c34e80511519) (w 0x15dc2d588d30916 0x181c44b846d0a8a 0xe02181c1511206 0xc0c18f83251582))) (q (q (w 0x16ac469848b02d2 0x5a646f81511206 0x16f42df84eb165d 0xd7e1e783b08607) (w 0xd7a1d8c227036d 0x5fc0c2884302da 0x17b444b885f0606 0x5141d8430391d6)) (q (w 0x225c42f835f82da 0x1f2a1d8c8270bda 0x15ee09883cf814e 0x2fac09b84970069) (w 0x5ac2bb80f511a6 0x2f4430d825f02da 0x9dc30b88df0baa 0x3d42bd885e81eb)))) (w 0x9dc3088903084e 0x59e037816681eb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1026920227353051177),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,287233524986002379870711488553),(14,11953868503918762827785),(15,3984960646211910934569),(16,10957829906074121445417),(18,761165517469425716),(19,544759510679549850211432243333),(24,2072663),(25,3813588059175547798050338205386086438236397572),(26,8412688192243150422148),(27,67707889638215354966122592),(28,8783169758512061568340150718996521),(31,129659876868988179732037639),(34,972891882211803271),(36,589329282504851990483918438568),(37,9076770979996205637767),(38,127008962437301),(39,589330793846625478553500041397),(41,146467081652318135064054231881505223414115406601123796039474946057),(42,123622995628640611814883383),(43,8052963399303364421297108674666500),(47,74357461319977529968500898),(49,1139514613868953628),(51,1040435979809603719),(53,1139547607807819828),(60,126035128835749417312296977),(62,1026939476592099475),(65,139103590383803),(66,4422080338314117699579800034803847),(71,9335165016312028504233),(72,8707899145068238733486),(73,92367298945064),(75,9335160511064878801074),(76,1071983719337238694),(77,107598678045244540498288645),(78,8523368657784785150088),(80,589389831148963305959171850832155127349270),(81,16979255381),(86,3247018815224130355231),(88,1139531664957227170),(89,65894242622850078675615876),(92,31435871735624143372476457),(96,1139532216055480416),(98,9298194951023394496617),(99,1013426477343604766),(100,69218862422775455957721223),(102,9335061413729120550965),(106,12617801780),(113,1062955626676953224),(115,118761551708365),(116,463918595274367017),(119,544759510864026309692587393164),(120,389329884951174371177438964367626783047694),(122,623979210528573418066198798460),(123,1121519466880598216),(124,9334921798841399500947),(126,1139534415481471191),(127,139102583947348),(128,1013426477343604789),(130,130855843766437),(132,139102583783488),(134,9335169519913802858581),(138,125909249695949),(140,1026930677478531177),(142,117660630065238),(143,139102986444973),(158,8523265057398552051848),(159,3247018804229014020104),(160,1693419987324829749),(161,7969952817076222886035),(162,1031430430090764457),(163,136353804779609),(164,8449478085502700003490),(166,1040449723704950919),(168,138555177050236),(170,12101528030948740333609),(173,1013431976244912329),(174,3247018808627060711455),(175,1031442526463713481),(176,1823994134176776196),(177,6004316231099598000573751083728900),(179,905320293735932037),(180,76170628634435636802936887),(187,810742502202318980),(188,1026915284316102788),(189,1026919682362613892),(190,1026919682631049348),(192,9076811514592278274198),(195,1013402279430389790),(196,1139534415078727881),(197,252559716987521837668862312452),(199,69521204585161854402232454),(203,1040442026653720711),(205,1040455773166428295),(206,869294245831614633),(207,32038969482772916761501702),(208,119860794826885),(210,12618104422856315822099),(213,1139548158973976733),(215,2475676756727030871907466699316289960468070408),(216,31435318153132655941697544),(217,1026913082138239049),(220,10940022869),(221,16711581748),(225,11474338740137988890665),(227,136903425572948),(228,123155772080181),(230,8707894651365021622478),(231,396364600662286344),(232,139102986395829),(233,2454463750953809626553217221967927),(234,102266259734690),(235,1139531664151920802),(236,9224241334949502181530),(239,8707894651364685815941),(240,127008962699471),(241,105016045478050),(242,123159530414164),(243,127007486189734),(244,1035953269896061033),(250,10920940922624901677063),(251,76167344708611022822998088),(252,4464598511229095051300),(253,1139537164662710374),(256,170427993727007),(258,1107986125795221654),(262,1139547059529613432),(266,117658213859381),(267,9335178503470605254818),(269,32038895664264827462058000),(270,139103321989303),(272,869296994543485073),(275,869296994543542434),(277,13872496534515737878569),(279,9335047902374241239068),(280,954873081829687305),(282,16980295843),(284,1013427576855248981),(286,135252212621462),(289,36876517584271886373928979),(296,9076811512392852299977),(298,1032478869355459468289500422181),(299,136352864346197),(304,12282257533),(307,76471679385118693416779926),(308,1396149973036613654),(312,100066162040855),(313,609133602681357536392912289938),(314,104465886920854),(317,118209782268051),(318,1107989974220185750),(320,11437512783995016241190),(321,107598382910852910686052425),(323,126035017979635242799349786),(324,139103724937379),(326,1062963875161890992),(327,1116972980930379901),(328,1139528917520589001),(329,1008886589873487997),(330,8302003220902126739618),(332,16979877973),(334,1040457423105220809),(335,1261061226876968982),(336,1026935627428962436),(337,118761551667379),(338,1139548159376588957),(341,31435871780660690543042582),(342,9150611998933997396054),(343,9335034403677772824780),(349,127007486189744),(350,8486484173537817460935),(352,68010305569553751114662022),(353,76472860093842898354847876),(356,1693419988264484949),(357,1130522268155822230),(359,76472860093845647872565441),(360,819742003734659205),(362,9335083936125573103778),(366,9076811514592278274183),(370,136347495702615),(371,7932987261437885997188),(372,1107991073731813526),(373,105015575683230),(375,68916815471344631917691080),(376,153937533648901),(381,80273342496835),(382,136353669718105),(384,125908377051269),(385,41875225434021772036464569684641374230),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(391,999917878962077875),(393,609133602681357510002217107588),(394,74357387370869999076130966),(395,120411020501188),(398,7969916788280344584325),(401,1031448572972146821),(402,1031448024424554697),(404,8302030245798761267240),(406,9335092958717722132648),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(413,92369446412328),(415,99136381775375726545518600),(416,12886237309),(417,864771401797632121),(418,6612798422729536300421297610293289),(419,15053002578593220976646),(425,1040457422299799725),(428,9150598491986426708088),(429,12617996333166656675859),(430,621515421257923492424256774349),(431,8449478080004202217634),(432,1035945575865442438),(434,139102919237789),(435,1139528367697477686),(440,7121298999747462717602),(445,1108012517094449353),(451,1396163717603188789),(455,869294245563146402),(456,1026944423051427925),(457,8523368653936427344068),(458,10920936402533539455012),(459,15053020595190753755202),(461,923326993851793540),(463,8707894651362471149736),(464,932334193106534532),(466,15237433991633413005350),(467,986377388634980484),(468,1013427028241260745),(469,119860593524899),(471,139102516781244),(472,76169447840133694706622581),(473,9187347844052699832470),(475,8486529217774857560160),(476,127007083225174),(477,117659824758836),(479,10939760727),(480,68916926151808524284928198),(482,12886237305),(484,1067447680156934276),(487,138548935098421),(488,136349911810133),(489,105564056035449),(493,136901278269492),(496,15033720953),(499,125908377215139),(500,139101174259764),(501,1116972980930379873),(502,933442456770242035414397665302),(504,1335348),(505,123709488275613),(510,1013430876934693071),(512,138555311235258),(518,1013431426489106595),(521,1134987379439861881),(522,1139547610292060360),(524,2393579379407613799390024682512422),(525,124825059259460919339827222),(533,74357239914028594649227399),(535,1040455223410761924),(543,136347495620673),(544,12617996333166656798742),(546,136352327729239),(547,3468384250458057916424),(548,846786653983331404975054176263),(551,999917878962077846),(552,136347764326487),(554,1013428127551529110),(557,1117016415599001653),(559,990910679572848773),(562,12618117935304398225478),(563,69218973125754596407705732),(564,125909249663172),(568,3246906210388898136072),(572,11437373169107428777991),(577,118211795648564),(580,16711868617),(586,1013419880273846344),(590,1040449725718405270),(591,126035128804232467466305562),(594,74356059173766546995822742),(595,120411020501147),(596,74356280534697629862477956),(598,1076479072627450006),(600,123314344747336099095494722),(601,8523409190731657134287),(603,13134545706772720951337),(604,986407079945846941),(605,999917878961037335),(606,1139534412930908317),(607,8412670170691841892436),(610,8302030241949530955840),(613,13872496543862660603957),(618,1013416030305427496),(623,1139536614303375561),(624,3800484172986658979881),(627,76170739364441329396744364),(628,74961665934850811890278533),(630,118761551593619),(631,1040453574143418569),(633,112713432170669),(635,1135030266232430748),(638,8043748802220925706402),(641,107598235323386772274618404),(644,1067478469435760787),(646,130857387475110),(649,31133566412661804285370376),(650,163281168023583),(653,735403486688466248008510922790),(655,131407076245681),(660,15436906723),(662,76170296574990528126328921),(665,8449559153044570308740),(669,9335183031809378451618),(672,125907840344240),(673,139103590449316),(675,1139536612759576738),(676,127008962617545),(678,9335083936125572989090),(679,8412539555311223431337),(681,9298185926231953711209),(682,13208364209366676987945),(683,36573806468968724037967894),(684,124809201172684),(697,125359358943332),(698,299614738804488115303301300246),(699,9298194966416557285481),(700,11363649245956354228265),(702,74357424264358147099312296),(705,1639378441399271468),(707,15033860148),(708,9298127397578739753077),(712,139103456428220),(713,1135037413527748780),(715,69822587350213886613987490),(716,92369446150184),(717,1648378493358686254),(721,1135037963283595461),(722,131407076245678),(725,123703179010133),(728,8781663611061588770958),(736,76473265890690621108625570),(737,116561118240852),(738,9298059825442387337321),(739,106115355779234),(743,1135033563357323369),(754,74356059173768746019111074),(755,9150598488138068787264),(761,13872496543862660702281),(765,36573806527533662142373929),(786,16711876791),(788,16711950549),(790,981897982156013608),(791,103367511445549738097262614),(792,3247018816873397895199),(801,126454307012693),(827,1751936540138848260),(828,170427993604127),(830,1787965337157812228),(831,2040023),(832,396347006328758280),(834,1842008532686258180),(835,959366236768223379),(836,1032474637598514425730978979908),(838,3383607),(839,3547445),(840,106115489980583),(841,139102986346669),(842,1008926177124515936),(845,12101532540045925842961),(846,36574359997418665274425352),(849,9297983259302731743356),(851,3514649),(852,3547417),(855,3547421),(857,3514655),(858,3547423),(860,1013431976714739913),(864,3481897),(866,3547433),(869,1819512527466643500),(870,1842030525603495980),(871,8523395679932775022793),(880,3547447),(882,103366958002694580072947734),(883,80273342496875),(891,7932955736241568268438),(894,981897982156128310),(898,3449161),(899,3481929),(902,1026900988382969956),(903,11437512780696078639145),(904,262472003526792244406432153644),(905,900800198816596040),(906,954843394345042004),(907,138551887667272),(908,864771401797632064),(909,108202698242201285109932073),(910,1035951616199139392),(911,13208332683068834390054),(913,118211795820677),(919,1134987379439861884),(920,963850593599782998),(924,819735405523927094),(932,7969930301278451204229),(933,2924825),(934,139101174407346),(937,117659958976631),(941,1035908187637710950),(942,74357461319984127709347974),(943,139102516584605),(944,68916741666351189388239046),(945,1008886589873487968),(947,2039897),(948,1040435979809554582),(956,126034354072493372836585513),(958,9335047913926496157736),(959,972891882211819653),(960,1031448024021803144),(966,1026920232789541001),(971,972891332455989384),(972,1117012568181407864),(977,1139534415213011140),(982,1139529467276009619),(984,136354475253880),(987,16980418723),(988,1040455772025577638),(995,1139540462392582301),(1004,1008928926910234782),(1005,968374537145335958),(1015,1139548159779242141),(1017,139103322169557),(1019,138003474981060),(1021,139103322087600),(1024,1040455223679312073),(1026,108203214755541699262930982),(1031,139101979811997),(1035,1013428127148531847),(1037,125908511531209),(1038,125906229469331),(1047,71637267500358471861739718),(1069,1139540463197888669),(1073,138553498476640),(1093,1040457422299799716),(1097,12953395363),(1099,138553766912117),(1100,4503229787095005882048728666259588),(1106,127005338443912),(1107,9298185943824139755625),(1111,1116972980930379896),(1127,139102986444981),(1133,76169447826614099730939934),(1143,105565196853300),(1146,9335169515514951745656),(1150,1013416030305058846),(1152,1013428676904665284),(1155,15033958525),(1157,3416421),(1158,1540284404713701407),(1160,3383639),(1161,31435318297265438351081480),(1164,76472860093848946206097584),(1165,120960977666261),(1166,35666780058375670506635281),(1170,11437512784544503603222),(1172,972894631594893445),(1173,626473529124141192270933729400),(1174,1067469668241670228),(1175,11437481277489053745174),(1176,139104798736604),(1177,1135030814108516382),(1178,1134975282261262366),(1179,869299742987010207),(1181,31133566511758590756855830),(1182,1116958684728524830),(1183,7969961830873688367239),(1184,1261056280014168071),(1185,2548021),(1187,139103590695108),(1188,968378385771675798),(1189,8523368657784919367830),(1190,72241804197143180798927044),(1192,9076667379610442629270),(1193,8191327264457543114887),(1194,76472232805458052931461282),(1195,16577429685),(1196,972894631259349149),(1198,139103590645948),(1199,139104060145843),(1200,16711876823),(1201,972887478728573000),(1202,138555109081185),(1203,12617949331),(1204,106115624304809),(1205,7933005284632488460420),(1206,1139548159443738805),(1207,59489605696771159777096836939048624165),(1210,12617998517),(1211,1139529467276443805),(1213,139102986543292),(1214,139101979771037),(1215,123157517148214),(1216,74356907868128918866485383),(1217,999917878961578119),(1219,869296994006646920),(1221,3383655),(1222,139104194699472),(1223,15839133777),(1224,9335065933273479381197),(1225,123158188204128),(1226,1139548159779184797),(1227,131407076188334),(1231,106114214838408),(1235,1031448573777617060),(1237,8377402724799867251619418779992086),(1238,136905708183753),(1241,1139514621721690274),(1242,2040039),(1244,12282405028),(1246,12617969311018801217591),(1250,3514711),(1252,100617462030469),(1254,8412616123095850721344),(1255,1135037963283595468),(1256,16711868629),(1258,1013430876867518665),(1260,3514697),(1263,1135037963283333292),(1264,99135643847059385736527913),(1266,1261056276927004689),(1269,127008761110703),(1270,103366375415972),(1273,869298644079460514),(1275,39382618891470494255621747568169001028),(1276,109961632456776),(1277,12148162733),(1279,136352864411737),(1280,92368641007625),(1281,130855843930257),(1282,11437445230550092947487),(1283,105564391350312),(1284,16711852233),(1287,138551351017569),(1288,963857187447693335),(1292,1031445275444158597),(1294,1135024764445753439),(1295,9076811516241478590614),(1296,3481959),(1298,118761685950660),(1299,138551887863880),(1300,11363649245956488470569),(1303,10920940906132697063462),(1304,16711950537),(1305,74357461319989076585472166),(1306,1540287703248609311),(1307,1022571721747150195846537592854),(1309,100066027806774),(1310,16711950551),(1311,12617965749),(1312,8302003217603390636168),(1313,1013415473569841180),(1314,117658348609669),(1316,123709488275652),(1317,12618104421207048380447),(1318,972895730301067411),(1319,9150553435095270719608),(1320,109960826789897),(1321,869298644079460476),(1323,11437445230550093045801),(1325,68010194880092556976603304),(1326,1062973220608024765),(1328,16913006713),(1329,1117002668415320073),(1330,103366240837765),(1331,1035937876733272169),(1332,139105000005820),(1333,1261056280014086152),(1334,138552827387990),(1335,138552693170260),(1336,138553901129830),(1337,138550679904310),(1338,122609909473438),(1340,130856984846512),(1343,136352327770232),(1344,125906229543045),(1345,1108016912255041711),(1347,1139516821281816738),(1348,1040435979809603759),(1350,1013428676904665224),(1351,136352864346199),(1354,16912769145),(1355,1139534415280120018),(1357,1031444175731146949),(1358,1135011022027219100),(1361,869299743725289634),(1362,120960776315027),(1363,9335115474518916276417),(1364,1135026966690889852),(1365,2039991),(1367,8458230324885248585012813404741700),(1370,14905446628855839596585),(1372,968371787091099795),(1373,3099395317541934088198),(1374,9076798002144061571143),(1375,1067478469435760772),(1376,9298172442926567202940),(1378,7859218307238809895077),(1381,138549740380200),(1384,136350716665896),(1385,1396180210076278806),(1386,886400735277397602011667947561),(1389,139105000005852),(1391,1139531116745236690),(1392,138549739921448),(1393,981897982156210240),(1396,1139531116745236676),(1398,11437512784544503578655),(1399,120960709206217),(1402,9150553421901131186296),(1403,108314513285254),(1404,465525886210949823445525536671426889138180),(1405,105563585945664),(1408,123156577591336),(1409,4990042280206309504225034221305990),(1410,2231322579063310946033274303594518),(1411,9298127387684947132540),(1412,76473265962750964663812252),(1413,869298644079050780),(1414,139101174423733),(1416,107598678076773038438522948),(1418,1139531664957284516),(1421,120960709206212),(1422,905332389907144840),(1423,123708011610197),(1425,108312969494662),(1426,1026920232789540996),(1429,74960817064825511073480744),(1430,968378385771700374),(1433,139100368904339),(1434,129757876101316),(1435,15237433991633413062711),(1436,9076770979996407218326),(1437,96768366002309),(1438,116561654906933),(1440,981902380337037398),(1441,869298094457880751),(1442,136353669652553),(1443,7969961829224622252167),(1444,9335169515514481582200),(1445,1139531663682060445),(1446,16644571233),(1447,14228357173),(1449,1071986468653228208),(1450,139104932896988),(1451,106115154485405),(1452,139104060407987),(1454,5131974576753941799110387325239336),(1455,6673378279763901587705455291572292),(1457,123709823836373),(1458,69520245214845237038596230),(1459,136904298897591),(1461,129757473218736),(1462,100067638419510),(1465,1139540463332106397),(1466,1540279456911474719),(1468,9224480049372071608498),(1469,1116998820997038176),(1471,255046176938117856474140295190),(1474,113812943798447),(1477,1013431976714756297),(1478,1117016413183123576),(1481,107598678058758090038738980),(1483,2056441),(1485,125906699329705),(1487,136349911810101),(1488,139103724937380),(1492,1139540462862344349),(1494,14161453220),(1495,139103590695076),(1498,1031443076219551945),(1499,16577372324),(1501,609136323133386549133479051398),(1503,1261056279074488337),(1504,8265010639264086229046),(1507,1008926177124515961),(1508,76473302716614328085455010),(1509,136904230830134),(1513,4665511347147453021144332090482857),(1516,224855832674310),(1519,1076486768806142126),(1521,138555109081153),(1522,123155772080213),(1523,86871888273438),(1525,110512261349521),(1526,1108012517094187174),(1527,609136019684333936175377432744),(1529,1013429776953188485),(1531,1062963875161702575),(1532,9150337241971252297848),(1540,1013423729102160047),(1542,1117016415599001685),(1543,1117016410699767872),(1544,1117016411035598933),(1547,1013416031244951606),(1549,564564738657337360201624387716),(1550,139102986657980),(1560,1117016415599001630),(1562,626465367140761254057028124768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109e0a885ab1205 0x109c2bdc66711d5 0x5bc0df45f79206 0x182e54e869082df) (w 0x175c0548b0b04b9 0x17dc05783db0c42 0xf6e21388eb141e 0x15ea213c66703ed)) (q (w 0x183646f829d853a 0x15ea2fbc8d30bee 0x2de230cc5c5080e 0x2aa4125863b083e) (w 0x18544f5837b03aa 0x15241a98527104e 0x122c1c98aa886a7 0x186433388eb064a))) (q (q (w 0xf6c469831f0a92 0x159447c85c50aa6 0x159447c860d1086 0xe4e42185530b8a) (w 0xd4e30d83530bed 0x14420d86bd0359 0x1240bf838509ca 0x1260f383f70b3a)) (q (w 0x79e55483250af5 0x53c23680c30092 0x234c445831f0a92 0x21dc14e88df07b6) (w 0x149c1c9884306a6 0x234c2a481e68093 0xd3c1a588df07b6 0x9143ed40498092)))) (q (q (q (w 0x16f42dc862e83cf 0x2c42e38c08853b 0x199c33488d50212 0x4263288639101a) (w 0xd1a1a9c1351101 0x65409e434797b2 0x106e4a08aba827b 0x15f2272c3270871)) (q (w 0x1bc3a445499506 0x14cc01189a68aa7 0x36418a45b98bbe 0x5ba18ac2e10c2e) (w 0x7bc1e4416f80de 0x6ec477885c83df 0x120c4278587163e 0x6ee0dd885d0776))) (q (q (w 0xe921ddc05d0d39 0x1ddc370876d125e 0xeac27e43c98186 0xad44ba85c68907) (w 0x15762ae88d88b0f 0x23522e0c5c10c9d 0x27cc0dd45c58cce 0x18363fb81aa8bef)) (q (w 0x235c156805f0ab9 0x164434981d10ba2 0x203415a896d12ba 0x29c0dd405f8c36) (w 0x4d43df805f055b 0x17e11c88c5099e 0x42630d8109028d 0x4241dd8a79116d))))) (q (q (q (q (w 0x162c5a085e90b42 0x257432a863711ae 0x29c0dd82b512da 0x4dc3cf81350f7e) (w 0x4bc3f080bb0ea6 0x2c4111821d10d6 0x8e446284cf101a 0x1164219405f80be)) (q (w 0x426485876f0c3a 0x2f4a02fc05f0b89 0x17c5364147880e 0x6ea08ec11d0473) (w 0x207439742b5856a 0xc041af81bf0086 0x209c0b68145044e 0x209c1c741458062))) (q (q (w 0xddc1b984ec844f 0x167c037850d0e5e 0x65c11388a50322 0x65e2bb88a70466) (w 0xc421d81690af5 0x4ec1d484e686e7 0x3d45ab823306be 0x9d435185e50baa)) (q (w 0x209c122819d1546 0x23e41b988771392 0xc41d840f58062 0x294c03f820e86e7) (w 0x1ad44b48233022e 0x2c1439685950cb2 0x1a8c3f68a1d146a 0x6745518275016a)))) (q (q (q (w 0x209c21d82451392 0x230c19c80c508da 0x514479852501ea 0x21da03fc03111f2) (w 0xce41b9807f03a6 0x23e407a88c3018a 0x1fe018846d0bfa 0x13ac062c12f11d5)) (q (w 0x3d6018843b143a 0x45e44b81970c39 0x74e018882706bd 0x165a1afc191044d) (w 0x89a0cec245033a 0xbc40c543738062 0x11041d2835b007a 0x15140d1846d1162))) (q (q (w 0x7cc07a89110186 0x1ddc3b686a906e6 0x74c0ce8877022e 0x11b441385fd06be) (w 0xf242ba403d8062 0x11b42fe8197022e 0xc4061817f11f2 0x3d60a2803d00fe)) (q (w 0x3d443b818d044d 0xf6018803d00fe 0x152c2e4846503ed 0x1fe4c589110bfa) (w 0x122c1928ac10705 0x1a8c46d40f58af6 0x28fa08bc8770fda 0x51643b882713e6)))))) (q (q (q (q (q (w 0xe5c55d84170dc9 0x7d45c98685076a 0x1db4362890b1222 0x187415587770ede) (w 0x23cc44b852503f2 0x11b42fe88b111fe 0x14403084268317 0x17f4214869d032f)) (q (w 0x29aa0cec52b08da 0x110c39686a9032e 0x45c27c819d0b7a 0x53c0c5852b1502) (w 0x2d404f80a504be 0x1f2c122842904ea 0x11b42fe887716ae 0x1e9c48e88c2822f))) (q (q (w 0x24d409b8a7909f2 0x17f4176866711d6 0x199c06241978b7a 0x3160cb80bd0fda) (w 0x14ac03f833501e9 0x3844618ac50316 0x1b140d6805100c2 0x31430e87770eda)) (q (w 0x27c052825f029e 0x17f45ab87cb0852 0x7fc104817f08da 0x91454488f9022e) (w 0xe4c0e2887705be 0x240a03fc1451086 0x1fe43b807f1556 0xc0158a4911d5)))) (q (q (q (w 0x9145838a8104be 0x237c30b823d11be 0x1fe421887700fe 0x1a343ba8ad30c39) (w 0x3162ff869f0d4e 0x2894461831f1649 0x107422c847d0a5a 0x3d623688df01c3)) (q (w 0x287a08bc2f304b9 0x51600188eb0a02 0x24dc4f9826302e6 0x62e21d882705c6) (w 0x18430e85891185 0x31434680e50eda 0x65e2ff80bb15da 0x65c3f680d70315))) (q (q (w 0x5cc1314197858e 0x2874171893713e6 0x16f444b8443104e 0x1a344e2876d0c3a) (w 0x237c061826d0dbe 0x65e16385ff032e 0xb7421583a90021 0x11b447588c311be)) (q (w 0x65c22c847b08fa 0x67622c852c832f 0x30c3f6818b11bd 0xb1c1368aed016a) (w 0x5d417982628317 0x1a343b6861d112e 0x65c397819d0316 0x175c11d85e30492))))) (q (q (q (q (w 0x17fc1c98843022e 0x14742bd411780fe 0x225c1958435086e 0x5120c5c19d0c3a) (w 0x30c3f688df0602 0x5161368aed016a 0x2c1b584ff1579 0x10cc21a84c1061a)) (q (w 0x23ac030847f0546 0x10ec39180031186 0x28ca0cbc5e30bae 0x230c4f08a53066a) (w 0x10d4494830d15ee 0x74e260800b0a3a 0x29ac3d3812b0fd9 0x122c4618061177e))) (q (q (w 0x10da0e9c1d30866 0x74e0e984cd064e 0x1b4016825905f1 0x39c193807b092e) (w 0x209c11085e30c36 0x88417c407b848e 0x243407941f3904e 0x1dc0838285068a)) (q (w 0x125c1b1806d005a 0xc84461402d886a 0x1bfc1c6802d053e 0x1a140d480530d56) (w 0x27c34e849b0cfa 0x2c2c159825909c6 0x10a425781f30536 0x91c30d88b111fe)))) (q (q (q (w 0x242c35786c50032 0x5143b689110ede 0x1b84137818508f2 0x23ac4f287a70476) (w 0x62c3bb86a9033a 0x30c2ff85d70bc6 0x13a421b402d91be 0x1e9c03d802d0866)) (q (w 0x61447c81d313ca 0x237c061826f02fe 0x186c4798897032e 0x1aa4370819d0476) (w 0x62c3ba89d90eee 0x17842f182490e5e 0x1cbc18085ff0bae 0x10ec001402d8492))) (q (q (w 0x147430d88eb092e 0xef456084e280a7 0x18434e40778706 0x26f419a80771186) (w 0x11b4115876d1222 0x128c21688df0186 0x1de2ff840f083a 0x14c429783b50835)) (q (w 0x1724292803280f7 0x30c04f869d00f6 0x120424588df11d6 0x242c488805306c6) (w 0x1ddc3b7876d0d52 0x1dc0ce84350456 0x8c01588f3112e 0x17fc21480191502))))))) (q (q (q (q (q (q (w 0x53c12e82b31616 0x18ba00cc02d04be 0x10f4029c0c30bfe 0x18743b68911074a) (w 0x1de0c280b90606 0x237c061804911f2 0x122c40d845911d6 0x17fc1c988430286)) (q (w 0x16ec402826a8173 0x262c3b9861d0b7e 0xe5435e86c10d1a 0x3ce23e85ff030a) (w 0xa9c309840116f1 0x196c062410784ba 0x16f434f89110886 0x237c061869d01ca))) (q (q (w 0x18407988f9020e 0x108405c88c308fa 0x17fc00c872f164a 0x45c016825f029e) (w 0x66421807f0726 0x6c44898211131d 0x184c5dd8a9a820f 0x1a1c46f87ed01f6)) (q (w 0x41c05a80c30176 0x14e429b80f311f2 0x2e421b88c3061a 0x994540872f0842) (w 0x45c016825f029e 0x64421807f0726 0x1a7406188de8173 0x225c592802b1636)))) (q (q (q (w 0xb412f85ff0172 0x210c03f8393022e 0x244402940b98032 0x2a04479822b0eda) (w 0x103c21088df0612 0x2b1447584371636 0x2e403088c314b6 0xb44fd825f104e)) (q (w 0x210c03f8393022e 0x210c01680f50032 0x6608b839300fe 0x1304016c42b0021) (w 0x116407084330bae 0x11b446f841d0752 0x11f4461847b11d6 0xb616e802c80a7))) (q (q (w 0x2e602d81370f4d 0x2c92029c0530031 0x1fb434080510f02 0x6142eb8005102e) (w 0x146421861311f2 0x230c079814f04bd 0x175c30988f900a2 0x14c1c9807f1086)) (q (w 0x39c01640518032 0x107400c847f00a2 0x244414e40518af6 0x18414f869d0d3e) (w 0x1da070c0c30bfe 0x1de47580c30bfe 0x172413781a700f5 0x244459280330476))))) (q (q (q (q (w 0x27c37086a91216 0x1ddc3b7876d00b2 0x23cc44b822b0d3a 0x230c03b88f90092) (w 0xe4c42188eb01c2 0x392019c0c30bfe 0x8ac3bb86a90172 0x5a447c804911e6)) (q (w 0x237c01980c31086 0x64002805300a2 0x312024c42900fe 0x1844998a6b05b2) (w 0x10a401980491186 0x6400283931086 0x14446f80c300a6 0x4d42bd401980fe))) (q (q (w 0xa1a00cc0190f96 0xce319824105a6 0xf6a024c4cd09c9 0x22e2028c0a30cc6) (w 0x124a029c8c30cc6 0xf6c46940598cfe 0x16c10d407791be 0x198c018807680f7)) (q (w 0xa0403d40b9918a 0x6b42b881db0e1e 0x138401081c30036 0x18040ab8561003e) (w 0x70c52b401b830a 0x1ee4e888368043 0x174430781ab0925 0x4d402986270c42)))) (q (q (q (w 0x231a029c0a70f76 0x2e2070c0af0202 0x235205cc0e1015e 0x122405c40e18cc6) (w 0x2312029c0531412 0x2f7c2d740b9815e 0xdfc07140e78b6e 0x38e11985b701ce)) (q (w 0x198c12e82b317c9 0x1dc31085d71462 0x28c40f2843b1412 0xc421d8a0900ee) (w 0xc438b40f38376 0x124a07ac48d1172 0x189c07a88b5092a 0x3ce02980f30876))) (q (q (w 0x258c51e89d100b1 0x1da02cc61b116e 0x23542eb86630e9a 0x12245048a310c42) (w 0x14c0dd80f300b2 0x17fc0ab80a080a7 0x2861a6838080b3 0x164a079caf71449)) (q (w 0x2dac0b7855302ce 0x3d6203821d0466 0x2cb413a860b0949 0x15f207dcaa30c2e) (w 0x40654e82c50516 0x1dfa083c37117dd 0x3ec24284070896 0x3ee10e8009026a)))))) (q (q (q (q (q (w 0x1dfa08bc3c70b25 0x16942da4145869e 0xf8a0b3c407052a 0x2e2a0b4c34909fe) (w 0x8740f6811701f6 0x4040ba89b881f7 0x41c52e81ed01f6 0x2409a8617043a)) (q (w 0x121407a8407028a 0xb7c2e3816681f7 0x51400480fb05b6 0x13ca07dc407090a) (w 0x198403b4101845a 0x59e10e80fb028b 0x143a0b7c21d0289 0x59c0adc15b025e))) (q (q (w 0x59e07d8399073a 0x122c00584c10871 0xd2c48041758642 0x16d417a8b648317) (w 0x101c1ee812f148a 0x5d40c580f5000a 0x122c3bf848b0642 0x3ec0b3816f080e)) (q (w 0x20242d5880c81eb 0x1efc2d587bc81f7 0x5d63308aa882cf 0x4d43e5803d0559) (w 0x62c03f82ac8317 0x87413286610f96 0x1fe08e816f026a 0x34c17383070701)))) (q (q (q (w 0xc141c0418b81b6 0x60427e8011002a 0x185c24282950316 0x202409a81b8832f) (w 0x13f20cbc407032e 0x12140698a4d0302 0x1154008419d8c2e 0x185c24280db05ba)) (q (w 0x8740ce8412834f 0x13ec5c5419d834e 0x107412883ab081a 0x1fc30b819d032e) (w 0x87454a407f81ea 0x178c06d8948832f 0x2420cec485168e 0x2a8c16f85c70b1e))) (q (q (w 0x101c0ce809185b6 0xe64048419d8732 0xe6c12680d304f2 0x185c2038545033a) (w 0x8745384091832e 0xc1402186f6833b 0x10bc04e8a4d0bc6 0x2a8c0ce834f1296)) (q (w 0x65c24284070202 0x36c069839a833b 0x2460cb8091033a 0xe74048815b02dd) (w 0x1fe07a807f0732 0x1fe03f821d144d 0x24603f86671171 0x16da07ac2170375))))) (q (q (q (q (w 0x3ba0adc5850a8e 0x12ac14b84370a12 0x62077c1110bb6 0x6646f8077007a) (w 0x1fc01ec66710c5 0x4ea088c1bb161a 0x171c17085b70812 0x163432a84dd05b6)) (q (w 0x6842db416f9546 0x2c2408781f102f6 0x1534327863702de 0xb6c2e384f305be) (w 0x43e551858d0caa 0x43a02fc03100bd 0x244088825300fe 0x1ee45b9813a821f))) (q (q (w 0x102409e819506ea 0x1634087895501ce 0x24403f8aa30b8e 0x2a1c16f82e105b6) (w 0x39e03f82df07c2 0x39c4b48617020d 0x4f601888d4821f 0x1542087c10f00bd)) (q (w 0xd3c32a85910b52 0x46c09d80df0216 0x92c0ec809500ce 0x8dc11685c70ed2) (w 0x2f1a033c61505f2 0x18dc29d837b0202 0x43c30a80670bb2 0x19e04880e700fe)))) (q (q (q (w 0x48402384090111 0x178410785b504fe 0x27ac2cf81990576 0x7d455d40478c2a) (w 0x29c29787c5076a 0x1de42e5823f015e 0x1a3c36281570af2 0x16643b7890b0eee)) (q (w 0x7242f6847b0c3a 0xa6c2fc81e90ae6 0xd3c02f40898572 0x2242cf81990a1a) (w 0xc446b4089950e 0x24403f8088812b 0x1522044c11100ce 0xe7c2d785d30bc2))) (q (q (w 0x94c0448585065a 0x88c15b80e70222 0xaba044c067150e 0x137c18a80cf074e) (w 0x16142a080e30276 0x11c5f58b3b00d2 0x6344c38b850a9e 0xaa4111808904ce)) (q (w 0x1fc03382b9150e 0x39c08882530122 0x23aa023c07f07c2 0x28c46a406782a2) (w 0x1ef405187be80ff 0x24616f8a888113 0x23aa001c0030375 0x199403340cf8062)))))))) (q (q (q (q (q (q (q (w 0x542071c03101bf 0x62c4a540e78cca 0x42e0f685928203 0x6ea03fc07f118d) (w 0x107c25c40f381e6 0x2de412c8652821f 0x46e31b84c7083e 0x55e41983111069)) (q (w 0x2bea0b7cbf30efd 0x30c508417b898a 0x2ce00580b28317 0x2eb2071c0e311a9) (w 0x2ca0cbc43308be 0x8c407240b38022 0x67633580668333 0x14c43e41a7911e))) (q (q (w 0x80c0e284e68353 0x101c3b089cf132e 0x22dc05180e68363 0x18a445a8627090e) (w 0x39e0298a3110fa 0x6ea0dcc4fb0c59 0x2a441a41c38566 0x210c018807a838b)) (q (w 0x1a6c2578b5e80f7 0x4c40dd878f119e 0x7143d782b9015e 0x1ec41a815708de) (w 0xd8c4da883d0abe 0x1ee421883900a6 0x16bc1ec877d0829 0x2d542c285470b6e)))) (q (q (q (w 0x1fc4421807b1076 0x20e4331805306c6 0x11ac500844680f7 0xce427c80cb026e) (w 0x274441588fd106e 0x14c4da883d16ce 0x135403d40cb80f6 0x10c203dc0cb106a)) (q (w 0x107412840cb9536 0xac412d41578c1e 0x9740dd41c582e6 0x20dc330809283a7) (w 0x2b2a049c07b1082 0x210419d88350312 0x1ae20c4c13500f6 0x20d419481890372))) (q (q (w 0x62604981350676 0x1dfc1c4898300e5 0x62409b84ff0692 0x24e2038093090a) (w 0x4620b7c80102dd 0x2b8208cca6703c2 0x1ec41688370062 0x100c4c84189947a)) (q (w 0x7660c48ad08373 0x76e2c28a9b1669 0x6cc533811916ba 0xb645df80c50ad2) (w 0x61c23e878f0176 0x24c4158833026e 0x1984421821d01fa 0x62442081d9105a))))) (q (q (q (q (w 0x19a426a882c8127 0x2104049847f106a 0x210c01888370312 0x24e0c488410cc2) (w 0x1ec50341199602 0x24c41c81191082 0x24e12481ba80f7 0x6ea08cc1710375)) (q (w 0x96c0dd416582ca 0x61e12f81ba82e3 0x6ea0c4c27d0375 0x98c0dd41b38562) (w 0x5ae0b581ba83b3 0x6ea0f2c2450375 0x5b40dd41e9848e 0x5ce0b981ba82db))) (q (q (w 0x5f20bbc25302ed 0xafc0dd417d84a6 0x7c64f681ba83db 0x6ea0f9ca650375) (w 0x26cc0dd41f593f6 0x7fe17481ba83ef 0x6ea101ca3f0375 0x2a040dd4205840a)) (q (w 0x83e55781ba8413 0x6ea108c78d0375 0x2c540dd41438286 0x86e4ca81ba842f) (w 0x14ca110c96d0375 0x255c0dd422784a6 0x8de1b281ba8463 0x6ea11ec75f0375)))) (q (q (q (w 0x2f040dd423f897a 0x91646781ba8483 0x6ea123cbb70375 0x2ccc0dd42499736) (w 0x93619181ba8497 0x6ea047c08f0375 0x7440dd41df83be 0x75e0eb81ba83a3)) (q (w 0x6ea12cc3010375 0x259c0dd425b964a 0x5260a481ba84bb 0x6ea026c04d0375) (w 0x79c0dd404f809e 0x97e12985b883cf 0x6ea00cc0190375 0x94c23342638b0e))) (q (q (w 0x94e1298b6c84cf 0x6ea08dc11b0375 0x7140dd4197832e 0x71608e88dc8377) (w 0x237a0e3c1c711a1 0x23140d5848d01c2 0x174410a8627015e 0x27213cc62104eb)) (q (w 0x1074065409d890a 0x13fc1ac40cb88fe 0x12841de879884fb 0x604241845284ff) (w 0x1214128802d01ba 0x107424284328503 0x2e7c33083ce850b 0x4e41198b6a850f)))))) (q (q (q (q (q (w 0x2a3403881d30216 0x13fc0688287061e 0x121426884fd02ae 0x130400a84551036) (w 0xa1426784cd0026 0x13440ab82870286 0x13342608015090a 0x2a320a1c285099e)) (q (w 0x11540a180dd0082 0x94430b84850692 0x24a41d04157883a 0x133c54a4287883a) (w 0x50c0ab8817050e 0xa1c4118485050a 0x50c2428157102e 0x5d41ac4143947a))) (q (q (w 0x13042668a3d0286 0x13f20a1c285099e 0x1c6a0abc4c309a6 0x1b844c5826b0b96) (w 0x74a0bac7770eda 0x24c140426b856a 0x23aa140c5d70bc6 0x204444188b9186a)) (q (w 0xa1e05183da850b 0x5d60c2860902e9 0x2e2c0bd812102d1 0x2d42ba8595080e) (w 0x19e43eb8501089e 0x1b8423b8485030a 0x50c43f82c90eee 0x2e2a145c6090aca)))) (q (q (q (w 0x2ec3eb817b0a02 0xa2c19a834907da 0x18240a1887f0592 0x1f220bdc565030a) (w 0xc6c234416782ce 0x6860d0838a8517 0x47214ac66b11a9 0xc446e42978062)) (q (w 0x23a214fc297053b 0x16140e642a392ca 0x2ed20e6c4e30ab2 0xfdc0e682a7883e) (w 0xc7c1c083bd080e 0xa4457481cc8553 0x4f20afc15f063e 0x199c43182ab899e))) (q (q (w 0xac62ea8bb4855b 0x51c12fc25f1769 0xc1a0a3c781063e 0x222c1bd8023002a) (w 0x2982159c3e70a4e 0xaac15882b3028e 0x1e0419284cd0cce 0x97a155c2a9055a)) (q (w 0x218a12fc31f00de 0x199c155814302be 0x50c4e882a28557 0x57e155814302be) (w 0x4140bb81b514f1 0xdd412f84f707ba 0xaa418f818f06c2 0xd643d8410582be))))) (q (q (q (q (w 0xaa448181050696 0xaac46e80310556 0x51c53f410582be 0x150c1b0890309ee) (w 0xaa418f81051116 0x13da082c15f0556 0xdd41ee8a31131a 0x4144da818f06c2)) (q (w 0x41618f82a902be 0x1a4145878109c5 0x2ed426f82670bbe 0xc7c0828005062e) (w 0x42082c31f0872 0xc2414580690f2e 0x2a942ef841f044e 0xc7c1f384311432))) (q (q (w 0xc241fb80c8828f 0xf9c21080b3044e 0xfdc05040c9863e 0x3245da40a18022) (w 0x4140a384db0992 0x32412f81a08193 0xc7c08281470992 0x28412683a08193)) (q (w 0x2ed408785df0166 0x32427683e712b2 0x101c0e640b3863e 0xe8418483810862) (w 0x13b41f383070736 0x112059c0b3063e 0x24a2050c0a107fe 0x2ca082c24d0bbe)))) (q (q (q (w 0x324082831f0142 0x2ce01e82a28143 0x326138818b10d5 0x282082c2e511b9) (w 0x122c01e40a1854e 0x28424082970142 0x51e2c2803c821f 0x237424582e511d1)) (q (w 0x2842478481021e 0x43e08c81708143 0x1134290835d0579 0x2c8c29e41198bb6) (w 0x5de332828682bf 0x62e1b783cd067d 0x25ea0c7c1ed0ca9 0x146422641a189a6))) (q (q (w 0x193c32a85d10bb6 0x73617582f8836b 0xb3c1fa8349105d 0xb42113c143090a) (w 0x2d3c0474007800e 0x23c0398388811f 0x89c006842504a2 0x4bc09a80070586)) (q (w 0xd241fa8455026e 0x50c132858b059e 0x4c2e0400d890a 0x1c0da82c30c92) (w 0xfd422a89d5025e 0x3424282650692 0xb3c2698aa680e7 0xa72006c00d00e6))))))) (q (q (q (q (q (q (w 0x34073807380be 0xc410a400d86c6 0x133c09a8433083a 0x123423f829c811f) (w 0x23c23f805f011e 0x834018827880bf 0x2bc468408f80be 0x17c0478a3d01cf)) (q (w 0x6d651e88f0811f 0x2d3a10ac05f018d 0x80410a4227824e 0x15a426587770dc2) (w 0x216a047c08f0bfe 0x17c047863f125a 0x2cf4057805f169e 0x1e6202fc00d00be))) (q (q (w 0x186c5a2408f89f6 0x85423b88b4842b 0xc431488dc842b 0x1ec12484be849b) (w 0x662124c8b50ade 0x22d451e8b45026e 0x31416c80c68333 0x92445a8b450332)) (q (w 0xad407f8a3d11a2 0x31a07fc00d00be 0x1ca063c0ff0176 0x176c3f98a97091a) (w 0x31c02f84cf0442 0x13fc259811880e7 0xb2a063c5db0ba2 0xeac18383130582)))) (q (q (q (w 0x162c016800b002a 0x19542e885db018e 0xad400682650442 0x1464016c0fd00be) (w 0xeac06e8898818f 0x3fe008800b002a 0x9aa06ac0d50741 0x74a08cc05f0126)) (q (w 0x46406a8357061e 0x31c07f805f056a 0x3407e802d09a6 0x98c2da40d584ca) (w 0x3540048007095a 0x99406380ff07f2 0x134c07e805f001a 0x912006c12f005a))) (q (q (w 0x36006805f0a3a 0x4d4016c0a90111 0x360398429001a 0x23145cb87ef0059) (w 0xb614f86290062 0x18a402fc0a91189 0x7b401887bf038a 0xc405c402d805a)) (q (w 0xc408e802d049a 0x1ce5438654805b 0x21aa044c55f0505 0x2e643688690b56) (w 0x9aa063c02d0529 0x220431085d704ea 0x3560e280c7818e 0x1ea07fc1bf00f5))))) (q (q (q (q (w 0x5b403d411992d2 0x666049818682db 0x6fe3f181270f81 0x1ea01cc98b0071) (w 0x18e42e341c5933e 0xad2122c5b70c9e 0x25dc0e44249819a 0x94620e8481049b)) (q (w 0x97e28385050d29 0x17a446380a111c1 0x2b7c27e42678bd6 0x194213ac41d0522) (w 0x41a13cc8f51256 0x2c45e48aa30122 0x87c2d24107823e 0x23a208fc5ad0b6e))) (q (q (w 0x16340c742838cd2 0x1fcc45c428b89ae 0x9d620e844d04ea 0xa5628587d91839) (w 0xa14bc6670ec5 0x1d8c3bb876d0072 0x1b9c22c84850456 0xe638685e90876)) (q (w 0x2fc1da80af1575 0x7c2ab85fb016e 0x5ea00fc00308f6 0x7c34a800d0cd2) (w 0xd8c24488af0e1a 0x1c5205bc07b0876 0xa441cd80bf8532 0x13fc1878210853b)))) (q (q (q (w 0x3f4520829d016e 0x5ec16680210072 0x22bc00f8763001a 0x1d6c21d83630912) (w 0x5d201cc07b0e1a 0x1c541648039066a 0x340bd82cd0286 0x10ec3ad801f0ec6)) (q (w 0x1c342b585ff06c6 0xe603d8489115e 0x2de309834f0eb9 0xc143b18143017d) (w 0x1ec3868039003e 0x2dc3ad83630876 0x1224457830b04ca 0x16140af8946803f))) (q (q (w 0xa3a00fc30b003e 0x26d41474039947a 0x1ec38980e91032 0x52c12d40b7860a) (w 0x8ac3bb805907ce 0x11b407d83e70e1a 0xc1403d82fb0dce 0x16639880b70186)) (q (w 0x16441180530681 0xc1439880b706c6 0x2de01c872e80b3 0xf4c182401f803e) (w 0x2fc14c8826817f 0x2fe18281430e2a 0x101c07dc399023d 0xee40a183330786)))))) (q (q (q (q (q (w 0x1fe208fc3050876 0x2fc00f85fb0222 0xc3423b811f00f6 0x10ec1dc875b06c6) (w 0x1c340a18715060a 0x7c2448822803f 0x1edc05b401f860a 0x2da00fc305003e)) (q (w 0x2de591830b175e 0x2fe10e800d0e71 0x1ff44b08669115d 0x11fc01c8827017e) (w 0xc1400f80b70662 0x26d42d285ac803f 0x1fe201cc3050396 0x1cbc182805904c2))) (q (q (w 0xc14449801f017e 0x1cc41df83050682 0xe200fc305003e 0xf0c1cc833107fe) (w 0x7c3b183eb0666 0x16600f82968073 0xc1402c89d11045 0x1cba01cc7310072)) (q (w 0x22bc02cc0310cda 0xe400f876300a6 0x19ac3fe40b786c6 0x1d8c18280b7023f) (w 0x12dc1f840b7803e 0x1d6c0aa87031216 0x1c34182830d136a 0x19b4457414b8072)))) (q (q (q (w 0x1c4c018872f0296 0xe400f8763016e 0x7c02c8762816f 0x2afc07d40398072) (w 0x2dc03d832f0542 0xc1401c8823136a 0xd8c029811e80b3 0x208c00f876300b2)) (q (w 0xa4a01cc3050072 0xe45d7872f003e 0x1cc200fc30b1646 0x47c3b140398062) (w 0x8d41e28823147a 0x29c1f440598e5e 0x5c26e860c816f 0x1cbc404801f016e))) (q (q (w 0x2bc1f4401780b2 0x5e3978059002e 0x16639780bf052d 0x1643cc89d10071) (w 0x5c1cd83a70742 0x19cc45740398e5e 0x2de018872e80b3 0x1e8c3b189d100b1)) (q (w 0x1cbc00f80390e32 0xd0a01cc0b70e62 0x1cbc3338763017e 0x16433f879880b3) (w 0x1cbc1d38039055e 0xe600b83a10736 0x5a02cc031018d 0x93c07c40178026))))) (q (q (q (q (w 0x2fe33382e4816f 0x97a07cc3d704fd 0x1edc16a40fb8a02 0x52e2ff8924823f) (w 0x5a20aac3e904c5 0xa240ad415f87ea 0x5a626b818e82b7 0x24620bac1e50bc9)) (q (w 0xbfc1a3417b8286 0x15623a8054831f 0xeea0c5c5690315 0x198401c41cb88fa) (w 0x4262ff81088423 0x24ec044864104a9 0x1ec01285250c0e 0x1ca4510870712de))) (q (q (w 0x1b94393890b1726 0x17c42af841108ba 0x1ea012c311050e 0x59403d42298452) (w 0x8ae119807a82cb 0x1ea10fc21f00f5 0x19403d407180e2 0x1a6034807a80cb)) (q (w 0x1ea0b5c16b00f5 0x64403d418d831a 0x6560ca807a8323 0x1ea037c06f00f5) (w 0x6dc03d41938326 0x1ee0de807a836f 0x22ba0bcc1a302f1 0x198c01c41a38422)))) (q (q (q (w 0x6f60b6853e8073 0x8ce108867f115d 0x187a038c0711639 0x68c00f84350baa) (w 0x8d424681a2846b 0x68c01c87628347 0x68c05787148347 0x3a455587388347)) (q (w 0x26d43ad8a310e26 0x93e0618024846b 0x6f4555870d0e72 0x7c5188713046a) (w 0x26d43ad81a30616 0x7c0288762803f 0x277c0f581b6803f 0x1462ca817f0b5e))) (q (q (w 0x1c5401c86290ec5 0x1cc200fc8af003e 0x7e457801f0cfe 0x6448140398422) (w 0x9ec01c41a380ce 0x101c04e40238046 0x23ec0298888813b 0x18dc15c82a4837b)) (q (w 0x8a410f81d48423 0x8d61768b4c8453 0x25da047c4ff011d 0x156a12ac41d0902) (w 0x16ac5374207840e 0xa6c514819084b7 0x2642a885910162 0x1ca04cc34f0c26))))))))) (q (q (q (q (q (q (q (q (w 0x220c04c859f0b4e 0x220a039c8110cd2 0xd8c01e8669008e 0x231c128803c8133) (w 0x1a343b6856b0592 0x1f043d6803c84a3 0x374463825f814e 0x9441c48069015e)) (q (w 0x21b42fc87e30402 0x35c3bf803881bb 0x238404c80dd01a2 0x37605788c68133) (w 0xb3401042618632 0x9843b0401b8036 0x8604c8b390702 0x3ec34a84230d9d))) (q (q (w 0x1f8c01083ff07ee 0x184c2fc82510402 0x23842f4801b11c6 0x94624080dc8043) (w 0x6c471834f0041 0x6e47082510bd2 0x8639184ed0ec5 0x2ce2128c3f70d29)) (q (w 0x10459c42619606 0x258446a404186a2 0x116423b846111d2 0x9ee1958a2484c7) (w 0x9fe4e8846b11a9 0x98c463888300a6 0x8c615a82308513 0xbac1d183f70109)))) (q (q (q (w 0x1044c082950276 0xbe401c823104ea 0xad40aa829104ba 0x107422c8811047a) (w 0x235401e88b90e46 0x220c23e811108da 0xa244748263118e 0x113c06887628083)) (q (w 0x129c01b411192a6 0x841a480931572 0x1c8c4a981110ec6 0x3ec3ec8aee8043) (w 0x13bc04c83ff07ee 0x28422c849d069e 0x14c4748263118e 0xde020888306c6))) (q (q (w 0x14c47480470079 0xa4401e409986c6 0x1a412f87628223 0x13f41fb83890efe) (w 0x6c22c88110d2a 0x28404c886d0222 0x220c1b1805311d2 0x6e13188c70082)) (q (w 0x19342bf81091621 0x2ba40608637061a 0x6c01e83a30bea 0x238c1db809910da) (w 0x14c47088e9006e 0x10444184590142 0x98c463841d06c6 0x11b43b388e88037))))) (q (q (q (q (w 0x23a200dc01b11aa 0x6c45c847d04fe 0x2d4a00dc263118e 0x24fc00f403787be) (w 0x2744463401f8952 0x23a423588d508ea 0x6a020c8b908fa 0xa0c020848901c6)) (q (w 0x1074130401b8036 0x2660ca807a8083 0x6da071c665019d 0xf2084c27703c6) (w 0xdf407f41118062 0x3ec14a41558ec2 0x2a1c0aa84ef03c7 0xd3c15d859f007a))) (q (q (w 0x44408e8147076e 0xf0c2da88111106 0x7dc0f141478b6e 0x164c27782bb0b3e) (w 0x47419983b702fa 0x444015853903d6 0x16d42db83c3028e 0x220c11586691022)) (q (w 0x56c01e41118cd2 0x15942b588e311c2 0x4ea0a3c6691106 0xe405b80af046e) (w 0x12040378069118e 0x7540388381070a 0xaec2cf834f0d2a 0x16142c6858b076e)))) (q (q (q (w 0x444408803d027a 0x51c11585b70b6a 0x47a038c6691106 0x251a05bc3b70492) (w 0x2a1c32741118a4e 0x231a0a3c5a70b3e 0x64405880c117ca 0x204410881470a1a)) (q (w 0x4f405b834f0c6e 0x1a543348883007a 0x55603883f707fe 0x238c47081110079) (w 0x4460aa85650ad6 0x238403989430295 0x1f8c56d822105b2 0x1b3c05a80fb0942))) (q (q (w 0x4f421186371296 0x21b41fb83ff0d2a 0x2dc1b1803d008e 0x1c40888379007a) (w 0x51a023c6691106 0x4542d786950c6e 0x4f40ad858503c2 0x238c4708527007a)) (q (w 0x15bc2b185690456 0x220c40880471172 0x8ec0e940478cd2 0x18743bb86e104da) (w 0x1c605d82b50bfe 0x5c4072806102d9 0x23841428a690bba 0x1c431f801b0bd2)))))) (q (q (q (q (q (w 0x6c16c80bb018a 0x912038c2b505da 0xdea039c2b51022 0x14bc47185230c26) (w 0xfdc039857f03f2 0x25f411b814f0d2a 0xa1409e8be502e2 0xad431f82ed06c6)) (q (w 0x17fc30e876f1216 0xffc12840b78036 0xad432780730c6e 0x2de13380b680e7) (w 0x7a4088c5c705f1 0x1cc2c68937016e 0xad403887e31022 0x231c2408020816f))) (q (q (w 0x1cc2c580fb016e 0x8603887e3027a 0x30408180870245 0x24c11080f5098e) (w 0x9ac11e85dd03d2 0x4ac3d08bbf016a 0x1aa4408858d126e 0x6c2ff861d0eee)) (q (w 0x193c31c811080e7 0xa32043c811056a 0x43c3b1409387aa 0x24c22b80d701a2) (w 0x3042e38087126e 0x19542e885dd0c72 0xad440880730c9e 0x8ca039c13d083a)))) (q (q (q (w 0x115c0ef80d701a2 0x30404985d10bb2 0x16144ae854714d2 0x204403985e911c2) (w 0x22e403887e3056a 0x1ce09e841d0042 0x4f403983af01f5 0x1ce03887e3056a)) (q (w 0x162c32a83bd0489 0x24a043c2b51022 0x18e422686950b8e 0x193c2e885db0c6e) (w 0x53c10b40b79022 0xc443448535095e 0x2dc2bf858511c2 0x1dbc485808701f6))) (q (q (w 0x231c24c85eb0be6 0x1f8c01088b900e6 0x6c30d82b500e2 0x722010c5ff027a) (w 0x1b8410087e3024e 0x6c01081410eee 0x17740834021808e 0x1f043e384dd0356)) (q (w 0x4f430b8811014e 0x8406e886d019a 0x8631f80210482 0x6cc2fb818d02e9) (w 0x264c010803c808f 0x2400780168043 0x1a40c981c4802f 0xa601480ee807b))))) (q (q (q (q (w 0x2fb2038c2b503b1 0xad432740738322 0x863338020810f 0x2c00880150071) (w 0x4626984c30017 0x148c2d789f70b69 0x167c039821f0a1a 0x87443440158322)) (q (w 0x18a05bc87f001a 0x2dc4ae80638152 0x2b8a060c6690042 0x24c45ac83ad012e) (w 0x1d542bf81dd0b06 0x242c02a80890a06 0x18743bb876f0d52 0x21e42f5863f10c2))) (q (q (w 0x68202ac5250ac6 0x79404b8ae300c6 0xc408e80550c2e 0x1560108669016e) (w 0x224485876f0591 0xfe42d085ad0afe 0x304294888500aa 0x221c2b180af03ae)) (q (w 0x2dc31f801710fa 0x8542fc80210cd2 0xcfc19a85b080ab 0x276417c805d0416) (w 0x22409b87430f26 0x1bf42bf84ff0b42 0x25740d0865510de 0x75c15a86370446)))) (q (q (q (w 0x219c43882530442 0x5c02a800d043a 0x2dc018811d0c7e 0x8ba02ac0210cd2) (w 0x2dc04bc5110152 0x8402a80c18cd2 0x346049844c819b 0x35e006821d1475)) (q (w 0x2dc02a84d7019a 0x2da02ac0210cd2 0x3363348021015e 0x13e2c2804d009d) (w 0xcfc34e803b031d 0x18743ba89d90316 0x27342b4801500c2 0x75c2cf804f110a))) (q (q (w 0x21f42fc8473019a 0x2dc2f5863f002e 0x184c2a280210cd2 0x56018811d00aa) (w 0xfe41aa820707c5 0x167c0d086fd09fe 0x75c15a85d90c6e 0x3410e82530442)) (q (w 0x2dc31f8017002a 0x15430980210cd2 0x25a00ac031023a 0x2dc00a84d701ae) (w 0x18a00ac0210cd2 0x2dc57181a1019a 0x12144ea80fd0cd2 0x8400a8031023a))))))) (q (q (q (q (q (q (w 0x3410e8c16802b 0x8433480b7002a 0x540608020802b 0x2dc00a84d701ae) (w 0x4743f980210cd2 0x2be200ac0210062 0x54530403b8136 0x23e40748876809f)) (q (w 0x18e0f9807480ab 0x51203ac0150b9d 0x545374097802a 0x30600a8a268137) (w 0x2efa066c01514e5 0x35e16c80bb018a 0x11f400a87ed0f4e 0x4bc09b86610182))) (q (q (w 0x1d4066804f0042 0x8409a83ce81bb 0x3be330804f002a 0x4d43e580a90135) (w 0x26e02780150042 0xbe40f881651545 0x225a07ac22b008e 0x2d458381cb0412)) (q (w 0x12c02040fb83ca 0x107423f80fb03ce 0x185c09b87a70136 0x30400a80210032) (w 0x3bc06e80750bf2 0x229a020c661009e 0x5fc06281b702da 0x2ec16c8681177e)))) (q (q (q (w 0x18a025c05d08fa 0x7940238099029a 0x4dc3d3804b10ee 0x6409786130fda) (w 0x30400a8021002e 0x3bc027822b0082 0x17dc079404b8cc2 0x64048814d08fe)) (q (w 0x234c00b804103ca 0x8409a87cb0152 0x5e00a804f01de 0x1e9c00b80d70199) (w 0x542888137126a 0x84027847d05da 0x1984060804b0ade 0x663708a04802f))) (q (q (w 0x68a020c6610135 0x3bc02081430cc2 0x144400a804f002e 0x36c0f340158042) (w 0x3c01c40178326 0x1ea004c0130012 0xc72007c21f0322 0x131c00540138896)) (q (w 0x12e0fd88e28083 0x6e407e83fd0015 0x3410e8874809f 0x13ec27f80ca80c7) (w 0x6ac014832e80eb 0xae44ae8ba91636 0x22345cf880f09ba 0x1132014c8e912ca))))) (q (q (q (q (w 0x17442ed8093006e 0x151c4ae8a691692 0xde00482b90b0a 0x23a411a802901cd) (w 0x39c12a89648053 0xa64748b9f0052 0x121422a81810015 0x24600481d480f7)) (q (w 0x17da04cc009126d 0x240fb409b8012 0x31600485c68183 0x2d2a065c00909f9) (w 0x2405840cd8012 0x35e00481d68163 0x151a06ec0090291 0x2408040ef8012))) (q (q (w 0x3ee004815681e7 0x7a080c00912d5 0x24114401f8012 0x3d600480f48207) (w 0x422023c009008d 0x116c44640098012 0x1d402741078052 0x39a084c47f099e)) (q (w 0x41c5f180290fe6 0x1fec065817a8053 0xf02073c48501fa 0x5ba083cb8b01f6) (w 0x1334005410f869e 0xa203ac4ff00ea 0x41608280298cfe 0xa4088c45111b9)))) (q (q (q (w 0x7040fe80f0822b 0x15c35587590b36 0x2ac52581a50cbe 0x1b8435989c50f0e) (w 0xb6410083370dbe 0x18ac05e815d014e 0x4145bd405789f2 0x2ae05387c9111a)) (q (w 0x2ae05586650229 0x3b627a80ed093d 0x1444014805900cd 0x41631480b681e3) (w 0x237a078c0f10155 0x16447c4115818e 0x164447411d936a 0x2ac014811c8247))) (q (q (w 0x1bc0348038823b 0x189c24680e080d3 0x2ac014811500df 0x4f60578029118a) (w 0x2ac014805910ed 0x17427584468283 0x516235878b0f82 0x51e05580290245)) (q (w 0x49c2e881ab0fd9 0x2ac0a281470c42 0x11ac0ae80c3014e 0x48a0a2c13d0672) (w 0x51e05580290256 0x51c3d481310fad 0xce4235815d028a 0x6aa0a2c0a7027a)))))) (q (q (q (q (q (w 0x21843d986210ba2 0x2aac053814510ee 0xd8c07b811d0156 0x48a08ec0ab0052) (w 0x2ac014811d00a6 0xa408281508053 0x49c3e240298156 0x26d402b80a70fce)) (q (w 0x4f423586030156 0x29c33181be80af 0x11ac02b833902ba 0x2ac555897f027a) (w 0x14c4834057920e 0xa40558057020b 0x57411387de8053 0x26d4465833908d6))) (q (q (w 0x21a40558053027a 0x2ac313848d1556 0x15c314887e80af 0xa605780ab0052) (w 0x1f043f181250f41 0x30c0538a35177e 0x6c4da88e30d4e 0xe1c36f89c50cd6)) (q (w 0x15e0558029027a 0x26b42ea824d01bd 0x231c02b88b9091e 0x15e01480ab0cd6) (w 0x19c401440a78282 0x15e02b886d014e 0x15a053c6650051 0x2ac55580a701e2)))) (q (q (q (w 0x4f40bb802880af 0x13e4223402980ae 0x29e202800a80af 0x1fe05180b700fd) (w 0x1161c0804506c1 0x1f9a014c0150051 0x28e3e28887024e 0x13e23f84cf009d)) (q (w 0x342055c19b0071 0x2be005810b09fe 0x10205bc1e103b5 0x12c3e2404189b2) (w 0x8e4440404b91f2 0x36430b807a81a3 0x10c0cc803880f7 0x8ac12c81b701fe))) (q (q (w 0x2e82021c02902da 0x161430980b70236 0xa403840b78052 0x544e8890280e3) (w 0x37e4e88b4c81b3 0x37c014816d00e1 0x424474407181b2 0x544e8807101bf)) (q (w 0x2d3406f407181b2 0x37e4e880d9002a 0x1a0422b8af50fd5 0x21d42d9818501f2) (w 0x5cc0488b430b42 0x176404981df02e2 0x257c47b80410ba2 0x3bc4ae8083010e))))) (q (q (q (q (w 0xad420e8585016e 0x23a44ff88c100c2 0x1c401480a100c6 0x274400a80d901be) (w 0x1c400a811080e3 0x674021888e8107 0x69c04140878106 0x2aac02a80528123)) (q (w 0x4540438091136a 0x162043c0710106 0x1c6043808300e2 0x198c03840838cca) (w 0x105c25a80ec810f 0xa41238a1e8123 0x2de04388e88127 0x6da06cc0290331))) (q (q (w 0x8ac12c80ff17f2 0x2234014816d01b2 0x1d206cc0150106 0x1d623f8a1f0302) (w 0x37e474867100e1 0x543e483f3016d 0x20419e803e816f 0x2940b186b70cee)) (q (w 0x1b7436f86c1013e 0x1fac3d280bb0cf2 0x994000812f026e 0xa42b3818500c2) (w 0x14ac4608665111a 0x2dc05080d900e2 0x5446e808711d2 0x12cc1ac8432807f)))) (q (q (q (w 0x23a423f803f11ee 0x5446e841d010e 0x20616c813e807f 0x1c43328663127a) (w 0x36401f8a8f00c2 0xfe00a80a11182 0x9ec06980db0071 0x37c30b847f00ea)) (q (w 0x5401f887511ba 0x25441048a4e80eb 0x185c03a888d0376 0x5443a81e511ba) (w 0x1faa03ac029007e 0x23a4052c12f039e 0x36403080710cc6 0x230403a8339151e))) (q (q (w 0x223402688f70142 0xfc00a88750106 0x136313803f8052 0x1c403789d1007d) (w 0x1a344d5406f807e 0x134246888280e3 0x238a021c03f0086 0x6a402180e90c52)) (q (w 0x21c01f89b50142 0x21b2021c08300de 0xfc02180870c52 0x10c555803e8087) (w 0x5b40e181d8807f 0x126401b40438052 0x70c01f820d023e 0x8d444689650052)))))))) (q (q (q (q (q (q (w 0x23441e880150a22 0x170a01bc015007e 0x1361b18053007e 0x13414384890229) (w 0x1054469404d806e 0x19fc08a406f807e 0xdc026806f050e 0x183c07b40378cc6)) (q (w 0xa40b8404d8c42 0x1d6014818680df 0x6ca041c02903a5 0xa40ec40878052) (w 0x2de01481e48143 0xad206cc02903d1 0xa40f640db8052 0x26e014809a81bf))) (q (q (w 0x302076c02903e9 0xa410140c18052 0x3c6014820481df 0x83a07bc0290411) (w 0xa40c440f98052 0x44601482208213 0x8f208dc029046d 0xa4035411d8052)) (q (w 0x47e014821a80d7 0x91a091c029047d 0xa412541258052 0x4fe01481d0827b) (w 0x97206bc02901ad 0xa406e41418052 0x51601481fe81bb 0x65a001c0290005)))) (q (q (q (w 0xa40e141478052 0x52e01482808293 0x9aa0a6c02902d9 0xa40b441558052) (w 0x56e014828a82af 0x5920aec02902d5 0xa407a41638052 0x5e014801681eb)) (q (w 0x23a2014c029008d 0x19fc4744047802a 0x38a0b2c037002a 0xd8c02640e3806e) (w 0x2354071888300a6 0xfc00a88e902ca 0x434481404d806e 0x28f401f801511a2))) (q (q (w 0x352071c04d0cca 0xfc04b40d58062 0x164106409781c6 0x188203bc03f00ee) (w 0x1da086c14d024a 0x1de07180970cca 0x303a04bcc0d11a1 0xfc00a88d100ee)) (q (w 0x342071c04d147a 0x34601f80d504b6 0x61405680a91485 0x22042088461021a) (w 0x35601f887f0bce 0x10c0a6c3d111a1 0x30c2021c03f021a 0x23442088461015a))))) (q (q (q (q (w 0x3441b1805311ba 0x3a446040ad807e 0x14543f0410d91ba 0x3a40a7812f072a) (w 0x4343108053024a 0x3540218185015a 0x13403b80e301a2 0x221c4da85e68087)) (q (w 0x16542058a02815b 0x1e144f2865f0f4a 0x2dd459b89c50d3e 0x35606182d909f2) (w 0x71c054813502cd 0x524041410d807e 0x175c05487c5024b 0x2b408689b50c42))) (q (q (w 0x34401f8043038e 0x10e026807701c6 0x21b451e801510e9 0x1eca026c0370086) (w 0x18842eb80a9024a 0x21dc43a866510c2 0x21a402683670172 0xde01b8043007e)) (q (w 0xca021c0671205 0x28f447b403381d6 0x2341fd80a6809b 0x3bc06d896480cf) (w 0xdc00a888d11d2 0x3dc527408d80ee 0x237406e86170212 0xdc05b8015111a)))) (q (q (q (w 0x5404b40a780ee 0x29c21d808d0bce 0xdc5558077007e 0xfe5a68046806f) (w 0x2cac1c483f704f1 0x11644ff87230202 0x2360ae807480ef 0x23401c80d30289)) (q (w 0x25e30b80b7002e 0x282053c0db0231 0x20a01cc03902ba 0xa605b86170052) (w 0x1ba050c1410071 0x2640b1858d12be 0x306a04cc0db014e 0x32c005815d07ee))) (q (q (w 0x8ac407811b01fe 0x1a601b813d00d2 0xbf406d814100ed 0x2374474800311d2) (w 0xdc01f80b3002a 0x22b45ec84b080ef 0x25f400583cb11f6 0xda205cc11b01b6)) (q (w 0x3e4382855f031e 0x2e428b87350e6e 0x25f400583cb005e 0x4c43d283ef0236) (w 0x2344478831101b6 0x13c401c8037023a 0x1a43f58a631182 0x47409e81270262)))))) (q (q (q (q (q (w 0x36c00a88dd11d2 0x2e01f80770166 0x136426383fb0109 0x7bc033402f8082) (w 0x44432a820b0c6e 0x14032802f0162 0x36c01480a105d6 0x53404c80a70456)) (q (w 0x237400580990276 0xc059803f002a 0xe01b801511d2 0x38408a40058cfe) (w 0x1a02001c003000a 0x2fc0014005830a 0xc21d80588017 0xbe331800b141e))) (q (q (w 0x2c1201cc0ed02f1 0x2dfc115803f80a2 0x15419c85250abe 0x10ec02c88f311f2) (w 0x30c1328463136a 0x14c00184eb006e 0x2dfa020c02f0016 0xce4292855f007e)) (q (w 0x198c020403f806e 0x18440aa88768083 0xbc00586210bae 0x23ca005c6630082) (w 0xa017c037012a 0x241c020c00b019e 0x11e005804680ab 0x262c51b80510e3d)))) (q (q (q (w 0x14601b855f0672 0x3b42db8117086d 0xdb41b583e5061a 0x1e8402e80510e02) (w 0xfc27c87e30256 0x188411585d50bae 0x18fc00d80c301d2 0x157c00183390082)) (q (w 0x2c47089b511c6 0xdc02a804700a6 0x2f41d987e28037 0x2f2a020c0b7016a) (w 0x6e00580470036 0x26d447180250209 0x2384061802111d2 0x2c00d88c7050e))) (q (q (w 0x92010c0370006 0x238c02a80530082 0x21b400a88e9136a 0x231c47080030042) (w 0xe01b800b0036 0x13c2428407020d 0x4409f400b806e 0x39c005810309fe)) (q (w 0x235c00a81b48017 0x5e200dc0370006 0xba010c123004e 0x6e332801b0876) (w 0x221431483911191 0x5447880030036 0xfe45fb401b806e 0x89406080110c96))))) (q (q (q (q (w 0x146c28940278182 0x10610c81ae805f 0x9ca023c0870399 0x14601b841d00fa) (w 0x2aa02ac1b900f5 0xd3c0798a4d0bbe 0x1662038485021e 0x12cc21984c105dd)) (q (w 0x17601b847f083a 0x1e94044874b177d 0x15fc039813311ee 0x55c06685910ba2) (w 0x230426b80df023e 0x14440218a3d0016 0x1fcc4688b4507a2 0x28f400588c10176))) (q (q (w 0x532032c5110086 0x1fac2808129009e 0x14440218a3d00ca 0x25f40478b8a80cf) (w 0x20a034c4d701be 0x144402181a10296 0x30411280e680e7 0x28f4034813900e6)) (q (w 0x1444021800d04ca 0x5e403740738006 0x47c2ee808280ef 0xcc55a407b81be) (w 0xcf404f8161033e 0x28bc56a81590426 0x1b743608a21072a 0x1ef450281850db6)))) (q (q (w 0x18140e388cd116a 0xce16682650002 0x12a042c47513f1 0x1eec4da8061000a) (w 0x2a400185110f92 0x1cc3f98033010a 0x10c033807b0226 0x57a019c0030a22)) (w 0x20c09080c10b42 0x4407d8455061e 0x12143f585011716 0x12e2888043147a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,224),(2,3800425626190697717768),(3,100066162565253),(4,74355911599816155940028456),(5,1139534415212912680),(6,139103321989175),(7,127005338173480),(8,139103322218702),(9,552186547448562092710214901893),(10,121),(11,118209782013992),(12,15975344272682642645023),(13,100),(14,11953868503918762827785),(15,4990007617582904150088096790118520),(16,344403642885956515459618256464358682107945),(17,7932924201697455186054),(18,3800484190580992712726),(19,1139534415615467665),(20,118210453495848),(22,16980386006),(23,3311962868617140189177299075061215906807201800),(24,2072663),(25,532351698020808579292277956639),(26,8412688192243150422148),(27,229),(28,1026918582649389097),(29,2182529575755597087560306168418967103093982491587895640105),(30,905329640255578152),(31,41874251826361269628582393589197504534),(32,20280743991107836902665968107751698009355639201800),(33,138546787582048),(34,69521204585165703364550852),(35,869294795453210782),(36,1013428677710028933),(37,8302003217598423957534),(38,1035951623782727782),(39,1139534415682789589),(40,609133602681357538043387887774),(41,16711688264),(42,626465670147083006447577391263),(43,3247018808625449844744),(44,1040455223410761911),(46,1040455223410860232),(47,117661971955741),(49,1139547060267655288),(50,557138002016558427787028135967),(51,68010010011786917454471208),(52,76473708689113982386282616),(53,139104932593728),(55,12617924772),(56,1022574139820154865833218457622),(58,1458340),(59,8412562072209579868201),(60,126035128835749417312296977),(61,16980385949),(62,1026939476592099475),(63,9335016388171966111808),(64,396364599655653384),(65,1540274),(67,12953559213),(70,11946467368),(71,9150598493086072537208),(72,15385147557460805148701),(73,8302034750498369994902),(75,118210386386984),(77,12953559214),(78,1040455223410761864),(80,12617564200),(81,1035883993683443740),(82,614086268683885632032564887560),(86,8301998720050673795136),(87,343045504242122885878859804968518721970352),(91,1499315),(96,16980091054),(98,12953534641),(99,139104932773974),(100,117659959279639),(101,981902929958609095),(106,2765598690818126263591563027739865072626114591),(107,16980345006),(108,1532083),(111,16980091037),(115,1139534415212912816),(116,463918595274367017),(119,1540279),(120,135252212572310),(122,135252883726376),(126,1139534415481471191),(133,1135037413527748797),(139,1135037413527888044),(141,16980336797),(159,16980345019),(161,123709488275657),(163,120960776315013),(164,12953559197),(166,136353670201464),(168,138555177050236),(173,139103321825437),(176,1823994134176776196),(199,3763523147339181645830),(202,127005875298344),(208,139103322087612),(212,136902620020800),(216,623991301447188226015902662857),(222,65977878904896),(227,116556286443604),(277,12953460776),(289,36876517584271886373928979),(295,3800484190580992712759),(299,136352864346197),(308,1396149973036613654),(312,100066162040855),(318,74961702855364405498650744),(425,1013427574439329856),(428,9150598491986426708088),(468,1013427028241260745),(488,136349911810133),(524,2393579379407613799390024682512422),(543,136347495620673),(546,136352327729239),(548,846786653983331404975054176263),(554,1013428127551529110),(568,3246906210388898136072),(605,999917878961037335),(655,131407076245681),(682,13208364209366676987945),(713,1135037413527748780),(721,1135037963283595461),(786,16711876791),(792,3247018816873397895199),(801,126454307012693),(831,2040023),(832,396347006328758280),(860,1013431976714739913),(869,1819512527466643500),(870,1842030525603495980),(880,3547447),(899,3481929),(904,262472003526792244406432153644),(910,1035951616199139392),(1017,139103322169557),(1157,3416421),(1160,3383639),(1161,31435318297265438351081480),(1165,120960977666261),(1172,972894631594893445),(1190,72241804197143180798927044),(1238,136905708183753),(1242,2040039),(1250,3514711),(1255,1135037963283595468),(1263,1135037963283333292),(1266,1261056276927004689),(1276,109961632456776),(1298,118761685950660),(1303,10920940906132697063462),(1304,16711950537),(1309,100066027806774),(1310,16711950551),(1319,9150553435095270719608),(1320,109960826789897),(1329,1117002668415320073),(1338,122609909473438),(1343,136352327770232),(1351,136352864346199),(1365,2039991),(1416,107598678076773038438522948),(1442,136353669652553),(1457,123709823836373),(1461,129757473218736),(1477,1013431976714756297),(1478,1117016413183123576),(1481,107598678058758090038738980),(1521,138555109081153),(1523,86871888273438),(1531,1062963875161702575),(1544,1117016411035598933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x10c3f98be70fbd 0xbc51740738a22 0x184096879d0432 0x71c45a8487030a) (w 0x1e6a017c50111a2 0x4b40c28a510082 0x95c23a89b5117a 0x1062020c50108b2)) (q (w 0x190c0c284710976 0x4b452889f90622 0x1041e889b5090e 0x1cc280804f005e) (w 0x19c03d80330096 0x10c302801b059a 0xbe0018511002a 0xbc019c06b1119))) (q (q (w 0x144400a8043001a 0x25c43a400d8006 0xbe1768003147a 0x115400880f101ad) (w 0xac03740118c2e 0x101c0d080cb0706 0x23a020c48501fa 0x1040138b8b0026)) (q (w 0x4e40088a4f00da 0x10c51e848500d2 0x152008c0b70a22 0x121443a80110a02) (w 0x462888043147a 0x56c08d813f0041 0x4e01b84d701be 0x121c3128a3b10d1)))) (q (q (q (w 0x4c3f98021829a 0xc01785110086 0x4a402780208027 0x144402180130a02) (w 0x18c00840138006 0x462888043147a 0x4c0198a3d00c5 0x144400a8043001a)) (q (w 0x31c46e400d8006 0x23dc045809c8027 0x1a42b081130272 0x18c005804b01ce) (w 0x2e2888043147a 0x1fac02e81290299 0x15b42af806511ee 0xc51e800b1182))) (q (q (w 0x65401180088017 0x5c47b80c1001e 0x185c2b6855f01de 0x4443a88c1016e) (w 0x4c0068a3d0016 0x6c00185110086 0x30444684009802a 0x22005c0030286)) (q (w 0x2d8c001400d8cca 0x175c0468034801f 0x11fc007827d00a2 0xc0978265083a) (w 0xc09a814d006e 0xac00380928023 0x10cc512803504fa 0xc132841d08fe))))) (q (q (q (q (w 0xf340c74007806e 0x60c352870706d6 0x1a0407280051226 0x2d1418880bb00c2) (w 0x443f5800711a2 0x2c460800d111a 0x4bc00a801b0012 0x54001800d111a)) (q (w 0x2e3400140058cfe 0x532003c0150012 0x46001800b8286 0x12417b84c1015d) (w 0x1f400f8083028e 0x22340a6841d08fe 0x185c00380110cca 0x540018875016e))) (q (q (w 0xdc00280090c7e 0x3a002c003147a 0x1342ce814d06b2 0x277c00888c10abe) (w 0x223431f822b008e 0x3e01b80030cca 0x3c2b6800b1181 0x164026400b8006)) (q (w 0xa42b685611182 0xc0058665111a 0x2c0978a7e8017 0x2400a8003000e) (w 0xc51e80050036 0xc0068352800b 0x123402f4007800a 0x5446e86270006)))) (q (q (q (w 0x1600280070f7e 0xc28880310085 0x1400a8665000f 0x164c53a86b88013) (w 0xc20385b7022e 0x4dc531400b806e 0x11c0058a8f0102 0x1c31f843b04ca)) (q (w 0x1fac05488d10456 0xc09a87c9025e 0x2c04380a0801b 0x8ac001812f007a) (w 0x298c19c80a48017 0x23dc0058a8f1182 0x21d409b80f50c2a 0x1f2405488d1001a))) (q (q (w 0x18fc004888d026a 0x10ec0018015000e 0x745c94007800a 0x1be40b08159035a) (w 0x10fa005c6cd0d96 0x1da006c005002a 0x8b417b80d9028e 0x143a007c037018a)) (q (w 0x3c2da83df1236 0x1c002843b0d72 0x2234001848b080e 0x273a007c015001a) (w 0x643c34011806e 0x16542ce865f11ee 0x3c26683590022 0x18c481862b0c06)))))) (q (q (q (q (q (w 0x21d416c800509f2 0xc3f58407000e 0x3e00a800d111a 0x2a3c46080610101) (w 0x21d40038005001e 0x352007c0150fd6 0x3c468841108c2 0x1c00286030fd6)) (q (w 0x18c481862b10ea 0x54001800d111a 0xc006888d025e 0xe403a400d802a) (w 0x23440a3800f806e 0x111409a87c90152 0x540068007016e 0x46001800508b2))) (q (q (w 0x26c17b810b17ed 0x13341ac80ef006e 0x2a446880630022 0x3422281350f92) (w 0x145478407002a 0x24a400740118006 0x1f2405488d10916 0x2444221840f026a)) (q (w 0x4dc3d289e50d3e 0x3405b84450006 0x4430184f9000e 0x1400a87eb017a) (w 0xcdc03c803a801b 0x110c2e4800d1182 0x1a7c48580911222 0x444f280a50d42)))) (q (q (q (w 0x4dc2f787a500b6 0x18c09a89030f92 0x1fac27c80bd088a 0x14301801b0006) (w 0x5445688fb000e 0x2f8c0188004800f 0xc003812f111a 0xb40a84007802a)) (q (w 0x8ac01f400d8876 0x1c72007c1c710fe 0x1f9a007c00f004a 0x3a008c7df004a) (w 0x19940d4801109f2 0x186c4da801b04e2 0x189c24684591462 0x1c006863f1556))) (q (q (w 0x2182006c003000a 0x6a4056887f049e 0x1234006812f0012 0x6c51886271556) (w 0xc00380050876 0x168c28f8b6a801b 0x6c41cc80450786 0x1c44224800a801f)) (q (w 0x160416b82d30b9a 0x2c44134826f02a6 0x1cf437089c51726 0xc343a8874f0d7a) (w 0x16544a6855500e2 0x273c31585ef0486 0x14942b081850186 0x221c43083a902a2))))) (q (q (q (w 0x14c0de85d50066 0x6c1b18407135a 0x26d400286030876 0x24000800d0c36) (w 0xc003848d0852 0x2043f34001806e 0xc0748887025e 0x2e030846b136a)) (q (w 0x4bc13880570fa9 0x2c43088710672 0x40d4846b00c2 0xc00389b5000a) (w 0x3a000c009001a 0xc4da8491080e 0x8ec041400b806e 0x190c05181490c62))) (q (q (w 0x3a40e388870152 0x11ac006861b136a 0x144403f800b0352 0x2421d80010006) (w 0x322006c005000e 0x21a44388025025e 0x2c0d4800d10c2 0x1444004800100fe)) (w 0x1421d801b0006 0x1c5558007136a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h63 h64 h80 h92 h116 h120 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1157 85),Z2050,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z305,Z4069,Z305,Z305⟩,(R u21 Z1449 21),Z2251,Z3323⟩,⟨⟨(R Z668 u69 69),Z4159,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2415,Z3652⟩,⟨Z941,(R Z1865 u116 116),Z2770,Z3881⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4011,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1216,(R u121 Z2100 121),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4087,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1514,(R u101 Z2304 101),Z3433⟩,⟨(R u80 Z755 80),Z1753,(R Z2482 u128 128),Z3712⟩,⟨Z988,(R u101 Z1894 101),(R u120 Z2842 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1248 57),Z2192,Z3166⟩,⟨⟨(R u12 Z521 12),Z4111,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1546,Z2356,Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R Z2592 u122 122),Z3780⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R u57 Z2921 57),Z3952⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4050,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1339 u74 74) u122 122),(R u12 Z2227 12),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z4133,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1585,Z2377,Z3579⟩,⟨Z906,Z1817,Z2651,Z3833⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),(R u121 Z2943 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),(R u120 Z2056 120),(R u57 Z3014 57)⟩,⟨⟨(R Z348 u69 69),Z4073,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1475 85),Z2257,Z3331⟩,⟨(R u80 Z700 80),(R u101 (R u65 Z1703 65) 101),(R Z2431 u127 127),Z3658⟩,⟨Z956,(R Z1869 u116 116),(R u120 Z2792 120),Z3888⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1221 120),Z2117,Z3105⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4092,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,Z1530,(R u101 Z2320 101),Z3439⟩,⟨(R u80 Z807 80),Z1757,Z2537,Z3721⟩,⟨Z995,(R u101 Z1901 101),(R u120 Z2889 120),Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1271 121),Z2196,Z3194⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,(R u63 Z1557 63),Z2362,Z3521⟩,⟨(R u85 (R u65 Z868 65) 85),Z1796,Z2616,Z3786⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),(R u57 Z2926 57),Z3958⟩⟩,⟨⟨⟨Z177,Z4054,Z177,Z177⟩,(R Z1362 u28 28),Z2231,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,(R Z1603 u127 127),Z2387,Z3614⟩,⟨Z922,Z1840,Z2661,Z3841⟩,⟨(R u85 Z1108 85),Z2020,(R u57 Z2948 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u57 Z2067 57),(R u121 Z3029 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4079,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u85 Z1487 85),Z2266,Z3341⟩,⟨(R Z722 u74 74),Z1726,Z2435,Z3668⟩,⟨Z969,(R u37 Z1875 37),Z2797,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1225,(R Z2164 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u10 Z476 10),Z4099,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1537,Z2330,Z3460⟩,⟨(R u80 Z817 80),Z1762,Z2565,Z3756⟩,⟨(R Z1015 u28 28),(R u37 Z1908 37),(R u120 (R Z2908 u116 116) 120),Z3944⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,Z1282,Z2219,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z551,Z4121,Z551,Z551⟩,(R u63 Z1563 63),Z2368,Z3563⟩,⟨Z894,Z1800,(R Z2641 u116 116),Z3792⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u121 Z2935 121),Z3963⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,(R Z1366 u28 28),(R u12 Z2236 12),(R u64 Z3280 64)⟩,⟨⟨(R Z643 u5 5),Z4145,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1627 u16 16) u28 28),(R u63 Z2392 63),Z3620⟩,⟨Z926,Z1845,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z1128,(R Z2034 u56 56),(R u57 Z2952 57),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z1199,(R u57 Z2080 57),(R Z3050 u127 127)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1496,(R Z2275 u76 76),Z3388⟩,⟨Z750,Z1749,(R u80 Z2465 80),Z3694⟩,⟨Z980,(R u101 Z1889 101),(R u63 Z2824 63),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1229,(R (R Z2169 u74 74) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z516 12),Z4105,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1542,Z2341,Z3495⟩,⟨(R u80 (R Z824 u76 76) 80),Z1773,Z2586,Z3763⟩,⟨(R Z1038 u116 116),Z1931,(R u57 Z2914 57),Z3948⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4044,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1319,Z2223,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z557,Z4126,Z557,Z557⟩,(R u63 Z1572 63),Z2372,Z3572⟩,⟨Z899,Z1811,(R Z2645 u116 116),Z3821⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2939 121),Z3967⟩⟩,⟨⟨⟨Z262,Z4065,Z262,Z262⟩,(R Z1390 u92 92),(R u12 Z2241 12),Z3318⟩,⟨⟨Z656,Z4152,Z656,Z656⟩,(R (R Z1654 u92 92) u128 128),(R u63 Z2401 63),Z3641⟩,⟨Z932,Z1855,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨(R u21 Z1133 21),(R u120 Z2045 120),(R u63 (R u57 Z3000 57) 63),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1159 85),(R u120 Z2051 120),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z323 u5 5),Z4070,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1452 21),Z2252,Z3325⟩,⟨⟨(R Z669 u69 69),Z4165,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2417,Z3653⟩,⟨Z944,Z1866,(R Z2777 u56 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4088,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1518,(R u101 Z2307 101),Z3434⟩,⟨Z776,Z1754,Z2488,Z3713⟩,⟨Z989,(R u101 Z1895 101),Z2851,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1251 57),Z2193,(R u64 Z3172 64)⟩,⟨⟨(R u12 Z522 12),Z4112,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1547,Z2358,Z3514⟩,⟨(R u21 (R u1 Z847 1) 21),Z1787,(R (R Z2593 u116 116) u122 122),Z3782⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u57 Z2922 57),Z3953⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2228,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u12 Z574 12),Z4134,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1587,Z2379,Z3591⟩,⟨Z908,Z1818,Z2655,Z3835⟩,⟨(R u85 Z1104 85),Z2009,(R u121 Z2944 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),(R u120 Z2057 120),(R u57 Z3015 57)⟩,⟨⟨(R u80 Z396 80),Z4074,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u85 Z1478 85),Z2260,Z3335⟩,⟨(R u80 Z701 80),(R u101 (R u65 Z1704 65) 101),(R Z2432 u127 127),Z3660⟩,⟨Z959,(R Z1870 u116 116),(R u120 Z2793 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,Z2138,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4093,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,Z1532,(R u101 Z2322 101),Z3445⟩,⟨(R u80 Z811 80),Z1758,Z2541,Z3722⟩,⟨(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),(R u120 Z2901 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1274 121),Z2214,Z3204⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,Z1559,Z2365,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),Z1797,Z2618,Z3787⟩,⟨(R u85 Z1065 85),Z1958,(R u57 Z2927 57),Z3959⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,(R Z1363 u28 28),(R u12 Z2232 12),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z621,Z4139,Z621,Z621⟩,(R Z1605 u127 127),(R u63 Z2388 63),Z3615⟩,⟨Z923,Z1842,Z2662,Z3854⟩,⟨(R u85 Z1109 85),Z2024,(R u57 Z2949 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4080,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u85 Z1488 85),(R Z2271 u76 76),Z3347⟩,⟨Z724,Z1728,(R u64 Z2443 64),Z3670⟩,⟨Z970,(R u37 Z1878 37),Z2804,Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1226 120),(R (R Z2166 u74 74) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u10 Z484 10),Z4100,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1538,Z2333,Z3465⟩,⟨(R u80 Z818 80),Z1763,Z2566,Z3758⟩,⟨Z1016,(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128),Z3945⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4041,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1288,Z2220,(R Z3209 u122 122)⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,(R u63 Z1566 63),Z2369,Z3564⟩,⟨Z896,Z1801,(R Z2642 u116 116),Z3810⟩,⟨(R u85 Z1073 85),(R u37 Z1971 37),(R u121 Z2936 121),Z3964⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4060,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1367,Z2237,(R u64 Z3283 64)⟩,⟨⟨(R Z644 u5 5),Z4146,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u80 Z1635 80),(R u63 Z2394 63),Z3632⟩,⟨Z927,Z1848,(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨Z1129,(R Z2035 u56 56),(R u57 Z2954 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4006,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1206 u56 56),(R u57 Z2083 57),Z3052⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,Z2276,Z3390⟩,⟨(R u80 Z751 80),Z1750,(R u80 Z2468 80),Z3696⟩,⟨Z982,(R u101 Z1890 101),(R Z2829 u56 56),Z3906⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2170,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z518 12),Z4106,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1543,Z2342,Z3505⟩,⟨(R u80 (R Z825 u76 76) 80),Z1774,(R (R Z2588 u116 116) u122 122),Z3764⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1932 101),(R u57 Z2916 57),Z3949⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4045,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1336 u92 92) u122 122),Z2224,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1580,Z2373,Z3574⟩,⟨Z901,Z1813,Z2646,Z3823⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z2940 121),Z3968⟩⟩,⟨⟨⟨Z286,Z4066,Z286,Z286⟩,(R Z1391 u92 92),(R u12 Z2242 12),Z3319⟩,⟨⟨Z657,Z4156,Z657,Z657⟩,Z1659,Z2409,Z3644⟩,⟨Z933,Z1857,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨(R u21 Z1144 21),(R u120 Z2047 120),(R u57 Z3001 57),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u120 Z2053 120),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z333,Z4071,Z333,Z333⟩,(R u21 Z1461 21),Z2254,Z3327⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),Z2421,Z3654⟩,⟨Z945,(R Z1867 u116 116),(R u120 Z2790 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1218 120),(R u121 Z2106 121),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4089,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,Z1524,(R u101 Z2310 101),Z3436⟩,⟨(R u80 Z805 80),Z1755,(R u57 Z2490 57),Z3716⟩,⟨Z990,(R u101 Z1896 101),(R Z2858 u127 127),Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),Z2194,Z3192⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,Z1551,Z2359,Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),Z1788,Z2594,Z3783⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R u57 Z2924 57),Z3954⟩⟩,⟨⟨⟨Z173,Z4052,Z173,Z173⟩,Z1341,Z2229,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4135,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,Z1591,Z2382,Z3599⟩,⟨Z920,Z1822,Z2656,Z3839⟩,⟨(R u85 Z1106 85),Z2011,(R (R u121 Z2945 121) u122 122),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2059,(R u121 Z3027 121)⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,(R u85 Z1481 85),Z2261,Z3337⟩,⟨Z707,Z1712,(R Z2433 u127 127),Z3661⟩,⟨Z967,(R u37 Z1873 37),(R u120 Z2794 120),Z3899⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4019,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u120 Z1223 120),Z2144,(R u57 Z3111 57)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4097,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,Z1533,Z2325,Z3446⟩,⟨(R u80 Z812 80),Z1760,Z2562,Z3724⟩,⟨(R Z1013 u28 28),Z1905,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1277 121),Z2217,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,(R u63 Z1560 63),Z2366,Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),Z1798,Z2620,Z3789⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),(R u57 Z2928 57),Z3961⟩⟩,⟨⟨⟨Z180,Z4056,Z180,Z180⟩,(R Z1364 u28 28),(R u12 Z2233 12),(R u64 Z3276 64)⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,Z1606,Z2389,Z3618⟩,⟨Z924,Z1843,Z2663,Z3858⟩,⟨(R u85 Z1111 85),Z2026,(R u57 Z2950 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,(R u57 Z2074 57),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1490 85),(R Z2272 u76 76),Z3351⟩,⟨(R Z747 u16 16),Z1729,(R u64 Z2449 64),Z3672⟩,⟨Z971,(R u37 Z1879 37),Z2806,Z3903⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4023,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u120 Z1227 120),(R (R Z2167 u74 74) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1539,Z2339,Z3467⟩,⟨(R u80 Z819 80),Z1765,Z2567,Z3759⟩,⟨Z1027,(R u37 Z1911 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3946⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4042,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u10 Z1296 10),Z2221,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z555,Z4124,Z555,Z555⟩,Z1570,Z2370,Z3568⟩,⟨Z897,Z1808,(R Z2643 u116 116),Z3817⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u121 Z2937 121),Z3965⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4062,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1388 u92 92),(R u12 Z2238 12),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z645,Z4149,Z645,Z645⟩,(R u80 Z1640 80),Z2395,Z3635⟩,⟨Z929,Z1851,(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨(R u21 Z1130 21),Z2042,(R u57 Z2955 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1213,(R u121 Z2093 121),(R Z3076 u28 28)⟩,⟨⟨(R Z455 u74 74),Z4085,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1503,(R u37 Z2278 37),Z3417⟩,⟨(R u80 Z752 80),Z1751,(R u80 Z2474 80),Z3707⟩,⟨Z983,(R u101 Z1891 101),(R u120 Z2838 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),Z2181,(R Z3155 u127 127)⟩,⟨⟨(R u12 Z519 12),Z4107,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1544,Z2344,Z3508⟩,⟨Z830,Z1775,(R (R Z2589 u116 116) u122 122),Z3775⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1933 101),(R u57 Z2917 57),Z3950⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4047,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2225,(R u63 Z3231 63)⟩,⟨⟨(R Z559 u76 76),Z4130,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1582,Z2374,Z3577⟩,⟨Z903,Z1814,Z2649,Z3824⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),(R u121 Z2941 121),Z3969⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4067,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1392 u92 92),(R u12 Z2243 12),Z3321⟩,⟨⟨Z660,Z4157,Z660,Z660⟩,(R u37 (R u1 Z1666 1) 37),Z2412,Z3645⟩,⟨Z934,Z1859,(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R u21 Z1145 21),Z2048,(R u57 Z3002 57),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),(R u120 Z2054 120),(R u57 Z3013 57)⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,Z1470,Z2255,Z3328⟩,⟨(R Z695 u16 16),(R u101 (R u65 Z1698 65) 101),Z2426,Z3656⟩,⟨Z946,(R Z1868 u116 116),(R u120 Z2791 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R u121 Z2109 121),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4090,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,Z1527,(R u101 Z2311 101),Z3437⟩,⟨(R u80 Z806 80),Z1756,(R u121 Z2516 121),Z3718⟩,⟨Z992,(R u101 Z1898 101),(R u120 Z2888 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1268 121),Z2195,Z3193⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,Z1553,Z2361,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,Z2615,Z3784⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),(R u57 Z2925 57),Z3955⟩⟩,⟨⟨⟨Z174,Z4053,Z174,Z174⟩,Z1358,(R u12 Z2230 12),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,Z1596,(R u63 Z2385 63),Z3613⟩,⟨Z921,Z1839,Z2657,Z3840⟩,⟨(R u85 Z1107 85),Z2016,(R u57 Z2947 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,Z2064,(R u121 Z3028 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4077,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u85 Z1482 85),Z2263,Z3339⟩,⟨(R u80 Z712 80),Z1724,(R Z2434 u127 127),Z3665⟩,⟨Z968,(R u37 Z1874 37),(R u120 Z2795 120),Z3900⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R u120 Z1224 120),Z2154,(R u57 Z3112 57)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4098,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,Z1536,Z2329,Z3458⟩,⟨(R u80 Z813 80),Z1761,Z2563,Z3735⟩,⟨(R Z1014 u28 28),(R u37 Z1906 37),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),Z2218,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,(R u63 Z1562 63),Z2367,Z3545⟩,⟨Z883,Z1799,Z2639,Z3791⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u57 Z2929 57),Z3962⟩⟩,⟨⟨⟨Z183,Z4057,Z183,Z183⟩,(R Z1365 u28 28),Z2234,(R u64 Z3277 64)⟩,⟨⟨(R Z639 u5 5),Z4143,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u64 Z1615 64),(R u63 Z2390 63),Z3619⟩,⟨Z925,Z1844,Z2667,Z3859⟩,⟨(R u85 Z1112 85),Z2029,(R u57 Z2951 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,(R u57 Z2076 57),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z447 65),Z4082,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1493 85),(R Z2274 u76 76),Z3384⟩,⟨(R Z749 u16 16),Z1734,(R Z2457 u16 16),Z3689⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R u63 Z2823 63),Z3904⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u120 Z1228 120),(R (R Z2168 u74 74) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z515 12),Z4104,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1541,Z2340,Z3488⟩,⟨(R u80 Z823 80),Z1770,Z2577,Z3760⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1913 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3947⟩⟩,⟨⟨⟨Z153,Z4043,Z153,Z153⟩,(R Z1310 u28 28),Z2222,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z556,Z4125,Z556,Z556⟩,(R u63 Z1571 63),Z2371,Z3570⟩,⟨Z898,Z1809,(R Z2644 u116 116),Z3820⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z2938 121),Z3966⟩⟩,⟨⟨⟨Z247,Z4063,Z247,Z247⟩,(R Z1389 u92 92),(R u12 Z2239 12),Z3317⟩,⟨⟨Z648,Z4151,Z648,Z648⟩,(R u80 Z1646 80),(R u63 Z2399 63),Z3639⟩,⟨Z930,Z1853,(R u101 (R u85 Z2736 85) 101),Z3864⟩,⟨(R u21 Z1131 21),(R u120 Z2043 120),Z2999,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4008,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u120 Z1215 120),(R u121 Z2096 121),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4086,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,Z1507,Z2299,Z3432⟩,⟨(R u80 Z753 80),Z1752,(R u80 Z2476 80),Z3708⟩,⟨Z985,(R u101 Z1892 101),(R u120 Z2839 120),Z3908⟩⟩,⟨⟨⟨Z113,Z4029,Z113,Z113⟩,(R u57 Z1245 57),Z2191,Z3158⟩,⟨⟨(R u12 Z520 12),Z4109,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1545,Z2349,Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R (R Z2591 u116 116) u122 122),Z3776⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1934 101),(R u57 Z2918 57),Z3951⟩⟩,⟨⟨⟨Z160,Z4048,Z160,Z160⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2226,(R u63 Z3237 63)⟩,⟨⟨(R Z560 u76 76),Z4131,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1584,Z2375,Z3578⟩,⟨Z904,Z1815,Z2650,Z3830⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),(R u121 Z2942 121),Z3970⟩⟩,⟨⟨⟨Z300,Z4068,Z300,Z300⟩,Z1393,Z2250,Z3322⟩,⟨⟨(R Z665 u69 69),Z4158,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2413,Z3651⟩,⟨Z936,Z1862,Z2753,Z3880⟩,⟨(R u85 Z1156 85),(R u120 Z2049 120),(R u57 Z3003 57),Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
