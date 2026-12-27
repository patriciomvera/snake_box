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
private def s2676202 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11363716799950764785700) (lf 123709958095056) (lf 125354795368476)) (node (lf 113809185431687) (lf 106115691405495) (lf 974931) (lf 123157516910646)) (node (lf 14832345237) (lf 1794253) (lf 991297) (lf 138553901154406)) (node (lf 1333091880732508168) (lf 135804653068439) (lf 3408193) (lf 1333091880732508168))) (node (node (lf 4630683653) (lf 105015642742935) (lf 13208400238163494748198) (lf 12080930868)) (node (lf 1220629) (lf 680003) (lf 8389566565) (lf 14227767363)) (node (lf 15101075601) (lf 1695823) (lf 3514795) (lf 15101075601)) (node (lf 90673421238059478307602444) (lf 991329) (lf 3391835) (lf 90673421238059478307602444))) (node (node (lf 79187223900077411688054791) (lf 16845856923) (lf 16711753897) (lf 15301640227)) (node (lf 954862087519248530) (lf 125908377215173) (lf 16577781943) (lf 117661166649416)) (node (lf 55528894308389) (lf 15101206735) (lf 3490077) (lf 55528894308389)) (node (lf 16040583343) (lf 123709890978005) (lf 3211631) (lf 16040583343))) (node (node (lf 110510650499205) (lf 139101174472885) (lf 15906480301) (lf 123156577386536)) (node (lf 819742003734659206) (lf 113812943986823) (lf 8389500989) (lf 123159664394326)) (node (lf 56628003282983) (lf 14698586323) (lf 3391789) (lf 56628003282983)) (node (lf 12953460909) (lf 6376087583) (lf 10939924496) (lf 12953460909)))) (node (node (node (lf 1597573) (lf 103366241173668) (lf 59930162274341) (lf 100066161770526)) (node (lf 10035389090457605750792) (lf 864796144299262110) (lf 811059) (lf 12885450816)) (node (lf 17044242358287) (lf 1053962173398220994) (lf 8120967233) (lf 16913358972)) (node (lf 10994736881380318609442) (lf 1108003719927611542) (lf 3293509) (lf 10994736881380318609442))) (node (node (lf 10000343173) (lf 1107986125593821334) (lf 2040039) (lf 12886237248)) (node (lf 5704491029) (lf 1728707) (lf 7852433461) (lf 15033172035)) (node (lf 303139) (lf 14966989007) (lf 3326221) (lf 303139)) (node (lf 15906349229) (lf 16846135515) (lf 3391845) (lf 15906349229))) (node (node (lf 11208417415) (lf 68723570860085) (lf 1941739) (lf 1335403)) (node (lf 3691175955) (lf 125908377182341) (lf 2056315) (lf 13422649416)) (node (lf 88255274414894044026257412) (lf 114912724066449) (lf 3178789) (lf 88255274414894044026257412)) (node (lf 35737416622121) (lf 139103322218709) (lf 3252619) (lf 35737416622121))) (node (node (lf 15944059559941) (lf 139100905971869) (lf 9298226494919463764140) (lf 13087703092)) (node (lf 17044376608787) (lf 118211393151111) (lf 139104127525053) (lf 15772336214)) (node (lf 88859811120685952352403462) (lf 1744981) (lf 3424565) (lf 88859811120685952352403462)) (node (lf 3691421747) (lf 123710025195679) (lf 117657408552976) (lf 3691421747)))) (node (node (node (lf 1335443) (lf 1499191) (lf 13134604253569890156580) (lf 116558836432926)) (node (lf 1812127763) (lf 106115691421873) (lf 2023603) (lf 117660629778496)) (node (lf 10671546511) (lf 14027432133) (lf 3227907) (lf 10671546511)) (node (lf 1532067) (lf 794711) (lf 3162443) (lf 1532067))) (node (node (lf 11074183301) (lf 4228358203) (lf 2040037) (lf 13422362659)) (node (lf 117108525670547) (lf 55531042054213) (lf 974935) (lf 15436636262)) (node (lf 1351843) (lf 16040845519) (lf 3375385) (lf 1351843)) (node (lf 4228259887) (lf 14967070875) (lf 3359079) (lf 4228259887))) (node (node (lf 1140924421) (lf 68723570810925) (lf 1941613) (lf 16912449571)) (node (lf 3691175943) (lf 8412670172895966150788) (lf 1007675) (lf 117661971955796)) (node (lf 125906229502117) (lf 123709085524113) (lf 3457321) (lf 125906229502117)) (node (lf 35737416572945) (lf 139103053717709) (lf 3391869) (lf 35737416572945))) (node (node (lf 95117487743109) (lf 4362592311) (lf 13503516619794991923246) (lf 123157382692916)) (node (lf 981871590655615122) (lf 4899528773) (lf 139104060407996) (lf 126458870415456)) (node (lf 100617059360903) (lf 117112082825364) (lf 3359031) (lf 100617059360903)) (node (lf 3691405331) (lf 122610245099679) (lf 10940022812) (lf 3691405331)))) (node (node (node (lf 1409359877) (lf 11437512780695877238806) (lf 1062975421309026468) (lf 138549069316126)) (node (lf 12013707411) (lf 106115624304816) (lf 1728691) (lf 136352327729216)) (node (lf 15100797073) (lf 15906480325) (lf 3350935) (lf 15100797073)) (node (lf 7315267629) (lf 794709) (lf 3342667) (lf 7315267629))) (node (node (lf 4764852231) (lf 12819341499) (lf 15369576617) (lf 14362001443)) (node (lf 117110136348821) (lf 97926090784102505085681668) (lf 7986667575) (lf 16644595832)) (node (lf 1351717) (lf 44535388905489) (lf 3490073) (lf 1351717)) (node (lf 12819243183) (lf 1810525) (lf 3539303) (lf 12819243183))) (node (node (lf 4899086345) (lf 139101174472891) (lf 13429788191944845393964) (lf 13087604776)) (node (lf 118209782145171) (lf 56629748359175) (lf 1135045110511911098) (lf 14227955796)) (node (lf 8412526037914533249156) (lf 5704933395) (lf 3195179) (lf 8412526037914533249156)) (node (lf 12953460911) (lf 9298154428528259072156) (lf 3359103) (lf 12953460911))) (node (node (lf 25840603766799) (lf 34638307647519) (lf 1076488969238724782) (lf 13087719478)) (node (lf 51131384569883) (lf 936859236700815496) (lf 1024121) (lf 138553498501216)) (node (lf 1384489) (lf 5839052823) (lf 3522871) (lf 1384489)) (node (lf 12550856883) (lf 1843297) (lf 109961632350236) (lf 12550856883))))) (node (node (node (node (lf 1106053) (lf 11363716799950764785684) (lf 6913040483) (lf 136349911810076)) (node (lf 113811198697607) (lf 106115691372719) (lf 974899) (lf 12214689846)) (node (lf 12684861581) (lf 1695939) (lf 794689) (lf 16643981419)) (node (lf 1333091880732491784) (lf 1108007568553951430) (lf 3440961) (lf 1333091880732491784))) (node (node (lf 4630814725) (lf 855784546461073558) (lf 15504007367) (lf 12214255651)) (node (lf 1946329107) (lf 811075) (lf 8389566517) (lf 14228676692)) (node (lf 105563720745104) (lf 7449731143) (lf 3547567) (lf 105563720745104)) (node (lf 12685025453) (lf 991305) (lf 3318163) (lf 12685025453))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 1117019166727536808) (lf 15435874339)) (node (lf 954862087519248516) (lf 117111478853765) (lf 16577650871) (lf 123158724870216)) (node (lf 55528088969221) (lf 14027448465) (lf 3359007) (lf 55528088969221)) (node (lf 16040452239) (lf 139103322218715) (lf 3482023) (lf 16040452239))) (node (node (lf 110512261111941) (lf 139101174472877) (lf 139104127590605) (lf 136350717116456)) (node (lf 963857191810515078) (lf 127008023060679) (lf 114852565098911132447113276) (lf 125358687682646)) (node (lf 56628540153895) (lf 14295916691) (lf 3178801) (lf 56628540153895)) (node (lf 12953460905) (lf 6376054815) (lf 13087408144) (lf 12953460905)))) (node (node (node (lf 1204359) (lf 103366241173652) (lf 13134604257418382426180) (lf 10603749406)) (node (lf 7674638247921714299016) (lf 860289795624386718) (lf 111830139851395718072385586) (lf 13087801408)) (node (lf 34636696870927) (lf 1679437) (lf 3162371) (lf 138555109113976)) (node (lf 1433773) (lf 1108007568553853078) (lf 3211591) (lf 1433773))) (node (node (lf 11074084997) (lf 1107989974220062870) (lf 1892553) (lf 1597475)) (node (lf 3556941829) (lf 1859779) (lf 2023543) (lf 15033983072)) (node (lf 319523) (lf 14966972615) (lf 3326223) (lf 319523)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 3424613) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 68723570860061) (lf 1958123) (lf 1925283)) (node (lf 2080563207) (lf 8412670172896167502018) (lf 1024123) (lf 15772221512)) (node (lf 99517413531813) (lf 15101206733) (lf 3211559) (lf 99517413531813)) (node (lf 26941189333009) (lf 123709890928797) (lf 3449251) (lf 26941189333009))) (node (node (lf 24740957921293) (lf 7084401006900703232156) (lf 1957999) (lf 109963242962996)) (node (lf 32437673631771) (lf 127008023044231) (lf 139105000063196) (lf 136353804124246)) (node (lf 100617059377319) (lf 121510330671253) (lf 3473717) (lf 100617059377319)) (node (lf 3959857203) (lf 123710025162959) (lf 136349106503696) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 11437260579116744491030) (lf 13134604257418382180388) (lf 117658348077086)) (node (lf 82814444134824463330082835) (lf 12953575613) (lf 2056419) (lf 123158187999296)) (node (lf 12953313437) (lf 14832771277) (lf 3252619) (lf 12953313437)) (node (lf 1053944579064430754) (lf 8120885321) (lf 3195211) (lf 1053944579064430754))) (node (node (lf 13221666949) (lf 4094124083) (lf 1876169) (lf 13423108168)) (node (lf 117110136283283) (lf 55530236715013) (lf 974903) (lf 1925187)) (node (lf 1368227) (lf 8781650092566125265038) (lf 3408153) (lf 1368227)) (node (lf 7449485359) (lf 14698569883) (lf 3408231) (lf 7449485359))) (node (node (lf 40133315338245) (lf 68723570810909) (lf 68726792429645) (lf 16912769148)) (node (lf 5838921751) (lf 1630279) (lf 8255135803) (lf 123159530176596)) (node (lf 125906229436549) (lf 14027399313) (lf 3506473) (lf 125906229436549)) (node (lf 11215908654132681342992) (lf 139103053717661) (lf 3416479) (lf 11215908654132681342992))) (node (node (lf 918820095555379332) (lf 4362592287) (lf 16040911055) (lf 136351522422836)) (node (lf 981886983952629915) (lf 40136939708425) (lf 909407) (lf 15033262176)) (node (lf 127005875364007) (lf 990909030104334484) (lf 3408183) (lf 127005875364007)) (node (lf 12282405043) (lf 122609976598687) (lf 98966515908636) (lf 12282405043)))) (node (node (node (lf 4630585349) (lf 11437512784544503480342) (lf 1892455) (lf 11274616867)) (node (lf 14161191059) (lf 1597507) (lf 1126035161941164210) (lf 138551351017536)) (node (lf 15101075615) (lf 13758931085) (lf 3391749) (lf 15101075615)) (node (lf 4094009381) (lf 696393) (lf 3391821) (lf 4094009381))) (node (node (lf 2617434119) (lf 12685107379) (lf 2040009) (lf 14362632278)) (node (lf 117110136283269) (lf 117111747322053) (lf 16712130775) (lf 16912449603)) (node (lf 29140078370853) (lf 123709085573321) (lf 3522841) (lf 29140078370853)) (node (lf 16040468655) (lf 68725718605853) (lf 3178861) (lf 16040468655))) (node (node (lf 4899282953) (lf 139100906021045) (lf 16980484325) (lf 109962437656616)) (node (lf 118208171532423) (lf 56630687948871) (lf 2072701) (lf 15772319828)) (node (lf 8412526040113556504708) (lf 6107619411) (lf 3244331) (lf 8412526040113556504708)) (node (lf 11879702673) (lf 1826911) (lf 3383707) (lf 11879702673))) (node (node (lf 43432789811215) (lf 4228309039) (lf 1941713) (lf 109963377180726)) (node (lf 10478164998020038606868) (lf 12175328519692063703106) (lf 1024097) (lf 136354743648356)) (node (lf 26940786647049) (lf 103367511432038389123694614) (lf 3391803) (lf 26940786647049)) (node (lf 12282388627) (lf 794717) (lf 116558702215196) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 11363716796102272647188) (lf 8634112179769926238370) (lf 10603487262)) (node (lf 783713206245908614) (lf 106115691372703) (lf 1007667) (lf 136351656640566)) (node (lf 14832345229) (lf 1794255) (lf 8389599329) (lf 16644923512)) (node (lf 11879653541) (lf 999917328870719638) (lf 3178821) (lf 11879653541))) (node (node (lf 78582687194285503361908741) (lf 1107989974220161190) (lf 16040911047) (lf 12215148598)) (node (lf 1946329093) (lf 1614019) (lf 7852564565) (lf 14362001475)) (node (lf 123155906789520) (lf 100949364644900102929432590) (lf 3383707) (lf 123155906789520)) (node (lf 12684992677) (lf 104576584825608357357961242) (lf 3514795) (lf 12684992677))) (node (node (lf 13355786375) (lf 1548349) (lf 893035) (lf 15436374118)) (node (lf 1237015) (lf 125908377247941) (lf 2039929) (lf 125357748158536)) (node (lf 55528894341157) (lf 123709085556937) (lf 3440927) (lf 55528894341157)) (node (lf 8781505959783715618958) (lf 139103053766869) (lf 3359091) (lf 8781505959783715618958))) (node (node (lf 756683911430455428) (lf 139101174472861) (lf 139104127590573) (lf 138549740404776)) (node (lf 188425) (lf 118210990497927) (lf 139105067180253) (lf 126458199326806)) (node (lf 56627600613383) (lf 14698602707) (lf 3375413) (lf 56627600613383)) (node (lf 11879653521) (lf 6375989279) (lf 109960827043856) (lf 11879653521)))) (node (node (node (lf 1335431) (lf 99517749035156) (lf 13134604257418382426148) (lf 13087522846)) (node (lf 1543675923) (lf 1581121) (lf 2056439) (lf 109964048269376)) (node (lf 10551960982613777399830) (lf 7315497029) (lf 3187075) (lf 10551960982613777399830)) (node (lf 1532077) (lf 8120885333) (lf 3342663) (lf 1532077))) (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 1892521) (lf 1335363)) (node (lf 5704687637) (lf 1613893) (lf 8121147447) (lf 15301640259)) (node (lf 417827) (lf 16040714439) (lf 3457297) (lf 417827)) (node (lf 1433647) (lf 14967070931) (lf 3457381) (lf 1433647))) (node (node (lf 13356032135) (lf 35738221977629) (lf 1925347) (lf 16643981347)) (node (lf 3691241495) (lf 8412634141899923931268) (lf 8389615707) (lf 136352864600136)) (node (lf 95119098552453) (lf 14027432081) (lf 3375401) (lf 95119098552453)) (node (lf 35737416605737) (lf 139103322218701) (lf 3187075) (lf 35737416605737))) (node (node (lf 42333143965709) (lf 9298010295745849426076) (lf 7449927759) (lf 116560312827956)) (node (lf 50029859676187) (lf 8486430125394151096454) (lf 139105000063164) (lf 138552827412566)) (node (lf 100616656707719) (lf 120960574963908) (lf 3506485) (lf 100616656707719)) (node (lf 3557187603) (lf 123710025162911) (lf 138548129792016) (lf 3557187603)))) (node (node (node (lf 873787397950718084) (lf 11437512784544503578662) (lf 15906676933) (lf 125354929586206)) (node (lf 10134659219) (lf 12953575601) (lf 2056403) (lf 125357211287616)) (node (lf 15100797085) (lf 15906513101) (lf 3293443) (lf 15100797085)) (node (lf 3288703013) (lf 712777) (lf 3244363) (lf 3288703013))) (node (node (lf 13221798021) (lf 3959840795) (lf 1876137) (lf 14227767331)) (node (lf 99516339626117) (lf 55531042086981) (lf 7986798679) (lf 1597547)) (node (lf 1466531) (lf 1712209) (lf 3424537) (lf 1466531)) (node (lf 7449600047) (lf 16846119067) (lf 3424615) (lf 7449600047))) (node (node (lf 2751537157) (lf 68723570745373) (lf 68726792429613) (lf 105564391079976)) (node (lf 47832447049751) (lf 43435608825863) (lf 16980599003) (lf 125358553464916)) (node (lf 6641602578041397330052) (lf 1728595) (lf 3522857) (lf 6641602578041397330052)) (node (lf 106114751783081) (lf 139103053652125) (lf 3441021) (lf 106114751783081))) (node (node (lf 918828892453707908) (lf 4228341815) (lf 16040911023) (lf 138550545711156)) (node (lf 981886983818403986) (lf 12101424440460528091144) (lf 909375) (lf 15772418144)) (node (lf 127005875298439) (lf 120960574849172) (lf 3473719) (lf 127005875298439)) (node (lf 12550840499) (lf 1008928926708908190) (lf 10469531676) (lf 12550840499)))) (node (node (node (lf 4630618117) (lf 93696104730988573316399126) (lf 13208400242012121219142) (lf 11275624488)) (node (lf 12013756563) (lf 565315) (lf 8121131109) (lf 13422362691)) (node (lf 15100780689) (lf 15906611405) (lf 3416479) (lf 15100780689)) (node (lf 7315365933) (lf 991317) (lf 3539279) (lf 7315365933))) (node (node (lf 4764917767) (lf 12685107355) (lf 2039977) (lf 15033172003)) (node (lf 810733704834072708) (lf 125907840344261) (lf 16712130743) (lf 16913031292)) (node (lf 55528357437477) (lf 14027448521) (lf 3391773) (lf 55528357437477)) (node (lf 12819226791) (lf 68725718556701) (lf 3309933) (lf 12819226791))) (node (node (lf 110510650499207) (lf 106115557138605) (lf 16980484301) (lf 116559507521576)) (node (lf 118209782210711) (lf 98530627489893313900199942) (lf 8389615725) (lf 136353669906516)) (node (lf 1368103) (lf 6107586579) (lf 3309867) (lf 1368103)) (node (lf 106114751766697) (lf 6510338079) (lf 3441023) (lf 106114751766697))) (node (node (lf 9961593105863934074886) (lf 4228309023) (lf 130857723101360) (lf 116560447045686)) (node (lf 10478164998020038557708) (lf 1695949) (lf 1024065) (lf 138553766936676)) (node (lf 1333091880732508196) (lf 122609976631447) (lf 3350935) (lf 1333091880732508196)) (node (lf 1482805) (lf 15101321437) (lf 117658213859356) (lf 1482805))))) (node (node (node (node (lf 1335429) (lf 11363716799950764670996) (lf 1876069) (lf 10940039198)) (node (lf 44533509398541) (lf 105015911309471) (lf 811091) (lf 138550679928886)) (node (lf 1302559) (lf 1794243) (lf 8389402689) (lf 16912449643)) (node (lf 792726454291169416) (lf 1108007568553951382) (lf 3227973) (lf 792726454291169416))) (node (node (lf 9463472261) (lf 1107989974220161174) (lf 1892581) (lf 12885426211)) (node (lf 3557007381) (lf 1630403) (lf 7852564533) (lf 14362894422)) (node (lf 1335331) (lf 14027448519) (lf 3490055) (lf 1335331)) (node (lf 15906218149) (lf 14967087323) (lf 3375461) (lf 15906218149))) (node (node (lf 10134610055) (lf 35738222026781) (lf 909419) (lf 1925155)) (node (lf 2080563219) (lf 117111747289221) (lf 2040054) (lf 126457259802696)) (node (lf 55528894275589) (lf 14027432137) (lf 3490079) (lf 55528894275589)) (node (lf 1450033) (lf 123709890928845) (lf 3539315) (lf 1450033))) (node (node (lf 900799099506311300) (lf 139100905971885) (lf 139104127393965) (lf 12080144436)) (node (lf 153933104447496) (lf 127008023109831) (lf 139105067049149) (lf 14362173526)) (node (lf 56628540203047) (lf 14430134419) (lf 3391797) (lf 56628540203047)) (node (lf 1466419) (lf 123710025195735) (lf 116557896908816) (lf 1466419)))) (node (node (node (lf 1597575) (lf 846776247694688404) (lf 13134568224772871192612) (lf 109961766567966)) (node (lf 1812111379) (lf 1441187619047702576) (lf 2023635) (lf 116561118134336)) (node (lf 10551960982613777367054) (lf 100344827939109294114897932) (lf 3195139) (lf 10551960982613777367054)) (node (lf 1532079) (lf 712789) (lf 3457353) (lf 1532079))) (node (node (lf 13221601413) (lf 1531963) (lf 16711999689) (lf 1597603)) (node (lf 29139004465157) (lf 55530505183301) (lf 974951) (lf 15435874371)) (node (lf 811043) (lf 13893165199) (lf 3490067) (lf 811043)) (node (lf 3288719399) (lf 16846151899) (lf 3539301) (lf 3288719399))) (node (node (lf 2751537159) (lf 35738221912093) (lf 2056427) (lf 16644333688)) (node (lf 5838725143) (lf 8412670170696942895236) (lf 8389615675) (lf 138551887888456)) (node (lf 99517145063557) (lf 15101206729) (lf 3408169) (lf 99517145063557)) (node (lf 26941055115281) (lf 139103322218653) (lf 3219847) (lf 26941055115281))) (node (node (lf 9887797121270329483268) (lf 1564735) (lf 7449927727) (lf 117659824472116)) (node (lf 837756402579759250) (lf 1646665) (lf 139104999932092) (lf 125359358771296)) (node (lf 127005875314855) (lf 120960574963860) (lf 3522869) (lf 127005875314855)) (node (lf 3959873587) (lf 123710025097375) (lf 10469269532) (lf 3959873587)))) (node (node (node (lf 1089541) (lf 11437512784544503578646) (lf 15906676901) (lf 136350046027806)) (node (lf 10403094675) (lf 12953559217) (lf 2056371) (lf 126456722931776)) (node (lf 12953313425) (lf 14832738501) (lf 3326211) (lf 12953313425)) (node (lf 4094042157) (lf 991319) (lf 3293515) (lf 4094042157))) (node (node (lf 4764803079) (lf 94905178124558541550665754) (lf 16711983273) (lf 14228414548)) (node (lf 117108525670533) (lf 55531042021381) (lf 7986798647) (lf 16643981379)) (node (lf 1859747) (lf 44535523123217) (lf 3473689) (lf 1859747)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 3457383) (lf 11879702695))) (node (node (lf 2751602697) (lf 106115557187765) (lf 13429720636300764741676) (lf 11274838056)) (node (lf 118208171532435) (lf 56630687899719) (lf 16980598971) (lf 126458065109076)) (node (lf 8412490009117514285188) (lf 6107603027) (lf 3162411) (lf 8412490009117514285188)) (node (lf 11879702697) (lf 8265136760400524181660) (lf 3539325) (lf 11879702697))) (node (node (lf 17043571204103) (lf 4228341791) (lf 16040714415) (lf 12214362166)) (node (lf 1286173) (lf 14027399365) (lf 14093861976347205419070) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3506487) (lf 8486285992611741450374)) (node (lf 12148170899) (lf 1004422578034032798) (lf 13087506460) (lf 12148170899)))) (node (node (node (lf 2483200005) (lf 105015642841239) (lf 13208400242012121219110) (lf 12080021539)) (node (lf 7748434236364146507923) (lf 581699) (lf 8121131061) (lf 13423370312)) (node (lf 15101075613) (lf 8707854109071898083468) (lf 3457285) (lf 15101075613)) (node (lf 7315234829) (lf 794697) (lf 3539287) (lf 7315234829))) (node (node (lf 4765048839) (lf 12550824091) (lf 1646761) (lf 15033720928)) (node (lf 954848892909928580) (lf 112713432342661) (lf 16577781975) (lf 116561655005256)) (node (lf 29139809902597) (lf 114912858284177) (lf 3440925) (lf 29139809902597)) (node (lf 16040452263) (lf 68725718491165) (lf 3342701) (lf 16040452263))) (node (node (lf 110512261111943) (lf 106115557138589) (lf 16980484269) (lf 117659019165736)) (node (lf 118209782145159) (lf 118211393167559) (lf 8389501021) (lf 138552693194836)) (node (lf 30239724216359) (lf 14430150867) (lf 3326251) (lf 30239724216359)) (node (lf 11879686313) (lf 52232909938719) (lf 3539327) (lf 11879686313))) (node (node (lf 96216999387271) (lf 4228243487) (lf 958515) (lf 117659958689846)) (node (lf 12684861589) (lf 1679555) (lf 991329) (lf 136354877866086)) (node (lf 1333088032240467976) (lf 122609976533143) (lf 3375425) (lf 1333088032240467976)) (node (lf 11363464594523139899412) (lf 15101305041) (lf 123155772080156) (lf 11363464594523139899412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e11184910455 0x16a2115c1f3044d 0x2b410145a98ba6 0x15c2386c1e90952) (w 0x174c2e8470f8bb6 0x1d4040808a8ba3 0xcc16640818612 0x13ac1b6836f08b6)) (q (w 0xdba388c36109aa 0x85a389c4eb092a 0x176238ac0d503d2 0x123c1c547178bb6) (w 0xfac16f8385870a 0x1c6616183708717 0x1c7624a871b8176 0x13aa38fc0a70405))) (q (q (w 0x100c20e4721891a 0x14f62e9853c8e47 0x1bdc30b811b0d31 0x14942ec84f68e4b) (w 0x1c9e2e985808bb3 0x122a2c9c5cf0b25 0x15a22e2c5250b8a 0x1c3c2b245698b96)) (q (w 0xa3c39385668e53 0x130c113472783fe 0x1cb617183888e57 0xe1215dc2bb06d9) (w 0x1c3c2bf472f85ca 0x160c2b482068e63 0x15a6393828f08fe 0x64a2c1c4910415)))) (q (q (q (w 0x15c410a41dd83ba 0x1c9e0f482048ae3 0x7fe103847f03fd 0x1502103c45b09e1) (w 0x168c2cb45218a42 0x15060c482fb0aba 0x1b04399c4bb098d 0x5b60b682288e6b)) (q (w 0x1c2a25ec4bd098d 0x7dc105473789f6 0x78c14c47398166 0x1cf613084ee8e77) (w 0x157e0c485190abd 0x104239fc35f06dd 0x9a427747418912 0x1d161e9836e8e87))) (q (q (w 0x523a3c5d30acd 0x13c235cc64f0d72 0x1d2e1ea874988ba 0xe223a6c5a50ad9) (w 0x5ac111474f85ca 0x1d4e22884f08ea3 0x169c3aac5db0b61 0x1d6626a83b68eaf)) (q (w 0x6223adc3cd0801 0x1404349455d8aba 0x1d7e1e787428ebb 0x15ca3b0c32d08f1) (w 0x7a42b382170a3a 0x1476256849f0e4e 0x181e303860d0029 0x153a2eac5cb0ba9))))) (q (q (q (q (w 0x167a2b3c5670ba6 0xdee2bc837b0a46 0x11c417d85930b81 0x164e2e4851088e3) (w 0x64a2cfc0010ab6 0x165212dc25b04ce 0x164e17d80010b26 0x8522e0c1e90401)) (q (w 0x146428b460d83d2 0xa1c0d281928a2f 0x7cc115820d0416 0x14660fc8192850f) (w 0x1c52393c1410821 0x148c29d47158972 0x17ce05485f28a77 0x144628985110001))) (q (q (w 0xa62289c5250ae1 0x89a292c1bd036e 0x146609981730a32 0x15522b8c1f30411) (w 0x148c2bc45558a46 0x148e291856e8af3 0x6222b7c59f0311 0x165417d455b8ab6)) (q (w 0x95e12b81928b2b 0x82a2cfc0a90bf1 0x2b41024763834a 0x170c2c747658952) (w 0x17ce05685f28b1f 0x1d9e25980cd0435 0x142e286850b0001 0x1542286c27d0ecd)))) (q (q (q (w 0x140c34d45518b86 0x14d62e585348ed3 0x84e10d84830425 0x80a10dc0cf0c11) (w 0xdd2241c5390e9a 0x7ec24d46098592 0x176c2a6474d86c6 0x1db61af83868ed7)) (q (w 0xdd212bc25d04ad 0xd7c1b8476f855a 0x814244840c8ee3 0x1dd602d81808ee7) (w 0x124427684170411 0x2fa3bbc4c7091a 0x3b42a04779812a 0x47c301477b81d6))) (q (q (w 0x62c0c682888efb 0x1400180e28eff 0x16ae2ea85aa8f03 0xe0a2eac3eb0705) (w 0xe223c1c36507ce 0x1e1626180d906ce 0x17923c3c0d90d71 0x8223c4c05b00ae)) (q (w 0x1e2e0c681f502ae 0x1e36025804d0451 0x1e3e236846f0a81 0x107a3c8c3bd0ef9) (w 0x121410e479382ba 0x170c2ee857509ee 0x8762da85b70b96 0x16ac2064485883e)))))) (q (q (q (q (q (w 0x128422a813d09c6 0x16d621d86ca8b57 0x16da2e5c0ed01f5 0x9542d545b78b86) (w 0x16c63b585b08b57 0x1dea2eec43b0d7d 0x1e42b746cb80f2 0x43c07580e900ee)) (q (w 0x170c2d6476b821a 0x1e5624b820a8b5b 0x13b23cbc2810325 0x13e4376479988b6) (w 0x1e7627c86de8f37 0x1bf23cfc4f90d9d 0x13e438047a189f2 0x1e9627c86868f47))) (q (q (w 0x1dea28bc5170001 0x1e9e07d80fd00d6 0x1e9a3d4c3e70709 0x1ec03c877b04aa) (w 0x14fc2a2810f021a 0xa2611c82888a7f 0x8322a2c4fd0d31 0x6fc112415382a6)) (q (w 0x8ac0de82288f57 0x13e434d41bd83e6 0x1eb6201841e8d37 0xa2611581bd0511) (w 0x10623b1c7630419 0x100c21047af88b6 0xa1c14447b185ae 0xa1e0f9820b037a)))) (q (q (q (w 0x55a144c4b50f61 0x1ec610683710582 0x194a3d9c3950d99 0xf241b747b589f2) (w 0x98c12c81928f6f 0x62c0c7826c8f73 0x13ac24984188f77 0x136622784d88f7b)) (q (w 0xbb223cc44b08f1 0xaac20242ed854e 0xb2e15282ca8557 0xb32168c2a505a1) (w 0xa9416742cd854a 0x5de0998176859f 0x55a202c44908d1 0x4c40aa41578262))) (q (q (w 0x566098815882ab 0x1d820adc13102b5 0x111422c444b8896 0x115e222845688b3) (w 0xb720b4c12b02d1 0xa7415c42dd853e 0x52609481488573 0x1462234c4a70e4d)) (q (w 0x6443c545198982 0x876259821c8e4f 0x1e3a388c3070e21 0x12dc2424761888e) (w 0x2060078080890b 0x228ac5150001 0x146c01240018a1e 0x9628f80248a1f))))) (q (q (q (q (w 0x24a020c5270081 0x155c0c440938a5e 0x6262ac81888a37 0x8da0d0c5610341) (w 0x164417d42378af6 0x149e2cb82fa8a3f 0xc3a17dc59905f5 0x1674192430f8b36)) (q (w 0xe962d083a4864b 0x150a245c5c70915 0x174c287452f8bb6 0x6862e981a08a1f) (w 0xc3a11bc5d3046d 0x174c1d2430f8ba6 0x14b62e1852c874b 0x14e2012c5c30049))) (q (q (w 0x16942a345398b4a 0x1062d280408a87 0x146a049c5a50125 0x173428f451b8b9a) (w 0x62e780008a3f 0x161a0c4c5cf0311 0x168c2c445478b92 0x14562d185148aaf)) (q (w 0x14aa293c5a30a4d 0x15f4294452b8afa 0xc0e18180148a53 0x52154c2a90029) (w 0x18ac00a42a5854a 0x158635a80148ab3 0x5214dc29b0029 0xbfc00a42a7854e)))) (q (q (q (w 0xc1e183801485ff 0x522bdc6590029 0x1a8c00a457d8d3e 0x162634580148b0f) (w 0x522c8c6bd0029 0x19e400a45978d4e 0x166e35880148b33 0x522cec6ab0029)) (q (w 0x178c00a45a18cd2 0x562fb80148b47 0xc22009c0130611 0x2418445a58c5e) (w 0x3e00783088013 0xaaa184c64b0b49 0x49c2ac42ab826e 0x158632485608ab3))) (q (q (w 0x15ea14dc62d0535 0x18cc2be457b8c3a 0x161e31b85868afb 0x16422c4c6290b11) (w 0x18ec2cb45918ca6 0x166631285988b2f 0x16722cdc6450b35 0x18842d0459d8c7e)) (q (w 0x168e2f085a28b43 0x88a00ac5f10029 0xc0438845198a32 0x20600180808b4b) (w 0x104a2e1c1410ee5 0x1d0410044138282 0x7ac2b745c78282 0x16a42e345c983da))))))) (q (q (q (q (q (q (w 0x1ae22e3c4a70e8e 0x1c14004800f0026 0x173e13e87148b9b 0x11140cc830d0a81) (w 0xc3a2e9c40d0822 0xefc157806d0672 0xd0420042af88a6 0x434365810e861f)) (q (w 0x1b7219cc10f00f6 0xab41b945db8732 0x178e01882088bc3 0xae22fbc72703ea) (w 0xd5c2c945858b0a 0x5942b7459386b2 0x69c0ab461d82c2 0x125c104820b0062))) (q (q (w 0x82a312c4f109de 0x14422fbc1f50bee 0x12541c440c98192 0x18b60b187ac8c57) (w 0x7cc06e8285044d 0x18be34286170986 0x1d2322c4d709dd 0xd416646498636)) (q (w 0x19660b184208c97 0x2ec14d46698806 0xb8417c46798166 0x1a2e18b85cc85c3) (w 0x1a7e1e980b906dd 0xdba351c3d10575 0xfc42e646a78176 0x3741c383f187e6)))) (q (q (q (w 0x1aae1af86a30986 0x1902358c0a30a29 0x1ad6094812f081a 0x85a064c0d10191) (w 0x36c39740d1819a 0xb0c05986b90d7b 0x1b2e1af836d06de 0x1ae2388c0db0e9d)) (q (w 0x1e1a393c0d701b6 0x16ec22c472f81be 0x158a28fc4450a3e 0xe0a0e9c1d30a36) (w 0x1162171c4bf05c6 0x7cc10545638332 0x145e28b858c8e83 0x1d3e06f80d90b21))) (q (q (w 0x1eb201ec03d0841 0x1d020d9c1b3035e 0xec01e477384c2 0xf6201840a8077) (w 0x13ba3c3c2610ae1 0x1e2e130820f092e 0x55a3c7c0350549 0x7c0bf47bf88be)) (q (w 0x1f0e1af872c8f83 0x1642115c4c30455 0x15440c047c58176 0x4c43c747c78a6e) (w 0x1f2606682188f1f 0x115a3e5c013054d 0x1572293c5270b7a 0x165a0e6c1c9039a))))) (q (q (q (q (w 0x1ba40098009001e 0x1f3614182988b7b 0xe1a3e7c2850531 0x1ec23e8c4c30e5e) (w 0x1c6c0fb80b30ec6 0xb9406f83888f63 0xb7c34547d38986 0x1e141b783710762)) (q (w 0x1ae406c80b3013e 0x1c6c0f987d10fa6 0xfc41c247d586be 0x140c34c47d78e4e) (w 0x12dc31647d989fe 0x16c62d881808fb7 0x1b323eec16302fd 0x1a2a3efc4ff073e))) (q (q (w 0x2cc04f83710756 0x124416f82e50d72 0x1b2c393876d070a 0xe6436e835f0e36) (w 0xf6c1ee86170d17 0xf763ef84ff0dd6 0x100c31683230841 0x15ba191c163096e)) (q (w 0x84c0f781f104f2 0x103213cc0cd0f92 0x11fc09e817d0332 0x15542d487c904f2) (w 0x9e62dc85b30af2 0x11fe34287d50bb5 0x1f2171c35f05c5 0x150c2c6810f0a56)))) (q (q (q (w 0x1084237857705ba 0x9e4242850d0646 0x9f437f840302c6 0x1a2c36e861705c6) (w 0x1c0c326839901ca 0x12cc17786fb0d6e 0x1bac3ef83dd08fe 0x15c027805509fe)) (q (w 0x23c28b82dc80fb 0x43c08681430072 0x150c0bf842101ce 0x11b42a885b70a72) (w 0x143424285750aee 0x33437f840302c6 0x1b7430b82e304fa 0x1adc32683990d16))) (q (q (w 0x1f425982ef0dd6 0x13fc37586fb08fe 0x13da03ec3dd0fbe 0x3a4000408f88d6) (w 0x1a7c086858b0c06 0x1084385854305ba 0x9e427d85770646 0x45c30b827d0a1a)) (q (w 0x10ac37f840302c6 0x13c02b80e50bd6 0x1adc381864d00aa 0x1b741af84b305de) (w 0x15ba072c6eb0732 0x4f405180eb0072 0x39c086810f0286 0x14e42a1817f0842)))))) (q (q (q (q (q (w 0x15dc23785510b6e 0x33428684850aea 0xfc4301861704fa 0x13ec38586a30d3e) (w 0x10ac37f840302c6 0xe6436e835f01ca 0xf7403e847f0966 0x1c0c32687d90fbe)) (q (w 0x13fc37586fb0d6e 0xdc418b82cc8073 0x14059807d86de 0x45e26b84ec81cb) (w 0x38213cc45f09d9 0xe661c383830096 0x15321eec5790b71 0x9a43a5446d8a26))) (q (q (w 0x58c2d8842088df 0x39a23fc403096e 0x7640c944858a72 0x4c4104451383c2) (w 0x1ccc01c4517826a 0xb7c17287ca8a57 0x16c605982a68b1b 0xaaa316c35f0e35)) (q (w 0x178c10542ab889a 0x178e0628212889b 0x18415f834905f1 0xd261d484d8857f) (w 0xea617280df0709 0x1a42345c3670551 0x184a34fc52b0a06 0x1efc10446cb819a)))) (q (q (q (w 0x123424884ed089a 0x1bb413084c70e4f 0x1a7c295817909f6 0xc6416640398072) (w 0xfe01f82dc8a57 0xbb234fc16b0449 0x55a3dfc425065a 0x13e433247cb8582)) (q (w 0x1f8628086628fab 0xdd23f1c3fd09dd 0x116c27547e58792 0x1fa627e86648fcf) (w 0x19823f5c7330cbd 0xcac17647ed89fe 0xb0c3e547ef870e 0x8343b181568f97))) (q (q (w 0x7060e087aa8fe3 0xdd23d5c35f0711 0x1240bb47cb8f96 0x1fd624b84ea8fe7) (w 0xdb23fbc35f06d9 0x1f2c10647f98582 0x1fee1e484f08f97 0x10023fec0df0f55)) (q (w 0x20061f587ff8676 0x1e5e14c87cd0f2d 0x200e1b6803306dd 0x201635283950d39) (w 0x1002403c73d0d75 0xec41d58809869e 0x202c1c886a89017 0x201639986a5100a))))) (q (q (q (q (w 0x201a405c4f90d75 0x201e1d583b509f2 0x203640284f90d6d 0xdb404b80330179) (w 0x9941d583b306de 0x1aec1ce86a109de 0x201c1d583b5101a 0xdd21d9c8050d6e)) (q (w 0x17d2403c0b70586 0x9141328203014e 0x1aa2406c6bb09de 0x1274205480f89fe) (w 0xa74228845b0d5a 0x140434448118546 0x205628086b69027 0xece1d98689100a))) (q (q (w 0x201600980090535 0x97e11e825f01e9 0x203a40bc3c91015 0x99427848198792) (w 0x1cb625f872c9037 0x1966151829f0cb1 0x203a40ec26509dd 0x7d40fb80f50ebe)) (q (w 0x9841d9820f092e 0x1aa43f286a0903f 0x1e3e3c783a1073a 0x9843c7809d0415) (w 0x1e3e1608370813b 0x207a410c11b01e5 0x113204ec80b013a 0x97c05a80f5047e)))) (q (q (q (w 0xecc04e80970536 0x2d61ce86a0813b 0x2064277423f816e 0x8f412084f90d76) (w 0x25c11f80f50182 0x2741d980970536 0x906132880a847f 0x13242e285a71021)) (q (w 0x1aec1e984ef09e2 0xa8c150824109f2 0x148c4064241895a 0xdbc40884950b5e) (w 0x127c0f483c90e26 0x102a12fc80f09b6 0x15ac2e285ad09ba 0x1aec12982030aca))) (q (q (w 0x9042fa80a704be 0x12b4151829d0542 0x199c24f867703d2 0x2d411f86ad013a) (w 0x116c3fd80b4813b 0x8f41328820847f 0x1aa427c86bb047e 0x204c1d9809d09fe)) (q (w 0x8fe29185ae813b 0x90639983910d49 0x97e1c3832b0711 0x342120c2410d51) (w 0xc5c1b8429b83d2 0xe54352429d86de 0xa8e21d869d0e66 0x27604e83b38d6e)))))))) (q (q (q (q (q (q (q (w 0xe1a264c27d0535 0xe12025c3830096 0x3c06dc0db05d2 0x2c1e783cd01e2) (w 0x12ec1af804a85d3 0x17d62a1857689bb 0xb32356c0490711 0x1a8a406c45b08ba)) (q (w 0xed407a481186be 0x13fc35b40f589ae 0xa8c40a43b58546 0x8f408d80ee902b) (w 0x2054344823d89de 0x3d41da86a90792 0x1a8240ac09d0016 0xa8c35b8815071a))) (q (q (w 0x140408f8688902b 0x1aa415186b7102a 0xfb40784689876a 0x3d411e43b18762) (w 0xeac17440f58016 0x1acc08f83b101ea 0x1a2435288130016 0x1aa404e82a30d6e)) (q (w 0x17d410b409d876a 0xfb435e40f5821a 0x85e0f48202821b 0xa8c35b809d1015) (w 0x8f61d1869c813b 0x58c2dc85790a19 0x1abc32b82a38cb2 0x434305842b087e)))) (q (q (q (w 0x1a941af836f0cf2 0xe741cb869d0d42 0xba633b84ad0746 0x45a1d5c00f1009) (w 0x1acc1d5411788b6 0xb8c15186ae8757 0xe5c34e86a10d4a 0x46c30583a3073a)) (q (w 0x19dc17484ad07fa 0x8f421f86571026 0xba602582a68547 0x8f21d8c8170169) (w 0xed61d884010676 0x1a9406a837b0b9d 0xf6c1f783eb0c16 0x12b4150829f076a))) (q (q (w 0x204411e42a18cce 0xf9c1d584f90d76 0xa8c15083970d4a 0x1254275423d8cee) (w 0xc4418a836d06f7 0xeac1b08758876b 0x8f4200880b076a 0xa8c1d8809d0542)) (q (w 0x2761d980b50cee 0x27440740b58482 0x110a04ec0b50d6e 0xbb41c140b582f2) (w 0x90616087f6847b 0xfd2150c365070d 0xf241b642a3874e 0x5be0b78228874f))))) (q (q (q (q (w 0x161a1d5c06105f1 0x1b6c00780090026 0xe1c175868a8763 0x772175c4bf070a) (w 0x130411241d583aa 0xcc1b582d083bb 0x173e25f87c28767 0x17d619d8345001d)) (q (w 0x9e0168027030d 0xaea2e4c5c90405 0x12cc311460b878e 0x196621d86308caf) (w 0x199e31883950c71 0x4ac25a82d70841 0x37c0b642d7825e 0x19de27c864c82db))) (q (q (w 0xac42084679897a 0x1932158c12f0252 0x1a2e25e868989fe 0x1e1c0a581850f2d) (w 0x1944323812704c2 0xf2431241278cf2 0xe7431886350866 0x193413081270746)) (q (w 0x18f433c8651097a 0x140432641278d16 0x49e0938627097a 0x19420c2c4ff0c79) (w 0xb5c32c467989f2 0x1a2e1e484ea8cb3 0x1562354c4990419 0x1abe004800f0026)))) (q (q (q (w 0xfbc2bc87c90c09 0x17d400785af0802 0xab43208559081e 0xe9c3fc86a30166) (w 0x125426a871d0f6e 0xf243fd873d08a2 0x4a4323812d0256 0x49c31184ad025e)) (q (w 0x103e280862704c2 0x103e207839d0c69 0x103e20783a30c61 0x12b6207843b0c99) (w 0x12e42acc0d30431 0x153438787330c72 0x12b4318805b02fe 0x188c094812d0256))) (q (q (w 0x12b6207864d024e 0x186c22087330ccd 0x103e207864d095a 0x18c421786590c85) (w 0x15442db817f00b6 0x4ac06982190aea 0x10f430d8129025a 0x10be09386230972)) (q (w 0x103c31e84310071 0x10be217843d0c36 0x10bc326840f0309 0x103e1af878e830b) (w 0x4ac2ac81270cad 0x18e40938623025a 0xb5c2dc85790e66 0x1ccc31c84290c86)))))) (q (q (q (q (q (w 0x19e2093c43b0c62 0x49e093864d030a 0x19020c2c3630f61 0x10c435a442f8862) (w 0x1d1c094820109c2 0x49c30f84a30b52 0x190a220c677025a 0x10ec31882d70852)) (q (w 0x13e432684410b66 0x4b4095855885af 0xa243ab82b08883 0x10a431886410c86) (w 0x4ae095843b0862 0x1932144c2450ea5 0x12a409542b1871a 0x4ae15881270c3e))) (q (q (w 0x1dba158c3d30bdd 0xac427844ad8142 0x80422880a7048a 0x1d1c2d4840d040a) (w 0x4b425384410ae6 0x49c30f812f0252 0x12f4311812b0c6a 0x49e21782d70ca2)) (q (w 0x12c409383970c99 0x49c3998638824f 0x4ae14182228253 0x1a22096c6470d5d) (w 0xac631e812f8252 0x4b216bc35f0f6d 0xbdc1da83410b4a 0xd7c1e4836d0802)))) (q (q (q (w 0xe7431a81270c72 0x4a4326812f0c7a 0x18d44088630825f 0xf9c096839d0746) (w 0x1934093863907d6 0x194409782b10252 0x49c0948676824f 0x4a618b83b2824f)) (q (w 0x1ff2096c3130769 0x130c0b6412f8986 0xac61e285a482db 0x61217bc4a70825) (w 0x129c2e141858022 0xece3b187ca8627 0x30606080050185 0x1e1a061c36301c9))) (q (q (w 0x100c23440e58296 0x49c05286b08297 0x9a43ca8742876b 0x15ba209c3d30172) (w 0x6c4118808d0076 0x8640be82050402 0x15e42aa85230c1a 0x49c0b184b703d2)) (q (w 0x5f40cb82008363 0x7a42aa85230362 0x11b40be419782c6 0x58c25b81b3036a) (w 0x23428a41b18fb6 0x104410c80210076 0x1d1c2d4870f040a 0x7a4253854f0a9a))))) (q (q (q (q (w 0x12dc2018211013a 0x8609381630282 0x148c0cb80190409 0xee108809d03d2) (w 0xae426683590915 0xbcc18685630a2a 0x104420685d30036 0x5f401b803b0b5e)) (q (w 0x155c2dd802102fe 0x274253855d0a36 0x58c21083230422 0x7a40d88403096e) (w 0x49c3ed84470282 0x134c1ae848a8043 0xae42c9848a811b 0x165428f8547099e))) (q (q (w 0x16120cbc127061a 0x234245850b06ae 0x664010819709a6 0x104420682f3061a) (w 0x274253803b0b5e 0x1f6c22383230422 0x10840bf803702fa 0x49c20184b702c6)) (q (w 0x594027817e8077 0x23618c84f0809f 0x1a341ca87330d21 0x8fc20841658876) (w 0x8520cbc4a7040a 0x1bba0d8c2310466 0x99c27841b389fe 0x2ec2d841b588be)))) (q (q (q (w 0x5260ca8148842b 0xc4a0cac4f90df1 0x1141c242318b52 0x35410942678086) (w 0xb0c1d540d584fa 0xbce093876a8573 0x14fa186c1270ef5 0x49c3d34357824e)) (q (w 0xeae093876086bb 0x142a217c1270c39 0x49c0004441824e 0x11a609385108003) (w 0x1572236c1270a29 0x49c19c448b824e 0x12e6093855e8673 0x146a267c1270ab5))) (q (q (w 0x49c0c444d3824e 0x142e09385408313 0x74a0e6c1270399 0x49c06441d3824e) (w 0x49e09385c88193 0x144637181410cbd 0x4c004800f0b39 0x122420f45158dea)) (q (w 0xe1a28dc7550432 0x147e1b384c301b2 0xf5a046c3170119 0xc5e27684f109aa) (w 0x1b721ebc1410409 0x17ea29fc3a30736 0xe122a0c0ad014e 0x9aa175c2eb05da))))))) (q (q (q (q (q (q (w 0x5ba0c7c18b031e 0xa417c416f8982 0x60a2a3c2c306ea 0x58c30645578282) (w 0x156e0b187668ab3 0x12ec26e835f0479 0xe7434586da847b 0x13fc37a84f90e12)) (q (w 0x82224c449089e 0x15641008275033a 0x1c3c3a384af03d2 0x16a4206854d0eaa) (w 0x8620181410a9e 0x113e11287f3044d 0x5f2224c4490e09 0x25c153417d8042))) (q (q (w 0xd7c1d340978066 0xf241af880289bb 0x66c0ce840c8abb 0x504253817c833b) (w 0x7b4217417d82c6 0x13435641ed83d6 0x13602682ec8abf 0x12ec37483950b69)) (q (w 0x129c1004563898e 0x32426742018282 0x15be01881548193 0x16ea224c5630891) (w 0xadc20844d389a6 0xf3c40d44118286 0x2de05b86088ac7 0x5a22c2c2610c49)))) (q (q (q (w 0x5a60bf8183035e 0x1dcc3c38031017d 0x5fc0a48180835f 0x50412681fe8293) (w 0xb6c0b0850a8b27 0xa0c099819285b7 0x112411382290502 0x142e00c87c08267)) (q (w 0x1a6a0b4c54b02d1 0x72c267454b8a02 0x10bc20f41cb839e 0x8d411980fa885f) (w 0x64e22481928467 0x1462040c4490101 0x112412b42358892 0x133e22487b884af))) (q (q (w 0xa1a12dc44904b5 0x112400442878892 0x3e224800e8013 0x144a009c4490025) (w 0x11242c645138892 0x75622481d48a33 0x1682224c4490be9 0x4c2c8458d8012)) (q (w 0x4c007859a8b2b 0x3c2c6459b8012 0x4c4106458d8026 0x4c2bd45a5826a) (w 0x100c206457b8012 0x2400785948b63 0xcd619a84008b2b 0x15ea1d2c4cd0749))))) (q (q (q (q (w 0xa040c944cd801e 0x16d614c87cd0af7 0x16e6072826103c6 0x194a2e1c4510819) (w 0x15ea2e4c1310f0e 0x10d40ad457b8506 0x2a430145d3830e 0x17be27e870a8153)) (q (w 0x7cc3b18133050d 0x17d61f785cc850f 0x1512302c47708f9 0x100c2e14609823e) (w 0x18763c682a68c37 0x173222bc4d308ad 0x16d2269c3c3079a 0x13c42dac1e308be))) (q (q (w 0x188e3aa803a8c3f 0x8140cb8565056e 0x12a40a084030042 0x1554311420583d2) (w 0x50420685af0b4e 0x1c9a2d3c1e90806 0x1494227462384c2 0xa241894627844a)) (q (w 0x1354277431383fe 0x3f4036835c8c63 0x18d621586cc86bb 0x10cc37746398dfe) (w 0x10c033463d8d86 0x24007857c8c83 0x45c28946438026 0x5442bd8299022f)))) (q (q (q (w 0x117c0c9464784c2 0x18d621486348c9b 0xfbe19d83ef0801 0xf5623183d509d5) (w 0x106211cc23904d5 0xbc3244651834a 0x85e24f8216805f 0x10422acc4b70ab1)) (q (w 0x50401d4411894a 0xa7e14f82da8077 0x1054401843b0599 0x13ac247836d0632) (w 0xb6e263848d0792 0x169a010c4a70041 0xf3c3124319894e 0x135c32644a584d2))) (q (q (w 0xea2d3c4ef09e2 0x1082324c7550aa2 0x15cc2d9821306f2 0xfa42fa4213896a) (w 0xfa621986fa86f3 0x64a210c4670011 0xc4a233c25b0c8a 0xc4e0a087470b52)) (q (w 0x1d12118c7470461 0xdd225ac0b106c6 0x4842f545b38062 0x33c2fac0e700ae) (w 0x1a6437b86630e4a 0x17c41e985868c8b 0x17c60088007001a 0x19361e183cd0761)))))) (q (q (q (q (q (w 0x195e23182c50831 0x1d3440180bd06dd 0x173232cc4d506c2 0x1732333c3c507a2) (w 0x19de24a84d50d46 0x91e123824f0915 0x1a8a127c3110599 0x80a188c45d06f6)) (q (w 0x207405e41eb83d6 0x1fe41ba849506c6 0x1ae2245c2c10792 0x129c1eb46798162) (w 0x1a261cb87b287af 0xc2400780130549 0x5a2162c2c9058a 0x47c2fd41698002))) (q (q (w 0x86e069821a8d17 0x9ee13d815f0c19 0xc4c2e380a10bc1 0x171c25681fe8bc3) (w 0x8d62bd8234895b 0x7fa166c2cd074d 0xd841b645678ace 0x126411245c7878a)) (q (w 0x164366469b891e 0x63414546ad8bd6 0x68c23e418d8316 0x2f41b941a388be) (w 0x4c004800f0552 0xa2e23182c50612 0x1554291850b07ad 0x50418c85b10b5e)))) (q (q (q (w 0xc660b181e9094e 0x188a1eec3dd0fb5 0x142e13084c70eee 0xbda2aac0a70625) (w 0x12542288373055a 0x12242e184ea85ef 0xf242f08201092a 0x13ba100c1410b52)) (q (w 0x80412287fb05ee 0x16a41e483130142 0xbde24a836c8403 0x12261c883970ded) (w 0x7fa2e1c3970cc5 0x14e4322423f847e 0xa3412281ff0ada 0x1c5434245e1814e))) (q (q (w 0x14c4137857b0e1e 0x1c9428986450532 0x1fec277845f09ae 0x50430180a70bc2) (w 0xe5c32786fb023e 0x170e1e4828d0b86 0x12242e183970ce5 0xe4c31e45c38722)) (q (w 0xdca2f0c4070dee 0x18121b9c4190ade 0x106612c84cf0a26 0xd0420c83970c9d) (w 0x125426a8373058a 0x1fec27582630926 0x170c22d85e10792 0x1d7437b456f8722))))) (q (q (q (q (w 0x68a2e1c56f0722 0x1d1c10045e18662 0x10ac3444201894e 0x15ac2d685b10dfe) (w 0x180c311c0a703fe 0x19cc0a084a7048a 0x4742f5463d8cc6 0x185c139828f03a2)) (q (w 0x8042c0863d022a 0x1a643398663048a 0x16062e1856f08a2 0x135c13580ff0e25) (w 0x19da31ec3c909d6 0x1a241a788090bc2 0x16041e484eb0c7a 0x170c2b783970df6))) (q (q (w 0x129c12686228b03 0x39a2f0c6630282 0x2842f5862380ae 0x185c06787b7023a) (w 0x14cc2f08603022a 0x1bec34c82010cc6 0x12541cb86630ce6 0x16043fd84ef08a2)) (q (w 0x8062e183c90ade 0x1fe428083930d19 0xe4e1e487e7092a 0x1a1414787310ab1) (w 0x6e430b822504e6 0x11f408a81c7036e 0x64c16284770682 0x193c122826b06e6)))) (q (q (q (w 0x6de34c86730cc6 0xd040d183310801 0x6dc0d286570b9a 0x135c26a83930dfe) (w 0x1fd42468493092a 0x116c3f38207084e 0x15bc2e183c90402 0x68c1e485848347)) (q (w 0x192c10641a58912 0x1f9424c845d0766 0x6de1e487b70e26 0x76c02e807f0115) (w 0xbc35183790246 0xbe1a783c906da 0x20c0ed805d0115 0x1d41bc85cd0246))) (q (q (w 0x12541b084eb08ba 0x1a241a78809005e 0x6dc05980bb0d72 0xf240da864f08ce) (w 0x12240d283970826 0x1fe4344402f8346 0xf2401787e7092a 0x133c2d3402f8912)) (q (w 0x20e053821680eb 0x10fc3c086410ba5 0x4842bd816b0ea2 0x68e0c581e30236) (w 0xbe017843f0d11 0x6961e488030599 0x10020dbc0950179 0xe5436141b9868a))))))))) (q (q (q (q (q (q (q (q (w 0x806017843b0722 0xe9a135c47908f9 0xf24162828b06f6 0x3c18482a88517) (w 0x12d405b849507aa 0xf24162828b074e 0xbc16d8200816f 0x80621486d6805f)) (q (w 0x1afa0dac1b508cd 0xa2e017838f072a 0x1b72166c3410831 0xe3c14583970876) (w 0x5d40ee402f805e 0x77617b84ee82eb 0xdca145c5170c41 0xf2418842f78ca2))) (q (q (w 0xb601681548623 0x1a7a0aac3b5048d 0x126424784cf0526 0xcf41a38008848f) (w 0x1a4029850e86e7 0x14e0a382b3015e 0x1582057c0bb02a5 0xd7c1c141478026)) (q (w 0xfac1f3814682a7 0xd7c2ae88090fa6 0x1b6436483c91022 0xe741d187070de6) (w 0x1c0a0a3c4f909fe 0x1b9c2618147098e 0x12cc26441478d06 0xf0c23d84ea86f3)))) (q (q (q (w 0xdee1e1840109aa 0x1a42077c19101dd 0xbc36843938a02 0xed601786908767) (w 0x4d609a81370935 0xdea077c01101dd 0x98c27843d587ce 0x105c0ad442788be)) (q (w 0x68c2674417830e 0x13541e1873d09de 0x17c071446787aa 0x8943c081fb082e) (w 0xa5c267816b0ea2 0x13bc27582630526 0x79c241405f8e7a 0x5cc062822501ce))) (q (q (w 0xaac32c40e3846a 0xdec36883ad0ff2 0x127c02b80e3073a 0x17a4375865f014e) (w 0x48439e866f0bfa 0xf5408d805f097a 0x133c1498263048a 0xbc26a83c309de)) (q (w 0x144411f803c80bf 0xe9c3fc82ad0dc6 0x127c053839d0da2 0x19bc2fe86eb0dca) (w 0x13ac1228451005e 0x123c260846709de 0xf0c39e84bd00be 0x1baa02fc3d509aa))))) (q (q (q (q (w 0x1b041d180e3897a 0x16435f417387aa 0xbc0b940598bce 0x8d6017863a82e7) (w 0x17e1ea817300be 0x17c26a83c31039 0x1e6422d82cc80bf 0x16e40d1807482e7)) (q (w 0x75414c41a38792 0x17243238786847f 0x147c0d742cd89b6 0x16141e483fd0da2) (w 0xdee01782cd094a 0x1b741d1872d0d7d 0x1fec2e7852a875b 0x98c0bb83ad09ba))) (q (q (w 0x36409982290316 0x14261873306ce 0x1d21d6c1fb0016 0x5fc062815d0256) (w 0xc4c299854f01ce 0x47c2fe812b814e 0x1b8c28883c900ae 0x19bc368865f0bd2)) (q (w 0x4841bd802f075a 0x39c053868a875b 0xe0a20bc5530a72 0x10ac36b445b85be) (w 0x1afc3a383d703da 0x29c07383a30a66 0x60c0e7811f0bf6 0x179c02b86a1082e)))) (q (q (q (w 0x105c0bf81410242 0x31406f8587002e 0x50409085e700ae 0x19342aa85fa8307) (w 0xe8c35f838b023e 0x9e42bd41ed8a9e 0x8a411184970526 0x60c0f6817f02ba)) (q (w 0x1ccc02b81410dba 0x197436a866d0986 0xbc0a386d10bce 0xeb4090837b0422) (w 0x157405e87b68307 0x15c09541ed86be 0x17a437185fd0a22 0x47c0f6866f0cbe))) (q (q (w 0x4841d681830792 0x7b2095c37b005e 0x4431d8637023e 0xbc1bd812b0307) (w 0x1ef4131802c8257 0xaf4231831f09e2 0x20041d8402d868a 0x12540b94279805a)) (q (w 0x19341f582df0706 0x5ce261805f04f2 0x5cc13cc3a30d7d 0x5cc39986dc82e7) (w 0xbc1bd81830da2 0xfac05b41738256 0x1bac1af855d0fa2 0x54c28f82e8875b)))))) (q (q (q (q (q (w 0xd7c2ae80b707d6 0xe8c36042e98986 0x119e1e487ff082f 0xe8c36085470915) (w 0xca416d83ad0792 0x119c02f82e90656 0x17c17482db075a 0x124c24a82f68653)) (q (w 0x16f423184eb0ff6 0xf241748329058a 0xdec0c1812b02e6 0x68a095c02f00be) (w 0x5ce017812b0c76 0x68e26d85c90b71 0xfac149808d0025 0x7ec06c851f044e))) (q (q (w 0x13740d1811f03da 0x4ac02f81730986 0x23421f82ca82e7 0xea4031830283db) (w 0x147c19d82df05f2 0x193430f42cb87d6 0x18dc0f682790596 0x7b621a87330dba)) (q (w 0x14e4073843f00b1 0x3140f382030ada 0x133c0b58751044a 0x29c0f682450526) (w 0x484261866d093e 0x1b7431b811f0bf6 0x36409940598e66 0x3960f980e5035e)))) (q (q (q (w 0x1b44261811f00b2 0x166017812b02e6 0x3ca072c4c301c9 0x364113809f0502) (w 0x27e26181fb06ce 0xff4153842109e1 0x3ce1c583870712 0xe2402683eb070d)) (q (w 0x136261805f01e6 0xe74079c53f0d99 0x12542da84ec8257 0x4cc1148293009a) (w 0x130c0b6816f044e 0x17c08f811b013e 0xa4c3a884ce809b 0x5b43f1838682db))) (q (q (w 0x130c02684970932 0x7e410f823e809b 0xa6412181d482db 0x126c21182aa82df) (w 0x18c09541738706 0x69c0c381730552 0x15ec14a822108ca 0xda427687e302de)) (q (w 0x47c07887330986 0x5b406f805f0236 0x53401381aa80c7 0xff42728383054e) (w 0xe742e64027892a 0x884013807481e3 0x75414c82830af6 0x37c261806309ae))))) (q (q (q (q (w 0x17c08d811f013e 0xcb40e24027809a 0xe0c1538009065e 0x22031c3cd07fa) (w 0xe0c2008327062a 0x4ae1b4812a829b 0x5341f5845d0011 0xc0c17f80f0829b)) (q (w 0x1fd40318733029a 0x91c0b5822500c6 0x9c1498297099e 0x30404f804d01be) (w 0x17c08f811b01ca 0x9e261805906d2 0x164013839d0c9d 0xcb423e40278e66))) (q (q (w 0xe3c1ce80e2809b 0x9e02c802700c7 0x116a031c06300b1 0x8c41f4409f87d6) (w 0xd72060c4ed08a2 0x30412284cf035a 0x15c07385330a7a 0x48439286730bd6)) (q (w 0x147c0628495035e 0xc841f5838b013e 0xf3c26986030152 0xda414683f90772) (w 0x130c108838f028e 0x198c095864f0d6e 0x1640318733004e 0x1fd4149822c8183)))) (q (q (q (w 0x574062845d09e2 0x14cc2a7817f01ce 0xb437d81410626 0x15c26181fd015a) (w 0x20042e681210bd6 0x164095805f0182 0x18c39980270cc6 0x19cc1668584805b)) (q (w 0x1ccc01380c1005a 0xe7402c402780c6 0xe3c1d84027804e 0xfb4070402d8b7a) (w 0x17e08d80e080b3 0xf541d3839d0761 0xe0c02c838880c7 0xc0c03185cd0976))) (q (q (w 0xf5428c8027054a 0xbe421982d080b3 0xfac1e4806384ce 0x164224800f1002) (w 0xe2a02cc3d50a32 0x17e006830900be 0x112400783eb00c5 0x146402c835f0552)) (q (w 0x1661ea802700be 0x17e1bc83130ae5 0x18442fd86d5014e 0x18e336865d0cfa) (w 0x198c339805f0df5 0x17cc1ce86850c2e 0x56c399818700c6 0xaf41318261052e))))))) (q (q (q (q (q (q (w 0x10c02482f9011a 0xd1440883cd004e 0x126172811f0236 0x13ac02fc48d0c55) (w 0xb941e6845d00c7 0x66c19c40498092 0x1d1c2a187650e1a 0x7a41bc85730aee)) (q (w 0x33413e878b0b42 0x181c2d180150262 0xbfc2cc85610b0e 0x47c1ed80bf0092) (w 0xd14200811b0242 0x16418583cd1022 0x24024c027013a 0x38202cc3d50026))) (q (q (w 0xbc39b408d8006 0x37c06c82a4817f 0x20e12980828183 0xdb2071c3a10bb5) (w 0xa72072c2c5078e 0x2e439f40f18932 0x124424c83828173 0xa9c1548382829b)) (q (w 0x57627e858882b7 0x144a0b5c5010b11 0xbc337416d83f2 0x18a4024865282df) (w 0x13fc28084f90c7e 0x5720c3c0070022 0x57600680070022 0x44006800702d5)))) (q (q (q (w 0x4dc09887ae835b 0x4de27f863e8263 0x6be31082610515 0x13620eac4ff0d71) (w 0x12ec11e8135060a 0x10720f3c35f0322 0x15aa01fc41f007e 0x7b60f485650c92)) (q (w 0x6440f383e709b1 0x4d625d835f026a 0xc2205cc3cb0171 0x16420c8c3c70782) (w 0xfac02541e789f2 0x8b61f3804a8443 0x1a64118c02f0bdd 0x8fe017870a847b))) (q (q (w 0x64a121c0350b65 0x1f720fcc13303f2 0xb9c2ea424780b6 0x94c0ff4263897e) (w 0xf9c1504279814e 0xd8c059836e8517 0x146416f80088527 0xa9e0178674853b)) (q (w 0x15341c2870f0bc5 0x11fc0c082a985a6 0xb2e00180bc8303 0xa9e15387330cdd) (w 0x19aa166c3dd0ab5 0x1ccc337843b072a 0x130c06e876c85cf 0xbde173867285d3))))) (q (q (q (q (w 0x45a0b6c16d0531 0x126a08bc1d9099e 0x25404c8387075e 0x5bc1ea86708133) (w 0xe0c169841c8627 0x19b218ac355090e 0x5bc4088329873a 0xcae26d82a70ce6)) (q (w 0x136c15384ff0ce5 0x20041e48328865b 0x19c4189832b0b1a 0x136c153867302de) (w 0x364114416f865a 0xbda153c4c303f6 0x5be0b7867509f2 0x19cc0b783a30cd5))) (q (q (w 0x2c165416f85ce 0xdb404b83b68597 0xb0c06085ce812f 0xb0e05385fc8183) (w 0xb9e06380cb08d1 0x105a17bc4f90d71 0xc4e34486eb072e 0xca636e838f0dd5)) (q (w 0xcae1e083c70999 0xcb61e083c70b99 0x6e2174c3ed05d1 0xd9411641b9878e) (w 0xee0f4803a845b 0xc52143c5a5050d 0xd0419943158902 0x1bbc0a586f0865f)))) (q (q (q (w 0x7a425182028673 0x128c129871e868b 0x6c00c819686ab 0x842e0817f03da) (w 0x50420181e902c6 0x6e1f5830e8033 0x15b20cbc02f0cc9 0x1ccc37641ed890a)) (q (w 0x10ec367839506c7 0x1542db803a86cf 0x8410c817f0aea 0x2ac01d40558282) (w 0x15442b9874707ae 0x201a01dc5750b6e 0x1c6c36740ab8796 0xdee1ce83a30dbe))) (q (q (w 0x1c2a1c3c43f0cc9 0x14921c6c367071a 0x156c32f43a78f76 0x184c33f843f04fa) (w 0x1b841da83ef004e 0x16bc2bc84ff0a02 0x114421586e5007a 0x13f434843a9893a)) (q (w 0xb1e1638374875b 0xa720e0c1c1089d 0x17dc28943758612 0x45e0f18261022e) (w 0x13b21d7c2070c49 0x13fc37043b18832 0x95e12b816e876b 0xf6c0cd805105e5)))))) (q (q (q (q (q (w 0x150c404821701ce 0x15dc18987470a72 0x29c1bc851d0ae6 0x14613e80cd098a) (w 0xc4c0ee82ad0751 0x16f427886d1098a 0x13c426a86e308ba 0x5bc130873d040e)) (q (w 0x17f435286e700a2 0x184c09085e9023e 0xf24013867f0236 0x1461da839d0da2) (w 0x4f40e7806b0341 0x66e2d48455033a 0xe4c0cec0510f35 0x73e130816e8343))) (q (q (w 0x1f121c9c39b0da1 0xd9c38543a98166 0x1dc21eec397076b 0x1d3c1d4820d006a) (w 0xfa637681f301be 0x8a4143855f0751 0x1bb41af84c307d2 0x8a634381f307ba)) (q (w 0x1dc436782c10fe1 0xa1e1af83a306f6 0x1642160c3970dda 0xb0424c81f706f6) (w 0x88400742c18752 0xdbc24883c10443 0x1bb41af860b050e 0x1b3c1d086f9072e)))) (q (q (q (w 0x8b411042878746 0x15c09085ec8443 0x156c2bb853901ce 0x28411084bf0e02) (w 0x182c066827d050e 0x1bb4086835f0c32 0xe8c1cb86f90d9e 0xb0433282290742)) (q (w 0x7bc13a82368453 0x50c17941ef89a2 0x10ec1ca86ce846f 0x1c2c1b182290e16) (w 0xf1c16342298452 0x1bb41c686de850f 0x74e02b81d28583 0x74a02ac16300a9))) (q (q (w 0x11140cc827b0362 0x8401d801902fe 0x12bc0a0831902fa 0x812010c16303d2) (w 0xec2ac417d815a 0x129c010403b83d2 0x10a421886c70d8a 0x196c14684bd0cf6)) (q (w 0x1ca41bc4199887a 0x1b920d8c1e906aa 0x10ec0cc41d38852 0x5fc00f80e68333) (w 0x154429c854305e6 0x84c2ba85770336 0x1e241f1827d01aa 0x4842fc860f0bca))))) (q (q (q (q (w 0xe44361811f0236 0x58c36784030942 0x34c32d850b0d8a 0x12f433d843d0862) (w 0x10a436386c90d3a 0x7e0cc816f0876 0x7e00f843b0e69 0x1560f484b700a9)) (q (w 0x8ac11183a703f1 0x113a06ac57b0986 0x6663dd826d0476 0xdea0b6c16d0c4d) (w 0x10ac0b6819909f2 0x15ec21f84c306fa 0x9c003811f01aa 0x81618e840483f3))) (q (q (w 0x10ac0e081f30331 0xd3c013829708fa 0x20040a983d88333 0xbf418281c187d6) (w 0xcca11dc4790896 0x5ca163c2df07d6 0xa2c200821f0692 0xb1c004836507ce)) (q (w 0x21411d847d08c2 0xa54140857b0506 0x130c001816d0242 0x9c003811f0236) (w 0x21621f834f0856 0xa440d4823b08f9 0xd3c013857b0506 0x62c11d41738986)))) (q (q (q (w 0xd3c013847d0332 0x7e4404418b8986 0x66601381a9040a 0x47c0b982970315) (w 0x62c21981988317 0x10ac00384c302da 0x10cc042418b887e 0x1c08f818b02e6)) (q (w 0xd7c30540858856 0xc1416f81c082e7 0x13e4160418b85fa 0x46c1fb4199804e) (w 0xe5c0d041b98372 0x1652042c0850383 0xe7431b41f989f2 0x1e14145829c843f))) (q (q (w 0x3a11dc4c301b2 0x130c06f822d0716 0x9c11d81e68523 0xf9c40441e78522) (w 0xd7c04f83090322 0x130c0f3821f0323 0x1ed20f3c0850382 0x37c395421f804e)) (q (w 0x9aa148c7d30932 0xa0c289826b88c2 0xa4414ac2810af6 0xa52148c2fd069e) (w 0x364113829585fa 0x106c14882ff03f6 0x87e10f84c3069e 0x87c013842b0f45)))))))) (q (q (q (q (q (q (q (w 0x87c0dc8198843f 0x2140f382fd0602 0x214013879e810b 0x66427f86c28333) (w 0x68c13083ae8373 0x65627f819483cf 0x10ac14a421f8332 0xc0c23c4291868e)) (q (w 0x11f417c842b00ba 0x1ce4092861d06a6 0x55c22f8291062e 0x1f3c08081290e4e) (w 0x113421982990f9a 0x1e1c3b9811703ce 0x87c0d781a304c2 0x6e40cc816f03e6))) (q (q (w 0xc401a83708203 0x1c4092403182b2 0xc0c153819c80e3 0x37c0ce417782ee) (w 0x68c3b6819c8347 0x11f423c833102ee 0x6ac038807306a6 0xa0c142842b0062)) (q (w 0xa04289857b0522 0x13b42198495091a 0x117c27883d3005e 0x112c17c40318af6) (w 0xd41b9847d0856 0x4140d581590056 0x13b426a8031062e 0x144c14882830866)))) (q (q (q (w 0x15ec22f84f10502 0xc601780508057 0x4040fe81990055 0x133c0dc843f0372) (w 0xae0cc8283026e 0x5b2028c0290605 0xc4015873b0986 0x1062015c1b90856)) (q (w 0x11442e38515067a 0x16b419c85b1055a 0x7fc369856b1022 0x17fc0a080a7073a) (w 0xbc33086f10dc2 0x91424f81b30742 0x1b8a038c42b04ca 0x6640384073805e))) (q (q (w 0x10cc080802b0372 0x4dc0dc843f0372 0x1d1c256402b8332 0xe40b740718282) (w 0xbc27e83668073 0x4de0d48404820b 0x1b820acc0d30d95 0x90c3544105820a)) (q (w 0x1a320b6c6a70176 0xe3c3604177803e 0x66616d87330d7e 0x13320d1c4bb0f05) (w 0x25c1b741a987ce 0x1faa0d5c4d5078a 0x6ce27d8665005e 0x7c39983950cbd))))) (q (q (q (q (w 0x79e162836c8373 0x87e25d835f013d 0x5460a8825d0411 0x65a121c44d02dd) (w 0x6e4331865f09f2 0x6e41ce8662832f 0x197418887d484c3 0xa060dc866304c2)) (q (w 0xcac14081a91011 0x6a60cb82610cba 0x98432e83c90fa9 0x6a440081b90cc6) (w 0x1ca40414197832e 0x2e40b740838536 0x11f438b808e8173 0xbc3f4408f8a62))) (q (q (w 0x1ccc0dc86550cbe 0x6e61a5875a8353 0x196a130c1a90fc1 0x98432a81970746) (w 0x1fb40cbc1a90cc6 0x6a40d986628353 0x5ba0cbc1970cc2 0x8240b741a983ee)) (q (w 0x7de106816e8367 0x5ba104c20b02dd 0x83c0b7420b84ba 0x2f60fe80bc841b) (w 0x5ba059c0b302dd 0x53c0b740bb8176 0x7ce0f9816e829f 0x5ba107c1fd04d9)))) (q (q (q (w 0x9a40b741f583ea 0x9862b8816e84bb 0x5ba134c76302dd 0x6f40b7425b84b6) (w 0x9b6317816e837b 0x5ba115c22b02dd 0x11bc0b742818e82 0x30e061816e8507)) (q (w 0x5ba0c2c18502dd 0x1cf40b742858ebe 0xa56316816e8523 0x5ba14dc58302dd) (w 0x8540b742a78826 0x63e0fe818e842b 0x5ba160c1fd0ba5 0x7f411c42fd8a16))) (q (q (w 0x2de0fe80b68473 0x60a0dac1b502dd 0x7f40db418383fa 0xa4e149816e836f) (w 0xb2a180c73902dd 0x2bc0b741fd83fa 0x45e08b816e815f 0x5ba114c22902dd)) (q (w 0x5440b7416d82da 0x5be0d086ea82a3 0x7fa100c2010db9 0x9ec06442cb8276) (w 0x183413a81e90432 0x1442064c13f0276 0x1b8a09dc1790862 0x44c16183d70862)))))) (q (q (q (q (q (w 0x153438787c90c26 0x7a425b801f048e 0x4ec21486e502c6 0x154406482468227) (w 0x3262b2856b0e1e 0x1a9437381630226 0x4ee21486e5096e 0x7c09d843d0cbd)) (q (w 0x4ec21b865e827f 0xd7c0f342198dc6 0x9d61f5832c83cf 0xaea13dc8070cf1) (w 0x200c35c42bb86be 0x12f41af87d3010a 0x440b9823a810b 0xaec11d4085810a))) (q (q (w 0xd4409142c38022 0x2ac00483e70802 0xd7c261809f05d2 0xa92042c2bb010a) (w 0x13e42c884dd0322 0x130c042843b0d72 0xaec161835f0fa6 0x2ae40181b6810b)) (q (w 0xe1400880970025 0x200c0db80bd0716 0x25e0b9835f091a 0x38414583750711) (w 0xeda0c8c09f0442 0xe2c077830907ce 0x64424680e1054a 0xe2c3d4800e81df)))) (q (q (q (w 0xe04404422185ca 0xdb407782218442 0x2141af81911006 0x25c15040ef82e6) (w 0x2541c5801307ce 0x25e0b9800b0526 0x25c07783ed1011 0x3be0b98220812f)) (q (w 0x3bc35c811f02d5 0x25c05888070976 0x3bc08a819081df 0x2141af80970162) (w 0x2161af836f02e6 0x25e27c8055070d 0x180437e827d0105 0x20e3d280970c2a))) (q (q (w 0x180c30b81b10e15 0x612041c0830d0a 0x27c2558083087e 0x87c1af80c501ae) (w 0x103c1e580110476 0xf04009838b012a 0x20e04283c9078e 0x25e38084f90dfd)) (q (w 0x98c10f83c90106 0x2141e383c10026 0x99c028408386be 0x25a028c36b05f2) (w 0x98c21d80850792 0x8a42a5409786be 0x1e8427c866500aa 0x9f416640b18f4a))))) (q (q (q (q (w 0x1a1437d86170cc6 0x2141e4843f0162 0xe2c06284330876 0x25c1af809f0986) (w 0x14438c8302812f 0x1ed2028c2df06be 0x25c08680510792 0x214041834f07d6)) (q (w 0x25c08680510c9e 0x10ec1a78083010a 0x61c327409787d6 0x11ac197804700a2) (w 0xd3c0418085012e 0xb7c1f5838b0876 0x1440fc832c80a3 0xf241e083c70876))) (q (q (w 0xf3414e4051810a 0x6a40c840838786 0x1372042c4910932 0x1443fd855d101a) (w 0x1441d1868c812f 0x7da04fc4290d32 0x3a404940b18922 0x35e28186e08127)) (q (w 0x197c09d819d0dd5 0x7c0b740ef8cfe 0xbc37540ef81de 0x4ee19f82e0821b) (w 0x56610d81590cfd 0x4ea0b5c0bf0dd5 0x1f1c073405d80ba 0xbb209dc0d302c6)))) (q (q (q (w 0x5be25d81a3045a 0x5ce1f083e505f5 0x5be214830502dd 0x1d220c2c25d09e1) (w 0xff41c14187879a 0x13b4278848d092a 0x68e0c682988323 0x2c17c843f00c9)) (q (w 0xb7c090804905a2 0x6a602880590676 0xbe2002c0050119 0x2c21c8065082a) (w 0x46c00280490352 0xb7c19d838b0242 0x2e108845d00b2 0x1c3413e872901a1))) (q (q (w 0x7a425986dd0e4a 0x139c00883b080cb 0x46c00281910092 0xb7c19d838b1002) (w 0x1842024c00b0422 0x15943878379073a 0x131c2a08065042e 0x13c43908245039e)) (q (w 0x12402c811b079a 0xfe4028800b0ac6 0x126018800b851a 0x124194802f027d) (w 0xca421e82fd0016 0x432024c00b0092 0xa4424684c70016 0x2c01880490792))))))) (q (q (q (q (q (q (w 0x10f4018810c8093 0xbc07740318016 0xc4024800b0422 0x2c16d83128017) (w 0xc61e4830f07d6 0x2c0cc802f0431 0x3ca024c0310652 0xc400580490e66)) (q (w 0x16639986fa8093 0xc4032c00b01e5 0xe3c399813e811b 0x1ccc1ca86d081a3) (w 0x346046803101a2 0x10f432d817d0d8d 0x23406884290d7e 0x126018800b0092))) (q (q (w 0xe7435f408d8746 0xc4024808d01a3 0x10a42cd40318016 0x4fc37540498b9a) (w 0xf9c2e6408d805e 0x11f43df806281df 0x7f40db812d08ba 0x1edc13281d90b9a)) (q (w 0xd7c04b807507aa 0x193c26980650aba 0x1ccc04680310016 0x340704065811a) (w 0x11d403184cf0022 0xa5c23e8443084a 0x1174278834b0236 0x131429f4063879a)))) (q (q (q (w 0x1d6032800b01a2 0x19c23e81bf0581 0x18c127852b0326 0xa5c0fe8183034a) (w 0x2dc090825904ca 0xd7c04b87b707aa 0x109c0ce84dd0aba 0x1d41b483c9005e)) (q (w 0x2c1088065098a 0x14fc35f40318062 0x18e00583b30e66 0x2c22e82070349) (w 0xa4424a81cf0ff6 0xc603180310792 0x2c01887330255 0x18c1cd86c080c7))) (q (q (w 0x2e0058031071e 0x10ec36082db0725 0x7a031c0d70063 0x1b840318691073e) (w 0x15ec11540318062 0x126072804880c7 0x1960a085670aad 0x19e1e883c5001d)) (q (w 0xd7c40881ab0539 0x19dc277407585ca 0x140437b408d8cce 0xf3c22f8184816f) (w 0x1d42ae86c281a3 0xd7c025838302b6 0xfd415186308097 0x35e27f859c80eb))))) (q (q (q (q (w 0x386028839d0b0d 0x1ccc35c83a10b3a 0x10c409a82ce81cb 0xe542be410d8852) (w 0x4d61cb8596825b 0x4d4327801f02b9 0xa942cb812d05de 0x4fe399864e826b)) (q (w 0x1662070c2a501c2 0xbda0adc0270016 0x38415284db021a 0x1ccc28086b881c3) (w 0x384329815b0c52 0x164409a80e1854a 0x3860708597005e 0x165c152813f01ae))) (q (q (w 0xbc2828590821b 0x3842ce801f0d72 0x18a209ac2ef021a 0x167415281350a06) (w 0xe5408640e181c2 0x65a070c0e10afa 0xe7c2ce410d887a 0x18ca09ac0e109ba)) (q (w 0x165a09ac13501ca 0x4d609a815d805e 0xe3c2cb81ad027d 0x4d62c881350b0e) (w 0x56c2ce843d03a9 0x1dc209fc591026a 0xbc11a8039017a 0x56c2ce80e10262)))) (q (q (q (w 0x77207bc0f7032e 0x3dc00a85f104ca 0x164409f863701c2 0xe6c00f4015826a) (w 0x167400a84ff0c9e 0x562c8813502b6 0x35e2c8815b01ad 0x35c2e6873302b9)) (q (w 0x5417f83070606 0x142435c40d78b22 0x4c6017859081ef 0x13742ce873301ed) (w 0x164407080d70b12 0xb2070c1310b2e 0xbfc18380e101ca 0x65a016c0150606))) (q (q (w 0xb432140e5887e 0x5418382ff0606 0xb607085870736 0x52070c02f0061) (w 0x13fc05f40158022 0x36e1f980da817f 0xb1a07bc1af022d 0x111422b41178676)) (q (w 0x26604d80988263 0x149a04dc44708e1 0x12840cd4135888a 0x56e0ef8196827f) (w 0x65a0aec1e3032d 0x10b40cb417d886a 0x6160f281968307 0x65a0c8c1d7032d)))))) (q (q (q (q (q (w 0x5e40ab414f829e 0xb627c802c82af 0x4b20bcc395003d 0x165a096c6b90876) (w 0x4b635c812d0e66 0x2a42e5402d805a 0x186c1d841978c06 0x193c2e7805f0dfe)) (q (w 0x35a02fc4330df6 0xbe404a80290086 0x17c0a582ad0ee2 0x64a014c1410e16) (w 0x1f6202fc15b0322 0xfac0774095851a 0x1d143e9827a81af 0x1a5a077c35f07a6))) (q (q (w 0x9c401d409f813e 0x10ac378403b8042 0xee377849d0076 0x1eaa0adc7ef0f55) (w 0x1b820c9c2e50086 0xe741c786f70e66 0x66e16487708333 0x67639983950dc1)) (q (w 0x4920d4c693003e 0x19c094805d01b6 0xa9c246829b0522 0xa540e78301005a) (w 0xc1419e808080bb 0x1c4403a8125031a 0xb402e804b0326 0x3dc40883010532)))) (q (q (q (w 0xd7c31f82a7039e 0x6543618433052a 0xe8c08083970dc2 0x1bdc0cc86d30d26) (w 0xac0ca404b8352 0xae177801f0dee 0xac340803b01c9 0xbbc00f86f70866)) (q (w 0x1bda015c04b0d26 0xac36183a3033a 0x1874097812c8057 0x1ccc082802a8077) (w 0x56a015c02b016e 0x1143d5404b86be 0x9240f540438086 0x11540a2840c808b))) (q (q (w 0xc9c026405d8946 0x1c0068014809b 0x11f40c18478802b 0x1d627f802a80cf) (w 0x2400780130059 0x3e1e683c30013 0x1a3c00580270cf9 0x11f405a805e8027)) (q (w 0x206026838280bf 0x140403a839d0025 0xb4021808a8027 0x63c0dd80c30246) (w 0x135c02f84790386 0x1c8427583ed01fe 0x14ac12781b90636 0x25c00d82c5034a))))) (q (q (q (q (w 0xd7c26d8015098a 0x157402883c905ae 0x68400983d509ba 0x27a00ac075005e) (w 0x4c00a841b0a02 0x5603a802f0342 0x2c01383a30cf5 0x6840098051002a)) (q (w 0x11f2009c075005e 0x3c200ac34b08c2 0x1e7202fc1fb017a 0x4c3cf409f8026) (w 0xe7404f40138746 0x27c02881c0813f 0x156a009c01300ea 0x3401640758af2))) (q (q (w 0xafa003c011000e 0xaac04c400d86fe 0x97c40882410012 0x6dc0fe80bd0096) (w 0x3fc04b401186be 0x1bdc36e809985ae 0x1ccc2f785030e66 0x1bec15e86cc813f)) (q (w 0xc7c2b481410736 0x9142f5810303a2 0x1d2c22e834b023a 0x6c30b85cd04e6) (w 0x2de056811507aa 0x2dc072839b0d99 0x140c37b83b9016f 0x1ccc2f78733013e)))) (w 0x2f63bf8238813f 0x1cbc2ae82bf01e5 0x1fd4390822706fe 0x6dc0d708ba)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,100066162565253),(3,163),(4,14631420108),(5,139103321989175),(6,67405547466815706261233797),(7,139103322218702),(8,42041825408979379715920224551032619061),(9,121),(10,1071980420131061933),(12,35062649252999981638787113),(13,123709823836367),(15,16711688264),(16,35062649253002180662042665),(18,128450877253388956818538501),(19,139103321989303),(20,17878706138859364574643868486371712846846632704835540530667561),(21,1835104),(22,9798992004),(23,2072663),(24,139104932773974),(28,1026874047126208553),(29,4990005141097255842349015601545336),(30,13134604257418516668484),(31,7261909810680282505964770405498952),(32,129659876868988179732037639),(33,1108003720128438407),(34,11363757363134139375636),(36,567044548113797287115416862822),(37,74357424376964631934189702),(38,129756265242800),(39,1333122117302255623),(40,123709488275657),(41,126034243265919892595023877),(42,3800484172986658922518),(44,125358754955364),(46,13134644785966536368173),(47,64382863883806373038817333),(49,64986884071752070709035060),(50,30527590793275403088855048),(51,8707800064774911672360),(56,126038634221539773659914281),(57,139103523487844),(58,15975344272682642645023),(62,8412674679794329354372),(64,74357645769419814023585968),(65,76472860120872193237770402),(66,557138004968402315688916795444),(70,76473708635065839055765624),(71,695793636376379212890335068222),(73,1062177338530972410665328869395),(74,16643792961),(75,1139534415213011132),(76,1139534415213011101),(77,33551455035463848864268334),(78,1491011),(79,7932807082813543686197),(84,1116978477548609557),(85,66498779337621698667257909),(87,1031441424602669108),(88,135800693096500),(89,117107988783156),(90,1117019166727536681),(91,42041865961419186626155048321906384949),(92,1013428127953821748),(93,117107988668468),(94,7084410015747748888629),(95,16643792983),(96,69823399142073764716929186),(97,1026937826451808308),(100,51343824924000027349897171035970936870),(104,1139534412393979956),(106,623986766683903410619867693206),(107,9150598493086072537208),(109,42041865961420093505248447298754715768),(112,16980582614),(113,16644735073),(114,1646632),(119,626472621212277855036726550648),(121,136353670561912),(122,292182261315754679271159971862),(134,2039848),(137,762646327728140965562447994921),(139,8781663607213298098318),(147,419247152002633912475140212974032112369668),(149,16644636757),(152,4021840609816753848364),(153,9076667379610442629270),(154,32946918338680239438708780),(155,1135037413527748797),(157,31133049836269897246736392),(159,1032479775422553786822154231825),(163,7181353014),(164,732948758531360015135107252228),(165,13134545706772720951337),(166,122060220711091),(167,90718635196456),(168,1031430429486719028),(169,1108007568553976006),(170,262463238002875734110222065670),(171,1026915284114505769),(172,117659959279639),(174,12953460776),(178,16711680064),(180,49183504813245866964854251157456994308),(181,136353804124257),(182,120960574332980),(183,1121520016971981000),(185,15053020597939398524959),(186,1040435979809603719),(187,136902620020800),(188,16711688279),(190,1876008),(192,36890437856142376339599390108207595528),(193,1892392),(194,11879456808),(195,139103322087612),(196,1769972931565568044),(197,76171403447234030657413276),(199,864795044049289269),(200,11879702568),(203,5760818392849094546946796638666783),(205,1031442526463230085),(209,7121289989249203282078),(210,76472970819349935096955080),(217,103366039732276),(218,1139531663682060340),(220,139103322226893),(222,1107986125392363572),(229,14610298719827592028177),(230,14905446628855839596585),(233,136903559790678),(243,8449599697538193727694),(246,169876023050248),(247,1878034033922203674),(249,12282388532),(250,12550823988),(251,97867541938228),(254,85771907293237),(255,1387141674136010772),(256,116556286443604),(258,1135037413527888044),(260,103366039601204),(261,106115557072948),(262,846774597487591476),(263,9298010295745312423989),(265,125732085710601214736392230),(266,7859209280796557885492),(270,108505151017481638055821334),(273,104465886920854),(278,1108009218089869447),(280,136347495620673),(281,10478164997471759212564),(283,26125523844275107789719531484160421034704033202193),(286,136352327729239),(287,136347764326487),(289,103366039478324),(291,10920936402533539455012),(295,1026935627428962436),(299,869298643609600052),(301,1139514621251829812),(302,139100905775156),(303,1108003719927685270),(304,103366375276596),(305,1040455223410835663),(308,97868145918004),(309,69520909401230075711832237),(310,74961333785319406343454750),(314,74961702855364405498650744),(316,1387177408263913501),(320,103366375145524),(321,139101979516980),(322,1139548159778988084),(323,1013427027905249413),(324,139102985756733),(325,1108009218089869462),(329,120960574447668),(334,8043748802220925706402),(335,17614360255194815450199064448174727207),(340,89770933429067899971493926),(343,126035128835749417312296977),(344,139102919499976),(348,7859249834636969386117),(357,11363464594522804396052),(363,1139534415213011092),(365,139104932864213),(366,12027664488512367419398),(369,1040453574143418569),(371,1787965338030366724),(373,549710364806472495737670254724),(377,389300641935207681905832873525591345864708),(390,2150128559605231334346751075393563),(394,108207937653510898394652755),(396,3984960646211910934569),(401,13208332683068297371689),(402,130568047225458517709733902),(406,9150598491986426708088),(410,123709958094929),(418,11363757332347545362452),(426,1387177408264028189),(427,38365811920806453636391324482660539411576364630033),(430,386578382959305066761281567924922548912145),(435,16913473660),(444,170427993727007),(450,122060220711062),(453,1013428127551529110),(460,74357129229057802106028178),(466,126035128804232467466305562),(469,33551491928950896100589612),(470,117660630098006),(474,16912449656),(490,139103322202327),(504,9150589481488032718968),(520,13134536697925339521029),(535,3991994022093203357795497823711395735712972804),(544,1751936540138848260),(556,1639378441399271468),(566,1823994134176776196),(575,31133566412661804285370376),(604,1842030525603495980),(606,2039991),(622,1139534415213011140),(646,170427993604127),(649,106115355779234),(653,1022632168554671294810721402902),(656,3514653),(657,3547445),(660,3350797),(661,1067478469435760772),(662,3481873),(663,3383583),(666,3449113),(668,3514649),(669,3547417),(670,3416349),(671,16644735049),(673,3514655),(674,136352327770232),(680,3481897),(685,11437445230550092947487),(686,1139534415213011077),(701,869299743725289634),(711,3481929),(713,93091014645392451370721300),(719,900805693085909013),(724,3416421),(725,309521885785527021147976441885),(726,3481957),(728,13134604257418516668452),(731,3481959),(738,124826092412252981700476978),(744,3416445),(748,15237560108917197619262),(750,136903425425480),(759,138555109081153),(762,693321383702533154823171391508),(770,1062963875161702575),(772,1117016413183123576),(785,1261030437128667153),(794,15503130696),(796,136347495743560),(819,9335169515514951745656),(820,108203214751036998244818985),(836,16644636759),(845,116011228913830),(849,1139527817807634633),(853,626472621212277855036726567032),(854,1117002668415320073),(903,3383607),(907,3383679),(912,139104798736604),(913,13208400242012121243718),(914,1116958684728524830),(919,9150553435095270719608),(921,2040023),(923,138555109081185),(927,120960709206164),(931,3416373),(933,139101979771037),(938,3383655),(948,138551351017569),(950,1108007568553975958),(952,118211795779732),(954,1333105625097642022),(956,954848893044170884),(958,1117016415599001628),(961,1108009218089869510),(964,109960826789897),(966,1107994922022486151),(968,74961702720203633743077461),(969,13208620922792378687586),(981,1108003720128938134),(982,13208400242012121243686),(1003,74961333834901890245099640),(1004,16644571233),(1007,16644636769),(1019,120960709206212),(1025,120960574963845),(1028,123709958095049),(1032,1139528917520589001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676202,get4 s2676202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7fc073817b051d 0x1c3c3a385390afe 0xde406685730aee 0x9cc09180db0d0a) (w 0x93430b8187017a 0x180c05385ef01ae 0x19a05ec28d07da 0x63c05e8123030a)) (q (w 0x17bc1a5845d030e 0xa341f583ed01ae 0x2f600d800880cf 0x17bc06dc1b907aa) (w 0x140c37b809f00ce 0xdba04fc3b90e66 0x12bc06440ab8156 0xa2400c40c982c6))) (q (q (w 0xb2a00cc4a70632 0x30400840f184a2 0x4639f836d1006 0x30639983fb0ded) (w 0x1c261835f0021 0x1d1c07c82028023 0x33413e857301ea 0x29c0f484b306f2)) (q (w 0x2c013868481eb 0xf9c1f581e6804f 0x2ac0fe82ea81ef 0x1c1af880306de) (w 0xef436e801b0157 0x9c38583b90c06 0x47c04f86990182 0xbbc04f86990182)))) (q (q (q (w 0xeac2d4805c81f3 0x83c073822f0a66 0x15ec06a8299018a 0x100c185846b002a) (w 0xbc43914015800e 0x14c42d487550816 0x1e3202ec4030a66 0x12c3d5800300be)) (q (w 0x17407380c50097 0x1a1426184df002a 0x57425186b701ea 0x185c1dd80a707b6) (w 0x1b7409086ad07da 0x9c3858603077a 0x1bec37f84af05de 0x30407c80d702fa))) (q (q (w 0x12a00ac09f0d32 0x60c00a404b8986 0x30404f8699023e 0x1443c886dc802b) (w 0x2d202ec0270e16 0x17e00d80ab01ee 0x5a403482b30049 0x15ac07380c70196)) (q (w 0x1c413c85330a9e 0x3dc07a86fb0282 0x17c20d80ab07b6 0x48400d86170bd6) (w 0x29c12986dd0236 0x1adc1dc8603077a 0x16c013870b0946 0x1a6402e86cd002a))))) (q (q (q (q (w 0x1a6408f80c1013e 0x5639980c1013e 0x6e37b80e50fbd 0x1a1417180210dfd) (w 0x1bec25386ab07e2 0x199a010c8110866 0x1a14261801104be 0x961af80c5019a)) (q (w 0xa7412f82b90e5d 0x130c00883c50cce 0x10ac37f80550d0a 0x39c02b85eb06a6) (w 0x15621586fe8023 0x3bc1e986850032 0x15200cc4330df6 0x23416f833d0052))) (q (q (w 0x1d1c2d481ff048a 0x1bec0a084a70a66 0x9400884db0866 0x6c35180210c2e) (w 0x1bec1af8603014e 0x1bdc3ef80e30866 0x222008c0070d32 0x39c17381090396)) (q (w 0x86075805700d2 0x25437b80110e6d 0x1f7c37b40118dee 0x38c00c8736804b) (w 0x1bdc00d8011004a 0x29c0f683448023 0xa2c004401984a6 0x1c12b40298716)))) (q (q (q (w 0x176003825a80ab 0xa7202fc0070a25 0x1c10a4071800e 0x23600381b48113) (w 0x18a041c0070105 0x1c01d4063800e 0x660668018800f 0x1c3c1fc83790e49)) (q (w 0x1c2c0f483550aca 0x1df40088699004e 0x12a01dc0110d32 0xcb419a404b8306) (w 0x1144204804d05ea 0x17442c781ff09c6 0x1bec29985370e8e 0x314169817d01ce))) (q (q (w 0x128c00a876d02a6 0x29c26186cd02ba 0x1a1408f860304a6 0x1ab4013870b0076) (w 0x13600886990242 0x49c16a83370649 0x9fc085806b061a 0xd5c07d80fd09ea)) (q (w 0x14d429e874700a6 0x128c07385330a76 0x12a029c253014e 0xc2c37d8053018a) (w 0xf6c13a80d701ee 0x185c2f586ad009a 0x1c0c00a811b0242 0x47c30186cd0d6e)))))) (q (q (q (q (q (w 0x1c2c265803b0d0a 0x14fc0088699004e 0x180a01dc0e50d9a 0x46c30b811f0032) (w 0x4434c80270e16 0x6601d805b0d0a 0x4d413f83e505e5 0x3b4034806d0262)) (q (w 0x3f4078804509c6 0x1d1c2e8852f01f6 0x39c29985310a7a 0x132c12980a70946) (w 0x1db413a80f6808b 0x542038045018a 0x9c38586b70e06 0x64261803b00b6))) (q (q (w 0x4842f5811b0c2e 0x4434c811f0c06 0x3f404380208033 0x14b429c852101f6) (w 0x19413c856b0ada 0x94c053805b0282 0x8400c86fa8043 0x185c08f85eb0c06)) (q (w 0x1c0c00a811b0242 0x1a64013870b0d6e 0x14fc366803b0022 0x8621980198d9a) (w 0x12bc1d5801d085d 0x114c31c814b0806 0x5426584e308aa 0xbbc25186b70e06)))) (q (q (q (w 0x9c385860304a6 0x65c07580e90df6 0x14842eb80fb01fa 0x15b429187550b5a) (w 0x50413c85650ad6 0x180c12980210df6 0xec013870b002a 0x2b434c811b0c2e)) (q (w 0x4400c80510dba 0x660088699023e 0x761e480f701b5 0x8638584fd0031) (w 0x641e4806701b5 0xee07980210022 0xf3c04c80b70db9 0x17bc01d80190022))) (q (q (w 0x116072803b8032 0x1ba025c4330075 0x110429480910c46 0x67c22c85bb0b7e) (w 0x13c2d882b5056e 0x1adc21586ff0296 0x3f40a080ad0952 0x16b429c852101f6)) (q (w 0x164c2b5856d0aa2 0x5426d804b0df6 0xec02886dd015a 0x180c12680450022) (w 0x2da00ac0210032 0x14436e8019079e 0x17bc008803b002a 0xf1c00440118032))))) (q (q (q (q (w 0x4200ac3eb01ee 0x660b580118e66 0x44010c23f0dd5 0x41c05f87248077) (w 0x1a22022c0110dd6 0x44375804b81ca 0x13e29c85f4809b 0x1340a082790ada)) (q (w 0x47c37d8603014e 0x9c38586890866 0x185c06780190dee 0x443758699008a) (w 0x6427e803a8033 0xf7c07683a48033 0x11601886ec8077 0x1b0434880c90225))) (q (q (w 0x10a400886e70dca 0x136108809d0032 0x62029c4bd0cfd 0x13f40224065821a) (w 0x10ec0268052808b 0x11403280190022 0xe54008c0110032 0x7c21d868c808b)) (q (w 0x140c026c019008a 0xb6c21d86c280a7 0x13f41c783670bba 0x44026804500a6) (w 0xd3400440118032 0x4600980108033 0x202022c3c901b5 0x26004813707d6)))) (q (q (q (w 0x13606e84c30051 0x14e00987330e15 0x1bda032c0bb0335 0x14c00987d9003a) (w 0x9c012401d8862 0x4c029801d0866 0x4c010401d8e66 0x13ec00ec431003a)) (q (w 0xd6c1dd803a8043 0xe1404480b0804b 0x19201dc0110eda 0x8437b40538022) (w 0x1db4145801480cb 0x1bdc283801c802b 0x180c05c806480cf 0x102032c0110026))) (q (q (w 0x1524220807705b2 0x39c05180a50292 0x15d42bb85510a72 0x185c2f580cd0a1a) (w 0x84404e811b0242 0x1a64008816300b6 0x7420386cd09fa 0x1bdc032843302fa)) (q (w 0x7600986eb0042 0xdbc11680890f05 0x12fc131832d0092 0x8437b801d0dfe) (w 0x4400986eb06be 0xb200ec4330d12 0x5402980d901be 0x1a1437580670986))))))) (q (q (q (q (q (q (w 0x1cba00ac013003a 0x1a640a88133015e 0x7cc37584c3002a 0x4400e80130d0a) (w 0x5621884330d12 0x6ca00ec70f0a35 0x440fb40218022 0x12600882088083)) (q (w 0x832029c0110415 0x4405940658022 0x1a600880ba80cf 0x7d2035c01103e5) (w 0x4412e406d8022 0x156008805480df 0x17203bc01104d1 0x440de405d8022))) (q (q (w 0x21e008826c8103 0xa02044c01104c1 0x4414140918022 0x27e00880c2812b) (w 0xa12052c0110485 0x4404640a78022 0x2ae00880b8811b 0xe2056c0110525)) (q (w 0x440b640398022 0x2160088084815f 0x342031c01100c5 0x440a740b18022) (w 0x1b74219812a8023 0x5621880150026 0x1bfa059c0eb03dd 0x74c37540b58e66)))) (q (q (q (w 0x22c1a18018816f 0x19c034802c8033 0x1a4008804080cf 0x95412584b88023) (w 0x1bdc01c801a8117 0x6e08680150026 0xac00d80150071 0x38201cc0bf0037)) (q (w 0xe43b4801b06ee 0x1dc0ab40b989f6 0x7c1ca801a80ef 0x1bf200dc0b90072) (w 0xaa01cc01500e6 0x4c02c401b8036 0xe2015c0150dc6 0xe627e802b06ee))) (q (q (w 0xac01c81790d29 0xae00a80130df6 0x3c27483410c09 0x25405e403980ba) (w 0x16621d816f079e 0xe602e81db0071 0x602039c2a908fd 0x14c0d1409583a2)) (q (w 0xd7c04f839880a7 0x6e402640b9802a 0x1c840218018809b 0x19c091819100fe) (w 0xac402e852b0636 0x137416b83c9034a 0xd7c05580970aba 0x41c29f801501ca))))) (q (q (q (q (w 0x1ccc07286cd0016 0x11429f40bb876a 0x1b3405d861707da 0x2ee1da873301ca) (w 0x1bc3a580d71011 0x1de41c240bd879e 0x2140388049014a 0xf54028818701ae)) (q (w 0x2161da843b017a 0x58c235821d0f59 0x10ac22e86ff08fa 0x76c40483db01ae) (w 0x48c042805d0072 0x84421d834f017a 0x6c1da800b0966 0x2fe0ab8020810b))) (q (q (w 0x2c40538497014a 0x62037c01500de 0x1c84021807f03b6 0x14ac18d80670246) (w 0xb5c1e481a500ba 0xd7c04b855d09ba 0x73200cc01507aa 0x28c23681550166)) (q (w 0x39c0a181c905b2 0x14e412387750cd2 0x15d42bb85510b6e 0x156c0b1805b0ae6) (w 0x80436c86bf0bf6 0x9c4108809d0966 0xd640494043819a 0xb742c5800103e2)))) (q (q (q (w 0xc8c33480e7006e 0x16a42db85390822 0x156c2b985750aee 0x17e42cf86c70806) (w 0x274095839b0852 0x6402180cd0422 0x2c08380cd010a 0x12cc13880bb00de)) (q (w 0x45a000c01b076a 0x294088805d08ee 0x20c3eb838b029a 0xfb440481b9001e) (w 0xde1da843b0c2e 0x64307839b0c21 0x1cc3ba4043876a 0x16c08c85e703a2))) (q (q (w 0xfb410086bf02c6 0x1e2404a85e480bb 0x10a4363811902c6 0x1741f6812b0736) (w 0xdc02183ed008a 0x9c405d806f0002 0x4c1da800b0056 0x59434c40018036)) (q (w 0xed40058001006f 0x232000c01b0026 0x130c1c5800f0102 0xd401980648017) (w 0xd3c0c3807105f2 0x3406b400f87aa 0x18400780391012 0x2f4091800b0e5e)))))) (q (q (q (q (q (w 0x2e03583b50876 0x1a1400583ed0099 0x3ca005c3b50876 0x19f2006c09900b2) (w 0x3cc25e867b0736 0xed40068019001f 0x3600d828d0016 0x341f68045001d)) (q (w 0x6c1da828d0016 0xdc39980268017 0x4c1da80010016 0xc437540018036) (w 0x600983b50002 0x2a42ad804f0aed 0x33402886dd023e 0x2d2005c11b0c2e))) (q (q (w 0x9f4072800b0c6a 0x13f434c811b0c2e 0x2005c01b05de 0xf6c2ec400d89fa) (w 0x11f4200853108d6 0x284295824f01ce 0xd7c3fb836f015e 0xd72007c0150036)) (q (w 0x74206816709c2 0x14cc298853d0b52 0x84050813901ce 0x100c008805500fa) (w 0x1bfc248846b08ee 0xc8413180b908fa 0xcb413a820507fe 0x17ac356800f0772)))) (q (q (q (w 0x132c26d835f0242 0x1c0c04e84b30942 0x334108815d00a6 0x185c08f860304fa) (w 0x14fc00a801b0236 0x1e404d400f8d9a 0x43c01e84f700f6 0xf6c2d4852f0e2e)) (q (w 0x39c20085330a62 0x200c15680a1049e 0xeec26f87f706de 0x128426583b9077e) (w 0x84404e84b30056 0x6c1af827d019a 0x22c1ae4011802a 0x14341f2817302be))) (q (q (w 0x14f4157870f06ae 0x39c29985310a6a 0x33402d8211013a 0x1401d401984fa) (w 0x1f413a80350006 0x64050836f0ee2 0x48430185eb0022 0x1c0c108835f0156)) (q (w 0xac007805b0036 0x14fc00a86170d9a 0x2c366800d0d32 0x1a6408d80130002) (w 0x1ccc009801b001a 0x4304801a8007 0x78413540058026 0x130c03180290102))))) (q (q (q (q (w 0x2e00d842b069e 0x17142c582330311 0x107c18a803f02c2 0x12bc1ed84f307ca) (w 0x1e4c112400d8eaa 0x34179826f09ea 0x14c429e852f0eaa 0x1cbc31180170a66)) (q (w 0x16ac2f5800b018a 0x1a64072818b0242 0xef4257840309fa 0x10ac36e86ff0152) (w 0x136c00d82ef00a2 0x1ac35b84a10996 0x22005c6030986 0x2bc14382970782))) (q (q (w 0x27c00380a500d2 0x13f434c853f06be 0x130c002800b0d9a 0x6c342861700d6) (w 0x426d80130056 0x1ccc00a8003028e 0x41c0438544800b 0x4c00180050e66)) (q (w 0x46c1d640038002 0x4e40508040800b 0x154429c817f01ce 0x16c24885750aee) (w 0x43426381630ab6 0x9f427e8691003e 0x2dc000861302b2 0x4c37584bd0cfe)))) (q (q (q (w 0x6c00080050006 0xbc1da40018006 0xe000801309fa 0x8c2002c04b0001) (w 0xbca003c0010026 0x150c01e85b10046 0x84c2bb85a9027e 0x1bfc20181630ab6)) (q (w 0x1c0c23e842b08a2 0x2625080d30d6e 0xa5c03680af017d 0x2e00a805f03c2) (w 0x14ec1b780a10c45 0x13dc1fb85df06c2 0x2c004846b0662 0x12c41bb802b1012))) (q (q (w 0x9c38584cb01a6 0x1a1413e800107c6 0xd3c002811f0c06 0x6c30b81210bd6) (w 0x3600980070d32 0x12437f80a10275 0x17c14b842b00da 0x15c3858009038e)) (q (w 0x1bfc03a85de8013 0x24235847309ee 0x12c4015800d065a 0xf8c013870b0996) (w 0x180c342827d0002 0x17ac1a78005023e 0x1a6400d86170242 0x43448013000e)))))))) (q (q (q (q (w 0x241c786dc8013 0x1a6408d80130002 0x1e009801b000e 0x2600a80770081) (w 0x1bfc2d8813d046d 0x11ac23e842b08a2 0x16a4297871709ee 0x28431185330a62)) (q (w 0x12c4057800b0012 0x33c1f186b70e06 0x9c38584a10996 0x1b7409085eb0056) (w 0x8f408f8603071e 0x185c003800500d6 0x4344834f0026 0x4dc302400d8036))) (q (q (w 0x3e00a8055052e 0x7840d3808f0c45 0x24405281570142 0xf1c196800f0112) (w 0x33c1f184b1001a 0x17ac013870b0996 0x8f41c786dd0242 0x185c003800500d6)) (q (w 0x4344834f0026 0x1c8a006c0150036 0x11ac229841f053e 0x11c15681c5007a) (w 0x16a4012875506da 0x14c434d8223027e 0x188c0b884030a66 0x5d405080550dfe)))) (q (q (q (w 0x2c01680090532 0x1ac38180ad015e 0x55a004c4a1019e 0x224052829903c2) (w 0x241e3832d001e 0xd3c006826f04ee 0x1c2c258802b0d12 0x1b7409085eb004e)) (q (w 0x8f408f8603071e 0x6c003800500d6 0x5400980010c2e 0x17bc0178000800b) (w 0x6c002811b0d32 0x1e21d80058026 0x4003839502ed 0x3000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h63 h64 h80 h92 h116 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676202 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1310 u28 28),(R (R Z2482 u108 108) u128 128),Z3953⟩,⟨Z333,Z1580,(R u57 Z2921 57),Z4056⟩,⟨(R u80 Z710 80),(R u101 Z1891 101),(R u64 (R u63 Z3271 63) 64),Z4152⟩,⟨(R (R Z1014 u28 28) u52 52),Z2215,Z3615,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z44 1),Z1384,(R Z2618 u52 52),Z3984⟩,⟨Z459,(R u37 (R u1 Z1677 1) 37),(R u57 Z2951 57),Z4081⟩,⟨(R u80 Z823 80),Z1958,Z3337,(R u80 Z823 80)⟩,⟨Z1102,(R u44 (R u12 Z2242 12) 44),Z3735,Z1102⟩⟩,⟨⟨Z113,(R u85 Z1493 85),(R u116 Z2693 116),Z4001⟩,⟨(R Z508 u76 76),Z1752,(R u121 Z3040 121),Z4104⟩,⟨Z898,(R u120 Z2045 120),Z3456,Z898⟩,⟨(R u85 Z1170 85),Z2356,Z3820,(R u85 Z1170 85)⟩⟩,⟨⟨Z180,Z1539,(R u120 Z2795 120),Z4025⟩,⟨(R Z559 u76 76),Z1798,(R u64 Z3173 64),Z4124⟩,⟨Z943,(R u121 Z2096 121),Z3528,Z943⟩,⟨(R u120 Z1223 120),(R u63 Z2398 63),Z3899,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1336 u92 92) u122 122),Z2560,Z3965⟩,⟨(R Z378 u16 16),(R Z1603 u127 127),(R u57 Z2927 57),Z4065⟩,⟨Z735,(R u101 (R Z1904 u69 69) 101),(R u64 Z3283 64),Z4159⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2220 u108 108),Z3639,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1391 u92 92),(R u120 (R u116 Z2678 116) 120),Z3988⟩,⟨(R u12 Z472 12),(R u101 (R u65 Z1703 65) 101),(R u57 Z2956 57),Z4085⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z3380,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),(R u101 Z2310 101),Z3776,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1507,(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R u12 Z515 12),Z1758,Z3105,Z4108⟩,⟨Z908,Z2050,Z3488,Z908⟩,⟨Z1187,Z2367,Z3854,Z1187⟩⟩,⟨⟨Z258,Z1545,Z2804,Z4037⟩,⟨Z619,Z1809,Z3204,Z4128⟩,⟨Z962,Z2117,Z3566,Z962⟩,⟨(R u57 Z1239 57),Z2412,Z3908,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,(R Z2565 u52 52),Z3970⟩,⟨(R u1 Z417 1),Z1634,(R u121 Z2938 121),Z4069⟩,⟨(R u80 Z755 80),(R u101 Z1932 101),Z3321,(R u80 Z755 80)⟩,⟨(R u85 Z1069 85),(R u44 (R u12 Z2230 12) 44),Z3661,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u120 (R u116 Z2684 116) 120),Z3993⟩,⟨Z492,Z1726,(R u63 (R u57 Z3011 57) 63),Z4090⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),Z3432,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3784,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1518,Z2753,Z4013⟩,⟨(R u12 Z520 12),Z1763,(R u63 (R u57 Z3118 57) 63),Z4114⟩,⟨Z927,Z2055,Z3512,Z927⟩,⟨Z1199,Z2372,Z3874,Z1199⟩⟩,⟨⟨Z285,(R u63 Z1560 63),(R Z2829 u56 56),Z4041⟩,⟨(R Z666 u69 69),(R u44 Z1820 44),(R (R Z3210 u122 122) u128 128),Z4134⟩,⟨Z979,(R (R Z2167 u108 108) u122 122),Z3572,Z979⟩,⟨(R u57 Z1251 57),Z2421,Z3942,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1365 u28 28),(R Z2592 u122 122),Z3979⟩,⟨(R u65 Z440 65),(R (R Z1654 u92 92) u128 128),(R u121 Z2944 121),Z4076⟩,⟨(R u80 Z812 80),(R u101 Z1937 101),Z3328,(R u80 Z812 80)⟩,⟨(R u21 Z1080 21),(R u44 (R u12 Z2236 12) 44),Z3670,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1475 85),(R u116 Z2689 116),Z3997⟩,⟨Z504,Z1734,(R u57 Z3015 57),Z4098⟩,⟨Z883,Z2024,Z3437,Z883⟩,⟨(R u85 Z1157 85),Z2329,Z3792,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1530,(R Z2777 u56 56),Z4021⟩,⟨Z554,Z1775,(R Z3155 u127 127),Z4118⟩,⟨Z933,(R u57 Z2074 57),Z3519,Z933⟩,⟨(R u120 Z1217 120),Z2380,Z3880,(R u120 Z1217 120)⟩⟩,⟨⟨Z308,Z1570,(R Z2858 u127 127),Z4052⟩,⟨Z681,(R Z1866 u108 108),(R u64 (R u63 Z3265 63) 64),Z4139⟩,⟨Z989,(R u44 Z2179 44),Z3579,Z989⟩,⟨(R u121 Z1274 121),Z2435,Z3949,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1311 u28 28),(R u57 Z2490 57),Z3958⟩,⟨Z345,Z1584,(R u57 Z2922 57),Z4059⟩,⟨(R u80 Z711 80),(R u101 Z1894 101),(R u64 (R u63 Z3274 63) 64),Z4156⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2217 u108 108),Z3616,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1388 u92 92),(R u116 Z2623 116),Z3985⟩,⟨(R u12 Z460 12),(R u37 (R u1 Z1678 1) 37),(R u57 Z2953 57),Z4082⟩,⟨(R u80 (R Z824 u76 76) 80),(R u37 Z1970 37),Z3339,(R u80 (R Z824 u76 76) 80)⟩,⟨(R u85 Z1104 85),(R u44 (R u12 Z2243 12) 44),Z3756,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,(R u116 Z2697 116),Z4003⟩,⟨(R Z511 u76 76),Z1753,(R u121 Z3041 121),Z4105⟩,⟨Z899,(R u120 Z2047 120),Z3460,Z899⟩,⟨(R u85 Z1171 85),Z2358,Z3830,(R u85 Z1171 85)⟩⟩,⟨⟨Z183,Z1541,Z2796,Z4031⟩,⟨(R Z560 u76 76),Z1799,Z3183,Z4125⟩,⟨Z945,(R u121 Z2100 121),Z3545,Z945⟩,⟨(R u120 Z1226 120),(R u63 Z2401 63),Z3905,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1337 u92 92) u122 122),(R Z2562 u52 52),Z3967⟩,⟨Z402,(R Z1605 u127 127),(R u57 Z2929 57),Z4066⟩,⟨Z738,Z1905,Z3317,Z4165⟩,⟨(R u85 Z1060 85),(R Z2221 u108 108),Z3644,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1392 u92 92),(R u120 (R u116 Z2679 116) 120),Z3990⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1704 65) 101),Z2999,Z4086⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),Z3390,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1128,(R u101 Z2311 101),Z3778,Z1128⟩⟩,⟨⟨(R u65 Z129 65),Z1510,(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R u12 Z517 12),Z1759,(R u63 (R u57 Z3106 57) 63),Z4109⟩,⟨Z920,(R u120 Z2051 120),Z3500,Z920⟩,⟨Z1188,Z2368,Z3861,Z1188⟩⟩,⟨⟨Z261,Z1547,Z2806,Z4038⟩,⟨Z621,Z1811,(R (R Z3205 u122 122) u128 128),Z4130⟩,⟨Z967,Z2161,Z3568,Z967⟩,⟨(R u57 Z1242 57),Z2413,Z3915,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1362 u28 28),(R Z2567 u52 52),Z3971⟩,⟨Z429,(R u80 Z1635 80),(R u121 Z2939 121),Z4070⟩,⟨(R u80 Z806 80),(R u101 Z1933 101),Z3322,(R u80 Z806 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 Z2231 44),Z3663,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1452 21),(R u120 (R u116 Z2685 116) 120),Z3994⟩,⟨Z495,Z1728,(R u63 (R u57 Z3012 57) 63),Z4092⟩,⟨(R u85 (R u65 Z868 65) 85),Z2009,Z3433,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),(R u101 Z2320 101),Z3786,(R u21 Z1133 21)⟩⟩,⟨⟨Z154,Z1519,Z2770,Z4014⟩,⟨(R u12 Z522 12),Z1765,(R u57 Z3124 57),Z4115⟩,⟨Z929,(R u120 Z2056 120),Z3514,Z929⟩,⟨(R Z1206 u56 56),Z2374,Z3875,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z295 u69 69),(R u63 Z1563 63),(R u120 Z2838 120),Z4047⟩,⟨(R Z668 u69 69),Z1822,(R u64 (R u63 Z3219 63) 64),Z4135⟩,⟨Z980,(R Z2168 u122 122),Z3574,Z980⟩,⟨(R u121 Z1265 121),Z2426,Z3944,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1366 u28 28),Z2594,Z3981⟩,⟨(R u65 Z441 65),Z1659,(R (R u121 Z2945 121) u122 122),Z4077⟩,⟨(R u80 Z813 80),(R u101 Z1938 101),Z3330,(R u80 Z813 80)⟩,⟨(R u21 Z1081 21),(R u44 (R u12 Z2238 12) 44),Z3672,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1478 85),(R u120 (R u116 Z2690 116) 120),Z3998⟩,⟨Z505,Z1749,(R u121 Z3028 121),Z4099⟩,⟨Z894,Z2042,Z3439,Z894⟩,⟨(R u85 Z1159 85),Z2339,Z3810,(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1533,(R u120 Z2790 120),Z4022⟩,⟨Z556,Z1782,Z3158,Z4119⟩,⟨Z934,(R u57 Z2076 57),Z3521,Z934⟩,⟨(R u120 Z1218 120),Z2382,Z3881,(R u120 Z1218 120)⟩⟩,⟨⟨Z309,(R u63 Z1571 63),(R u120 (R u116 Z2897 116) 120),Z4053⟩,⟨(R Z694 u16 16),(R u37 (R Z1888 u5 5) 37),(R u64 (R u63 Z3267 63) 64),Z4145⟩,⟨Z1001,Z2196,Z3591,Z1001⟩,⟨(R u121 Z1277 121),(R u64 (R u44 Z2447 44) 64),Z3950,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1312 u28 28),Z2537,Z3961⟩,⟨(R Z347 u69 69),Z1585,(R u57 Z2925 57),Z4062⟩,⟨(R u80 Z712 80),(R u101 Z1895 101),(R u64 Z3276 64),Z4157⟩,⟨(R u116 Z1028 116),(R Z2218 u108 108),Z3632,(R u116 Z1028 116)⟩⟩,⟨⟨Z61,(R Z1389 u92 92),(R u116 Z2626 116),Z3986⟩,⟨(R u12 Z470 12),(R u101 (R u65 Z1692 65) 101),(R u57 Z2954 57),Z4083⟩,⟨(R u80 (R Z825 u76 76) 80),Z1983,Z3341,(R u80 (R Z825 u76 76) 80)⟩,⟨(R u85 Z1107 85),Z2299,Z3763,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1500,(R u37 (R u21 Z2710 21) 37),Z4004⟩,⟨Z512,Z1755,Z3052,Z4106⟩,⟨Z901,Z2048,Z3463,Z901⟩,⟨Z1180,Z2361,Z3833,Z1180⟩⟩,⟨⟨(R Z188 u76 76),Z1542,Z2797,Z4032⟩,⟨(R u44 (R u12 Z574 12) 44),Z1800,Z3192,Z4126⟩,⟨Z946,(R u121 Z2102 121),Z3563,Z946⟩,⟨(R u120 Z1227 120),(R u63 Z2402 63),Z3906,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1338 u92 92) u122 122),(R Z2563 u52 52),Z3968⟩,⟨(R u1 Z408 1),Z1606,(R u121 Z2935 121),Z4067⟩,⟨(R Z747 u16 16),(R u37 Z1911 37),Z3318,(R Z747 u16 16)⟩,⟨(R u85 Z1062 85),(R u44 Z2226 44),Z3651,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1393,(R u120 (R u116 Z2680 116) 120),Z3991⟩,⟨(R u12 Z475 12),Z1712,(R u57 Z3003 57),Z4087⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),Z3395,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,(R u101 Z2313 101),Z3780,Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1512,(R u101 (R u85 Z2745 85) 101),Z4011⟩,⟨(R u12 Z518 12),Z1761,(R u57 Z3111 57),Z4111⟩,⟨Z921,(R u120 Z2053 120),Z3508,Z921⟩,⟨Z1193,Z2369,Z3866,Z1193⟩⟩,⟨⟨Z262,Z1551,(R u63 Z2823 63),Z4039⟩,⟨Z622,Z1814,(R (R Z3206 u122 122) u128 128),Z4131⟩,⟨Z970,(R (R Z2164 u108 108) u122 122),Z3569,Z970⟩,⟨(R u57 Z1245 57),Z2415,Z3916,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1363 u28 28),(R u116 Z2579 116),Z3973⟩,⟨(R u65 Z434 65),(R u80 Z1640 80),(R u121 Z2940 121),Z4071⟩,⟨(R u80 Z807 80),(R u101 Z1934 101),Z3325,(R u80 Z807 80)⟩,⟨(R u21 Z1077 21),(R u44 (R u12 Z2232 12) 44),Z3665,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1464 21),(R u120 (R u116 Z2686 116) 120),Z3995⟩,⟨Z502,Z1729,(R u57 Z3013 57),Z4093⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3434,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1144 21),(R u101 Z2322 101),Z3787,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1520,Z2771,Z4019⟩,⟨Z531,Z1772,(R u121 Z3137 121),Z4116⟩,⟨Z930,Z2064,Z3515,Z930⟩,⟨Z1213,Z2375,Z3876,Z1213⟩⟩,⟨⟨(R Z298 u69 69),(R u63 Z1566 63),(R u120 Z2839 120),Z4048⟩,⟨(R Z669 u69 69),(R Z1841 u52 52),(R u64 (R u63 Z3220 63) 64),Z4136⟩,⟨Z982,(R (R Z2169 u108 108) u122 122),Z3577,Z982⟩,⟨(R u121 Z1268 121),(R Z2432 u127 127),Z3947,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1367,(R Z2615 u52 52),Z3982⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2948 57),Z4079⟩,⟨(R u80 Z818 80),(R u101 Z1939 101),Z3331,(R u80 Z818 80)⟩,⟨(R u21 Z1085 21),(R u44 (R u12 Z2239 12) 44),Z3688,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1481 85),(R u120 (R u116 Z2691 116) 120),Z3999⟩,⟨(R Z506 u76 76),Z1750,(R u121 Z3029 121),Z4100⟩,⟨Z896,(R u120 Z2043 120),Z3452,Z896⟩,⟨(R u85 Z1166 85),Z2348,Z3816,(R u85 Z1166 85)⟩⟩,⟨⟨Z174,Z1537,(R u120 Z2793 120),Z4023⟩,⟨Z557,Z1787,(R u64 Z3160 64),Z4121⟩,⟨Z936,(R u57 Z2083 57),Z3524,Z936⟩,⟨Z1219,(R u63 Z2392 63),Z3883,Z1219⟩⟩,⟨⟨(R Z323 u5 5),(R u63 Z1572 63),(R (R u120 Z2909 120) u128 128),Z4054⟩,⟨(R Z697 u16 16),(R u101 Z1889 101),(R u64 (R u63 Z3268 63) 64),Z4146⟩,⟨(R (R Z1011 u28 28) u52 52),Z2209,Z3613,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1288,(R u80 Z2465 80),Z3951,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1314 u28 28),Z2541,Z3962⟩,⟨Z369,Z1591,(R u57 Z2926 57),Z4063⟩,⟨Z724,(R u101 Z1898 101),(R u64 Z3280 64),Z4158⟩,⟨(R Z1036 u92 92),(R Z2219 u108 108),Z3635,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1390 u92 92),(R u120 (R u116 Z2674 116) 120),Z3987⟩,⟨(R u12 Z471 12),(R u101 (R u65 Z1698 65) 101),(R u57 Z2955 57),Z4084⟩,⟨Z830,(R u101 Z1985 101),Z3347,Z830⟩,⟨(R u85 Z1109 85),(R u101 Z2304 101),Z3775,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1503,(R u37 (R u21 Z2716 21) 37),Z4006⟩,⟨(R u12 Z513 12),Z1756,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4107⟩,⟨Z903,(R u120 Z2049 120),Z3465,Z903⟩,⟨Z1182,Z2366,Z3841,Z1182⟩⟩,⟨⟨(R Z189 u76 76),Z1544,Z2799,Z4036⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1808,Z3194,Z4127⟩,⟨Z954,(R u121 Z2106 121),Z3564,Z954⟩,⟨Z1235,Z2409,Z3907,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1339 u122 122),(R Z2564 u52 52),Z3969⟩,⟨(R u1 Z411 1),(R (R Z1627 u16 16) u28 28),(R u121 Z2937 121),Z4068⟩,⟨(R Z749 u16 16),Z1931,Z3319,(R Z749 u16 16)⟩,⟨(R u85 Z1066 85),(R u44 (R u12 Z2227 12) 44),Z3656,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1447,(R u116 Z2681 116),Z3992⟩,⟨Z476,Z1724,(R u63 (R u57 Z3010 57) 63),Z4089⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1997 101),Z3408,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),(R u101 Z2316 101),Z3783,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1514,(R u101 (R u85 Z2746 85) 101),Z4012⟩,⟨(R u12 Z519 12),Z1762,(R u57 Z3112 57),Z4112⟩,⟨Z923,(R u120 Z2054 120),Z3509,Z923⟩,⟨Z1194,Z2371,Z3868,Z1194⟩⟩,⟨⟨(R Z270 u5 5),Z1553,(R u63 Z2824 63),Z4040⟩,⟨(R Z665 u69 69),Z1818,(R (R Z3207 u122 122) u128 128),Z4133⟩,⟨Z971,(R (R Z2166 u108 108) u122 122),Z3570,Z971⟩,⟨(R u57 Z1248 57),Z2417,Z3941,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z1364 u28 28),(R u116 Z2580 116),Z3978⟩,⟨(R u65 Z437 65),(R u80 Z1646 80),(R u121 Z2941 121),Z4072⟩,⟨(R u80 Z811 80),(R u101 Z1936 101),Z3327,(R u80 Z811 80)⟩,⟨(R u21 Z1078 21),(R u44 (R u12 Z2233 12) 44),Z3668,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1470,(R u116 Z2688 116),Z3996⟩,⟨Z503,Z1732,(R u57 Z3014 57),Z4097⟩,⟨(R u85 (R u65 Z875 65) 85),Z2018,Z3436,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1156 85),Z2325,Z3789,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1527,(R Z2776 u56 56),Z4020⟩,⟨Z551,Z1773,(R u121 Z3138 121),Z4117⟩,⟨Z932,(R u57 Z2070 57),Z3517,Z932⟩,⟨(R u120 Z1215 120),Z2377,Z3879,(R u120 Z1215 120)⟩⟩,⟨⟨Z305,(R u63 Z1569 63),(R u120 Z2842 120),Z4051⟩,⟨Z671,(R u116 Z1856 116),(R u63 Z3237 63),Z4138⟩,⟨Z985,Z2170,Z3578,Z985⟩,⟨(R u121 Z1271 121),(R Z2434 u127 127),Z3948,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1379,(R Z2616 u52 52),Z3983⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u57 Z2950 57),Z4080⟩,⟨(R u80 Z819 80),Z1957,Z3334,(R u80 Z819 80)⟩,⟨(R u21 Z1086 21),(R u44 (R u12 Z2241 12) 44),Z3724,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R u120 (R u116 Z2692 116) 120),Z4000⟩,⟨(R Z507 u76 76),Z1751,(R u121 Z3039 121),Z4103⟩,⟨Z897,Z2044,Z3454,Z897⟩,⟨(R u85 Z1168 85),Z2349,Z3817,(R u85 Z1168 85)⟩⟩,⟨⟨Z177,Z1538,(R u120 Z2794 120),Z4024⟩,⟨Z558,Z1796,(R u64 Z3172 64),Z4122⟩,⟨Z941,(R u121 Z2093 121),Z3525,Z941⟩,⟨(R u120 Z1221 120),Z2395,Z3886,(R u120 Z1221 120)⟩⟩,⟨⟨Z332,(R u63 Z1573 63),(R u57 Z2918 57),Z4055⟩,⟨(R u80 Z709 80),(R u101 Z1890 101),(R u64 (R u63 Z3270 63) 64),Z4151⟩,⟨(R (R Z1013 u28 28) u52 52),Z2214,Z3614,(R (R Z1013 u28 28) u52 52)⟩,⟨(R Z1309 u28 28),(R u80 Z2476 80),Z3952,(R Z1309 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
