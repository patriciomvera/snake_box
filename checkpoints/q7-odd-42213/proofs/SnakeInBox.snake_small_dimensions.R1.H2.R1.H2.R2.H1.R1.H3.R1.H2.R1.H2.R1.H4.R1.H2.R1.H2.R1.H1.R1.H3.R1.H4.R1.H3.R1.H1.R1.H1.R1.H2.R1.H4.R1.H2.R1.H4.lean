import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (lf 548869) (lf 8389107765) (lf 15638241449) (lf 3408249)) (node (lf 17044376608787) (lf 13356277897) (lf 2007219) (lf 11275624488)) (node (lf 6641602578041397330052) (lf 134705007206597) (lf 9445872513900345131196) (lf 15033983072)) (node (lf 16040468655) (lf 53332690051105) (lf 3522869) (lf 16040468655))) (node (node (lf 13221666949) (lf 4228341815) (lf 68726792429613) (lf 3441023)) (node (lf 121508719730843) (lf 7315529805) (lf 16980549861) (lf 15436374118)) (node (lf 57727112241189) (lf 14832853147) (lf 9445881521099197104318) (lf 126458065109076)) (node (lf 797232803100295312) (lf 6913040483) (lf 3178821) (lf 797232803100295312))) (node (node (lf 11678122127) (lf 1441185969645944864) (lf 13503584176538449985582) (lf 10469228572)) (node (lf 53328528793617) (lf 14966972615) (lf 2089207) (lf 125355600674856)) (node (lf 1417379) (lf 123709890977949) (lf 3227907) (lf 139653278580836)) (node (lf 9002857885867424759956) (lf 9003074085041038983332) (lf 3318163) (lf 9002857885867424759956))) (node (node (lf 14295474325) (lf 14295867589) (lf 1153052362330144976) (lf 286750)) (node (lf 1466531) (lf 1843409) (lf 8255135803) (lf 138550545711156)) (node (lf 11879686309) (lf 1826911) (lf 3178789) (lf 11879686309)) (node (lf 4228358203) (lf 57731273498665) (lf 3309929) (lf 4228358203)))) (node (node (node (lf 1597573) (lf 33538661785629) (lf 16712016041) (lf 3539321)) (node (lf 14631010459) (lf 127556637982856) (lf 2023603) (lf 1335350)) (node (lf 8412526040113556504708) (lf 1098999269653364884) (lf 9445872510601273245884) (lf 15436636262)) (node (lf 16040583343) (lf 123710025212065) (lf 3473719) (lf 16040583343))) (node (node (lf 4765048839) (lf 8523341879) (lf 15906676941) (lf 10939924496)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 16443547829) (lf 16643981347)) (node (lf 101716168335497) (lf 9224371956933029675162) (lf 17249067261) (lf 139652204838996)) (node (lf 3959873587) (lf 57731139264549) (lf 3293511) (lf 3959873587))) (node (node (lf 7674638256168252850312) (lf 565315) (lf 17114718383) (lf 98966515908636)) (node (lf 10805813393) (lf 16040714383) (lf 141303956185273) (lf 138549740404776)) (node (lf 1532079) (lf 123709890928845) (lf 3350935) (lf 139653412798566)) (node (lf 34638307680295) (lf 108203214782563847118798886) (lf 3514795) (lf 34638307680295))) (node (node (lf 117108525670533) (lf 14295801989) (lf 1153052362061512880) (lf 442398)) (node (lf 55528357437477) (lf 6107603027) (lf 17114816731) (lf 14227767350)) (node (lf 15906218149) (lf 69825364451359) (lf 3522857) (lf 15906218149)) (node (lf 12685107355) (lf 1621361843598295080) (lf 3342701) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 139100906021045) (lf 909419) (lf 3391869)) (node (lf 18143888236565) (lf 12175328519692063703106) (lf 1859795) (lf 1597603)) (node (lf 56628540153895) (lf 1827015) (lf 14093884496544902398014) (lf 16643981379)) (node (lf 3288719377) (lf 123709890896033) (lf 3522875) (lf 3288719377))) (node (node (lf 1122437) (lf 69823216705591) (lf 139104127590605) (lf 13087408144)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 8121147447) (lf 17046683683)) (node (lf 8560118009301034123428) (lf 53332555767885) (lf 17249067233) (lf 15772418144)) (node (lf 1387141674136125476) (lf 13134568226422340206628) (lf 3293515) (lf 1387141674136125476))) (node (node (lf 29139004465171) (lf 1614019) (lf 16040960233) (lf 116558702215196)) (node (lf 123156108116112) (lf 53331750395921) (lf 1153058410315186360) (lf 13087703092)) (node (lf 1053944579064430754) (lf 123709890863261) (lf 3383707) (lf 16913358972)) (node (lf 1396180759362289702) (lf 9076870068535266394310) (lf 3424613) (lf 1396180759362289702))) (node (node (lf 1220745) (lf 8412670172895966150788) (lf 1007715) (lf 15033171998)) (node (lf 55528894341157) (lf 14698586323) (lf 1711436586065690716) (lf 876598)) (node (lf 7449485359) (lf 15101321423) (lf 3260715) (lf 7449485359)) (node (lf 1548349) (lf 16712016103) (lf 3342703) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 139100905906333) (lf 1925347) (lf 3539325)) (node (lf 51131384569877) (lf 1695939) (lf 16980582645) (lf 15033720928)) (node (lf 95668787273890) (lf 23086432352) (lf 140203773386943) (lf 17046683715)) (node (lf 11879702673) (lf 1153045214564941984) (lf 3440961) (lf 11879702673))) (node (node (lf 11342585993) (lf 12819316910) (lf 69826438291535) (lf 15771762704)) (node (lf 1318945) (lf 7449731087) (lf 17114800375) (lf 11274838056)) (node (lf 8560118009301034107016) (lf 68725718556749) (lf 17249018081) (lf 126459138850916)) (node (lf 1387141674136010772) (lf 9003074085041039229124) (lf 3490133) (lf 1387141674136010772))) (node (node (lf 46732801122309) (lf 1613893) (lf 15906513073) (lf 15771861020)) (node (lf 417827) (lf 15101206733) (lf 8389615707) (lf 126455917625396)) (node (lf 7315267629) (lf 139103053717661) (lf 3490077) (lf 139654620758136)) (node (lf 16711622837) (lf 9076870068535266164902) (lf 3408231) (lf 16711622837))) (node (node (lf 1515657) (lf 15503843527) (lf 2023669) (lf 16643981342)) (node (lf 99517145063557) (lf 6241820741) (lf 1711436585126035516) (lf 17046683702)) (node (lf 7449468943) (lf 17114587343) (lf 3391797) (lf 7449468943)) (node (lf 33539064504349) (lf 136904835915945) (lf 3424627) (lf 33539064504349))))) (node (node (node (node (lf 548883) (lf 4094009373) (lf 16712016101) (lf 3424633)) (node (lf 10404369013426366930962) (lf 15638077639) (lf 2056439) (lf 12080021539)) (node (lf 8412526040113757855906) (lf 121510330671253) (lf 9445872513900345000124) (lf 15301640259)) (node (lf 12819226791) (lf 6510321697) (lf 3359031) (lf 12819226791))) (node (node (lf 13221798021) (lf 8523341883) (lf 13429720636300764741676) (lf 3539327)) (node (lf 121506840682637) (lf 7315497029) (lf 16980549845) (lf 1925155)) (node (lf 57727649128485) (lf 14967070875) (lf 9445881518900173848766) (lf 15772319828)) (node (lf 1466419) (lf 15504023779) (lf 3227973) (lf 1466419))) (node (node (lf 13825851535) (lf 175926021586976) (lf 17114718439) (lf 10469269532)) (node (lf 6509830175) (lf 16040714439) (lf 2023655) (lf 126455112319016)) (node (lf 1532077) (lf 139103053766869) (lf 3252619) (lf 15772467302)) (node (lf 9002839869819446395028) (lf 1892455) (lf 3375457) (lf 9002839869819446395028))) (node (node (lf 12147925125) (lf 15369609413) (lf 1153052362330144944) (lf 1335326)) (node (lf 1859747) (lf 15101206673) (lf 17114833147) (lf 139650057355316)) (node (lf 12685025453) (lf 69825498701915) (lf 3375401) (lf 12685025453)) (node (lf 4094124083) (lf 66527500754985) (lf 3342697) (lf 4094124083)))) (node (node (node (lf 13020446852) (lf 68723570810925) (lf 1908905) (lf 3187075)) (node (lf 119859250954395) (lf 127557309087880) (lf 2056419) (lf 548899)) (node (lf 1368103) (lf 1098995421161226388) (lf 2089087) (lf 876611)) (node (lf 16040452239) (lf 141302345490641) (lf 3506487) (lf 16040452239))) (node (node (lf 9731907717) (lf 4228243487) (lf 16980484301) (lf 98965710602256)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 16443416757) (lf 16644333688)) (node (lf 97318121808009) (lf 1810525) (lf 141304359002337) (lf 125359358771296)) (node (lf 3691405331) (lf 59930430971941) (lf 3162443) (lf 3691405331))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 16040714415) (lf 10469425180)) (node (lf 15100813469) (lf 8781650092566125265038) (lf 1153058410315284712) (lf 139649252048936)) (node (lf 1925295) (lf 139103322218709) (lf 3416479) (lf 16643981419)) (node (lf 1396149973036711974) (lf 108203214755541699262988326) (lf 3539297) (lf 1396149973036711974))) (node (node (lf 117110136348821) (lf 15369543813) (lf 1153051262549885104) (lf 548894)) (node (lf 29139809902597) (lf 5704933395) (lf 17114816699) (lf 15033172022)) (node (lf 15906349229) (lf 69825364353055) (lf 3162411) (lf 15906349229)) (node (lf 12819325083) (lf 15638257893) (lf 3211631) (lf 12819325083)))) (node (node (node (lf 2483200005) (lf 139100906021021) (lf 1007723) (lf 3416479)) (node (lf 51129505521691) (lf 1695949) (lf 1859763) (lf 14227767331)) (node (lf 56628540203047) (lf 135254830104774) (lf 14093884496544365527102) (lf 16644595832)) (node (lf 3288703017) (lf 141302345474209) (lf 3277117) (lf 3288703017))) (node (node (lf 11342520453) (lf 69823216705567) (lf 139104127590573) (lf 116557896908816)) (node (lf 52229017165851) (lf 1695823) (lf 8523800679) (lf 17046986878)) (node (lf 8560081976655523119240) (lf 68725987057749) (lf 17249050873) (lf 136354475212896)) (node (lf 1387141674136125460) (lf 13134550210374361710628) (lf 3342667) (lf 1387141674136125460))) (node (node (lf 46732801122323) (lf 1630403) (lf 17248936145) (lf 123155772080156)) (node (lf 1335331) (lf 15101206735) (lf 1153058410180968632) (lf 116560312827956)) (node (lf 1417261) (lf 139103322218653) (lf 3178773) (lf 17046683755)) (node (lf 1396180759832092710) (lf 9076870068535266394278) (lf 3457381) (lf 1396180759832092710))) (node (node (lf 1515669) (lf 1630279) (lf 1007667) (lf 15301640222)) (node (lf 55528894275589) (lf 1794259) (lf 1711436586065690684) (lf 1925174)) (node (lf 4228243495) (lf 17114603743) (lf 3309867) (lf 4228243495)) (node (lf 4094124085) (lf 1908967) (lf 3482023) (lf 4094124085)))) (node (node (node (lf 13221568645) (lf 851282596235411612) (lf 2056427) (lf 3359103)) (node (lf 85837127663781805736280084) (lf 1794243) (lf 16712114405) (lf 15301640227)) (node (lf 126455515504802) (lf 6376104027) (lf 9445881521099734106334) (lf 17047249022)) (node (lf 11879686313) (lf 9445746397716005126304) (lf 3506497) (lf 11879686313))) (node (node (lf 1384585) (lf 1441185969645944864) (lf 69826438291503) (lf 136349106503696)) (node (lf 2214846493) (lf 14027448519) (lf 16712130791) (lf 13087604776)) (node (lf 385069) (lf 68725718556701) (lf 1157564759124410592) (lf 15772450916)) (node (lf 103915996995749) (lf 9003074085041039229092) (lf 3539285) (lf 103915996995749))) (node (node (lf 10182836931262867980292) (lf 55531042086981) (lf 17248886961) (lf 136349911810076)) (node (lf 811043) (lf 1712333) (lf 8389615675) (lf 12080472116)) (node (lf 4094009381) (lf 139103053652125) (lf 3359007) (lf 139654889193596)) (node (lf 16711622825) (lf 9076870067985174806694) (lf 3424615) (lf 16711622825))) (node (node (lf 12416458901) (lf 1892551) (lf 2056437) (lf 16912449566)) (node (lf 125906229469349) (lf 6241820693) (lf 141304224522429) (lf 14227767363)) (node (lf 11879702695) (lf 1144037465621479630) (lf 3424565) (lf 11879702695)) (node (lf 68723570860085) (lf 15638257833) (lf 3539315) (lf 68723570860085))))) (node (node (node (node (lf 9518817198302440767492) (lf 8389107757) (lf 15638241449) (lf 3449251)) (node (lf 120409073885339) (lf 127557309087940) (lf 2023651) (lf 12080930868)) (node (lf 8412490009117514285188) (lf 1098999269653364932) (lf 9445872513899808129212) (lf 15302418532)) (node (lf 11745419407) (lf 12986944728738600452128) (lf 3408183) (lf 11745419407))) (node (node (lf 7231862348606289805445) (lf 4228309039) (lf 13429788191944845393964) (lf 85771570872336)) (node (lf 121508719763613) (lf 7315628109) (lf 16980549813) (lf 1335403)) (node (lf 10920940892388331929636) (lf 14698569883) (lf 9408965512754617893054) (lf 136353669906516)) (node (lf 3691421747) (lf 8634112179769926238370) (lf 3293509) (lf 3691421747))) (node (node (lf 88520417992841) (lf 175925887369248) (lf 16040911055) (lf 10940022812)) (node (lf 6509830173) (lf 13893165199) (lf 2039929) (lf 15771959336)) (node (lf 1925293) (lf 121510733455517) (lf 3293443) (lf 136354877866086)) (node (lf 9002857884217955877012) (lf 61029942616103) (lf 3408225) (lf 9002857884217955877012))) (node (node (lf 14295408773) (lf 13758931077) (lf 1071986469257216176) (lf 11274616862)) (node (lf 1351717) (lf 1712273) (lf 16980599003) (lf 548918)) (node (lf 15906250925) (lf 69825498701903) (lf 3408169) (lf 15906250925)) (node (lf 94905178124558541550665754) (lf 66527500738601) (lf 3178861) (lf 94905178124558541550665754)))) (node (node (node (lf 1089541) (lf 68723570810909) (lf 16712016041) (lf 3219847)) (node (lf 14631256219) (lf 127557309071496) (lf 2056403) (lf 1597475)) (node (lf 30239724216359) (lf 1098999269653250196) (lf 14093884496544902529118) (lf 1925187)) (node (lf 1450033) (lf 123710025113761) (lf 3522871) (lf 1450033))) (node (node (lf 9731907717) (lf 8523341871) (lf 16980484269) (lf 9664118800)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 8523817079) (lf 16912449571)) (node (lf 101716168319113) (lf 53332555817045) (lf 17249067257) (lf 126458870415456)) (node (lf 12550840499) (lf 59930162274341) (lf 3195211) (lf 12550840499))) (node (node (lf 1812111379) (lf 680003) (lf 140203773452495) (lf 10469531676)) (node (lf 123705863938193) (lf 1712209) (lf 1153058410315284664) (lf 12080037940)) (node (lf 1532067) (lf 123709890928797) (lf 3514795) (lf 16644923512)) (node (lf 11437512784544503578662) (lf 108203214782563847118569510) (lf 3375461) (lf 11437512784544503578662))) (node (node (lf 117110136283269) (lf 125908377247941) (lf 1007735) (lf 1597470)) (node (lf 55528894308389) (lf 6107586579) (lf 16846119099) (lf 15301640246)) (node (lf 1433647) (lf 15101321435) (lf 3195179) (lf 1433647)) (node (lf 12550824091) (lf 136904835916005) (lf 3244399) (lf 12550824091)))) (node (node (node (lf 4630683653) (lf 139100905971885) (lf 1941739) (lf 3441021)) (node (lf 51129237069845) (lf 1679555) (lf 1728691) (lf 14228414548)) (node (lf 56628540137479) (lf 8120967253) (lf 14093884494345342271550) (lf 16912449603)) (node (lf 3288670225) (lf 1153045214564942032) (lf 3375425) (lf 3288670225))) (node (node (lf 11342585993) (lf 69823216672815) (lf 9298226494919463764140) (lf 123154966773776)) (node (lf 10551960982613844549658) (lf 7449731143) (lf 8523800631) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 53332555767837) (lf 141304224751841) (lf 138553498501216)) (node (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3375445) (lf 1387137825643986964))) (node (node (lf 29139004465157) (lf 1728707) (lf 16040730801) (lf 125354795368476)) (node (lf 303139) (lf 1712335) (lf 2056315) (lf 123157382692916)) (node (lf 3288703013) (lf 139103053717709) (lf 3277083) (lf 17047576702)) (node (lf 12416622761) (lf 8781695141208057757862) (lf 3539301) (lf 12416622761))) (node (node (lf 1319049) (lf 1468216364241534982) (lf 811059) (lf 15435874334)) (node (lf 88255274378863047984037892) (lf 1744981) (lf 1711436586065559612) (lf 16643981366)) (node (lf 7449468967) (lf 140202833862863) (lf 3326251) (lf 7449468967)) (node (lf 4094124061) (lf 15638257833) (lf 3359091) (lf 4094124061)))) (node (node (node (lf 13221601413) (lf 1135011022429847708) (lf 1941613) (lf 3383707)) (node (lf 85837127663781805736230924) (lf 1053962173398220994) (lf 16712114389) (lf 15302156388)) (node (lf 1384489) (lf 14967087323) (lf 9445881521099734106302) (lf 123159530176596)) (node (lf 11879686289) (lf 1153045214564843680) (lf 3522881) (lf 11879686289))) (node (node (lf 86321394720901) (lf 175926021685296) (lf 69826438094895) (lf 138548129792016)) (node (lf 53328528793629) (lf 14966989007) (lf 2040055) (lf 116559507521576)) (node (lf 10994736881380318609442) (lf 123709890978005) (lf 3162371) (lf 136354743648356)) (node (lf 6936804533563976614036) (lf 8707908163813707907236) (lf 3178841) (lf 6936804533563976614036))) (node (node (lf 10537312389) (lf 55531042021381) (lf 15638077617) (lf 138548935098396)) (node (lf 1351843) (lf 15101206733) (lf 8523833435) (lf 15772057652)) (node (lf 7315234853) (lf 9298167940976811344076) (lf 3490079) (lf 7315234853)) (node (lf 136351858458792) (lf 1908841) (lf 3457383) (lf 136351858458792))) (node (node (lf 101165808386184) (lf 15503843527) (lf 2007267) (lf 17046683678)) (node (lf 125905424130181) (lf 5704818709) (lf 139104127525053) (lf 14228676692)) (node (lf 12819243183) (lf 1843297) (lf 3473717) (lf 12819243183)) (node (lf 4094074925) (lf 16712016101) (lf 3252619) (lf 4094074925))))) (node (node (node (node (lf 1335429) (lf 8389107741) (lf 2040041) (lf 3473785)) (node (lf 12483526811) (lf 114362498449544) (lf 2023635) (lf 442403)) (node (lf 8412526037914533249156) (lf 990909030104334484) (lf 9335178535360133824700) (lf 15435874371)) (node (lf 16040452263) (lf 141302345490653) (lf 3424567) (lf 16040452263))) (node (node (lf 4764803079) (lf 4228309023) (lf 16980484325) (lf 9663922192)) (node (lf 121506572181645) (lf 14027432133) (lf 16443547861) (lf 1925283)) (node (lf 10920940888539839889416) (lf 16846119067) (lf 141304359002361) (lf 138552693194836)) (node (lf 3959857203) (lf 1876069) (lf 3211591) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 1597507) (lf 17114718415) (lf 92369446043676)) (node (lf 6509830161) (lf 14966972559) (lf 206716307161192) (lf 136350717116456)) (node (lf 1433763) (lf 139103053766813) (lf 3326211) (lf 138553901154406)) (node (lf 9002857885867424645268) (lf 108203214782563847118798918) (lf 3490145) (lf 9002857885867424645268))) (node (node (lf 14295670933) (lf 15369674949) (lf 1153052362329948336) (lf 12080021534)) (node (lf 29140078370853) (lf 15101206673) (lf 16980598971) (lf 1597494)) (node (lf 12684992677) (lf 69825498701855) (lf 3457321) (lf 12684992677)) (node (lf 12819341499) (lf 1621361843598311464) (lf 3309933) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 95509714816837451367415836) (lf 893035) (lf 3375485)) (node (lf 1286173) (lf 647235) (lf 2056371) (lf 1335363)) (node (lf 30239321546759) (lf 1827027) (lf 14093884496544902529086) (lf 1925315)) (node (lf 3288719401) (lf 141302345474257) (lf 3359035) (lf 3288719401))) (node (node (lf 11342520453) (lf 8523341855) (lf 15906480301) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 8121147495) (lf 16912769148)) (node (lf 6789194545579406164104) (lf 68725718605909) (lf 141304358969569) (lf 15033262176)) (node (lf 1482805) (lf 13134568226422340206660) (lf 3244363) (lf 1482805))) (node (node (lf 1220629) (lf 811075) (lf 9372022478413690945710) (lf 13087506460)) (node (lf 15100813457) (lf 53331750412305) (lf 1121531563521933496) (lf 12080144436)) (node (lf 1925307) (lf 139103322218701) (lf 3547567) (lf 16912449643)) (node (lf 1396180759832092722) (lf 108203214782563297027211302) (lf 3391845) (lf 1396180759832092722))) (node (node (lf 1319061) (lf 125908377182341) (lf 974899) (lf 14227767326)) (node (lf 55528088969221) (lf 1745107) (lf 2072701) (lf 15435874358)) (node (lf 3288719399) (lf 140202833862875) (lf 3244331) (lf 3288719399)) (node (lf 16845856923) (lf 15638257893) (lf 3285391) (lf 16845856923)))) (node (node (node (lf 10000343173) (lf 139100905971869) (lf 1958123) (lf 3506557)) (node (lf 51129505521685) (lf 1794253) (lf 9224480056518695862450) (lf 15033172003)) (node (lf 127005338443943) (lf 23086432340) (lf 115457101795695841518534718) (lf 16913031292)) (node (lf 11879702697) (lf 1013431976714698912) (lf 3408193) (lf 11879702697))) (node (node (lf 1187977) (lf 69823216672799) (lf 1957999) (lf 126453501706256)) (node (lf 10551960982613844549646) (lf 7449862223) (lf 7986798647) (lf 11274731560)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 17249050849) (lf 139653010145376)) (node (lf 11363464594523139899412) (lf 128108474179749) (lf 3391829) (lf 11363464594523139899412))) (node (node (lf 46732801187861) (lf 1859779) (lf 17248919761) (lf 126454307012636)) (node (lf 319523) (lf 15101206735) (lf 8523849851) (lf 125356405981236)) (node (lf 3288702989) (lf 121510330736797) (lf 3440925) (lf 138555109113976)) (node (lf 136901614280873) (lf 9076843046387410583718) (lf 3359079) (lf 136901614280873))) (node (node (lf 1515681) (lf 1695943) (lf 13651140118577370775602) (lf 1925150)) (node (lf 99517413531813) (lf 5704933397) (lf 14020088513050138345532) (lf 16912449590)) (node (lf 7449600047) (lf 17114587355) (lf 3375413) (lf 7449600047)) (node (lf 8389107771) (lf 16712016103) (lf 3391859) (lf 8389107771)))) (node (node (node (lf 11074183301) (lf 1564735) (lf 68726792429645) (lf 3408255)) (node (lf 121506572230805) (lf 1679437) (lf 16712114357) (lf 15435874339)) (node (lf 26940786663461) (lf 16846135515) (lf 9445881521099733975230) (lf 125358553464916)) (node (lf 11879653521) (lf 1153045214430625952) (lf 3547567) (lf 11879653521))) (node (node (lf 112710479093893) (lf 175926021685280) (lf 13503516619794991923246) (lf 139647641436176)) (node (lf 2214846481) (lf 16040730831) (lf 17114783975) (lf 123156577386536)) (node (lf 1433773) (lf 139103322218715) (lf 3187075) (lf 138553766936676)) (node (lf 9002857885867424759972) (lf 9003056068993060733092) (lf 3227993) (lf 9002857885867424759972))) (node (node (lf 12147990677) (lf 11953868503918561476612) (lf 17248690353) (lf 139648446742556)) (node (lf 1368227) (lf 123709085556881) (lf 8523833403) (lf 136351522422836)) (node (lf 7315365933) (lf 9298167940976811278492) (lf 3522847) (lf 7315365933)) (node (lf 1531963) (lf 66527500755045) (lf 3539303) (lf 1531963))) (node (node (lf 1269787) (lf 14027382981) (lf 2007251) (lf 11274616867)) (node (lf 125906229436549) (lf 12544200348022960848916) (lf 9445872513900345131228) (lf 15033172035)) (node (lf 11879702671) (lf 6510338141) (lf 3506485) (lf 11879702671)) (node (lf 4094074909) (lf 1908965) (lf 3375481) (lf 4094074909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7605d8227047d 0x6f60de8481038d 0x8dc0e3c4d70a21 0x184c2e74481896a) (w 0x142423d85048b9f 0x13041bc83128a0b 0xf2c23a81d08a13 0x1d8630e85828ebf)) (q (w 0x18423b1c3670901 0x11f41e047658c26 0x4340e643bd877a 0x15bc07a813d046a) (w 0x150429f85430ac2 0x3d625a80050a7a 0xf06243848d0a35 0x2c42b0c1e90119))) (q (q (w 0x11cc0e740ab8156 0x11fc18347678a22 0x6940e74307861a 0x1da627184fe861b) (w 0x187430d476b8946 0x1dbe134830a8edb 0x149c3b4406d80da 0x109c38f47698932)) (q (w 0x12943ab47718e4e 0xe841e34773893e 0x186c30e85fe8eeb 0x1de603383088eef) (w 0x155e2bd86050aad 0x134a3bdc6130b2d 0x11e4268477d880e 0x18342d644d189a6)))) (q (q (q (w 0x186c30e85c289a7 0x15442fa84768eff 0x1e0624e84ca8beb 0x1e0e0ea81d90d8d) (w 0x15ea3c2c5270995 0x1d842bb457b8c0a 0x1e2620684d08f0f 0xee22dbc6130b6d)) (q (w 0x10141dc478b884e 0x2742ab81b68f1b 0x6de2e485c6813b 0x13322abc77b0af1) (w 0x98418245c78932 0x1ad40ed86de8f1f 0x138c28047838f06 0x1de625587788f23))) (q (q (w 0x1e223c9c2290a21 0x18742ca479583ae 0x1e661ef872a8f2f 0x6e23cdc7610b29) (w 0x1e7611d85990af6 0x191a3cfc40709a1 0x19423d0c65b03b6 0x7023d1c64900ce)) (q (w 0x98418347a58912 0x1ea62c181cc8f4f 0x6d23d5c2e1073d 0x126437047ad834a) (w 0x15342ac47af893e 0x126425187248a9b 0x1ec625186d28ab3 0x1ece37180670e51))))) (q (q (q (q (w 0x16c23d8c4a50f61 0x4f414885730b82 0x1ede20684ce8f6b 0x15d609e85490ae9) (w 0x1ee62bc86130c01 0xeca3ddc2ef0611 0x1dfc24047bd88ea 0x184369477f870a)) (q (w 0xa2a3d1c7a300be 0x15e2153c289054e 0x1c4c00547bf8c26 0x12cc1e747138d56) (w 0x1f0e0ed86f48f83 0xd6c3e2c42b0a09 0x16e42e4857e8f8f 0x186e3cb861a8b73))) (q (q (w 0x19c2129c2530015 0x37c09a47978196 0x107428247c981ba 0x1f3630286028f97) (w 0x1f4626387cf8b32 0x18742eb47d38486 0x1f5e26e85108fab 0xe523ecc4e50651)) (q (w 0x15cc09e47db869e 0x1f7625c84cc8ae7 0x1f7e35f81db0e65 0xa72161c2c3089d) (w 0xe7c160831d055a 0x152c2c242c1873a 0x1eb40d28579039e 0x19b400545798962)))) (q (q (q (w 0x1e6c11f466d8cc6 0x1f8e2bd86148fc3 0x13d23f2c6050c29 0xd5c3d347e38fc6) (w 0x1f9e2ab81b28f4f 0x1fa60c680b90489 0x72a3f5c26f0615 0x1fb6113875d0f36)) (q (w 0x13d23f7c7610c1d 0x1654307823f0706 0x12d40e685830c3a 0x7321c1c4d70452) (w 0x8a425a84f50fde 0x764369458389ae 0x1fc60ec86cc8fdf 0x7323f9c2270479))) (q (q (w 0x165411f47f58452 0x8a43f081cc8fef 0x1dec30847f9896a 0xe0a3fdc23f0ef7) (w 0x17403e47fd8402 0x200613383be8fff 0xc1a276c4ed092d 0x1f8c0d8480386ae)) (q (w 0xa4426985ea900b 0x8bc12144d3887e 0x138c28d48078186 0x188430285869013) (w 0x202e28881cd0b0f 0x542406c5fd0a81 0x16ba108c211042a 0x8561488005101a)))))) (q (q (q (q (q (w 0x152e2a5861109e9 0x1ea2308c1a50361 0x12d43fa45518aa2 0x203623a81cc8f53) (w 0x12d4407c1a50399 0x84c10c81509023 0x204e07683b28433 0x13c22a3c5490a8d)) (q (w 0x8a4408454989ae 0x2056114880a9023 0x202a40bc4e5092d 0x135c25a8367046e) (w 0x206e30784f49033 0x8fa40ec7fb09e9 0x20860d9881f8aae 0x596234816508c1))) (q (q (w 0x542411c461086a 0x1dec279482589d6 0x150c2a08004904f 0x150e24d83b88a83) (w 0x17c2276c2f309d9 0x153c2b448298aea 0x16362a7858c8ad3 0x13c22a7c54f0b01)) (q (w 0x15bc09e4581883a 0x20ae23883ae8adf 0x1d6a2d7c5af0521 0x702416c52d0a66) (w 0xf4058416782ce 0x20c60d181c4905f 0x1fd4419c4730a21 0x14fc29e80048feb)))) (q (q (q (w 0x14fe2cb82448a7b 0x20922b3c5f30acd 0x11bc0e548258836 0x6940e841cb83a6) (w 0x13c195830883a7 0x135c114881c906b 0x20e610084f2906f 0x11a41dc47309e9)) (q (w 0x1274267483d8056 0x205625a8814907f 0xc22420c61d0ac5 0x76c364484386b2) (w 0x1f9e02b87e6908b 0x203a423c1db09a1 0x207c0d84849844e 0x7bc0f684969097))) (q (q (w 0x213e01e883c909b 0x912428c03b00f9 0x127c2674853832a 0x72a42bc1d910ab) (w 0x216e12188598f36 0xc1a42ec5390e6d 0x126c267485f84b2 0x6d423a83b090c3)) (q (w 0xf1c238851690c7 0x219e170828690cb 0x1742434c49d0999 0xdb418945d18fca) (w 0x10ec3da486b85e6 0xfdc267486d8872 0x21c616c839e90df 0x17441d84873869e))))) (q (q (q (q (w 0x13de21080e909ee 0xe722e8c5f30bb9 0xe622eec2d706e2 0x175a43ac36d0682) (w 0xc43ff45d79082 0x16e62dc82fe9083 0xc1a2e9c5f30ba5 0xfb443045f38656)) (q (w 0xfc426848778976 0x1f9430148798a72 0x5c00c81bc8c07 0x21ee0c181188fcb) (w 0x147243ec0670615 0x124c0e1487f8916 0xbbc43e488188fa 0xaac1cf48838956))) (q (q (w 0x151e2a38004910b 0x221e25480ff0385 0xf22120c5970481 0x59c0e148898742) (w 0x16762cf859c82cf 0xf2a445c2e70095 0x135c27a488d8742 0xb841f9828a911f)) (q (w 0x176e30285da9123 0xf42449c34b0611 0x167c2af48958746 0x225e26b850e8abf) (w 0x226637b82070c95 0x148c28f84491049 0x73c10f851e9137 0x148a44ec47309aa)))) (q (q (q (w 0x21ea241c5210906 0x105c227452181be 0xe9612b83a4889f 0x462138c25104e1) (w 0x37c08d411981be 0x10d620a84348237 0x402082c0dd0209 0x374083410181ba)) (q (w 0x42606e8108820f 0xb0a081c0dd0205 0x12f43c042c3882e 0x21ee25e883e8a47) (w 0x109244fc5390f3d 0x103c2114425881e 0x9d612582748847 0x97a220c4110881))) (q (q (w 0x104421f425f8492 0x20062538800887f 0x21ba427c0c9109d 0x12ac43e48a18976) (w 0x228e256851090fb 0xb023c9c4b50f25 0x12d440542c184a2 0x219625988649017)) (q (w 0x2272436c41110d9 0x35407a489d88da 0x162a2800481eb 0x4f22a2c56b0279) (w 0x15c409e456b8ada 0x15b62c781e4827b 0xa420f2c59103c9 0x16b414845718b56))))))) (q (q (q (q (q (q (w 0x16462d882908b1f 0x11da148c5b30521 0x17e423b45ab8bee 0x11de2fd84768b5b) (w 0x15b22adc61d0ab5 0x184c2d5456d8c3a 0x16b630285ac8b57 0x7922aec5c90ab9)) (q (w 0x182c2a241e58b3e 0x15c630585708a8b 0x163a2b5c60d0ad5 0x17f42d1458f8c1a) (w 0x168e2fe85be8b3f 0x169209ec5ef0279 0x17042d445a58b82 0x162e080048b53))) (q (q (w 0x2a2c8c5c10b21 0xa6400545b18e1e 0x95612a800a8533 0x2a128c2510015) (w 0x91c00545b38d1a 0x95e12b800a848f 0x2a14ac2950015 0x1aec005429b8536)) (q (w 0x1706382800a8b7f 0x2a2e4c6fd0015 0x1c6c00545ef8e2e 0x17e6373800a8bef) (w 0x2a2fdc7090015 0x1b4400545fd8e02 0x182e318800a8c0b 0xa72005c64f0015)))) (q (q (q (w 0x2414e460d8d22 0xa76353860c8013 0xe922d8c6a70b61 0x34c2d943a581c6) (w 0x91e34782468b67 0x16fa12bc0e304ad 0x1a742e045bf8d02 0x172634a85c88b83)) (q (w 0x17da2f7c6af0bdd 0x1a242fc45f78d66 0x17ee35085fa8bf3 0x18122fec6990bf9) (w 0x18a430546058d0a 0x2e322800a8c17 0x912306c0ed10c5 0x1ef40d846138fa2))) (q (q (w 0x8bc3e9461d81da 0x7fc100865c8c53 0xffc133828c8c63 0x1872344c2e10c9f) (w 0x1c4a30ec7bf0b9e 0xa32346c74d0012 0x1a461ff82e104d6 0x1a2234ac227039d)) (q (w 0x8740e046898076 0x123e24784eb02ce 0x69426387b90365 0x131c3e7823e8d77) (w 0xa2a373c22f0da3 0x1c0617086fd8816 0x103c0ac82a30f69 0x8e2382c3b10766))))) (q (q (q (q (w 0x138c404851f0312 0x8bc11386f88e13 0x1c5e3e8875c8e1f 0x123a38dc0f90385) (w 0x81c324448f88f6 0xb5c1ca47bd8402 0x218e26f87928fa7 0x6fa452c1a3039d)) (q (w 0x168412f48a7803e 0xbac17482148b43 0x21a625e8868842b 0x1f5a454c4e30a3d) (w 0x44444447d786c6 0x22b615682709157 0x22a2457c27b07b5 0xddc34648b18982))) (q (q (w 0x83c09e85929167 0x164e08883ca841f 0x1e3a45ac2770a11 0x242fb478f86aa) (w 0xb402548b78eaa 0x8cc288402d807a 0x1d9e3b687669173 0x22ee2e585c30b1a)) (q (w 0x103c20984f30e9d 0x22fe26d84f4917b 0x1b2460c4c10a49 0x1794212406d8956) (w 0xc4a2b8c40f0ae2 0x1092461c4c304f6 0x14a440448c582b2 0x22c629488b0918f)))) (q (q (q (w 0x37c20b81870421 0x7de0fb88be9193 0x22fe0b8816f1111 0x11a2150c2a11189) (w 0xe841d748cb8886 0x104c208850c919b 0x233e25587ba8a1b 0xfcc468c27b07a1)) (q (w 0x12bc44648d38886 0x20ae41584f2911b 0x1ba246ac02304a1 0x4c09348cf919e) (w 0x235e22185248027 0x233a444c4af1111 0x233e32586e900d6 0x2366260844307b1))) (q (q (w 0x90a46ac0dd11a9 0x137c287422b8456 0xc2c156835e91b7 0x237e223880891bb) (w 0x108a303c5d10c0d 0x10fa470c5910bce 0x122c29245f18be2 0x110c46c83d10a42)) (q (w 0x18ea471c27b0986 0x167411f48e585ca 0x23a62cc823e91cf 0x144e28a846d0a25) (w 0x1a3228ac2430c36 0x1d9a475c35b068e 0x12dc45547678ec2 0x23be3b6851091db)))))) (q (q (q (q (q (w 0xf2a471c3f311c5 0xe841f088ab056a 0x230a455c111096e 0x9ec14548f185de) (w 0x1a3247ac3f311e7 0x223a47bc2d505b6 0xd9c3ad47fb8ff6 0x16342ef48f98cf6)) (q (w 0xcdc103881c91f7 0x209e413823e903b 0xd8e1b283630b21 0x143a47ec5510ac5) (w 0x1db43fa48ff896a 0x240629685228feb 0x6fa481c6230a25 0x1bda482c0e101ba))) (q (q (w 0x12dc2c949078666 0x16543b081ce9213 0x2436239846d1217 0x22ea3b3c4b50ecd) (w 0xbbc03648bb896a 0x1dee3bd8244921f 0x244615382710511 0x4623b3c2290ecd)) (q (w 0x61e1eb83d1030e 0xa121d2c4190749 0xa1200dc28b0036 0x44442d491384e2) (w 0x229e45381c0922b 0x72a48bc90f04a5 0x1daa47dc3cb11f6 0x14523b5c42b06aa)))) (q (q (q (w 0x132a48cc367045e 0x8aa48dc4b90a5a 0x20a422041918322 0x22fc121422b8226) (w 0xa601482749053 0x12dc11281130399 0x247608a81d084eb 0x234a48fc3770625)) (q (w 0x12e446848d38982 0x248e13381049243 0x171a492c5ab0c3d 0x14bc3ee45c78a6a) (w 0x249e24e830a8fbb 0x24a6018806300f9 0x13fa495c53709fd 0x10741de492d884e))) (q (q (w 0x135c2a5861e925f 0x174015807c8a97 0x126429984cc8057 0x24ce29684d09263) (w 0x412430c40310c1 0x248a1dbc023076e 0x59c082492384d2 0x12ac0e041058386)) (q (w 0x24de02e85be926b 0x150a49cc3a30775 0x234249dc3ed0746 0x24f625d83ed0746) (w 0xeda49fc2ef0609 0x99c18243b782ce 0x250e170846a9283 0x7324a2c2e10739))))) (q (q (q (q (w 0x17fa4a3c0d701b2 0x14b428d49498ec2 0xf3c1b384370e32 0x17442ae8111016a) (w 0x76c2c4858b0d72 0x92c0618227039e 0xf3e37284b7049e 0x19aa4a5c2690609)) (q (w 0x1c1c193807f079e 0xc9425e831304f6 0xf3e37281a50646 0x1c542c284d70b55) (w 0x14bc29a81cf0e32 0x1bfc3838399096e 0x19ac11383cf04f6 0x93c126831300ee))) (q (q (w 0x12f41908323064a 0x252a1e7c6e5034a 0x764367494d893a 0x1fec38c43cf879e) (w 0x253a4a8c52f129f 0x89c10389510a3e 0xcec04381eb0176 0x19ac1918327011e)) (q (w 0x19340658840864f 0x1bec2e38715064e 0xc9e1928321129a 0x72c088827b0e0d) (w 0x65412185950ec2 0x171e42080c90c5e 0x81c40e890d0eb9 0x24c438a85c70c9a)))) (q (q (q (w 0x171e25e82270186 0x188c2af82370169 0x1bfa486c76306ce 0x91c33583270b8e) (w 0xc8c19286e50626 0x1ffa2e3c3cf097a 0x91c05e864d005e 0x1c5205ec66b0172)) (q (w 0x2f4335890d1262 0x1ae41e784bd00fe 0x91a05ec6e50b8e 0x1b9405e86ff064e) (w 0x24ca05ec3cf097a 0x171c35c83cf081a 0x6f205ec0bd0e32 0x194123432791aa))) (q (q (w 0x171e0318246879f 0xc1a3ffc2e10729 0x2546034894f84d2 0x1bea4a9c3670169) (w 0x1c542518955862a 0x25661e7830892af 0x255c190832512aa 0x256e29b87fe92af)) (q (w 0xe5a4aec3210646 0x1bfa4afc0cd05c6 0x255e38a895712ba 0x2566190832512b1) (w 0x255e05e89570e21 0x1fda4aec0310d21 0x1c6426b82290bea 0xe5c1ca80b90a62)))))))) (q (q (q (q (q (q (q (w 0x8040d2824f049a 0x1c4425882e10fef 0x255c37283210646 0x81c38b4961817a) (w 0x32c383864d07be 0xc4c1cb866b04f6 0x1b3c254870305c2 0xc8c192847912c2)) (q (w 0x255c37284b10642 0xe924b0c0bd0e22 0x21e043884d0d22 0x32c426c2e1072d) (w 0x9ec1238031010e 0xc8419183250626 0xcec3fd408792c2 0x2e4065864d040e))) (q (q (w 0x130438c8229109a 0xc8419189590df6 0x255c3728961010e 0xc961348246810f) (w 0xf3c1908957860e 0x21c37f83150df6 0xf42043c0bd0e22 0x2f625f844d04f2)) (q (w 0xc8625f84430a35 0x22413488030011 0xbbc45a870d048e 0x17d440d4803879e) (w 0x93c12681a50402 0x1b3c03682469037 0xbbc25884d71036 0x200e19588030e32)))) (q (q (q (w 0x128c192c3250615 0xf3c17788030e2a 0x1bec1e7880392ae 0x21c37286ff062a) (w 0x258601f80aa92b3 0x1c3412380890012 0x2596065808892c7 0x259e1b882d3072d)) (q (w 0x91c044805d12c5 0x130c468496392ce 0x21c4b2896292d3 0xdd4241496392b2) (w 0x25941ce496b888e 0x24123496586e6 0xaa44b7c2d712db 0x14c44b249718e1a))) (q (q (w 0x1b94043880292cb 0x16e62dc81b29007 0x9340d2805703fe 0x9dc00d49738492) (w 0x1c1a4bac4c707ba 0xc42a288910876 0x16c102855304ee 0xbfc0fb84f50a1e)) (q (w 0x17fc2db87650eda 0x135c40d89750c02 0xd4c1a887150012 0x1c341238089011e) (w 0x4385868b049a 0x12c419582490006 0x25c44b287190452 0x25644b188030df6))))) (q (q (q (q (w 0xc2a000c0870dca 0x25cc367400384ce 0x91c32686fb00c6 0xcac000809f079e) (w 0x6ca000c6e512c6 0xe8c0c3405b80ae 0x131a04fc4c304f6 0x154e26b85ab0c02)) (q (w 0x164a401c1690201 0x25ba2c9c24f0496 0x9ec144495985ba 0x128c1ac850692c7) (w 0x244e00d891292cb 0x25be4a182e10856 0x224a034c069048d 0xd644a749718946))) (q (q (w 0x764453494f80ca 0x1eda453c499042e 0x254c33547b783b6 0x12d40e7858b0aba) (w 0x15760d2807f0452 0x1b3c2ae80c30cd5 0x132a2aec089114e 0x12e424c88a7880e)) (q (w 0x157438c89538a4e 0x25d613d83d88abb 0x4388855d048d 0x2322aec6e5010e) (w 0x12641a9850309ce 0x1bfc04485610a6a 0x438880870aba 0x7643f2807c8abb)))) (q (q (q (w 0x15740f6808c8ac3 0x153c2ea455d810e 0x25de0ec81c08fcb 0x1eea4bcc4071235) (w 0x12ec265497b86aa 0x16e24bfc3f712fb 0x16e6124824d00ae 0xc2a4bdc49912f5)) (q (w 0x23743dd4981855a 0x260e24e82ef11bb 0x260a4c0c9810611 0xbbc3b74983879e) (w 0x1c444c3c49d130b 0x1a612380690002 0x260a4c4c5930d71 0x4388855d00d2))) (q (q (w 0x3043174069810e 0xb1c15e890d109e 0xc4c33580890e32 0x1fc3728277116a) (w 0x12f42ae8715010e 0x1bfc12380010e22 0x16ac0d286ce8183 0x7a430f80b90ac2)) (q (w 0x2343b1890d00ba 0x93c126866b0112 0x12d4347825500fe 0x242c11f42c789ae) (w 0x804486c4b70ac3 0x69438382270186 0x25dc29286cf089a 0x23402e81e903d6)))))) (q (q (q (q (q (w 0xb1c38c866b0112 0x1c5404386e5061e 0x1c4425e86ff0aba 0x125423f848d0002) (w 0x30634780c104aa 0xb1e1ee84091311 0x2122187c1950485 0x76435c86cf0222)) (q (w 0xa9a4c1c4b703b6 0x147a4c4c27b07ee 0x30c05a83610a5a 0x2340f781eb044e) (w 0x157c3b687630e32 0x1c5403f85bb0b6a 0xa3203fc66b097a 0x16ee13285b585b6))) (q (q (w 0x1034081849f12ed 0x99401285bb0806 0x7a40048031007e 0x91c044814303da) (w 0x212201fc70d011a 0x22611382010fc2 0x1fc17f804f007d 0x1b94124824d0182)) (q (w 0xccc0008711010e 0x1c5403486fb0dfe 0x10dc1e3403f8aba 0x1fe386895880d3) (w 0x22c0a181eb1135 0x1a3c03f839d0196 0x7bc0f5851e8117 0x40e26b87928183)))) (q (q (q (w 0x206c195807f0fed 0x12d40ec86cf0287 0x12d40a141ed89ae 0x14e4268414389ae) (w 0x12e4297808a83df 0x40a2ddc7190117 0x1c6425a84d7124a 0x93c126836106e6)) (q (w 0x100c2654959834a 0x7b42dd498b8936 0x7b60ec86cf12b2 0x4388808b007d) (w 0x2841cc408b810e 0x59c0f4821d0196 0x127c266848912ee 0x50c36785c70a72))) (q (q (w 0xfc0f6808b0e32 0x4388855d0e2a 0x1c1a045c6e5010e 0x14e443c84d1058e) (w 0x135c3c986210bb6 0x1c5401f81ed096a 0x21c00087110aba 0x28604583610dca)) (q (w 0x1f7424f89590d9d 0x7b404580a10e32 0x157438a80870dca 0x60008711007e) (w 0xefa01fc3ed12f9 0x22e07f808784d6 0x28611380c30485 0x50e24c85330995))))) (q (q (q (q (w 0x59e25e85390995 0xe620f4c4270775 0xfdc42b41ed8196 0x8a40e742c78976) (w 0x764268455d834a 0x171e26a85aa8b77 0x6ca2ddc4070b75 0x13c0d947dd834a)) (q (w 0xe253800292ef 0xbbc3c7c4a30f1d 0x128c0308842931b 0x24b24c8c2ef131f) (w 0x1234281492d8942 0x131c30383c69327 0x221644285048c0f 0x1aea4cac4b1098d))) (q (q (w 0x1e6c34a499783fe 0x19ac32689998eba 0xb741cb499b8196 0x19c1338306933b) (w 0x26861778940933f 0x91a4d1c2ef0ef1 0xc412349a584d6 0xffc17089a5051a)) (q (w 0x269e2ff84c6934b 0x26ae2c989a98faa 0xfcc20587070d72 0x12c44d549ad8962) (w 0x5f443f83d29357 0x59423481a102f6 0x1c6429884bf0886 0x19ac31781950c52)))) (q (q (q (w 0x11a635c80b9019e 0x1c642ff876d0205 0x14dc29884c70e2a 0x11a41cb839f06c2) (w 0x12c435c89ab0e0e 0x26ae17088f490ff 0x4e409a81970235 0x26ac4d8c8d5135f)) (q (w 0x21fc0ea803b051a 0x21fe17086e5135a 0x1c1c35c803b1355 0x1c0c43f83df07ca) (w 0x1c344b6487f934a 0x25124d5c5dd12db 0x119a4d5c9ab063a 0xfcc23449ad82fa))) (q (q (w 0xe444d485930e0e 0x1c0c35c83e50962 0x224403c81bc88d3 0x25b417f8279009e) (w 0x19341a683410df6 0x7c410380e50e0e 0x1f5427a83b30b26 0x135c2db85cf0eca)) (q (w 0x1c5438c86010bfe 0x26ac29b8531098e 0x93c124824d08d2 0x1ae41f2832b0962) (w 0x1c5c33542ff8e06 0x1c54326820708d3 0xf9417f834f06a2 0x21fc37284b10d72))))))) (q (q (q (q (q (q (w 0x24a445642ff8e06 0x164e01d81d5051a 0xec03381d500f9 0x164e170840b0b26) (w 0x26c22dbc03b0e01 0xec0ea828d11ea 0x102c43f85930722 0xc412a42ff85fe)) (q (w 0xbfe4d282fe8b27 0x25b243fc36d0fb1 0x8f2448c36d06e2 0x13a419448ad8452) (w 0x1a2435c49a586de 0x1c1c1ef83e30e06 0xec35c468984f2 0xa2c133870307ca))) (q (q (w 0xcf44b68689050a 0x154a344c3dd0692 0x11a22a9c24f049a 0x1c54326820d0d12) (w 0x11a6258834b069a 0x32c344c9730c99 0x26ae26b881a92e7 0x14dc4d8c7190e2a)) (q (w 0x8342dc49b38a62 0x1c544dbc64d136b 0x26e6195834f06a2 0x25b41b889b30739) (w 0x1c544da864d0682 0x26e419589730962 0x26ce0d284690df6 0x1bec4d983530d11)))) (q (q (q (w 0x1fa234c32b08d2 0xd044b64689867e 0xcac4da864d05a6 0x1a2634487150552) (w 0x1a2437d833d00fd 0x266a03fc1a508d2 0x12c4065864d03fe 0xb4c1cb86cf034a)) (q (w 0x11a61b886cf00fe 0x1202344c3dd132d 0x93c12684d7124a 0x263438a44818962) (w 0x19ac38c896d0902 0x6941b0837306da 0x1b9417f84690d9e 0x25b417887d88903))) (q (q (w 0x834030864c8fb3 0x17d402785770366 0xca423d84d50612 0x2496127824d05e2) (w 0x25b425882dd0fed 0x1fc2348481124a 0x12c417f86cf034a 0x1f623fbc0010dca)) (q (w 0x12043fb8715131a 0x1b3c03f800108d2 0x73a234c6e505fe 0x16ac3358585046e) (w 0x2694194871909aa 0x4127824d05e6 0x1b3c03f81a50962 0xa2a000c6e505fe))))) (q (q (q (q (w 0x1d417d864d0d12 0x9dc4b389730196 0x12c4000896d05a6 0x1b9417f86cf00fe) (w 0x644884690df6 0x91c1328031050d 0x130c4ba44818622 0x416c84808d13)) (q (w 0x89c0ff88208903 0x32c17d866b0c9a 0x12041cb80b912e6 0x11a437d800105b2) (w 0xbfc36781a500fe 0x14e41ca40018dca 0xbfe25e885680ff 0x6944dc4469880e))) (q (q (w 0xd2437d84690d9e 0x16ea3ecc07f0903 0x1f9c11d47f78a72 0x1ae44bd81950df6) (w 0x12643be81db00f6 0x89c0ff89590e2a 0x32c335862f0c9a 0x14e41cf80b9019e)) (q (w 0x12043fb86cf034a 0x438886e50fb2 0xcac1a089b680f7 0x145c11b866a8903) (w 0x1884240839506c2 0x1c6425a84d70b5a 0x10dc222844312da 0x1bec38a8823034a)))) (q (q (q (w 0x127424c849b0d9e 0x12ec1f884cb093e 0x1206127824d0e1a 0x12741a5891b1361) (w 0x16e437d45178656 0x32c326851703fe 0xcac25b80010e22 0x101c37286cf034a)) (q (w 0x22441ca839d0b76 0x1c4403d84810e0e 0x1c4429c86e50002 0x133a000c2e10002) (w 0x80427c407b87f2 0x145e10081b08903 0x61a2dcc58d1205 0x18be1fb827b097a))) (q (q (w 0xccc40d464d8746 0x1c6438a84b509ae 0x1b94265891b0a66 0x26aa3ecc0010dfe) (w 0x14b438c87e7896a 0x260c30e85848fef 0x76c35c866b07c2 0x1c6446987070492)) (q (w 0x1c0c23e82010fce 0xccc3fb84d10936 0x126438a80010dfe 0x11a436784bd0fb2) (w 0x1eea335c4070dca 0x11dc195854f12ee 0x12d426b82010fee 0x246c29987190e2a)))))) (q (q (q (q (q (w 0x19ac37d849d0a46 0x93423486cf034a 0x19ae20386e5049e 0x1ae624e80610f75) (w 0xb541ff82670509 0x31411f471984ee 0xc9403282988fb3 0xd0c1aa896d05de)) (q (w 0xc923f3c68f0946 0x3c4115432585de 0xecc26d888d078e 0x17fc2e785ab0faa) (w 0xf7c26385530c02 0x1a2c126828f0496 0x12c412782490e16 0x1b940d2866b0e22))) (q (q (w 0x1c1c1f989628457 0x1b3c12380310456 0xc9438184ab0602 0x1c5417783cf0006) (w 0x1943f5422b8fce 0x1bfc1158954848f 0x255c33587110002 0x1bfc18a86fb079e)) (q (w 0x633587110002 0xee2115c4a30f75 0x11fc24883bf1006 0xa3e170828c8493) (w 0x138c213852909fd 0xec14643018942 0x19c25581c2864b 0x154e14b837a879f)))) (q (q (q (w 0x237a2d5c3730a35 0x242e4466b86ea 0x18c2e4468b8e46 0x1b9625f83d08d9f) (w 0x1bee152831b0521 0x4d2381c0230201 0x189a383c13902f6 0x151a385c0c70186)) (q (w 0x21fa2a3c05300b2 0x5423f3c33f05e6 0x140c27f816b03ce 0x79e25389a082d7) (w 0x1fae26082f3123d 0x145e06a80d90a2d 0x1fde3418201103e 0x200e28b85330d59))) (q (q (w 0x1b4240dc407099d 0x1b9a40fc2070176 0x18c2d9487f8176 0x237e05d823e9123) (w 0xa481c2e108c9 0xe8c469491f85de 0x1e462158790924b 0x255635485350ef9)) (q (w 0x16cc1ce82bf0011 0x5ac1a7833f00ee 0x138c40488a90312 0x34c260852b06e6) (w 0x130c0c340d38d46 0x1a7c04f869a8d47 0xf744abc3e307ca 0x1ea43b085ff098e))))) (q (q (q (q (w 0x19fc25880d30d62 0x35c0ec81d50d52 0x34e252868701b2 0x255e1ee89570cfd) (w 0x198432181f10fd9 0x1f414680cb064e 0x36406b803b05c2 0xf744ab88910d0e)) (q (w 0xdcc454432781a6 0x251c358821f0982 0x12c406c80d70f52 0x25663b089a68fdb) (w 0x12c429b83270fda 0x129406989550d0e 0xc9e29a879e81a7 0x16ca3f6c4950385))) (q (q (w 0x1aa418a8693121e 0x34c34b85bb12ab 0x25b64ca86868b77 0x34c4aac9550d2d) (w 0x742069c5bb0a66 0x36406b85bb8ec2 0x25d62c3850e92e7 0xf3a42ac4bd10a9)) (q (w 0x20524bbc83f0912 0xd841b986b109ae 0x34c35680d901ae 0xec4d740d38d0e) (w 0x1a6c0ea80fb102b 0xf741f183df0cfe 0x19fe34f84690d52 0x18244bdc58d03a1)))) (q (q (q (w 0x36406b867f12da 0x1a1c23486a90962 0x255623489548cff 0x61c2d981d50e35) (w 0x11fc24a84911122 0x34c33f84c30626 0x17fc26383dd12aa 0x198411389470ec2)) (q (w 0x1a1c23486a90962 0x1a0a069c67f04f6 0x25e233fc0d30a2e 0x110c490471b893a) (w 0x24862a7867e9123 0x1a0a3e5c1f10f95 0x140a401c0d31006 0x15c0f8864306a6))) (q (q (w 0x35406c81b50362 0x217a281c0d30d06 0x16ec2bb485f809e 0x1ee63dc84c6928f) (w 0x224a4aac5370d2d 0x224e251834b1326 0x190a4b6c2bd073d 0x7c4449806103fe)) (q (w 0x8fa449c0d30d06 0x248430c4983845e 0x22461f888909243 0x1a1a3fbc0d30fed) (w 0x1ab43fb8661044e 0x72c34347f78932 0x35c1b9851f043e 0x19824c9c47b097a))))))))) (q (q (q (q (q (q (q (q (w 0x264c34b87f70186 0x1a0c28b85770ec2 0x14b424c86ad01a6 0x250c3f4839e8fef) (w 0x107434b82e10fd3 0x223c279832b0666 0x1efc2a785970c32 0x80424e86930a2e)) (q (w 0x135c20380d30d06 0x126435687f70d62 0xccc49084f48a2f 0x135c28b85390d2e) (w 0x1ab410087f70d62 0x1a0c24e84990d26 0x12f4453451781a6 0x186427a45178a2e))) (q (q (w 0x80419987f789ae 0x1ab434b86b10a9e 0x14cc29c852d1006 0x145e06986830a2e) (w 0x1ac410083830d0d 0x14e429686ad0d2e 0x1a0c06c80d70a66 0x210c321438381a6)) (q (w 0x101c2914803809e 0xe0e28b86930706 0x12c426389491091 0x1a0c1c186a901ae) (w 0xb8434b451781a6 0xbc34f831511ea 0x16cc28b895707be 0xe0c35486870cc2)))) (q (q (q (w 0x128c34984a10d36 0x148e017807c8a2f 0x35c34384b103a1 0x35e1c186a901b2) (w 0x118c23582bf089d 0x190c0ff87d88d37 0xc5434982ef131e 0xe0c35480d30d06)) (q (w 0xd4c06587aa8c87 0xbdc2e385028d3f 0x6d406d88930d26 0x1a0c06a87bf0362) (w 0x1a4a06dc0d901a6 0x36c34b8315130a 0x1aa43df81b5009e 0x34c34180d90706))) (q (q (w 0x16cc2c284b101aa 0x1aa428b80d70d0e 0xb7423540db8706 0xd3c44245038856) (w 0x33c173839c8a2f 0x36e06d86ac8b67 0x19fc2bb876101ad 0xc4a06dc0db0b8f)) (q (w 0x128c401484386e6 0x1ab432189549007 0x8bc3df85950cfe 0x35c33085850ec2) (w 0x14c434b40d781b6 0x35c35880db062a 0x200a06bc3830d52 0x3640d881b503fe))))) (q (q (q (q (w 0xbbc069868301aa 0x15da069c0d70d26 0x1a1c25880d312e6 0x1ab2069c3830d52) (w 0x1eea069c0d30b8e 0x19c36740d5893a 0x3661ef888c81af 0x234206dc3df1111)) (q (w 0x129c4a043838976 0x190e20786fa8b8f 0x123a330c1d912ed 0x2fc0c8448f89c6) (w 0x19fe25886ba8323 0x2462341c0c51039 0x12b437346878186 0x1a5e25887168d27))) (q (q (w 0x235a314c4ad0c51 0x14dc4b746a9897e 0xf5424283d88d5b 0xf661f088ec87ab) (w 0x1ac614480211221 0x1aee1f183e50e71 0x1b3e19683310521 0x25ea373c3a11025)) (q (w 0x1bee08884b7034a 0x22fc0bb88fd0249 0xf6408884b707c2 0x6942dd85628e2f) (w 0x11da2ddc111096e 0x1412f84d905d6 0x1c1400882a3118a 0x1bec2ea83b30762)))) (q (q (q (w 0x16ec0938125004e 0x15cc2a285a50bca 0xf841e588ab0002 0x1c5c1d084b70222) (w 0xf6420880ed034a 0xbb423b400581a6 0x85423b42eb89c2 0x15c42cf84db04be)) (q (w 0x85606982a30b5e 0x11dc29e82e90b41 0x1410a84e105d6 0xecc1d882a302b2) (w 0x22ac00086fb0baa 0x9c09283d90822 0x4441f083cb024e 0x9e06983a1096e))) (q (q (w 0xf3a10ac52b1011 0x121c244887d076e 0xba60ec8067099a 0xeca175c2e3073d) (w 0xf22176c1b50fca 0xdcc2d943b7901a 0x13861f286ca88ef 0x14f625684b10df1)) (q (w 0x182a2b8c1a50ff9 0xe622cfc6390012 0xd4c28345a192da 0xb741a8839a8b77) (w 0x1c5e10284f48e0b 0x12d40d2890b0479 0x1ddc26347bb8452 0x130c13d886a8eef)))))) (q (q (q (q (q (w 0x200e11b81ca8ffb 0x21b20a1c4bd0285 0x34c2a0480d81a6 0x15ce06985728a83) (w 0x15ba2bac0d30ae9 0x34c2a2456f81a6 0x15ae069856a8a8b 0x1ed209ec0d30279)) (q (w 0x34c10747b581a6 0x34e0698546841f 0x1bba2a3c46f1065 0x195a409c4cf0976) (w 0x14cc393481d9322 0x21b613482889067 0xd9c2a380c31041 0x102c09a4885845e))) (q (q (w 0x39437a88110216 0x8bc11f85950ec2 0x1d9c3e148898186 0x16541b3803b1112) (w 0x1f0e061822f047e 0x1ba2444c3670ecd 0xf7c377488d8456 0xc47a88938dda)) (q (w 0xe1416686e905de 0xec18a888d0656 0x1f0c26388890dee 0x16540278367038e) (w 0x166c0db85990f9a 0x30c1178885047e 0x166c2bd81b08b37 0x23a411783670a8e)))) (q (q (q (w 0xdea2bdc22f0186 0x222435b459b863a 0x1ba448f86ec8f87 0x131c090880f062a) (w 0xffc400412181da 0x4843b386f4911b 0x13c11783670f86 0x16643e685950ec2)) (q (w 0x8fc2cb87bf0362 0xd9c2a380c30af6 0x1bda090c885045e 0x100c0a1457b9112) (w 0x1e22444c6c10f87 0x222644481db0a66 0x2222026c04d0169 0x1514078c0f101ce))) (q (q (w 0x5e428884df0822 0x8bc28980c3016e 0x131418b488986ce 0x156c2bd88890b7a) (w 0xc5e1178367038e 0x155409e8179016d 0x3c420880b50106 0x15ec18b805706ce)) (q (w 0x71c3eb851109be 0x30c2ad804d0a26 0x8fc2ca822f06ce 0x484442822f0186) (w 0xd9c2a380c31096 0x15042f6404d845e 0x76c4094083887e 0x1bbc1fc838308fa))))) (q (q (q (q (w 0x12cc25684b50dea 0xd9c2898437009a 0x3b437640b5845e 0x212c377893d0d6e) (w 0x12b425a86f5016a 0x151c21b804d0966 0x30c1b3822f0a26 0x1344738622809b)) (q (w 0x1192026c0c3045e 0x1d2205ac16902c2 0x17f2078c4b90976 0x203a090c7310012) (w 0x44c21d823512ea 0x8d607681b4827b 0x252c00b82a9050d 0x1d2218bc2611302))) (q (q (w 0x1b8a2aac4ad095e 0x13d423984d70366 0x4fc0a4821a8ab7 0x15ee3cd875c8437) (w 0xc1a02dc1ff00b5 0xf4a2dec26900ca 0x129428045ed87d6 0x203a280c4150836)) (q (w 0x129c1dc48138222 0x221620c841504ce 0x143c0e383691019 0x22fe25e88609113) (w 0x19dc37981111005 0x8c40af80049007 0x12cc0d288130362 0x158c3ea87610f7e)))) (q (q (q (w 0x3b42b285cf0762 0x8c609283e10742 0x158e3a889650cb1 0x1c0e1dd87030771) (w 0x231620c8415028a 0x25a2468c0630b61 0x235e20c841707e6 0x94a473c0bb0c51)) (q (w 0x16343fa48e98042 0x158a3fac6090bfe 0x106c0f881ff0402 0x14dc2824563882a) (w 0x19da476c41506a6 0x57c1d848fd844e 0x3e42d8415b82b6 0xec0ea813502bf))) (q (q (w 0x8f447e86f29217 0x221439d4919831a 0x167448c488587be 0x158c44284c70c12) (w 0x1b7446b8743095e 0x23b43a849219216 0x7c40ff82010cb2 0x1c04348825291db)) (q (w 0x1f3426383df0e76 0xec47689190b32 0x248439183150e62 0x12bc353890b0dba) (w 0x16aa348c8d70e86 0x16ae20b841b0982 0x1a9e25c84990f09 0x1a443a681db1265))))))) (q (q (q (q (q (q (w 0x7cc0fe85748e03 0x155e2ab823c8f0b 0x70427d80a50439 0x19c3bc812b00fa) (w 0x13440a781450cc2 0x20fc2448487093a 0x158c3dd412b83b6 0x634379812b0dba)) (q (w 0x10e406986428257 0x6cc279888f022a 0x1d94407850f0f26 0x165c3b0876d0f7e) (w 0x8a40d2823d0b2a 0x34e10084d70966 0x3e409a41158ea2 0x17c10e4643805e))) (q (q (w 0x1cc20dfc1bf0386 0x12f426748ed8a72 0x1d340eb88549217 0x14cc08a49198d22) (w 0x4ac26887230de6 0x1d0c0c6870d03b6 0x1d34380875511ae 0x45648c86dd0d22)) (q (w 0x23140ec849b1215 0x3b4118412b8936 0x1b72118c3e10222 0x4ac39d823103b2) (w 0x63446b87430d8a 0x8c436e849f1216 0x1d0c0c6812b0e76 0xa2a095c6c511ae)))) (q (q (q (w 0x4ac3794231806e 0x8a40e5412b822a 0x1a46304858d0222 0x12cc380c3e3098e) (w 0x1d0c08a86c50de6 0x4ae095874d11ae 0x163437988fd0395 0x1b141f184c70c12)) (q (w 0x45446b8743095e 0x1cec08886f28e77 0x45436288d70e86 0x14b417284608e77) (w 0x4ac3aa873b0e9a 0x105c0a281150342 0x8e208ac4150296 0x1472095c14b029e))) (q (q (w 0x105c20d812b0982 0x53e10386588257 0x4ae08a845b0255 0x1c8a230c4070229) (w 0x1fd4263473b862a 0xd8408887f4918b 0x11740cf839d0d8a 0x2fc398863908b6)) (q (w 0x167412188070172 0x12cc08a818d0c12 0x1d5411488d70e86 0x4541ee84c70256) (w 0x1d5446b87430966 0x19dc230874d0256 0x52c08d41158de6 0x16aa08ac8d7022a))))) (q (q (q (q (w 0x135c279412b8a62 0x105c08a84628297 0x1186299845d882a 0x19da2d5c52d08b9) (w 0x11843a88201009a 0x215436e85ab0eaa 0x15c429687548b57 0x1bcc36286dd0222)) (q (w 0x1d0c2d581db03b2 0x117420c84170706 0x117447684610ea2 0x9642f9445d880e) (w 0x16ae07681b088c3 0x17922f9c1a70361 0x9741d945458a8a 0x88c46d40ef81de))) (q (q (w 0x129410b85ba8bcb 0x150220dc4150836 0x71a2ddc56f021e 0x140231cc4ad0eee) (w 0x19dc3ae81f10a6e 0x1bcc26386090b3a 0x196422e874d095a 0x20a20dc7510836)) (q (w 0x6ac3868803021e 0x11743a684ad039e 0x3411481cb02ea 0x75429140838b62) (w 0x23442d880830d8a 0x40c15b86090b1a 0x135c37982290a1e 0x106c26385ff0eda)))) (q (q (q (w 0x20e22e874d095a 0x2e4065814f1305 0x18242ce86770106 0x1d34256841b098e) (w 0x130c457408388ba 0x1574379414f8e86 0x12b426386090b1a 0x1d3439880830dba)) (q (w 0x4ac3aa408388ba 0x240a041c7310106 0x1cc408a8415082e 0xf22041c08307ba) (w 0x47c407411588e2 0x5dc1e4411f847a 0x30c33b412b82e6 0x131c304859d047e))) (q (q (w 0x1d3437984b111fa 0x53a0b9c08308ba 0x106420b810b0222 0x7344918830829f) (w 0x1c8c0a788830956 0x1b140418145062a 0x234422e874d0962 0x18242c686f311fa)) (q (w 0x51636e817303e2 0x1d340a289950de5 0x57c0de414588ba 0x7540b981f111a2) (w 0x1ed20a2c6dd028a 0x1cea0a7c191059e 0x11743a681450ac6 0xc3a0a2c1730106)))))) (q (q (q (q (q (w 0xc543a6415f818e 0x1d0a041c08308ba 0x20c391888512d2 0x11743a6814507ba) (w 0x22a2041c4170832 0xad422041458a56 0x108427940d981b2 0xb841424173840a)) (q (w 0xa120c8c3f302ef 0xffc23542cf87e6 0x3c0094415884e 0x4e1f988d8801f) (w 0x22e220bc0cf0c4d 0x1374148441989be 0xad62898511056a 0x3b40d280e701e9))) (q (q (w 0x110c1d186e481eb 0xcbc2d7441b87d6 0xffc1de43398672 0x7ec2f9445d884e) (w 0x137e0fe823c89bb 0x17b2280c1a70be9 0x144625f83a30886 0x1b521e6c1110799)) (q (w 0x14dc37545238a6e 0x16be1f583b88ac7 0x402008c011024d 0x25c11f41278866) (w 0xe8c2d740998132 0x54604181508867 0x862160c0830581 0x20c41142198106)))) (q (q (q (w 0x84604182108b5f 0x5aa004c0830011 0x144435040838106 0x5ae06f869d0d66) (w 0x17e22d8c0090c09 0x242f745ed8012 0xb642fac2d30be7 0x196600485fa8c4f)) (q (w 0xec233bc0090b7d 0x6b438446c58742 0x11e43d246dd8912 0x1bce23981b08dcb) (w 0x15ca386c0c70c7d 0x191a391c1f303fa 0x32c4284731840e 0x1bce37984f48e77))) (q (q (w 0x19023a1c3a10765 0x102c09b474d8f2e 0x1742fe4751833e 0x65c0cd81508eab) (w 0x1e9620582888f2f 0x18923fac0090015 0x19da401c0cb019e 0x17c39d482390e6)) (q (w 0xb6413282868e77 0xe601c87509063 0xbaa3a8c3410d19 0x112c23348558a6e) (w 0x21ce29b892c8897 0x1c1a442c40903dd 0x12ec03d47078812 0x73c239850e80f7))))) (q (q (q (q (w 0x1d12454c58d0eda 0xd443a848af87aa 0x10a413183bc8ea3 0xcfc1a785b09173) (w 0x235e16c868c91a3 0x108a46cc17b0235 0x76c44245458a8a 0x236e3df805a910b)) (q (w 0x4c23c4c1db0f11 0x1612098c0dd01be 0xb431d48db91b6 0xcfc1a7868c91db) (w 0x240e0f880b091fb 0x17b2432c80d10c9 0x9a48cc33f069e 0x3ac07a49218faa))) (q (q (w 0x17342b4892081d7 0xe8407683b10baa 0x1f2c30640f5834a 0x49c1df45cd8372) (w 0x7a2093c4a10772 0x1a041f2869d0942 0x7a61ee80dd01c6 0x1f22270c4e10e81)) (q (w 0xf9435a460d8076 0x3bc01347c98dae 0x16242e785670ba2 0x69407683a10b0a) (w 0x105617084148f97 0x1c4a0f4c11d03d1 0x21419449218062 0x1b12194c47f08f6)))) (q (q (q (w 0x186c2a346c587c2 0x8a43fc823f1247 0x1c0c0b083ba925b 0x13941a385068777) (w 0x10dc08583d489cb 0x1d240d2802687ab 0x24e2283c0ed0df2 0xd6c27f470387d6)) (q (w 0x3ac0d8435b8862 0x10c6065839e81d7 0x20ba499c1a500b5 0x248c410482f80ba) (w 0x236191808c9247 0x69411485570365 0x22e61ff88b89273 0x19aa01fc49b007d))) (q (q (w 0xf84373466b8a56 0x11de29884768dcf 0x190a281c5370a05 0x14dc34f464383aa) (w 0x1cee0ea873a8d3f 0x25122aec4b50ab9 0x12a404549418a72 0x105629b84148117)) (q (w 0xba21adc4a106b5 0x12dc40942e9893a 0xf3625b83cc9027 0x1ab209ec4b50279) (w 0xf8407a46ad882a 0x9e076802681eb 0xc22125c24b0569 0x12941ac81c1092a)))))))) (q (q (q (q (q (q (q (w 0x1f2a035c21700d6 0x143412542b587c2 0x126429a897e8497 0x1df6416877c8a1b) (w 0x1f2e05c83611281 0xc0633589190601 0x4440d282b503a1 0x2466201874083a3)) (q (w 0x9a3c3c7871025 0x8ea4a4c7d50ace 0x16140e549558b2a 0x16543ea83cc92af) (w 0x1e2e1ff878a879b 0x259616c82d30011 0x72a491c923047d 0x12e44c5496d8b0e))) (q (q (w 0x10ec2dc827492df 0x14cc4bf45b98452 0x25de2c6855c92e7 0x1aec36083df0d85) (w 0x1d041ef874892f7 0x1b5c1ef86d8930b 0x1e663cc872c9327 0x265634e83df0d41)) (q (w 0x3b43df85cf0b99 0xd0c1aa86768b9b 0x266e00f8306932f 0x26861a183550d19) (w 0x269e0fa82030ae5 0x7e60fc82090ae5 0x942104c7970a05 0x9b6137826d053a)))) (q (q (q (w 0x9be1a183550b61 0x15ce15185a504bd 0x6e24d5c1ff1331 0x17c242fc61d10be) (w 0x76c03d45f18aea 0x155e2ab85aa9363 0x13424d9c1a50b55 0xbc418242e985d2)) (q (w 0x119a4dac4a30686 0x192a0b1c42d02c6 0x15dc11a49b783fe 0x153c00782349373) (w 0x3d436285d50ad2 0x4440d283e101da 0x3d62a785aa801f 0x6e2174c1d905d1))) (q (q (w 0xdbc19047e58fca 0x26f616a828a9377 0xd561a183550241 0x25524dfc2d90729) (w 0x9024aac76103e2 0xa7412a4241832a 0x3d607a85de9383 0x270e116818f0485)) (q (w 0xa1a0ccc19902a1 0x241434249c5806e 0x80c0c98244920b 0xec202828c938f) (w 0x63423549c984ce 0x926032824888d7 0x2246fc1ff11bd 0x22b24e5c2d505b6))))) (q (q (q (q (w 0x7c434948ad831a 0x7fc062884a939b 0x1b9427d8308939f 0x19c0ec8857090e) (w 0x187429f44fb8946 0x9ec1fd83d68a7f 0xf8c257860693a3 0x180e30184c68c0f)) (q (w 0x274e20784131071 0x22524eac2ef0625 0x11fc1894895888a 0x276600d825093af) (w 0x2d24edc22f0a25 0x4fc14982db089e 0x19ec318804c816b 0x14b437149dd905a))) (q (q (w 0x24ee133893a93bf 0x31419b883713bd 0x27860ec87f1040e 0x1b844f085390da9) (w 0x16ea4f0c1d90c92 0x136c407810d821a 0x14e432944db88da 0x15b408681ca8b77)) (q (w 0x15426d84f5012a 0x237c2ca876100a2 0x69405d884b01ce 0x2ec0d28821117a) (w 0x136e46f85970eca 0x4324f1c5390e69 0x212c3fc856d01ce 0x25404c80970b2a)))) (q (q (q (w 0x15602a8051034a 0x16342a781e501d5 0x160c30c8091021e 0x14402a888f106e) (w 0x1ed2028c4d7034a 0xadc15280930ada 0x143c44788390636 0x64c3b686190206)) (q (w 0x24e42bb854f031e 0x12d402888210366 0x1cbc296873709ae 0x42dd89e30a72) (w 0x1464f081a50c62 0x76c02885390d7d 0xc1c124830480a3 0x8a4296885c80ab))) (q (q (w 0x14e4375405180a2 0x14b437c405180a2 0x2463188669009a 0x19f4365822709b5) (w 0x24e0628337106e 0x24c320804d0cbd 0x4048852d13ba 0x1444f0863103b6)) (q (w 0x40c1c0888e8123 0x15dc2a7876d0c32 0x25608c83d28127 0x157204bc33f0ffd) (w 0x26637a81a511b6 0x1f4a073c1ff0d25 0x94c0c840eb86e2 0x43e004865904a2)))))) (q (q (q (q (q (w 0x130c189849107b5 0x136e24883128493 0x25a10ac4c10429 0x11e44eb456d86da) (w 0x16ee260884288f3 0x51626083730289 0x122624484950625 0x12562fc86970cd9)) (q (w 0x131c1f283e302d5 0x131a0b5c4b10ec6 0x1f340b585ef03d2 0x8fc2ca85990eda) (w 0x16fc12882270186 0x17e40f8866d0962 0x7a6477859482d7 0xefa3e9c1ff0099))) (q (q (w 0x80402643ed87da 0x2176296879e9087 0x9ec06f80e307ad 0xddc2d848ef8986) (w 0x276414249d786f2 0x14e44bf49d984f6 0x16ac049884a93bb 0x8a40d280ed0402)) (q (w 0x4c620481308127 0x3a436281590249 0x18042e786090ad2 0x1fe43e5869881d3) (w 0x8a40d285711016 0x1abc10084d70bf2 0x101c42b81430c0a 0x14722b4c4bd000e)))) (q (q (q (w 0x14b448d847b0472 0x12f40a68147080e 0x50424f81be8d8b 0x6fe0a680dd01c2) (w 0x183434c80930b7d 0x17e42e08407113e 0x15a2049c007117e 0x18bc2fc85fb0222)) (q (w 0x38c00381db0b7e 0x6fc04986048ad3 0x1acc2b489310d5e 0x12f400384370d8a) (w 0x63409886808127 0x16742a7823d0b56 0x694100850f0c46 0x170430284b50452))) (q (q (w 0x24c45f81bf0bf2 0x4c600384d709de 0x12d411489751025 0x18bc30285f90bf6) (w 0x4c40ed81d90b7e 0x24c00380e309ae 0xf643e1869c8263 0x17ec40985890ba2)) (q (w 0x18142fc862f0452 0x1edc2df80e303b2 0x24c400384bd0932 0x12f435981310d5e) (w 0x100c48d41318126 0x3d41ec41bf8936 0x8042fd81bf0b82 0x18142fc862f034a))))) (q (q (q (q (w 0x1c0ed81d90b7e 0x21744a986af01c6 0x188a049c0930262 0x1e1c30840f592ee) (w 0x229a098c0ed0452 0x24c3554569893a 0x12b43bb850e8127 0x12ac0e246ab89ae)) (q (w 0x80410386850f46 0x172406e80e103e2 0xdcc10a46c5800e 0x1dde1f988ee842b) (w 0x89c33647878d42 0x13e23d1c0070bf2 0xf3a27cc3070656 0xf3e06e80e103aa))) (q (q (w 0xeb612c83ad09f1 0x63427cc7f30cd9 0x1a0401d840b0266 0x1b1406f80dd0df6) (w 0xf7c26386090b3a 0x1c2fc8007095e 0x1bee3e9866c8d8b 0x1a6414e88b50d66)) (q (w 0xbbc11589710686 0x1c4c8800b131a 0x1c33f85f88f87 0x2c0ff87c3009e) (w 0xf7c36286af1322 0x1b1600385c90f0e 0x374362888d0d39 0x38e00385c901c6)))) (q (q (q (w 0x1a641a5834d0439 0x21f41e781c502d6 0x1a1406b84ab1346 0x5042e482ef01c6) (w 0x1c0a680dd01c2 0x1e1c1f1849481c3 0x1a62071c0070016 0x7c40714141862a)) (q (w 0x38c039890481c7 0x1252071c68500be 0x75448281f1000e 0x17c00580e30d02) (w 0x1832071c0070d0a 0xf741f1868103aa 0x81c34b8662829b 0x38c00584a50d5e))) (q (q (w 0x1e1c342814d00be 0x182a005c0070bf2 0x2e405f807d006e 0x1c3368227047e) (w 0x167406e81bd03e2 0x12bc0a684c70c12 0x1e8c0e540e38f0e 0x38c0ea85bf0222)) (q (w 0x2c26386090b1a 0x53400384af0bf2 0x2e04987870d0a 0x2652071c3511339) (w 0x3761e180dd1172 0xd8c12587d710c9 0x14dc35986990452 0x1a9434787c70a52))))))) (q (q (q (q (q (q (w 0x1c8c0a6c575053e 0x7cc0fe86af0c8a 0x19fc0f8820103fe 0x17fc3b687d50d4a) (w 0x131c304858d04ea 0x17e40d284af01ba 0x534357416b800e 0x8040f981fd0e46)) (q (w 0x15020a6c6a503e2 0x1a94347856f123a 0x25dc304424b895e 0x88418643cf898e) (w 0x53430881550496 0x14c02c805b0c8a 0x1db40d2827502d6 0x153c2c685ff0faa))) (q (q (w 0x12bc06e84c70c12 0x2c2fc80e10f0e 0x53427c80070126 0x1db413a805b0c8a) (w 0x16742c6854f0faa 0x37426386090bfe 0x6940708787095e 0x2c00380930bf2)) (q (w 0x37600384f880a7 0x7720a6c0070cd9 0x29c138807d080a 0xb144b38231050e) (w 0xdc02580490086 0x182c0a3800705c6 0x2e406180bf0d32 0x89c3ae823f0c8a)))) (q (q (q (w 0x131406e818d029a 0x17e40d780e105ea 0x14c00580070126 0x1d8434a866c8093) (w 0x1e1c25780490b2a 0x1c04985f9034a 0x14dc2b640078016 0xd4c0658967053a)) (q (w 0x7fc35786450282 0x2c02980070402 0x21c2003c09301c2 0xa41e3400b8692) (w 0x25242be40298792 0x2742024c1a50aee 0xcf414e40538986 0x8042b040938692))) (q (q (w 0x14ac04b40a7834a 0x386032830a81bb 0x124423e824704ad 0x51e03389348283) (w 0x4ae1d0812b1051 0x5361fb82791225 0x22fa0aac7650de5 0x1c3c425416b83b6)) (q (w 0x31c37c867d034a 0x91e37182010c7e 0x9ec08480b504e1 0xb94146828b0046) (w 0x103401d824702d6 0xbf42ad40b585ea 0x9142cb87bf0eca 0xb9431f80c7032a))))) (q (q (q (q (w 0x8041998259051a 0x20ec2d541098dc6 0x214a0b5c7bf0eca 0x1efc0aa4247818e) (w 0x1e5420684fa82ab 0x92c29982e88497 0x1274372881a8497 0x121c40d427183b2)) (q (w 0x41413cc0230616 0x9c40dd81d9093a 0x121c1fe84ce820b 0x7640828003093a) (w 0xe40a4811a820b 0xe4c052821d01a2 0x121c372877910a2 0x76403d8847099e))) (q (q (w 0x41407b840d093a 0x1b8c39487b30496 0x29613e88948073 0x4fc0b081690d35) (w 0x1d24078886e81ef 0x4161d3891881e3 0x74a01cc0390eb1 0x8040aa41498222)) (q (w 0x6ee011899a82c3 0x9e207bc3fd01ed 0x41a10ec49d00ca 0x4160d7821d020a) (w 0x20fc24282670a85 0x41c0808169020a 0x3da082c1af043a 0x6bc0808107007e)))) (q (q (q (w 0x8044a38610807f 0x1b2c25b8111105a 0x80442540f7834a 0x3dc49d8748843b) (w 0x41c0808169007e 0xfe37c81af01ca 0x132407bc9cb0519 0x19424e830b05e2)) (q (w 0x127418584870ad2 0xfc00c802300ca 0x87201fc759020a 0x30c37c870f034a) (w 0x197a082c7370cfa 0x694243898f1356 0x1d2437c84b70f6e 0x19f424e81db00f6))) (q (q (w 0x221407281050eb6 0x1ca401c803f0eb2 0x247c00f85f68073 0xd14004403f8e52) (w 0x584300410586ae 0x1b8c251875b098e 0x7c19588830616 0x17dc0dd853d0046)) (q (w 0xe427082ef01ca 0x17da00fc03f0e52 0xe8417641078046 0xa2400c85f682c3) (w 0x661ee898504f6 0x16940aa81f90cbd 0x97c371832b068a 0x17dc00680f90376)))))) (q (q (q (q (q (w 0xf2c3ba82a302ea 0x173c3ea83b30762 0x1d6c26386010bfe 0x155445b83a1136a) (w 0x9dc13d82db0e92 0xec144828d04e6 0x1d0407287530816 0xfc00f81070032)) (q (w 0x187200cc7290072 0x131c300816b08c2 0x7e365874109c2 0x1fa01cc0ed02c1) (w 0xe8c1f6403f85ae 0x76c40a407f8936 0x102430880e50786 0x69410085ab0d96))) (q (q (w 0x642083c54f0e82 0x23d4283416184f6 0xc4123863f05ca 0x165c2b285d9001a) (w 0x1d04365816b0bee 0x1b8c1008333117e 0x2d607280b48323 0x1c1c22f89d90235)) (q (w 0xec05a81350272 0x1e7c42b875b0322 0x1d6425e84071262 0x205205ac6b3062a) (w 0x3c41e180190812 0x255a0c8c729093a 0x177c3df80050442 0x3c08385ab0842)))) (q (q (q (w 0x198437181a50402 0x200437c87410222 0x1df4203883f090a 0x1ca424e80f10032) (w 0x382078c1910d96 0x258c4d740e184d2 0x102c01d85f704d2 0x197c106801e820f)) (q (w 0x1b8c25180a30eb6 0xc2c001802500fa 0x1942de806d0062 0x14f408385f704d2) (w 0x64078875905de 0x1d0200fc0b50e52 0x5ac24080e5125e 0x91c2cb876502aa))) (q (q (w 0x80414682e50c7e 0x50c3ad833300f2 0x76c36581d90dc6 0x7c18a8759080e) (w 0x28e13585f6804b 0x1b9c17288f50e91 0x15f412385d30c7e 0x6940b585ab0b2e)) (q (w 0x1e408482010df2 0x1b2c0ec86e30666 0x101c0a1875b03b6 0x2d600f83150eb2) (w 0x9405a80a30e81 0xffc0a08800804b 0x6601287290032 0x17da051c0610cbd))))) (q (q (q (q (w 0x77449380b584d2 0x9439482ef003e 0x1e443640f1835e 0x41e13d83f30bee) (w 0x42078c11d01e1 0xe42be80490ace 0x3c41f0804f046a 0x7c08387490222)) (q (w 0x1d0407680250e52 0x1d6a008c1a50032 0x1be2078c65f131e 0x542b940118022) (w 0x1eb41d983b10e46 0x7fc07841098c22 0x94c4de40f18402 0xc2c1a18269116e))) (q (q (w 0x1acc4c684a30456 0x2d4144414185de 0x67c3868612816b 0xf1c21b8463031a) (w 0x20ac20e80b504e6 0x5043ad853b075a 0x424078867f009e 0x173c3b287d504ea)) (q (w 0x18042ff858d0a9e 0x12dc0d284c70c12 0x1be43ac83df0742 0x41c0ed803b0e92) (w 0xbbc00f837d0ea6 0x643a080250e52 0x4600886cb0816 0x44371890f0bed)))) (q (q (w 0x50a008c0250e52 0x6942b04019880e 0x1e7a00fc229096a 0x96193837d13c6) (w 0x232a05ac0bf061d 0x9dc00440f18a62 0xaa42d8410784a6 0x40a084c31d057a)) (w 0x5063f887bd0a96 0x50e24d83fd02cd 0x64614b835112c1 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,125908377288852),(2,886396201694690895436865437737),(3,163),(4,119860593524869),(5,1153045213960839328),(7,3984960646211910934569),(8,17046683745),(9,140203236311206),(12,2072825),(13,127557309087877),(15,571990141716308000),(18,136904298659964),(19,7261835529744121302002566739337220),(20,886463599936557923641494093902),(21,828750302903672965),(22,7674638256169058181253),(28,257522661737762750684671057940),(31,1121520017173348559),(36,93393320049403090404974596),(38,572010483016966175),(40,9482761497894420971616),(41,127008760996006),(42,604184865318402917431044898984),(45,1387155418031472669),(52,108207678930658481849253958),(53,1139527816062607517),(54,117112082702469),(61,1121530463137497257),(63,1121523316177797284),(65,633901773896676362166604251298),(67,9003056068993060470917),(68,37783285542285676277661727),(69,1044961022799421573),(70,14966800539),(72,1157563659410940060),(73,1013431426489106595),(74,74357719601440902301991080),(75,1153060607929073883),(76,9150157083689016008733),(78,1866130252360779871084523250941964),(79,127558852845736),(80,1441205210763886623),(81,1144031413340717084),(82,1108013067185987791),(83,4612217477271969505312),(85,8117549265122437005452),(90,1441185968370737169),(94,1148545463832297679),(96,9445881518899099820187),(105,314474552710761668426156384304),(106,136903963353236),(107,12147925076),(108,7424248318090267637324368723689510),(109,13208413752811003355174),(110,1148557008301703387),(112,134154714497157),(113,1013431975707672733),(115,38387859353233814460817437),(116,113945095885372421279391782),(117,140752589652175),(119,107598235323386772274356229),(120,9408884439714115485872),(122,210564999995445),(123,1044954973471834245),(128,810742502202318980),(129,1720444885033271351),(130,995412629462950021),(131,119860459266210),(132,1004424226965717044),(134,2150098843603716459575852614696964),(135,8302016731151454191718),(138,108203399286036679835312166),(140,11678318759),(141,15436464295),(143,6491138631658490816576476275875877),(144,1008926177124515936),(147,626467786025566774630070681732),(149,886461786547801479550077362208),(152,38387195256940211869229097),(158,4686022490505305563183),(160,5050778083531219365099766949838900),(161,16711983329),(162,140204712927422),(163,959370087072440498),(164,11437512807084491972649),(165,1711437685778645052),(166,75264155693709997171663052),(167,435579043897361968613270922093486078681105),(168,102266259734690),(170,15385147558008749203492),(173,13134550210374361653293),(175,1441205211233591313),(176,15503990980),(177,9445872507300859060397),(178,1153052362061512877),(179,136905574121697),(181,126035128835757662777286697),(185,1711436586065633325),(187,127558449938628),(195,9076843046387410583720),(200,8301958159064376705157),(204,837766849014022289),(219,3514721),(222,846777897163456660),(223,17114800357),(227,14093884498194169839678),(229,170428463505446),(232,35667112162821040121487401),(233,1396180759362314278),(242,130870721258093759498174490),(243,15369732309),(244,11843381719552337100862),(246,1153045214564941981),(247,136904768757944),(251,208915598639163),(260,76473118393298125115957410),(263,307041168527758110209454997532),(264,1139514621721690274),(266,140204713033953),(268,1139514621251829917),(269,103915929854108),(270,4611965270744698748960),(280,127557309087889),(282,11363649242107862130708),(288,15347970325491344474129),(291,1441205211099373585),(292,1071983719806976166),(296,13221773444),(297,13355991172),(298,14161297540),(299,1859716),(310,1031444175731146949),(311,9335047913926496256052),(314,1396172513025081391),(327,127558449922184),(328,15053020595190753755202),(330,13758644356),(332,13892862084),(333,14698168452),(334,119860593524899),(336,1639378441399312433),(339,127557107761288),(346,93997782959226897801060393),(352,9445746390018014355616),(353,1144045712428294318),(355,16711999669),(359,127007553274052),(373,1153045214430232721),(374,257522057164172478927826354196),(383,16712007861),(384,9408979023552896049206),(387,120960574849172),(390,1396180759832092725),(395,9002970490153370960005),(400,1153061709118496990),(402,127557309071529),(403,139104932864184),(404,9039904516195933970589),(412,119688268305299409180672066),(426,9335061429123894853728),(429,9445872513899338244253),(433,122408425186410819356295234),(449,1121527164670107874),(466,15436906723),(475,7261870196599025378302320429162534),(477,604186074354943536044875063464),(478,1062977070777794724),(480,1153061708313116883),(486,97020355776201198164959273),(487,4686017995155303751733),(490,1044962120431427623),(492,13208364209366676987945),(522,139103590686896),(523,123705862897680),(524,14093884494344268242975),(525,140203236565190),(529,1639370194458083372),(530,1639378441399271468),(536,1153045214430625949),(537,1099008066954502340),(538,1135037413527748780),(543,1648378493358686254),(544,1648386740299874350),(549,9445795929614452129967),(551,1144045712428351662),(558,139103590449316),(564,2039989),(565,1153051262549884977),(571,17114603665),(572,16443490502),(576,1711436585126035509),(577,1153061708313116862),(580,14899790003),(583,9408969982265559056532),(616,140754200363192),(617,274854729019115366590001463342),(621,135255165747398),(622,1387177408666705956),(623,1441185969176182829),(626,9335151509363181977757),(630,9076897086833690108082),(635,2535603289261842429467074712936489),(640,124826092412243085021896757),(641,1139538264174731440),(642,1153060608667254972),(644,140201827098822),(646,139104932913377),(648,140203236565158),(649,1720444884026638398),(650,4685968442362444513312),(651,9445872500153832145056),(656,12819169447),(657,1157564204535513140),(670,17046642807),(671,257522056057331805708100116512),(673,9187541525778134745284),(674,32947139744644019507281964),(675,1720444882952634419),(676,1711437685778645084),(678,3514653),(679,3547445),(680,15237542063728671211558),(681,1144037465621381325),(682,139653412757623),(683,30527664611779644701933609),(684,139104663568468),(686,170432825581621),(687,3547423),(688,4353710857561391382560),(689,141304223498294),(691,3481897),(692,140754200477909),(693,1769972931565568044),(694,140754468741339),(696,4686035998005652791334),(698,1842030525603495980),(700,4464391319254735290388),(701,1400652473152299037),(704,1711498158918287452),(705,38388006873147058443141158),(707,3137847),(710,3547447),(711,14499618272979467206722),(712,14942340130748496445506),(713,14161297545),(717,1144037465621504206),(718,3547457),(719,981897982155816976),(720,1153045214430617760),(721,3252569),(724,3318087),(726,15532708014095745040434),(727,77380550686333686760734924),(728,981897982156111924),(729,140752589668497),(730,127557107744904),(731,15101116585),(732,4685936917164583174191),(733,140202833756358),(734,14765695109),(735,11275370536),(736,15301902436),(739,125908847075538),(740,14228160596),(742,8458398706495535807934369781587988),(743,3416421),(744,3481959),(747,2941225),(749,3449191),(750,140752589545632),(754,1720444884563640379),(758,119860593524790),(759,16912515196),(760,33551602663459632861003820),(761,1135026966690889852),(762,9298172442926567227516),(763,17046732926),(764,1081398),(765,15436120166),(766,15033466976),(769,209465086230632),(770,12080676916),(771,4464607518428148318249),(773,9664757776),(776,1387141674270367780),(781,3137857),(787,1135030815786934396),(788,4686017987454964072479),(791,136904701657256),(792,138548934582325),(796,4686036011203080994878),(801,1044934630695026821),(806,136904701681832),(807,125908377272456),(812,1035947774888738918),(821,1148557009711014095),(822,1081374),(827,981897982156013608),(833,563017030140674077),(835,572017632325533727),(836,130857454854310),(837,981901280825409620),(838,1117012568181407864),(840,1697926885419704361),(841,4686017987455769378847),(842,1396180759362289695),(843,4464580473187998097437),(847,16980385949),(849,1044962122311188648),(851,140204713124072),(852,1148555359436914878),(853,4686036011203483729982),(854,9335097460119869898928),(856,8560316187477793742984),(860,136903963353245),(861,1035953266741813289),(871,123314344747336099095494722),(872,4464643547772507095072),(878,9445881522747390468275),(883,13134545706772720951337),(893,594544976311263261),(894,114362498228360),(896,4686017995155236642857),(897,1099008066954502308),(898,9445746397714998100125),(900,9445881522749001416890),(901,9664471073),(903,17046167583),(905,16644079736),(907,1711436586065559597),(908,15369674959),(909,17114800341),(913,1819512527668027438),(920,756690507694317608),(925,123707206213789),(929,13134550211474074664996),(934,88517128732700),(936,9150598491985956544632),(938,123155839623264),(942,1441184869798633501),(943,886458764233252442975060287526),(944,3383607),(945,14093884498192760234015),(946,3416445),(947,227057674731575),(948,1148557009912430812),(949,1153061709319676109),(950,3383679),(951,1098995421160833157),(952,1067469668241670228),(953,134702322122872),(955,1892515),(957,209460992016416),(959,2576175533993503016825790451154975),(960,1153058410315186389),(961,101712879058984),(962,1842030525804879918),(964,17181909161),(965,1139544861513105604),(966,9003074083391570215081),(967,139102516822221),(968,9445881522748867059900),(969,1720444884831944759),(971,102266461036706),(972,8486529217774857560160),(973,2629943),(974,18740564052032768300023828),(975,17181909176),(976,833251701023899676),(978,108864805871752),(979,117111746961556),(980,1396185707164614694),(981,140752589652128),(983,136905640345652),(984,139104663273524),(986,262470492037476332793191841836),(988,169882667630696),(989,571990141716308016),(990,98966516506685),(991,3416373),(992,108203546823956623799140390),(994,1153060607593390268),(995,1153060606586618013),(996,8412526037911579992116),(998,3449209),(999,3088705),(1000,176479737397352),(1001,572010482547023901),(1002,3383655),(1003,14093884494344469831742),(1004,1441205211233746973),(1005,9445872500154973159629),(1006,1387141674270367764),(1007,1008908029410410536),(1008,170978219360288),(1009,1391681012522254396),(1010,1607818055877165076),(1011,139103322202266),(1012,792359005103006873816902795324),(1013,17114554566),(1014,9002961468658854166676),(1015,1121512867863625780),(1016,136901613240372),(1018,981897982155915292),(1019,1945624866401779772),(1021,4686035995257343541280),(1022,15503991003),(1023,140752589668572),(1025,123705862881296),(1026,37783433282875301464260644),(1027,1441221706256875551),(1028,9445881522749001547998),(1029,38387896201690914952200230),(1030,314470321470415540720478142508),(1031,11437512784544503603238),(1032,1396185707164639270),(1033,11437445230550093045801),(1035,76473634987712128990462130),(1036,38388006895662307465281567),(1037,136905708437688),(1038,1139537163856953372),(1039,37783396506504934216425501),(1040,2287666510258040471572),(1041,633901772974222057192690024488),(1042,1148555905367113890),(1043,4612235516959716245536),(1046,141303955308668),(1047,8117414157133615865989),(1048,1013422629388877957),(1049,1157562007659970644),(1050,1098995421160382485),(1051,4686035995257209282592),(1052,1711436586065690677),(1054,7674566190327676371077),(1055,1121531562716471480),(1056,101165808459909),(1057,572025878662783007),(1058,1135044007711178792),(1060,11437512780696078565407),(1061,2287666510258040504352),(1062,123709958095008),(1063,936835043887792261),(1066,1139534415548121233),(1067,136905708339381),(1068,176475777458214),(1069,279253416688271392),(1070,17114800312),(1071,69292256807204661012440982612533911588),(1072,136905708314808),(1073,1720444882952609847),(1075,123708347285640),(1076,140754200207544),(1077,135255031505094),(1080,1153045214430601376),(1081,1139548160047980764),(1082,1153045214363123869),(1083,136904701681848),(1084,136904701649080),(1085,136904768659640),(1086,117112082825397),(1087,38387859416312248669560861),(1088,1022418282630906004),(1089,14295793845),(1090,16711950505),(1091,8449437547608159715461),(1092,4259615217133407037068699517697311712884391967),(1093,8301827554674377588872),(1095,1711437685778513980),(1096,140204444541154),(1097,1035953266741813302),(1099,14093884498194169970750),(1100,138548934582326),(1101,77380661402821425928437922),(1102,93701196901652660139024439),(1103,16711950520),(1104,136905574113464),(1105,14093884496545103724606),(1106,1396214298694893623),(1107,140754200477940),(1108,130881457555910523496153143),(1109,13208332683068297371689),(1110,1441249196060934199),(1111,74962182511230070920511590),(1112,140204712902846),(1113,9408956492908831801464),(1114,17114480847),(1115,1144034165945630846),(1117,1589840493758890039),(1118,208924121587772),(1119,16711983288),(1120,1148555359906676926),(1121,15503966418),(1122,314473344338429959794820833318),(1123,1148557009711120606),(1124,1139542110049312935),(1126,13134568226422474448964),(1127,990891429461409820),(1128,9335065932723052249140),(1129,17114652898),(1130,1613989),(1131,9150598490336890830968),(1132,15436488871),(1133,1400666216913584157),(1134,623995532539951397781544075412),(1135,1441185969176043549),(1136,269902968788186869195566759980),(1137,140203236507816),(1138,136353468579856),(1139,4686017987454964064285),(1140,109414628737173),(1141,9335169515514481582200),(1142,614081130122143153273781026832),(1144,15503966421),(1145,127558852673672),(1146,15503851656),(1147,136354073288824),(1148,1144052852139499615),(1149,292185285143130395669453791270),(1150,9335169517714511872120),(1151,14093884496544365264951),(1152,140204444549333),(1153,8117288054694178029629),(1155,1134960438653132854),(1156,108202698242201285109932073),(1157,136905574121656),(1158,3800308535350104834080),(1159,14295670917),(1160,8560316187477793636484),(1161,8560316187478465282246),(1162,3800308532600855928864),(1163,117111344504994),(1167,15369674900),(1168,16644120696),(1169,38386863039906499495460884),(1170,17114652901),(1172,101167217770629),(1173,9335178535360133865692),(1174,4685896366076239069216),(1177,1387155418165714973),(1179,92369514045480),(1180,4685743240939995267092),(1182,136905171460325),(1183,134155184283844),(1184,136904298971296),(1185,1153051262550024368),(1186,140752589668512),(1189,1098999269653364869),(1190,1121517267790217349),(1191,139102516387973),(1192,120960574529669),(1194,1400723392122191904),(1196,170982179258472),(1197,139103322226908),(1198,15369773189),(1199,1013431976714281105),(1201,127558852575368),(1202,123709689569413),(1203,123709823770784),(1204,130857454854370),(1205,1153061707440578750),(1206,210560637919270),(1207,140754603155685),(1209,139104933019879),(1211,238052790689845),(1212,17114800372),(1213,1035953269896061033),(1214,1153058410180968679),(1215,140754200461543),(1216,1098995421161300116),(1217,1441221703773716511),(1218,9371981942711529709673),(1219,136903493058693),(1220,136904701485192),(1221,140754200477925),(1222,16980287693),(1223,139102516822173),(1224,16980287645),(1225,8486529193585601749044),(1227,9335047913926496157736),(1228,4353701847613021872157),(1231,125908847075509),(1232,9335169515514951745656),(1233,14765695157),(1234,9408852908469007302810),(1235,1819512527667970077),(1236,197370458325096),(1237,4353679328515373391901),(1238,9445804952206936891567),(1239,8560325179281939660936),(1240,136905574113449),(1241,11363649245956488470569),(1243,85766001049653),(1244,15200572009439448866836),(1245,9445881521098727366875),(1246,127557241979016),(1247,1153045214564942029),(1248,981900731069595780),(1249,1441221702901375008),(1250,114362498449553),(1251,1441176622521909277),(1252,125908377272489),(1253,14631444613),(1254,6973441283542319628319),(1255,3578947602616963858461),(1257,208915598762037),(1258,135254830129350),(1259,1148540514217656372),(1260,127558852673698),(1261,1720444884026638367),(1262,136905574113505),(1263,1157562005512503348),(1265,1157563659410440288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277423e88850c5d 0xdcc03b89448377 0x62e0c5804283f3 0x1fea115c0770bb9) (w 0xdcc371424b845e 0x97c0a0879e84bf 0x2344370832b06c2 0xc741b885b106a2)) (q (w 0x33c1754141870e 0x40c30d80b484e3 0x1ad412f8361046e 0x9c43158667110a) (w 0x50636681410a72 0x50412fc0190dc1 0x227c03b89408283 0x22ec1c241418282))) (q (q (w 0xa8e0a086d484f3 0x1652174c533114d 0x176c1db42eb8ece 0x21c42d8430f8b1a) (w 0xd5e2b685dd11a2 0xe1e16b82dd0b61 0xe4e4bf847d1121 0x18821d3c1a90219)) (q (w 0x12d42878623061e 0xeb605f8628861f 0xa12052c4c30149 0xec6478827b0212) (w 0xb6c2d880650535 0x272448f87190d0a 0xec436c83e30d6a 0xec61ee826703ce)))) (q (q (q (w 0x18121d9c03b11e9 0xecc08483b78b7a 0xec44c987c911e2 0xece30185488763) (w 0x3820c5c2c90315 0x1b4c30282c985de 0xb4c36a831508f2 0x1b521e3c2bb0212)) (q (w 0xfb636983c9862a 0xf1c1fec26f11a2 0xec417083ec878f 0xaa416a85b087db) (w 0x118e3de869688c3 0x199a242c3670efd 0xfb432486cd08c6 0xf1c23083450dc2))) (q (q (w 0x25121a2c3150da6 0xd1436a838f0722 0xf0428443458212 0xd1415186de871f) (w 0xafc15d838e8547 0xf841e6815e857f 0x1b3431586d70f06 0x132c26882e50936)) (q (w 0xa8c13d82830db2 0x146c21b851f043e 0x1b7c25c8109063e 0xc7e3f58273068a) (w 0x17c21e0c22911fd 0xae40bc81f70e2e 0x2dc0e385130966 0x170c2af87650eda))))) (q (q (q (q (w 0x8bc1c285cb0b8a 0x199c05bc4d706ce 0x199a0bcc25f0db6 0x1b8c0bc82b98186) (w 0xa8c19582cd063e 0x27520bcc3450dbe 0xd74084831f897a 0x97c27782a306fa)) (q (w 0x16c415d83450dbe 0x277a084c2a902f2 0x42415c8667016e 0xd1436f825f0546) (w 0x42616686db0656 0x5e62568603111d 0x2312151c3670ccd 0x4241db43458222))) (q (q (w 0xc921e3c03b0dfa 0xd1435a43258816 0x1b4a1e6c40b0db2 0x16dc1e443ed862a) (w 0x9ec3e483b10da6 0x13bc12f86df1326 0x121e1b389da88c3 0xec436984150791)) (q (w 0x13bc12f86df08c2 0xf8c1d186d8882b 0xeee1ee86b50776 0x125636a85230ad9) (w 0xd3c34281070b6d 0x139c36a849510e6 0x128421383bb0f2e 0x97c36f868508c2)))) (q (q (q (w 0x16c21ddc41509de 0x10563428107137a 0xec436983150775 0xeee277825f0dbe) (w 0x1b7c302895d0791 0x9ba1e4c4ef04be 0x1b4a0f3c1e70e32 0xa20f3c1e70792)) (q (w 0x235414443c9886e 0x11861498552884f 0xe52265c4c1118d 0x1b5429182e111a2) (w 0xc541db86d289c3 0x13e6277825f0dbe 0xc5427c826f0da5 0x13bc12f86df04ee))) (q (q (w 0x1b5227cc4e104df 0x273428244fb84de 0xe7c08380b90856 0x148c24a82e111a2) (w 0xeec342826f0daa 0x97c36f866704ee 0xdcc27d426f89de 0x9dc27c826f0dc6)) (q (w 0x7c4349866684df 0xeec215834f0a0a 0x1b5429183570172 0x13e6277825f0dbe) (w 0x6342d483c908cd 0x1f5434988e7134e 0xf2625684c70bfe 0xb2c12c804510cd)))))) (q (q (q (q (q (w 0x1074228862b119a 0x199c11783c9016a 0x18042ce85cf1386 0x1b641d084c70c12) (w 0x192420583f30d6a 0x3ac1a583531226 0x13e42d882b306e2 0x1b5c1dd86db095a)) (q (w 0xb8424a826f03ce 0x1b5429183570172 0x116277825f0dbe 0x1304335837309c1) (w 0x11636a80450dc6 0x13bc12f83fd0dbd 0x1144c683ec8567 0xf26277825f0dbe))) (q (q (w 0x97c36f83150089 0x252c30243fd89de 0xacc1fe86d30f62 0xace1e485b105e6) (w 0x1121e4c4470995 0xacc1e486e30546 0x130c1e6801a87fb 0xeec11b83130c0a)) (q (w 0x1b8c25682d504de 0x97c36f82b30792 0x1b3433383fd09de 0x102c1e389128793) (w 0xeec36c83450d6a 0xd8416a829304de 0x79c3668237095a 0xf2433383790dc6)))) (q (q (q (w 0x13bc12f86df0566 0x79c1f989d883cf 0x79e15982d50d0a 0x9be22383790995) (w 0x1140f382ef07d9 0x116277825f0dbe 0xe52052c3eb0149 0x23441b980dd070e)) (q (w 0x4241cc40dd8a52 0x118c32441e7873a 0xd1601886048567 0x181403289870dbd) (w 0x4444d483ca8777 0xc9435a43c78962 0x9ec36c83a1078e 0xec41a2828704e6))) (q (q (w 0xedc08486cd0776 0x19448f86d704d2 0x11437041098c0a 0xc7e129831e868b) (w 0x16c2182c8e90609 0x1daa1d8c36d06e2 0x62440443b78a52 0x20e271851f0106)) (q (w 0xc7e177894d063d 0x20a1ddc0cd072d 0x57a1e3c4a30a52 0x1740c843c98452) (w 0xfec48843cb8196 0x1fa1e6c03b04f6 0x4a409683d70502 0x1fe25d83a30806))))) (q (q (q (q (w 0x205a096c27b084d 0x2fc338428185e6 0x93c28043d78c6a 0x17ac2c7856b049a) (w 0x5c41528159087e 0x20e445e82b70636 0x228c287823d111e 0x153c3b685970c32)) (q (w 0x13bc25685770f7e 0x19da0b8c20109ae 0xa22126c33d0692 0x93e129825107e6) (w 0x20921f6c2610b69 0x3c6078832102fa 0x135423880690a49 0x8f40ac84f280d3))) (q (q (w 0xdb41ce4159840a 0xcf41a4868c82fb 0x109e24c897287fb 0xe4a1aac34b06a9) (w 0x32441743938a5a 0xba624c82e8887f 0xe3a15fc379057d 0x10442f8438f86f2)) (q (w 0x9e0d2802688a3 0x43a24ac4b10fa1 0x37c4ec410f853a 0x3a61f080e881bf) (w 0xe20a6c2930299 0x129c02a403987c2 0x2de06180b680ab 0x12c023817f0085)))) (q (q (q (w 0x19d41ef86728087 0x1d1c1ef873e808f 0xdf43a683968097 0xf4c0bd809482ff) (w 0x13a44dd409588ca 0xf94364417b8a62 0xb5c16542938e7e 0x1ff4131810e853b)) (q (w 0x5861e18161014a 0xb2e39586e70e59 0x119626c831b09e9 0x21a265c2eb1305) (w 0x7840e7408787de 0xd040f641e183c6 0xc3e114830e83c7 0xf4407d827f0129))) (q (q (w 0x10cc38183a30986 0x1ea04ac4a907d6 0x564086407b83ae 0x6ac0d484730392) (w 0x3341a988548393 0x3ae075865883af 0x9fe29a83530861 0xd4c13f82d901d5)) (q (w 0x145a13fc5350ada 0x186c45142d98196 0x7c405f822f1306 0x26fc1b0867505b2) (w 0xd4c26a84e30e92 0x9fc3a281d70c6e 0xf74104897a87d7 0x84c05f822f0da2))))))) (q (q (q (q (q (q (w 0x1d242aa82d903e2 0x18dc35083730cea 0x9fc3a2835b03ae 0x3ac1a981ed07d6) (w 0x3ae29b83530ada 0x8a40e781c90395 0x76426641c98002 0x7b612f87af03af)) (q (w 0x826154833d0be9 0xe642d0836d0be5 0x9410482dd00ee 0x59e2038166804b) (w 0x21a403b80250739 0x432012c3730a5e 0x1e740e5808102ae 0x1d842a6809b013a))) (q (q (w 0x15fc31880bb03be 0x16c07682390aee 0x69438a874f108a 0x87c32e80570cf6) (w 0x20414184d08103 0xa6c0c4873f001a 0x13a428d851f12de 0xafc2f981e310d6)) (q (w 0xe641ce832b0552 0xdcc29784b90d5e 0x1b22040c0250e4e 0x8ec0ca809b910a) (w 0x89c02d87bf0b2e 0x197433d863d0c62 0x20405c80cb019e 0x1bdc0d280250e4e)))) (q (q (q (w 0x9629784bd03da 0x20602b86311041 0x12f411481ed034a 0x2e432e80250eb6) (w 0x197204ec6f7073a 0x69405c80cb0102 0x2ec31889228103 0x6944104157846e)) (q (w 0xf4c21b83c08313 0x78e24e816683bf 0x1c9c06583890139 0x15c0ab409d83c6) (w 0xdc42f983510cba 0x2741ce817d06c2 0x1bdc33d80250eb6 0x76437081e30e4e))) (q (q (w 0x1efc120409d913e 0x2e4067805b0c7a 0x10c41cf865d0c62 0x1d6c11b809b013a) (w 0x1bdc0d2867b004a 0x1c9c44f81d90dc2 0xdb4313409b83c6 0x76437080810732)) (q (w 0x1d6c44f86f7046e 0x78c393867b004a 0x236c0e740818136 0x17d40d288750cba) (w 0x26c04082a90722 0x12d411b81e30e4e 0x227c0ec86f70dc2 0x278c012875b0cf6))))) (q (q (q (q (w 0xab4489402586fa 0xb041474081850a 0x16343ea875e8137 0x41a04ec6090bfe) (w 0x102c32140e381c6 0x7c42bd81ca82af 0x3e40ab81bd0216 0x1bdc113865d00c6)) (q (w 0x221c149869682af 0x16543b081cf0346 0x12c40de81f10476 0x175c092417d844e) (w 0x1d1c21b811107b2 0x13041b983210a36 0x239c3ad8531091e 0x39407f873f0526))) (q (q (w 0x55c364819502fa 0x33c31e80b90dee 0x1f4065865d0cf6 0x167408f412580c6) (w 0x974024411f8b1a 0x5f60f886d082af 0x8c20f6c9290bdd 0xc54393420984f6)) (q (w 0xf8c04f87468427 0x27e36483dd0526 0x17ba120c3150e69 0x65442d427f921e) (w 0x84e13f82128507 0xdc413b818b0491 0x444021884f0e8e 0x72c171803d0216)))) (q (q (q (w 0x182405a858d0c7a 0x1b2404f84c7092a 0xc5439a873b0196 0x89c2f780310962) (w 0x62e13f87270cf6 0x72c0e781ab0219 0x18244e381f50b1a 0x27c26384950d2e)) (q (w 0x12c438a874f0d92 0x90204fc0bb044e 0x197404f81d5024a 0x19ec00680310316) (w 0x27e13f87270bde 0x4e4086c45512d1 0x62e20589af0036 0x102c0c5827b135d))) (q (q (w 0x90623f87ec8317 0x7b204fc09f0ded 0x27e04f875703b2 0x4920f6c4690ead) (w 0x7b404f85ef00ea 0x84e10981ec824b 0x12c426387cf0169 0x1dc092427f844e)) (q (w 0x27e1098735013e 0x1b4a092c339111d 0xa4e18a82138212 0x3c2156c3730da9) (w 0x5ec241838702ca 0x3c629886850886 0x3c44c9895d0c09 0x3c60a086df07ba)))))) (q (q (q (q (q (w 0x1b520b2c5310ffd 0xccc10942938526 0x6660ce81988427 0x1e220cec33b106d) (w 0x121433342bf8a5a 0xb34172862b018e 0x42436983330036 0x31e0a086d504be)) (q (w 0x8c24282cd0649 0xccc0ed89af0cce 0x1b5412f81090da6 0xcc063827b0282) (w 0x1b5415c8605081a 0xafc37140338282 0x84c12f40338066 0x1b32063c1410daa))) (q (q (w 0x6c30240338066 0x84e4eb82db080e 0x121416684070515 0x31c01b86670186) (w 0x188c2ce83c90c56 0x84c37183610206 0x1ad412f81410daa 0x31e18886cd0066)) (q (w 0x97c114896d0205 0x1fc432686d90222 0xa8c01986b5117e 0x50436a81bf0dc6) (w 0x1b640ca89148427 0xa24172827b0c56 0x30c3028031051a 0x199c11381410daa)))) (q (q (q (w 0xcc35a84070d9a 0x12dc08888fa8283 0x9ec36c83a107c2 0x1054179831304e6) (w 0x199c113814104ca 0x101c30286cd0062 0x1ad425e82130dae 0x5ca019c0c70066)) (q (w 0x31e10281930ef6 0x1b7a0a0c2290fb1 0x79a102c0330526 0x79e102853106e6) (w 0xacc370826f01b9 0xab4065866701e2 0x1b3401986df03ce 0x67206ec20506fa))) (q (q (w 0x42436983450f7a 0x2e406e86e30d9a 0x3c610280cb0c92 0x1db40e383611099) (w 0x20dc11f832b0b2a 0x1b3411482050962 0xcc36f80dd0dc6 0x2ec33341098f7a)) (q (w 0xd5a084c6490212 0x16da0cec2050a6e 0xd441a083b101c6 0x1b8408482050d0a) (w 0xc441cb4109833a 0x42417085b7033b 0x722078c0f1040a 0x12c436d8605001a))))) (q (q (q (q (w 0x167401986df0d9a 0x18043b286090b1a 0x1b62022c0450dc2 0x131c1f187c902c2) (w 0x81436684b1008a 0xcc36f80dd0dc6 0x72a019c0f10d6a 0x8343ee40458222)) (q (w 0x14dc3ed40dd80ae 0x42618a871e81e3 0x47e2a7811f0c21 0xe9a0b0c3791165) (w 0x55c01c41ab8356 0x46a01cc1a5046a 0x11f431741578306 0x83419d87e28393))) (q (q (w 0x9ec00d40dd81ba 0xdb43ff41e787e6 0x52c0ae81b8840b 0x5c14c415d8416) (w 0x19340ed8876802f 0x82e29a856c8373 0x2282012c0250e69 0x1efc42f41c98392)) (q (w 0xcac0b5421381da 0xb8404d42138426 0x6ee0dd86ea8137 0x20e4195841d0fd1) (w 0x153c2cb8619111e 0x80426b82e10f7e 0xb5416d85ec84bf 0xa4c03c88f48527)))) (q (q (q (w 0xa8e25d83f1107e 0x210c34188cf0065 0xa8c18e86690e1e 0x135c0dd82f511e2) (w 0x2da151c3930df2 0xa5c4898669059a 0x1ba4199827b0de2 0xa4c0a6837a816f)) (q (w 0xdf41f881b9016e 0xa8c1c986f90376 0xa4c09488f4816f 0x1244179818700a6) (w 0x2dc23c8313099e 0x14e1f884bb04f6 0x14e02984270ded 0x1ea05bc4530515))) (q (q (w 0x4b40c5407b893e 0x26c401d83cd08fa 0x4a61fb82f503b6 0xfdc1c5801b0bed) (w 0x1244189847d12fe 0x9ec25d81290c5e 0x7c41a380b0829b 0x212c45b865f0eb6)) (q (w 0xaf400e89cf043a 0x69407682270186 0x19f4230801b12c6 0x1cc03b80790066) (w 0x53439b81d90bee 0x72431784910626 0x12ec3a081290d96 0x2c613d83f700a6)))))))) (q (q (q (q (q (q (q (w 0x2184326807f016d 0x9ec058893d1316 0xbb203fc4bb07ee 0x1cda058c1a501da) (w 0x12744ee80b78022 0x24fa03fc07f0e52 0x1db40ef4129893a 0x223c2c1860f0216)) (q (w 0x89c2b0414d89ae 0xd8407a8512830f 0x186207ac2290626 0x62e100888f12ee) (w 0x26c423e889100fd 0x10dc13d80f48373 0x26c423e847f0706 0x1ec01983f90976))) (q (q (w 0x72a03dc1b900a6 0x3d600081cf0356 0x6ae029822900fd 0x6aa0dcc49f03ad) (w 0xb1c01941ab8726 0x6e60dc80328377 0x4ec0c785570845 0xadc2c884d30bce)) (q (w 0x40c287831b054a 0x188c447810389e6 0xcc0d2811f0c32 0x425d83c310ae) (w 0x1ec35f872f0356 0x1fc26b8053096a 0xca09dc3f10726 0x4ec100818f90ae)))) (q (q (q (w 0x9209dc4bb07e2 0x40a09dc13b084e 0x1864311888f117a 0x425a84d7023e) (w 0x1fa081c201034a 0x143401281030726 0x4ec1e180530356 0xb741b6867683af)) (q (w 0x32c21885a10732 0x53419d832b0f42 0x1e0403f847d0d7a 0x21e429c839313ba) (w 0x69410081d707e2 0x9402984bb098a 0x6ec03d813b0a1a 0x53603c89888277))) (q (q (w 0xfdc317847d12f9 0x75e11481028377 0x29a0efc0ed0439 0x75a10ec2270186) (w 0x40c33241d789de 0x8041c9807f009a 0x1ec1e182c70066 0x6ac09d84ef00a6)) (q (w 0x40e1e4863280ff 0x193403f84270e7d 0x149c04141ab80f6 0x212c18e89028527) (w 0x89c061801d0be6 0x19ec0488963057a 0x1e40a683130036 0x12442f7807700e6))))) (q (q (q (q (w 0x9ec0e481a501da 0x7b4019862f0376 0x4ec25d84c50d92 0x6ac03f805300f6) (w 0x6a029c42707ee 0x244e0401b92ca 0x1ee39886c880e7 0xf0203fc2df0775)) (q (w 0x7cc41040918b0e 0x135c048855c8277 0x4fc21a89428123 0x244c2d782c30302) (w 0x8a4053414d85c2 0x69411488208303 0x128c18283088357 0xc5435f41bb8686))) (q (q (w 0x7b62c6880e8393 0x3ce12e80f305d9 0x146c23384d50b01 0xa5e03087a684bb) (w 0x16f2151c3150d7a 0xbbc45a8105820a 0xe7c1ba824c855b 0xdbc1cc42b3873a)) (q (w 0xacc16b824d0cee 0xfcc344400b8016 0xace3fe801a849b 0x16fa02ac26700a9) (w 0x1ada15cc2ef062e 0xae433b42bf8962 0xae63f582ef116a 0x8a430488a90bfd)))) (q (q (q (w 0x25ec26342c1896a 0xb1e4ae85be8587 0x101c170809b0101 0x1e4005898b0f56) (w 0x2e25c879f00ee 0xfa04dc5dd1045 0xb7407842d986e2 0xdcc137867701e3)) (q (w 0x11244d6851c85bf 0x61e061818685db 0x80425b81a50cca 0x131442e87830d6e) (w 0x1992182c0530d86 0xc1436583099086 0x11a401943058d92 0x17c0194305860a))) (q (q (w 0x1fd410385f280bf 0x7660ec80328623 0xca0e1c1c30065 0x19c01941c18382) (w 0x7160e2803280cf 0xca0dec1bd0065 0x127c019406380c6 0xc6e2528032862f)) (q (w 0xca18ec4ab0065 0x75401943258952 0x3e607c803283ab 0xca0d6c1ad0065) (w 0x3fc01940fb81f6 0x7760d781dc81ff 0xca080c1af0201 0x1dcc0194217842e)))))) (q (q (q (q (q (w 0xd1643e80328673 0xca1abc8830065 0x221c01942118422 0xdbe440803286b7) (w 0xca036c06d0065 0x24a401943759192 0xe0e48b803286f7 0xca1c3c99f0065)) (q (w 0x243c01940d781ae 0xe2e4d180328713 0xca10dc1af0435 0x1ac01943918dba) (w 0x49e0d7812680d7 0xca045c08b0065 0x51c01942ff85fe 0xe4e0d78462828f))) (q (q (w 0xca04ac0950065 0x904019409f813e 0x1560d780548067 0x6be39280530e41) (w 0x19b2043c3a3010d 0x6b424b42418012 0x7c40e243a789d6 0xeee1b989448763)) (q (w 0x1d4443a88d7073d 0xdbc1df43cd8bba 0x456236811487a7 0xfec12485210a49) (w 0x124424680bd089a 0x2f613d84c30626 0x22d21f5c9510e25 0xdcc0b243ef85de)))) (q (q (q (w 0xfc6003825282cb 0x81c34b43f78b7a 0x944038886687f3 0x1c600385bd07ee) (w 0x9a41fbc00704a1 0x2222038c071060e 0x5c143430789ae 0x1dbc14c40178606)) (q (w 0x9dc23c82ef002e 0xb840388371000e 0x1d9418884f4802f 0xf7426b84c70c02) (w 0x9442dd8285116e 0x242f984af04a6 0x5c1fe810f0126 0xd241a682e103c6))) (q (q (w 0x1c4195834b067a 0xd3c083401785de 0x11d44844071867e 0x59a049c7d5039a) (w 0xddc28d410f862e 0x70a0f1c4c109d2 0xc0e23c848900ee 0xc462ee88fd073d)) (q (w 0x98c21483ff0771 0x15740f0820e867b 0x12d42ce858d047e 0x7fc2b041e18452) (w 0x4442b84349834a 0x3de1ff80f68697 0x212208ac5d10229 0xc3a1a6c75d0f36))))) (q (q (q (q (w 0xccc0c5430f8222 0x1b9c00a80268317 0x1200ac1a5046a 0x1d843ea880f0442) (w 0x3c4d984210aee 0x6e2002c4b70222 0x702007c4b90a5a 0x1622013c21700be)) (q (w 0x17c03e4115822a 0xe03080028773 0xfee00385930c9d 0x1ca02ac3ff00a9) (w 0xfec1fec2a905aa 0x1ca02ac05505e2 0x1e3414482ab0576 0x124413384a7080a))) (q (q (w 0xfec003859305e2 0xff41c3405580aa 0x15617883fb00aa 0x49a155c2530509) (w 0x95c144835f0076 0xaa417082530536 0x171c07083ff0556 0x1c02a83450006)) (q (w 0x22ba001c267094e 0x25aa02ac10b0222 0x1d7435b41278a62 0xaae304859d04cf) (w 0x131c1d580030d81 0xcdc10081550556 0x99a0aac0170d7e 0x11b433281550b2e)))) (q (q (q (w 0x1afc19b848109ea 0x19da0aac201002e 0x22d415182ad0536 0xbbc00b86bf0d02) (w 0x1b2c0aa864704cf 0xa8e1b3841882ab 0x5c35f830902a9 0xbbc03685be82ab)) (q (w 0xb0a0aac1550557 0xc47886b70962 0xaee0f385be855b 0xe1416682bf0586) (w 0xc06282ad06c2 0x1f3400b86bf066e 0x55430b81b70c2a 0x71c1178664857f))) (q (q (w 0x99c15686cb06c2 0x18543e6860f0eda 0x55615f864702aa 0x55425682670d95) (w 0xaaa0aac2bf0c8e 0xfbc36586650fa6 0x1afc1ac89970c8e 0x99e0aa86c9002e)) (q (w 0x5c35f87d30715 0x6ec083426784ce 0x1e3c25186810572 0x6ee17781550d92) (w 0x1b2413389910c8d 0x19940dd86cb02aa 0x55400c86c682ab 0xc1400b86be8377))))))) (q (q (q (q (q (q (w 0x5560aa86c70376 0xd220ddc4b90525 0x7a44c14267818a 0xadc2f24293845e) (w 0xa42155c8e10a8a 0xbfa148c36906d6 0x6418242ad8806 0xafe18a86c70573)) (q (w 0x1afa161c1550d7a 0x5e2161c2c3058e 0x14c40ee86cb0762 0xa1c26488d50d8e) (w 0xf742df80311082 0x11e40408489126e 0x41c16983710bba 0xd441a086c90cee))) (q (q (w 0x554340832b06a6 0x2132040c0cb0586 0x16fc0c8867706da 0x24dc065808112ce) (w 0x1f1c17682188103 0xa20c8c2db0856 0xa62d385eb0882 0x1af404082bf0d7d)) (q (w 0x111c1c7408182aa 0x15b404d42bf820e 0x1afc29c800a8137 0x24cc35b400b8572) (w 0x14e400586cb04be 0x6435f86c9021e 0x55435e82b9080e 0x702005c0810c8e)))) (q (q (q (w 0x1dc03786b7114a 0x18240f8831b0b1a 0x191c263869301ce 0x2c36384ad0102) (w 0x706332822f0172 0x1b1c16182bb12f5 0x70404d42b98016 0x223a04dc2e10572)) (q (w 0x26c364807b0676 0xae426386010eca 0x191c0aa86bd095a 0xb8400586c70102) (w 0x13d444e86b68137 0x130404086c900f6 0x7042b682de8383 0x1824300858d0eca))) (q (q (w 0x25ec19584af098e 0xdcc47187ff0d86 0x1b1c161809b0d96 0xd3c039409b8016) (w 0x20c1d283a709da 0xc6c1c884430e12 0xdcc260866b042a 0x1b1c04d81c880e7)) (q (w 0x26e0aa86bd0016 0xcec0bc82e10571 0x14c4364807b0d96 0x191c0aa86bd0a6e) (w 0x26c00586c70102 0x1b1c0aa86bd0392 0xd3c3e2400b8016 0x2061b6868c80f7))))) (q (q (q (q (w 0x1ba204dc83509e9 0x9ec2dd4155920e 0x7064e5828682f3 0x2a09cc1390015) (w 0x1ddc12740fb81f6 0x93e2e787428393 0x1efc3b2809b0fb9 0x4d609a800a8137)) (q (w 0xae612882530f49 0x12fc469827b09b5 0x88c0c985748577 0x270c3c2823f048a) (w 0xf0415b84508447 0x1902122c4730a8e 0xf5a161c0c50186 0x14dc03d42c78e16))) (q (q (w 0xae601d82b880f7 0x1962169c3f30d45 0x17e425882d303a2 0xa6c14c825304ae) (w 0x74600585c1052a 0x69402787b90469 0x128c2fc830b0962 0x94412a81d10b92)) (q (w 0x74600585c107ca 0x90401b827f0c15 0x19641f1825110ce 0xa6412b825305a6) (w 0x1c4c00582950536 0xb944e242358032 0x8d418a85fc8483 0x9440e883570b92)))) (q (q (q (w 0x1e2a0e8c0190e26 0x7442fc42358942 0x17bc11a80070572 0x2a0e8c25707ee) (w 0x12c418642518816 0x1fe1a8807e8573 0x6ea05ec3790179 0xc6c01341bb8932)) (q (w 0x74e25881d2804f 0x151207bc26b01ed 0xc941e942d3881e 0xbc600b86ac85bf) (w 0x272182c40f11c1 0x12b41d9409d896e 0xc2e04783928613 0x39a02cc05901e5))) (q (q (w 0x11b403440e78176 0x1ce295807280d3 0x1344079c1db0015 0xc36204800a83b7) (w 0x2a0cdc19b0015 0xfd400543458802 0x67e0cf800a8693 0x2a0cbc1970015)) (q (w 0xec0054035806a 0xbe017800a8077 0x2a07cc0f90015 0x3f40054117822e) (w 0x7560ea800a81fb 0x2a097c12f0015 0x4cc0054137826e 0x46608e81188017)))))) (q (q (q (q (q (w 0x682080c11d0201 0x4740ee4133823a 0x6862598306823b 0x77618a80030b91) (w 0x12f44c584570509 0xefc0b48100850b 0x133a080c49b0a86 0xa142a1416981e6)) (q (w 0x94c1ff871304ae 0x774090428587ee 0xa5412983f702ee 0xa141ff82990536) (w 0x77601d828882ef 0x804109428584a2 0xa12109c4c70c02 0xc1e00383f704a6))) (q (q (w 0x167a1abc1830231 0x19b42fc827f0482 0xa6c14a825307ee 0xc1c1f280070532) (w 0x9040bb85c08483 0x8dc15c4177800e 0x3cc18681ee8483 0x80400285c083df)) (q (w 0x7440ec85f90202 0x14c2fd825707ee 0x1618381770e26 0x17dc183834b0bf1) (w 0x17f402985fb0a5a 0x1c4c00284d10a72 0x1c4c17f81d102ee 0x5dc389840702ee)))) (q (q (q (w 0x12602c8048800b 0x72c0d481750489 0x8a41e08173039e 0x334445405989ae) (w 0x1f5a080c03d033e 0xb8447941758c46 0xf6c08c834882ef 0xc84221848b07a2)) (q (w 0x66c0cb81508353 0xec128828a8337 0x2061b8808083a3 0x91611484b5039d) (w 0x2564120c2410dd5 0x8640574257895a 0x93408b88df0ca6 0x95c28983e5086e))) (q (q (w 0x188c45184d70e6a 0x166c19182370b2a 0x1bac3b0858d06c2 0x7412083130e56) (w 0xa24179802104d6 0x79c01882d51396 0x9ec26186990a16 0x1faa10cc5fd07e6)) (q (w 0x9061f7810504a6 0x1a6412083ef0241 0x84a14ac0610f4e 0x16340e9421387ca) (w 0x1cb416581110baa 0xa3413285fc83a7 0xa66128803b05b6 0xa6e08389cb03a1))))) (q (q (q (q (w 0x21415c89550151 0x66c0ea8077058e 0x2c09a818d033e 0x78a042c01d0046) (w 0x93a054c45f08aa 0x1cac3cc858505fa 0x39407e82b90af2 0x2a409b800b03aa)) (q (w 0x1bac1138085051a 0x1fac13d86710e5a 0x1a643aa85fd0536 0xa64128803b0e3a) (w 0x74c1814085852a 0x7401186eb0156 0x17f43aa83ff04b2 0x164c1ae828b050e))) (q (q (w 0x2f4137837905aa 0x1a640908107116a 0x44404e84c68153 0x1bac25783e3013b) (w 0x1fac139827b0e5a 0x1cb4139809c8157 0x79c25881c10f32 0x1bac018826501ee)) (q (w 0x27616d80ab0bfa 0xa5404280ab0152 0x27604e8298810b 0x48408382d503a1) (w 0x2302054c6990152 0x9ec08d81570892 0x2a43f5837709d2 0x21614a8085013a)))) (q (q (q (w 0x1cd204ec0a703a9 0x89c36840a98426 0x46e113818881ef 0x173c2b385d10029) (w 0x55e2c285890f7e 0x626042800f0e65 0x694024c0491365 0x3cc38e86eb07c2)) (q (w 0x8044bc885d093a 0x14c39683a10312 0x1caa0c4c0850e66 0x1ccc0c4819b837e) (w 0xba40124189810a 0x21439984b90312 0x1e04028883e810b 0xc2c37541898d4e))) (q (q (w 0x19c40e9c6530e6a 0x93c4c68120849f 0x1ccc1f283ef0156 0x93e001872b00a6) (w 0x2a20c4c4b90311 0xfbc0558121131a 0x1cb40c48733095e 0x214001872b049e)) (q (w 0xf7404281d28153 0x17f2054c6710152 0x128c1f783551296 0x1cca054c2ef0152) (w 0x1faa054c0a90e36 0xc7417788dd0706 0x74c1f7835483a7 0x2a4033838b0d32))))))))) (q (q (q (q (q (q (q (q (w 0x106c39540a9810a 0x74e029873307ca 0x14c39983f90dd5 0x1e42127c27b03a6) (w 0x7c40ff831b0a52 0x14c39982658d2e 0x74c12787350dd6 0x2f413d81210ce2)) (q (w 0x194c02987330156 0x9bc09041d3810a 0x89c40f873504ca 0x1cb41f184af0ce2) (w 0x21432986eb0156 0x1a9c02840ab83a6 0x12e420188611316 0x1cac01c86ea80a3))) (q (q (w 0x214329805700a2 0x74c39680a90e3a 0x1ccc00780ab0e66 0x14b40ed400f8156) (w 0x14618681888073 0x16f440f83550e69 0xfbc37585fd044e 0x1cb425780030f32)) (q (w 0x17f413481dc8153 0x194c054834904f6 0x2a402887328153 0x1460428671001e) (w 0x1ccc25b80530e59 0x15dc3b082b9039e 0x1bac4998227034a 0x2ae18680388153)))) (q (q (q (w 0x194c33880a90e39 0x4e2028c051010a 0xdec07c80d1033e 0x21401d82510bfa) (w 0x63a007c00f03aa 0x1440074085861a 0x8bc05a8634801f 0x1cdc329874d0192)) (q (w 0xffc2da4051801e 0x41c4de40a984c6 0xd6a068c6990242 0x72c0d1811103aa) (w 0x21c2c6872d048a 0x18c07f84c70c12 0x8a42568257064a 0x19c42fe800f0e6e))) (q (q (w 0x1cd404e8138810f 0x3f41de845d08b2 0xb9439682c707c6 0x9ac144828d04f6) (w 0x3c39b8229095a 0x1bac04383dd0bfa 0x7c40ea81bc810f 0x19c416384cb0432)) (q (w 0x17f41b0812d0042 0xa2406882f31186 0x23d413d82e505b6 0x1cdc1ee83e50f32) (w 0x21c39586eb001e 0xb041ea81ca8043 0x1cdc304858d0452 0x131c1f9827b001e))))) (q (q (q (q (w 0x1cdc25686eb0042 0x2e40be4087801e 0x3e40ea807d037a 0xf3c375409d80c6) (w 0x3460078737095a 0x1cb406886910139 0x842638229010e 0x3c39b84ad0dd6)) (q (w 0x1db402c40218bfa 0x18042ff858d0eca 0x49438e40598c12 0xbfc43d85a30402) (w 0x1cdc39786ff0632 0x225c15b8733001e 0x16343b28623038e 0x14c39684b30b0a))) (q (q (w 0x8a401087df0e66 0xbfa043c00f0e6e 0x3c39b80870aba 0xf840ed85330e6a) (w 0x1ccc029872d07ba 0x184204ec6eb0042 0x16143dd87bf0246 0x3cc0ec88130402)) (q (w 0x3c39b890b0452 0x1bac24d80530e5a 0x1ccc1ee809d0e56 0x6439a409d8042) (w 0x84399809d01a3 0x840688732813b 0x14cc18681da81a3 0x42c0c6813681fb)))) (q (q (q (w 0xc343ef890a8243 0x732091c0210e66 0x69406980870242 0x1cdc25986ff0452) (w 0x34418687df001e 0x48c24e871d062e 0x8439980530e5a 0xee432940878dd6)) (q (w 0x223c11f833b0172 0x16143b087650b2a 0x3c39b82290396 0x14c39686eb0222) (w 0x8439981d9010e 0x2164028412381a2 0x8a4329805f00fa 0x1bac088800f0e6e))) (q (q (w 0x76404380530e5a 0x72a028c0210e66 0x19c03e80b90fc2 0x14410381230e3a) (w 0x1cdc11480d103b2 0x1cb43758111001e 0x21c010873300a6 0x56415282aa80a3)) (q (w 0x188c23285951072 0x202c2c187610c32 0x6944098131023e 0xc3c21d80510402) (w 0x21c37582290222 0x1bfc04e80d109ae 0x14c39684b30e5e 0x3c39b80210e66)))))) (q (q (q (q (q (w 0x244401182888043 0x4e408587c104e6 0x3e40de4051826e 0x394005407d80c6) (w 0xc42fe400b8216 0xec01040878042 0x4e446c8134813b 0x396186883e81a3)) (q (w 0x48e116843b112d 0x8d2092c0030f31 0xaa417641358746 0x10ac3c884ff0422) (w 0x20a0bec31b09c6 0xddc1a387090652 0xc02540838982 0x2600480048313))) (q (q (w 0x1020c7c34f067e 0xa742d98249030a 0x119a020c37104fa 0x4ce22781630266) (w 0x3420b1c95d0009 0xec14788d500ee 0x12fc0d4407784a2 0x10bc233418586e6)) (q (w 0x9f4004819f85ba 0x8dc4094185830a 0x1d6c3a386f70cf6 0x71e2ee80088353) (w 0x19ba0e6c0eb0cad 0x3c400441cf844e 0x74e215800881e3 0x9bc216818f0a09)))) (q (q (q (w 0x7ac3f341db8a62 0x76c224800902a2 0x51410a826f00f6 0x1bdc180807283b7) (w 0x8e2039c0070982 0x78c4d284490182 0xdcc29882f30682 0x64400440c18982)) (q (w 0x138c294826f0106 0xc5400740838982 0xb8403b839c8323 0x64403bc3730a62) (w 0x1c9c041865083d7 0x856003820103fe 0x69410a81870cdd 0x1c84257871d0dd2))) (q (q (w 0x38a03bc07703d6 0x257c066828b0682 0x33600382e3006a 0xd441a082bf0011) (w 0xdcc29887ff000e 0x61e06583b881c7 0x7ae01d81d501a1 0x9440f580f90009)) (q (w 0x7540c3407780ee 0xddc00441eb8076 0x12bc25886ee842b 0x77413581c88433) (w 0x8b613d83490076 0x9ec0bc801b04a9 0x1fac4e541798ffa 0xd2401d80df0392))))) (q (q (q (q (w 0x8d613d8443049a 0x2211cc2dd0011 0x9bc294817d03c6 0x65c08b813683c7) (w 0x8d403b41178692 0x163411382b880ef 0x192c015862c846b 0x6b4046402b823a)) (q (w 0x207c0228656811b 0x22022c4b1044e 0x5f410a41ad867a 0x130429488b104de) (w 0x11ec19e86ec842b 0x147c27480090916 0x49c29883730982 0x181a122c21f0322))) (q (q (w 0xc4c37782730742 0x123421b8443048a 0x13041b9851f0906 0x87c0c880770a62) (w 0x13c41958394848b 0x93e16e829f05a6 0x1d9412783d90ce9 0x19ec2ff87d50c02)) (q (w 0x110c26a84e90012 0xdcc241851f086e 0x49c29884c1028a 0x89403b84b1098e) (w 0x91410f82270442 0x13a40d641458322 0x147c35d847b0916 0x1c260837302f2)))) (q (q (q (w 0xf74093853100ee 0x13041b9889a835b 0x6b40a281530a62 0x516003821f0322) (w 0x18f20a9c3570a21 0x76c37b41ad88ee 0x3c20edc23d03e2 0x1304298866b012e)) (q (w 0x38c32e409786e6 0x131c237805b012e 0x165c2cc87bf0f9a 0x6440a2800703b6) (w 0x2202dc19100e6 0x14c4093851f09d2 0x71a039c3730982 0x226438280730182))) (q (q (w 0x1674121823d0172 0xdcc27785310c12 0x131c15d821880e7 0x64402d837300e6) (w 0x14c41dd405b828a 0x18242ce82430172 0x64402d84b1098e 0x58c35d405b828a)) (q (w 0x64402d807700e7 0x16c1ee819102f2 0xb6c004405b800e 0x1aa2060c7eb01be) (w 0x10a400484e906ee 0x110c0528153012a 0x2961008804812b 0x6b2078c2e50411))))))) (q (q (q (q (q (q (w 0x1dc0ca8191012e 0x5ec0c2409780b6 0x49e09f85310886 0x1dc0ca84770c59) (w 0x105a09fc19100b6 0x14c407183bb008a 0x163402d8195012e 0x4fc25884c70c12)) (q (w 0xe6a022c0770322 0x974158833b1006 0x9f400482dd08ce 0x122c412818307b6) (w 0x5ec19081270906 0x18043b280450886 0x14c40c68007098e 0x16c03b8195012e))) (q (q (w 0x12c40c883730982 0x11dc31b4045827e 0x1141ee83e302f2 0x1dc0ca8191000e) (w 0x16e374804580b6 0x18242c681cf0395 0x1c8408884af098e 0x16e02d8077008a)) (q (w 0xfcc126827b0181 0x16e02d8443017a 0x1c7a04bc201023d 0xf8c1f28721124a) (w 0x116022807700b6 0x9bc1e383430011 0x194a02dc4c1076e 0x41412940778616)))) (q (q (q (w 0x1a5a05ec00707de 0x1bdc33d865d0c62 0x80416180f68183 0x19d207bc64b0c82) (w 0x13d403486ef0d2e 0x17fc10f87650faa 0xb0c26386d10c02 0x3dc19b820d0432)) (q (w 0x1dc33840698432 0x2f406080690dd6 0xbbc260831304e6 0x1a6003804500b6) (w 0x1a603488f10089 0x13041c482530625 0x1a403bc00705de 0x8744494069808a))) (q (q (w 0x62410c8003008e 0x114034812500b6 0x23c40228077000e 0x16e0228017008a) (w 0x2602032c0650009 0xec1f6406780ce 0xddc004804504a2 0x302034c05b06f2)) (q (w 0x2634001873f07ca 0xde41bb8009052e 0x1bb203bc04500b6 0x84c3688673044e) (w 0x11410080030432 0x9ec167407780ee 0x98416d8077017b 0x16c1bc83770012))))) (q (q (q (q (w 0xb6c05e4077808a 0x98400180770d76 0xde41bb8009008a 0xb0a034c06900b6) (w 0x240228069052e 0x1a602d837906ee 0xbbc034831d00cd 0xde41bb8009008a)) (q (w 0x16c1b9800f00b6 0x10441e086f0801f 0x88c367405b8826 0x4ea033c3650702) (w 0xc340b44069834e 0x188c0b781ec80ef 0xd9421e85130a2a 0x4f205ec4b50452))) (q (q (w 0x203413a8113022a 0x30c33c40c1834a 0x2bc191831281ef 0x1ac447b801d05e6) (w 0x8b447a82851222 0xec12884c304f6 0x204400581b4820b 0x188c0c6858d0a9e)) (q (w 0x1c8c1b185130a2a 0x4143a2880d0182 0x6ac03481f103fa 0x8a40d287110e96) (w 0x3dc17d803b04a2 0xcb419880fd05ea 0x20c3ac40c18656 0x1c07e86f50182)))) (q (q (q (w 0xed400588108183 0x6341d0858d0b9e 0xfa421286230c3e 0x178c2f485130a2a) (w 0x1a40fe8785101a 0xbec17c837f0356 0x1d2c1ee8331065a 0xf9c01d82290e22)) (q (w 0x7c3a587850bc6 0x4161b3867880d3 0x16442f083e70b72 0x6943ac8069017a) (w 0xcb427786f50106 0x3dc388874b0662 0x5a2034c0070182 0x1a424c84bd07ba))) (q (q (w 0xedc0b040698182 0x2f600384c1078e 0x30603489910e49 0x30425e855900ed) (w 0x1f4c33c406980d2 0x1c9432d80bd0eb2 0x1a4195865b066a 0x6ec1bb81d280d3)) (q (w 0x1de003826f0ed2 0x2432034c0fd00d1 0x30610081a5044e 0xccc392832b07d5) (w 0x1a43ab83370cb6 0x13c08d86f481fb 0x22d4120868d0f4e 0xbbc02680c30eb2)))))) (q (q (q (q (q (w 0x30c33d4113800e 0xc34079887a822b 0x1e4c04d861e8237 0x46c01c87288137) (w 0xe607e8333061a 0x12741b0809b0cd1 0x135c10082ef063e 0xe4421866f000e)) (q (w 0xe607e832b0666 0x176c028818d0d0d 0x7cc40684870c42 0xe8433d804d03fa) (w 0x1cfc416832d0662 0x22fc268803b0e4e 0x1c543a3884501ca 0x14c25e830d0072))) (q (q (w 0x19e201cc06901fa 0x804392865b0226 0x3b43f286e680a3 0xabc235853e80d3) (w 0x18432b409b84b2 0x44e030865481fb 0x28c42180610c81 0x3f40348113037e)) (q (w 0x4a406a8259009e 0x302030c0530402 0x6bc0aa866f0186 0xccc19b805100c2) (w 0x14601c832b09de 0x1bd40d287671371 0x20e003808280c3 0x1c94177894b0009)))) (q (q (q (w 0x1443ab832b0ab2 0x4d207ec2fb0147 0x184389873d04d6 0x20c3ac867906ce) (w 0x1443ab803901fa 0x1d1405183350cb6 0x18ec21f871280c3 0x7cc4068687032a)) (q (w 0x1c4402681f103fa 0xcac04186790eb2 0xcb402887570072 0x28c19a865b0662) (w 0x643a3406180c2 0x28e030805300a2 0x144c406819309bd 0x1654311806710c6))) (q (q (w 0x8a440887610b1a 0x1dc39440678222 0x12f441685690e4e 0x35400c872681fb) (w 0x2042089c32b009e 0x173437485850222 0xf8435c87271066 0x28c089832b01fa)) (q (w 0x3f601c805100c2 0x6439380030e7d 0x3f402880610227 0x2c44db806881fb) (w 0x4a406a8259009e 0x4c2058c3a107c2 0x1ca432886e903fe 0x1a2058c0770162))))) (q (q (q (q (w 0x4a406a8259009e 0x44c05887270c62 0x14401c832b01fa 0x1d6a058c0a300c2) (w 0xbd40df815500ce 0x1d3c0008331065a 0x212433d40678032 0x55408884b7056a)) (q (w 0xbd400c80670e7e 0x14403080a30162 0x3ac39640398072 0x18600b808680a3) (w 0x812033c19b0e6d 0x2c611c80a38a72 0x3ae16c85390862 0x21a034c0690e81))) (q (q (w 0x7a411f40fd8072 0x3f419580ea8227 0x3f6420800481d7 0x5442278199033d) (w 0x24ac10d813309ce 0x2421582dd00f6 0x1dc24c805305b2 0x1de003820b0a6a)) (q (w 0xdcc1ca803f0161 0x8bc334403f8a5e 0x35439040b18452 0x248c089804f0966) (w 0xe7c1b080b90162 0x28c00482dd072a 0x135c02982d90a72 0x21c03b80250c62)))) (q (q (q (w 0x13c13680688163 0x3541b8836d04b2 0x1d240ff831f0252 0x14c058865f0e52) (w 0x7bc0038087007e 0x12cc149404f810e 0x195c1b080b90e9a 0xcec26b8395073e)) (q (w 0x24012863105ba 0xb6429c80a300ee 0x1a604380530656 0x1d8403bc8490cf9) (w 0x12dc08889330aee 0x1a432f87490df2 0xcac043803f00a6 0x3ac027808703de))) (q (q (w 0x1c9201fc0390656 0x1db444b404f802e 0xe6416e808080d3 0x1c4a051c5370622) (w 0x602058c0810796 0x18ec05f86f5096a 0xe5c29882e70eb2 0x28c3ab80b10732)) (q (w 0xe439986790196 0x13a058c03f0656 0x1ccc058865b0132 0x1d62027c039007e) (w 0xfc399804f02ca 0x1c4a01cc32b0072 0x268405e402f805e 0x80441b403f84de)))))))) (q (q (q (q (q (q (w 0x2660038210809f 0x1c2058c007020d 0x1c0be4071800e 0x35600381e2817b) (w 0xbc2003c0070429 0x14dc2b685030162 0x41e13d82b281d7 0x6940ff89990cf1)) (q (w 0x10208dc65b096e 0x46c37a4041888a 0x1f4c3ac411b8e8a 0x47e33c87330cb6) (w 0x4c3f588f701bd 0xfcc13d811f0027 0x79c38940df8236 0x37e06f82e10236))) (q (q (w 0x46e16a827703a1 0xe142ca82d1029d 0x8a406188bb0ece 0x1f5c0a7411f86ce) (w 0x1654311863b05a2 0x1d9c0f0843f070a 0x1d5c47587131176 0x16e40f881fd03e6)) (q (w 0x8a41b3804d1086 0x1d2c38880390eb2 0x1bd425b81a5011e 0x1ccc06f86790186) (w 0x29c3ab41258236 0x30c09282270106 0x37c37a84b70cf2 0x21041f840a78e66)))) (q (q (q (w 0xdc17280c90516 0xf2439e863b07fe 0x159c2e88595002a 0x16243b087bf0b9e) (w 0x44408e87a90b0a 0x1d6437a80df034a 0x4963a280a70e66 0x22625b81110111)) (q (w 0x1d5c33c80c30dea 0x1ccc05381250106 0x28a041c74501be 0x40438940a786a6) (w 0x13c05f863b006a 0x29c3ab86f50072 0x38c3ac80df0196 0x13e06f80830cf2))) (q (q (w 0x13c389811d1081 0x13e06f80830196 0x79a041c36704f1 0x30c3898083059a) (w 0xe43ac86f5046e 0x20e399804f0cf2 0x4e1f9827b0025 0x20c3fe801b0e25)) (q (w 0x13c13d83f30026 0x80404b87f68037 0x502027c229096a 0x30c044408383fe) (w 0x19bc0c586688113 0x75c3a340979086 0x30c0ef40a78dde 0x19d439c81a5044e))))) (q (q (q (q (w 0x212206fc6ef0e8e 0x44433d873f02ae 0x62c3a340e3896e 0x1c9a080c7490e42) (w 0x7a092c729012e 0x49e32e8631018a 0x8a40f08175023d 0x18f40fe81f30b72)) (q (w 0x32400f88f90cf6 0x49c047811501fa 0x694000875b0e9e 0x3940298101096e) (w 0x4200fc0f3097a 0x64092801f0316 0x7e25e80f301ca 0x25a07ec0190ded))) (q (q (w 0x3f425e80f301ca 0x17ba00fc011003e 0xdc172828d04d6 0x541e4873f0c7a) (w 0x173c2b385d10b2a 0x16142c487610f7e 0x1d1c3ad81111022 0x1d24044867c802b)) (q (w 0x640298015009e 0x19a200ac01f080e 0x1be437b801f9086 0x8200ac019002a) (w 0x8600a803b03de 0x1ca43a082b500ed 0x44425b80170286 0x14c02787490e6e)))) (q (q (q (w 0x8400a8019004a 0x13dc11781a0809f 0xe8430f866909ba 0x5ac14f80ed07c2) (w 0x135c0a686ed04be 0x1bbc00b81430a72 0x8402786eb0df2 0x14c00a80250402)) (q (w 0x5620380190002 0x19bc1f083a10091 0x38c10080890ce6 0x26c0044021834a) (w 0xdc1728377051a 0x91c10f862d0a3e 0x5ac0618597047e 0x1bb4334820107c2))) (q (q (w 0x8606f80210dee 0x44425b82b51091 0x19c38e86710dd6 0x22d401081f90e5a) (w 0x2ac480847b08fe 0x21742968979037e 0x6420380150a16 0xe400d8053097a)) (q (w 0x10c162883c802b 0x8cc05981e48037 0x18240fd81a70832 0x5425685ff0eda) (w 0x3c37c402189ae 0xe60078748804b 0x19f2021c36d0011 0x3c39b4049801e)))))) (q (q (q (q (q (w 0x14e0078752809f 0x1463a380510cad 0x1ca2033c00f0e81 0x1de0078737002e) (w 0x1ca2044c00f0cbd 0x574182409b808a 0xbec1b587bf0eca 0x44c2cb82a5065e)) (q (w 0x12b44c188270496 0x2ae117801509ae 0x33405483710085 0x52a01ac251006a) (w 0xeac17b85ad0c2a 0x10e0d881b30752 0xec1ee8177010d 0x5c410080428167))) (q (q (w 0x8a400a81a509ae 0x7fc0c689388087 0x12c02880eb00ae 0x1bbc00b87210086) (w 0x1cb401c87390432 0x10e1ee80150166 0x6340754051845a 0x1440b1872c8167)) (q (w 0xec0bb40438086 0xf3c00a40518692 0x140c0f888ac819b 0x33437740df80f6) (w 0x3c2aa80390086 0xe60438051002a 0x9ec0ee82690391 0x99a021c3490076)))) (q (q (q (w 0x38e11480150962 0x39602283150e51 0x39204bc097002a 0x541e180390086) (w 0x7c4057865081cb 0xc54337804d0fa6 0xbcc461859b0646 0x1141be811b1396)) (q (w 0x7415389130d62 0x774116803b1222 0xe4021834904f6 0x7607280150786) (w 0x21a057c3150dd1 0x2c2c140e5862a 0x8040d284d7014a 0x840ac85748017))) (q (q (w 0x411786930522 0x1674100801509ae 0x8630087650c12 0x1dc00a800f0021) (w 0x7a03bc2f5002a 0x131c304858d0aba 0x1dc00e800f0aaa 0x15541e7401f802a)) (q (w 0x1dc052c01d001e 0x1bec32540ed802a 0x1bdc251899101c2 0x1dc177801f01da) (w 0x8bc0108638803f 0x20e410084f5054a 0x18043b2801509ae 0x7e00f80608043))))) (q (q (q (q (w 0x1c82030c0a50029 0x1840574077862a 0x52052c015003e 0x29439480e1862a) (w 0x7e00a801f001e 0x54073869f0c95 0x18437b86eb0cd2 0x69434a4061803e)) (q (w 0x155426386090b1a 0x94052c01d001e 0x184024801500c2 0x843344061802a) (w 0x18242c6855d0246 0x155426385ff0eda 0xe400a801d001e 0x1d9403089d3003e))) (q (q (w 0x3c2aa84c70c02 0x5200fc015003a 0x7c0128049014a 0x263c32a401f802a) (w 0x5417781890006 0x13943454021803a 0x1dc425080a90236 0x8439386510e3e)) (q (w 0x18600a83df0076 0x1843a3881d0e41 0x7402681f101c2 0x8418a866e809b) (w 0x38c026801507be 0x74071804d0cea 0x58c0254021803e 0x5400f801d0e6a)))) (q (q (w 0x15b405881d08097 0x195429b82e10152 0xec025809d0d3e 0x5400f803907be) (w 0x3c2aa89ab0042 0x13600a81a5003a 0x12c338869f0c81 0x18600b866e8097)) (w 0x18402b80b31271 0x7fc1ee867b013a 0x7c010804d0096 0x43)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1876181),(2,132),(3,140204712640564),(4,14631420108),(5,4705954824049179895105175603814440),(7,2089081),(8,17046683745),(9,140204377432184),(10,983093),(11,1843413),(12,2072825),(13,62871485144757717854912645),(14,15502581800),(15,6979756072),(16,572025326088396840),(18,8456708150),(19,1139511872741154868),(20,7951590967785100356357357407158318),(21,614066621425410348643382427664),(22,7674638256169058181253),(23,136348636741672),(25,950360687451996212),(26,1031448020263247912),(28,56081535901736),(29,1122344),(31,1148557009845133432),(32,140752992346319),(33,15503892520),(34,17114497145),(35,1035953266741813278),(36,8456708126),(39,123153759019104),(40,15503990824),(41,8456708203),(42,614090199131996715687700930599),(44,113945944534688353395449911),(45,25636626539),(47,10537312308),(48,15100182558),(49,10000310324),(50,1745045),(51,125352782274660),(52,15237582630764162170942),(53,1139527816062410804),(54,117112082309172),(56,139103322218695),(57,1035951617474371625),(59,1035944470648766561),(61,139103322087612),(62,846777893941313576),(63,1013431975707648145),(64,1117016417612955768),(65,11806488217656794456093),(66,136905706864680),(67,1835104),(68,85770363674652),(69,1044961022799028276),(70,122607560253492),(72,572025879535214645),(73,68627683121558699099494753616242483238),(74,1148544913940840489),(75,116556621946933),(76,139100905914420),(77,116556689252436),(78,15033172008),(79,16912449588),(80,1441205210763886623),(81,9335169517714444386424),(83,9298194910889743130665),(84,15369609352),(85,2576175534899865223038849998127135),(87,116556353511478),(90,1441185968370737169),(91,17047486590),(94,9445881522749001277492),(96,4612149919429133860895),(99,4612235513110284541984),(102,572022030841864245),(104,8560325179281603887144),(105,314474552710761668426156384304),(106,1148557009711120436),(107,9999908916),(108,7424248318090267637324368723689510),(109,13208413752811003355174),(110,4612235504314862706717),(111,96723400666630453376049207),(112,6510256181),(114,15033376853),(115,4686017987455299608605),(116,13909308957866978517030),(117,139103792013488),(119,107598235323386772274356229),(120,15571148945),(121,16711622696),(122,767558491579603399040955654148),(123,136347495702561),(124,90718635196456),(125,125905154768936),(127,125905155432500),(129,792345703524317254994677391401),(130,1116962534630105183),(131,127558852812933),(132,1026937271394009185),(134,1044962122311278769),(135,16711950388),(139,1040432680737505320),(140,11678310441),(141,1695784),(142,136351857418281),(144,8560117987302747471911),(149,886461786547801479550077362208),(150,127558852321416),(151,6789194543930004275240),(155,8560118009300832550952),(156,8560118009300698333224),(163,959370087072415796),(164,11437512807084491972649),(173,13134550210374361653293),(175,1441205211233591313),(177,1876193),(179,16712106209),(185,1711436586065633325),(187,127558852812936),(191,8302034753246812422172),(195,1013411081765322804),(199,139103322218702),(203,11879702568),(206,1013430876397691040),(208,63473212974265539158703144723340951583),(212,93701123101156763748442153),(219,3514721),(220,140754200477748),(222,846777896022474804),(224,981893583572369541),(225,9002839868169239298100),(226,9002857882567748780084),(227,1153045214296375456),(228,15503261828),(229,170428463505446),(230,1139537164662259740),(232,13960265768),(234,12415565864),(236,16711622708),(240,8782597832631763145679386251100188),(245,123705594642472),(251,208915598639163),(263,307041168527758110209454997532),(267,139100905775156),(268,15436030071),(277,140752589545657),(278,15504023592),(280,127557309087889),(282,1950125162796326943),(292,1071983719806976166),(296,1908776),(311,17114833103),(312,140752589652113),(319,4464580470438279503889),(320,9335160520960953245874),(321,2287643985662028546065),(329,38387896309794898530533407),(336,1639378441399312433),(337,14093884494344469569567),(342,16711983156),(348,1396182409099534389),(349,17114652894),(353,10469777441),(356,16376307845),(367,70126147029240944149037108),(373,176480139853879),(388,4686036011203349512284),(392,77380587624853980820275320),(395,16712114228),(397,16980549684),(402,16443547700),(403,139104932864184),(412,134698496884788),(418,15638241320),(420,15638257704),(422,35665525535647524913930269),(439,1022418281489924148),(442,1139542110049198132),(452,14295277620),(453,14765695028),(456,9445881522747390451764),(466,15436906723),(470,4686017987454964064273),(477,140754602959008),(484,11806488217656794357777),(486,9445849982152675139704),(549,9445795929614452129967),(558,139103590449316),(571,17114603665),(579,1720444884026662943),(580,14899790003),(651,9445872500153832145056),(670,17046642807),(675,1720444882952634419),(680,15237542063728671211558),(682,139653412757623),(686,170432825581621),(689,141304223498294),(693,1769972931565568044),(694,140754468741339),(696,4686035998005652791334),(698,1842030525603495980),(710,3547447),(712,14942340130748496445506),(717,1144037465621504206),(718,3547457),(734,14765695109),(743,3416421),(750,140752589545632),(758,119860593524790),(763,17046732926),(788,4686017987454964072479),(796,4686036011203080994878),(822,1081374),(833,563017030140674077),(840,1697926885419704361),(843,4464580473187998097437),(847,16980385949),(853,4686036011203483729982),(872,4464643547772507095072),(896,4686017995155236642857),(905,16644079736),(934,88517128732700),(942,1441184869798633501),(944,3383607),(945,14093884498192760234015),(946,3416445),(950,3383679),(969,1720444884831944759),(980,1396185707164614694),(986,262470492037476332793191841836),(1002,3383655),(1003,14093884494344469831742),(1015,1121512867863625780),(1025,123705862881296),(1027,1441221706256875551),(1036,38388006895662307465281567),(1037,136905708437688),(1039,37783396506504934216425501),(1048,1013422629388877957),(1051,4686035995257209282592),(1056,101165808459909),(1057,572025878662783007),(1066,1139534415548121233),(1068,176475777458214),(1069,279253416688271392),(1070,17114800312),(1087,38387859416312248669560861),(1097,1035953266741813302),(1103,16711950520),(1106,1396214298694893623),(1109,13208332683068297371689),(1122,314473344338429959794820833318),(1135,1441185969176043549),(1138,136353468579856),(1142,614081130122143153273781026832),(1144,15503966421),(1146,15503851656),(1162,3800308532600855928864),(1168,16644120696),(1170,17114652901),(1174,4685896366076239069216),(1191,139102516387973),(1197,139103322226908),(1198,15369773189),(1203,123709823770784),(1204,130857454854370),(1218,9371981942711529709673),(1235,1819512527667970077),(1249,1441221702901375008),(1251,1441176622521909277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7c4498003015d 0x15b2025c01d002a 0x17b402586eb0ac6 0x224c01d80a90236) (w 0x7400a80210dee 0xf140484021803e 0x742b888430cea 0x18ca025c021003e)) (q (w 0x194438f80bf006a 0x74201ac0170182 0x13606582e1033a 0x2405c836d072d) (w 0x46c17080a90156 0x2c195804d0caa 0x27401a80d3031a 0x8041ee80010076))) (q (q (w 0xd600a803907be 0xd342ca83c500d1 0x3c2aa803511be 0x8a41008015003a) (w 0x2a400440358072 0xb840bf804706da 0x259c01d801d002a 0x34c0c6800b0656)) (q (w 0xf74000874d00c2 0x2e04e803b0072 0x5c00580dd0cdd 0x12c01a84d7013a) (w 0x1baa005c021003e 0xc374831502c6 0x5400e800b1126 0x25742fb400b803e)))) (q (q (q (w 0xc39480e1009e 0x7400f800b130a 0x52005c015001e 0x40c374401d81ce) (w 0x1ba200fc0c9062a 0x253c0d440218106 0x7442186e90c96 0x16342ae8669062a)) (q (w 0x3c29e84c70c12 0xd600280150016 0xd43a481490049 0x14f426386090b1a) (w 0xd600a800b001e 0x16f414382bd0b35 0xe613d88f104d2 0x131408e801f1081))) (q (q (w 0x18242ce800b002a 0xc540108650803f 0x18242ce8015003e 0x9411a8048803f) (w 0xd401c801f0043 0x14f42638609000a 0x1200fc015001e 0x21c00f80318062)) (q (w 0x19a40ca83ac803f 0x2c262855d0056 0x16340028021002a 0x3c29e84c70c12) (w 0x7c065808f002a 0x8602e8004803f 0x5425680cd0cd1 0x8bc15c864a8057))))) (q (q (q (q (w 0x18242c6802b003a 0x7c00a84ad098e 0x7fc34b86f8803b 0x22400a800f0092) (w 0x7600f8015003a 0x541f180a70e91 0x25c39f401f8016 0xe4144826b0e56)) (q (w 0xf74007801f04f6 0x2c00a801d07ca 0x5403b872c803f 0x9ac084872a8057) (w 0xf74015827b0512 0x2c00a83e307ca 0xac25182c88057 0x1ca00fc01d003e))) (q (q (w 0x2c00a83dd020e 0xc400e8005003e 0x5601881768017 0x7610380c5106d) (w 0x19e200fc7610125 0xd9c149402b9032 0x7619b801c8063 0x34201ac00b03a9)) (q (w 0x3ec11680398076 0x11e01a800b068a 0xffc1d1808b0009 0x1c04390404b8016) (w 0x14f400883150dd2 0xaa026c04b0006 0x2c19281c50346 0x15e07f87128057)))) (q (q (q (w 0x17c08881f10056 0x76005801d0cb6 0x7600e80f7106d 0x1c9437a87590666) (w 0xc025804d0e8a 0xae0058047013e 0x44446283670cdd 0x1ca4390822907c6)) (q (w 0x1c4a030c31500bb 0x15c22e806984d6 0xac026800b00e7 0x2394146402b808e) (w 0x1e442d826b032a 0x30c11383ff0e26 0x13600180450cf2 0x1a0c2ca84730aa1))) (q (q (w 0x1de10382270eba 0x2543a281110099 0xc01580450dea 0x182015c00b008e) (w 0x2bc00180450096 0x13600180450a7a 0x1d64025801d0e89 0xe00187250666)) (q (w 0x2c1ff806905bd 0x1dc32d805f00ae 0x1d1433c84b70222 0xe001800b124a) (w 0x2c0018073013d 0x11c015804d0dea 0xc00582ac8007 0x7600581c28007)))))) (q (q (q (q (q (w 0x6f2015c00b0389 0x2c03140478016 0x13600583168097 0x85a02bc00b0635) (w 0x2c19c405f8016 0x18e00587ee80c3 0xdba034c00b0131 0x2c10740738016)) (q (w 0x1b6005806c80f3 0xe22041c00b06e9 0x2c1c5408b8016 0x24e00583908123) (w 0x27a04ac00b028d 0x2c01940978016 0x1ae005806a8067 0x6e204cc00b01ad))) (q (q (w 0x2c0ec409d8016 0x9e0058026813f 0x3e2052c00b021d 0x2c05e40a78016) (w 0x1f6005807c8153 0x61a055c00b03d5 0x2c04240af8016 0x1e0058006810b)) (q (w 0x232058c00b01a9 0x58c043400b8016 0x33c1738310810f 0x21a00cc5370032) (w 0x27c19340038006 0x44425b801e810f 0x81c05d8836803f 0x3cc193408d8676)))) (q (q (q (w 0x26e04d87248167 0x2ba05ec1f10d2d 0x12017c035005e 0xec09b408b8116) (w 0x12b425a86f4815f 0x1c8403e81c88183 0xf7c0f880350076 0x135c31c803107ca)) (q (w 0x19bc1b380c30e3e 0x3c2018c0030e3a 0x17431980c587e6 0xc38f83e504fe) (w 0x18a409088c480bb 0x1a402340cd8452 0x1c8408b8099025a 0xec12880cd07be))) (q (q (w 0xc4393805d006a 0x19bc11480c306ce 0x1c7c392871d0dd2 0xc060850b0116) (w 0x23d2023c0e50063 0xe409c8073021a 0x944389804b014e 0x56a01cc0350076)) (q (w 0x1ea403c85850b9e 0x12e088843b125a 0x248409684930055 0x12c3a283f312d2) (w 0x1e4c2a3843708e2 0x1cf43a584870546 0x1ccc33c83670452 0xc0308021011e))))) (q (q (q (q (w 0x270c0c981e08057 0xac311859d100e 0x1ccc3a5809700be 0x1c4a015c08f0cf2) (w 0x188c2c680f5001a 0xac26b8763018e 0x8a4399874b0182 0x19e401c873d0dea)) (q (w 0xa841d7400d8006 0x96c2f48385100e 0x15d42e781b70b2a 0x16142c587610b22) (w 0x24b43d489a70406 0xd9c088843b0872 0xa0a015c335011a 0x31413d863b00aa))) (q (q (w 0x11c4015874507e6 0xa8c3c98547086e 0x30400087d7090e 0x1bd4114873d0e96) (w 0x1ccc33c83670072 0x3ba015c0030cb6 0x31407a87450742 0x173c1e489c70c76)) (q (w 0x188c30f859d0b1a 0x304006865b0056 0x1bd4114873d0e96 0x3600180390e66) (w 0x18ec08282eb0791 0x341f08745018a 0x3dc39e86f50072 0x11c01880030e66)))) (q (q (q (w 0xae0538004801b 0x206a018c4bd0109 0x3425e804d013e 0xec01580d0801b) (w 0x1c04015c03504a2 0x29439e84b50786 0x52023c003001a 0x11c39c801587e6)) (q (w 0xc3768003001a 0x12e00b800c808f 0x32c4ad800b0159 0xd4c02f80270042) (w 0x1f4002400b806a 0x63c42a4021806a 0x2e405f85dd0c4a 0x840f8875d0da2))) (q (q (w 0x131c304859d0a6e 0x37c00440278016 0xac2b680410692 0x18242ce800d0a6e) (w 0x71a02ac4ad098e 0x25a02ec5370ada 0x65c075405580aa 0x17e1ee802100d2)) (q (w 0x15604b800d00aa 0x33c0f8851700b9 0x14dc0e686370d2e 0x1ec05e862480e7) (w 0x1040c7800904e2 0x14dc2b680b500e6 0x5433a40418d3e 0x131c304859d0082))))))) (q (q (q (q (q (q (w 0x131c114800d0d22 0x154256804707ca 0x7c443f4041812e 0x8402f864b0cd2) (w 0x2e006800b095a 0x7c4067807b00b9 0x2d405d86d10c5a 0x131c304859d045e)) (q (w 0x3434f864b095a 0x2c02383e50cd2 0xaa005c0970082 0x162015c00d00a2) (w 0xf94263800b0e02 0x922020c4ad008e 0x1bbc0b6827d0232 0x2420f81a10f6a))) (q (q (w 0xcac1a0830903ee 0x18b4173807f072e 0x10dc1b082b706d2 0x1aac31c88030c96) (w 0x167411780b5103e 0x5cc2ff876d0c12 0xf9426386010eca 0x3402384d7095a)) (q (w 0x2c00080410cd2 0x131c2ff876d00b6 0x12b4023802b07ca 0x13f416b844a8003) (w 0x2e0348537031e 0x20c09780a70e25 0xe3421584670076 0x2c051895b0102)))) (q (q (q (w 0x14dc0108069032e 0x72005c0b3006a 0x1bc03a81c10046 0x1c411584890e26) (w 0xc442b6895b031e 0x7629b80a505c2 0x248400f82731061 0x7c411d8595000a)) (q (w 0x1d1400e808100f6 0x6431d8195002a 0x6431d80bf014a 0x66114800d014a) (w 0x641f080150e89 0x2c04386790dea 0x11c006809700c2 0x20dc19580908017))) (q (q (w 0x23410380bb0e4a 0x3401786790cb6 0x660068035113e 0x2c00c80310de9) (w 0x6340ca88ec8033 0x543a28005122a 0x32c052822905c2 0x1c94046865b001a)) (q (w 0x1600680a50096 0xb400d845b0461 0xf3401b8713007a 0x18ec17380cb014a) (w 0x23432d8005017e 0x34052804b0e4a 0x2c00680a50cf2 0x29437a40058032))))) (q (q (q (q (w 0x6000800d000a 0x1cf4000800300cd 0x36406d40058006 0x944057400b8002) (w 0x15ac2f5800b0216 0x1f54050812b031a 0x17fc0fa82030b3a 0x22426386970c12)) (q (w 0x864012805307be 0x1d62005c0010786 0x2a006c001007e 0x2e00080490586) (w 0x340058017009d 0x4002803500d6 0x229404a400b812e 0x360008035004a))) (q (q (w 0x19b4053803300d9 0x9c072401980ca 0x86400283df012e 0x26c01282270786) (w 0x11433e80010016 0xa02005c0010016 0x2a428c80090126 0x2c4003852904de)) (q (w 0xe94003c4c100ae 0x400187590786 0xa2004c0970016 0x7c4006400b8002) (w 0x6411380c30da2 0x360008025006a 0x163400683150135 0xf0c10c84c70c12)))) (q (q (q (w 0x36000800507be 0x22410386970091 0x3402780010156 0x1400483df004a) (w 0x2a002c0390002 0x14407240098ad6 0x1d2402180010136 0xe40078001000a)) (q (w 0x405b40058062 0x12e4296809c8017 0x26c031885c801b 0x884004400f8002) (w 0x44407481cb044a 0x2c045800e8013 0x3c394400b802e 0x1d62005c0010016))) (q (q (w 0x2e000800b01ca 0x1d241d088ab0011 0x16343a08753002a 0x42ff87d50c12) (w 0x131c0128003000a 0x1d043ac83e50a7a 0x2c00180050002 0xb9401687128013)) (q (w 0x57c0c6863b0192 0x216400282270142 0x44411380770cb6 0x1d5c33c8005096e) (w 0x4c1d28745000e 0xc00480450dea 0x2402287330116 0x89c48a40038116)))))) (q (q (w 0x11dc31d8679032a 0x1d1429883bb0172 0x1402283730576 0x11400186f50116) (w 0x42001c08b0012 0x59c39b40058002 0xc000804d000a 0x400680028003)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h64 h75 h76 h100 h107 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u107 (R u76 (R u75 Z542 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z545 75) 76) 107)
  have u67 := (R u107 (R u76 (R u75 Z547 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z548 75) 76) 107)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1513 32),(R u120 Z2686 120),Z3859⟩,⟨Z619,(R u100 Z1848 100),(R u121 Z2934 121),Z3982⟩,⟨Z930,Z2160,Z3206,Z4086⟩,⟨(R u85 Z1159 85),Z2439,Z3570,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1554 32),Z2771,Z3883⟩,⟨Z707,(R u37 Z1908 37),(R u121 Z2977 121),Z4004⟩,⟨Z993,(R u101 Z2311 101),Z3261,Z4117⟩,⟨(R Z1229 u96 96),(R u57 Z2490 57),Z3632,(R Z1229 u96 96)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R (R u32 Z1630 32) u64 64),(R Z2830 u56 56),(R Z3940 u79 79)⟩,⟨Z786,(R u101 Z1995 101),(R u121 (R u107 Z3037 107) 121),Z4026⟩,⟨(R u85 Z1061 85),Z2359,Z3321,Z4147⟩,⟨Z1337,Z2593,Z3756,Z1337⟩⟩,⟨⟨(R u76 Z498 76),(R u100 Z1749 100),(R u120 Z2906 120),(R Z3961 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 (R u100 Z2054 100) 120),(R u57 Z3124 57),Z4048⟩,⟨(R u85 Z1103 85),Z2382,Z3488,(R u85 Z1103 85)⟩,⟨(R u21 Z1449 21),Z2651,Z3799,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1517,(R u120 Z2691 120),Z3864⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R u100 Z1868 100) u108 108),(R u121 Z2938 121),(R Z3986 u91 91)⟩,⟨Z934,(R Z2166 u108 108),Z3210,Z4090⟩,⟨(R u85 Z1170 85),Z2465,Z3577,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1560 32),(R u120 Z2791 120),Z3899⟩,⟨Z718,(R u101 Z1933 101),(R u121 Z2981 121),Z4011⟩,⟨Z1023,Z2325,(R u120 Z3292 120),Z4123⟩,⟨(R u57 Z1248 57),Z2545,Z3649,(R u57 Z1248 57)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1666 1) 37),(R u120 Z2841 120),Z3944⟩,⟨(R u76 Z814 76),(R u101 Z2000 101),Z3096,Z4032⟩,⟨(R u85 Z1066 85),Z2366,Z3328,Z4153⟩,⟨Z1352,Z2616,Z3763,Z1352⟩⟩,⟨⟨Z503,(R u100 Z1753 100),(R u120 Z2910 120),(R (R Z3965 u79 79) u91 91)⟩,⟨Z896,(R u57 Z2070 57),(R u121 Z3143 121),(R Z4054 u91 91)⟩,⟨(R u85 Z1109 85),Z2398,Z3515,(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),(R (R Z2673 u36 36) u56 56),Z3817,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1533,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z672,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z3992⟩,⟨Z945,(R u107 (R u75 Z2214 75) 107),(R Z3234 u64 64),Z4097⟩,⟨(R u32 Z1190 32),Z2476,Z3596,(R u32 Z1190 32)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1566,Z2796,Z3905⟩,⟨Z723,(R u101 Z1939 101),(R u57 Z3003 57),Z4015⟩,⟨Z1037,Z2340,(R u120 Z3298 120),Z4136⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2563 u58 58),Z3668,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z465,(R u101 (R u65 Z1692 65) 101),(R u120 Z2886 120),Z3950⟩,⟨(R (R Z827 u79 79) u96 96),Z2026,(R Z3103 u108 108),Z4037⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2370,Z3341,Z4159⟩,⟨(R (R Z1365 u11 11) u28 28),Z2641,Z3778,(R (R Z1365 u11 11) u28 28)⟩⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z1763,(R u57 Z2923 57),(R Z3972 u79 79)⟩,⟨Z901,(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),(R Z4059 u91 91)⟩,⟨(R u21 Z1133 21),(R u107 Z2413 107),Z3522,(R u21 Z1133 21)⟩,⟨Z1500,(R u120 Z2678 120),Z3825,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1546,(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨Z690,(R u101 Z1894 101),(R u121 Z2973 121),Z4000⟩,⟨(R (R Z983 u67 67) u91 91),(R u44 (R (R (R Z2248 u12 12) u36 36) u43 43) 44),Z3257,Z4101⟩,⟨(R u120 Z1218 120),(R Z2484 u108 108),Z3616,(R u120 Z1218 120)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2823,Z3913⟩,⟨Z777,(R u37 Z1974 37),(R u121 Z3026 121),Z4020⟩,⟨Z1041,Z2346,(R u120 Z3307 120),Z4141⟩,⟨(R (R Z1314 u28 28) u58 58),Z2588,Z3713,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z479,Z1712,(R u120 Z2901 120),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2048 100),(R u57 Z3111 57),Z4043⟩,⟨(R u21 Z1080 21),Z2374,Z3456,Z4166⟩,⟨(R u76 Z1436 76),Z2645,Z3786,(R u76 Z1436 76)⟩⟩,⟨⟨(R u76 (R u75 Z599 75) 76),(R u100 Z1797 100),(R u121 Z2930 121),(R Z3978 u79 79)⟩,⟨Z923,(R u44 Z2128 44),(R (R Z3184 u58 58) u64 64),(R Z4064 u91 91)⟩,⟨(R u21 Z1145 21),(R u107 Z2425 107),Z3564,(R u21 Z1145 21)⟩,⟨Z1506,Z2682,Z3837,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1514 32),(R u100 Z2687 100),Z3860⟩,⟨(R Z643 u5 5),(R u100 Z1850 100),(R u121 Z2935 121),Z3983⟩,⟨Z931,Z2161,Z3207,Z4087⟩,⟨(R u85 Z1166 85),(R u44 Z2448 44),Z3572,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1557 32),(R Z2776 u56 56),Z3886⟩,⟨Z712,(R u37 Z1911 37),(R u121 Z2978 121),Z4006⟩,⟨Z1002,(R u101 Z2317 101),Z3262,Z4119⟩,⟨Z1235,(R u121 Z2516 121),Z3635,Z1235⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u120 Z2837 120),Z3941⟩,⟨(R u32 Z787 32),(R u101 Z1996 101),(R u121 (R u107 Z3039 107) 121),Z4027⟩,⟨(R u85 Z1062 85),Z2361,Z3322,Z4149⟩,⟨Z1338,Z2594,Z3758,Z1338⟩⟩,⟨⟨(R u76 Z499 76),(R u100 Z1750 100),(R u120 Z2907 120),(R Z3962 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2055 100),(R u121 Z3132 121),Z4049⟩,⟨(R u85 Z1104 85),Z2385,Z3508,(R u85 Z1104 85)⟩,⟨(R u21 Z1452 21),Z2656,Z3800,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1518,(R u120 (R u100 Z2692 100) 120),Z3866⟩,⟨(R (R Z668 u69 69) u79 79),(R (R u100 Z1869 100) u108 108),(R u121 Z2939 121),Z3989⟩,⟨Z936,(R Z2167 u108 108),Z3211,Z4091⟩,⟨(R u85 Z1171 85),Z2469,Z3578,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1561 32),(R u120 Z2793 120),Z3901⟩,⟨Z719,(R u101 Z1934 101),(R u121 Z2982 121),Z4012⟩,⟨Z1027,Z2329,Z3293,Z4133⟩,⟨(R u57 Z1251 57),Z2554,Z3661,(R u57 Z1251 57)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1672 1) 37),(R u120 Z2842 120),(R Z3945 u91 91)⟩,⟨(R u76 Z816 76),Z2009,(R Z3099 u108 108),Z4033⟩,⟨(R u85 Z1068 85),Z2367,Z3331,Z4156⟩,⟨(R (R Z1362 u11 11) u28 28),Z2618,Z3764,(R (R Z1362 u11 11) u28 28)⟩⟩,⟨⟨Z504,(R u100 Z1754 100),(R u120 Z2911 120),(R Z3967 u79 79)⟩,⟨Z897,(R u57 Z2074 57),(R u121 Z3144 121),(R Z4056 u91 91)⟩,⟨(R u85 Z1111 85),Z2402,Z3517,(R u85 Z1111 85)⟩,⟨(R u85 Z1487 85),(R u120 Z2674 120),Z3820,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1536,(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨Z675,(R u101 Z1889 101),(R u121 Z2943 121),Z3995⟩,⟨Z954,(R (R u107 Z2217 107) u108 108),(R Z3235 u64 64),Z4098⟩,⟨(R u32 Z1193 32),Z2477,Z3602,(R u32 Z1193 32)⟩⟩,⟨⟨(R u100 Z183 100),Z1569,Z2797,Z3907⟩,⟨Z728,Z1958,(R u57 Z3010 57),Z4016⟩,⟨Z1038,Z2341,(R u120 Z3301 120),Z4138⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2565 u58 58),Z3670,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z469,(R u101 (R u65 Z1698 65) 101),(R u120 Z2893 120),Z3952⟩,⟨Z830,(R u100 Z2042 100),(R Z3104 u108 108),Z4039⟩,⟨Z1076,Z2371,Z3412,Z4160⟩,⟨(R (R Z1366 u11 11) u28 28),Z2642,Z3780,(R (R Z1366 u11 11) u28 28)⟩⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z1765,(R u57 Z2925 57),(R Z3973 u79 79)⟩,⟨Z903,(R u121 (R u107 Z2102 107) 121),(R (R Z3180 u58 58) u64 64),(R Z4060 u91 91)⟩,⟨(R u21 Z1140 21),(R u107 Z2414 107),Z3524,(R u21 Z1140 21)⟩,⟨(R u32 Z1501 32),(R u120 (R u100 Z2679 100) 120),Z3830,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1547 u96 96),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨Z694,(R u101 Z1898 101),(R u121 Z2974 121),Z4001⟩,⟨(R (R Z988 u67 67) u91 91),(R u37 Z2278 37),Z3258,Z4102⟩,⟨(R u120 Z1221 120),Z2485,Z3618,(R u120 Z1221 120)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u32 (R Z1627 u28 28) 32),Z2824,Z3915⟩,⟨(R u32 Z780 32),(R u101 Z1985 101),(R u121 Z3027 121),Z4021⟩,⟨(R u21 Z1044 21),Z2348,(R Z3313 u96 96),Z4143⟩,⟨Z1319,Z2589,Z3715,Z1319⟩⟩,⟨⟨(R Z480 u12 12),Z1729,(R u120 Z2903 120),Z3958⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 (R u100 Z2049 100) 120),(R u57 Z3112 57),Z4044⟩,⟨(R u21 Z1081 21),Z2375,Z3460,Z4167⟩,⟨(R u76 Z1440 76),Z2646,Z3787,(R u76 Z1440 76)⟩⟩,⟨⟨(R u76 Z603 76),(R u107 (R u100 Z1799 100) 107),(R u121 Z2931 121),(R Z3979 u79 79)⟩,⟨Z924,(R u44 Z2130 44),Z3200,Z4081⟩,⟨(R u85 Z1156 85),(R Z2432 u79 79),Z3566,(R u85 Z1156 85)⟩,⟨Z1507,(R u100 Z2683 100),Z3841,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1515 32),(R u100 Z2689 100),Z3861⟩,⟨Z654,(R (R u100 Z1865 100) u108 108),(R u121 Z2936 121),Z3984⟩,⟨Z932,(R Z2164 u108 108),Z3208,Z4088⟩,⟨(R u85 Z1167 85),(R Z2459 u64 64),Z3574,(R u85 Z1167 85)⟩⟩,⟨⟨Z87,(R u32 Z1558 32),(R Z2777 u56 56),Z3896⟩,⟨Z713,(R u37 Z1913 37),(R u121 Z2979 121),Z4007⟩,⟨(R Z1011 u28 28),(R u101 Z2320 101),Z3263,Z4121⟩,⟨(R u57 Z1239 57),Z2537,Z3639,(R u57 Z1239 57)⟩⟩,⟨⟨Z384,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 Z2838 120),Z3942⟩,⟨(R u32 Z793 32),(R u101 Z1997 101),Z3052,Z4029⟩,⟨(R u85 Z1064 85),Z2362,Z3325,Z4151⟩,⟨Z1339,Z2601,Z3759,Z1339⟩⟩,⟨⟨(R u76 Z500 76),(R u100 Z1751 100),(R u120 Z2908 120),(R Z3963 u79 79)⟩,⟨Z883,(R u120 (R u100 Z2056 100) 120),(R u121 Z3137 121),(R Z4051 u91 91)⟩,⟨(R u85 Z1106 85),Z2390,Z3509,(R u85 Z1106 85)⟩,⟨Z1470,Z2662,Z3810,Z1470⟩⟩⟩,⟨⟨⟨Z35,Z1519,(R u100 Z2693 100),Z3868⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R u100 Z1870 100) u108 108),(R u121 Z2940 121),Z3990⟩,⟨Z941,(R Z2169 u108 108),(R Z3232 u64 64),Z4092⟩,⟨Z1182,Z2470,Z3579,Z1182⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1562 32),(R u120 Z2794 120),(R Z3902 u91 91)⟩,⟨Z720,(R u101 Z1936 101),(R u57 Z3000 57),Z4013⟩,⟨Z1029,Z2330,(R u120 Z3295 120),Z4134⟩,⟨(R u121 Z1268 121),Z2560,Z3663,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 (R u1 Z1677 1) 37),Z2849,Z3947⟩,⟨Z818,Z2011,(R Z3101 u108 108),(R Z4034 u91 91)⟩,⟨(R u85 Z1069 85),Z2368,Z3337,Z4157⟩,⟨(R Z1363 u28 28),Z2619,Z3775,(R Z1363 u28 28)⟩⟩,⟨⟨Z505,Z1755,(R u57 Z2919 57),(R Z3968 u79 79)⟩,⟨Z898,(R u57 Z2083 57),(R u121 Z3150 121),(R Z4057 u91 91)⟩,⟨Z1129,(R u107 Z2409 107),Z3519,Z1129⟩,⟨(R u85 Z1490 85),Z2675,Z3821,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1544,(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨Z678,(R u101 Z1890 101),(R u121 Z2944 121),Z3996⟩,⟨Z956,(R u44 Z2235 44),(R Z3236 u64 64),Z4099⟩,⟨(R u32 Z1199 32),(R Z2482 u108 108),Z3614,(R u32 Z1199 32)⟩⟩,⟨⟨(R u76 Z184 76),Z1571,Z2804,Z3909⟩,⟨(R Z747 u11 11),(R u37 Z1970 37),(R u57 Z3012 57),Z4017⟩,⟨Z1039,Z2342,Z3302,Z4139⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2566 u58 58),Z3707,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z476,(R u101 (R u65 Z1703 65) 101),(R u120 Z2895 120),Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 (R u100 Z2043 100) 120),Z3105,Z4041⟩,⟨(R u21 Z1077 21),Z2372,Z3446,Z4161⟩,⟨(R u76 Z1434 76),Z2643,Z3783,(R u76 Z1434 76)⟩⟩,⟨⟨(R u76 (R u75 Z596 75) 76),(R (R Z1787 u36 36) u43 43),(R u57 Z2927 57),(R Z3974 u79 79)⟩,⟨Z906,Z2117,(R (R Z3181 u58 58) u64 64),(R Z4062 u91 91)⟩,⟨(R u21 Z1142 21),Z2416,Z3525,(R u21 Z1142 21)⟩,⟨(R u32 Z1503 32),(R u120 Z2680 120),Z3833,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1550 u96 96),Z2753,Z3881⟩,⟨Z697,(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121),Z4002⟩,⟨Z989,(R u101 Z2304 101),Z3259,Z4115⟩,⟨(R u120 Z1224 120),(R Z2486 u108 108),Z3619,(R u120 Z1224 120)⟩⟩,⟨⟨Z284,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2826,Z3916⟩,⟨Z781,(R u101 Z1986 101),(R u121 (R u107 Z3028 107) 121),Z4023⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2356,Z3317,Z4145⟩,⟨Z1335,Z2590,Z3725,Z1335⟩⟩,⟨⟨(R u76 Z496 76),Z1732,(R u120 Z2904 120),Z3959⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2051 120),(R u57 Z3117 57),Z4045⟩,⟨(R u21 Z1083 21),Z2376,Z3465,(R u21 Z1083 21)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2647,Z3789,(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R u107 Z1808 107),(R u121 Z2932 121),(R Z3980 u79 79)⟩,⟨Z925,(R u44 Z2132 44),Z3204,Z4082⟩,⟨(R u85 Z1157 85),Z2435,Z3568,(R u85 Z1157 85)⟩,⟨(R u32 Z1511 32),(R u120 Z2684 120),Z3854,(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1516 32),(R u120 (R u100 Z2690 100) 120),Z3862⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R u100 Z1866 100) u108 108),(R u121 Z2937 121),(R Z3985 u91 91)⟩,⟨Z933,(R Z2165 u108 108),Z3209,Z4089⟩,⟨(R u85 Z1168 85),Z2464,Z3575,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1559 32),(R u120 Z2790 120),(R Z3897 u79 79)⟩,⟨Z715,(R u101 Z1932 101),(R u121 Z2980 121),Z4008⟩,⟨(R Z1013 u28 28),(R u101 Z2322 101),Z3291,Z4122⟩,⟨(R u57 Z1242 57),Z2541,Z3644,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,Z1659,(R u120 Z2840 120),Z3943⟩,⟨(R u32 Z797 32),(R u101 Z1999 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4031⟩,⟨(R u85 Z1065 85),Z2365,Z3327,Z4152⟩,⟨Z1340,Z2615,Z3762,Z1340⟩⟩,⟨⟨(R u76 Z501 76),(R u100 Z1752 100),(R u120 Z2909 120),(R Z3964 u79 79)⟩,⟨Z894,(R u120 Z2057 120),(R u121 Z3138 121),(R Z4052 u91 91)⟩,⟨(R u85 Z1107 85),Z2392,Z3512,(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),(R (R Z2672 u36 36) u56 56),Z3816,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1525,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨Z671,(R u37 Z1878 37),(R u121 Z2941 121),Z3991⟩,⟨Z944,(R u107 (R u75 Z2209 75) 107),(R Z3233 u64 64),Z4094⟩,⟨(R u32 Z1187 32),Z2475,Z3589,(R u32 Z1187 32)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1563 32),(R u120 Z2795 120),Z3904⟩,⟨Z722,(R u101 Z1937 101),(R u57 Z3001 57),Z4014⟩,⟨Z1036,Z2335,Z3296,Z4135⟩,⟨Z1288,(R Z2562 u58 58),Z3665,Z1288⟩⟩,⟨⟨Z459,(R u37 (R u1 Z1678 1) 37),Z2858,Z3948⟩,⟨(R u76 Z821 76),Z2020,(R Z3102 u108 108),Z4036⟩,⟨(R u85 Z1073 85),Z2369,Z3339,Z4158⟩,⟨(R (R Z1364 u11 11) u28 28),Z2620,Z3776,(R (R Z1364 u11 11) u28 28)⟩⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z1758,(R u57 Z2922 57),(R Z3970 u79 79)⟩,⟨Z899,(R u121 (R u107 Z2093 107) 121),Z3158,(R Z4058 u91 91)⟩,⟨(R u21 Z1130 21),Z2411,Z3521,(R u21 Z1130 21)⟩,⟨(R u85 Z1493 85),(R u100 Z2676 100),Z3823,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1545,(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨Z684,(R u101 Z1891 101),(R u121 Z2945 121),Z3999⟩,⟨Z969,(R u44 (R (R (R Z2247 u12 12) u36 36) u43 43) 44),Z3237,Z4100⟩,⟨(R u120 Z1215 120),(R Z2483 u108 108),Z3615,(R u120 Z1215 120)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1572,Z2806,Z3911⟩,⟨(R Z749 u11 11),(R u37 Z1972 37),(R u57 Z3014 57),(R Z4018 u91 91)⟩,⟨Z1040,Z2345,(R u120 Z3304 120),Z4140⟩,⟨(R Z1313 u58 58),Z2583,Z3708,(R Z1313 u58 58)⟩⟩,⟨⟨Z478,(R u101 (R u65 Z1704 65) 101),(R u120 Z2899 120),Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2045 120),(R u57 Z3106 57),Z4042⟩,⟨(R u21 Z1079 21),Z2373,Z3454,Z4165⟩,⟨Z1435,Z2644,Z3784,Z1435⟩⟩,⟨⟨(R u76 (R u75 Z597 75) 76),(R u107 (R u100 Z1796 100) 107),(R (R u57 Z2929 57) u58 58),(R Z3976 u79 79)⟩,⟨Z920,(R u44 Z2121 44),(R Z3183 u58 58),(R Z4063 u91 91)⟩,⟨(R u21 Z1144 21),(R u107 Z2420 107),Z3563,(R u21 Z1144 21)⟩,⟨(R u32 Z1504 32),(R u100 Z2681 100),Z3835,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1553,Z2770,Z3882⟩,⟨Z704,Z1905,(R u121 Z2976 121),Z4003⟩,⟨Z990,(R u101 Z2310 101),Z3260,Z4116⟩,⟨(R u120 Z1227 120),(R Z2487 u108 108),Z3620,(R u120 Z1227 120)⟩⟩,⟨⟨Z291,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2829 u56 56),Z3917⟩,⟨(R u32 Z785 32),(R u101 Z1987 101),(R u121 Z3036 121),Z4025⟩,⟨(R u85 Z1060 85),Z2358,Z3318,Z4146⟩,⟨Z1336,Z2591,Z3727,Z1336⟩⟩,⟨⟨(R u76 Z497 76),(R Z1734 u36 36),(R u120 Z2905 120),Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,(R u57 Z3118 57),Z4047⟩,⟨(R u21 Z1085 21),Z2379,Z3467,(R u21 Z1085 21)⟩,⟨Z1447,Z2649,Z3792,Z1447⟩⟩,⟨⟨Z618,(R u100 Z1845 100),(R u121 Z2933 121),Z3981⟩,⟨Z929,(R Z2142 u58 58),Z3205,Z4085⟩,⟨(R u85 Z1158 85),(R u44 Z2436 44),Z3569,(R u85 Z1158 85)⟩,⟨(R u32 Z1512 32),(R u120 (R u100 Z2685 100) 120),Z3858,(R u32 Z1512 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
