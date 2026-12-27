import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 155653) (lf 139100905906333) (lf 468429893160960036) (lf 10469859356)) (node (lf 1220629) (lf 127008023109831) (lf 69826572574823) (lf 126455917625396)) (node (lf 15101075615) (lf 53331750395977) (lf 68727664902204) (lf 131955623329876)) (node (lf 7449600047) (lf 53332555767885) (lf 3178833) (lf 7449600047))) (node (node (lf 11074084997) (lf 140200686117039) (lf 7047274597) (lf 126454441230366)) (node (lf 117108257235077) (lf 8560262138234951729288) (lf 140203773452463) (lf 1925174)) (node (lf 1351717) (lf 132505178546321) (lf 141304359002353) (lf 139653010145376)) (node (lf 106114751766673) (lf 139103053652125) (lf 92368640737296) (lf 106114751766673))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 132506789388489) (lf 15301640227)) (node (lf 87421443301511) (lf 6241787981) (lf 9445818464106941382832) (lf 139650862661696)) (node (lf 88858040197222780681601030) (lf 531472590289027094) (lf 3326211) (lf 138554572243056)) (node (lf 532535) (lf 69825364418639) (lf 86871619387416) (lf 532535))) (node (node (lf 110511187435657) (lf 117111747289221) (lf 62129722662989) (lf 125355600674856)) (node (lf 102815008792731) (lf 6375989319) (lf 974951) (lf 17047249022)) (node (lf 1532077) (lf 123709622493337) (lf 3326251) (lf 1532077)) (node (lf 68723839311917) (lf 140202699579551) (lf 131951596797976) (lf 68723839311917)))) (node (node (node (lf 1204357) (lf 35738356211743) (lf 4353927054535982596166) (lf 139648446742556)) (node (lf 46731190542357) (lf 7896134315035445444742) (lf 69826572574767) (lf 138550545711156)) (node (lf 12953297041) (lf 62127843385361) (lf 2089087) (lf 125358687682646)) (node (lf 11745419407) (lf 53332555702301) (lf 3318163) (lf 11745419407))) (node (node (lf 7231862348606289805445) (lf 1144019321196232862) (lf 7047274537) (lf 138549069316126)) (node (lf 7822230220957683957892) (lf 1695949) (lf 62129856946257) (lf 12885450816)) (node (lf 95119098552453) (lf 5704933395) (lf 141304358904001) (lf 131956697071716)) (node (lf 132503030800529) (lf 1826911) (lf 13087408144) (lf 132503030800529))) (node (node (lf 40133852209157) (lf 1630403) (lf 1080992019110461640) (lf 16107044899)) (node (lf 118208171532423) (lf 7315628109) (lf 1007715) (lf 14362894422)) (node (lf 126455515504774) (lf 122060287959238) (lf 3211543) (lf 126455515504774)) (node (lf 434217) (lf 123710025195735) (lf 10200989720) (lf 434217))) (node (node (lf 918828892453732493) (lf 56630151028807) (lf 68726792429645) (lf 131952670539816)) (node (lf 981871590655615122) (lf 14966989007) (lf 8523800663) (lf 125357748158536)) (node (lf 128655344124076) (lf 1008925627905638552) (lf 3350935) (lf 128655344124076)) (node (lf 95507501207548606221221916) (lf 1843297) (lf 10469269532) (lf 95507501207548606221221916)))) (node (node (node (lf 1597587) (lf 69823216705591) (lf 130857454854342) (lf 10603642910)) (node (lf 46732801187861) (lf 468418346611163204) (lf 110620845065368920025317422) (lf 1597494)) (node (lf 15101075609) (lf 132505178595529) (lf 572024230804963390) (lf 138552827412566)) (node (lf 1450033) (lf 68725718556701) (lf 3342703) (lf 1450033))) (node (node (lf 4765048839) (lf 12953575601) (lf 7047258153) (lf 442403)) (node (lf 47830433718279) (lf 1695939) (lf 508966138500743216) (lf 117660629778496)) (node (lf 125905424130181) (lf 50583239802900) (lf 141304224555201) (lf 131956831289446)) (node (lf 1482805) (lf 53332690001999) (lf 123154966773776) (lf 1482805))) (node (node (lf 92919001325703) (lf 46734143692805) (lf 893035) (lf 11274731560)) (node (lf 10268893333) (lf 14027432077) (lf 549504032302579762) (lf 15302418532)) (node (lf 1044931881915957412) (lf 122060220711062) (lf 3178789) (lf 1044931881915957412)) (node (lf 335897) (lf 123710025162911) (lf 109961363914776) (lf 335897))) (node (node (lf 44533509398543) (lf 56630687883271) (lf 132507057823949) (lf 105565196386356)) (node (lf 1302559) (lf 16040845519) (lf 8523849851) (lf 138551887888456)) (node (lf 7315234853) (lf 122060556427418) (lf 3227975) (lf 7315234853)) (node (lf 139100906021021) (lf 6510313552) (lf 105563585773596) (lf 139100906021021)))) (node (node (node (lf 2483200005) (lf 96111964126363120197550110) (lf 1071984270166769830) (lf 116558836432926)) (node (lf 117108257235091) (lf 128106595147973) (lf 132507192058031) (lf 15033172022)) (node (lf 303139) (lf 132505178579145) (lf 140754603065534) (lf 15033262176)) (node (lf 106114751783057) (lf 139103322218715) (lf 83572547584016) (lf 106114751783057))) (node (node (lf 11208351879) (lf 17248559281) (lf 128108608659625) (lf 13422362659)) (node (lf 47832446984199) (lf 1925339) (lf 9445818464107210014928) (lf 12885778496)) (node (lf 1026915284316102788) (lf 1761367) (lf 3195139) (lf 16912449643)) (node (lf 103366241058964) (lf 53332689936415) (lf 131951059927056) (lf 103366241058964))) (node (node (lf 92919001325701) (lf 117111747322053) (lf 1941739) (lf 109962437656616)) (node (lf 14563877013) (lf 15906611405) (lf 1876181) (lf 1925315)) (node (lf 1044931881915941000) (lf 123709622509769) (lf 3227943) (lf 1044931881915941000)) (node (lf 1548349) (lf 122610245099679) (lf 125354526933016) (lf 1548349))) (node (node (lf 10134659219) (lf 127007486189767) (lf 132507057627309) (lf 116560312827956)) (node (lf 10671562897) (lf 53331750412361) (lf 8523833403) (lf 125358553464916)) (node (lf 4228259887) (lf 53332555816989) (lf 3244363) (lf 4228259887)) (node (lf 139101174472877) (lf 1876069) (lf 117658213859356) (lf 139101174472877))))) (node (node (node (node (lf 286727) (lf 9298023808194401632412) (lf 486445941139210276) (lf 15771861020)) (node (lf 46730922074131) (lf 118211393151111) (lf 62129856897103) (lf 12080472116)) (node (lf 10537345169) (lf 62128917192781) (lf 68727664771132) (lf 138552693194836)) (node (lf 11879702695) (lf 68725987057749) (lf 3211601) (lf 11879702695))) (node (node (lf 13221568645) (lf 140200686117023) (lf 7584161895) (lf 10604077086)) (node (lf 117110136316053) (lf 8560262142083443769480) (lf 8855513644349823500462) (lf 16107044918)) (node (lf 55528357437477) (lf 8265082710607389065360) (lf 141304359002337) (lf 126459138850916)) (node (lf 132504104607917) (lf 9298167940976811344028) (lf 98965710602256) (lf 132504104607917))) (node (node (lf 1122313) (lf 680003) (lf 132506789388457) (lf 15435874339)) (node (lf 118208171548823) (lf 7315529805) (lf 9445818463007429755056) (lf 13423370312)) (node (lf 96218610196615) (lf 531476438915268630) (lf 3350935) (lf 139654083887216)) (node (lf 450601) (lf 52232641437727) (lf 10200834072) (lf 450601))) (node (node (lf 110512261177481) (lf 8412670172895966150788) (lf 62129722662957) (lf 126455112319016)) (node (lf 120407194837147) (lf 7449731143) (lf 974935) (lf 116561655005256)) (node (lf 1532079) (lf 119311307448473) (lf 3178813) (lf 1532079)) (node (lf 68723839311901) (lf 8265145767599913156766) (lf 138548666662936) (lf 68723839311901)))) (node (node (node (lf 1597573) (lf 69823350956087) (lf 4353927054535982596134) (lf 10603487262)) (node (lf 46730922074117) (lf 8486430125394151096454) (lf 69826438291535) (lf 139650057355316)) (node (lf 15101075613) (lf 62128917192721) (lf 69827243663423) (lf 14362173526)) (node (lf 16040452263) (lf 68725987057693) (lf 3178861) (lf 16040452263))) (node (node (lf 1105927) (lf 1581121) (lf 7584161893) (lf 139648580960286)) (node (lf 1237015) (lf 1679555) (lf 508967238281003088) (lf 13087801408)) (node (lf 125905692598437) (lf 1744981) (lf 141304358772929) (lf 139653278580836)) (node (lf 132504104607889) (lf 53332690034775) (lf 109960827043856) (lf 132504104607889))) (node (node (lf 40133852274697) (lf 1613893) (lf 1080992019110461608) (lf 16912449571)) (node (lf 711652314142883974) (lf 14027432133) (lf 1007699) (lf 15033172035)) (node (lf 1384489) (lf 999917878962077846) (lf 3227927) (lf 1384489)) (node (lf 434201) (lf 140202833862875) (lf 105563317338136) (lf 434201))) (node (node (lf 113810124972175) (lf 56630687899719) (lf 68726792429613) (lf 138549740404776)) (node (lf 981886983952629915) (lf 16040730831) (lf 8523800631) (lf 126457259802696)) (node (lf 1417261) (lf 1008925627771322520) (lf 3178821) (lf 1417261)) (node (lf 106115557187765) (lf 53332622934096) (lf 92369446043676) (lf 106115557187765)))) (node (node (node (lf 106662426886276) (lf 69823216705567) (lf 130857454854310) (lf 105563719991326)) (node (lf 46732801122309) (lf 468414498119122952) (lf 110621361578709332567638062) (lf 13422362678)) (node (lf 15101075601) (lf 114912858284177) (lf 572024230268092478) (lf 139652339056726)) (node (lf 35737416605713) (lf 68725718491165) (lf 3252619) (lf 35737416605713))) (node (node (lf 10134560903) (lf 17248559295) (lf 7584161865) (lf 12885426211)) (node (lf 47832447000599) (lf 1794255) (lf 132507192107241) (lf 123158187999296)) (node (lf 99517413499013) (lf 46734747664404) (lf 141303419248833) (lf 139653412798566)) (node (lf 33538661720085) (lf 69825498701911) (lf 125353990062096) (lf 33538661720085))) (node (node (lf 110511187370119) (lf 55531042086981) (lf 909419) (lf 105564391079976)) (node (lf 84122774184073) (lf 14832738501) (lf 2072805) (lf 15436636262)) (node (lf 8560081976655523119240) (lf 123709622509781) (lf 3227941) (lf 8560081976655523119240)) (node (lf 4228358203) (lf 140202833862863) (lf 116558433779736) (lf 4228358203))) (node (node (lf 7674638247921714299016) (lf 98530627489893313900199942) (lf 132507057823917) (lf 12080144436)) (node (lf 423372451913875470) (lf 16040714383) (lf 8389615707) (lf 139651399532616)) (node (lf 7315365933) (lf 1810525) (lf 3342663) (lf 7315365933)) (node (lf 106115557138605) (lf 15101305041) (lf 10469531676) (lf 106115557138605)))) (node (node (node (lf 4630683653) (lf 106115691405471) (lf 130857387475110) (lf 117658348077086)) (node (lf 99516339658901) (lf 8560262142083443769540) (lf 140203907735759) (lf 15301640246)) (node (lf 319523) (lf 114912724066449) (lf 140754602934462) (lf 15772418144)) (node (lf 132504104607919) (lf 139103053766813) (lf 85771570872336) (lf 132504104607919))) (node (node (lf 11208417415) (lf 1153027620231151792) (lf 132506789404873) (lf 14227767331)) (node (lf 84022336846697872777953286) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 15772155968)) (node (lf 1368103) (lf 531476438915366982) (lf 3227907) (lf 16913358972)) (node (lf 4228309031) (lf 69825498701855) (lf 138548129792016) (lf 4228309031))) (node (node (lf 110511187370117) (lf 125907840344261) (lf 1958123) (lf 116559507521576)) (node (lf 14563877001) (lf 5436465223) (lf 1876149) (lf 16107724912)) (node (lf 385059) (lf 123709622509721) (lf 3162411) (lf 385059)) (node (lf 68723570860061) (lf 140202699612319) (lf 126454038577176) (lf 68723570860061))) (node (node (lf 10403094675) (lf 127008023060679) (lf 139104127393965) (lf 117659824472116)) (node (lf 12953313433) (lf 62127843434569) (lf 2072701) (lf 126458065109076)) (node (lf 7449485359) (lf 68725718605909) (lf 3260747) (lf 7449485359)) (node (lf 139101174472861) (lf 59930430971973) (lf 123155772080156) (lf 139101174472861))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564735) (lf 1062977070777794724) (lf 131951865233436)) (node (lf 46731190509587) (lf 127007486173319) (lf 62129856897071) (lf 15772057652)) (node (lf 12953297049) (lf 62128917192777) (lf 68726725247036) (lf 139652204838996)) (node (lf 16040468655) (lf 53332555767837) (lf 3277149) (lf 16040468655))) (node (node (lf 13221666949) (lf 140200551866527) (lf 62129454243913) (lf 15771877406)) (node (lf 99516339626117) (lf 8560262142083443753096) (lf 9372026984762365821102) (lf 16912449590)) (node (lf 88253503491431971867082756) (lf 5839167571) (lf 141304359002305) (lf 15301697636)) (node (lf 106114751733905) (lf 9298154428528259072156) (lf 9664118800) (lf 106114751733905))) (node (node (lf 13745036271623) (lf 811075) (lf 128108474212521) (lf 876579)) (node (lf 118207768879239) (lf 6241755205) (lf 1007735) (lf 14227767363)) (node (lf 127005338443943) (lf 122610110881943) (lf 3178773) (lf 127005338443943)) (node (lf 450585) (lf 69825364418591) (lf 92369177608216) (lf 450585))) (node (node (lf 110512261243017) (lf 1630279) (lf 68727060930637) (lf 11275165736)) (node (lf 102815008776339) (lf 7449862223) (lf 974903) (lf 117661166649416)) (node (lf 1925295) (lf 123709622395033) (lf 3326269) (lf 1925295)) (node (lf 68723570810909) (lf 9371954918371161129118) (lf 139648178307096) (lf 68723570810909)))) (node (node (node (lf 1204359) (lf 69823350956079) (lf 4353900032388126785574) (lf 92369580261406)) (node (lf 46732801155093) (lf 1646665) (lf 69826438291503) (lf 12885426230)) (node (lf 12953264273) (lf 101553901283135817486237712) (lf 572024230805094494) (lf 15772336214)) (node (lf 16040583343) (lf 68725718556749) (lf 3211631) (lf 16040583343))) (node (node (lf 2617434119) (lf 35738289143856) (lf 62129454227529) (lf 11274616867)) (node (lf 47830433718291) (lf 1794253) (lf 508967238281003056) (lf 109964048269376)) (node (lf 99517145063557) (lf 51132995510293) (lf 141304224686305) (lf 15435915366)) (node (lf 8855301943827497320592) (lf 69825498701915) (lf 116557896908816) (lf 8855301943827497320592))) (node (node (lf 40134926016521) (lf 46734412161093) (lf 1049465172316979368) (lf 17046683683)) (node (lf 1253401) (lf 14832771277) (lf 1007667) (lf 15033983072)) (node (lf 128104984289447) (lf 122060287959190) (lf 3326231) (lf 128104984289447)) (node (lf 532521) (lf 123710025162959) (lf 10201096216) (lf 532521))) (node (node (lf 927837191354318991) (lf 47833655336967) (lf 110016824881924623630434348) (lf 139649252048936)) (node (lf 1286173) (lf 14966972615) (lf 7986798647) (lf 15772221512)) (node (lf 3288703013) (lf 6376104027) (lf 3227973) (lf 3288703013)) (node (lf 139101174472891) (lf 6510329948) (lf 98966515908636) (lf 139101174472891)))) (node (node (node (lf 1089541) (lf 69823216672815) (lf 1071984270166769830) (lf 13087522846)) (node (lf 83417800140907063963435012) (lf 468418346611163144) (lf 140203907735783) (lf 14227767350)) (node (lf 1008893188419813520) (lf 132506252353743) (lf 572022031244836926) (lf 125359358771296)) (node (lf 106114751783081) (lf 105181121531399715726917660) (lf 3187075) (lf 106114751783081))) (node (node (lf 11208302727) (lf 12953559217) (lf 7584161833) (lf 548899)) (node (lf 47830836371475) (lf 1925327) (lf 132507192107217) (lf 125357211287616)) (node (lf 125906229502117) (lf 50583239688212) (lf 3162371) (lf 16107044971)) (node (lf 270245118056103956) (lf 53332690001951) (lf 126453501706256) (lf 270245118056103956))) (node (node (lf 110512261111943) (lf 55531042021381) (lf 876643) (lf 11274838056)) (node (lf 10268893321) (lf 15906480325) (lf 2072789) (lf 1925187)) (node (lf 1044928033423917192) (lf 119311441764553) (lf 3309861) (lf 1044928033423917192)) (node (lf 12819341499) (lf 123710025097375) (lf 117657945423896) (lf 12819341499))) (node (node (lf 1543675923) (lf 98531217785703672605851654) (lf 139104396091597) (lf 13087703092)) (node (lf 10671595673) (lf 8781650092566125265038) (lf 8389615675) (lf 117661971955796)) (node (lf 15906218149) (lf 53332555817045) (lf 3162443) (lf 15906218149)) (node (lf 106115557138589) (lf 9445746397716005191888) (lf 109961632350236) (lf 106115557138589)))) (node (node (node (lf 4630814725) (lf 140200686117051) (lf 1908841) (lf 123155906297886)) (node (lf 117108525703317) (lf 7969930299079227113608) (lf 140203907735727) (lf 15435874358)) (node (lf 417827) (lf 132506252353741) (lf 1153061708313116862) (lf 131956428636256)) (node (lf 106114751766697) (lf 123709890928845) (lf 86871082516496) (lf 106114751766697))) (node (node (lf 13355901063) (lf 1597507) (lf 132506789404841) (lf 14362001443)) (node (lf 87421443301523) (lf 1679437) (lf 8892402629997261095088) (lf 131954281152576)) (node (lf 56628540153895) (lf 423386199232135190) (lf 3252619) (lf 17046683755)) (node (lf 450613) (lf 52232909938719) (lf 139647641436176) (lf 450613))) (node (node (lf 110512261111941) (lf 117111478853765) (lf 1941613) (lf 117659019165736)) (node (lf 972861642219094152) (lf 6376005711) (lf 1745077) (lf 16912449603)) (node (lf 10994736881380318609442) (lf 119311441666201) (lf 3244331) (lf 10994736881380318609442)) (node (lf 68723839311925) (lf 140202699579599) (lf 10201423896) (lf 68723839311925))) (node (node (lf 10403111059) (lf 118210990497927) (lf 9298226494919463764140) (lf 123157382692916)) (node (lf 15100797081) (lf 62128917192783) (lf 68726792364093) (lf 14227955796)) (node (lf 4228243495) (lf 51133398294557) (lf 3293515) (lf 4228243495)) (node (lf 103915996946589) (lf 486445941139456068) (lf 125354795368476) (lf 103915996946589))))) (node (node (node (node (lf 1106053) (lf 69823350956091) (lf 1892455) (lf 138548935098396)) (node (lf 46732801122323) (lf 127008023044231) (lf 69826572574799) (lf 131953475846196)) (node (lf 15100780697) (lf 53331750363153) (lf 1153060608667254972) (lf 123159664394326)) (node (lf 12819226791) (lf 68725987057741) (lf 3211615) (lf 12819226791))) (node (node (lf 13221798021) (lf 864796144299262110) (lf 7047274569) (lf 131951999451166)) (node (lf 7822122132367603810436) (lf 12175328519692063703106) (lf 1974385) (lf 17046683702)) (node (lf 99517413531813) (lf 6107603027) (lf 141304358904033) (lf 15772450916)) (node (lf 132504104607913) (lf 9298167940976408625308) (lf 105562780467216) (lf 132504104607913))) (node (node (lf 40133852209159) (lf 1614019) (lf 132506789159081) (lf 1925155)) (node (lf 118208171532435) (lf 7315497029) (lf 974931) (lf 14228676692)) (node (lf 127004935774343) (lf 122609976533143) (lf 3227925) (lf 127004935774343)) (node (lf 532533) (lf 105784551419033653416149022) (lf 98966247473176) (lf 532533))) (node (node (lf 7379382255801213173892) (lf 47834058006599) (lf 68727060930605) (lf 15771959336)) (node (lf 837756402579759250) (lf 14027448519) (lf 8523800679) (lf 123158724870216)) (node (lf 1925307) (lf 1008925627905638600) (lf 3309887) (lf 1925307)) (node (lf 68723570745373) (lf 9371950412022486253726) (lf 86871887822876) (lf 68723570745373)))) (node (node (node (lf 1597575) (lf 69823350956063) (lf 4353927054535982366758) (lf 98966650126366)) (node (lf 46731190509573) (lf 44535120453701) (lf 69826438094895) (lf 548918)) (node (lf 15100747921) (lf 123709085573321) (lf 572024230805094462) (lf 131955757547606)) (node (lf 16040452239) (lf 51132995575837) (lf 3285391) (lf 16040452239))) (node (node (lf 4764917767) (lf 12953575613) (lf 7047258185) (lf 12080021539)) (node (lf 47830836387863) (lf 1925325) (lf 508967238012370992) (lf 116561118134336)) (node (lf 125906229469349) (lf 50583239802948) (lf 141304224686273) (lf 15772467302)) (node (lf 3691421747) (lf 53332690034719) (lf 117657408552976) (lf 3691421747))) (node (node (lf 84122371432583) (lf 55531042054213) (lf 1925227) (lf 98967321215016)) (node (lf 13745371906056) (lf 15906513101) (lf 811091) (lf 15301640259)) (node (lf 792726454291169416) (lf 118761685827734) (lf 3326235) (lf 792726454291169416)) (node (lf 532505) (lf 140202833862871) (lf 13087473688) (lf 532505))) (node (node (lf 927837191354310790) (lf 56630687948871) (lf 139104396091621) (lf 12080037940)) (node (lf 10537361557) (lf 16040714439) (lf 7986667575) (lf 131954818023496)) (node (lf 4094009381) (lf 14967070875) (lf 3211591) (lf 4094009381)) (node (lf 103916399665309) (lf 6510329936) (lf 10469425180) (lf 103916399665309)))) (node (node (node (lf 1409359877) (lf 69823216672799) (lf 127558852591782) (lf 109961766567966)) (node (lf 99516071190675) (lf 468418346611146760) (lf 132507192058063) (lf 14362001462)) (node (lf 1008911880251736208) (lf 123709085556937) (lf 140754603065566) (lf 126458870415456)) (node (lf 132503030849705) (lf 123709890978005) (lf 3219847) (lf 132503030849705))) (node (node (lf 13355786375) (lf 17248559293) (lf 7047028777) (lf 1597475)) (node (lf 47832447049751) (lf 1794243) (lf 132507191877809) (lf 126456722931776)) (node (lf 125906229436549) (lf 990910679573102740) (lf 3187075) (lf 16108052592)) (node (lf 103915996881045) (lf 69825498701903) (lf 15771762704) (lf 103915996881045))) (node (node (lf 84122371432581) (lf 97926681079912863791333380) (lf 1007723) (lf 13087604776)) (node (lf 10268876937) (lf 13758931085) (lf 2072757) (lf 1597547)) (node (lf 1044931881915957384) (lf 119311441764505) (lf 3211559) (lf 1044931881915957384)) (node (lf 104466222637210) (lf 140202699612375) (lf 123155503644696) (lf 104466222637210))) (node (node (lf 3422740499) (lf 118211393167559) (lf 139104396091565) (lf 109963242962996)) (node (lf 12953313437) (lf 1712209) (lf 8523833435) (lf 123159530176596)) (node (lf 12684992653) (lf 68725987057755) (lf 3195211) (lf 12684992653)) (node (lf 139101174472885) (lf 6913040483) (lf 116558702215196) (lf 139101174472885)))) (node (node (node (lf 10000343173) (lf 106115691307167) (lf 62129454243941) (lf 125354929586206)) (node (lf 99516071190661) (lf 8560226109437932765320) (lf 140203773452495) (lf 876598)) (node (lf 811043) (lf 132506252353737) (lf 140203706269886) (lf 138553498501216)) (node (lf 132503030833321) (lf 139103322218701) (lf 9663963152) (lf 132503030833321))) (node (node (lf 13356032135) (lf 565315) (lf 128108608430249) (lf 15033172003)) (node (lf 118207768879251) (lf 5436448837) (lf 9445818464107209818288) (lf 138551351017536)) (node (lf 56628540203047) (lf 531476438915366934) (lf 3293443) (lf 17047576702)) (node (lf 4362526745) (lf 69825364451359) (lf 85772107743256) (lf 4362526745))) (node (node (lf 92919001391241) (lf 125907571875973) (lf 68727060930661) (lf 123156577386536)) (node (lf 10404369013426366930962) (lf 7449747535) (lf 1040503) (lf 16913031292)) (node (lf 1433773) (lf 123709622493385) (lf 3309867) (lf 1433773)) (node (lf 35738221912093) (lf 122609976598687) (lf 15771828248) (lf 35738221912093))) (node (node (lf 84672462880915) (lf 127007083520135) (lf 1957999) (lf 125356405981236)) (node (lf 12953313425) (lf 53331750412305) (lf 68727664902236) (lf 15772319828)) (node (lf 7449468967) (lf 68725718605853) (lf 3342667) (lf 7449468967)) (node (lf 139100905971869) (lf 486445941139456036) (lf 126454307012636) (lf 139100905971869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d160e681c10ca1 0x1d1e34e84230d45 0x296052812d0371 0x85c3a4c4f10a21) (w 0xc9419f474b89d6 0x13fc265832e8e9b 0x87411081688e9f 0x131c26585108ea3)) (q (w 0xd0c263833c8ea7 0xd0e1ee8348867b 0x1d2a19ec26b0679 0x120428747558776) (w 0x3bc03d80e68eaf 0x1d66192833081cf 0x140a3adc0c30699 0x304009475d89e2))) (q (q (w 0x11bc33f475f817a 0x5a23b0c6870d12 0x102210dc21b043e 0x165c2bb421f87ee) (w 0x44407d861c8ec7 0x1d9e26e85d28ecb 0x1c1a257c423095d 0x1b923b4c6e706ba)) (q (w 0x1da63b4835b06ca 0x184a3b5c7650d65 0x1dae3b5811101fa 0x10023b6c27d0081) (w 0x9ec1a7476f899e 0x1dce278850c8ee3 0x1aca3bac4cb0a19 0x143a3bbc6ad06ca)))) (q (q (q (w 0x1c9c0b4477989e2 0xd2a3bdc127025e 0x82c288477d84fa 0x1dfe1e7877c8417) (w 0x2ea3c0c1050bcd 0x28c2fb45498a92 0x6740b447838bda 0x1bfc3a887048f0b)) (q (w 0x1e2612c83368f0f 0x1e2e37180a30ced 0x141a3c6c4c90801 0x135433c478f88de) (w 0x14423c9c4d70f23 0x28c380479589be 0x16242be47978d0e 0x157e0ae82a70abe))) (q (q (w 0x4a3ccc1a70475 0x127425d479b84fa 0x150c2b0479d88de 0xf843ad456182ba) (w 0x152e2c9854a8eb7 0x1e0c04d809d0cf1 0xa8416582a2813b 0x1e7e1d483ee8f07)) (q (w 0x141a2a6c5430a99 0x17623d0c3a108ea 0xf923d1c5e10856 0x1e7c1a647a586de) (w 0x1e9e1c185e28f3f 0x1ea633e81110ce1 0x1aba3cdc2490f35 0x1ac23d5c6f70222))))) (q (q (q (q (w 0x5623d6c7070222 0x41435947af834e 0x3d430e47b1820e 0x13dc28847b3820e) (w 0x1ede24085148f6b 0x10223dcc5330981 0x5623ddc3f70902 0xcfa0cec19d024e)) (q (w 0x185400947bd8ea6 0x30c06280bf0c2b 0x1b243af861a8f7f 0x69c0ab475f8f7e) (w 0x9e437247bf888e 0x79428142798502 0x1d8c2c647c18716 0x164c29d458d854e))) (q (q (w 0x1f16002855d0f87 0xa9c00287c30af1 0x1f1e2c985788f87 0x1f2627483b30675) (w 0x1f2e071839b06e1 0x7c60f8820102d1 0xff2100c5430a81 0x150e1978541899e)) (q (w 0xcc23e6c4f109fd 0x1ab23e7c3850122 0x1a8a3e8c6b5049e 0xfc23e9c69b08be) (w 0xc2c1f747d5860a 0x1f66127832e8faf 0xfc23edc0890bd9 0x14ec00247dd85ee)))) (q (q (q (w 0xb3c23e453b8a7a 0x19fa29ec4bb0982 0x16423efc677049e 0x93c34947e18ac2) (w 0x5140b447e38d36 0x95412886e88fcb 0x1f163e2815c8fcf 0x5723f4c30707e1)) (q (w 0x132c27f455d8aba 0x13241fe47eb8662 0x15e62bc82a68fdb 0x5a23f7c1eb02d1) (w 0x140a0f7c1fd03de 0x1fc619781fd8996 0x1fce127842d0521 0x16aa3edc08d0fb5))) (q (q (w 0x123fac3050616 0xfb229ac5370a6a 0xea41f64537870a 0x1fe61c285ee8fef) (w 0x1f823fdc0af0c21 0x14440c08491040e 0x117c27f47e18a1a 0x133626685028ffb)) (q (w 0x147a3ffc3a90699 0xe142f54801844a 0x2441c287589007 0x82e275820a900b) (w 0x161e15387630b0d 0x1fba3b1c0ab0681 0x2dc30c47ef83e6 0xf141078510900f)))))) (q (q (q (q (q (w 0x202e1c887589013 0xb3c25d480d8122 0x624037480f8982 0x62604485ee80df) (w 0xcc2408c4810a19 0xc7c22548138722 0x20561ac829d0542 0xd2240bc3cd0691)) (q (w 0xfdc20548198792 0x13c41c885029037 0x207e09081b8903b 0x157a410c3a507e9) (w 0x206a411c48b091a 0xf143a548258902 0x20a622f8500904f 0x6e2415c45f0805))) (q (q (w 0x3840eb482d8136 0x20be26f874881c3 0x1722418c081103d 0x17ba419c1d10386) (w 0x70c350480b9016 0x10dc21486ea906b 0x1ede26f87b6906f 0x1d3241cc1c30d2d)) (q (w 0x20f61e2883b89c6 0x20fe220831f0981 0x189a100c2010009 0x2022420c6a3016e) (w 0x58c101484389d2 0x2116132833a82c7 0x12b2423c3cf0699 0x76440f48498902)))) (q (q (q (w 0x212e0f1881c903f 0x7360e681c30d19 0x13c4404484d8222 0x2134419480989d2) (w 0x1ae03582f4909b 0xbd618f843b0545 0x29e0068007014d 0x213e0fc81ed02d1)) (q (w 0x724428c1c30cdd 0x9fe13f82f490a7 0xbd635281e30bdd 0x95c15387c70ad9) (w 0x1f1e22f84650adb 0x215631480b70d49 0x128a037c03900dd 0x92414544a388b6))) (q (q (w 0xa2612482888517 0x1292131c24704c5 0x116423e44a588b6 0x11b6228846c88fb) (w 0x95a0a0c11b0281 0x9041394257847e 0x9d6120827484e7 0x124a092c1190249)) (q (w 0x114c248449388a6 0x1dfe1ac877e8923 0x20923abc4e70ead 0xe2c1f64825883e) (w 0x1f1e22887c690af 0x206a411c4531045 0x14fc0024859883e 0x1629c80048a7f))))) (q (q (q (q (w 0xa9a0aec55b02b9 0x15dc15345398aea 0x15d62bd82a68ab7 0xa9a2bbc57d054d) (w 0x16540ae42a78afe 0x14e62ca853882bb 0x156a002c5970009 0x164c2a3455b8b2e)) (q (w 0x154e2c985528a8f 0x15c22acc5930ab1 0x163c2ba45718b26 0x14fe2c4853e8aeb) (w 0x153a2bbc5890aed 0x15a42b2454f8ad2 0x15a636c80128acb 0x4a158c2b10025))) (q (q (w 0x18dc0094247848e 0x15f636b80128af7 0x4a11ec23d0025 0xaac00942498492) (w 0xade15b80128557 0x4a2bfc6570025 0x1b0c00945898da2 0x164e36380128b1f)) (q (w 0x4a2cac6ab0025 0x1b8400945978dbe 0x195e36d80128c6f 0x4a355c6c90025) (w 0x1b4c00946918d22 0x173e2e780128d87 0x4a363c6cd0025 0x16a400946758cea)))) (q (q (q (w 0x4600882ba8027 0xaea005c00b0575 0x139c412400f801e 0x16a611f87c68577) (w 0xa8a13fc05304fd 0x19ba364c31f088e 0x12ea366c1c1038e 0x1a02368c43d092a)) (q (w 0x1bca369c6870902 0x1a9a36bc72b049e 0x19fa104c20f0412 0x1a8a36cc6870856) (w 0x1caa36dc69b0856 0x185a36fc6f3085e 0x1ba2370c61f085e 0x1a4a3e3c42b0866))) (q (q (w 0x1cc2412c69b085e 0x19fa42dc4210856 0x143a42ec677085e 0x132427f485f88fe) (w 0xc9c3e1486187fe 0x22419a47c38652 0x219618183f090c7 0x133c0dc81210801)) (q (w 0x219e19a832f0102 0x6660d0819902d1 0xa9a0d0c3ad0f69 0xfb2181c2fd0606) (w 0xf643e54869875e 0x21ae063807e8f97 0xcba436c0890661 0xeb41f6486f86ea))))))) (q (q (q (q (q (q (w 0x21a2439c37510e3 0xe04432486986ea 0xf84111851a90cb 0xde443843e18a4a) (w 0x4f609e840c86f3 0x21c610b83bb0a29 0x165243ac2770685 0x21de005800f0022)) (q (w 0x1902109c2130a21 0x21e608c811f07fe 0x1b7443dc45f07f9 0x21f611f82450d9e) (w 0x20a243fc38307e1 0x158c0f4488189e2 0x117c1c188608ac7 0x221622b84fe9107))) (q (q (w 0x221e0ed84f50a05 0x5e60bc817b0a1d 0x5ee121823f065d 0x11b2444c47f097d) (w 0x222e22885390b16 0x160618685390b01 0xd32446c27b0691 0x148428b488f86aa)) (q (w 0x221622888849123 0x224e23482530a85 0x1f0a44ac02f0819 0x5ec198833504a6) (w 0xb841728408912f 0x7dc0fa860685cb 0xb601688949133 0x143244ac4950981)))) (q (q (q (w 0x1e5244dc45708a6 0x1ce244ec20709f2 0xb241fe489f89ae 0x228626e87028593) (w 0x10ec451c27b0821 0xfdc01648a5892a 0xc8414f48a789c2 0xfbc16f850c9153)) (q (w 0x1fb428048ab876e 0x22be0138246915b 0xa5a201c4fd0805 0x3c2c448b1860e) (w 0x1dc2459c00b0022 0x135c45048b586aa 0x21de35d88769143 0xafe15f82c30a85))) (q (q (w 0x92245bc4f90a1d 0x164424848b98022 0x164622e84c28923 0xfb23e2c1e10f89) (w 0x13cc28148bb8706 0x2c00786aa917b 0x1042355c70d0022 0x131428948bf892a)) (q (w 0x1d4428d44c58a2a 0x1d4428c45138a52 0x222228ac5290346 0xd54446488988ba) (w 0x230e13d82a29183 0xfec27f48c58876 0x231e1dd83ec87f7 0x23261db83ad0aed))))) (q (q (q (q (w 0x232e1db83ad0af1 0x9e624b82790831 0x4f224bc32710dd 0xdcc1f6413d89da) (w 0x68c0cd816890df 0x233e18383ee919b 0x234622d85170e7d 0x1a92469c3070b59)) (q (w 0x7643f848d58706 0x117c2a148d790ce 0x9f445c48d98706 0x3c32b48b984ee) (w 0xfc246dc7370022 0x13cc27f43038606 0x1e0c13182a091bb 0xa8c011829a91bf))) (q (q (w 0x238e131829a91c3 0x146c28b818d0945 0x2396019829c831b 0x198a473c47f1035) (w 0x65c0b448e9892a 0x23ae25e8801033e 0x23aa172c2e507dd 0xc413948eb892a)) (q (w 0x11a4129874e8063 0xb7c16d84088e9f 0x10f447542e585ca 0x23b61dc83ee91d7) (w 0xcd2477c3d70691 0xfb2478c2550116 0xab41d148f3876a 0xed430643a3874e)))) (q (q (q (w 0x23d60de8650874f 0x194a47bc3c50e99 0x23ee08888f98e8a 0x235a47ec1bd0c9d) (w 0x117c45648ff849e 0x125428a4901849e 0x240e12782928a2b 0x1462482c00b0afd)) (q (w 0xc141f749078a4a 0x242e08288f89213 0xea41da834d0cb9 0x243e18583f0921b) (w 0x9a624182690811 0x244610783bb0f6d 0x5d40dc80e706e1 0x39e156847d02c2))) (q (q (w 0x11e4008800f1209 0x39c28b85130936 0x14da073c0fb0cce 0x39e07389058752) (w 0x12ea489c9050a35 0x23a620e842111d2 0x11fc331813f1035 0x19742af84bf114a)) (q (w 0x19641da83b905ee 0x93c29b83f110d2 0x23a43a788d7110e 0x1d44328816b09ca) (w 0x39c30689130462 0x1954316866701f6 0x198433583850cca 0x8843fb851c81cf)))))) (q (q (q (q (q (w 0x199c07387ef093a 0x39e47d865f070a 0x19740b5c3b51075 0x2f405f83b98c1a) (w 0x2dc41d46558156 0x30406283b88ccb 0x109c33140c18156 0x1df432c43b98cb2)) (q (w 0x16841da83070cba 0xea407d810d0c1a 0x3ec30640c18182 0xa923bec90d0cc7) (w 0x14a4073825f0882 0xc2c18386690cb2 0xe8c08680d50b42 0x19542bf82f709ae))) (q (q (w 0xe141f880c10efa 0x193c48585eb0a6e 0x196c3a2865311ea 0x198a060c8fb0cbe) (w 0x19b429b80d58776 0x19561dd85368b43 0x194c32d80c10b41 0x197c48585eb0e8a)) (q (w 0x8dc0dc40c191f6 0x3ec1d345a1804e 0x1d1407d8652874f 0x23a648585ea8efb) (w 0x23d432784dd0181 0x23ec1f6865e8183 0xed43be860c91eb 0x197447d865f11ea)))) (q (q (q (w 0x23a2306c0c106ba 0x23ec32f860d070a 0x183606083630cb6 0x1df629a856b04ad) (w 0x1442474c0810eb1 0x4d407348f589f2 0x4140dc85eb0746 0x193c3f784d701b2)) (q (w 0x196c28981bd02be 0x30447d866706ae 0x1972073c5290ca2 0x197c07383a3874e) (w 0x197a073c3a911f6 0xfc21d1c8fb0746 0xd5c32d81051006 0x39c33483050746))) (q (q (w 0x196406088fb0cbe 0x35433640c18c1a 0xfb447d865f0182 0x17aa060c8fb0cbe) (w 0x19aa06ac38b020a 0x197c06080d509ae 0x23e432888fd11f6 0x3561da83ee8183)) (q (w 0x218a073c42f11fd 0x71432843a3849e 0xcc2060c0c10b8a 0x5c444543a7811a) (w 0x196e27388108c1b 0x130a401c24f0801 0xe441d14811863e 0x218e12783348747))))) (q (q (q (q (w 0x1b3e367842b10f9 0x14da43ec38302f5 0x127428e48f98766 0x137443e86c491f7) (w 0x21f609781b88d8b 0x1a3a47ec4950a2d 0x3ec07448ff8382 0x19406e490b820a)) (q (w 0x238e47088e2921b 0xd3a2e6c1c50b99 0x82a489c34d05da 0xf41a6420b89e2) (w 0xec1a7403d8692 0x82e1d9820a922b 0xfaa48bc05102ad 0x6f4339491985ee))) (q (q (w 0x1aa408885cc9237 0x7d443e45cd91fe 0x24760d384c291ff 0x1fa2e6c5cd0d1d) (w 0x1a3a48fc0bf012e 0x9ec20c4921837a 0x248e18884c08833 0xd22492c3a90079)) (q (w 0x1b1436549278516 0xcba2e6c6dd0b9a 0x173448d46c58706 0x135c33945cd8d1e) (w 0xa922e6c5cd1242 0x194152468f863e 0x17ce0fa85f28d97 0x164a070c22501c1)))) (q (q (q (w 0x1e12112c097013e 0x8542af46dd832a 0x7fc2f842158422 0x10340bf81408f0b) (w 0xc4c035491b8812 0x9a6212826880d7 0x21e04380930401 0x173a189c3830fe1)) (q (w 0x177c005800f0022 0x109c2198730884b 0x1cdc00588da8e63 0x1f0627887c08fe3) (w 0x138c46dc0af067d 0xb6c13a4921864a 0x24ae22f88789253 0x24b608f81191005))) (q (q (w 0x24be04b809f0af5 0xcfa498c45f10c1 0x704318433f8eea 0x18c40e1862c8eeb) (w 0x24d624a85189267 0xa4249bc1c50b85 0xc942684939858e 0xfc249dc11f023a)) (q (w 0x1d6249ec3070716 0x5140a7493f8706 0x4b40dc87ef046a 0x191c05f857b00b2) (w 0xa1c49787750c66 0x434467859e8af7 0x44431f834d0752 0x19022cfc7750c66)))))))) (q (q (q (q (q (q (q (w 0xe0c073892f89b6 0x15ec2cf83570c76 0x135c32581110c7e 0x9ec31c87750c66) (w 0x24b4497457b9266 0x24ba2cfc4dd0c76 0x18fa2cfc59f085e 0x18ec08885e90a6e)) (q (w 0xd241d484dd020a 0x15ec2cf863906ba 0xd422bdc7750c66 0x10ac49545e98156) (w 0x15ec49b463f8c82 0x137431d457b8c62 0x14a424a853c9257 0x209c07d860a925b))) (q (q (w 0x69c26d892d0c9a 0x18f426b864b0c8e 0x170c032819d0af6 0x167c31c843f038a) (w 0x70c31687750c66 0x18fc324457b8c62 0x136c26b864b0af6 0x13cc19384d08af7)) (q (w 0x93c139856f0ab6 0x47419c84dd0c76 0x11a432286350006 0x192c08c840110f2) (w 0x103420582e309ae 0x108431884e5023e 0x15ec32184db0c82 0x163424940038236)))) (q (q (q (w 0x18d40ad84f109e6 0x21e422f84690c8a 0x102c17184d70c96 0x18c4272811f081a) (w 0x190c26d86410842 0x24aa08cc11b0af6 0xc31e81191276 0x248a001c63109ca)) (q (w 0x6f431741198936 0xecc1f640038006 0x47617b83ee8237 0x2fc3b8411f8752) (w 0x9ce0fd87a082b7 0x24d2001c0030c61 0x28c11244698a42 0x56e1ae815a844b))) (q (q (w 0x9fa139c52f04e5 0x1084453427f86ca 0x15ee27588708927 0x1d3a2c6c41f0f75) (w 0x942d0459f871a 0x170e215887a8b43 0x163219fc4e9067d 0xe34449458d89ce)) (q (w 0xafe16082be8c17 0x96150802511bd 0x18b61ba8381054d 0x7a21dcc8370771) (w 0x1df2049c093011e 0xb5428341e98006 0x18be39388b285ab 0x18c618f835f07e9))))) (q (q (q (q (w 0x1e92319c4cf0661 0xbb61a7834d05da 0x18d600680070151 0xcbc281801b0f89) (w 0x25231cc0030662 0x151600185350a8a 0x18ee1dd83b50e25 0x18ec30d83b30c55)) (q (w 0x1ca421786ee8c77 0x8dc28c463d8f8e 0x138c27286968c7f 0xf1410b87bc8c83) (w 0x23cc30f4643816e 0x1bb40cc85aa8c8b 0x1bba0ccc3050616 0x11b2323c30b060e))) (q (q (w 0x133c20083fd02e2 0x2c00880128c93 0xd2a325c5b7001e 0xd2a326c03b007e) (w 0x157a3a7c033006e 0x10041ff82c708c6 0x9ec40c47758006 0x2bc1e2833e8efb)) (q (w 0xfbc16083ec867f 0x1e9600187e08f43 0x14d23ddc0031045 0xc00245358006) (w 0x1f0e00187c2800b 0x14ea100c0030401 0xc29f453b8006 0x158600185608a7f)))) (q (q (q (w 0x5722aec0030ab9 0xc44b415d8006 0x157e001855e8f8b 0x21a10ac0030429) (w 0x108434e40038006 0x64c2af40878d36 0xfbc3d087c78b02 0x1bc418385ba8fc3)) (q (w 0x200e1fb88028de3 0x44005800f0d8d 0xc6425c48238e36 0x80415344b988ea) (w 0x21c63cc85c4906f 0x130a43cc3050ad9 0xb5243dc31f08de 0x840a842d385a6))) (q (q (w 0x1f9420a402182ae 0x19343a7876c85ab 0xb742554415818a 0xcea3b6c4870a1a) (w 0xf0626f83c104ce 0x105a002c0050a91 0x15122a4c147050e 0xbe43e1454580ea)) (q (w 0x93412883f10662 0xec41d585789127 0x229e468800a912f 0xcda459c24d106d) (w 0xd8e12e80a106c6 0x97419b801f0539 0x13a41e288da91a3 0x1cdc0d3866691b7)))))) (q (q (q (q (q (w 0x24ae21b84331247 0x1a82497c3830661 0x6ac39b4933837a 0x71421241ab8b6e) (w 0x20d641a8666926f 0x15c413a414d829a 0xae449b42758af2 0x24de35082af056a)) (q (w 0x10a4210877b0ccd 0x1a123bdc16702ca 0x24cc342493b837a 0x108c21489229283) (w 0x250e0e586849247 0x143c3a483bf0f75 0x25161c283f0877f 0x8c411c845b0a31))) (q (q (w 0x1cec26b8942928f 0xc2c088871a9287 0x6943258191095e 0x120415782b9056a) (w 0x1cfc41a81a70e6e 0x177e4a185df128e 0x1c3419f81010c49 0x1c6c1b28359084a)) (q (w 0xad415784af0616 0xe9219fc4810572 0x1c6c26c83f50216 0x117c17b830b0e4e) (w 0x196c42484af0752 0x13ec24082b9055e 0x1cfc491833f09e2 0x192c0d38737128e)))) (q (q (q (w 0xabc15c82b5034a 0xcfe2ef8191106a 0xcfc3768309095d 0xad40d2864b0322) (w 0x1cdc24082af0572 0x251c39f8835034e 0xc1c0d541918472 0x66637681670332)) (q (w 0xf8a0d2c8a30dd9 0x1cfc28c851f0a56 0xad422d80f10c86 0x15a20d5c3390572) (w 0x30211cc097013e 0x3ec49b433f909a 0x1a8427781aa874b 0xe9431282310e1a))) (q (q (w 0xf8e08889368357 0x93c257c4db0e4d 0xf8c38d81990522 0x24ac499868504ca) (w 0x1cbc0d5827b0dda 0x137437f41998322 0x66649986850332 0x18920d5c0990491)) (q (w 0x53420843e381f6 0x1374342414d8836 0x116c0a644ef9266 0x5360cc81910e5e) (w 0x64605f809901b9 0x1a840a681c10d75 0x6660e38684829b 0x1aec2efc1c10d41))))) (q (q (q (q (w 0x5bc0b983fe8c97 0x18603082a29093 0x182491c03d124d 0x154c2ae406186ba) (w 0xdec27f455d824a 0xfc48a492b89e6 0x157a499c149122b 0x13c42804943890a)) (q (w 0x25261bb87ba928f 0x157a4a5c3b307d5 0x39a230c46308c2 0x122c28644638706) (w 0x5742c5448b876e 0x2b405882008a1b 0xfdc12785c2815b 0x2536059883a8163))) (q (q (w 0x119427f82c10955 0x8e011833688cb 0x1c6c49b81110c95 0x253e1c8832e8e37) (w 0x1cea4a8c42f095d 0x10f40a449538a5e 0x5aa4aac159029e 0x1bfc1d28625016e)) (q (w 0x1c6c342864b09ba 0x604205416b8d42 0x6f40b5417d82fa 0xe0c4a9416b8d42) (w 0x137439b86ff097e 0xfb41f782f70616 0x1c6c0a6845908b6 0xe9408685b6874b)))) (q (q (q (w 0xd7448643a5926e 0x25041d2864a897f 0x192e127876e874b 0xe941d4845b0a3d) (w 0xeec39f82270edf 0x59407a82278c4a 0x1c6c1d2893702ce 0x59c0b28226921b)) (q (w 0xa720b3c3a50e36 0x224c376835d04fa 0xcd401580510496 0x1b5422780810472) (w 0x1c6c0b5870d126e 0x235c2c58648844f 0xebc12787d90a72 0x3e422186250e4e))) (q (q (w 0xc1c39b85b7097a 0x12fc3768301060a 0xfc417b82dd044e 0x1b5422c844f08b6) (w 0x5ac3868937029a 0x180c1c28835074a 0x66438d890d044f 0x89c49b81050d76)) (q (w 0x666350893b0e36 0x66437f83570699 0xea40b5870d126e 0x8cc3b74199874a) (w 0x15a41dd873f114e 0x31405f862502ce 0xe941d481990186 0xad4157816b0e1a))))))) (q (q (q (q (q (q (w 0x59e38d89370572 0x254404d84bf0dd9 0x252a0b5c167126e 0x14a439d873f0706) (w 0x12f425d82f70a5e 0x116422d84350e6e 0x1c6c0b3841d029a 0x1aec08289368333)) (q (w 0x209c1f142278bbe 0x14a4350873b0e7e 0x10ac39b84bb0a5e 0x53422c845b095e) (w 0x24dc3868167083a 0x1a1211cc5df0d76 0x1c6c19286030f9e 0x89e38682270472))) (q (q (w 0xc8c21984bd0e6d 0x8e602f80650dda 0x10a421b81a50e5d 0x6960b3841d08b6) (w 0x694333816b1281 0x1dec31a814882d7 0x12fc0ab81590e5e 0x59422d80651146)) (q (w 0x199c0b3841d029a 0x250215cc937034a 0x5ac15c86ed12a2 0x5ae1958167044e) (w 0x199c3a281990d75 0xbdc06a86248333 0x1cdc2b484bd017a 0x564215803b025a)))) (q (q (q (w 0x116422d84af02ae 0x59c20e8937029a 0x250438d819902d6 0xabc22d81990472) (w 0x24dc0a68459056a 0x59c20e871b07d2 0x1c9c21786ec8077 0x5640a481311146)) (q (w 0x199c2b480590042 0x1c340d280c5017e 0x59422d816b0076 0x59c20e8937029a) (w 0x8427786fe8043 0xee1be855a8043 0xd0205ec02f0a89 0x4c6056820104e2))) (q (q (w 0x53612982c9065d 0x5962ba85850729 0x22f20b3c9290675 0xdd42bc416b86f6) (w 0xcec3d083ed05b6 0x66619284e307de 0x1e120d2c46b0a01 0x17cc0dc422783ee)) (q (w 0x100404080890242 0x8fc12286a90666 0x9160e880c08473 0xabe07b810b0c39) (w 0xfba15ac4d70d49 0x7840d242b985b6 0x10ec18f829a834b 0x10921cac3650593))))) (q (q (q (q (w 0x99c41b43a58796 0x405d43af84a2 0x1734316856d0a9a 0x178a000c375058a) (w 0x10962e383e389ae 0x113e08284d70c0d 0x109222cc1050bdd 0x113e429868d089e)) (q (w 0xe1412284590b91 0x1d140e186990d1a 0x20da22dc759109a 0xe3e047837d071e) (w 0x12be16d82e30955 0x13be42681c30d31 0x84a280c24d054d 0xb8c0b2421389f2))) (q (q (w 0x5963ca84c509ee 0x1442108c21111e9 0x15e227cc4f903a6 0x1a021bdc38d06f6) (w 0x19f434387df072a 0x213434c43958496 0x1406280832e8ad3 0x15b633e84d70e3d)) (q (w 0x2f22bac89f0d05 0x20ec197833b0036 0x2f62e6832509c6 0xe1422745858a6e) (w 0x116c27782450b0a 0x113e0e187450392 0x116c22783830b09 0x113e12284ef0392)))) (q (q (q (w 0x9b6126826d075d 0x16fa22dc0fd0bcd 0x16162eb84ef8216 0x19ba0d9c1b30a09) (w 0x14b4343458b856a 0x2141c7452d8cfa 0x172407d8610871f 0x9142b483b5039a)) (q (w 0x5c14b4245889e 0x113e0108750802f 0x86a0b4c02102d1 0x8429e421b8042) (w 0x7c601081f08a7b 0x1fba0f7c02103dd 0x8442745698042 0x2e010800a8b6f))) (q (q (w 0x42007c021001d 0x8428940118042 0x177e01088ea8a27 0x14522f9c0211199) (w 0x8445c45158042 0x189601086dc8c07 0xb5231ac0211259 0x843f242d58042)) (q (w 0x5e16080168043 0x9160a581c30489 0x1692324c8850e71 0x1d40024667821a) (w 0x4042e046858b9a 0x17ea350c7650bae 0x19d235dc1050222 0x3ec30746d58016)))))) (q (q (q (q (q (w 0x1bb640f85048dbb 0x1c3622f86ff90c2 0x14120aec15d0ac5 0xe3c19945638722) (w 0x2c00886908e37 0x1cbe00885968e4f 0x2c008800f0d85 0x1cde12280c08d87)) (q (w 0x20c1298131054d 0x23c4198832f02f6 0x22fa098c4e3064a 0x1ce634e86a3087a) (w 0x1bac2da80630539 0x1cee21f829a8b6b 0xbdc18585b50d26 0x4922dac73907e2))) (q (q (w 0x117c441850502de 0xd0413285b482df 0x92c12982a7015a 0x23c43ec832f0262) (w 0xec427183250472 0xda439b85c90756 0x1a9c195833907d2 0x8e624e85688263)) (q (w 0x1784294851d10e2 0x94c2bc855302de 0x170411186c504aa 0x6c42e585e50bc6) (w 0xeac09885cd038a 0xea412283250762 0x17bc157868c8263 0x172419283310112)))) (q (q (q (w 0x1a842e542238262 0x14ac294871c86d3 0x88c0e283688b6b 0x9c429d41318262) (w 0x15e41a0808f010a 0x138c192860b0662 0x176a111c5cd016e 0x42c2df822311fa)) (q (w 0x88e29585c90bc6 0x117c3ac80810dfd 0x178c2eb82230bc2 0x21b42f742238b96) (w 0x88c19286990216 0xea411181c50d1a 0x4c41de83c3076a 0x17940e286a68263))) (q (q (w 0x1722098c1310447 0x1bfe2e38271837a 0x1d6439cc08d0cdd 0x4c609886ff038a) (w 0x189a331c2450cc5 0x239c310473f81f6 0x67431a813b0a7a 0x185c03284470f7e)) (q (w 0x1cfc29481a701f6 0x1cfe1fc84e308c6 0x1cfc3a8c0fb0c51 0x154c0b787508e7f) (w 0xcbc12a8253112e 0x6c42e683250e7e 0x1d9409882450cc6 0x2443c046638262))))) (q (q (q (q (w 0x1d4607d873f8c1e 0x117c44181b302dd 0x6ce0de86a482df 0x1d6433187510261) (w 0x99405c83408cc7 0xbdc042829f0a76 0xc9407a83f10be2 0x91432980650b9a)) (q (w 0x111c309868d09c6 0x1a3205cc2450ca6 0x1dbe338853b837a 0x154c0b780b90d79) (w 0x95412987d1112e 0xc94362893f0496 0x91409885cd07f2 0x3f435940b98d7e))) (q (q (w 0x198c05c816f8c26 0x1f6437940b98262 0x18ac07d86c084ab 0x197a05cc1310172) (w 0x5222a9c2450222 0x1efc29e8635093a 0x194223802b033a 0x1f6415386e70402)) (q (w 0x69c2e683f90c16 0x8e611c823a8c6b 0x1c7404780850c69 0x154c19281110d76) (w 0x154e040870d0b6a 0x154c31ac1110e3d 0x203435d45538eb2 0x154c31a83b50f52)))) (q (q (q (w 0x2e41da83c3077a 0x44439043bd8262 0x2e41da8131077a 0x194223868e877b) (w 0x1ab43bb824b0787 0x154e35987d9065e 0x1b2406e82650ec5 0x1af231ac36500ca)) (q (w 0x194c192870d0aa6 0x154e47482450d7e 0x1d6404887b10be1 0xed41de85530ce2) (w 0x21e205cc1310172 0x4c611f83f110ca 0x17f21dec4db0bb1 0x176430f808901ee))) (q (q (w 0xc9419883b509b6 0x4042f345538172 0x17ea157c2af0bf6 0x175c044871511fe) (w 0x136c2fe46538102 0x194c08583bd0112 0x1d642a980b90e6e 0x23407b860e877b)) (q (w 0x154e1da86ff0fb6 0x175c2e3809109dd 0x1b52277c3bd0aa6 0x1ce22a9c011001e) (w 0x1d641de84ef038a 0xed426d861e877b 0x44426d871489df 0x194c07d84ee8ca7))))))))) (q (q (q (q (q (q (q (q (w 0x3ec1da873e89df 0x1ea404886ba8ca7 0x1b4402881488cc7 0x4ac239815902a2) (w 0x14a433f8443089e 0x198a362c221034e 0x2e41de84ef0ca6 0x13be0de8690877b)) (q (w 0x194e34581bd0d4d 0x1dba1dec3bd0eb1 0x2e41de86b509b6 0x17bc07b86108173) (w 0x13ec2128089038a 0xef40468270877b 0xef605c83b50eb2 0x10940e284d70e71))) (q (q (w 0x2442c246d189f6 0xef419886d1011a 0x1d42046c0b9064a 0xed405c808d09ae) (w 0x135c33143bd8eb2 0x23419283bd0662 0x3ec3c0408d8172 0x16160e2868c877b)) (q (w 0x135c3b746638b96 0x23604680b90da3 0x70405cc1cf0b91 0x141422e85de8dab) (w 0x25424981e30d3a 0x9941a080750d0a 0x1f8c0328447053e 0xc9430886a50d36)))) (q (q (q (w 0x33400d824b09c6 0x6c406084db0382 0x1b5404640958a8e 0x1a8c38681308683) (w 0x9141f882f7012a 0xc94197801b0102 0x225c0e086a50eb2 0xeac1d883b50752)) (q (w 0x2561a0808d02f6 0x704098c4db0d35 0x234197809504a6 0x25604686cd064a) (w 0x2540bdc1c10d4d 0x18d43514095811a 0x4c41fc870d0fc6 0x20412286510d32))) (q (q (w 0xc94271832f0eb2 0x25404681318382 0xeae0e086a4812b 0x2560468341012a) (w 0xd06005800f0e5d 0x25604680950d99 0xec60e781c70b8d 0x124e1b280650d91)) (q (w 0x151e221846f0809 0xf0a04ac4d70129 0x116c2fd43c386ca 0x1b34046445b8f66) (w 0x7c4283408d812a 0x7c62238810812b 0x1a942efc1c50bc5 0x19460e285ca8c6b))))) (q (q (q (q (w 0x18d2342c6d50cc5 0x1cbe046838309ae 0x181a39cc1c10d7d 0x17c239fc62901ea) (w 0x1cfa3a8c61301ea 0xe0c1da872f09ae 0x1a32397c08d070a 0x1cfe34c86d50216)) (q (w 0x42c3b1c6d50b95 0x1cfe39f81c50bae 0x1cfc2f781c50b7d 0x1cfc1c886348e7f) (w 0x1b543464635811a 0x1cbc26b86348e7f 0x1dde07e86108c6b 0x7043d8477b8d32))) (q (q (w 0x1e160e086b28f03 0x1e0634c87810bf5 0x2343c083910ad9 0x17ba2b6c6350e5e) (w 0x7042f8472f820e 0x1cbc1c88111020e 0x15b431a808d0722 0x1afa3cac2b50f03)) (q (w 0x1e540e0811109ae 0x15b631a856d0f02 0x18d6032836501b9 0x15b43c0c1c50b8d) (w 0x1b740e086708f2b 0x15b433e8795076a 0xfa40e087a88dbb 0x19bc2b686dd0f2a)))) (q (q (q (w 0x71c3d8456d8ada 0x1e560de86988dbb 0x6f43edc1cb0b91 0x1a323f7c56d0fcb) (w 0x6f41de880d838e 0x2341da83850fde 0x15b40de86990ada 0x1fbe0808610811b)) (q (w 0x1a3240fc7db0ad9 0x207c04688358222 0x15b40de856d038e 0x19bc1c182b4811b) (w 0x15b63ed808d07da 0x25340de88bb0849 0x145a2b6c08d0ada 0x1164346481f85de))) (q (q (w 0xef241bc3ed070a 0xfb41c2883b016e 0x213e046856d106e 0x19c2436c08d07d9) (w 0x1afc26b8871837a 0x21b404688370706 0x162a2b6c84f0ada 0x15b41f683830382)) (q (w 0x15b62b681c7011a 0x20ea0c4c1890b91 0x2bc3f74837811a 0x20dc34c85c90d1a) (w 0x19941b448378ada 0x15b40468837129a 0x213e41a8698906f 0x213c41d80b70ed5)))))) (q (q (q (q (q (w 0x1dae046856d106e 0x70434c48378daa 0x9bc0988394909f 0x7a415383f908be) (w 0x140c16384f3075e 0x23c0f182010a0a 0xcc41978075017a 0xbc13280cd0b9a)) (q (w 0x20ec19284e30676 0x1ecc3328698817b 0xe4439741318bf6 0x7a626d85b283c7) (w 0x7040f1426f80be 0x2f605e83910262 0x183a098c4d710a9 0x13020f1c0b701fa))) (q (q (w 0x4c2163c31f088e 0x2f4427883b01fa 0x2342b6876b106e 0x99c136871a817b) (w 0x19ba098c37d064a 0x19f441d81e3017a 0x15b40468837017a 0x2f60078726811b)) (q (w 0x23604681c70ed5 0x1e8405682db054d 0xecc04583ef10e6 0xecc45d40ad8482) (w 0x20ec05685c707c6 0xc9404687c90766 0x2b449f82b4815b 0x3dc2e041e38cde)))) (q (q (q (w 0x253433285cb0b7e 0x2b4198838503c6 0x2b604683250766 0x171c0f1c1c50cdd) (w 0x9b63f7869884cf 0xf14153c6a1038a 0xad6331808d015a 0x1a841bec0b71079)) (q (w 0x2b41534395929a 0xa9c49085c8854f 0x2b40468395056a 0x253434640ad856a) (w 0x2b615a80ad0b96 0x8061c782010a01 0xf141d987650159 0x21410042a7811a))) (q (q (w 0xa9c0b74085811e 0x2341e283b3015a 0xef433285ee82df 0x80608283ed070a) (w 0x1d94153c37d0d31 0x2b404681110402 0x1440a7420182de 0x2dc3a841438286)) (q (w 0x1acc1f6883b070a 0x3f43328612856b 0x5bc056868d056a 0x94445940ad8402) (w 0x80636a80ac82df 0x2341e283b30ef5 0x552100c20104a3 0x50215ac1470872))))) (q (q (q (q (w 0x13242078757041a 0x1a74135891b0902 0x1442a386a3056a 0x1a94348812f0056) (w 0x25c122828d0fc6 0x204199824b013e 0x802135c4e3064a 0x18e2100c0ad0382)) (q (w 0x2ec106854b06f6 0x227440484f1105e 0xc9419d802f0482 0xad6046883b09c6) (w 0x904002808f08b5 0x20ec03a833b005e 0x80406684e3064a 0x151400b8164800b))) (q (q (w 0x13dc0b78085065e 0x9040028843041e 0x1d415a833b005e 0x138c19283c11076) (w 0x2b410080cd011a 0x210c3c6826e800b 0x641f780bb060e 0x1514196854d01ba)) (q (w 0x23e41f6862d06ce 0xcac03a800507d2 0xbc12080ab0672 0x334100883b0676) (w 0xc941e0828d0e6e 0x1604684e3015a 0x83c05a813102c9 0x90434c87771012)))) (q (q (q (w 0xb1414783ef005e 0xcec00287590666 0x80441d84e3064a 0x155a002c08d015a) (w 0x202c13585ef0076 0x1d64162809b0782 0x23419280810666 0x138c192833b0482)) (q (w 0xee47c85ee802f 0x2b410080170009 0x18d434940058e6e 0x2ac39b80178d32) (w 0x216100883b000a 0x8b40ec887d0d35 0x3cc2008071011f 0x83c06f830d0992))) (q (q (w 0x153c2c189111086 0x18b42ad82750176 0xfbc0cc82db0a96 0xdd42a2832d0032) (w 0x21447c83ed0702 0xbc120889d00ea 0x20ec27183250676 0x33404680ad0402)) (q (w 0x5a038c0050e6e 0x212411640178156 0x12343dd87e100eb 0x206a042c3f7098a) (w 0x2ae106850b0282 0x134405587b70109 0x2ec000807707ee 0x23a000c375058a))))))) (q (q (q (q (q (q (w 0x1314042848d0fc2 0x9d40008911041e 0x66416d854b0ab2 0xb1400b837507de) (w 0x91403887590666 0xcec0178241113a 0x80441d84e3064a 0x1cdc066808d015a)) (q (w 0x124c2dc4001800a 0x1a64132810f0b56 0x1eec0ef822d0326 0x59417182750f6e) (w 0x210c10784f7098a 0x90444e877b1012 0x138c192833b005e 0xec162808d1076))) (q (q (w 0x20404d87590666 0x80439b80050002 0x604680ad064a 0x70400080b90159) (w 0x2b40e0866f015a 0x12b2002c1c70003 0x9443ed40178912 0x1b742fd403b8002)) (q (w 0x1ab41e186bc80e3 0x21626985d880ef 0x23635681050be9 0x1162047c0051069) (w 0x23c3468699070a 0x1600087db000a 0x1d641f6809100e1 0x2442f781070002)))) (q (q (q (w 0xe9c2e4803b0eb2 0x161928001000a 0x201dc2c10521 0x1a7c000c005037a) (w 0x42c38c40058382 0x13fc1c883830c02 0x1ae42ba845708a2 0x1a7a002c001000a)) (q (w 0x115c27184d1035e 0x40028455064a 0x6040b9815c8003 0x1c624c8412800b) (w 0x1d32047c0e102d1 0x562055c0b7076a 0x1472056c447032e 0x2d629481a70472))) (q (q (w 0xf9a05cc1ff1059 0x1fb43fe40bb855a 0x26c0f781b881bf 0x5e0bc801681c3) (w 0x3ce242813f0815 0x19c2098c4c90ee9 0x14f209fc5ed03f6 0xe7c2a94141893a)) (q (w 0x60c0a4415d8732 0x5ce0ac815502cb 0x130a0b3c16707d5 0x8fc0b741798632) (w 0x60e131829e82df 0x4c20c9c477089d 0x13142888489090e 0x64c25d41318426))))) (q (q (q (q (w 0x64e28a849508d2 0x17220ccc0650339 0x3dc0d7c5c106fa 0x175c08081ae83bf) (w 0x6be0ef85bf100a 0x77e2f0842b0109 0x176c0d785e50326 0x15ca0d7c001083a)) (q (w 0xc9419881670006 0xae413a400389c6 0xbc001838106ea 0xc941d987c91076) (w 0x197c21887148007 0x59e15386a0805f 0x59a0ffc7cf0bdd 0xe2e681110006))) (q (q (w 0x59e192810503fd 0x7fe30b837d0d25 0x55a001c003035d 0x1f3c38b42018c4a) (w 0x1a72106c1110bfe 0x1284483422d86fa 0x1c8405586a68473 0x64c07d81110c56)) (q (w 0x1f3c30240ab89c6 0x1f3c2fe423f864a 0x8fe192823f0856 0x90638e842b0e29) (w 0x8fe0828111047e 0x8fa122c1110e39 0x2ae20e80ab09a6 0xc05581050419)))) (q (q (q (w 0xe0008325035e 0x2ae33f84310c9d 0x1ea40d7c38511e5 0x3ec082860f0bda) (w 0xe00184d70b8e 0x183c08281af0bd9 0x134c36c420d81f6 0x9462698660847f)) (q (w 0x41438a88f90bf9 0x98e26985d90222 0x1b7a135c4d30c79 0x9ac20e819309a6) (w 0xbac191426384c6 0x12ec088810d059a 0x69c237878f0986 0x98c39885db0e46))) (q (q (w 0x10dc2178251083a 0x245c1444263851a 0xb5423782e70bb2 0x16dc24c84c10976) (w 0x7b40fc8021034e 0x1a1c3e7824484d7 0xce413585e10c0a 0x9ae0fb81fb064a)) (q (w 0x12ec24e822d0e65 0x3ec2db846f0c42 0x1cc42ed8723034e 0x10bc128826304d6) (w 0xc14684370866 0x77a001c001083a 0x77e00080030a5e 0x14c40de81670d31)))))) (q (q (q (q (q (w 0x3ec479860e82cf 0x59c106867c845b 0x18ec33241678a62 0x802106c3390c56) (w 0x135c0b340218042 0x1a72001c00303be 0x134c3924167837a 0x1a7c2bd871883bf)) (q (w 0x114c0c9873d0222 0x77a131c0fb0c46 0x177413187350856 0xc000841d0e5a) (w 0x1cf41d9889a83bf 0x77c29885250e32 0x82001c00309c6 0x614251402180ca))) (q (q (w 0x98e269861e83bf 0x134c2fe85370e29 0x4140888263078a 0x1f3c38e426381f6) (w 0x1b140de869a84d7 0x8ec269872b09ae 0x210441d426f834e 0x9163138245076a)) (q (w 0x94407d826304de 0x134c3944085810a 0x108c21080850a5e 0x21600180010852) (w 0x11bc40888050bad 0x17842ec85bf0c4a 0x420e85d10b8a 0x8040c584ba84a3)))) (q (q (q (w 0x1942db846f04c7 0x181404685fd0c4a 0x2360fd81ed0bd6 0x1964330887b0cbd) (w 0x12ec237871484df 0x194100818b058e 0x9bc07d81ff0403 0x420e85f3100a)) (q (w 0x189c1be874683ff 0x7b42db81ff01f6 0x101c128808d0002 0x107404281fb03da) (w 0x421084230852 0x18943ce41ff8006 0x17842f285d90b6e 0x19b2128c1ed0b8a))) (q (q (w 0x1b9a137c6610f3a 0x9bc40282010222 0x1084214841d0be6 0x3ec12242018002) (w 0x108c0f685b70402 0x7fc128808d0002 0x108c214841d010a 0x23600180010842)) (q (w 0x1942db862504c5 0x171c32786870ec2 0x7b427d808d0cee 0x10a420e808503ee) (w 0xc00084210846 0x18141358686811b 0x108c046852f0a62 0x2140fd81f70002))))) (q (q (q (q (w 0x2042c003064a 0xe0018085084e 0x16dc0fc844f0471 0x2360e581e2810b) (w 0x44005800f0b1d 0x2cc057826c83c7 0xe0468002815f 0x7b639484230e45)) (q (w 0xa0fdc1c50d35 0x1a34438800389ae 0xfba001c4d70006 0x120c4a141ff85fe) (w 0x8e61ac877c8403 0x1052122c3d706a1 0xd5c0c8425186ba 0x98e26f87728323))) (q (q (w 0x122a121c2430f85 0x7bc047426b89ce 0x3ce27680f2811f 0x820c9c5290325) (w 0x13a43214021887e 0x9b6228846083df 0x1e92100c4530401 0x10ac386426f9136)) (q (w 0xa26127833284eb 0xa3e18b830f0015 0xa148c0910bdd 0x108439940038d9a) (w 0x1084340429f8e56 0x135c00142a78cfe 0x176421085da8007 0xae60e08086856b)))) (q (q (q (w 0xb0621784210dd5 0xb0437484270e45 0x7b642d81ec8583 0xb362f080650ddd) (w 0xb5637784230dd5 0xa4a137c8ab04dd 0xaa405d429384ca 0xb8e27487bc8177)) (q (w 0x1bfa059c0b30ff5 0xbcc020408d811a 0x1ea2142c2850836 0x71c29d42f38d9a) (w 0xc362b0849085ff 0x19a2191c1bd0d29 0x584114432d8386 0xf2c47e422982be))) (q (q (w 0xcee42786b28667 0x197a1b3c3110545 0x10921bac6990386 0x1cc416a427184e2) (w 0xdee0e180c085ab 0xc06180838907e1 0x12f209fc227027d 0x111c0ac422788fe)) (q (w 0xe06297891c86fb 0x168a1c4c1050bd9 0x10bc35a438f821a 0xe660e28746872b) (w 0xe7e2ed84230bc1 0xe9e35b84210d69 0xebe35a842f0d59 0x17421e0c1c5073d)))))))) (q (q (q (q (q (q (q (w 0x1ad21e1c5db084e 0x1bfa1f1c6bd0856 0xc6400543e78ece 0x144363440f8622) (w 0x4c63da81308827 0x1056216824f11b1 0x11461e783590691 0x17ca22ac8e1048d)) (q (w 0xa2a22bc23b03ae 0x70434b445b807a 0x1a52234c6b108c3 0x1216357846f8382) (w 0x1612245c4d50d5d 0xc33d448d839e 0x9dc1a444918cf2 0xb22251c3cd06b2))) (q (q (w 0x1fc436182470c06 0xd6400780110016 0x1a440de8674895b 0x173c0e286908977) (w 0x127c1408410897b 0x13461248348893f 0xe0c276c4dd0b25 0x1a5c001869489e7)) (q (w 0x142e00086b08a03 0x164209448b8916 0xc26a86f68827 0x69c26d84488a3b) (w 0x154a224c14f02aa 0x1152298c3dd07ae 0x56c1ae829b122a 0x1354248415b84f6)))) (q (q (q (w 0x12460e0869088ab 0xf1a01dc2c50075 0xb842af42c58b0e 0xf1e0fe833085c3) (w 0xc620580310811 0x1faa2a2c37711b9 0x2241e345478706 0x153622e87cc8a97)) (q (w 0x153e1c881fd1025 0xa722abc3a90e95 0xc0a08fc349023e 0xeec411430390d2) (w 0xd44268875f06b6 0xaac1588249056e 0x3ec30a45598672 0x124443b8691042e))) (q (q (w 0x158615582b70562 0x20e041808b0a7d 0x1292045c5610979 0x104620b84110316) (w 0x105e1c184f10ff9 0x92441783a90691 0x18ba252c5970116 0x1586215853f89b6)) (q (w 0x243c30a80ff0025 0x21dc41184f30776 0xac4155882f0922 0x3fe0458597056e) (w 0xac415b87fd0a7d 0x3c406544918556 0x12441b6838d058a 0x3fc1f483530b26))))) (q (q (q (q (w 0x143c243855906a2 0x13c4252882f0752 0x92411e857d0b2e 0x135c26f808b0672) (w 0x13cc2cb408b8976 0x163c18284d707d6 0xea4124834f06ba 0xf3c41184ef0cea)) (q (w 0xac4155808b0c6e 0xea448440cb856e 0x22c31b83cf1046 0x3c615b82b10556) (w 0x3c40f18065023d 0xd1434881c30afe 0x208c12482470196 0xac40458637079e))) (q (q (w 0x165a045c2ab056e 0x6f433a84d710fe 0x163c2c98691060a 0xd6c1ae83571046) (w 0xac4124808b0692 0x22e25e82ab056e 0x1aac2b0800109d9 0xaac15882b70116)) (q (w 0x157a045c4ef0cea 0xdfc0ed81e7002e 0xf3401e40178726 0x3c61e4803c8197) (w 0x80a07fc52711f9 0x47e0ea815f0442 0x756174831d0749 0x20a20f1c4cb0fb1)))) (q (q (q (w 0x13c43e6876d002e 0xe44073401788be 0x6d626681b48407 0x182211ec64b065d) (w 0x22c42de42b18716 0xbbc178834a856f 0xa061408816858b 0xba60f384670a09)) (q (w 0xbc638284dd0ca5 0xb2218ec38b11e5 0x149c44a42c984f6 0x5e623c8178868b) (w 0x2a1b6c0bf069d 0x19d21bfc60304ee 0x183a1c9c0c5017e 0x13dc32d43a58186))) (q (q (w 0x15bc2b8855b1196 0x32406384d088cf 0x214432740c9869a 0x9ec2c6868088f3) (w 0x77c11d449184ca 0x78c27f41df8a32 0x119e233803083c7 0x1132252c38311e5)) (q (w 0x154a226c4c3092a 0xa04164823904b2 0x12ec26c82a68977 0x136442e44bb86a6) (w 0xdcc3ee44bb8976 0x23140328266899b 0x13b61b1839289a3 0x23041d4811d09a1)))))) (q (q (q (q (q (w 0x217436c82a70156 0xd5c133411d89b2 0x136436c411d823a 0x47608e867d0976) (w 0x168a22dc45b11dd 0x1b3433844bb927a 0x13ce1ab834889a3 0x19c2266c4cd0cf9)) (q (w 0xfcc266453f820a 0x133629488fc87e7 0x19ba173c2e70685 0xe941a5434389ca) (w 0x1a1a1d2c3a90776 0x13b41a745598f6e 0x15622adc35507e6 0x1942ad82a3088e))) (q (q (w 0x135434445598d02 0x11b4247850c8ab7 0x94c3c8446d9116 0x1e4434442538d12) (w 0x1cec1ae8780891f 0xbdc24787df0922 0x48c0b6864f0962 0xff412582530abe)) (q (w 0x122424386d304da 0x1a0c33984a70262 0x13dc26484c50422 0x1a2422a82170a22) (w 0x48e1fc84eb0e96 0x11e4098c4470d95 0xd741f7868705ee 0x1a2422a81c50b8e)))) (q (q (q (w 0x69c338416d8e96 0x214c32782c70382 0x1f7c0b6867d0a5a 0x1a2410b84c508fe) (w 0x48c34383f90e96 0x1d2c2ad416d8496 0x94c0b6867884a7 0x10040b8846c82db)) (q (w 0x1a0c339816d07fa 0x13dc26484c50422 0x13ac3a582170a22 0x5343c941238246) (w 0x132434487530246 0x13ac3a582170a22 0x183c07185ec8247 0xea41dd838506e2))) (q (q (w 0x23f2071c3ef07e2 0x148424a84b90a62 0x53622a823f083a 0xbdc1f980e3081d) (w 0x19415188df0cfa 0x8fc20e835d0926 0x9ec055811d0cf2 0xa9c0a6868b08aa)) (q (w 0x154a055c4d304ce 0x168a071c3d907be 0x44413341098212 0xd241328408829b) (w 0x1b3429f416d899e 0x1b340a686708423 0x38c162806a847f 0x1f5c30785a30186))))) (q (q (q (q (w 0x134c33f80ab0246 0x154c43a868b074a 0x115411f867d06fe 0x1ae33781c50b8e) (w 0x1a2a071c3890ce1 0x1a2a129c8ef074a 0x9ec248826d831a 0x19fc22a83a904a6)) (q (w 0x8fc33e84a709a6 0x14dc07142538566 0x1ac3c986cd04a6 0x1ae133823f0cfa) (w 0x7e423d886f0a0d 0x14640c6844f0752 0x124410f868b08fe 0x99413d868109c2))) (q (q (w 0x129c269867f0156 0x115415486cd0ce2 0x9b2071c23f0cfa 0x168a0fcc3a90776) (w 0xa7422580630fae 0xb4c28382cf0536 0x14dc2f6813f0742 0xaa436684a703f2)) (q (w 0x135433c84d301c6 0x7e611f867d00d6 0xdcc1c2813f0a0d 0xedc25783eb08ba) (w 0x1634369846705fa 0x7e430783e10d16 0x1a0c339868107ee 0x19c4253828d0672)))) (q (q (q (w 0x19fc05582bd0d9a 0x1ac26a867909a6 0x7e611f867d08aa 0x1dc4129c0c304cd) (w 0x422136c45503f2 0x241c23f84ab0616 0x141c22e847b089e 0x14dc04285ed0742)) (q (w 0xd241d4826d07ca 0x1b3433880ab03f2 0x135433c82ad0552 0x38c11f867d08aa) (w 0x19ba035c34300d6 0x19fc05580858246 0x1a2c1dd80e389a6 0x1b34338806b0a4a))) (q (q (w 0x19c2035c23f0cfa 0x1ac30786cd01f6 0xd74133406b84ce 0x1ae22a806b0213) (w 0xfd2091c27309a1 0x14b418f835902ba 0x1ac34384550cfa 0x19c407d826682bb)) (q (w 0x14dc3c841f98d9a 0x7e4071860e84db 0x48c2f642a78752 0x135433e86790a6e) (w 0xa9c34583cf0a62 0x1ac34384550752 0x1eec3e380748247 0x84c3d083ef0342))))))) (q (q (q (q (q (q (w 0x224434583bb041e 0xb94206847f02fe 0xa343418673043e 0x99403586870156) (w 0x9ec34083f709c2 0x48c0ae84d30cfe 0x7e4307845504ee 0x1a2c1dd808480eb)) (q (w 0xe6c28384770a26 0x3b409f827306fe 0x183c269867f0156 0x9dc091815d03f2) (w 0x1d4338852f08aa 0x9b203ac06b0d0e 0x11fc448868b0776 0x134c33f80ab043e))) (q (q (w 0x1384132806b0d0e 0x48c0ae827b0d02 0x7e4307845504ee 0xe0203ac0750bda) (w 0xec2091c64f088e 0x534338833f0926 0x19f4035868700ea 0x536223833e827f)) (q (w 0x115403a81090691 0x1a1c42981228213 0x2542f6412380d6 0x6141f6853706e6) (w 0xc6429084c30972 0x19e4035868708ea 0x1d1204ac13f09aa 0x48c3388095088e)))) (q (q (q (w 0xea4298831908ea 0x1a1c22a868b0212 0xd741d2409580d6 0x38e07180948247) (w 0x38c307825308a9 0x38e03a8455069e 0x154c3e580850c1d 0x19e429b85ed04e6)) (q (w 0x19fc22a80e306aa 0x1ac34386cd0ce2 0x25426980ab027e 0x2140918266810b) (w 0x115403a813f012a 0x111c2ac88e2810b 0xaa403a88530c9e 0xea403586870622))) (q (q (w 0x7142e3835d042e 0xf7434584d30cde 0x21408483df0c1e 0x56c13c407588aa) (w 0x7142e380750876 0xa3422a83390cde 0x1ac34380850622 0xedc17c83ea80d7)) (q (w 0x13fc002826280eb 0x13c4417875d03a6 0x21611587a8800b 0x19e204ac7f704a1) (w 0xea41c2864d06ae 0x19dc18388cf07e2 0x24f433b40ab80d6 0x1a241c5809501c7))))) (q (q (q (q (w 0xe408685a30156 0xc743444039810a 0x21401c867b08aa 0xe61c480fb0c1e) (w 0x1a22042c4390a91 0x1a1a04ac455127a 0xe2c3df83f10616 0x115404a86890cee)) (q (w 0x156a055c339012b 0x2a41a7827d01c6 0x1c00680c501ba 0x1ea41c480ed00a2) (w 0x25408685a30456 0x1ea41c4803900a2 0x25608685a30456 0x19e433b83850fd1))) (q (q (w 0x2ac33d835706ba 0x1ea408685a3012a 0x8ac02880390712 0x256143834e8073) (w 0x223c03f836f06fd 0xcdc12c84ed06da 0x3141a7407f86aa 0xd5413e82670153)) (q (w 0x34c01140ab8cee 0x19da011c3570726 0x16c1b985a30fd2 0x8e1c9802300ae) (w 0xd5c1b987f70699 0x26403f80e38046 0x19dc055805b0cea 0x92c149834e80ff)))) (q (q (q (w 0x19d404c80e3066e 0x1fc08e804306ae 0x168c1d488ce8157 0x1fc1ab804f0e9e) (w 0x168c183879e809f 0x1fc02780ab00ae 0xbca027c2f306ae 0x1ea2011c04f0046)) (q (w 0x17b4338810d0976 0x13e2ad86cd0422 0x13d402bc8490ab9 0x21843fe850501e6) (w 0x193c098868708be 0x9ec34083f7027a 0xfcc33f829d04ca 0x136412e868906e6))) (q (q (w 0x13c33b806b09da 0xe4c00a866f023a 0x5601183570d06 0x19c405080390ce9) (w 0x1b340c880dd0c9e 0x54011835710a6 0x8e3f485a2802b 0x862027c0e510d5)) (q (w 0x60427c855f03c2 0x159c27885110ee6 0x17a4067407f8aee 0x17d404d85d08157) (w 0x150414440e38cee 0x195a072c24f08be 0xe442a5408b8116 0x4260ee88ac81db)))))) (q (q (q (q (q (w 0x186208ec3190549 0xca4144412383de 0x15442aa85350106 0x24e2023c0470092) (w 0xee01d87cd0586 0x240a024c3590591 0x114c1864083885e 0x4f6127823c8263)) (q (w 0x5a09fc4c702d9 0x226c03f40178856 0x184440486a680ff 0x1a941e983d50382) (w 0x20920adc1c10006 0x1e0a0aec66f09b6 0x1a9c1e580bd108a 0xbd42f783910eba))) (q (q (w 0x1941b286a5020e 0xc9400184e302ba 0x704000833f083a 0x1b540ad83a9038e) (w 0x1b6c07f8086817b 0x17bc42586a709b6 0x704352866f020e 0x400180bd038e)) (q (w 0x1884210861e817b 0x2f605e86d482b7 0x17441c8854d03e1 0x14cc0d3842f0b7e) (w 0x43d185d90216 0x172c26d80030bc6 0x23da0aec0bd067e 0x138c08086110166)))) (q (q (q (w 0x574246815d038a 0x2be05780ce82bb 0x3fe07f81d50689 0x3fc0b6c4db0f45) (w 0xd40408149015e 0x6740dc81510086 0x8841178231024e 0x198c1f48223089e)) (q (w 0x420e80bd02ba 0x2d40b64035867e 0x2dc000883b0752 0xd41f483690b92) (w 0x5743318223067e 0xc7c1a24035817a 0x209436d8087034e 0x88c01a81c509b6))) (q (q (w 0x107405e815d0cc6 0xd6046833f0002 0x17c2057c0bd0edd 0x1dc1258107129e) (w 0xf8c35a84a7085e 0x435f80af09b6 0x2f419f83250006 0x109c34e4077806a)) (q (w 0x2de0de80af8d26 0xd601a811100ed 0xcca03bc1c50d49 0x14541a240bd8a4e) (w 0x576005808a81ff 0x1ac20b1c15f02c5 0x4c20b6c6af006a 0x1eec0c084a905be))))) (q (q (q (q (w 0x4c6417826307d6 0x16ba0bfc4db0c79 0x1c1c37285f9127a 0x39c49e81e8830b) (w 0x21448a84488343 0x1b1c0738715025e 0x6843f4859a810b 0x249429b4085810a)) (q (w 0x214071858f0dce 0x25c04f80cd0362 0x44404d8001030a 0x21606c80d7021a) (w 0x38e294844f0f31 0x21420e817f033a 0x314363408581ae 0x27c0dc417f817e))) (q (q (w 0x6761e7803c830b 0x1afa06ac30b01a9 0x75608881a18756 0x3ec30381af0c51) (w 0x1c7c03b85e3020a 0x6be1d586bf006a 0x77635281c30cd5 0x1820f4c5291129)) (q (w 0x2fc2cb406184f6 0x44439c41f1818a 0x83e0ea871e83f3 0x26c05281f1097d) (w 0x137438181af0e22 0x7e60fc871e814b 0x1a941a583a90a6e 0xd7404b859704fa)))) (q (q (q (w 0x1c0c0d7871103e2 0x294303809f09ba 0x6e409681f0814b 0x6bc38880a5097e) (w 0x228a052c4dd0e06 0x5cc4708159096e 0x4342dd4213888e 0x7041f886bf0616)) (q (w 0x9ec0b942198e82 0x1afa0b9c4470426 0x8640e083851132 0x1a94096871f02e6) (w 0x12fc06281f103aa 0x1c0c0d7871106ba 0x296052806509ba 0x26c30383850431))) (q (w 0x7e426e87030d4a 0xe1448c41738d4a 0x1b24223871f0546 0x26c303806502e6) (w 0x165c13e834b0752 0x27c0f8835d012e 0x137438181af0e22 0xa5814a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,16979255381),(2,314474552821482679559315161116),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,657604719426961424),(10,968391029953863732),(11,314474553264290113420328976413),(16,69822882543159460287029401),(17,6641476438214268493876),(18,574473094970082794893888102536),(22,4353900032388126400519),(23,1026943871617933408),(24,6612357717889013334045957464637512),(26,15100207189),(28,7121253953303814922292),(29,4686036001855420047430),(30,122060287959175),(35,88557542911920581306949641),(36,8892371098751414640836),(39,968376734893375635),(43,144297005587189137069596036043523271991300),(48,70126220901798828529885329),(53,139101711269940),(55,113260906135695),(56,1085495069048692902),(58,572010485164662857),(59,16912449561),(63,172884213976827971911900159792626597806110),(65,454910296508121096),(66,347121248874222429299137415753641130426453),(67,126459138875446),(69,131951194325124),(70,1474712),(71,9408654724793481027741),(73,782403796863485137507091390469),(74,1040450275608019079),(78,689132662241525788),(82,9298064336191860449404),(83,954848893111279751),(84,972895730300821639),(85,8191322751500254609416),(86,8892235963271715520648),(87,126457259827254),(88,4612194981816908292169),(89,86867257270295),(90,77077913330981370791895209),(91,126457259827253),(92,1139510222534189209),(93,1144036915261579422),(94,1148550411634614491),(96,1376296),(100,999917878961758340),(101,1013428677844263047),(106,508960090045538321),(111,37783101313563761207640132),(112,815247201072816281),(113,9408924951217557569705),(114,37783101295547712356818964),(115,6678284360167790911561),(118,562996686692261913),(120,1013430327178879111),(121,4169432591651031146543),(127,77077913376038260135559361),(132,37782916828106974120386613),(140,77380661380308926490812592),(141,69825498677335),(142,72846340893921841952358536),(143,9408974489714014150812),(145,7822131125818801946679),(146,10773132750418941878276),(152,172884213794293714328713229763336450031660),(158,3837377681477190885412),(159,67103352950386161726840915),(160,5192928284126082183796330581057708),(161,6494042136800291659911),(166,132506789355721),(173,1035953269224841246),(174,8855419053362740609158),(177,1135012671898640540),(178,126455716831366),(179,15435874357),(180,12483674284),(181,68725584339004),(182,1013427578131185728),(183,262470492295739760873408970758),(188,77380144830927622167199917),(189,17046683713),(190,4353900032388126728239),(191,8265109703064537825376),(193,4706083592785844875715963922743428),(194,846776246755074181),(196,702645110458204181),(198,9445881515601102094542),(200,968391028141875336),(201,9408979020804318355649),(204,70125113998060368868745369),(206,1148541614534877319),(208,16913006716),(210,563017030409134125),(213,7859209275848755560580),(215,138546787311701),(217,16912449589),(218,4612100382582011887636),(230,1572905),(238,16912810108),(239,633902377990588229915770339516),(241,4612172462718655832137),(244,77077913376038258994585776),(246,131956832239721),(247,69824827285535),(253,15301640217),(254,68725651431484),(255,53332622827537),(256,279808000370424893023302664236),(257,6678284360167321051165),(260,139642339319839),(261,4686035998007800373303),(262,76772619284163130013950007),(263,138548733771872),(264,98966583844916),(266,2576128490155799620174094440783916),(269,106115691282591),(271,4353927054535982620742),(273,17046896766),(274,815235655193903188),(275,8892393620597372223599),(276,139650795937950),(278,58337312313376468594516020),(284,1040455223679312073),(287,15100969012),(288,1080989269927731296),(289,32039670540121858879045636),(290,1148538315932745878),(291,108311694327940),(292,109411205955716),(298,76774168810667520975085650),(299,11953940561512800755716),(305,69827377872990),(308,4353940564784773193801),(309,572024229798355023),(311,2576168112700791985352942507532332),(312,10201563160),(314,6678387956154769383516),(319,8892371098750474723463),(320,1040455223477985487),(322,8523328098446211088519),(325,1035941177416278150),(327,1013429776953188485),(328,702608274738290709),(335,1144040764491153513),(341,112709740839044),(343,106109314777116),(344,9371648620263943970909),(346,1035953268822188056),(347,628917065935527240566311518216),(348,126459138875457),(349,572019281996062758),(351,468429892288651341),(352,126459139653737),(358,8855198339041673674776),(362,131956832010345),(368,2150170653798176453410861072367660),(369,572008835561537558),(371,1148536666665394383),(372,563012082002665501),(374,76775054659769702089449622),(376,17046683732),(378,1134992872366907446),(383,1572917),(384,53331481927709),(385,1010193228122421060965390368799),(393,563003285440069692),(398,563003285573984285),(401,14227767349),(406,131952670539831),(413,15033958496),(414,463922444504735766),(416,1135026966690889852),(433,990909029500002437),(435,72846340893922941464002696),(438,972895730300821651),(442,15033761888),(444,69825498669085),(445,1376311),(446,8892235963821471334536),(447,981902929958609095),(455,869293694397087760),(457,7932910683750807928884),(458,1026926275203768384),(460,131956831232025),(463,1080990364607520792),(465,4612140928723895689241),(467,1035953271506542656),(471,1026930679089012800),(476,126457260343401),(478,106113139982364),(479,172884214058017035377327621474665242132511),(480,1080990364607520823),(481,1035937875659399192),(483,563000536660934676),(497,1080989267780247616),(499,10201235480),(509,4612235515313066311749),(513,37782769240639187515318308),(519,1085487370991116421),(520,9372026980913873797318),(521,8264902537481343279200),(522,4612194980717128228937),(523,4686036006804833181781),(524,8781695141207319584934),(530,83571205636120),(548,569512871483514114816647397512),(550,42540468476325580070045336941196869800),(551,140200686117036),(552,1148541614467653830),(554,139102583685172),(555,9445818439365111021722),(556,106113140178972),(557,631418941461512557183219908808),(560,14362001473),(561,6678284360168126455881),(562,4612235519711716900941),(564,14362869846),(567,14227767361),(572,12080971828),(574,1135037413527748780),(578,14228652116),(581,1139528366354661440),(582,1572889),(585,8892344063958369771673),(587,53332421550148),(591,1148545463832207567),(593,123709488226505),(594,563003285574426655),(598,557138912068617926376648736870),(606,83572682702980),(607,7933005268139210096788),(614,1148550411634589889),(616,12886376500),(631,80273342496821),(633,999917329072046233),(636,572022030170824763),(640,139102583947318),(645,963875880353570880),(649,1148550411030372524),(654,139103254085719),(667,53332622876701),(668,14352044320389790793794),(669,12885426229),(670,633901471333153050184327233708),(673,3984965149814021595204),(674,68726725288027),(675,563009333559468052),(679,562996686692261908),(683,1004372544281042975),(686,262460819671553603842240454660),(687,262470492037476332793191841836),(689,563009332753956893),(690,3350845),(692,106115557138606),(696,3252551),(699,14942340130748496445506),(700,14610298737421724516418),(704,2271892346101135253292025345753104),(706,12885426201),(708,1026900988382969956),(709,8321941556),(711,900800198816596040),(712,9445818460806795624557),(713,954843394345042004),(714,864771401797632064),(719,68726255427661),(720,1157533419083047045),(724,309519165997544756919897989124),(730,1157565304919687264),(737,563012082607079492),(742,67),(751,138548666662967),(773,563007134804648013),(774,307042983687519092713074475045),(786,106115355779241),(792,77380144799411771899814089),(793,54432000286740),(797,1144031963700273247),(798,131956697792617),(799,1148548759816749245),(800,1753207),(802,8412426921334771777623),(803,1080973868241920017),(804,16912310364),(806,999917878961823879),(808,105563317338167),(810,572010484694507549),(817,12886147136),(819,106113140178960),(834,1573016),(839,72846340934460285912645768),(840,80273342496822),(861,106113140523036),(867,1008886589873487968),(870,1474625),(871,138553766846531),(872,16980115520),(874,1245249),(875,9371972920119111884869),(877,131956697014326),(879,1144039663100477545),(880,1026930676807311390),(886,6678387956154433765413),(888,9298059812248247607377),(927,12886147126),(931,131956831232054),(932,572025880072405054),(933,572025878461472799),(938,572025878662799391),(939,572024230469492798),(941,1148536666664984729),(942,69827377725500),(945,12886147096),(946,106113140523038),(948,977365238222078024),(950,38387896309805347112812623),(953,572025880072536158),(956,572025880072536126),(959,9408852905719019782279),(961,8560262140434176327816),(962,123158187999287),(963,7822288786995836600404),(964,8117540287063462060180),(965,7379386762146062336052),(970,15033172021),(971,8855126288044705611828),(972,9445818439365111021737),(973,968384434159108228),(977,1080989265095893016),(979,9297843613625530097688),(981,954847240085209152),(982,963854439339966528),(983,8892375584755768656008),(984,86321931223104),(988,72846562326919316090921136),(989,314470321470415540720478142508),(991,8892235973167320187016),(992,572025878662783005),(994,262473817100029646078455365636),(998,69827377856604),(1000,8412616123095850721344),(1001,1080989263283986486),(1002,62128917282889),(1005,10200989749),(1009,1026930671908069430),(1010,1245237),(1011,1026930671908069381),(1012,53332488560657),(1017,4169419070955336572998),(1018,900799097895395409),(1019,14966071388),(1020,702614874425565238),(1022,563017031214735452),(1023,118761685434463),(1024,1148548761762881695),(1025,3837386693624247951396),(1027,7822131103828367826967),(1028,572025877991792671),(1030,12885344309),(1031,9445818464106941358256),(1032,77380144848956865694474416),(1033,562996688168656916),(1034,4665518777507808689520197888180360),(1036,1013430327178879174),(1038,572025877857533981),(1039,1153061707239252167),(1040,42540407589477549259031706479166587036),(1042,125357748199478),(1043,572025877991710751),(1045,4612194982366663966756),(1047,69827377741886),(1048,103366240018453),(1049,1245225),(1050,123705326305334),(1052,14362001449),(1055,77380144857962415681773744),(1059,1148541614534877334),(1060,468429893160902701),(1062,1843241),(1063,15033172033),(1067,68725987065885),(1068,4353940568633399615526),(1071,1076430138118160446),(1072,4612172464368527310884),(1073,454914145604149268),(1074,62128917225549),(1075,56826191711672146827321412),(1076,53332421550111),(1081,69825498669141),(1082,1148536666665377993),(1083,981897982156210240),(1087,68725986992208),(1088,572025879736918076),(1089,37783101295547713162223652),(1091,68725651234845),(1092,9445818447610508075117),(1094,1040453574210543817),(1095,999917329072070806),(1104,12147720276),(1106,1148550411634532553),(1108,72846340826363998915141768),(1110,4612172464368527114300),(1111,108312969494662),(1114,1040449725718405270),(1115,572022031244574779),(1117,68725987065941),(1120,1040453574143418569),(1121,70126220906306276918108296),(1123,69825498677279),(1124,122408425186410819356295234),(1127,53332622778385),(1128,66498890031625530464845957),(1129,7822068058931142991945),(1130,1134960438653132854),(1133,572004986935042073),(1135,574473094970082794893887996036),(1136,8560262142083443769477),(1138,65289669010057028514799751),(1142,53331683303455),(1143,1148538315999994054),(1144,454914145603756037),(1145,53332488675359),(1149,9445881516150320775343),(1150,1153061708514517214),(1152,37783101295547712356819004),(1154,122602056753181),(1157,981890832041975954),(1159,62128917282833),(1161,118761685901462),(1167,968373436022988947),(1169,8486502191785355886792),(1171,69521425955105635424600198),(1173,68726725238869),(1175,563003285440184340),(1176,4612194982366664163364),(1177,1035946675980845223),(1178,1153061708514517182),(1182,563003284634443793),(1183,563003285574426644),(1186,53332018855965),(1187,69827377856572),(1188,21104030009139818081447655068085469228),(1194,72844274669414608440197254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41437889450c0d 0x1c0c05281a1021a 0x5ba052c20f09ba 0xcd419883270652) (w 0x29605281dc82df 0x5ce1ad80bf108d 0x6862358849128d 0x7561d9837707d9)) (q (w 0xfba0eec261066d 0x133c1ff41f185f2 0xfac16184fe83f3 0xeec467420f870e) (w 0x3ec086860f0b46 0x183c07d808c8427 0x19bc0e086710eaa 0x86633e806b0d12))) (q (q (w 0x86433b82130cf9 0x19bc0e08671011a 0x17b4108808c8427 0x1a2433e838b0423) (w 0x19f210cc33908aa 0x134410c808d045a 0x1ac45d86888433 0x19ec00a86790cfa)) (q (w 0x233c1c7406b8432 0x19c433e806b0cee 0x1342035c08d0d9a 0xd32116c08d021a) (w 0xea410c867b06ba 0x8a11ec08d00d6 0x19e41088385045a 0x19f410c867b002a)))) (q (q (q (w 0x8e11e8677011a 0xe4c02c812912a9 0x69c289815f0046 0x11e436686710072) (w 0x86433d82130d16 0x8e046806b0752 0x23433e830b071d 0x8c34383f109a2)) (q (w 0x19e433e8211070a 0x86433d808d002a 0xacc0c64015847e 0x181404485e08047) (w 0x1ae31d85368073 0xea438385370bf1 0x1c4c31d87488113 0x35c1be8084811b))) (q (q (w 0x23422781270372 0xe2c10281a70c82 0x135c052822b0f5a 0x137437a81050bf2) (w 0x2d2042c79901f6 0x1bd446387130112 0x8bc30d84dd0716 0x8ac07d81110f5a)) (q (w 0x29404281f50bf2 0x1ac002408589ae 0x6c438580fb0c76 0xe0c29487130456) (w 0x135c05284dd0dea 0x1604285330e0e 0x3fa035c5690029 0x52042c31f0876))))) (q (q (q (q (w 0x2942ef408983ee 0x3a046c6a509aa 0x1c0a065c0f10196 0xe740ee40d7870a) (w 0x1c440d7870281e3 0x61e0c3814881ff 0x6c626a80030e01 0x1e220eec3d70699)) (q (w 0x7142f041f7873a 0x189a109c1110423 0x6c43a0838311e6 0x1c3c109871d01f6) (w 0x24fc07b80388433 0x1c7410c84a50c4e 0x1c3c0d887410426 0xe426e87008073))) (q (q (w 0x84201cc1bd002a 0x2fc25f41b181f6 0x24141a54219812e 0x8b61ae827d018a) (w 0x62c46385190e85 0x53c11b8569045e 0x22c04f812d0372 0x1c041c28219045a)) (q (w 0x1c7408284dd0c0a 0x8f600a86270422 0x1bbc11e81c50599 0x6c401c8213037a) (w 0x3441b7834c847b 0x3bc03d80e906ba 0x6e40e281d70bc2 0x1c04116808a80f7)))) (q (q (q (w 0x41426e82190c0a 0x1ec09682110e3a 0x8f411882350c4a 0x84c0de80150dde) (w 0x1a8c19681b10072 0x1ee16c847c8073 0x7da074c1a302f1 0x7941e340ef86be)) (q (w 0x6c61dd874882f3 0x3fa0ebc383118d 0x2942f1408d811a 0x1f34107813083ef) (w 0x1d740f381db03aa 0x612098c38b09e2 0xe2c2fb41858266 0x84e1f681d58706))) (q (q (w 0x1c1a0ccc4470331 0xe1c4a4422d8a3a 0x8fe42b85ee847b 0x946001893f035d) (w 0x37a129c38b0a09 0x168400a40df88be 0x99e05f834c84c3 0xd34136c0c50115)) (q (w 0x9de26e801484e7 0x52139c26704e5 0x1bb4441427990ce 0xc4a144c38308be) (w 0xa4e1c1886703b2 0x572147c28f11c1 0x1ac20aec011001e 0x20c2153c6af0006)))))) (q (q (q (q (q (w 0x2404072882b03b2 0x16e2156c42d049e 0xc5c0ae42bd8c8e 0xd2440f89228587) (w 0xaa41758820858b 0x8e011818d0a2e 0x6320fac1f50029 0x1fa2163c875079e)) (q (w 0x10ec20c42c98706 0x26e04d8014859b 0xace15983d708b5 0x3c61b080a101e1) (w 0x52167c3b5119d 0x427d88a1037a 0xb8c403869485a7 0x186210dc2050436))) (q (q (w 0x71428042d981f6 0x5216fc33909aa 0x49c00a41338266 0x7ae0f58014824f) (w 0x520f9c1f30029 0x6e400a40a38146 0x25e04b80148373 0x5204fc09f0029)) (q (w 0x136c00a42e389ae 0x4b6096801485cb 0x52097c12f0029 0x4dc00a4135826a) (w 0x6de0db8014826f 0x52175c91f0029 0x39c00a4225844a 0xbce231801481cf)))) (q (q (q (w 0x5213ac2750029 0x23c00a40b5816a 0x3860708014811f 0x5205cc0b90029) (w 0x29400a430d8892 0x80e1018014814b 0x520fbc1f70029 0x23400a4005800a)) (q (w 0x6160c28014811b 0x5210cc2190029 0xa2400a41998332 0xa4e14980148513) (w 0x1a5a00ac2ad0029 0xc462ea82ad838a 0xe440bc43198222 0xca60e285d482f3))) (q (q (w 0x11c426182cb0809 0xcb60de86968597 0xb1e2918359058d 0x230a161c30f0585) (w 0x2064161430f86b2 0x572161c35911a2 0x9da199c4ad094e 0xd0e34e833f837a)) (q (w 0xcce25183330472 0x1e414e80330115 0x12445a827b0586 0xc5c12c80ef0686) (w 0xd3a024c3590666 0x6aa03cc27d11ca 0x26415541ab86c6 0x1f9413b42ab86c6))))) (q (q (q (q (w 0x96403c82ab0587 0x1e60778359062e 0x2052077c1c10d69 0x91c1a7849301a6) (w 0xd6406581ab0116 0xd8c03c840709b2 0x12616180490132 0x9dc19b825d09dd)) (q (w 0xd6403c80490196 0xd3403e83708093 0x128c02480110792 0xefa024c35900f2) (w 0x128c008407989e2 0x1f6024839d072e 0x57204cc0390d79 0x1241ce83970946))) (q (q (w 0x91c0a6829a8197 0x128c007800b0492 0xe7403e80cb063e 0x1261ac8049072e) (w 0x8ea03ec1c50ba5 0x32e38287870a4a 0x32a069c0d50e01 0x14bc0cc823b0436)) (q (w 0xed416786e301a6 0x3ec08686190b5a 0x32e08886f70112 0x16b408682df0ba5) (w 0x1a5206ac6f501a6 0x6662e9814d838a 0x174a0d5c6f70222 0x186434a81c501f6)))) (q (q (q (w 0x174a06ac1ab01aa 0x69c34a81c50196 0x1572065c6f501aa 0x218406f8887003a) (w 0x8cc28f40d588be 0xf5c28b40df8a2e 0x86e26a85008357 0x6ba119c6a50672)) (q (w 0xd9c43b41af8006 0x100c09e425986fe 0x20e432e425d849e 0x14a40cd823a8537) (w 0x6d609081b48337 0x1a5c14d81bd0009 0x16188870f0d62 0xa6e2f781e50d49))) (q (q (w 0x12aa098c3b30261 0xb6c04142ab85f6 0x4443f24083852e 0x8a6114823a852f) (w 0x6e2161c1bd05c5 0xb942ec42cf825a 0xa9e0e082a685b7 0xb7e2ec842f0ba1)) (q (w 0x181a17dc8d50d29 0x1a5206bc1d501ae 0xd434b43118ff2 0x114218bc6990d2a) (w 0xb0c34b433384f6 0x9dc4a286f48687 0x4342fc85af0616 0x1ac400287ad020a))))))) (q (q (q (q (q (q (w 0x1b9a1a6c22b068b 0xaec101871d015a 0x62c38b85190e42 0xdec0a7813b028a) (w 0x1ac11a822f014a 0x9c13081b90112 0x27c34c86bb0dee 0x207405240278e2a)) (q (w 0x1aec0dc81d90112 0x4b41bd40ad813e 0x2b637b8699015a 0x1b9a130c40f0539) (w 0xd1c1eb8261027a 0xbc498871d0a26 0x484099812d0e2a 0xa7405886e68267))) (q (q (w 0x128438e83470e2e 0x8dc28c849d0a36 0x1ac117806905a2 0x4cc0dc802903e6) (w 0x1c8417180a50722 0x1bdc38a8027015a 0x37435d810d020a 0x5640604027813e)) (q (w 0x9e172802680d3 0x24013841306e9 0x53c0c5863e8013 0x4b402c8027832a) (w 0x7cc035844f06ea 0x1aec1c8813c80b3 0x48409b8715005e 0x164056c1b9059e)))) (q (q (q (w 0x166171809f014a 0x17ea056c09f0159 0x2b40ec81f5103a 0x16439082e3014a) (w 0xd3437b80090ed2 0x1622004c11104ee 0x6e202cc42f05ca 0x1d7439040ad83ea)) (q (w 0x8dc075836f0a36 0x4ce0ec81eb045e 0x1424101876905d9 0x3ec35d82e50e2a) (w 0xbac17180a50dee 0x2408886c702fe 0x1b9a09bc34d04ee 0x5fc09c84bf01ce))) (q (q (w 0x1da209cc7150372 0x3ac01781dd027a 0x1c8409c8161024e 0x4841728715026e) (w 0x1aec1c881330372 0x5fc11587b101f6 0xb8c05282eb0dee 0x9dc08886c7012e)) (q (w 0x1a62004c009069a 0x1d941a583a90e96 0x79c03c4133818a 0x1d7401d821703b6) (w 0x9f437384270d32 0x25438b813304ca 0x1d9406285cd0722 0xee37b84df0d76))))) (q (q (q (q (w 0x134060812f0619 0xfc3f982950e2a 0xc241328287006e 0x292026c6e70866) (w 0xee01d807985c6 0x13613e804d0b69 0x29204ac45703bd 0x1aec0ec80890a9e)) (q (w 0x304093814e8267 0x25422782310386 0x374040804d0266 0xa0c1438037007e) (w 0x77434c890b0152 0x314006803b0e42 0x9dc37b834d0012 0xdea01bc10d0b62))) (q (q (w 0x109c401403b828e 0xdea026c1b90242 0x6e40268715025e 0x48409e8714809b) (w 0x70c0608143025e 0x1ac11a80a50722 0x1c5c213804d0112 0x1b2026c6990d76)) (q (w 0x104142841b031e 0xa1c08680fb0076 0x36406d8699009a 0x1bdc06280370ed2) (w 0x261a6800904ee 0x2201bc12f0181 0x1d5438240098222 0x26c056403b8c32)))) (q (q (q (w 0x1a4c073869a8083 0x9dc17d869505ca 0x1ffc29b404d89f6 0x1a5405f81050bde) (w 0x16c13b835d0d22 0xd341bd804d00a6 0x1fdc1a5404d8012 0x25c348827d00a7)) (q (w 0x16e1ae80dd013e 0x144c036c1f30309 0x243c35185370752 0x4340eb85a50d4e) (w 0x31434882770d2a 0x18441c5805b017e 0x16e07d81050bde 0x1caa04ac35d0691))) (q (q (w 0xdec02d40a98eba 0x136004834d009a 0x1a72029c79b00a5 0x1fda02dc4e509c2) (w 0xbe41f840ad83aa 0x20434f802b02de 0x2404d80a303aa 0x25c04f86908267)) (q (w 0x4dc0998692826f 0x4342d641338386 0x1b8c04e8137927a 0x30400481330146) (w 0x9dc34a4133809a 0x43446983f08273 0x3040e181388287 0x5863fa82bc8273)))))) (q (q (q (q (q (w 0x145c09a81750899 0x14a40f981a30372 0xfc41d482f70a26 0xc14351413587da) (w 0xe0c09a83f10d26 0x184209ac37b0272 0x3ec353817f83ae 0x4cc09c837b026a)) (q (w 0x187a026c009009a 0x4ce39585fd0caa 0x243a09ac8c70c2d 0x13403c4139870a) (w 0x5860b083f0809b 0x6e4029c0d100a5 0x113c117812700da 0x4340b0835d0432))) (q (q (w 0xb8c052810503aa 0x27c029418584ee 0x1aa029c35d0432 0x22c09682cf004e) (w 0x61402984bf018a 0x4340b0821900ca 0xb8c052810503aa 0x1e6c46f402784ee)) (q (w 0x111c3d782e5025a 0x61610c835d00ca 0x2b608280ad0a25 0x9c17180a5024e) (w 0x364326418b84ee 0x2d411781870372 0x10f40ea83ed0752 0x62c3d78041029e)))) (q (q (q (w 0x9c17180a5034e 0x240268277069a 0x164c1648012816b 0x87449a40138b1e) (w 0x77448980eb0516 0xbac08280db06da 0x14402f8013017e 0x29429480fb016a)) (q (w 0x9dc013818505c6 0x4e1a6804d0012 0x294009806d0159 0x9dc1a6802705c6) (w 0x1c12009c009009a 0x1d740fe872b04aa 0x76422181d5004f 0x4b416787af0082))) (q (q (w 0x1eea020c277013e 0x934205888703ce 0x17f43958723064e 0x39c19883350c66) (w 0x1b60ea85cd0286 0x9ac01587e70485 0xcc419a84f10c16 0x1bcc37486eb0b1e)) (q (w 0x20404b806d0f16 0x192401381d90372 0x10f4221813b00b6 0x13ec0d387af029e) (w 0x4c1a681850082 0x24026827703aa 0xae09a86f2804f 0x1a52020c0e70265))))) (q (q (q (q (w 0x3ec01580410076 0x614013812f03aa 0x134009834d04ee 0x231c37040278012) (w 0x56409786df01f6 0x4c0ea8027083a 0x9dc1a68185034e 0x1e40828009009a)) (q (w 0x179c49e859c804f 0xada015c8c70c2e 0x1c1437986df0dae 0xb8c05282e50056) (w 0x9dc0c2810501f6 0x241a6805f0086 0x9e0138013009a 0xae171810501ad))) (q (q (w 0x9e0048277004e 0xee167826d097d 0x582015c2770055 0x2a2020c02b021a) (w 0x26401d81d904ea 0xa3410c82e500a6 0xac17180a50082 0x8ac0268013004e)) (q (w 0x9d2004c009069a 0x1bdc37c870101ae 0x26413a861e8027 0x18f406b828d11e6) (w 0x8ac00980010482 0x9e09380e28027 0xbcc21880990182 0x1862015c22b0002)))) (q (q (q (w 0x2401580fb11e6 0xac07d86448057 0xae052800901ae 0x1bdc0008027005d) (w 0x9e004802b0e3a 0x9c25380fb0025 0x6e40888009020a 0xb9417180a504ee)) (q (w 0xae06b83ec8027 0x1862017c90f0b49 0x187201dc6f7076a 0x1a52020c699104e) (w 0x10439040438246 0x9dc02140418012 0x3ec020863b1176 0x10e00483390026))) (q (q (w 0x10c353820d05e1 0x4c07d80090082 0x18f2009c11100f2 0x4172841d0282) (w 0x4c0f980890012 0x10e009823500d6 0xb9401081ed0001 0x860f581f30012)) (q (w 0x8406084350001 0x24146822b0132 0x1ac24e85188043 0x10c01081f3089e) (w 0xec10940218026 0x2940fa80090dee 0x8407d82770112 0xfb2010c1110026)))))))) (q (q (q (q (q (q (q (w 0x7bc2f740438562 0x7d408d838b077a 0x10c0048089014a 0x7d400483390c76) (w 0x2940208089014a 0x44407d80210112 0x4e00982370026 0x30400484290001)) (q (w 0x29418e82d88043 0x274020c6f705c6 0x4c05180090042 0xec01540218222) (w 0x2419c86f70196 0x3ec08880a30136 0xa7a015c0210026 0x9c043815b104e))) (q (q (w 0xac0d780030002 0x111c3d781b701f6 0x26c004822b0132 0x44420380130146) (w 0x841728065051a 0xee2118000804f 0x1a52021c0270012 0xfdc17480d501e6)) (q (w 0x1be406b80a5083e 0x27437b86fd0196 0x52c17280270086 0x28c04d83390042) (w 0x8608880090026 0xee4028812f0f5d 0x420e82d50582 0x25c04f80090b1e)))) (q (q (q (w 0xac01084070026 0x240158001084e 0x4bc0a387228043 0x840d387af02ae) (w 0xb9431e402780a2 0x10dc02c80c1004e 0x25c04f828d085e 0x17ea013c41d0026)) (q (w 0x26c04082511026 0xd419281af0026 0x144060402b8012 0x186406985ac8087) (w 0x8ac07d810d0f56 0x4c051802b0012 0x4dc37b404d894e 0x9c16980a50222))) (q (q (w 0x1a54004809d0f16 0x9e01580130146 0x1e5c013827f0081 0x27411286fb009a) (w 0x4c05180090056 0x79412940098042 0x169446786928027 0xd3c1d4879b0d32)) (q (w 0x3140868111007a 0x22010c1910d22 0x302010c021037a 0x1efc060402782aa) (w 0xf60e285d68057 0x1360de80418012 0x74c45b40518d32 0x16624c82cc80a7))))) (q (q (q (q (w 0x1f5202dc1cf0ec5 0x1f942c5406d85f6 0x1f541c180cd0133 0x111c060409d8d2a) (w 0x2a600484248147 0x66a056c3dd1119 0x22ec0d740b58442 0x33620b81ae8197)) (q (w 0x20a00bc4df002d 0x67c0604083885e 0x35609480c081a7 0x30206cc1270181) (w 0x110c06040db834e 0x39e22280c081c7 0x302075c43d0181 0x6a40604123887e))) (q (q (w 0x4a60cb80c0824f 0x30202fc05f0181 0x194060406380c6 0x15602a80c080cb) (w 0x302096c12d0181 0x51c060412f828a 0x4ae09580c08267 0x30202ec05d0181)) (q (w 0x53c060413582a2 0x4ee0ab80c0826f 0x1652060c1530181 0xa820a0c0090382) (w 0x22a20a1c35d00ca 0x12f2031c0a300c6 0x91c2c780a30286 0x502045c2490116)))) (q (q (q (w 0x50625e8691037a 0xcc20a1c31f061d 0x28c151414583f2 0x120c155414780ca) (w 0x53e0e283168297 0x5462f184d50ba5 0x1ca010c0430041 0x4ec152806f05ae)) (q (w 0xc6c15480a3024e 0x1e540044043822e 0x86003802080df 0x1ce12d84410239) (w 0x47604f812d0371 0x54e0348165004d 0x1aca0aac0d300d1 0x55e0e081bd0012))) (q (q (w 0x5f417041598d32 0x1eec287821f0ee6 0x56e27884e707ee 0x144c06d80d50181) (w 0x113a060c05d0146 0x11cc0c140d581b2 0xf5c12285130066 0x34003879b001e)) (q (w 0x7da003c4b50966 0xdac173400d838a 0x6ac40783410232 0x36c24a80eb03d2) (w 0xf7406f403381fe 0x3540dc41618936 0x4bc03841658476 0x440a0407181d6)))))) (q (q (q (q (q (w 0xb2005c00b001e 0xb0c34a400f899e 0xcc4007816e8023 0x11cc06984c2801f) (w 0x674493402d81c6 0x22bc0a940d3879e 0x51c032827d0d1e 0x5cc18f83590146)) (q (w 0x7e00f806682df 0x2a033c2ef01bd 0x36c0f4880f062a 0x2f624a80bd01d6) (w 0x4d206fc2cb0015 0x3a40ba80070292 0x204404283cf0a26 0x36c260849d0232))) (q (q (w 0x1f52003c0a3063e 0xb8a042c6a30622 0x2742e440e9901a 0x5d634c86930d46) (w 0x1a8a0bec50b0d5d 0x1a64074869300da 0x1a54000869680db 0x60e0de806c81d3)) (q (w 0x1b20c2c0d901c1 0x21fc052418b8382 0x1ab435e830505c6 0x55c0c1818b0d5e) (w 0x62c331406d80da 0x17c034406d80da 0x16940718037024e 0xbcc1f883070d36)))) (q (q (q (w 0x71c17180a50706 0x16c0e0806d0d26 0x1b6368805f88de 0x1ad2093c05f0a75) (w 0x60e179815785ca 0x1afc35686af024e 0x17e19d805f00da 0xd6c1e785230589)) (q (w 0x52c27e863280db 0x292093c4e104d2 0x118402d806d80da 0x29617f805f006a) (w 0x1a7405882e50d35 0x29417f81c10d46 0x1b400a8156814b 0x5b424686bd0b96))) (q (q (w 0x1b617f805f014a 0x1b435681c10d25 0x1e402d406d890a 0xd6c16240a5838e) (w 0x1b61e7806d0a4e 0x17420a5c05b00be 0xd4230418b838a 0x70434a805f0296)) (q (w 0x23e0c2808e8297 0x52c02f806d02d9 0x1a6202fc14b0cc6 0x1a4c02f8105010a) (w 0x1b602f8009037a 0x5d2042c09102f1 0x714054409180da 0x17c04887e50297))))) (q (q (q (q (w 0x1f542f0417980da 0x62c01e8383038a 0xf603681790122 0xa4426988630d35) (w 0xc4408280090d4a 0x1a64349805f020a 0x1b602f8009037a 0x41400480850bdd)) (q (w 0x1b402f8009037a 0x2640de814a80db 0x2660e286928123 0x146c227802d0d35) (w 0x22ec43f83a905ee 0xb63ed82f30a52 0xf40368091037a 0xdc06f417980be))) (q (q (w 0x36c2ec816101c6 0xbcc0e282b30a52 0xdac048802d02f2 0xb602f803d00da) (w 0xb401bc0990ba1 0xb602f805100da 0x3a01ec1110fb5 0x3b41c880cf024e)) (q (w 0x16942f781890096 0x1a742e484e10d46 0xf4089858b0216 0x3e08882d50d3e) (w 0x12e16181110bbd 0x17842ed80b105b5 0x444007804b037a 0x3c0e2805f005a)))) (q (q (q (w 0x44401b805f005a 0xb2007c02d00be 0xde0de805f007a 0x29c0c3801f026d) (w 0x364089823b02ca 0x14ac004810b03e6 0x144c01b805f01b6 0x17c01683cf001e)) (q (w 0x66200fc323001f 0x17c00f802d8012 0x6f4074400f801e 0x200fc00f05aa) (w 0x7c2538005016e 0xc8c007805f0456 0x17540e280e8803f 0x2400782d50002))) (q (q (w 0x2ba01bc05f003e 0x1400083c3038a 0x3c1158037094e 0x66402f801f0012) (w 0x3e02f801f0012 0x16a200fc2fd11d9 0x5ac2a785050036 0x40c17a85ef0626)) (q (w 0xfc416e830b0b4a 0x13ec34c82fb07da 0x3c052805b051a 0x54c09681408037) (w 0xf1a01bc0c5017e 0x374040809b05ea 0x13ec032835d006e 0x1a6417d805b007b))))))) (q (q (q (q (q (q (w 0x3640aa404b89f6 0x1a8c051804a80bf 0x6c17f800f014a 0xd743ad401b8d1a) (w 0x7407980568097 0x6a00ec3f70b86 0xb8c35f40578382 0x140c049825680db)) (q (w 0x13241fb892f065e 0x221c1008031027e 0x15c408185f105d2 0xea42d385650ad6) (w 0x243c18185390af2 0x21941f68869003e 0x172c1ae804b0c26 0xe0c35b86b9051a))) (q (q (w 0x141427a801c803f 0x76441845f0ffa 0x4036848d003d 0x7e35984e50b9a) (w 0x77404d804304b1 0xd7401b804b01ba 0x123405185cb00ca 0x6c02b801f0d7a)) (q (w 0x151a00dc2ff001e 0x11840be401f8102 0x6e000801b0063 0xf2021c2c7001d) (w 0x1a6c2f780e70722 0xf60fb85c9020e 0x12e17a85630bdd 0xf422f85c9020e)))) (q (q (q (w 0x10c00781c103ee 0x73c17f801b094e 0x3443bf8140807b 0x4da02bc173013e) (w 0xa40a48177035a 0x4b408e829902c6 0x31401b808b012a 0x41c087805701ba)) (q (w 0xa342e5806502e6 0x10c0078359079e 0x129c01e848d05fe 0x5bc2e440298036) (w 0xde00781c10d46 0xdc35e816f0b95 0x6c014848d001e 0x24ba00dc0010062))) (q (q (w 0xe7a014c38303fa 0xb941d340318732 0xbfc17282b8806f 0x6c17f80370036) (w 0x704357401b890a 0x9c01f8152806f 0x97c133879a804f 0xbdc1d482a50546)) (q (w 0xd7406b83f107da 0x3c03280e709a6 0xf600d810500de 0x4342fc81390b5d) (w 0xf401fc159020a 0x3c14680390076 0x63201dc1670036 0xfb429288750752))))) (q (q (q (q (w 0x1a6418880850d4a 0x4141ae81bd0bde 0x401f800f0036 0xa3401c803b03da) (w 0x6c088801b001e 0xf63a380e88077 0xc6201dc03b0fc9 0xec172403f806a)) (q (w 0x17641c1801c80af 0x2a42e485db0bba 0x204497401d8012 0x1a6c27f82890996) (w 0x714036c3830fa6 0xa3401c801d00ee 0x7600d803b001e 0x74020c0410d31))) (q (q (w 0x6c01d805705c6 0x6c01d80090062 0xd640218022803b 0x74295810b079e) (w 0xca200ec01b001e 0xf41e080090002 0x6c00e803b0012 0x6c0168323003b)) (q (w 0xf5c289401d803a 0x464039812b0016 0x8e29480a301b6 0xfc417b85910289) (w 0x48401180870d36 0xd7403482910622 0x172434c8065020a 0x14a406d800f0146)))) (q (q (q (w 0x8e0de801b003a 0x1a4148829b0369 0x1a6417d8065020a 0x6bc00181bd0b92) (w 0x129c1158023000a 0x7406d800f0146 0x1540a440038036 0x28c05a8069026a)) (q (w 0x72c001400581b6 0xc003803e8007 0x6c00e8529001e 0x35400240038646) (w 0x1629480db0476 0x2c19083db0229 0x14f440784c1107e 0x1ac08f849d11f6))) (q (q (w 0x22400485290232 0x36c00281f303ea 0x6c00e80030146 0x5642eb4003801e) (w 0x2b43c1815c800b 0x48c032835d11de 0xf3c47e400784f6 0xc4419a400f8a4e)) (q (w 0x1f8c2e481050522 0x1a8c349809d05fe 0x6e34c86a509a6 0xbfc0ba808508b1) (w 0x10542ec401b8036 0x6a00ec5d10bc2 0x1c3f2401b837a 0xcb200dc0030036)))))) (q (q (q (q (q (w 0xa200dc01b035e 0x56408282910536 0x1f9400d84fb05fe 0x127c005401b837a) (w 0x2e24a85290356 0xe0c1f583a90999 0x64c17b800b01fe 0x3ac02881e9101e)) (q (w 0x6c06d8529092a 0xbfc14b82ff0006 0x5d4011c0790037 0xb6003873e8053) (w 0x1a6a014c0030052 0xb9434c869305e6 0xb4014801b0063 0x229401840298006))) (q (q (w 0x6c01482e30d4a 0x123421240298006 0x55a011c01b0046 0x1c328402d882a) (w 0x70435e802d0d5a 0x8c014801b0006 0x32003c0290f0a 0x60c356400d85c6)) (q (w 0x6c00681c1114a 0x1e00180070052 0x3ac094812f0275 0xa40038784801b) (w 0x1c0d78468800f 0xb9436d80e88053 0x117c00f8274805b 0xb941f1401f8706)))) (q (q (q (w 0x6c01681c102fa 0x2094000402d800e 0x1b9417987088063 0xc600d82e50062) (w 0x200404783a9047d 0x5a41c188f30c22 0x1254032805f001a 0xc434b805b01d6)) (q (w 0xb4003801b0006 0xe52018c1c10052 0x184a01dc6ad05ca 0x22ec1d483b51002) (w 0x17c0068169092a 0xec33180eb00ca 0xa401886b102fa 0xb4003801b0006))) (q (q (w 0x52c0ba40078676 0xa600d80070012 0xa417281c50039 0x6c003800902ea) (w 0x2a40e2858a803b 0x1b2014c0070036 0x7142ec402d8db6 0xa4172802d003e)) (q (w 0x2400e828d0072 0x2a00ec01b000e 0x14a424a80eb101e 0x74020400b81b6) (w 0xc00d80070016 0x41728240803f 0x7c00d801d0e0e 0xcc17b887e8003))))) (q (q (q (q (w 0x3ac02882e303d2 0x2400080db0a52 0x600d8003000e 0x14e2003c01b05c9) (w 0x4942a880470106 0x78412e80e50032 0xe3408385c9115a 0x1a6c495804b03c6)) (q (w 0x1a343f186930fa6 0x18f434f85cd0d46 0x6c003833305c6 0x1e01180030002) (w 0x5400ec1c10d79 0x7c0e086ac803f 0x1c172833301de 0x400d80030046))) (q (q (w 0x7e230816c800f 0x1e0008035000e 0x1c0078035003d 0x2a2003c0010006) (w 0xe8c34d401f80ee 0x8e2e486930bde 0x17842ec80150ba1 0xb9400f8023038a)) (q (w 0xfc05e833305c6 0x1c004852b0216 0x6001801b0002 0x2403e40038646) (w 0x423740078d5e 0xc0008695000e 0x2001c1c90003 0x20cc0018009039a)))) (q (q (q (w 0x242e440018002 0x242ec40038d1a 0xc8403040078d6a 0x9dc19f880c8037) (w 0x84145401f8002 0x43f2835709e6 0x19c2794021803e 0x401081bd0b92)) (q (w 0x9dc0004021803e 0x8c0e580210047 0xa60e286a28043 0xb600084d50365) (w 0x4143e980130bdd 0x6f400085c909b2 0x1e5401681cb003e 0x8400080490027))) (q (q (w 0x1a6a00fc00104ee 0x1a9434687d30212 0xe5c19b824b037a 0x3c405084d902ba) (w 0xa0408884d504e6 0x4009801f06a6 0x136431e40138fca 0x400f88c10026)) (q (w 0x1f92009c00104ee 0x24f4333401f820a 0x6cc34985ef0fca 0x6f400084d5003e) (w 0x1e6c05f87e48043 0x223c1a489330182 0x1440af802106aa 0x400982ff0a26))))))))) (q (q (q (q (q (q (q (w 0x4c00582fe8043 0x2e00082770042 0x3c069849b0a2d 0x2c293804906a6) (w 0x724005c0010026 0x4e0e6800a801f 0x8ac00581c30005 0x2c0e8800f0026)) (q (w 0x3e01680228017 0xea42e48105047d 0x72c00583cf0d32 0x9dc0de82ff001e) (w 0xe0c35f400b8002 0x174a007c6af0d66 0x31c1a840138f4e 0x17402a81408043))) (q (q (w 0x4600887028047 0x1a92016c3430e21 0x7c42bb40318436 0xce18083791192) (w 0xb401a84d50021 0xa3c0644011845a 0x1c1c18c86b0805b 0xe606d87b8806b)) (q (w 0x48c11c827b0059 0x542016c3d106b2 0x71c41a403b835e 0x3ac0328142807b) (w 0xf601e8158807f 0x3ec2f7831d0c21 0x562020c7e5020a 0xbfc0de80410222)))) (q (q (q (w 0x1a5c0de80310fca 0x135434a4041837a 0x17bc30883bb0a6e 0x1f9417f801f01f6) (w 0x10400581bd0d4e 0x7c3e085ee8087 0x10400586a705fe 0xf40de80430d4a)) (q (w 0x9dc005c7e5037a 0xf600582e4803f 0x4c4020c0f70b7d 0x2441385c10b9a) (w 0xd142ea40438016 0x13c0a040478016 0x13e00581f28097 0x25a028c00b0371))) (q (q (w 0x2c04f40578016 0x176005812480b7 0x22202fc00b05c5 0x2c03540618016) (w 0x1ae005827880cf 0x382036c00b05e5 0x2c05c406f8016 0x1e6005820280e7)) (q (w 0x23203ec00b03ed 0x2c14940838016 0x226005809a810b 0x2200ac00b0029) (w 0x2c09640098016 0x23600580d88117 0xa003c00b000d 0x71400240038016))))) (q (q (q (q (w 0x1abc00485d2800b 0x23e0eb807c8017 0x24628482090361 0x6a00ec01d0d45) (w 0x7c242401b8876 0x25600f86ae8127 0x24404bc05f00f9 0x16c3cd80248123)) (q (w 0x28c03280dd00ae 0x1832012c03d06ba 0x150c09e80750602 0x21407a83110bde) (w 0x943f18693092e 0xcac04886110186 0xf4351869b0b9a 0x22c037811680eb))) (q (q (w 0x9446f800d0186 0x6c13d835d00ca 0x1d420e8087104a 0x73436a81c10d46) (w 0xf404984df0656 0x3e4017400d909e 0x24430880f50622 0x3436a81c10d32)) (q (w 0x3604984df0656 0x3200dc3b703fd 0x3c463400d891a 0x2fc0a0808b00e6) (w 0x3d406e8613018a 0x224359835d00ca 0x1b404b402f8b96 0x1acc195802f0d5a)))) (q (q (q (w 0x24c0e6803d0d6a 0x16c3cd402f801a 0x30c06e834b00ae 0x14dc1d483bb0c26) (w 0x17c4359835d00ca 0x174019855480af 0x150c431801902e2 0xebc35687d1027a)) (q (w 0x172c35c86b500ae 0xf435985f1070a 0x342e6802f039a 0x11a400685850126) (w 0x6600483e6801b 0x502017c05f00ed 0x7c0a640338116 0x66006801900af))) (q (q (w 0x8ac0e881c30005 0x17602f808e80b7 0x85417b82270ef1 0x18c2cc801b07e2) (w 0x21cc0ad85db04f6 0x92c06d80a308ba 0x167c04285e109fe 0x1d7400b81e703b6)) (q (w 0x8ac00385cd09be 0x242df84f10bba 0x4cc015401b807a 0x12c0b4402b80aa) (w 0x144046808b00e2 0x14609780588097 0x13c404083fb0669 0x12c01e822b000e)))))) (q (q (q (q (q (w 0xad4015805100ce 0x4c07b801b0f46 0xf4195800900fa 0x6402e85c100be) (w 0x10200dc00d0012 0x1f4030806b070a 0xb7c2e8824f00da 0x1c02e85c10036)) (q (w 0x3400c80090456 0xa00dc1c5007a 0x5fc35240418456 0x114055404b80be) (w 0x23c434e87c504f6 0x76c15f858102b6 0xea41d683b703ce 0x173429b80ed07e2))) (q (q (w 0x11601e86930d36 0x8c0a0808b00d1 0x9ec01583a90042 0x28c022808707da) (w 0x1b434984a701b6 0x8601e80410d36 0x17bc01080170d45 0x1a9417d80f70312)) (q (w 0x1a6c2e6832b0012 0x1a7c025805f007a 0x6600680190036 0x6434c800d009a) (w 0x11a00cc00d00b6 0x341158019038a 0xa9a006c0190d2e 0x1f426a800d0672)))) (q (q (q (w 0x82c007811a8033 0x6400f84fb001a 0x8cc006400f838a 0x8f41f64019801e) (w 0x20bc13182070342 0x6e1d9842107ee 0x9ba010c03d0d35 0x1a3434d801b034a)) (q (w 0x13c41d984e90b9a 0x64006800f007a 0x6e26a807c8033 0x20a011c4d50d7d) (w 0xae006833909aa 0x240d7814d0075 0x7c00680190077 0x24009811a8083))) (q (q (w 0x32c34a401389f6 0x10400981c50766 0x4e00c800d003e 0xdc01181bf0035) (w 0xce4018800d035e 0x6943464019801a 0x151427c820f0abe 0x98c0c084531102)) (q (w 0x13a4215876d105e 0x117c2e684f10766 0x64009800d0042 0x133c46d400f801e) (w 0x83c2af807f0342 0x114c440854509f2 0x1db441782630302 0xecc27486cf0856))))) (q (q (q (q (w 0xf422f84f109f6 0x10c00140198042 0xac0e2801b8456 0x6c00c800f001a) (w 0xac0078013001a 0x3c01d800c8037 0x3342e940218036 0xf4004822b000e)) (q (w 0x8c0e280188047 0x4c007801b0042 0x1a64002800d801a 0x2fc0194005801a) (w 0x194012827d004e 0x12418f81470146 0x704003400d86b6 0xf434d81c5007a))) (q (q (w 0x3601f800c801f 0x4e18f80a30071 0x13fa00cc04f0451 0x6e278850f1112) (w 0x1234010c1070ec5 0x1a52011c0050216 0x1a4c03c8025803e 0x1d8c0e0800d0bde)) (q (w 0x1403e822b109a 0x9e02f800f0046 0x17c435680790129 0x364268009001a) (w 0x1e42e8885f0025 0x16fc10b801f0ba6 0x13c400687630b82 0xc002884d012e)))) (q (q (q (w 0x3c011802709be 0x8ec102801a801b 0x3b434981d9063e 0xbc02b839100f2) (w 0x12342f7853301b6 0x3c26f8005109a 0x36011800d038a 0x1408080fd0d09)) (q (w 0x118401a400d801a 0x3600283e9001a 0x3e00680090039 0x3400780290bc1) (w 0x18444048030801b 0x209c001400f8672 0x122c03e80fd0c26 0x4e19c80050012))) (q (q (w 0xce41f480110105 0x11f405d86308023 0xc7c05184c300f6 0x6e01e80050a12) (w 0x762e080090c25 0x8e2df80090be1 0x9e2ee80090d71 0x3f400681c1001d)) (q (w 0x8ac0e78763000a 0x36c00c801a801f 0x1428485330202 0xa6413801c8037) (w 0xa2015c00501fa 0x1401586850202 0xa600280110006 0x11fc34e80eb0a79))))))) (q (q (q (q (w 0x1a4c1e28263067a 0x6c05986110032 0x1234299810101b6 0x213419c8509038a) (w 0x4401e84fb000a 0x340078029000a 0xce41f48029029e 0x360078005001a)) (q (w 0x3c35e80090421 0x3600686a3001a 0x3434d82f51101 0x25c0e0803d09f6) (w 0x73c002822b0042 0x22341e68410801f 0x129c284812304f6 0x460028359001a))) (q (q (w 0x6634980150049 0x6e007805f0d7d 0x6c004802f04e1 0x8400b80228037) (w 0x1ad400d8005091a 0x3400786b90d52 0x7ec0034021807a 0x6ec42c4007807a)) (q (w 0x13c43ab800d0902 0x8e006801b09be 0x2204495805302b5 0x137c27884650342) (w 0x34211848108be 0x8c34f802507ee 0x3c00385cd0036 0x742ab888c8047)))) (q (q (q (w 0x21340078359005a 0x2a00ec01b000a 0x742e8801f002a 0x2400d81c50bb6) (w 0x3c00380230042 0x2134008400b801a 0x8c005869d000a 0x3c003800b0032)) (q (w 0x11a005c00d0036 0x2e007800b055a 0x5c41382af0b95 0xfa401380030026) (w 0x173400d800b000a 0x17ba001c00d0856 0x71424680170216 0x1c2e6801b000a))) (q (q (w 0x1c001800d001e 0x7140134003801e 0xe00780030d3e 0x7c000400582f6) (w 0x88a002c0050003 0xc00286c10012 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h60 h64 h80 h81 h91 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1546,(R (R Z2565 u58 58) u178 178),Z3955⟩,⟨Z459,Z1808,Z2811,Z4043⟩,⟨(R u80 Z813 80),Z2022,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4120⟩,⟨(R u21 Z1144 21),Z2340,Z3689,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1588,(R u60 Z2649 60),Z3974⟩,⟨Z500,Z1868,Z2850,(R Z4060 u91 91)⟩,⟨Z883,Z2056,Z3292,Z4140⟩,⟨Z1222,Z2375,Z3900,Z1222⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1672 1) 37),Z2685,Z4001⟩,⟨Z543,(R u37 Z1907 37),Z2910,Z4078⟩,⟨Z957,(R (R Z2194 u44 44) u171 171),Z3327,Z4163⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2399,Z3919,(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨Z185,Z1756,Z2765,Z4026⟩,⟨Z647,(R u37 Z1969 37),(R u60 (R u57 Z3001 57) 60),Z4102⟩,⟨(R u85 Z1062 85),Z2262,Z3525,(R u85 Z1062 85)⟩,⟨Z1515,Z2427,Z3936,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1559,(R Z2615 u179 179),Z3960⟩,⟨Z472,Z1813,Z2815,Z4048⟩,⟨(R u80 Z817 80),Z2030,Z3211,Z4125⟩,⟨(R u85 Z1167 85),Z2344,Z3756,(R u85 Z1167 85)⟩⟩,⟨⟨Z87,(R Z1605 u91 91),(R u60 Z2656 60),Z3979⟩,⟨Z510,(R u101 Z1889 101),Z2862,Z4065⟩,⟨Z921,(R u57 Z2074 57),Z3299,Z4144⟩,⟨Z1227,Z2382,Z3905,Z1227⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1698 65) 101),(R Z2694 u124 124),Z4009⟩,⟨Z556,(R u37 Z1913 37),(R u57 Z2923 57),Z4084⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2217 u105 105) u123 123),Z3424,(R (R Z988 u81 81) u91 91)⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2409,(R Z3924 u91 91),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨(R Z297 u69 69),Z1771,Z2770,Z4030⟩,⟨(R Z666 u69 69),(R u101 Z1986 101),(R u57 Z3011 57),Z4106⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2272 u124 124),Z3613,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1521,Z2435,Z3941,Z1521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1566,(R (R Z2641 u113 113) u123 123),(R Z3965 u91 91)⟩,⟨Z478,(R (R Z1839 u44 44) u164 164),Z2829,(R Z4052 u91 91)⟩,⟨(R u80 Z822 80),Z2043,(R (R Z3234 u64 64) u191 191),Z4131⟩,⟨Z1182,Z2348,Z3825,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u80 Z1640 80),(R u60 Z2662 60),(R Z3985 u91 91)⟩,⟨Z521,(R u101 Z1894 101),(R (R Z2885 u64 64) u184 184),Z4069⟩,⟨Z925,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3306,Z4150⟩,⟨Z1288,Z2387,Z3909,Z1288⟩⟩,⟨⟨Z175,Z1727,(R u37 (R u21 Z2710 21) 37),(R Z4018 u91 91)⟩,⟨(R u80 Z592 80),(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4088⟩,⟨(R Z1037 u92 92),(R (R Z2222 u105 105) u123 123),Z3488,(R Z1037 u92 92)⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2415,Z3928,(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨Z363,Z1785,Z2791,Z4035⟩,⟨Z724,(R u101 Z1998 101),(R u57 Z3106 57),Z4112⟩,⟨(R u21 Z1083 21),(R (R Z2325 u105 105) u125 125),Z3645,(R u21 Z1083 21)⟩,⟨Z1536,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3946,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1574,(R Z2645 u123 123),Z3970⟩,⟨Z489,Z1847,Z2839,(R Z4056 u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2049,(R (R Z3259 u123 123) u125 125),Z4135⟩,⟨Z1216,Z2358,Z3895,Z1216⟩⟩,⟨⟨(R u65 Z126 65),(R u80 Z1652 80),Z2677,Z3993⟩,⟨Z532,(R u101 Z1901 101),Z2906,Z4073⟩,⟨(R Z932 u81 81),Z2170,Z3319,Z4158⟩,⟨(R (R Z1335 u89 89) u92 92),Z2391,Z3914,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z181,Z1749,(R u101 (R u85 Z2736 85) 101),Z4022⟩,⟨(R u80 Z604 80),(R u101 Z1939 101),(R u122 (R u121 Z2980 121) 122),Z4094⟩,⟨(R Z1041 u92 92),Z2254,Z3501,(R Z1041 u92 92)⟩,⟨Z1500,Z2421,Z3932,Z1500⟩⟩,⟨⟨(R u65 Z434 65),Z1797,Z2795,Z4039⟩,⟨(R u80 Z808 80),Z2016,(R u57 Z3118 57),Z4116⟩,⟨(R u21 Z1131 21),Z2333,Z3665,(R u21 Z1131 21)⟩,⟨Z1541,Z2541,Z3951,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1550,(R (R Z2567 u58 58) u178 178),Z3956⟩,⟨Z463,Z1809,Z2812,Z4044⟩,⟨(R u80 Z814 80),Z2025,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4122⟩,⟨(R u85 Z1156 85),Z2341,Z3690,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1589,(R u60 Z2652 60),Z3975⟩,⟨Z501,Z1869,Z2855,(R Z4061 u91 91)⟩,⟨Z896,Z2059,Z3293,Z4141⟩,⟨Z1223,Z2378,Z3901,Z1223⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z2686,Z4003⟩,⟨Z545,(R u37 Z1908 37),Z2911,Z4080⟩,⟨Z968,(R (R Z2195 u44 44) u171 171),Z3328,Z4164⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2400,Z3920,(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨Z186,Z1763,Z2766,Z4027⟩,⟨Z648,(R u37 Z1970 37),(R u60 (R u57 Z3002 57) 60),Z4103⟩,⟨(R u85 Z1066 85),Z2264,Z3598,(R u85 Z1066 85)⟩,⟨Z1516,Z2430,Z3938,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1560,(R Z2616 u179 179),Z3961⟩,⟨Z474,Z1814,Z2823,Z4049⟩,⟨(R u80 Z819 80),Z2031,Z3226,Z4127⟩,⟨(R u85 Z1168 85),Z2345,Z3810,(R u85 Z1168 85)⟩⟩,⟨⟨Z88,Z1606,(R u60 Z2658 60),Z3980⟩,⟨Z512,(R u101 Z1890 101),(R (R Z2880 u64 64) u184 184),Z4066⟩,⟨Z922,Z2117,Z3300,Z4147⟩,⟨Z1228,Z2383,Z3906,Z1228⟩⟩,⟨⟨Z159,Z1712,(R Z2695 u124 124),Z4013⟩,⟨(R Z559 u91 91),(R u101 Z1932 101),(R u57 Z2924 57),Z4085⟩,⟨Z989,(R Z2218 u105 105),Z3425,Z989⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2411,Z3925,(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z335,Z1773,Z2771,Z4032⟩,⟨(R Z668 u69 69),(R u101 Z1987 101),(R u57 Z3012 57),Z4107⟩,⟨Z1076,(R Z2275 u124 124),Z3632,Z1076⟩,⟨Z1527,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3943,Z1527⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1569,(R (R Z2642 u113 113) u123 123),Z3966⟩,⟨Z479,(R (R Z1842 u44 44) u164 164),Z2830,(R Z4053 u91 91)⟩,⟨(R u80 Z823 80),Z2044,(R (R Z3235 u64 64) u191 191),Z4132⟩,⟨Z1196,Z2349,Z3854,Z1196⟩⟩,⟨⟨(R u65 Z116 65),(R u80 Z1642 80),(R u60 Z2664 60),Z3987⟩,⟨Z522,(R u101 Z1895 101),Z2886,Z4070⟩,⟨Z926,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3310,Z4153⟩,⟨Z1305,Z2388,Z3910,Z1305⟩⟩,⟨⟨Z176,Z1729,(R u37 (R u21 Z2716 21) 37),Z4019⟩,⟨Z593,(R u101 Z1936 101),(R u122 (R u121 Z2977 121) 122),Z4090⟩,⟨Z1038,Z2250,Z3491,Z1038⟩,⟨(R u21 Z1449 21),Z2416,Z3929,(R u21 Z1449 21)⟩⟩,⟨⟨Z402,Z1787,Z2792,Z4036⟩,⟨(R (R Z748 u16 16) u143 143),(R u101 Z2000 101),(R u57 Z3111 57),Z4113⟩,⟨(R u21 Z1085 21),Z2329,Z3651,(R u21 Z1085 21)⟩,⟨Z1537,(R u80 Z2476 80),Z3947,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1582,(R (R Z2646 u113 113) u123 123),Z3971⟩,⟨Z497,Z1865,Z2840,(R Z4057 u91 91)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2050,(R (R Z3260 u123 123) u125 125),Z4136⟩,⟨Z1217,Z2365,Z3896,Z1217⟩⟩,⟨⟨(R u65 Z128 65),(R Z1654 u92 92),Z2679,Z3995⟩,⟨Z533,(R u101 (R Z1904 u69 69) 101),Z2907,Z4074⟩,⟨Z936,(R (R Z2191 u44 44) u171 171),Z3321,Z4159⟩,⟨(R u28 Z1346 28),Z2392,Z3916,(R u28 Z1346 28)⟩⟩,⟨⟨Z182,Z1750,(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨(R u80 Z609 80),(R u37 Z1959 37),(R u122 (R u121 Z2981 121) 122),Z4096⟩,⟨(R u21 Z1049 21),Z2256,Z3517,(R u21 Z1049 21)⟩,⟨Z1510,Z2424,Z3933,Z1510⟩⟩,⟨⟨(R u65 Z437 65),Z1799,Z2799,Z4040⟩,⟨(R u80 Z809 80),Z2017,Z3158,Z4117⟩,⟨(R u21 Z1133 21),Z2335,Z3666,(R u21 Z1133 21)⟩,⟨Z1542,Z2553,Z3952,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1553,(R Z2590 u113 113),Z3957⟩,⟨Z466,Z1810,Z2813,Z4045⟩,⟨(R u80 Z815 80),Z2028,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4123⟩,⟨(R u85 Z1159 85),Z2342,Z3746,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1595,Z2653,Z3976⟩,⟨Z502,Z1870,Z2856,(R Z4063 u91 91)⟩,⟨Z904,(R u57 Z2067 57),Z3294,Z4142⟩,⟨Z1225,Z2380,(R Z3902 u91 91),Z1225⟩⟩,⟨⟨Z146,(R u37 (R u1 Z1678 1) 37),Z2689,Z4005⟩,⟨Z547,(R u37 Z1910 37),(R u57 Z2919 57),Z4081⟩,⟨Z969,Z2203,Z3412,Z969⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2401,Z3922,(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨Z187,Z1765,Z2767,Z4028⟩,⟨Z656,(R u37 Z1972 37),(R u60 (R u57 Z3003 57) 60),Z4104⟩,⟨(R u85 Z1068 85),Z2267,Z3604,(R u85 Z1068 85)⟩,⟨Z1519,Z2432,Z3939,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1562,(R Z2618 u179 179),Z3963⟩,⟨Z475,Z1818,Z2824,(R Z4050 u91 91)⟩,⟨(R u80 Z820 80),Z2034,(R (R Z3232 u64 64) u191 191),Z4128⟩,⟨(R u85 Z1170 85),Z2346,Z3820,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2659,Z3981⟩,⟨Z516,(R u101 Z1891 101),(R (R Z2881 u64 64) u184 184),Z4067⟩,⟨Z923,Z2135,Z3304,Z4148⟩,⟨Z1232,Z2385,Z3907,Z1232⟩⟩,⟨⟨Z160,Z1723,(R Z2697 u124 124),Z4015⟩,⟨Z565,(R u101 Z1933 101),(R u57 Z2925 57),Z4086⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3430,Z1022⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2413,Z3926,(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨(R Z350 u69 69),Z1774,Z2777,Z4033⟩,⟨Z671,(R u101 Z1995 101),(R u57 Z3014 57),Z4109⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3635,(R u21 Z1077 21)⟩,⟨Z1530,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3944,Z1530⟩⟩⟩,⟨⟨⟨Z35,Z1571,(R Z2643 u113 113),Z3968⟩,⟨Z480,(R (R Z1843 u44 44) u164 164),Z2837,(R Z4054 u91 91)⟩,⟨(R u80 Z825 80),Z2045,(R (R Z3236 u64 64) u191 191),Z4133⟩,⟨Z1213,Z2353,Z3866,Z1213⟩⟩,⟨⟨(R u65 Z117 65),(R u80 Z1646 80),(R u60 Z2665 60),Z3989⟩,⟨Z525,(R u101 Z1896 101),Z2888,Z4071⟩,⟨Z927,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317,Z4154⟩,⟨(R (R Z1313 u58 58) u154 154),Z2389,Z3911,(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨Z177,Z1732,(R u37 (R u21 Z2719 21) 37),Z4020⟩,⟨(R u80 Z596 80),(R u101 Z1937 101),(R u122 (R u121 Z2978 121) 122),Z4092⟩,⟨(R Z1039 u92 92),Z2251,Z3495,(R Z1039 u92 92)⟩,⟨(R u85 Z1475 85),Z2417,Z3930,(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1788,Z2793,Z4037⟩,⟨(R u80 Z804 80),Z2009,(R u57 Z3112 57),Z4114⟩,⟨(R u85 Z1109 85),Z2330,Z3661,(R u85 Z1109 85)⟩,⟨Z1538,Z2482,Z3949,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1583,Z2647,Z3972⟩,⟨Z498,Z1866,Z2841,(R Z4058 u91 91)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,(R Z3261 u125 125),Z4137⟩,⟨Z1219,Z2366,Z3897,Z1219⟩⟩,⟨⟨(R u65 Z129 65),Z1659,Z2680,Z3997⟩,⟨Z539,Z1905,Z2908,Z4075⟩,⟨Z945,(R (R Z2192 u44 44) u171 171),Z3322,Z4160⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2395,Z3917,(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨Z183,Z1753,Z2753,Z4024⟩,⟨(R Z615 u92 92),(R u37 Z1960 37),(R u122 (R u121 Z2982 121) 122),Z4099⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2258,Z3521,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1513,Z2425,Z3934,Z1513⟩⟩,⟨⟨(R u65 Z443 65),Z1800,Z2804,Z4041⟩,⟨(R u80 Z810 80),Z2019,Z3178,Z4118⟩,⟨(R u21 Z1140 21),Z2336,Z3668,(R u21 Z1140 21)⟩,⟨Z1543,(R (R Z2562 u58 58) u178 178),Z3953,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1557,Z2594,Z3959⟩,⟨Z469,Z1811,Z2814,Z4046⟩,⟨(R u80 Z816 80),Z2029,(R Z3208 u125 125),Z4124⟩,⟨(R u85 Z1166 85),Z2343,Z3752,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1600 u91 91),(R u60 Z2655 60),Z3977⟩,⟨Z507,(R u37 (R Z1888 u5 5) 37),Z2859,(R Z4064 u91 91)⟩,⟨Z920,(R u57 Z2070 57),Z3298,Z4143⟩,⟨Z1226,Z2381,Z3903,Z1226⟩⟩,⟨⟨Z150,(R u101 (R u65 Z1692 65) 101),Z2692,Z4006⟩,⟨Z551,(R u37 Z1911 37),(R u57 Z2921 57),Z4082⟩,⟨Z972,Z2214,Z3415,Z972⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2404,Z3923,(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨Z189,Z1770,Z2768,Z4029⟩,⟨(R Z665 u69 69),(R u101 Z1985 101),(R u57 Z3010 57),Z4105⟩,⟨(R u85 Z1073 85),(R Z2270 u124 124),Z3611,(R u85 Z1073 85)⟩,⟨Z1520,Z2434,Z3940,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1563,(R Z2619 u179 179),Z3964⟩,⟨Z477,Z1819,Z2826,(R Z4051 u91 91)⟩,⟨(R u80 Z821 80),Z2042,(R (R Z3233 u64 64) u191 191),Z4129⟩,⟨(R u85 Z1171 85),Z2347,Z3823,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u80 Z1635 80),(R u60 Z2661 60),Z3983⟩,⟨Z519,(R u101 Z1892 101),(R (R Z2884 u64 64) u184 184),Z4068⟩,⟨Z924,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3305,Z4149⟩,⟨(R u57 Z1239 57),Z2386,Z3908,(R u57 Z1239 57)⟩⟩,⟨⟨Z172,Z1726,Z2700,Z4017⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R u101 Z1934 101),(R u57 Z2926 57),Z4087⟩,⟨(R Z1036 u92 92),(R (R Z2220 u105 105) u123 123),Z3449,(R Z1036 u92 92)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2414,Z3927,(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨(R Z352 u69 69),Z1782,Z2790,(R Z4034 u91 91)⟩,⟨(R u80 Z698 80),(R u101 Z1996 101),(R u57 Z3015 57),Z4110⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3644,(R u21 Z1081 21)⟩,⟨Z1532,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3945 u91 91),Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1572,(R (R Z2644 u113 113) u123 123),Z3969⟩,⟨Z488,(R (R Z1844 u44 44) u164 164),Z2838,(R Z4055 u91 91)⟩,⟨(R u80 Z827 80),Z2048,(R (R Z3258 u123 123) u125 125),Z4134⟩,⟨Z1215,Z2356,Z3868,Z1215⟩⟩,⟨⟨(R u65 Z118 65),(R u80 Z1648 80),(R u60 Z2667 60),Z3990⟩,⟨Z531,(R u101 Z1898 101),Z2895,Z4072⟩,⟨Z929,(R Z2165 u105 105),Z3318,Z4155⟩,⟨Z1331,Z2390,Z3913,Z1331⟩⟩,⟨⟨Z178,Z1735,(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨(R u80 Z602 80),(R u101 Z1938 101),(R u122 (R u121 Z2979 121) 122),Z4093⟩,⟨(R Z1040 u92 92),Z2253,Z3500,(R Z1040 u92 92)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2420,Z3931,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u1 Z420 1),Z1796,Z2794,Z4038⟩,⟨(R u80 Z806 80),Z2011,(R u57 Z3117 57),Z4115⟩,⟨(R u85 Z1110 85),Z2332,Z3663,(R u85 Z1110 85)⟩,⟨Z1539,(R u57 Z2490 57),Z3950,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1587,Z2648,Z3973⟩,⟨Z499,Z1867,Z2849,(R Z4059 u91 91)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2054,(R (R Z3263 u123 123) u125 125),Z4139⟩,⟨Z1221,Z2369,Z3898,Z1221⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1666 1) 37),Z2683,Z3999⟩,⟨Z542,(R u37 Z1906 37),Z2909,Z4077⟩,⟨Z954,(R (R Z2193 u44 44) u171 171),Z3325,Z4161⟩,⟨(R u28 Z1400 28),Z2398,Z3918,(R u28 Z1400 28)⟩⟩,⟨⟨Z184,Z1754,Z2764,Z4025⟩,⟨(R Z643 u5 5),(R u37 Z1961 37),(R u60 (R u57 Z3000 57) 60),Z4100⟩,⟨(R u85 Z1060 85),Z2260,Z3524,(R u85 Z1060 85)⟩,⟨Z1514,Z2426,Z3935,Z1514⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1801,Z2806,Z4042⟩,⟨(R u80 Z811 80),Z2020,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4119⟩,⟨(R u21 Z1142 21),Z2339,Z3670,(R u21 Z1142 21)⟩,⟨Z1545,(R (R Z2563 u58 58) u178 178),Z3954,Z1545⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
