import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2675448 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040583343) (lf 53332555767837) (lf 3326251)) (node (lf 82209907429036952849072140) (lf 31339772813353) (lf 1892455) (lf 3391845)) (node (lf 84628054252200188107194376) (lf 1581121) (lf 679987) (lf 125354795368476)) (node (lf 1368103) (lf 5704933395) (lf 14093861976347205419070) (lf 138555109113976))) (node (node (lf 13221568645) (lf 106114751766673) (lf 139103053652125) (lf 3178813)) (node (lf 15944596496389) (lf 4228358203) (lf 57731273498665) (lf 3482023)) (node (lf 33537051025429) (lf 125908377247941) (lf 8389566517) (lf 98967321215016)) (node (lf 22542605918217) (lf 121510599237781) (lf 3416479) (lf 22542605918217))) (node (node (lf 10134610055) (lf 837769598330101906) (lf 123710025162911) (lf 3227975)) (node (lf 117108257235077) (lf 106115557187765) (lf 16980484325) (lf 3441021)) (node (lf 35736342749213) (lf 6241787981) (lf 16712130743) (lf 138550545711156)) (node (lf 1433773) (lf 53332287348821) (lf 3408153) (lf 1433773))) (node (node (lf 918828891648401540) (lf 30239992635415) (lf 194620404039779) (lf 3359063)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 15906709681) (lf 1245208)) (node (lf 55528357437477) (lf 14966989007) (lf 16980599003) (lf 1835104)) (node (lf 15906250925) (lf 136904298930329) (lf 3326245) (lf 15906250925)))) (node (node (node (lf 1106053) (lf 26941189333009) (lf 105181121531399715726917660) (lf 3375413)) (node (lf 1543675923) (lf 35737953558553) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 118757524684936) (lf 106115691421873) (lf 2023635) (lf 92369580261406)) (node (lf 56628540153895) (lf 14698586323) (lf 991329) (lf 56628540153895))) (node (node (lf 13221666949) (lf 12953460905) (lf 53332690001999) (lf 3162431)) (node (lf 46730922074117) (lf 3959840795) (lf 136904835916005) (lf 3539315)) (node (lf 85835946946058649289785356) (lf 56630687948871) (lf 2023543) (lf 117659019165736)) (node (lf 89464347826477860678582308) (lf 972894631594852500) (lf 3178761) (lf 89464347826477860678582308))) (node (node (lf 22541666164743) (lf 93091568025198314593337380) (lf 1004422578034032798) (lf 3195211)) (node (lf 1237015) (lf 139100906021021) (lf 139104127590605) (lf 3539327)) (node (lf 53328528793625) (lf 7315628109) (lf 113643491687329514818043960) (lf 125356540198966)) (node (lf 1417261) (lf 53332287348761) (lf 3375389) (lf 1417261))) (node (node (lf 87420906365063) (lf 93696104730989123407855638) (lf 57731139018789) (lf 3359067)) (node (lf 100615985504407) (lf 4228341815) (lf 130857723101360) (lf 125354526933016)) (node (lf 55528894341157) (lf 1712209) (lf 114852565098911132447113276) (lf 2064508)) (node (lf 1433647) (lf 1794139) (lf 3309863) (lf 1433647)))) (node (node (node (lf 1089541) (lf 11215908654132681342992) (lf 139103053766813) (lf 3506485)) (node (lf 82814444134824463330082835) (lf 35737953542185) (lf 128108608413863) (lf 3457383)) (node (lf 50029859676187) (lf 106115624304816) (lf 2056371) (lf 1294366)) (node (lf 10847144912193109417990) (lf 51132995510293) (lf 3187075) (lf 10847144912193109417990))) (node (node (lf 4764803079) (lf 3691421747) (lf 6510338079) (lf 3440961)) (node (lf 46732801187861) (lf 1548349) (lf 16712016101) (lf 3449251)) (node (lf 990895282651873428) (lf 117661570228358) (lf 974951) (lf 136350717116456)) (node (lf 792726454291169416) (lf 52232641372183) (lf 3244303) (lf 792726454291169416))) (node (node (lf 9739988966106397196292) (lf 103915996881045) (lf 106389051217826615441096736) (lf 3342667)) (node (lf 47830836387863) (lf 106115557073053) (lf 7449927759) (lf 136349106503696)) (node (lf 53328528777241) (lf 13758931085) (lf 16712007896) (lf 1572928)) (node (lf 4094009381) (lf 123709622509781) (lf 3178785) (lf 4094009381))) (node (node (lf 96217938911367) (lf 105015642742935) (lf 107598678076773038304034852) (lf 3318163)) (node (lf 1253401) (lf 106115691405495) (lf 958547) (lf 86871887822876)) (node (lf 125905692598437) (lf 14027448465) (lf 139104999932092) (lf 136353804124246)) (node (lf 4228243495) (lf 8255135771) (lf 3424553) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 12953460911) (lf 139103322218701) (lf 3473719)) (node (lf 29138736029715) (lf 66524279119897) (lf 9076843046387410583718) (lf 3342701)) (node (lf 102815008792731) (lf 55531042086981) (lf 8121131093) (lf 125354929586206)) (node (lf 819750800968704134) (lf 102762974708232082422267924) (lf 3260675) (lf 819750800968704134))) (node (node (lf 4765048839) (lf 3691405331) (lf 6376054815) (lf 3260741)) (node (lf 117108257235091) (lf 33538661785629) (lf 1941613) (lf 3187075)) (node (lf 855771350710796430) (lf 1794253) (lf 7986798647) (lf 123157382692916)) (node (lf 385069) (lf 103367511405016791359471638) (lf 3178773) (lf 385069))) (node (node (lf 92919001325701) (lf 846776247694688404) (lf 123709958062288) (lf 3424597)) (node (lf 47830836371475) (lf 139100905971869) (lf 16040911023) (lf 92369177608216)) (node (lf 87046201075363972919820312) (lf 7449731143) (lf 8389615675) (lf 136352327729216)) (node (lf 7315234829) (lf 136903762043033) (lf 3178789) (lf 7315234829))) (node (node (lf 927837190414786694) (lf 1107986125593821334) (lf 1062977070778040516) (lf 3162467)) (node (lf 84626873552489231146975240) (lf 106115691307167) (lf 1007699) (lf 105563585773596)) (node (lf 125906229436549) (lf 15101206673) (lf 909375) (lf 138553498501216)) (node (lf 12819243183) (lf 53332555817045) (lf 3195179) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 8781505959783715618958) (lf 68725718556749) (lf 3522861)) (node (lf 936845489248256136) (lf 31339772813337) (lf 61029808365639) (lf 3424613)) (node (lf 119307280507029) (lf 35738356260897) (lf 111830139851395718072385586) (lf 126454307012636)) (node (lf 30239724216359) (lf 5839151123) (lf 1024121) (lf 30239724216359))) (node (node (lf 11074117765) (lf 12953460909) (lf 1826911) (lf 3244349)) (node (lf 29139004497941) (lf 4094124083) (lf 66527500754985) (lf 3359091)) (node (lf 51131384569883) (lf 116561924366468) (lf 7852564565) (lf 100066832859176)) (node (lf 57727112241189) (lf 119311307415701) (lf 3514795) (lf 57727112241189))) (node (node (lf 11208351879) (lf 1482805) (lf 123710025097375) (lf 3293511)) (node (lf 117110136316053) (lf 106115557187741) (lf 16980484301) (lf 3359103)) (node (lf 53328528793629) (lf 6241755205) (lf 16577781943) (lf 105565330604086)) (node (lf 1532077) (lf 66526426882133) (lf 3490073) (lf 1532077))) (node (node (lf 918828892453707908) (lf 34638307581975) (lf 15504023779) (lf 3408215)) (node (lf 87421443301523) (lf 35738356211743) (lf 15906513073) (lf 116558433779736)) (node (lf 29139809902597) (lf 16040845519) (lf 16980598971) (lf 1867876)) (node (lf 12684992677) (lf 1008925627905638552) (lf 3162407) (lf 12684992677)))) (node (node (node (lf 1204357) (lf 35737416605737) (lf 123709890978005) (lf 3391797)) (node (lf 3422724115) (lf 31339772715033) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 118757524668552) (lf 106115624304816) (lf 2023603) (lf 98966650126366)) (node (lf 56627600613383) (lf 14698602707) (lf 991297) (lf 56627600613383))) (node (node (lf 13221798021) (lf 12953460881) (lf 6510338135) (lf 3350935)) (node (lf 46732801155093) (lf 8254873627) (lf 16712016103) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 8121147495) (lf 123156577386536)) (node (lf 89464347826474012186542088) (lf 990909030104334484) (lf 3227913) (lf 89464347826474012186542088))) (node (node (lf 22541129293829) (lf 93091568025198314593337364) (lf 1843297) (lf 3244363)) (node (lf 30238247673875) (lf 106115557138605) (lf 139104127590573) (lf 100065222246416)) (node (lf 35736342749201) (lf 15906513101) (lf 136905708339416) (lf 126456051843126)) (node (lf 3288703013) (lf 66526426882073) (lf 3490077) (lf 3288703013))) (node (node (lf 96216999387271) (lf 93696104703966975552176150) (lf 107598678076773038304280644) (lf 3178845)) (node (lf 100615582834823) (lf 4228309039) (lf 130857454665904) (lf 126454038577176)) (node (lf 55528894275589) (lf 1513262256791076940) (lf 139104127525053) (lf 117661971955796)) (node (lf 3288719399) (lf 6376104027) (lf 3326247) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 123709890928845) (lf 3522869)) (node (lf 10134659219) (lf 35737953542169) (lf 9076870068535266394310) (lf 3539303)) (node (lf 10404368998033204142098) (lf 12953567408) (lf 1126035161941164210) (lf 116558836432926)) (node (lf 100617059377319) (lf 102762974726248130400632900) (lf 3195139) (lf 100617059377319))) (node (node (lf 4764852231) (lf 3959857203) (lf 6376087639) (lf 3547567)) (node (lf 46732801122309) (lf 33539064504349) (lf 15638241449) (lf 3473785)) (node (lf 990895282651824268) (lf 647245) (lf 974935) (lf 100067638165556)) (node (lf 1044931881915957412) (lf 103367511432038939215151174) (lf 3326223) (lf 1044931881915957412))) (node (node (lf 9740061023700435124228) (lf 103366241173668) (lf 1013431976714764496) (lf 3178833)) (node (lf 30238247673863) (lf 139101174472877) (lf 7449927727) (lf 138548129792016)) (node (lf 35736342732817) (lf 1695823) (lf 2056315) (lf 123158187999296)) (node (lf 3020201997) (lf 136903762043093) (lf 3211553) (lf 3020201997))) (node (node (lf 113810124955783) (lf 855784546461073558) (lf 130307766132933) (lf 3490145)) (node (lf 18143619768341) (lf 106115691405471) (lf 958515) (lf 92369446043676)) (node (lf 125906229469349) (lf 15101206733) (lf 139104060407996) (lf 138552827412566)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 3457321) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 11879702673) (lf 139103322218653) (lf 3506487)) (node (lf 46730922074131) (lf 35737953443865) (lf 9076870068535266164902) (lf 3211631)) (node (lf 120407194837147) (lf 55531042021381) (lf 8121131061) (lf 126454441230366)) (node (lf 1035927981531660455) (lf 102762974726246480931749908) (lf 3293443) (lf 1035927981531660455))) (node (node (lf 10134560903) (lf 11289668611578937106450) (lf 123710025195735) (lf 3293509)) (node (lf 99516339658901) (lf 68723570810909) (lf 68726792429645) (lf 3219847)) (node (lf 999903581552427150) (lf 14631420108) (lf 7986667575) (lf 125356405981236)) (node (lf 483373) (lf 103367511432038939215052822) (lf 3211543) (lf 483373))) (node (node (lf 684626317392527492) (lf 103366241058964) (lf 123709823844560) (lf 3473749)) (node (lf 47832446984211) (lf 139100905906333) (lf 16040714415) (lf 98966247473176)) (node (lf 87046201075363972919787536) (lf 5302181903) (lf 1007707) (lf 138551351017536)) (node (lf 90673421238059478307602444) (lf 136904298930389) (lf 3195173) (lf 90673421238059478307602444))) (node (node (lf 927837191354310790) (lf 1107989974220062870) (lf 1062977070778040484) (lf 3309923)) (node (lf 84628054252200188107210772) (lf 105015911309471) (lf 1007667) (lf 1277980)) (node (lf 810742502202318980) (lf 1728595) (lf 8255299679) (lf 126459138850916)) (node (lf 12819226791) (lf 68725718605909) (lf 3244331) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 51132995575837) (lf 3178801)) (node (lf 936845489248239752) (lf 66524279136309) (lf 56631493189671) (lf 3457381)) (node (lf 84122707067016) (lf 4362477601) (lf 2056439) (lf 136349911810076)) (node (lf 56628003282983) (lf 6107586579) (lf 1024097) (lf 56628003282983))) (node (node (lf 13221601413) (lf 11879686289) (lf 53332690034775) (lf 3277117)) (node (lf 46731190542357) (lf 8254890043) (lf 66527500738601) (lf 3391859)) (node (lf 33537319477269) (lf 125358017388676) (lf 7852564533) (lf 105564391079976)) (node (lf 26940786663433) (lf 990910679573217476) (lf 3547567) (lf 26940786663433))) (node (node (lf 11208417415) (lf 33538661720085) (lf 122610245099679) (lf 3342663)) (node (lf 99516339626117) (lf 139101174472891) (lf 16980484269) (lf 3383707)) (node (lf 18144022437905) (lf 7315497029) (lf 1117028512710705334) (lf 1490998)) (node (lf 1532079) (lf 48934106603545) (lf 3522841) (lf 1532079))) (node (node (lf 9961593105863934074886) (lf 93694038668630720082395158) (lf 1876069) (lf 3490135)) (node (lf 100615582834835) (lf 4362592311) (lf 130857723298000) (lf 117657945423896)) (node (lf 55528894308389) (lf 14966972559) (lf 2072701) (lf 1884262)) (node (lf 11611185293) (lf 1117012018962530456) (lf 3211559) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 139103322218715) (lf 3424565)) (node (lf 3422740499) (lf 66524279136297) (lf 108203214755541699262988326) (lf 3408231)) (node (lf 17044376608787) (lf 106115624304816) (lf 2056419) (lf 100066161770526)) (node (lf 56628540137479) (lf 1744981) (lf 794689) (lf 56628540137479))) (node (node (lf 1543577607) (lf 7084346957107568115856) (lf 53332690001951) (lf 3375425)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 15638257833) (lf 3375481)) (node (lf 85837127663781805736280076) (lf 1468229558850871302) (lf 8121147479) (lf 125355600674856)) (node (lf 89464347826477860678582280) (lf 1761367) (lf 3326217) (lf 89464347826477860678582280))) (node (node (lf 22541666164741) (lf 93091568007182266614972436) (lf 6510338141) (lf 3260747)) (node (lf 47830433718291) (lf 106115557138589) (lf 1135037413527748780) (lf 105562780467216)) (node (lf 18143888220177) (lf 14832738501) (lf 16712122600) (lf 136351656640566)) (node (lf 4094042157) (lf 53332287332377) (lf 3522845) (lf 4094042157))) (node (node (lf 96217938927759) (lf 93696104730989123407757334) (lf 107598678076773038304280612) (lf 3277149)) (node (lf 118209782145171) (lf 4228309023) (lf 129757943038128) (lf 136349643374616)) (node (lf 10773348923201055662084) (lf 15101206735) (lf 139105000063196) (lf 123159530176596)) (node (lf 4228259887) (lf 8255152219) (lf 3375401) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 11879702697) (lf 139103322218709) (lf 3359031)) (node (lf 7748434236364146507923) (lf 31339638497305) (lf 9076870068535266394278) (lf 3178861)) (node (lf 10404369013426501148690) (lf 12953551024) (lf 8389599349) (lf 117658348077086)) (node (lf 127005338443943) (lf 102762089264516544363790356) (lf 3227907) (lf 127005338443943))) (node (node (lf 2617434119) (lf 3557187603) (lf 6376054863) (lf 3178821)) (node (lf 83417800140907063963435012) (lf 35738221977645) (lf 136904835899561) (lf 3506553)) (node (lf 86441664369572614550798358) (lf 745551) (lf 974903) (lf 105565196386356)) (node (lf 8560081976655523119240) (lf 103366625961301253300994070) (lf 3522833) (lf 8560081976655523119240))) (node (node (lf 84122371432583) (lf 103366241173652) (lf 123709958095064) (lf 3375445)) (node (lf 47830433718279) (lf 139101174472861) (lf 1648378493358686254) (lf 85772107743256)) (node (lf 35736342700049) (lf 5436465223) (lf 1024123) (lf 125357211287616)) (node (lf 4094009357) (lf 136904298930391) (lf 3244321) (lf 4094009357))) (node (node (lf 113811198828687) (lf 1107989974220161190) (lf 130307766132901) (lf 3514795)) (node (lf 13745439023113) (lf 106115691372719) (lf 974931) (lf 98966515908636)) (node (lf 99517413499013) (lf 123709085556881) (lf 1007727) (lf 125359358771296)) (node (lf 7449468943) (lf 9224371956933029675162) (lf 3522857) (lf 7449468943)))) (node (node (node (lf 4630814725) (lf 106114751766697) (lf 139103053717709) (lf 3522871)) (node (lf 46731190509587) (lf 66524816023593) (lf 1908841) (lf 3285391)) (node (lf 981886983818403986) (lf 1459212463857246212) (lf 8389566565) (lf 136350046027806)) (node (lf 1035923583082487942) (lf 102762974726248130400518164) (lf 3326211) (lf 1035923583082487942))) (node (node (lf 11208302727) (lf 12282405043) (lf 123710025195679) (lf 3342661)) (node (lf 117108525703317) (lf 68723570745373) (lf 68726792429613) (lf 3375485)) (node (lf 18144022470681) (lf 1679437) (lf 16712130791) (lf 126455917625396)) (node (lf 483375) (lf 9076798001593970114710) (lf 3277079) (lf 483375))) (node (node (lf 24740957921293) (lf 1499191) (lf 1859683) (lf 3490133)) (node (lf 47832447049751) (lf 7084401006900703232156) (lf 131407076245678) (lf 100065759117336)) (node (lf 1351717) (lf 7449862223) (lf 1007675) (lf 1736788)) (node (lf 11879686309) (lf 123709622493337) (lf 3227941) (lf 11879686309))) (node (node (lf 82208726765350394861289480) (lf 9076653868811560468630) (lf 1044961022799544484) (lf 3342691)) (node (lf 84628054252196339615170568) (lf 105015642808479) (lf 811091) (lf 116558702215196)) (node (lf 1026915284316102788) (lf 5839167571) (lf 8255168575) (lf 136354877866086)) (node (lf 11745419407) (lf 51133398294557) (lf 3260715) (lf 11745419407))))) (node (node (node (node (lf 141838207991812) (lf 35737416622121) (lf 68725718556701) (lf 3309875)) (node (lf 1204243) (lf 35737953558569) (lf 61029808136231) (lf 3506533)) (node (lf 118757524684948) (lf 96716463925156082222497824) (lf 2023651) (lf 138548935098396)) (node (lf 30239321546759) (lf 14430150867) (lf 1024065) (lf 30239321546759))) (node (node (lf 11074183301) (lf 106114751733905) (lf 6510338139) (lf 3309885)) (node (lf 29138736029701) (lf 4228341811) (lf 15638257893) (lf 3506547)) (node (lf 51131384602653) (lf 1630279) (lf 7852433461) (lf 1376296)) (node (lf 57727112224777) (lf 990910679573217428) (lf 3383707) (lf 57727112224777))) (node (node (lf 1122313) (lf 93089501971846011145191444) (lf 122609976598687) (lf 3162443)) (node (lf 7822122132367603810436) (lf 139100906021045) (lf 15906480301) (lf 3441023)) (node (lf 35736342749209) (lf 5167947789) (lf 2039929) (lf 123157516910646)) (node (lf 12483674284) (lf 66526963769431) (lf 3277083) (lf 12483674284))) (node (node (lf 9961593105864873598982) (lf 93696104730989123407855654) (lf 55531981545509) (lf 3539287)) (node (lf 87421443301511) (lf 4362592287) (lf 130857723297968) (lf 123155503644696)) (node (lf 55528088969221) (lf 8781650092566125265038) (lf 68726792364093) (lf 2031736)) (node (lf 15906218149) (lf 1117015867454570648) (lf 3260711) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 35737416572945) (lf 139103053766869) (lf 3473717)) (node (lf 5570224147) (lf 66524279136281) (lf 108203214782563847118569510) (lf 3424615)) (node (lf 32437673631771) (lf 12953567420) (lf 2056403) (lf 105563719991326)) (node (lf 10847144907794660253702) (lf 64327403610133) (lf 3162371) (lf 10847144907794660253702))) (node (node (lf 2617319431) (lf 1466419) (lf 6510338127) (lf 3408193)) (node (lf 46731190509573) (lf 16845889723) (lf 136904835915945) (lf 3408249)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 8121147447) (lf 126455112319016)) (node (lf 89464347826477860678565896) (lf 48934106488855) (lf 3211535) (lf 89464347826477860678565896))) (node (node (lf 22541666230281) (lf 93091568025198314593222676) (lf 53332690051105) (lf 3293515)) (node (lf 30238650343447) (lf 139101174472885) (lf 1957999) (lf 1179664)) (node (lf 35736342732825) (lf 15906480325) (lf 16712122584) (lf 138550679928886)) (node (lf 7315267629) (lf 66526426865689) (lf 3490079) (lf 7315267629))) (node (node (lf 113810124972175) (lf 93696104730988573316399126) (lf 107598678058756990325784612) (lf 3342685)) (node (lf 7895918115861830975622) (lf 96111964126363120197550110) (lf 974965) (lf 138548666662936)) (node (lf 10773348927599370608644) (lf 123709085573265) (lf 139105000063164) (lf 136353669906516)) (node (lf 7449485359) (lf 6376087635) (lf 3408169) (lf 7449485359)))) (node (node (node (lf 4630618117) (lf 106114751783057) (lf 123709890928797) (lf 3408183)) (node (lf 1220629) (lf 66524279119913) (lf 8781695141208057757862) (lf 3244397)) (node (lf 87421711769747) (lf 1613893) (lf 8121131109) (lf 123155906297886)) (node (lf 100617059360903) (lf 102762974726248130400632852) (lf 3252619) (lf 100617059360903))) (node (node (lf 4764917767) (lf 3959873587) (lf 52232641437727) (lf 3227973)) (node (lf 99516071190675) (lf 35738221977629) (lf 16712016041) (lf 3539321)) (node (lf 86441664369572614550765582) (lf 181425459019852) (lf 7986798679) (lf 1474612)) (node (lf 1044931881915957384) (lf 103367511432038939215151126) (lf 3490067) (lf 1044931881915957384))) (node (node (lf 92919001325703) (lf 99517749035156) (lf 123709958095056) (lf 3391829)) (node (lf 47832447000599) (lf 139100905971885) (lf 16040911055) (lf 86871619387416)) (node (lf 53328528744465) (lf 6375989319) (lf 8389615707) (lf 126456722931776)) (node (lf 7315365933) (lf 123709622509721) (lf 3326241) (lf 7315365933))) (node (node (lf 927828394321764486) (lf 1107989974220161174) (lf 128108474179749) (lf 3539297)) (node (lf 18143619768329) (lf 106115691372703) (lf 974899) (lf 100066027552796)) (node (lf 125906229502117) (lf 14027432081) (lf 909407) (lf 136354475212896)) (node (lf 11879702695) (lf 1810525) (lf 3162411) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 11879686313) (lf 139103053717661) (lf 3359035)) (node (lf 46732801122323) (lf 66524279021593) (lf 66527500755045) (lf 3342703)) (node (lf 1286173) (lf 1459221259950268420) (lf 8389566549) (lf 138549069316126)) (node (lf 1384489) (lf 121510599237829) (lf 3350935) (lf 1384489))) (node (node (lf 13355786375) (lf 12550840499) (lf 123710025162959) (lf 3211591)) (node (lf 99516071190661) (lf 95509714830349899919622172) (lf 1639378441399271468) (lf 3416479)) (node (lf 18144022470673) (lf 5436448837) (lf 16712130775) (lf 136351522422836)) (node (lf 163831125229612) (lf 1777753) (lf 3375385) (lf 163831125229612))) (node (node (lf 42333143965709) (lf 31339772796967) (lf 6913040483) (lf 3539285)) (node (lf 47832446984199) (lf 9298010295745849426076) (lf 16040960233) (lf 105563317338136)) (node (lf 29140078370853) (lf 14027448519) (lf 8255135803) (lf 1753174)) (node (lf 12685025453) (lf 136903762026649) (lf 3309861) (lf 12685025453))) (node (node (lf 82209907429028706310520840) (lf 35737953558581) (lf 1062975421309026468) (lf 3375461)) (node (lf 84628054252200188107210760) (lf 860289795624386718) (lf 811059) (lf 123155772080156)) (node (lf 1026919682631049348) (lf 6107603027) (lf 7449862207) (lf 138553901154406)) (node (lf 16040452263) (lf 53332555767885) (lf 3309867) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ce139850b04f5 0xeda13dc23d04ed 0x1afc340478386fa 0xeec27a83b48d03) (w 0x149c055824a876b 0xb3412a43bb8462 0x1e1e36286608f0b 0x16fc3c4c6c50c29)) (q (w 0x8c407d82690f17 0x60c133478d8156 0x17ec0b681bf05d6 0x16542c885970bb2) (w 0x5b629a80070b1e 0x1e3e06b83c501f5 0xe9c26080290649 0xe242b0856d074a))) (q (q (w 0x1e4e3c385be8f23 0x14041db4795876e 0x8c4134479789ee 0x2fc007479981ba) (w 0x1b14361479b816e 0x1e76051824a8d87 0x1cea2f3c69d0bcd 0x15b23cfc7410982)) (q (w 0xbe40e347a18a0a 0x154c2c042f385e6 0x1e961ef875c8f47 0x1d823d3c6e10ece) (w 0x1eae3b387a987c2 0x1b1432a47ad8dc2 0x1afc31746618cc2 0x169c35185028c5f)))) (q (q (q (w 0x1836358860c8d47 0x195a3d7c7890c11 0xa1412646578d7e 0x19ce33a86728f63) (w 0x91c183862f0c15 0xfc415581148c5f 0xaae3588658822b 0x18b21f8c5bb01c1)) (q (w 0x183412746598f12 0x18bc18384f30c62 0x18be28582548c1b 0xc523d9c21d038d) (w 0x185413347b58452 0x1ec611887b08f6f 0x91e12784f3048d 0x1d74127c0c30e6d))) (q (q (w 0x1eee26085728f73 0x193a2d1c5a30b95 0x6fc19b85ff0ce2 0x1ef629f854e8b97) (w 0x1f063b387bf8ebe 0x1e023e1c5410a9d 0xb3c2b847c58b0a 0xe54278839c8f8f)) (q (w 0xe761588570872b 0x167c30047c987ee 0x1afc3574601837e 0x13fc23747cb8c16) (w 0x1f3e16c85708f9b 0xe9a3e8c563038d 0x7740e347d3883e 0x1f5e35f860a8fab))))) (q (q (q (q (w 0x10843ecc4c30ae5 0x1f6e33a86108843 0x1f7e12687dd8cba 0x1f863b383d90ebd) (w 0xe6434286a10cb5 0xb6412a47e388de 0x1f9e0c982728fcb 0x15ca32ec6750cb9)) (q (w 0x1b1434547e98972 0x17fe2ff81be8d17 0x1f3a3f5c58b0ea5 0x168430b47ed8836) (w 0xa14118860b04d2 0x1686297851b0f62 0x39607580e5001d 0x1b023f7c2d50629))) (q (q (w 0x7dc18547f18d62 0x1ac431847f383f6 0x10ac1d945f18be2 0x1fd635585948c63) (w 0x71a3fbc0070bf6 0x192a163c2c705ae 0x1fd619b80070fea 0x12443fcc53d0a99)) (q (w 0x1fee11882488923 0x18c23fec6ab0c95 0x10441fa46318a66 0x8c4133411b8236) (w 0xb2416d81c687eb 0xb6e2cf859c8593 0x95417d81e3038d 0x167611e827b04ae)))) (q (q (q (w 0x186c2cfc6750cc9 0x100405883968ccb 0xbc418747ff8a4e 0x200e1e9854a9003) (w 0x1e62402c6650769 0x199413547998a76 0x17162d285c4900f 0xc5418982d105e5)) (q (w 0x202e05286f49013 0x1a155c2ab0d81 0x1eda2cac5970b2a 0xd2c26645978b4e) (w 0x1c52360c4e709d6 0x94a218c42b0862 0x16942fa4715847a 0x18762d2861c8beb))) (q (q (w 0x9323dbc195038d 0x203605582830462 0x6fa2d2c5a50c25 0x17ec0df46138fee) (w 0x192e32583368bf7 0x17023fbc2c1038d 0x1d42305c60b0d7e 0x29437d480f8b1a)) (q (w 0x204e01382549023 0x93240ac1e304a9 0x1e3240bc5270156 0x1e3629a80cf05da) (w 0x962405c0ab1015 0x132c23d4819845e 0x14d4067826c8997 0x207632b85c09037)))))) (q (q (q (q (q (w 0x163e2c8858f000d 0x17ca2c8c2ed1035 0x1e4c1dc45f38d42 0xdf429d80d70f1e) (w 0x208640383b8903f 0x208e1cb881d01f5 0x1c8a412c0d301fd 0x1c92413c7430536)) (q (w 0x209e41382890516 0xb8e29d82e304d9 0x99613684f704c9 0x9b62d3861504d5) (w 0x13bc2e187db0495 0x1ca621587288b4f 0x1f6e30a86c50bd9 0x1e2410c53b1041))) (q (q (w 0xb2c3fb407983fa 0x93427f846c8fef 0x1ee0fe807a9053 0x9540498027001d) (w 0xf1440f482b8e2a 0x3140ee817c903f 0xb3412a8253062a 0x20b60ee8314818b)) (q (w 0x954013882f82fa 0x20ce14a87369063 0x24c0bb80c5018d 0x71c12a8715004e) (w 0xf6c41ac23d0fee 0x150417882f50a9e 0x8f413c82750ea2 0x3c40cf85411066)))) (q (q (q (w 0xc3c10b87f6906f 0x11d412948398626 0x153c282850b0ade 0x12c42a644758aa2) (w 0x1ef61ea87bc9077 0x15bc28881dd04a5 0x5dc179483d83c2 0x20fe129830f1062)) (q (w 0xbe4420c2190625 0x1d1241fc83f0fee 0x1c5241bc28b106e 0xe5a409c23d1026) (w 0x88c18a4843880e 0x43c08885ca908b 0x20dc14f8766908f 0x5d60ba8714906f))) (q (q (w 0x1532424c3db0a9d 0x213629e884b8956 0x14f425484630931 0x2c00480ee8933) (w 0x1a0e3f88682909f 0x1fda3f8c84d0ecd 0x2146189830f03ee 0x20b60e3882d0e29)) (q (w 0x215617888538fee 0xa7c14a873f03f6 0x3bc049825490af 0x21660fb831281df) (w 0xe5a42dc8510eb1 0x216a330c7830cc2 0xa543ac873f10ae 0x1b3a42bc837053e))))) (q (q (q (q (w 0x7ec189485b809e 0x1fdc38a485d83ee 0x1fdc409882e90bf 0x67c0ce885f0952) (w 0x20be2a0885d0a9a 0x31c0628177038d 0xf6c11e871504aa 0xbc43fb85410a9e)) (q (w 0x24022819704f6 0x3c40cf882f001a 0xb440e341978a82 0x65c41942c38586) (w 0x20be11181c6832f 0x20dc42b81970ea1 0x209c42e819a832f 0x5f4129419b833e))) (q (q (w 0x66a0e1c1c3047e 0xa2c14f874d109a 0x94a0cbc837032e 0x134c2e5419b9062) (w 0x13f4246482789a2 0x42c00f825689fb 0x13ec1374831817e 0x1a8436386190b02)) (q (w 0x1a3e34786910d62 0x1eb2358c3e10aa1 0x1b1e2a8844b0a8e 0xc4c18a82f50585) (w 0x71c16188009067 0x200641982230432 0xc3c419c2190fed 0x21161658844906f)))) (q (q (q (w 0x215e22587ad0a9d 0x209a347c68f0915 0x4fc1f4812b021e 0xdb41b986cf0676) (w 0x12ec25e84e906f2 0x1af42e485690972 0xfca1f4c51d0aaa 0xaac2b441118222)) (q (w 0xc6425d839b0557 0x1a0c236439b8a3a 0x12ee25e81610ad2 0x8dc088839b104e) (w 0x1b1430a866904de 0xdf4203868f07d2 0xc4c04b87b90402 0x10e40be821904ae))) (q (q (w 0xb2c3fb82ed01ba 0x117c28e86fb0562 0x1d8c062819b0e22 0x1da4258883f0aaa) (w 0x624294849d033e 0x3161f0850b1062 0x66a088c51d0975 0x67c06282cf08ea)) (q (w 0x31639b850b07c2 0x31606283e10f7d 0x312137c6750d0d 0x65c37086c70502) (w 0x1d12062c5410e8a 0x88c179439b8a82 0x1a421f4c30f062a 0x3143a844bb8d42))))))) (q (q (q (q (q (q (w 0x44615e8110818b 0xaf61b6843f08b1 0x1b841f080c50a9d 0x1c7a062c765032e) (w 0x153a22cc7730872 0x14761f084bd8a7a 0x21622b4c6a10d09 0x172616587f705e6)) (q (w 0xc3c18a822105e5 0x85c03682028c2b 0xb2c3fb85c905e6 0x144412a406d8c2a) (w 0xbc417a882e8b93 0xb0a341c30f062a 0x213406246858432 0x13f627e83b8818b))) (q (q (w 0xb3c348c5830ddd 0x1a8637682970db6 0xc3a35ec7870d59 0x1dce14686dd05ea) (w 0x15c420a841b018d 0x71a3dcc009001a 0x1ee434847bf85e2 0x8f428282550d23)) (q (w 0xa5c36d828d0dba 0x15cc20a88348f73 0x1c540f385830dde 0x1b7414b86db033e) (w 0xbc43b981c7051a 0x8f43dc827504f2 0xa5c36d828d0dba 0x8f441582728f73)))) (q (q (q (w 0x160c2b786ee904f 0x20ae282871503ce 0x3a077c3ad01dd 0x3bc37280ed02ea) (w 0xbc40e3882b04f2 0x8f43dc882705ee 0xa5c36d828d0dba 0xbc441640ed8ee6)) (q (w 0xa5c36d828d0dba 0x3be37686a10ee6 0x3c2a1809304f5 0x14143484175833a) (w 0x9c0ba804504f6 0x3b4077871504aa 0x1b7411e86a10ee6 0x1bb414b828d0db6))) (q (q (w 0x3140cb819f0dbe 0x8f401e819881db 0x422077c255020a 0x3bc3cd803d0f5a) (w 0x7ec3fb819f0896 0x9c4022819881df 0x13042b7417583f6 0x9c615781c3032f)) (q (w 0x160c3a783e905fe 0x7ec0cc87f70012 0x3bc1468855033e 0x67c42881fb02ea) (w 0xbc417a885281df 0x6662c1876882eb 0x40c12a82cf0f5a 0x8f4225817504e6))))) (q (q (q (q (w 0x160c3a740ef81de 0xabc0cb819a8207 0x7e441e81c7047e 0x160c3a782cf062a) (w 0xc540fc87d48337 0xabe12a825b047e 0x66e0cf828d0335 0x20dc18582cf0205)) (q (w 0x3bc3d6828d0336 0x30c1d440ef8896 0x20f413881c68207 0xabc18a80bf03f2) (w 0x1d3c0cdc2cf061e 0xa340cd878084e3 0xc04062819f04e2 0xc0406287668337))) (q (q (w 0x9c616d8006818b 0x4ac097805d108d 0x804274405d827e 0xc3a095c2190626) (w 0x160c062413f85c2 0x20c407240c58336 0x9ca0cdc23d020e 0x394084803d02ea)) (q (w 0x3bc0cd80bf0f36 0x71a01ec0c501e2 0xb0416580c585ea 0x1d9a077c3150626) (w 0x5e412b41758f7a 0x9ec0fd82788337 0xb2e0e382c1847a 0x122a16dc5830eb5)))) (q (q (q (w 0x205412b42ff88be 0x1d9c14e87508d23 0xa1c3a246a1807a 0x153c2a0803d0ea2) (w 0x7dc13946a18d42 0xf601e87508dcb 0x1eb23b9c45f0919 0xf414e80f10896)) (q (w 0x79c2b9403d8d42 0x3b601e80ec8d43 0x170a3c0c2050619 0xbcc189426f84de) (w 0x1ee63d685508f37 0xa1c36e854110ad 0x3b414e829b0dda 0xdf4421403d807a))) (q (q (w 0x1f0a076c5150786 0xbd4420451587c2 0x1f5616982c5038e 0xf414b829d0e6a) (w 0x209e2c18740902b 0x205614b803d102a 0x20ae16982c5038d 0xa5c14e86830e69)) (q (w 0x210a40ac815007a 0xb7a416c5270162 0x1d9a16fc1c1038a 0x1b941894815902a) (w 0xdf433046e585ea 0x42c01083a88cc3 0x9ca010c5090182 0x145440a40c185ee)))))) (q (q (q (q (q (w 0x1cfc1468732902b 0xa5c140874c905f 0xf439b482f905e 0x20541408744807b) (w 0xa7c39f4815807a 0xa5437648358db6 0x1b8241ac835052e 0xf640a803d052a)) (q (w 0xc7c19b87fd0c6d 0x3bc41986828ffb 0x15b4286847e81df 0xb3c157830e902b) (w 0x1c6c06e874a855f 0x8c0f2817c906f 0x1ee021807a907f 0x200a03cc04300f1))) (q (q (w 0x15042a648038a7e 0x1e1605d87849083 0x1ec21ddc2830775 0x149c40647b18a36) (w 0xb8e06e82e2901b 0x20f2421c51f1085 0xa0c3c6483d85ae 0x1676160859c8f1b)) (q (w 0x1a347c5390d1d 0x164c003459b8b36 0x1e2cc80068b27 0x6fa048c5b70121) (w 0x17e40df45998bee 0x6fe2fe81be8b6f 0x8ea0edc60303b5 0x187c156423b8c0e)))) (q (q (q (w 0x17de3238336855b 0xcda2fcc649066d 0x193c19b45fd8c9a 0xcde32883368c07) (w 0x11821f9c66907e5 0x19ec23046078cfa 0x118633c84608c3f 0x140a323c6a50a05)) (q (w 0x1a9c28146498d52 0xab636282ac8a07 0x191a1f9c6c507e5 0x19d42e146478d7e) (w 0x173e33a85ce8b87 0x1732048c6750121 0x18cc2da45cd8c66 0x76e31981da8b6b))) (q (q (w 0x178a314c6b90c51 0x1ae42cc45e38d72 0x17de35c85f68b33 0x176a230c6b908c1) (w 0x1aec2c945db8d76 0x16de35d85b68b27 0x16aa2fcc6bb0bf1 0x1aac2ee45ab8d56)) (q (w 0x18ce35586368bbb 0x18e231bc6ab0c81 0x1a7400346398d3a 0x6fe34e81be800f) (w 0x18ea2fec69d0bf9 0x19c4321463b8ce2 0x166e338859a8c83 0x16ca301c6710c05))))) (q (q (q (q (w 0x18ac2f045b38c56 0x17ae31585ea8bc3 0x175a2d6c62b0b59 0xce43c845d78c56) (w 0x190e0b288288c57 0x922326c16508e1 0x1d8a327c1650f9a 0x7c0be4651894a)) (q (w 0x193a334c2570d22 0x193e29287d70d02 0x1e62338c61d04d1 0x92a33ac2ed050a) (w 0xd142e546798f96 0x19ee236846f039e 0x19f629683c30f05 0x1cea229c36d08a5))) (q (q (w 0x1efa34ec5170a36 0xc5418782170442 0xbd617a83128d4b 0x1a9e352882b042e) (w 0x94a354c3170755 0x70c11f86ab804e 0x20f40fc81c70387 0x1ae61578315061e)) (q (w 0x4ca35dc6350639 0xdfc3fa46bf907e 0x7843e846c58702 0x153a0f0c5730ae2) (w 0x1ae21e9c53f07a6 0x79c0be46b9859e 0x14441298255004e 0x9523c8c5730ae2)))) (q (q (q (w 0x71a0e1c23f0386 0x165210bc221042e 0x28408042218196 0x1efe0c482fe8143) (w 0x1584222838b0235 0xe2e10b86ca8237 0x32c222c23904d1 0x1f361fb87e88197)) (q (w 0xe5c28084f504d1 0x17042df86570f12 0x15c227ac0cf01f6 0xd4403147d18ac6) (w 0xd460c3826a80c7 0x882185c2f70615 0x1a5425f40d381a6 0x166430242218bee))) (q (q (w 0xba413342118422 0x20a60e784be8c0b 0x952302c2370c09 0x57440c483f847a) (w 0x7b40f582649033 0x214601b848c908f 0x7be0f781eb05fd 0x40242ac2cf04b1)) (q (w 0x1aca42bc04d0152 0x117c2a4846d0ad2 0x1b12359c5170a56 0x21661cb83950632) (w 0x1c1a42ec35d0911 0xc3442fc2cf059a 0x218e167883e90c3 0x1ada428c03510a1)))))))) (q (q (q (q (q (q (q (w 0xb3c38a48658b8a 0xd0c1a4847090cf 0x964288857088e3 0x21ae42f825a90d3) (w 0x1dca1a4c34908d5 0x13140be452b8a56 0x209602488248ee7 0xe5a00cc0190355)) (q (w 0x5f2047c09b011e 0x218c43380270d42 0x135c19783668d43 0x1be223806f06e2) (w 0x81e103820b0bfd 0x192105c37f0725 0x16343ac40658b5e 0x14e43df432f8b12))) (q (q (w 0x111e10c831086cf 0x12843df83590919 0x1efe0c4853908be 0x164607f878b0b21) (w 0x164226bc4d70675 0x158c2b74591819e 0x1c54409817c8f17 0x21b630e86928e2b)) (q (w 0x109e21784270c95 0xc1a2cbc5970bd9 0x10822f8c1ad0be2 0x8043fb486f85b2) (w 0x1854036883910e3 0x161435c876880db 0x71a30ac80f033e 0x1b3a10cc2230432)))) (q (q (q (w 0x952036c71100da 0x1dcc12942238d56 0x1414285856f0446 0x1aae1a783248447) (w 0x166c069818d04d5 0xe523b9c5ff0bf6 0x1dca41cc31b0152 0x146433047738a72)) (q (w 0x14fc1ec854e90e7 0x21d60cb822287b3 0x1a0a43bc4c10ad9 0x19a408547d58faa) (w 0xc54270856e8cd3 0x154073810890f3 0x21ee06e867c80ab 0x11de015847702f9))) (q (q (w 0x21f62c78635063d 0x7f60fe85430339 0x124624984910929 0x1e0a249c46308f5) (w 0xda427444958a6e 0x116022819c90ff 0x12a629e84a90a99 0x20ea270c4e10619)) (q (w 0x15b23d0c4c10f42 0xb3c43a48818a22 0x220e299866090eb 0x15ca348c69108ed) (w 0xfbc1cb4885882a 0x35c1dc43ef87d6 0xe9401483a6910f 0x222e05180fa9113))))) (q (q (q (q (w 0x92a446c49d0a99 0xe741dd488f8fba 0xde422b439d8b4a 0x224e058824a9123) (w 0x1fba44ac2d50ae5 0x19c433348978452 0x22662d286888ce3 0x92a44dc0a5103d)) (q (w 0x9a244ec6a30c12 0x227e11880cf0506 0x227a450c3df0a9d 0x173c30d489f85da) (w 0x14fc1ea854a9147 0x229e2588550914b 0x22a626084c30649 0x9a205ec0bd0fa5))) (q (q (w 0x92a09ac1351146 0xb3c3dd48a38462 0x22b616787b49157 0x1522457c09704ad) (w 0x1e2a458c28d094a 0x14bc458478b8982 0x14641e185489163 0x22d644783989167)) (q (w 0x154245bc6470c2d 0x12dc2a648b9896e 0x22f626d84e69177 0x20ea45fc1810359) (w 0x10541d248c18a82 0x231606182569187 0x1eca463c79704d5 0x8540db47b38426)))) (q (q (q (w 0xf6c2a548c9832a 0x2336015817a9197 0x11ec467c47903c6 0x234e16c86f891a3) (w 0x13be27984ef04d1 0x13ce04f80b304e1 0x235614c851b0a91 0x14ec46bc79704d1)) (q (w 0x23663c3878901ae 0x1da445c13d1115 0x1e4139804101d2 0xf7c05c83a88083) (w 0xe41dc40778a12 0x1ab430e878704d6 0xcb203cc0df0d6e 0x21942a440b986aa))) (q (q (w 0x2fc0cd435581f6 0x66e4328100817f 0xeda432c04f0201 0xd3c19148db89e2) (w 0x237e142854891bb 0x116a3f4c2b10fd1 0x4ea1b0c45506c2 0x1f32035c06b05fa)) (q (w 0xac19148e18562 0x130c1b984ec91c7 0x108616a842091cb 0xc52473c37308b5) (w 0x127c29548e98562 0x124629e84908a57 0x22c2459c52d1165 0x12b446445178a2e)))))) (q (q (q (q (q (w 0x103e207862a9163 0x1aca315c5250c99 0xa2c412464d893e 0x209629d88868d67) (w 0x1e2439c52d10e5 0x149432140798a76 0x221e29d88c68c87 0x125e24b85070935)) (q (w 0xd9a14ec29d0e4d 0xf0c43943678942 0xfe41ff83368937 0x594292846e90e7) (w 0x216c37048c788be 0x235414c86789193 0x214430946798a36 0x9240f682a10112))) (q (q (w 0xfd413581a9049a 0x8c430e85f50b4a 0x922475c1890a72 0x169447581a9039a) (w 0x23ae0c482310bea 0x7bc0f985970351 0xd9c0c485390942 0x2144044859a83df)) (q (w 0x934237826b0036 0x17b43eb86810f12 0x117c11885250bde 0x62425081650a72) (w 0x23ac009824c83e7 0x19222cbc2310b4a 0x166c18e85570702 0x19ec00a83451052)))) (q (q (q (w 0x165c344846f08da 0x7cc0d581a90062 0x17fc2cc863b0d2a 0x128424687bf0a4a) (w 0x7bc22f85390312 0x19220f7c1650462 0x19220f9c55f070a 0x18cc2ac831d0d8a)) (q (w 0x8861a2864b0442 0x19242c7837f0d75 0x7bc110855f03e6 0x11bc2368345039e) (w 0x1efc29285970d12 0x12340d580310352 0x117c29c81890942 0x88630386a283e7))) (q (q (w 0x91a18ec16b0499 0xac41cb837f8fba 0xe062b6856f07ee 0x1f921c2c5050a99) (w 0x142c33445598a22 0x158420887ce8abf 0x165e1a785728823 0x23122ccc3a104a9)) (q (w 0x142428581030d22 0x30e1ef80c30a9e 0x40e3c48787110d 0x11e423d834d11c5) (w 0x2102319c4c10f42 0x22642374669896e 0x1152348c525049a 0x1e4c3c143e587ca))))) (q (q (q (q (w 0xa8c133469581f6 0x35c07e46bb8542 0xb5c2b946c5851e 0xca43fa4793898a) (w 0x125624a83b3019a 0x1efe06d823904d5 0x2d62c785b90169 0x1ab22dcc1cb02dd)) (q (w 0xf2c06b85170206 0x1af445947cf851a 0x16143b4467d8cfa 0x1f762c187788d7b) (w 0x35c06d80df0169 0x21461e888c28fcb 0x1abc2d286810c85 0xf3c05588d50d6e))) (q (q (w 0x3741324887852e 0x1914196489985da 0x10cc21a85ca9187 0x166c2f4818e918b) (w 0x11b41a284be831f 0x594292845f118e 0x16a62c785a88bd3 0x231e29d80d70d29)) (q (w 0x165a245c4ff0915 0x594126434d869a 0x235629788de8b2f 0x7e0db801f0365) (w 0x1bec3ae813d0f19 0x237e3a287370e22 0x1bf241ac8350e4d 0x116a475c0ab0146)))) (q (q (q (w 0x1edc24b48ed87ae 0x23c61e2878291df 0x1a521f8c59307e1 0xb720a3c14701a2) (w 0x192a479c1c1038a 0x224a212c429084a 0x9a2449c527056e 0x8c429d828301ae)) (q (w 0xfe01f833091eb 0xcb247bc15d04a5 0xfd247cc64b0c6e 0x62440d48fb8312) (w 0x23f605580fc9037 0x7ba3e7c1890f9d 0x23ec12482e903ae 0x1e243eb85310462))) (q (q (w 0x1a0423685ed0d16 0x128422f81650bde 0x9d402282768bdb 0x23fe2e1888a808b) (w 0xed2480c5ed0351 0x9c4461490381ae 0x9ac28088249187 0x11ec46684788a03)) (q (w 0x241e01e8726920b 0x2142257c4af0ff1 0xe1c44447f9870e 0xec41324851882a) (w 0x75c23649098a56 0x1494480490b83a2 0x2406250818902ca 0x13f22d4c5a900a1))))))) (q (q (q (q (q (q (w 0x1f3a27ec32b01be 0x1adc30e81891212 0x91a3e7c6ad0d16 0x1494124490982ba) (w 0x9c0bd490d82ca 0x240e215890282f7 0x3f2487c59b040d 0x11ba488c0cd0136)) (q (w 0x14aa0b3c1670636 0xcda0c5c18b0656 0x354138452b886a 0xbc2804913819a) (w 0xc4a017c0d70062 0xde4274450185ee 0x12406a80fc922b 0xc401c81ac922f))) (q (q (w 0xcac1dc4919865a 0x82a48dc91304e2 0x18f419b831f07d6 0xfce15483f28417) (w 0xd2618c83490725 0x217624a832910b9 0x14a48ec4430675 0x2174325405382aa)) (q (w 0x1a2c3c3837d0b2a 0x17f4336840882ab 0x247e19a840890bb 0x1fd2490c3190725) (w 0xbc47c81890f7e 0x1b141f783430636 0x187428c83970732 0x1abc32b86b70b8a)))) (q (q (q (w 0xf0c1be882506ae 0x1ab43c380d711e2 0x230a017c52d1166 0x1b1604d80a906ae) (w 0xbdc1398205117d 0x1d6c38f885f0616 0x121c2c042738e9e 0x23dc3264487835a)) (q (w 0x1a6416c84871052 0x217c3504487845e 0x121c350c6f70df2 0x121e14f827308ca) (w 0x1a8423282d90f21 0x8ac18546a188ca 0x1d6c369871f10be 0x121c02786a10e9e))) (q (q (w 0xfec351823b054e 0xe5c1fb83ed07fa 0x1adc2fa858b0486 0x34406680c90d86) (w 0x1e1c29683b30cfa 0x1a0422f83490d5a 0xa7c45986af0cae 0xa9e28c837d0786)) (q (w 0x1a8a185c2cf11a5 0xe441f6846f1032 0x25c35786810d5a 0x13ec1f9823a88df) (w 0xfcc2ad86a287e7 0x90c28c830b08de 0x22cc356837d0a5a 0x155c1f986a288df))))) (q (q (q (q (w 0x3d4237827307f6 0x166c0aa82a7014a 0x117c0b383491226 0xf0c1be852d0a32) (w 0x17d4356858b0486 0x1abc34086570d6e 0x35406680c91166 0xa9e14f867d01a2)) (q (w 0x1d441f9c2cf0f21 0x150c17b827a88df 0x162c232846e890f 0x1abc32b839707ee) (w 0x22cc1be83c30a32 0x121c38f446f853e 0x121e3bf874f0eb6 0x162c23785578b06))) (q (q (w 0xa7c33e80d10192 0x7ac0c8446f854e 0x96a2adc1ab035e 0x25c2c5825b8616) (w 0x17942ad815d014a 0x3d406680a90b26 0x19f406a82a708de 0xa7c45986b70bea)) (q (w 0x32406882a70aae 0xa9e14f858b0cfa 0x11be36688910ea5 0x218c4338027018d) (w 0x11bc204811f0e8a 0x155e1fb838d0aca 0x1a8622785830811 0x155c35088430ed1)))) (q (q (q (w 0xd5c22785f70cd6 0x24441dc8355009e 0xfbc0aa8087019a 0x162c078852d072e) (w 0x108c3c386b70b8a 0x1ab4345818b054e 0x1a0422f834902ce 0xa7c45986af0cae)) (q (w 0x21e28c837d0786 0x21c04d843302a9 0x117c0c581670692 0xf0c1be852d0a32) (w 0x1a2c35786810cae 0xa9c14f88b30d5a 0x9c402480fc810f 0x1419641559226))) (q (q (w 0x244c0aa863f0772 0x14b421a83370bf2 0x1ab43c386b70b8a 0xe5c1cc834307de) (w 0x195c1be83c30a32 0xc6c14f88b30d5e 0x1abc32b837d0732 0x14641e1829f1166)) (q (w 0x1a8601c81aa8aaf 0x1b3606a80490772 0xee42f280f50ab5 0xdf436686c50b26) (w 0x1ab43c386b70bea 0xb6a369c09b0152 0x574052809704b6 0x21c2c585570da6)))))) (q (q (q (q (q (w 0xf0c14f88b3054e 0x10ac3a3477f8a5a 0x1bdc12c85110fda 0x21aa421c8630616) (w 0x1b4c04b815d0b06 0xa7c4598557014a 0x21c3bf852d0786 0x15fc1b34087854e)) (q (w 0x35c478868b0f9e 0x14b445986ad0f0e 0xd2446242a7853e 0x8dc0d6816103da) (w 0x124366826509fe 0xa9c362818700f2 0x1adc2fa861d0a32 0xbc35786810cae))) (q (q (w 0x23c41e1837d104a 0x22cc356878701ae 0x1c9c043852d053e 0x21e20d83e4805f) (w 0x7b60b781bb0475 0x354153c0cd10f9 0x6421b3c3430693 0x16e40b781ad0372)) (q (w 0x162c3a841918ab6 0x1b1616783148aaf 0x74369c1af040a 0x1adc2fa887d002a) (w 0xd0c33e80d5019a 0xf0c28c83970732 0x22cc357865706fa 0x160c139477f853e)))) (q (q (q (w 0x1c7a435c3010f9f 0x156a060c74f0182 0x3b443545eb8bd6 0x740d581810182) (w 0xe643bf8367002a 0x1adc2fa8519072e 0x35c06486af0cae 0xdf41e1867d01a2)) (q (w 0xc423bfc29f1166 0x19c179807d0716 0x9640e481b9047e 0x5742dc816f03a6) (w 0xb3c35b85b50486 0x16bc36988630e1a 0x166c2ef81910652 0x1adc2fa85930bca))) (q (q (w 0x14b41e183b30486 0x22cc356878706fa 0x2a407980f50f9e 0xc043bf8097014a) (w 0x33406a80d10aae 0xbc33e80c901ae 0xa7c45986b70bea 0x19ac21a85f680fb)) (q (w 0xb6c22785650812 0x53423740f3860a 0xfdc21180f3029e 0x542fa801d035e) (w 0xd0c1538857089e 0xbc1cc83ef122e 0x14641cb86b70b8a 0x1abc32b837d0786))))) (q (q (q (q (w 0x3ce03e829f1166 0x60436285830181 0x17d40d782050356 0x7407988b30d6e) (w 0x35c06882a7002a 0x171448b802f0192 0xe5c1cc83430d6e 0x195c1be83c30a32)) (q (w 0x3ce14f88b30d5e 0x3f41ab804d0ff9 0xfbc1a180f30772 0x14b428c83970732) (w 0x171401783c306fa 0x1e1c35786570d6e 0x1f414f88b30d5a 0x195c21a820a81e7))) (q (q (w 0x26c28c82710d5e 0xa7c45980d50152 0x1ac03041d38786 0x45c08c800f038e) (w 0x96c098802303ca 0x1be43ad82d90266 0x162c011c7430e1e 0xfdc0e9833d0806)) (q (w 0x29404b807d0846 0x35c07980d10192 0x106c3ad4061805e 0x162c3a986f90046) (w 0x32404b84230b06 0xcf421580d701a2 0x146403083930692 0x195c01783c306fa)))) (q (q (q (w 0x1f414f88b30d5e 0x8e07980a9014a 0x5dc0d782f30f01 0x210c3a4870d02ba) (w 0xc0442f827310c6 0x22cc35b85f50b06 0x1f414f802f0046 0x35c06480a5012e)) (q (w 0x8e07980f501a2 0x17d403c88190d99 0xbe35687870d6e 0x994135857f0915) (w 0xbe01788c30312 0xbc42f883f0e89 0x1a2c30e858310be 0x1ab43c383b906ae))) (q (q (w 0xa7c459852d0d6e 0x29404b83c306fa 0x6b2017c0a90136 0x155a030c1ab0b72) (w 0x1f40798023005e 0xbe00a887c8047 0x3f41ab80150ff9 0x23c41f7806b8772)) (q (w 0xdf41cb83990686 0x8e011872680fb 0x91c119890b057d 0x1a8c2c5873502ca) (w 0xcd41f688c308be 0x166c313852d0812 0x5942b382468137 0x160c04d40f3910e))))))))) (q (q (q (q (q (q (q (q (w 0xd0c06a86810b4a 0x195c28c83970732 0xecc0aa866f0d5e 0x1ab43c3837d0a5a) (w 0x1adc2e2867d019a 0x21f408f83c31166 0xd0c33e80d5019a 0xf0c28c83970732)) (q (w 0x22cc357865706fa 0x9dc170858081eb 0x205c2a1822f09f6 0x12540b283590eae) (w 0xecc39a8743066e 0xadc123413386fa 0x162c09941d382ca 0x1a042d2809b07fa))) (q (q (w 0xd0c06b80c90d86 0x55433780d5072e 0x1ab43c3852d0766 0x1adc2e2867d019a) (w 0x1abc32b837d0732 0x26e28c83c31166 0x26c07680f30de9 0xe5c35b85a50a5a)) (q (w 0x195c1be83c30a32 0x21f407a88b30d5e 0xd0c33e80d5019a 0xf0c28c83970732) (w 0x22cc357865706fa 0xafc0df86248137 0x8cc079c1cd01db 0x3d639a8817048e)))) (q (q (q (w 0x1cd407a8127048d 0xe5c35b85a5060a 0x22cc357865706fa 0x160c0f585190786) (w 0x7442b81ab035e 0x14641cc809b002a 0x17d42e283c306fa 0x22cc35786570d6e)) (q (w 0x3d62c587348137 0x8c41a809b0156 0x12fa04dc54701e2 0x594099c24703ae) (w 0x1adc2d28737110e 0x19f429689130d32 0x14641cb83990686 0x1abc32b837d0786))) (q (q (w 0xe6433e83671166 0xdf41e18519072e 0x160c45986af0cae 0x4c408c8218837f) (w 0x1d0420d82d50622 0x1c2c39982f70e72 0x25c055880b0b06 0x19f406880d7037e)) (q (w 0x8cc09380f28233 0xc0439b8817048e 0x6ac0d781eb0b06 0x215c1cb8399003a) (w 0x26c08c80a9009a 0x17141e1837d0a32 0x195c35b85a50bea 0x8c41a88b30d5e))))) (q (q (q (q (w 0x14aa04dc54701e2 0x59440b823502aa 0x1e1c153806a81e7 0xe641a183ef122e) (w 0x1cda035c37d072e 0xd0c1f785a501e6 0x1ac1be83970732 0x1adc2e286af0cae)) (q (w 0x14b41e188b30d5a 0x3c401188350a32 0x14aa035c09b0a8e 0x21c41340f38866) (w 0x3c41d6838d0a8e 0x2ac39c880b0846 0x1ae04d802300d6 0x2312043c0230e6d))) (q (q (w 0x205c1238233039a 0x6ac0d781eb010e 0xe5c1cc8343003a 0x26c03580a9009a) (w 0x17d41e1837d0a32 0x1abc32b86b70b4a 0x3c401188351166 0x1c9c011c5890a8e)) (q (w 0x14e018805280d7 0x21e23283f30ed1 0xfdc2ab85830e6e 0x22cc3578657072e) (w 0x26e28c83c306fa 0x6ac24285eb0c0d 0x1a8c320861e8153 0x46619a83ed065a)))) (q (q (q (w 0x62443e801d0355 0x12140304127805e 0xfb431e86a30bc2 0x21f43fe831f011a) (w 0x1cda098c0370686 0xff42c082e110c2 0x1d3a0aac52d07da 0xc5416787f70dca)) (q (w 0x75e4558778837f 0x8140dfc1bf0e6d 0x4c40f2c01d035e 0x1adc2fa80c90a32) (w 0x1e1c1d983290cfa 0x14b41e188b30d5a 0x6e4177413186fa 0x8140d4816f0376))) (q (q (w 0x121424181550b02 0x18f435186290bc2 0x23406c83ed0c6a 0x5401787fd063e) (w 0x17d428c83290262 0xdc1a186c30d6e 0x22cc35687870766 0x19f41be852d0786)) (q (w 0x17840c841318602 0xc7c31a863d0bc6 0x1adc2fa80c903ca 0x55601b83431166) (w 0x1cdc18087c7090d 0x18d423086a30aa6 0xbc18f808d01b2 0x14640988155002a)))))) (q (q (q (q (q (w 0xdc1a183f70192 0x22cc35687870766 0x19f41be852d0786 0x154c3e3876881b3) (w 0x46447c83590b02 0x740d5826304c2 0xfdc361852d10fa 0xdc06d8127005e)) (q (w 0x146406c87370686 0x1e1c1d986b70bea 0x14b41e188b30d5a 0x155c2c1867d06fa) (w 0x1abc32b83970732 0xdf41e188b30a32 0x6142e5402f8136 0xa94351409b8652))) (q (q (w 0x160c35c877881b3 0x101c0eb411988ca 0x8f43c286ff07ee 0x5dc28282ca8263) (w 0xb3c43381970f16 0x126c06485830ef2 0x1d1c08c87750262 0x1ac39c86e70ea6)) (q (w 0xf414e828d0b12 0xbc4062402f805e 0xff420287f4818b 0x4c00c4119815e) (w 0x14604080508033 0x17ea098c1891185 0xabc2ab41558412 0x664121802f012e)))) (q (q (q (w 0x57c15a8246805f 0x1ec40b2887c82df 0xdc35b85a501b6 0x14b435687870766) (w 0xe5c1cc83430cfa 0x195c1be83c30a32 0x1eea0bbc8b30d5e 0xd6426a41918562)) (q (w 0x157413385810312 0x6ee0de82e9046e 0x190a0dec02f0e6d 0x5da099c1650266) (w 0x1b820bbc7b102c6 0x4cc43e41d780d6 0xd0c34086b70b4a 0x195c28c83970732))) (q (q (w 0xdc13886990d5e 0x22cc35687870766 0x19f41be852d0786 0x1eec341874883cb) (w 0x594105c2b10413 0x79411a824d0496 0xfdc2b286b70b4a 0xdf41e18519072e)) (q (w 0x8fe45986af0cae 0x58c18d820b048d 0xe6435b85a5047e 0xf0c28c839707ee) (w 0x22cc357865706fa 0x22cc35b85a502ee 0x6bc414864c82ef 0xc6408280470ab6))))) (q (q (q (q (w 0x22cc35b85f50786 0x2384327420b8d32 0x59410583930c56 0x195c1e1837d0a32) (w 0x159445986af0d02 0x8fe3ea87488417 0x1bec16a841b0411 0x164c2f2820b0162)) (q (w 0x25c279809f0166 0x1ab43c383b3006e 0xdf429683c31166 0x8260bb867d0192) (w 0x2060d780810b51 0x16020eac1cd03aa 0x75415f82e90aba 0x2e4461835906b6))) (q (q (w 0x92405cc5950c46 0x159428c816503e6 0x754124420b8462 0xba42fd806702be) (w 0xcfc46188fb05d6 0x13cc31e831f0666 0x27c05985950b62 0x57c0b6425b8462)) (q (w 0x154c2b842638462 0x6a40c486070d46 0x92415882bf039a 0xe4c1fb81bb04c6) (w 0x8c40ac820b04b6 0x1754311820910f6 0x13cc2ca86450d3e 0x5dc05880b3013e)))) (q (q (q (w 0x1874035851903ae 0x1adc2da85a50bea 0x1b0c34586af0cae 0x1ab43c383b3006e) (w 0xdf429683c31166 0x155c18085650cfa 0x8d40f24177837a 0x16940b2831b049a)) (q (w 0x195c1be83990d6e 0x14641e188b30d5e 0x8d40c8824a83af 0x1adc2d2816303ca) (w 0xf0c28c839707ee 0x22cc357865706fa 0x7962b281d70eea 0x1dd40f28191048d))) (q (q (w 0x159435b85a503ae 0xf0c28c839707ee 0x22cc357865706fa 0x75e3ea87468323) (w 0x2e20f2c16504c5 0xafc0e681a90312 0x6ec0ac81e50492 0x188c0eb887b0462)) (q (w 0x1654322869f0baa 0x2c4059809f09e6 0xc040de81770322 0x1ac28c85650aae) (w 0x16d42d285f50c3a 0xecc01b86c30d6e 0xf0c45986ad0f0e 0x66433e837d0a5a))))))) (q (q (q (q (q (q (w 0xf414b8738806f 0xbe2c4802f006e 0x10243368639063d 0xb543a140378686) (w 0xfec32540b98dee 0x8340aa41778806 0x1d8420d86fa82ab 0x7ac2d481aa8323)) (q (w 0x6ee2ca85fb02aa 0x21f20dec333123d 0x75e1cb83990686 0x1ec20f5c2d5061d) (w 0x4b2104c0b302c6 0x8fc3aa420b82b6 0x98e1678196847f 0x1eec15889091029))) (q (q (w 0xc435042738982 0xd401681aa853f 0xcea14fc29f0772 0x115c153c56106da) (w 0x1d843b1819110ee 0x11c449042b5867a 0x9cc11f42cb866e 0xdb4020813a84e7)) (q (w 0x115c17b80e906f2 0x1bbc3a787790e3e 0xfdc18b82730eb6 0x1eea139c3970732) (w 0xdcc15342db85aa 0x8fe11f845710ee 0x1dd43a982db0dfd 0x2cc3fe423f847e)))) (q (q (q (w 0x8fc1fb8393056a 0x1c1a11fc0b106fa 0x8fc3ad874f1002 0x10cc21a82730162) (w 0x108c1be842b0872 0x4cc2ca8696847f 0x934238831b046a 0x9ce0b283970732)) (q (w 0x13cc21984350595 0x8fc0b2829f04e6 0xdf429685190b16 0x17d4017806b0786) (w 0x1a0432b86b70b4a 0x22cc35687870d5e 0xae4123423f852e 0x36c048427382be))) (q (q (w 0x1ad4159812303ca 0x92c03c82090c3a 0xf0c28c83970462 0x1ec4357865706fa) (w 0xa5c45986b70b4a 0x24421580368123 0x195c1cb839907de 0x1adc2d282090d5e)) (q (w 0xdf41e188b30a32 0x4c41354091852e 0x37421b83b90247 0x4c604f823106fa) (w 0x5b4174855d0559 0x916118815f048a 0x62447d857f091d 0x6e403381d4854f))))) (q (q (q (q (w 0x181c35182a5057e 0x91412481b9854e 0x10d40898337067e 0x4c40ac825b0866) (w 0xdf4118868b0f0e 0x18842e884f30162 0x16bc00385c70b1e 0x882098c09f0b26)) (q (w 0x9ac13481890afa 0x7541d881b883ab 0x56408982450492 0x10240de83410872) (w 0x162c098839307d6 0x195c2da85f50c3a 0x14b4356868b0d5e 0x13cc33780b10a32))) (q (q (w 0x171c2c786210ba2 0x27c2c985af000e 0x1694104802f0122 0x22cc11880790d6e) (w 0x8fc14b837d0786 0xec4091409180d6 0xbc21580908227 0x11c41f584088123)) (q (w 0xe4c18c80f28247 0x2c40b2837d0246 0x2482079c4f30cde 0x3cc214842510e6) (w 0x1ec404f84f30b2a 0x82403c809102ca 0xdf428c823f0462 0x1adc2d2802f0786)))) (q (q (q (w 0x22cc35786810cae 0x123a048c583052e 0xf9437340f38312 0x1d3c36287328263) (w 0x1d4409881bf01ca 0x6bc10283ad0a8e 0x108c2048129060a 0x6bc2fe866d07ee)) (q (w 0x8ec15482a3089a 0xc00e8015002e 0x17dc31a831f0022 0x17342fa838d0c06) (w 0xe641a183ef0d6e 0x22cc3578657072e 0x461be83c30a32 0x7400a85e70ab5))) (q (q (w 0x23407083f10b7a 0xd7421b83b90912 0x13fc296801106ae 0x1adc2fa868b0f0e) (w 0x22cc35786570732 0x4628c83c306fa 0xc7a046c5df03d9 0x414f808d0c76)) (q (w 0xe641a18011000a 0x1abc2fa8657072e 0x14b428c88b30d6e 0x463c383c306fa) (w 0x1d1c3a988670e71 0x10ac017408d8ef2 0x1a4039804081cb 0x3ac38b82f70276)))))) (q (q (q (q (q (w 0x218c05b800f0872 0x1de43a387530e72 0x108c03580e50dce 0xa7401e8091005e) (w 0x1b9c3ba8739017e 0x10601e809100d6 0xbc03580110856 0x102008c22f0122)) (q (w 0x4435688b301ca 0x18ec2ef4011845e 0xb401a8061063e 0x1ff400083570772) (w 0x141413b40018002 0x15b417b80e91102 0x1ccc3cf870b0e6a 0xd0c3fe40358db6))) (q (q (w 0xe641f7839700d3 0x14641e186af0cae 0x1f1a039c37d1166 0x1d4401a86a30aa6) (w 0x5407083b90152 0x16ec0398003003a 0xd0c00085f90872 0xfdc29686ad0f0e)) (q (w 0x195c1cc83ef072e 0x17d428c83c30d5e 0xd61be88b30d6e 0x30413d804303f9) (w 0x1d6c17b80e90276 0x1d04377874f0e3e 0x162c2118439006a 0x1ac01780910022)))) (q (q (q (w 0x1ce2008c02f086a 0xf40208747047a 0xbc21580910022 0xd628684788023) (w 0x1d42020c09d0231 0x162c04b8737055e 0x4600880910ed2 0x11e2021c57d0d45)) (q (w 0x36c222406b894e 0x1d52021c2390086 0x1ce3e3856d0982 0x6ac19682610771) (w 0x1a8c138801d002a 0x1e1c1be861f0086 0x540d540a9886a 0x2fe3df8271003a))) (q (q (w 0x734106815b0251 0x7400a8017035e 0x4542c58271118a 0x187c05480430aba) (w 0x171c05f81830312 0x17f419b85d30c7e 0x10d442e86030bf2 0xfbc1a184390002)) (q (w 0x14b428c83970732 0x17d430e83c306fa 0x1abc32b86b70b9a 0xa3445986ad0f0e) (w 0x5e00d88c28003 0x61c054c03100c1 0x61c05483b8817f 0x2a62ed859301be))))) (q (q (q (q (w 0x1cf43cf846300d5 0x72c108406b8e76 0x8dc2ee884702aa 0x1e414f80bf1232) (w 0xdf4054863f002e 0x1e1c35b85f50c3a 0xcb200bc01b0d5a 0x14021861f0c82)) (q (w 0x1ab41be80170183 0xec421a86b70c3a 0xf0c14688b30002 0x1ca00bc5190a5a) (w 0x1cdc08c830b0b92 0x14b41dc808901be 0x25c2c586ad0f0e 0x10d401180910002))) (q (q (w 0x195c1c983f7005e 0x4414688b30d5e 0x14641be819f0aca 0x1eec3b140738786) (w 0x17ea057c0af0616 0x8dc2ee88470396 0x1e414f80bf1232 0x2bc05488c30c7e)) (q (w 0x1adc2fa861d0a5a 0xfdc21a86ad0f0e 0x22cc35786570726 0xf0c28c837d051a) (w 0x42c580730762 0xbc04885650022 0x14b4060819f0046 0x10d435b861d0d5a)))) (q (q (q (w 0x1594008828d1166 0xbc039851906fa 0x67c0488737033e 0x694302815480e7) (w 0x82a057c5950b52 0x4540dd8155039a 0x18413086a30aba 0x171c2ca85b9015e)) (q (w 0x2fe2c785d9000e 0x17fc040812503b5 0x99c0c181a100ce 0x1874351855d0afa) (w 0x2062cd85b50bea 0x6a40ae88550ea1 0x56a060c22f04c2 0x744033812d00fe))) (q (q (w 0x6bc0d6816d0306 0x1a8c040855d022a 0xd141a380bf0182 0xa3428c8337067e) (w 0x16d42e685f50c3a 0x171c1388391012e 0x1ac00d8089000e 0x9c42d785d30c0e)) (q (w 0x22406f87e50152 0xc5c00d80170772 0xf0c296837d00e6 0x1ab43c386b70bea) (w 0x10e4000828d1166 0x162c01180910022 0xbc21a84330aca 0x15fc0794007833e)))))))) (q (q (q (q (q (q (q (w 0x964117811304ce 0x6a40ae8751059e 0x10d404b858b015e 0x13f42c785d900c2) (w 0xf0c35687870d16 0x624296861d0f7e 0x244000801b000e 0x1adc2fa8023005e)) (q (w 0x1594008828d1166 0x67c0488737033e 0x6402080b4802f 0x1efc27e80170726) (w 0x421a80070312 0xf0c296851906fa 0x18740118091005e 0x1abc32b86b70bea))) (q (q (w 0x22cc356868b0f0e 0x67c2b28011051a 0x60cf802f0856 0x392003c23701b1) (w 0x150c2ce4011833e 0x38c007401781d2 0x600081988037 0x1ce2020c43311f1)) (q (w 0x1ce2030c779055e 0x10ac3bc87530d72 0x67c048802f007a 0x1ae2c1800108ca) (w 0x7641b58051035d 0x19c0b0864d0cf6 0x157417f81850136 0x117c0ac86470af6)))) (q (q (q (w 0x16ac2d985d70ca6 0x192c19b85f711f2 0xd5c21584390866 0x27404580890772) (w 0x1a043c3868b072e 0x1ab42fa85b50cae 0x1ac45986b70d5e 0x14b428c837d000a)) (q (w 0x67c01780230786 0x14600083190636 0x70c0be81c110a5 0x1ce403082cf004e) (w 0x1d4c3bc8747011a 0x67c048803d0022 0x462c1800108ca 0x1d3c22c80e9090d))) (q (q (w 0x9e39b82af0dde 0x1d0c38780170ead 0x62c01387350dbe 0x10cc21a864b0b2a) (w 0xc6c18c80510872 0x8c048802f075a 0x1a2c2c18001033e 0x195c1cb80970d5a)) (q (w 0x146400888b30d5e 0x195c1c9837d0786 0xdf400888b30d5e 0x102008c3c30a32) (w 0x1efc1dc818906ae 0x14b41be800501b6 0x2312002c28d0786 0x8dc132816105d6))))) (q (q (q (q (w 0x37c03c8187053e 0x10cc21a864b0b2a 0xe4c18d8319000a 0x18742fa86570f0e) (w 0x145c35b86af0d5a 0x14641be8011051a 0x67c01783c30a5a 0x160c04340058002)) (q (w 0x67c000800507ee 0x1d440cf80910e6e 0xb343da40018b16 0x8c41428078800b) (w 0x5e16287b28023 0xc5418782f10f65 0x20ac3d982f48047 0x11b2013c023058a))) (q (q (w 0xc41dc402f88be 0x1b5405886da8083 0x87c0e340519016 0x3444454061842a) (w 0xbf417d81c680cf 0x5e00b850080d7 0x11b2039c0010e4d 0x5c01140798972)) (q (w 0xc5410e82f2802f 0x1ecc3cd4023861e 0x8e01182d3058a 0x160c3da82cf0ed1) (w 0x5fa039c75100e6 0x1fe0d881b70966 0x1ce2c580730e6d 0x115a040c0970209)))) (q (q (q (w 0x130401a408786da 0x1da201ac8770966 0x160c2c587510faa 0x1da444b86fa8113) (w 0x2243a2408b8ea2 0x1d4401187688113 0x19d400087270e22 0x1adc30e85830b16)) (q (w 0x14641e1808911aa 0x864188400180e6 0x101c15d82aa80e7 0x5c42654089905a) (w 0x57404b87e2811b 0x1e3a048c25304aa 0x26e1be8399103a 0x217204ec37908b5))) (q (q (w 0x110c04340a98632 0x2fe1a58456816b 0x1584060c4c30675 0x38626d84e881b3) (w 0x195c2e1859f00f9 0x11ea071c6170c36 0x9a2072c4c10966 0x14c41240e98c2e)) (q (w 0x170c2cf80fb01fa 0x26a029c28901ae 0x26e0528289029e 0x29437d85590fd9) (w 0xb3c3a840eb812e 0x148c1be80910136 0x1e2402182708123 0x10d42df832b066e)))))) (q (q (q (q (q (w 0x1e3c40f882307d6 0xdf4144814f118e 0x1d42021c0d70a76 0xc6c0218113915a) (w 0x1fb437d80910632 0x148c45d85050a16 0x3ac257876508be 0x11ec01488dc8087)) (q (w 0x141c285825708fa 0x14c30d80ca8053 0x1f1a048c28904e2 0xf8445c40cb870a) (w 0xe430d8264822b 0x53c44d80530122 0xe4419b885d0b5a 0xf141be83190636))) (q (q (w 0x43b3405381ae 0x4663a286690123 0x12d40b980290a99 0x4a633487448053) (w 0x22e2096c5870ed1 0x4ee04881318f52 0xf8c1df80430dc1 0x1d8c45c838d075a)) (q (w 0x14e21980528087 0x141c021817301c9 0x244096813b1176 0x53441140438232) (w 0x1a8c03682ff04be 0x195421c85770d16 0x101c05283971106 0x1428f85550df6)))) (q (q (q (w 0x1da43b180d708be 0xa437087650ea2 0x12bc29d837d071a 0x4c425b8551077e) (w 0x44c08c80910086 0xefc45c40058086 0x1b61e286e08087 0x44a072c6bd0009)) (q (w 0x1cdc00280e50b1a 0x10d401888f8800b 0x198c07e88f10772 0x6a018c37d0b82) (w 0x197403e401b81ce 0x182430887870b86 0x39606b83bb00fb 0x22d208cc60b01f5))) (q (q (w 0x161c3a841318a4e 0x21020aac7690277 0x14ec3a54159896a 0x149c072415b8a6e) (w 0x1eb445c40e58156 0xb0c10086c082c3 0x5c6189831505a2 0x1eb40b9c8b90121)) (q (w 0x62e2c281858002 0x1d120d2c36d09b9 0x16941dd81b19082 0x1bec41682bb0cbe) (w 0x12dc114837d02e2 0x62c232809102aa 0x4fc47a4171800a 0xa0c07280e30562))))) (q (q (q (q (w 0x5643a280e581ae 0x55429385330ec6 0x62c05581710122 0x5ca09fc769000a) (w 0xe6209fc13f077e 0x195c12681d7003a 0x1e0a0aac5270fae 0x2a41cb41598cca)) (q (w 0x1f5c32b88930732 0x7401b40a98a4e 0x224c1268399072e 0x9a430b87d70cae) (w 0xde118852706fa 0x3f20b8c6710f05 0x3542e086630082 0xb9405480e88083))) (q (q (w 0x8c41be84350866 0x106419d40a984fe 0xcac41040d5881a 0xb9401b40e9831a) (w 0xde13f853b0866 0x51a0b9c21303c1 0xcea0a3c5330872 0x16941dd418b86e6)) (q (w 0x23c40b883030cce 0x14ec14980ab118e 0x3b20c6c0d70462 0x2a401b40ed83a2) (w 0x1b72054c0d7006f 0x6120dbc747022a 0x6e621580050156 0x22ec284850b0129)))) (q (q (q (w 0x3c37f8717022e 0x41c02c805707c2 0x1b8405880970102 0xb940b880c901ba) (w 0x19a40db823104fe 0x1405585330122 0x181a02bc58d0372 0x2a40c6405984e2)) (q (w 0x159400281850252 0x4fc04880570a66 0x1ffc04540578b1a 0x10b41db86630cae) (w 0x1d44011871101ba 0x20629d856506fa 0x582045c129000a 0x1d42045c08b0a8e))) (q (q (w 0x16941dd82b1061e 0xedc0b8866705c2 0xa0c06b823106fa 0xfdc1ce8666812b) (w 0x149c1be8661076e 0x1c42054c53b0156 0x1d4408bc4390046 0x14045853b012a)) (q (w 0x1a2c0f940058252 0x1a44304831b0117 0x59422f85ed049a 0x25614082310a4e) (w 0x49c32e83ff072d 0xdf412581310c22 0x49e14082310a4e 0x6a4094c16303c9))))))) (q (q (q (q (w 0x49c158830d040a 0x17bc47d82e105d2 0x36c06f81550c2e 0x624118853306fa) (w 0xeda093c0950502 0x21b40574131900e 0x24042f681ab03e6 0xa040c4823102ca)) (q (w 0x6b43ed88fa815f 0x814187804705c2 0xb5437087ef020a 0x49c04b80b10df6) (w 0x62414081310192 0x14cc1be842b0e4e 0x58c0b641058462 0x6b40d582e90396))) (q (q (w 0x185c2f7804711f6 0x36c06f81550212 0x8c4299837d0192 0x49e04a82810312) (w 0xe5c1cc800300d1 0xca4219865702aa 0x9ac41081310c2e 0x254370812701d2)) (q (w 0x8c4299852706fa 0xe14081890f5a 0xc5437882d30f35 0x17cc0d682050fde) (w 0x9ac09886190872 0x41c08580c9008e 0xc04b80b10dc2 0x1eb439381890502)))) (q (q (w 0x142a3837d020a 0x782001c2310a66 0x2134375406983f2 0x1874003812881d3) (w 0x1e140865f0caa 0x41638184a90e01 0x1d92083c7df072d 0x49e2a7810b8a7a)) (q (w 0x1ffa094c5470f5a 0x92c08286110cba 0x41629382b105aa 0x9340b18059000d) (w 0x8c432f85a50496 0x78502 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,2821383220921312106066000761063624067957301272),(2,626472921746141349424508084288),(3,3802437688902532920860240171548414732599967750),(8,933443362874238885030605004807),(11,1139516820879122591),(12,89464347826474012186419205),(13,87421443301508),(15,1044931881915957381),(16,1112507869511753861),(17,139101174309023),(19,139101174423721),(20,1121522215525195945),(23,107598678076773038438522916),(24,4638715631521038877419934330479605716133003284),(26,1139536614571671721),(27,1382806831538748313965050816297669233528193044),(30,15099961385),(31,117661570228361),(32,8437774575567944380423557481660423),(33,16711491673),(34,74357424264358147099312296),(40,810733705034899477),(41,6227608334984818756157881799054832657256930239697385054076953),(42,972864940955279495),(43,6235467919659425767489),(46,47189460025189667374672626098035130385),(48,12483698857),(49,887303695062114436),(50,14462598659849064669190),(51,693273021577830175329086578713),(52,1139531664823124145),(53,105015642783903),(54,83568857112661),(55,1040449725315408017),(57,106115624304826),(59,9187591054926460166291),(60,107603142224867673034735652),(61,113260906135695),(62,420608613980224896980885339000089253953556),(63,54408155911284314405404804),(64,5131868082776849220263201967890485),(67,123709958095055),(68,2535603292888878097688151082835997),(69,562195653678572653519840847991795253280772),(70,9335097462319832473769),(71,841834288957424684238159142931),(72,136346421878869),(74,257522661737839312978049310740),(77,2352977417767780825497491048996889),(78,123709823844497),(80,693273020434023943173495128069),(84,42041906201858204361988203650981502998),(87,1315901875013611364271249474913309293887406084),(90,123709823770783),(92,9334903781686459678748),(94,9335025395928627650713),(95,1067476821644902605),(96,139104127500494),(97,9187528004530670469273),(98,106115691372716),(101,9335174025162362724533),(105,1787959290313760772),(106,139103322218702),(108,139105067180238),(112,1062963875161702575),(113,423330872915592404688592335859543399645204),(114,262717595728909449933879521151200927096852),(116,136899399041048),(117,9335065910724698251285),(118,37479061866046405432614940),(119,12953510069),(121,886400735498763035595321565225),(122,105565196853300),(129,1022566885453503851782761398294),(130,189339822864805984666379853377530381179477981359652884),(131,19275672138467955724196203581304766484),(133,16712130662),(136,2535603289261842429467073706270749),(137,139100369002560),(138,136904298537113),(139,1139516819938992215),(140,93392766444406249623830548),(141,1139531116677685405),(145,484619914428539040190036082064241027481628),(147,16711876710),(148,136896043548696),(149,129756332302511),(150,2064449),(152,19608019702233996458672811654976421910),(153,495510283129988030049272807306374804742164),(154,19608019637851744244579809760379093014),(157,1572989),(163,217903744187042803861604737044),(170,567607605159135188218391230892956780216326),(172,93998336330025563111202838),(173,126456051982423),(179,881448370657337264749968433157),(183,93089686439286747905204244),(184,19608019702233996569380298245089411094),(185,9335043399330544623785),(186,15101255800),(187,1783494178157273166),(189,810742502202318997),(197,123709689569486),(198,232759326963799324054486687769),(199,30829305680793252013326340),(200,139103052759068),(203,139105000005820),(204,2064505),(205,113944505377854945593819144),(210,1076486769879949486),(216,16712007734),(233,762601591975068479025706147860),(234,37729560787594175271162140981191099420358994108438),(235,56494542827987555553604353461124644868),(245,139101174481053),(247,7261357684282907819923501408944169),(249,487333532955966191557898434356806246760452),(259,1819489987478298665),(264,2361444477154332344336),(267,106115355779217),(268,12953534641),(273,9335165015761937146024),(291,11363464596172608667668),(295,117108257234996),(305,1139548160047718581),(306,11437260579666835849238),(310,124825944559043676800860182),(311,2924825),(313,93089354384378223936118804),(343,139101174407316),(350,123709555400911),(352,1107986125795221654),(355,139100905971886),(356,139100905914525),(367,1135011022027219100),(369,93694961046367352297668639),(377,106115691282591),(383,108203214782563847118823462),(398,762606126775057607192802918405),(407,16644571233),(422,139101979844796),(424,767558489734897463723628347399),(426,20106967047813607907177487843408920596),(432,123709823844559),(447,12580949705037439074324),(448,344407298485793898796376122307242885414932),(458,12544200349672429617172),(461,16712130614),(474,12617996333166656798742),(477,11363577188362450542617),(489,16711868629),(492,16711868569),(500,12953551007),(505,9335079442971306139816),(506,93696104730989123407880230),(519,139102919524565),(520,139102919237789),(528,139101979811997),(531,217709812637772),(536,117658348167263),(547,106115624304815),(553,1013431976714764495),(570,9335174023512826806453),(571,1049447026616762533),(584,1121527164670107874),(585,1062977070912282788),(587,1071984270166769830),(588,1121523316177813670),(599,16711999657),(605,3481959),(606,16711999704),(619,131407143452876),(624,1067481217745010876),(631,11437508280944943357974),(634,157906306158329487247986210662206088093716),(641,129359564235807841105625138),(650,136904298651801),(654,136904701649049),(683,1572985),(687,74659582049377999683526804),(692,3481957),(712,217894373905014535678849130504),(713,216055242866692),(714,218254266122244),(715,762606126775057607192803090452),(716,8154438278809367519410),(717,222652312633348),(719,3514711),(720,36572293687334791498874900),(721,3514653),(722,3547445),(723,84931429423264009921380372),(731,216057927548972),(737,3514649),(738,3547417),(742,3547421),(743,3514655),(756,7383678546517717019819654160678953),(758,735371445984768881072695320617),(760,17281282455350844531259953460212400136),(761,3481897),(762,3547433),(765,217707194990636),(767,222105241501740),(768,224854020571180),(773,2531609),(774,1318510146938183532983522861252628),(777,2140029502323630850052),(778,125356473065513),(782,3547447),(789,107598382910851808959569961),(791,135802303979668),(792,12618009843965539008582),(793,9335174025162966974676),(795,3252551),(801,7221300422609028972431230869250068),(803,126035018231867610875183154),(804,130568490055422470280331314),(807,1032473428561865710277509947433),(808,125352446599209),(811,3416405),(812,2629943),(814,3514709),(816,2393611563733162676467502080507924),(818,2810167),(825,3514721),(826,11437526309087281061919),(828,2454463747326441678224943078383636),(832,3416421),(833,12953551031),(834,106115557105821),(837,3383655),(839,2231322579063310946018978504687638),(840,2109620692288900960889202582781972),(842,19608019702233996569353263451172159508),(846,125356406153333),(849,124826092412252981700476978),(850,106115490046097),(851,139101174423697),(852,990909030103941189),(853,130307430326404),(856,136904768757913),(857,84628054247701536751951879),(860,1139536063003795624),(861,93696104726487173115076646),(862,2064481),(863,68916889132195395157598356),(864,9298230997419579277484),(865,3383679),(867,136904768757784),(906,8412562074958963245224),(916,963862685744357416),(953,421967249968927848407219898209318868238340),(961,103367511432038939215175702),(962,869294245831483545),(963,3383639),(964,3383607),(965,139103590383803),(966,26599504225741491178561561),(967,693272719272588296476533399572),(968,9335079442970970595496),(969,139102986346669),(970,84931392682915844300881942),(971,12617996333166656643094),(972,93694961032856553415680031),(973,106114684649631),(974,762606125262424593148619759641),(976,139104932896988),(977,14094442940699136213054),(978,136903761535060),(979,119305065365528),(981,119307280253024),(982,119305065463832),(983,2548021),(984,11363739315200122454036),(986,12953551017),(987,1040433780048076967),(988,1121523858617925656),(989,139103590645948),(990,16711950551),(991,93696104843579114092019731),(992,14496497750),(993,16711876791),(994,138555109081185),(995,1139548159443738805),(996,139104998891581),(997,3088693),(998,139100838273117),(1000,139102986404027),(1001,9335025395928627650708),(1002,16980123831),(1003,3416373),(1004,139102986543292),(1006,138553498476640),(1008,119307280253014),(1009,19275915559573569796066474858350149652),(1011,855784546259771542),(1012,139102985756733),(1013,123158188204128),(1014,1139548159779184797),(1016,1892472),(1017,106115489980583),(1020,1139534415213011140),(1021,93091568025198314727579684),(1023,102762273731957281459183645),(1024,12953510045),(1025,136904768676053),(1026,11474298200596664598550),(1028,106114684543133),(1030,11363577185613537116185),(1031,1572961),(1032,85767611424789),(1033,103366375415941),(1034,9335115476717939490980),(1037,767553956484439344097144332313),(1041,19275672138467955724196192034754838548),(1042,103366404595866019574505497),(1045,139101174472878),(1046,102763306749625409194074141),(1047,1116992775226073129),(1048,972877037260972165),(1049,106115557138609),(1051,8486322015906839584791),(1052,102762421323925919113617413),(1053,16712122597),(1054,139100369068205),(1058,12953493677),(1060,136905708282069),(1061,16712122599),(1062,2040039),(1063,963857191877664901),(1064,9335065929974877429893),(1068,56494542830464644668688735767208443908),(1069,79167588868105),(1074,693273020434064477219409002513),(1076,9335043396581295685780),(1079,139101979713693),(1080,1076466426632970421),(1082,9335178537006515265704),(1083,139105000005852),(1084,1139548160316154044),(1086,3689691126247949647876),(1087,130857722839121),(1088,139104060407987),(1089,287230502265566441726428758036),(1090,1139540463198052540),(1092,990910679573217413),(1093,693273020434118519865450110998),(1094,16712122473),(1095,103065206037019005284663316),(1098,1139540462862344349),(1100,11437373169657520111647),(1101,215427259092119380839597580313),(1102,20273120547284908781218140492195577876),(1103,11437512780696078508057),(1104,136905708183705),(1105,93091568025198314727579668),(1106,136904768757975),(1107,16711983320),(1108,139104127328388),(1110,139101174407337),(1111,99517749035029),(1112,127005338443912),(1115,93998484012079937745469490),(1116,16711876777),(1117,16712122537),(1118,1062977069301235887),(1120,16711983287),(1121,3763487110841554223108),(1123,1906764406487444022121956890583060),(1124,83572547723273),(1125,1121531562716569813),(1126,887308094182588581),(1127,584377824689863841435209760933),(1128,71335183677961894706446504),(1130,113643491678315717419524149),(1131,56830784658964547859598668365763633174),(1132,1022566885453503855081363529753),(1133,103367511535625029246705686),(1135,64079783865152981351202841),(1137,116561924366501),(1138,1139538264174731440),(1139,123709823844557),(1140,12953452605),(1141,954848886466486293),(1142,1013430876867526809),(1143,71939646596761015184359593),(1144,103367511432038389324652566),(1145,864795044384989340),(1146,11437373172956055117849),(1148,3763541157889266212870),(1149,767558491468922935149192454185),(1150,693273021504043199033845661704),(1151,1062179152141161841785389129750),(1152,31133566349611409837785129),(1153,103366736641765694752874521),(1154,71335183677961894102401192),(1155,15100870713),(1158,93091014622876103306788905),(1159,19647184611749197334495236),(1162,1071986468787191953),(1163,693273021577830168731614085127),(1165,67963718160773255231715762716331360260),(1166,1013432526336262303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675448,get4 s2675448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7418a8205035d 0x1c0eb8399002a 0x149c0aa85ef020a 0x1e8a003c2810462) (w 0xb54187857105c2 0xffc47c83590df6 0x1ffc1cb83f707f2 0x1e1c361865d0c62)) (q (w 0x59412686090c22 0x14cc293837d000e 0x36c140842b0462 0x7ac37d400781be) (w 0x19840b8840105c2 0x8c42998527000e 0x1c42003c2810856 0xb840b880dd07d2))) (q (q (w 0x2c437d82d5061e 0x10ac3938281000e 0x14cc00280030252 0x1d12001c7510462) (w 0x1d4400180078faa 0x19fc2fa808a8007 0x117c0b2846d0d12 0xb3c39b401d8462)) (q (w 0x1cdc41d86b880b3 0x65c11187368117 0x1402c808b0a0a 0xe3a8800301b7) (w 0xe640d084670e59 0x169432b80fd101a 0x198c2cf85030b8a 0x1e0c09885530cce)))) (q (q (q (w 0xdf406b82310152 0x2192054c0ab0a4e 0xa54393410582ae 0x67404982788253) (w 0xc418c83988127 0x203430887d70cba 0x1f5c0b2880c8063 0x23d409fc61701c6)) (q (w 0x556055852701ae 0x14cc1be81650061 0xc606b80ab0a4e 0x20342e281a101f9) (w 0x1e0c03e81310cce 0x149c1be80d70462 0x7542df41318156 0x57c0d0860101fa))) (q (q (w 0xba4175826b101a 0x8c40aa80e300fa 0x149c299837d01ae 0xc2098c1310156) (w 0x1d92018c0ab012a 0x4c20aac745012a 0x55e3a281318a66 0x212c09480ab02aa)) (q (w 0xb1410b41558e4e 0x57e17b86a50626 0x1404587d502a9 0xb4c466408b8006) (w 0x13040cb847908f6 0x21d439b41558e92 0x10cc01841618a0a 0x4a429981310152))))) (q (q (q (q (w 0x91c3e483968063 0x1a2434385a50cba 0x117c1c084b908da 0xc43a5874902ca) (w 0x4a4055852706fa 0xc423281568063 0x22c2a0853d0a0a 0x1c9c00280030252)) (q (w 0xbb40b84003800a 0xc06d40058872 0x9d43f980448007 0x8c409f826a8063) (w 0x190a022c0d70a4e 0x15cc2d286810972 0xedc1fb86670cc6 0x14cc293837d1106))) (q (q (w 0x199c2d282468117 0x14cc04587830562 0x1fa4321408b82ca 0xc3a840a9848e) (w 0x11605580448007 0x22b406dc4750d71 0xa098c2cf07c2 0x11a41cc413f911a)) (q (w 0x198c2d28657101a 0xdf406b87830cce 0x1c9a0abc0ab0a4e 0x68c40641638942) (w 0x14ec06b804500fa 0x5fa022c0ab0a4e 0x2043a2407d85a6 0xc08584a10e4e)))) (q (q (q (w 0x1cda040c13f0a82 0x128439380810226 0x1ee409f80030216 0x206001849d0a8e) (w 0x11ec16982cf1199 0x18cc3b1411388f2 0x141c001849d071a 0x4fa040c081027e)) (q (w 0x45c0ab410b8216 0x22b439b411782c6 0x58c3a2811702af 0x150429480030216) (w 0x552085c081027e 0x12741218129008a 0x67c0b04045833e 0x15042838505008a))) (q (q (w 0x2ac29380e4808b 0x394319874881cb 0x15042948507071a 0x4fc040810b093a) (w 0x98c39040e58006 0x1cea08bc5050e5a 0xe3408b8633115a 0x3942838003093a)) (q (w 0xc040810b008a 0x12001c751027e 0xb4c1a6400581ba 0x11ec01588cd0646) (w 0x118c26084a708f2 0x11600180908057 0x14ec002c2310009 0x20f43c581c68103)))))) (q (q (q (q (q (w 0xb3c187831503f2 0xe00187668123 0x24645680910d71 0x3960bc834d0645) (w 0x1629682850009 0xae393802b0ca1 0xaa085c2970e4d 0xc1218045071a)) (q (w 0x139c260817e8057 0x1edc26c81b3003e 0x1ed416982c51056 0x127401582430452) (w 0x1c82015c765008a 0x1ae408bc73b094a 0x11e40728736827f 0x4fc23184c108f6))) (q (q (w 0xc022849d071a 0x136427340e58056 0x45c41584c10432 0x127407282c5059e) (w 0x1ed40158003008a 0xae3b2802b00b2 0x17cc25d816703e5 0x148c30b86190d02)) (q (w 0x116118816508be 0x425187b50e4d 0x1d12072c02b0006 0x8c3888005004e) (w 0xc00084a30e4e 0x17c02e40018056 0x439b4003825e 0x190a000c0e5059e)))) (q (q (q (w 0x195c34083970f9a 0x1ca002c5270fae 0xec02d402785e6 0xee0b983108057) (w 0x65c273856109ad 0x11e40f181dd069a 0x1304231847b120a 0x129425187550eae)) (q (w 0x1d4202dc49d033e 0xa1445140018002 0x17e26184ec80bb 0x71a039c58d0001) (w 0x14342b1849109b2 0xadc1bf40e5898a 0x4fe1fb8191072e 0x4ca0aac4c5038d))) (q (q (w 0x16942b4891b0d32 0x41c32f865b046a 0x1f8c18c831b072e 0xdf4293816508be) (w 0x184a083c4a10156 0x1a8c0b782350466 0x1a2433f81e90b4a 0x154c2b1846d038e)) (q (w 0x10418d84b9098a 0x143f185730ae2 0x128422f8005827e 0x2ac3b1876502ca) (w 0xdf42a580730f5a 0x414885270a66 0x2ac00241338a82 0x1cc3b085150dc2))))) (q (q (q (q (w 0x1d8c3b2816508be 0x1fc41be8133093a 0x414885270a66 0x128402288fa800b) (w 0x1d8c3b2874505ca 0x400281338522 0x1639b85330fe2 0x15a4017c4a1005d)) (q (w 0x91c1c0860f0972 0x183209fc52702ca 0x32407b827d05c2 0xb7408f81230116) (w 0x6bc0d481c90302 0x19bc34c82070bd2 0x8cc083891b0b36 0x17cc2b48041046a))) (q (q (w 0x1f5c18d889d0f0e 0x154c2b186090c1e 0x4fc12387e30a22 0xdf40b284a108be) (w 0x149c15883010aca 0x2ac29980010522 0x15043d687650ec6 0x1fc42a080730a9e)) (q (w 0x56c0994005800a 0x1cdc3f88001000a 0x23440cb40058ece 0x12c426085050a0e) (w 0x14045c83b0083 0x238a002c7270ece 0x143423c847b069a 0x3de25884c1032e)))) (q (q (q (w 0x252083c4a70925 0x19941db40958942 0x960128062823f 0x1efa031c3d110a1) (w 0x146c46a41238a76 0x17628d805c8267 0x206a09fc5250639 0x14e447d41618516)) (q (w 0x5b6140890082c7 0x59a079c53901e5 0xf2448141678a46 0x39625580e482df) (w 0x231a0b8c28103dd 0xa042f64173878a 0x226290808882f3 0x1120c2c4b10c65))) (q (q (w 0xf1434a40458502 0x76250801c832f 0x7ca0cec52310b1 0x222419241a382ca) (w 0xe941a7855108e6 0x10542b683db0a12 0x58a0d4c8490a0a 0x14940bc41638502)) (q (w 0x116250804482f3 0x68a00ec5250039 0x2ec31741a38502 0x141c0c240bb85b2) (w 0x106c3c841859076 0x3404941ad85b2 0x95438a80c70382 0x3611e85411026))))))) (q (q (q (q (q (q (w 0x16fc345857705fd 0x3240c080fb032e 0xb1c03582c104ea 0x1bec0a7800d05ae) (w 0x1d8438884a1035a 0x8f4299838d0ec6 0x3c42a080730eca 0x20ec000829b028e)) (q (w 0x1eb43e1400d8a82 0x144268073001a 0x21bc05a833a801b 0x1c4437d81910822) (w 0xa1c2c68761028e 0xd0c47c406b8002 0x26c4118189030e 0x10cc3c484ef04ca))) (q (q (w 0x1e3c0b983570b7e 0x35c035814f1136 0x1d14172828706fa 0x83c2f8406b8002) (w 0x424367804702a6 0x2dc00780e700aa 0x156418817d04ae 0x37421c815905c5)) (q (w 0xac416b80550e22 0x6b428582230df6 0x1cc3d687610a9e 0x1d943b181890942) (w 0x14cc1c6884d030a 0x43a282e5050e 0x14006806b0dc2 0x127402b400d8e4e)))) (q (q (q (w 0x15cc2b1815480af 0x24e164806b8ae2 0x3400080570361 0x14cc01b818c816f) (w 0x159439b80d70b1a 0x1cc3dc40378002 0xdc0008057018f 0x14a01bc00d016e)) (q (w 0x226c0b9882306ae 0x1fb437d814f0136 0xa43b185050a46 0xa242c687610a9a) (w 0xdf41c6856501ae 0xb9429d8057033e 0xdc05b80c70002 0x36006800100ae))) (q (q (w 0xde34585f30345 0x1a3413583af01e5 0x32029c1890c2e 0xbb43cc406d80da) (w 0x1d1404a81268137 0x1b428a87270e6e 0x341df83c10ec2 0x1d8c020854e812b)) (q (w 0x25600683bf012a 0x1a3413283af0919 0x1d8205bc5370c2e 0xcac48740c78782) (w 0x123418382370472 0x15d425d862d0c92 0x1a3c30c87890c3a 0x37421c814105c6))))) (q (q (q (q (w 0x154340871102ce 0x117c15882d7016e 0xdf43b182230a46 0x14a42858907077e) (w 0x62417280bb0df6 0x1d143b281850e4e 0x153c29e8515071a 0xefc0638551093a)) (q (w 0x154098875080ab 0x3404a806d018e 0x1b61b786ce80ab 0x3602a80430019) (w 0x1d9a02ac43d1239 0x9b42df400d801a 0x2ee0398760812b 0x1ce3b080c700e5))) (q (q (w 0x1cc00680eb0dc1 0x1afc43440c7800a 0x153a073c41b05b2 0x1b82079c3e10abe) (w 0x39c07981099022 0x37408f8898824f 0x31a08fc53b0872 0x1cc006809701e6)) (q (w 0xdbc22b4005800a 0xe340c28004818f 0x2bc06f826a800b 0x2cc11880450312) (w 0x1cdc3b284a1013e 0x1c9c1c783c50ec6 0x241c28e815b0e8a 0x341e286e10a2a)))) (q (q (q (w 0x25c093800500e6 0xe340c2800d00e6 0x11602a8456800b 0x1cda002c0050ecd) (w 0x156370800d0156 0x1402a81150175 0x1b1a02ac0050086 0x4006805701d6)) (q (w 0x10c00280bb00aa 0x1c9a002c767000a 0x162c000400d8ca2 0x41a000c0050786) (w 0x71a002c463119e 0x1d92021c2c70fa2 0x23ba02ac763093e 0x71426c88b1007e))) (q (q (w 0x1f5c34080a8807f 0x1e5407d405782ca 0x1eea039c383019a 0x1625384c1000a) (w 0x24a04fc41f1129 0x11fa054c2d5088e 0xc52057c4c90642 0x5fa034c30f00d2)) (q (w 0x2ce0d9801f03ce 0x1bf205dc0e50ae1 0x63a066c4150836 0x40c1db82eb0706) (w 0x35c29d878711b2 0x3ae292859681cb 0xea079c3210675 0xee06686fb05aa)))))) (q (q (q (q (q (w 0x1bfc3b683e70fa5 0xe41bd816f0076 0xeb40cf818f0022 0x1ab43c383cb0002) (w 0x35c141853304d6 0x23d417582e10462 0x5ba008c6b70c3a 0x1e1c08180e50072)) (q (w 0x1a201cc42b01ae 0x8643cd403b85aa 0x27a066c2d3058a 0x27e20f82d50176) (w 0x24e04982f90151 0x15b41d584c50049 0xd9422485610712 0x8ac22b80850106))) (q (q (w 0x105402388c906f2 0xbac0c183f4804b 0x2ee06f8350810b 0x116c1b0840f0315) (w 0x1aa206fc3dd082a 0x39602b864f012e 0x15cc2b184c5004d 0x1f5c07540278ae2)) (q (w 0x1e6409a86170242 0x3741188243105e 0xefc25e8766820f 0x7ec4154115878e) (w 0x2da090c313062a 0x24343eb80530af2 0x62411884a108be 0x2de1e3876680a7)))) (q (q (q (w 0x1a4c170861d02c5 0x8141588171061a 0x5b402982b90566 0x12e4340802e80a7) (w 0xa0402986fa824f 0x10439380bd0ec6 0x90c2a788b90a12 0xefc3e187450a6e)) (q (w 0x2dc3b286e1101e 0x1542029c3c9022a 0x1cdc45c80c38186 0xf2402980b70dc2) (w 0x6240814053877e 0x62404a80fa816f 0x68a04ac0d70462 0x17cc25d80eb015a))) (q (q (w 0x8c430b86190fae 0x21fc22841158502 0xc4a098c3f70ad6 0x92a0a0c2c50432) (w 0x16fc3eb878711b6 0x54405180fb0b82 0x51e11880d70506 0x92a066c0cd07d1)) (q (w 0x1e1c1db879709e2 0x53e2e085bf0fae 0x54e1d288890d55 0x4120a7c14f01f5) (w 0x2b413941558b86 0x135434d85930b6e 0xcc27c858103ea 0x4dc1da83b706b6))))) (q (q (q (q (w 0x1f5c2e7859f0d92 0x186c30e810d021e 0xa043cc81350c2e 0xce11882ed01ba) (w 0xa6406880a3029d 0x2de06e80b6815b 0x186a086c5890ecd 0x37447a828311fe)) (q (w 0x28c0a88094821f 0x2de05b8726812b 0xbb406e88050f31 0x10ac0a18032826b) (w 0x18743c388d68067 0x14b42a486b70d5a 0x134c268806482b3 0x1b242c08593026e))) (q (q (w 0x134024804f0b9e 0x186c30e84f90706 0x6240b0811f0b22 0x19606882ed0516) (w 0x13a209bc6091219 0x1b620adc4c503be 0x1b5a0b7c6f3028e 0x1baa0b8c6f1028e)) (q (w 0x1c9a0b9c703028e 0x13dc2d3417d8502 0x4da0a7c14f01f6 0x62406b87010206) (w 0x4de118816f028e 0x15b20a3c53b028d 0x2dc388415382a6 0x5f4118890d0c12)))) (q (q (q (w 0x1c0c019872e816f 0x15ba0bfc5290e36 0x2dc3b1418389c2 0xeb4218817f0e4e) (w 0x14140a08182816f 0x15bc09386168283 0xac40b1852502ca 0x5fc05b87270ec6)) (q (w 0x173400140b78a0a 0xea43658677012e 0x80419283710262 0x20ac010812b03d2) (w 0xfdc158856b0612 0x1074207833b06a6 0x1bdc0a1850502a6 0x228428480bd0f86))) (q (q (w 0x2dc386887907be 0xeb4218814105c2 0x2f42a887c3097a 0xf7c45085050a12) (w 0x20ac03881388007 0x47400d800f05e6 0x1dc43c82d3058a 0x10740018021064a)) (q (w 0x10420780bd02a6 0x22842a885050a12 0x45444c400387be 0x62436a86e9001f) (w 0x5cc0b78171026e 0xeb421882b105aa 0xbb4087401b82fa 0x169400c80ea8043)))))))) (q (q (q (q (q (q (q (w 0x7401786890bea 0x8c429284a102ca 0x1c9c3b180198312 0x15bc20f84b902fe) (w 0x14140be801b0ae2 0x53a00ec53d0a52 0x10615880b90146 0x1bdc017826f1115)) (q (w 0x15c42b7841f0972 0x4a429281650082 0x1d2c39180d10292 0x7438686dd0e92) (w 0xc0428285410a7a 0x26a00ec3ad0862 0xcc380402f8f12 0xbc304890d0083))) (q (q (w 0x6c0b781710902 0xeb421882b105aa 0x6e0be82310a76 0x1c2437980210db1) (w 0x1b5c00786d48043 0x524032400f8312 0x10c404a86f1005f 0x1ba2032c53b075a)) (q (w 0x1b52007c065001e 0xce29d86d70066 0x28c445860b01d5 0x35c11886fb00cb) (w 0x10438c40718e22 0x84007803300e2 0x1ba2007c17d0a76 0x10c400c8719005e)))) (q (q (q (w 0x230a010c53b075a 0x3ec3598099014e 0x5241a988d90b7e 0x20dc19d813505da) (w 0x1c9c010871b0dd6 0x22542b884b90ac2 0x3c20f809f0842 0x10c412e817d0036)) (q (w 0x1f5436e400f875a 0x1943c387968037 0x1bec03380d10b7e 0x1d8c1d684310e22) (w 0x4a400d40218036 0x6e00787270042 0x14443a280c50061 0xb5444a8571098a))) (q (q (w 0x3c00d841f013e 0x3e001808b003a 0x4fc0f887730071 0x1f5c3c4810311b2) (w 0x1cc07d85c10b7e 0x54415c82b301ae 0x1cb436c816f0146 0x14ec1d687290de6)) (q (w 0x165200dc17d0462 0xba42fd82110096 0x48c05d8085039e 0x45400c83f50356) (w 0x6240bc816d0942 0x3a40b282310a76 0x7618086d50dd2 0x12ec0d5804d0345))))) (q (q (q (q (w 0x18640bc81650942 0x62404a826b0e02 0x8606b82310a76 0x28c0a8811901d5) (w 0x84426877b0e06 0x8c400d801d01ae 0x107c049401b82fa 0x1f0a00dc01b003b)) (q (w 0x151c00086dd0f4e 0x170c42d81008043 0x1d14123861102be 0xbe0a880a30562) (w 0x15340c185110061 0x1204017874505ee 0x1c9c1cd86fb02ca 0x6e00d80210ec6))) (q (q (w 0x6c010c84d0ec9 0x6c09486e08037 0x22c001800f003a 0x203c08680530e6e) (w 0x7c03e856e8007 0x11e2007c0b30366 0x6e26087a1073e 0x141c00d8121001d)) (q (w 0x12dc45d85051172 0x434001880f0452 0xd42b080f28007 0xf7c061400f90ee) (w 0x7e16780da803b 0x12c441d85070035 0x16343a8801f0d72 0x32a00dc003021a)))) (q (q (q (w 0x142c40782cf0b32 0xc25b88b91176 0x18aa001c10d0036 0x143c25c83ab062e) (w 0x13fc03c856c8037 0x1054072890d0a1e 0x15c2017c1650d02 0xbc15888850036)) (q (w 0x1a0420a8057012e 0x9243d786748037 0xbcc1188717005f 0xac43ea83130e8e) (w 0xc6162821905a6 0xc2017c231005d 0x1cac3ba803182ca 0xce00180690216))) (q (q (w 0xfa43a386750e2d 0x49408340358faa 0xbc21c87d701d6 0x1c5c17086170462) (w 0xfa418780350e8e 0x5943bb85330faa 0xcc20f86ff0062 0x1cac3ba810b0d3a)) (q (w 0xbe00187390eee 0x10e4018c13d0159 0xb1410c879b0e12 0xf2c29982b105a6) (w 0x1b6401d86f300d2 0xce06f84150e62 0x1adc35785a50035 0xd61e586e08037)))))) (q (q (q (q (q (w 0x14cc252801b0a92 0xc4380403981be 0x1ba438c83cb0872 0x14cc10c879b0072) (w 0xb4c16a82b101be 0x105434e8069058a 0xc60198767120e 0xd5407f80970049)) (q (w 0xeb438580d1027a 0x152435b85c50dea 0x14cc06f86db0796 0x45c34e803b019a) (w 0x241c018873f0e42 0x13a2012c02f082a 0xbe1b6808706c6 0xc623f817b0755))) (q (q (w 0xb14415821901c1 0x158401880f306da 0x15b4169850d0a1e 0x13043b08415110a) (w 0x1dda012c003004a 0xce01280030fd6 0x15241e580df0dbd 0x1c943aa805b0036)) (q (w 0xcc48380250b16 0x9407a869d0a5a 0x19640b1401b8ece 0xb9c0a5874d060e) (w 0x7e438e86d104ea 0x11410281f70436 0xc8426d836d09d2 0x241c01881c701e6)))) (q (q (q (w 0x1d6439f87310562 0x2bc017833a8063 0x1df401881e303be 0x143c2b185610aae) (w 0x1444085050a1a 0x6c26088770f76 0x160128033082a 0x562001c0030ec1)) (q (w 0x6e06e843905da 0xfca012c0b50dad 0x155c0018005082a 0x11dc12b402f8ece) (w 0x3cc1b684db09ca 0xd82018c50f0756 0x2bc40a833b0746 0x1e4c021803104a2))) (q (q (w 0x158428684c11102 0x1401788770f76 0x1aa002c003082a 0xa1400d402f9056) (w 0x18445e81c68063 0x13042868563011a 0x65424b40338966 0xcc42898545095a)) (q (w 0x2c004845d0482 0xeac18b832508d6 0x12e4158824b012e 0x15841c4856d0ae2) (w 0x260e284150672 0xcec261837309d1 0x2ca004c2290012 0x10542b0856d09be))))) (q (q (q (q (w 0xba43b980108017 0x1b8447a80990146 0x92404b816b02d2 0x130c44282b10496) (w 0x240ff800b0676 0x1abc30e85a50d02 0xa1411881330d6e 0x7a406f8229075a)) (q (w 0x97434e8415005e 0x6c011870a8013 0x2e06f86db051e 0x1c0415880a300b9) (w 0x169417c80a9004e 0x2435b86e90e32 0x37c00580310266 0xd434e8415005e))) (q (q (w 0xac03f400981be 0x3140c987e7109e 0x70411480170d4e 0x4400487448023) (w 0xeb406f8415005e 0x70401f80548013 0xbc00483ad093a 0x260028003082a)) (q (w 0xb3c3e380d91109 0x2600184150012 0x60410180750e21 0x187447a826b05c2) (w 0x8c401286b701ae 0x2c01882850266 0x13ac24e852d01be 0xbc26d822906da)))) (q (q (q (w 0x1a740088745082a 0x10540178035075a 0x1400488ad01be 0x1d9a004c7670006) (w 0x3a004c0090aae 0x105400488770066 0xa002c0050006 0x43ae80050352)) (q (w 0x1eec28681128007 0x71a002c4c110ee 0x13405040098436 0x3e0cd85488017) (w 0x1e6a008c535113d 0x5e42283e91066 0x147c058888f1059 0x8e20684548037))) (q (q (w 0x1b82012c0cf06a9 0xc3b54027879e 0xc6001875e8057 0x8c01883d10eb9) (w 0xd61e787668067 0x3c01cc8c90e4d 0xf5c15e833a801f 0x23b201dc40d0832)) (q (w 0x115421d83610316 0x8a01dc03b07ae 0xb40ce40238876 0xb641c80fb0202) (w 0xcec07984130749 0xce21e8032807f 0x8c430480370c1d 0x10ec2058454806f))))))) (q (q (q (q (q (q (w 0x6e15d801a8083 0x91a021c41311cd 0x23e2022c0a30576 0xd1c43e404b86ae) (w 0x4bc1ca808f0092 0x197407d800b0202 0x2e05285c30b46 0x8e40918383116d)) (q (w 0x14e1bb805e8093 0x156404868507d1 0x3f202dc22b1229 0x43b840398072) (w 0xa6447e405f8ede 0x66140801880c3 0x2ea032c2810109 0xa440e940678a76))) (q (q (w 0x1861e7806080d7 0x122038c2310345 0x3c401c40498a76 0x1ce1e280e28073) (w 0x662007c0f1001d 0x8a400640758002 0x148415d879c80ef 0xa8c150826880f3)) (q (w 0xdbc1ba833a80fb 0x54009869080ff 0x5e43fd81ab006e 0x59422f82310312) (w 0x4c28a87448027 0x12743b282b10ec6 0x1ac425e83e9114e 0x4ec393890707c2)))) (q (q (q (w 0x5c09d40158a42 0x1bea00ac0150e6e 0x1e142ff81770222 0xcac3a8859b0b2a) (w 0x59c11b848d025a 0x134c34086470976 0x1a3c30b861909a2 0xbb406e84391132)) (q (w 0x155400a80490e22 0x117c000837d0ed2 0x1d74285849d0a46 0x1f042a887630312) (w 0x241c393801d0a9e 0x151c29c88b9114e 0x1d1429e876507c2 0x1cdc1f087c30a9e))) (q (q (w 0xfec0c4804a802b 0x9ac41283b70806 0x1e243c3839700ce 0xdf42e085bf0cae) (w 0x147c06b853b078a 0x67200ec0ab0462 0x18dc3b1865d02ee 0x203419684990c22)) (q (w 0x68419383570eca 0x20941db81810312 0xdf43c4878704d6 0x13448b82310a76) (w 0x43b4801d01fa 0xde1e280ab01ae 0x75c0d080730245 0x182432a880d01d6))))) (q (q (q (q (w 0x245c07e804d006e 0xdf411880ab003a 0x147c06b853b078a 0x1cda00ec0010ed2) (w 0x1c9c145801d002e 0x5e03a87670ea2 0x1c4408f81890041 0xa2c1e2837d002e)) (q (w 0x5e03a87670e4e 0x1c200ec43f08a5 0x185c3eb80eb014e 0x8630c84bb0be6) (w 0xc4a004c2250011 0x1cda01bc30f1066 0xf4402040498122 0xabc1d080688083))) (q (q (w 0x435e404b859e 0x151c3d587e10f4a 0x4a033c7c3009b 0x1494034c20511d2) (w 0x5601e801502da 0x5b4292817d00d1 0x16143b0403d8e4e 0x1cdc00f80698ed2)) (q (w 0x12f43b28015007a 0x1d8c25b8727093a 0x19c3a285510962 0x18543934015809a) (w 0xf8c29f88bb1076 0x21c4360403d8ec2 0x8a425b80290f6a 0x1ef43af8001002e)))) (q (q (q (w 0x2114180875d007a 0x1a2014c6e1006e 0xa601483db0096 0x6ac07c815d115d) (w 0x16c36788c9028a 0x23c43ae8043099a 0x170c2cf8761099e 0x186c2c2868f0be6)) (q (w 0x6243b4845f0c32 0x7c3b1828b02c2 0x12dc25884390e4e 0x15443e0850b093a) (w 0x14d406780290a9e 0x1b843a287650e22 0xbcc170884d0a8e 0x1cdc0778845006e))) (q (q (w 0x13c108401f802a 0x6ac0e780650d76 0x5b40bc80210026 0x14c40b284a10032) (w 0x1af2009c1890462 0x10ac0a340198faa 0xac416a875f0df6 0x8a445d83150a7e)) (q (w 0x18440a8800a8043 0xac416a83bb0df6 0x119400280f707ee 0x1d7429387270506) (w 0x2e001875f1006 0x160413480d3084d 0xe5c170831909f2 0xfdc1888839072a)))))) (q (q (q (q (q (w 0x133c26c802f1056 0x10bc22840298a6a 0x1bec0a88401005a 0xcec275811b06d2) (w 0x1b3c029802900de 0x19cc00881050e22 0x1e2436185c30cba 0x3ac3b286090c22)) (q (w 0x2ac00587630026 0xc04401875d0a4e 0x1d7c39382310506 0x16143b480210006) (w 0xa600f80190e8a 0x1d943b185250025 0xb614184ab0962 0x3ac36781550c21))) (q (q (w 0x1d743b1822b0156 0xb4401800b0052 0x8439380030ebe 0xa0c11885850ed2) (w 0x7c18080190e8a 0x1d1401687268017 0x1d7c40187c3096e 0xf2400f83010eba)) (q (w 0x1b8400583bf079a 0x15437d400b802a 0x2043b4801b0e22 0x1d743af800106fa) (w 0xa0c1df83db07aa 0x51438840198462 0xfc04b80f9087a 0xd841d386cf1192)))) (q (q (q (w 0x1bec20b8455013a 0x1d8c3eb85c300f2 0x9ac00986170c36 0x1d943b481890a42) (w 0x232c25e80030a12 0xa0c06b80170eba 0x1c9c01685350462 0x1b843b080191172)) (q (w 0xc0400f80150016 0x4c452875e8027 0x6445c8727005a 0x5400f86e10602) (w 0x112009c00b0ec2 0x5e393812902ca 0x12bc27681a509cd 0x169400b8229096e))) (q (q (w 0x20b4044865f0972 0xefc1ea875f06fa 0xb7c3ae85550f86 0x21243b487630df6) (w 0x1f5446088010d06 0x1d8400987450a82 0x7c121800b0dc2 0x7c4076400b802a)) (q (w 0x4e135826900fa 0x1f7200ac22b0105 0xf5401140178b12 0x6e20d845a8033) (w 0x4ea00fc00b0ea1 0x43af40218016 0x6a43de875d0053 0x962978024805b))))) (q (q (q (q (w 0x1cda017c2af0e6d 0x90c46f40378f8e 0x11612188f2807b 0x1cda025c24300a1) (w 0x22a43fc404d81ce 0x1da2027c88500c6 0x1f143bb40518002 0xfdc0024017802e)) (q (w 0xbb427a849d0ca2 0x1d1428c8727004a 0x1f5448386e1027a 0x3c0a686ce800b) (w 0x14e20c87d8801f 0x1600280cd0e21 0x15609987cb0f61 0x1adc09e861d0025))) (q (q (w 0x4cc02a80250cf2 0x4e11880cf051e 0xc2012c41506c1 0xc2012c02507a2) (w 0x16e37080558076 0xb6012802d00bd 0x1c14368841b018d 0x17e3c6813d028a)) (q (w 0xd402f80cd0e39 0xb421f87bd0ede 0x115a016c05b004a 0x1e3420d814500da) (w 0x10fc0668711007a 0xb43ae8029079e 0x9612e802500b6 0x6d41bc807b0029)))) (q (q (q (w 0x11c0d38727044e 0x1b3c2e1815d00c2 0xbb40a2861b0b42 0x2ac24e878d0022) (w 0x560128711019e 0x52016c49d1149 0x1d7c0168767019a 0x1dc47240158002)) (q (w 0xf44011803f0676 0x1274001875f070e 0x8c0d487668047 0x1b841e780148047) (w 0x1d7c016803b0ece 0x94011875d0002 0x8e0ba8030802b 0x1b8a016c0270eb9))) (q (q (w 0xac402e88eb0096 0x106426184210ae6 0xb42a486b70b4a 0x5428d852f050a) (w 0x44389403d8046 0x4619d86e30066 0xc042b280130e21 0x5428d852f0156)) (q (w 0x103419d40138046 0x115c27183148067 0x4c22080330ae6 0x169401283bb0562) (w 0x14bc14285490d6e 0x1b8401180150a36 0x187401e80110052 0x9401685490d6e))))))))) (q (q (q (q (q (w 0xa1428d852f002a 0xcea008c0550046 0x1d7c1e880410086 0xe01280110006) (w 0x4620c80bf0ae5 0xa4017824f0055 0xc2009c0030076 0x1d740018059009e)) (q (w 0x9c01a86ec802b 0x9600181568047 0x1b84084800f0df5 0x8c002400f8a32) (w 0x106c37d81090f7a 0x5d401280150026 0xef41af833a800b 0x1c44220801108ae))) (q (q (w 0x40401c81450192 0x3c367804d012e 0x171437087271192 0x146400685490d6e) (w 0x10fc060400d920e 0x8c006807f08ae 0x141402c85730f7a 0x130401b85610a1e)) (q (w 0x5d429780050ae6 0x4c0018059004a 0x54000875f002a 0xe45d87268003) (w 0xa002c19f0459 0xf5400e40038a7e 0x3e2c48760801b 0x13740ad800509d1)))) (q (q (q (w 0x155c0008006800b 0x131c2744001801e 0x40cc400786e6 0x16343de87608003) (w 0x13740048006801f 0x1140028563038e 0x130c1b980530ada 0x64426800d0676)) (q (w 0x7c0078766800b 0xaf406a40078ece 0x361e987668013 0x1d9a007c53f1075) (w 0x1634008c7510016 0x6c00480048027 0x161ea830106f2 0x1f5c02b806b0321))) (q (q (w 0x1b3c10781af0bde 0x128405580051192 0x1d843b1875d02ca 0xa44007884d0eca) (w 0x4c006812d0006 0xf6437080110ece 0xc43b440038ece 0x161c00840038006)) (q (w 0x6a43b040038006 0x1602887690eba 0x1d9a001c0010005 0xc02440098002) (w 0xcbc00087768007 0x340018016801b 0xc005880e8007 0x400340038ec2))))) (w 0x112c00240018ebe 0xc00080090042 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h36 h63 h64 h80 h92 h100 h120 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2675448 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1170 85),Z2342,Z3525⟩,⟨Z377,Z1396,Z2594,Z3776⟩,⟨Z591,Z1606,(R u57 Z2928 57),Z3953⟩,⟨Z936,(R u57 Z2074 57),(R u63 Z3237 63),Z4165⟩⟩,⟨⟨(R u65 Z65 65),Z1222,Z2375,Z3598⟩,⟨Z470,(R u21 Z1449 21),Z2651,Z3830⟩,⟨Z677,Z1755,(R u57 Z2953 57),Z4017⟩,⟨Z992,Z2156,Z3331,Z992⟩⟩,⟨⟨(R u65 Z125 65),(R Z1282 u81 81),Z2415,Z3645⟩,⟨Z500,Z1527,(R u120 Z2790 120),Z3876⟩,⟨Z780,(R u37 Z1907 37),(R u121 Z3029 121),Z4048⟩,⟨(R u85 Z1060 85),Z2224,Z3433,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1355,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3716⟩,⟨Z533,Z1553,(R u120 Z2898 120),(R (R Z3928 u36 36) u100 100)⟩,⟨Z896,(R u101 Z1986 101),(R u121 Z3137 121),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u85 Z1106 85),Z2268,Z3496,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1188,Z2353,Z3563⟩,⟨(R u1 Z408 1),Z1400,Z2615,Z3783⟩,⟨(R (R Z616 u80 80) u92 92),Z1634,(R u121 Z2937 121),Z3963⟩,⟨Z945,(R u121 Z2096 121),(R u64 (R u63 Z3270 63) 64),Z945⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1226 120),Z2387,Z3606⟩,⟨Z474,(R u21 Z1464 21),Z2675,Z3841⟩,⟨Z692,Z1782,Z2999,Z4024⟩,⟨Z1011,(R Z2167 u122 122),Z3351,Z1011⟩⟩,⟨⟨Z149,Z1310,(R Z2434 u127 127),Z3663⟩,⟨Z512,Z1536,Z2796,Z3886⟩,⟨Z784,(R u37 Z1913 37),Z3076,Z4057⟩,⟨Z1076,Z2230,Z3451,Z1076⟩⟩,⟨⟨Z331,Z1364,Z2557,Z3733⟩,⟨Z544,(R u63 Z1566 63),(R (R u120 Z2909 120) u128 128),Z3932⟩,⟨Z901,Z2011,Z3183,(R (R Z4112 u36 36) u100 100)⟩,⟨Z1129,Z2276,Z3505,Z1129⟩⟩⟩,⟨⟨⟨Z35,(R Z1206 u56 56),Z2365,Z3569⟩,⟨Z429,Z1405,Z2630,Z3789⟩,⟨Z622,(R (R Z1656 u80 80) u128 128),(R u121 Z2941 121),(R (R Z3969 u36 36) u100 100)⟩,⟨(R Z962 u17 17),Z2135,Z3318,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),(R u63 Z2392 63),Z3616⟩,⟨Z478,Z1500,(R u120 Z2684 120),Z3861⟩,⟨(R Z720 u80 80),(R (R Z1813 u97 97) u100 100),(R u63 (R u57 Z3010 57) 63),Z4031⟩,⟨(R Z1036 u92 92),Z2188,Z3385,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z163 u36 36),Z1331,Z2457,Z3670⟩,⟨Z519,Z1540,(R u63 Z2823 63),Z3915⟩,⟨Z790,(R u101 Z1938 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u21 Z1081 21),Z2250,Z3469,(R u21 Z1081 21)⟩⟩,⟨⟨Z343,Z1384,Z2567,Z3756⟩,⟨Z565,Z1580,(R u57 Z2917 57),Z3940⟩,⟨Z922,(R u120 Z2047 120),(R (R Z3207 u122 122) u128 128),Z4130⟩,⟨(R u21 Z1140 21),(R u37 Z2296 37),Z3510,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1217 120),Z2369,Z3577⟩,⟨Z462,Z1410,Z2644,Z3817⟩,⟨Z647,Z1729,(R u57 Z2949 57),Z3973⟩,⟨(R Z983 u81 81),Z2141,Z3323,(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1251 57),(R u63 Z2401 63),Z3637⟩,⟨Z489,Z1517,Z2753,Z3866⟩,⟨(R Z771 u80 80),(R u101 Z1891 101),(R u57 Z3014 57),Z4041⟩,⟨(R u21 Z1044 21),Z2194,Z3412,(R u21 Z1044 21)⟩⟩,⟨⟨Z181,(R Z1339 u122 122),(R (R Z2486 u80 80) u128 128),Z3710⟩,⟨Z525,Z1545,(R u120 Z2839 120),Z3922⟩,⟨Z800,(R u37 Z1970 37),(R u57 Z3112 57),Z4076⟩,⟨(R u21 Z1086 21),Z2259,Z3488,(R u21 Z1086 21)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1391 u92 92),(R Z2588 u122 122),Z3765⟩,⟨Z586,Z1587,(R u57 Z2924 57),Z3946⟩,⟨Z929,(R u120 Z2057 120),(R u64 (R u63 Z3220 63) 64),Z4139⟩,⟨(R u85 Z1157 85),Z2330,Z3519,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1180,Z2346,Z3534⟩,⟨(R Z404 u80 80),Z1397,Z2606,Z3778⟩,⟨Z595,Z1609,(R u57 Z2929 57),Z3954⟩,⟨Z941,(R u57 Z2080 57),(R u64 (R u63 Z3265 63) 64),Z941⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1223 120),Z2382,Z3601⟩,⟨Z471,(R u21 Z1452 21),Z2656,Z3833⟩,⟨Z681,(R (R Z1760 u97 97) u100 100),(R u57 Z2954 57),Z4018⟩,⟨Z993,Z2158,Z3337,Z993⟩⟩,⟨⟨(R u65 Z126 65),Z1288,Z2417,Z3649⟩,⟨Z501,Z1529,(R u120 Z2793 120),Z3880⟩,⟨Z781,(R u37 Z1910 37),(R u121 Z3040 121),Z4050⟩,⟨(R u85 Z1062 85),Z2226,Z3437,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1358,(R u121 Z2516 121),Z3718⟩,⟨Z539,Z1559,(R u120 Z2901 120),Z3929⟩,⟨Z897,(R u101 Z1998 101),(R u121 Z3138 121),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u85 Z1107 85),(R Z2271 u100 100),Z3498,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1193,Z2356,Z3564⟩,⟨(R u1 Z414 1),Z1402,Z2616,Z3784⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1653 u80 80) u92 92),(R u121 Z2938 121),Z3964⟩,⟨Z946,(R u121 Z2102 121),(R u64 (R u63 Z3271 63) 64),Z946⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1228 120),(R u63 Z2388 63),Z3613⟩,⟨Z475,(R u21 Z1467 21),(R u120 Z2678 120),Z3854⟩,⟨Z694,Z1785,(R u57 Z3001 57),Z4025⟩,⟨Z1013,(R Z2168 u122 122),Z3353,Z1013⟩⟩,⟨⟨Z153,Z1311,Z2435,Z3665⟩,⟨Z515,Z1537,Z2797,Z3902⟩,⟨Z785,(R u101 Z1934 101),(R (R Z3099 u122 122) u128 128),Z4058⟩,⟨(R u21 Z1077 21),Z2233,Z3456,(R u21 Z1077 21)⟩⟩,⟨⟨Z332,Z1365,Z2562,Z3742⟩,⟨Z546,(R u63 Z1571 63),(R (R u120 Z2910 120) u128 128),Z3933⟩,⟨Z903,(R (R Z2032 u36 36) u56 56),Z3204,Z4114⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3506,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,Z2366,Z3570⟩,⟨(R u65 Z434 65),Z1406,Z2641,Z3792⟩,⟨(R Z640 u5 5),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R u121 Z2945 121) u122 122),Z3970⟩,⟨Z967,Z2138,Z3319,Z967⟩⟩,⟨⟨(R u1 Z101 1),(R u57 Z1242 57),(R u63 Z2394 63),Z3620⟩,⟨Z479,Z1506,(R u120 Z2686 120),Z3862⟩,⟨(R Z723 u80 80),(R u37 Z1873 37),(R u63 (R u57 Z3011 57) 63),Z4034⟩,⟨(R Z1037 u92 92),Z2191,Z3390,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1336 u92 92) u122 122),(R Z2482 u128 128),Z3689⟩,⟨Z520,Z1541,(R u63 Z2824 63),Z3916⟩,⟨Z791,Z1958,Z3105,Z4070⟩,⟨(R u21 Z1082 21),Z2252,Z3470,(R u21 Z1082 21)⟩⟩,⟨⟨Z344,(R Z1388 u92 92),Z2579,Z3762⟩,⟨Z566,Z1582,(R u57 Z2918 57),Z3943⟩,⟨Z924,(R u120 Z2051 120),(R (R Z3210 u122 122) u128 128),Z4131⟩,⟨(R u21 Z1144 21),Z2299,Z3512,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1218 120),Z2371,Z3578⟩,⟨Z463,Z1411,Z2645,Z3820⟩,⟨Z648,Z1732,(R u57 Z2950 57),Z3974⟩,⟨(R Z984 u81 81),Z2142,Z3325,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1256 u17 17),Z2409,Z3639⟩,⟨Z497,Z1519,Z2770,Z3868⟩,⟨(R Z775 u80 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3015 57),Z4042⟩,⟨(R u21 Z1046 21),Z2195,Z3424,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1340 u92 92) u122 122),(R (R Z2487 u80 80) u128 128),Z3712⟩,⟨Z528,Z1546,(R u120 Z2842 120),Z3923⟩,⟨Z802,(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63),Z4077⟩,⟨Z1102,Z2261,Z3489,Z1102⟩⟩,⟨⟨(R Z352 u69 69),(R Z1392 u92 92),(R Z2589 u122 122),Z3773⟩,⟨Z588,Z1591,(R u57 Z2925 57),(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z930 u81 81),Z2064,(R u63 Z3225 63),Z4141⟩,⟨(R u85 Z1166 85),Z2335,Z3521,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2347,Z3545⟩,⟨(R Z405 u80 80),Z1398,Z2610,Z3780⟩,⟨(R (R Z612 u80 80) u92 92),(R u64 Z1626 64),(R u121 Z2935 121),Z3958⟩,⟨Z943,(R u57 Z2083 57),(R u64 (R u63 Z3267 63) 64),Z943⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1224 120),Z2383,Z3602⟩,⟨Z472,(R u21 Z1456 21),Z2662,Z3835⟩,⟨Z683,(R (R Z1761 u97 97) u100 100),(R u57 Z2955 57),Z4019⟩,⟨Z995,(R Z2164 u122 122),Z3339,Z995⟩⟩,⟨⟨(R u65 Z128 65),Z1305,Z2421,Z3651⟩,⟨Z502,Z1530,(R u120 Z2794 120),Z3881⟩,⟨Z782,(R u37 Z1911 37),(R Z3050 u127 127),(R (R Z4053 u36 36) u100 100)⟩,⟨(R u85 Z1066 85),Z2227,Z3439,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1362,Z2541,Z3722⟩,⟨Z541,(R u63 Z1560 63),(R (R u120 Z2906 120) u128 128),Z3930⟩,⟨Z898,(R u101 Z1999 101),Z3158,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u85 Z1108 85),(R Z2273 u100 100),Z3500,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,Z2358,Z3566⟩,⟨(R u1 Z420 1),Z1403,Z2618,Z3786⟩,⟨Z619,(R (R Z1654 u92 92) u128 128),(R u121 Z2939 121),Z3965⟩,⟨Z956,Z2117,(R u64 (R u63 Z3274 63) 64),Z956⟩⟩,⟨⟨(R u1 Z90 1),Z1229,Z2389,Z3614⟩,⟨Z476,Z1470,(R u120 Z2680 120),Z3858⟩,⟨Z695,(R (R Z1788 u33 33) u36 36),(R u57 Z3002 57),Z4026⟩,⟨Z1014,Z2170,Z3359,Z1014⟩⟩,⟨⟨Z155,Z1312,(R u64 Z2438 64),Z3666⟩,⟨Z516,Z1538,(R Z2804 u117 117),Z3903⟩,⟨Z788,(R u101 Z1936 101),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4062⟩,⟨(R u21 Z1078 21),Z2236,Z3458,(R u21 Z1078 21)⟩⟩,⟨⟨Z334,Z1366,Z2563,Z3746⟩,⟨Z554,(R u63 Z1572 63),(R (R u120 Z2911 120) u128 128),Z3937⟩,⟨(R Z906 u17 17),(R u120 Z2045 120),(R (R Z3205 u122 122) u128 128),Z4115⟩,⟨(R u21 Z1131 21),(R u37 Z2284 37),Z3508,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1215 120),Z2367,Z3572⟩,⟨Z455,Z1408,Z2642,Z3810⟩,⟨(R Z644 u5 5),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u57 Z2947 57),Z3971⟩,⟨Z969,Z2139,Z3321,Z969⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),(R u63 Z2399 63),Z3632⟩,⟨Z480,Z1511,Z2688,Z3863⟩,⟨Z747,(R u37 Z1879 37),(R u63 (R u57 Z3012 57) 63),Z4035⟩,⟨Z1038,Z2192,Z3399,Z1038⟩⟩,⟨⟨Z172,(R (R Z1337 u92 92) u122 122),(R (R Z2484 u80 80) u128 128),Z3707⟩,⟨Z521,Z1542,(R (R Z2829 u53 53) u56 56),Z3918⟩,⟨Z794,(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63),Z4071⟩,⟨(R u21 Z1084 21),Z2255,Z3471,(R u21 Z1084 21)⟩⟩,⟨⟨Z346,(R Z1389 u92 92),Z2580,Z3763⟩,⟨Z567,Z1584,(R u57 Z2921 57),Z3944⟩,⟨Z926,Z2052,(R u64 (R u63 Z3213 63) 64),Z4133⟩,⟨(R u21 Z1145 21),Z2325,Z3515,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1219,Z2372,Z3579⟩,⟨Z466,Z1412,Z2647,Z3823⟩,⟨(R Z669 u69 69),(R (R Z1734 u33 33) u36 36),(R u57 Z2951 57),Z3978⟩,⟨(R Z985 u81 81),Z2143,Z3327,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1265 121),Z2412,Z3641⟩,⟨Z498,Z1520,Z2771,Z3873⟩,⟨Z778,Z1905,(R u121 Z3027 121),Z4043⟩,⟨(R u21 Z1050 21),Z2222,Z3427,(R u21 Z1050 21)⟩⟩,⟨⟨Z261,Z1341,Z2488,Z3713⟩,⟨Z531,Z1547,(R (R Z2858 u117 117) u127 127),Z3924⟩,⟨Z883,(R u37 Z1972 37),(R u63 (R u57 Z3118 57) 63),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u85 Z1103 85),Z2262,Z3491,(R u85 Z1103 85)⟩⟩,⟨⟨Z374,Z1393,(R Z2591 u122 122),Z3774⟩,⟨Z589,Z1596,(R u57 Z2926 57),Z3950⟩,⟨(R Z932 u81 81),(R u57 Z2067 57),(R u63 Z3227 63),Z4151⟩,⟨(R u85 Z1167 85),Z2336,Z3522,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1187,Z2348,Z3560⟩,⟨Z406,Z1399,Z2613,Z3782⟩,⟨(R (R Z614 u80 80) u92 92),Z1627,(R u121 Z2936 121),Z3959⟩,⟨Z944,(R u121 Z2093 121),(R u64 (R u63 Z3268 63) 64),Z944⟩⟩,⟨⟨(R u65 Z69 65),Z1225,(R u63 Z2385 63),Z3603⟩,⟨Z473,(R u21 Z1458 21),(R u120 Z2674 120),Z3840⟩,⟨Z687,Z1765,(R u57 Z2956 57),(R (R Z4022 u36 36) u100 100)⟩,⟨Z1005,(R Z2166 u122 122),Z3341,Z1005⟩⟩,⟨⟨Z141,Z1309,Z2426,Z3661⟩,⟨Z507,Z1533,(R u120 Z2795 120),Z3883⟩,⟨Z783,(R u37 Z1912 37),Z3052,Z4056⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2229,Z3446,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z326 u5 5),Z1363,Z2551,Z3724⟩,⟨Z543,(R u63 Z1563 63),(R (R u120 Z2907 120) u128 128),Z3931⟩,⟨Z899,Z2009,Z3178,(R (R Z4111 u36 36) u100 100)⟩,⟨(R u85 Z1109 85),(R Z2274 u100 100),Z3503,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1199,Z2361,Z3568⟩,⟨(R u1 Z421 1),Z1404,Z2619,Z3787⟩,⟨Z621,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u121 Z2940 121),Z3966⟩,⟨(R Z959 u17 17),Z2133,Z3317,(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),Z1235,(R u63 Z2390 63),Z3615⟩,⟨Z477,(R u85 Z1488 85),Z2682,Z3859⟩,⟨Z697,Z1808,(R u57 Z3003 57),Z4027⟩,⟨Z1015,Z2179,Z3384,Z1015⟩⟩,⟨⟨Z158,Z1314,Z2439,Z3668⟩,⟨Z518,Z1539,Z2806,(R (R Z3906 u36 36) u100 100)⟩,⟨Z789,(R u101 Z1937 101),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4063⟩,⟨(R u21 Z1080 21),Z2239,Z3465,(R u21 Z1080 21)⟩⟩,⟨⟨Z335,Z1367,Z2565,Z3749⟩,⟨Z560,Z1574,(R u57 Z2914 57),Z3938⟩,⟨(R Z908 u17 17),Z2046,(R (R Z3206 u122 122) u128 128),Z4121⟩,⟨(R u21 Z1133 21),(R u37 Z2287 37),Z3509,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1216,Z2368,Z3574⟩,⟨Z459,Z1409,Z2643,Z3813⟩,⟨Z645,Z1712,(R u57 Z2948 57),Z3972⟩,⟨Z979,Z2140,Z3322,Z979⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1248 57),Z2400,Z3635⟩,⟨Z488,Z1512,(R u120 Z2691 120),Z3864⟩,⟨Z749,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3013 57),(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z1040 u92 92),Z2193,Z3408,(R Z1040 u92 92)⟩⟩,⟨⟨Z175,(R (R Z1338 u92 92) u122 122),(R (R Z2485 u80 80) u128 128),Z3708⟩,⟨Z522,Z1544,(R u120 Z2838 120),Z3919⟩,⟨Z795,(R u37 Z1969 37),(R u57 Z3111 57),Z4072⟩,⟨(R u21 Z1085 21),Z2256,Z3475,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z348 u69 69),(R Z1390 u92 92),Z2583,Z3764⟩,⟨Z570,Z1585,(R u57 Z2922 57),Z3945⟩,⟨Z927,(R u120 Z2053 120),(R u64 (R u63 Z3219 63) 64),Z4138⟩,⟨(R u85 Z1156 85),Z2329,Z3517,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1221 120),Z2374,Z3589⟩,⟨Z469,Z1414,Z2649,Z3825⟩,⟨Z671,(R (R Z1735 u33 33) u36 36),(R u57 Z2952 57),Z3979⟩,⟨Z989,Z2154,Z3328,Z989⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),Z2413,Z3644⟩,⟨Z499,Z1524,(R (R Z2777 u53 53) u56 56),Z3875⟩,⟨Z779,(R u37 Z1906 37),(R u121 Z3028 121),Z4047⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2223,Z3432,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z262,Z1343,(R u57 Z2490 57),Z3715⟩,⟨Z532,Z1551,(R u120 Z2886 120),Z3925⟩,⟨Z894,(R u101 Z1985 101),(R u57 Z3124 57),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u85 Z1104 85),Z2265,Z3495,(R u85 Z1104 85)⟩⟩,⟨⟨Z376,Z1395,(R Z2592 u122 122),Z3775⟩,⟨Z590,(R Z1605 u127 127),(R u57 Z2927 57),Z3952⟩,⟨(R Z934 u81 81),(R u57 Z2070 57),(R u63 Z3231 63),Z4152⟩,⟨(R u85 Z1168 85),Z2340,Z3524,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
