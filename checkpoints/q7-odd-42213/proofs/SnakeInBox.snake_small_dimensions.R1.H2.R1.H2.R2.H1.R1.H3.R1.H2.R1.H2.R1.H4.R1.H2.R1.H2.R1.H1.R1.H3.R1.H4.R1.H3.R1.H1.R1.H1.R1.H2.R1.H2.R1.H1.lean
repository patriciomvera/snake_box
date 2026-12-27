import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (lf 99517145063557) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 24740957921293) (lf 100066161770526) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 14430027926) (lf 1711436586065690684)) (node (node (lf 47832446984199) (lf 12080185396) (lf 47832446984199) (lf 47832446984199)) (lf 11437512784544503480342) (lf 140202833862863) (lf 3359007)) (node (node (lf 103914386186381) (lf 1925204) (lf 103914386186381) (lf 103914386186381)) (lf 140200551833775) (lf 66527500754985) (lf 3342673))) (node (node (node (lf 2483101701) (lf 131951059927056) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 6375989319) (lf 132506789224625)) (node (node (lf 96217938927759) (lf 11275624488) (lf 96217938927759) (lf 96217938927759)) (lf 91277957943850287122137102) (lf 5704851481) (lf 140754603065566)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 101716973658265) (lf 123710025212113) (lf 3195179)) (node (node (lf 105014032031887) (lf 15033262176) (lf 105014032031887) (lf 105014032031887)) (lf 1597507) (lf 132506789404841) (lf 3391845))) (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331913224) (lf 62127843418185) (lf 13651140118577370775602)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 7583703085) (lf 68725987057749) (lf 1157564759124345056)) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (lf 8389107771) (lf 1876069) (lf 3473719)) (node (node (lf 6509830169) (lf 136354877866086) (lf 6509830169) (lf 6509830169)) (lf 1630279) (lf 1941613) (lf 3375473))) (node (node (node (lf 22541666164741) (lf 10469572636) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 6107586579) (lf 7986667575)) (node (node (lf 86321931657363) (lf 13087604776) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 1826911) (lf 3547567)) (node (node (lf 120407060603027) (lf 688200) (lf 120407060603027) (lf 120407060603027)) (lf 8523341883) (lf 128108608413863) (lf 3342661)) (node (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (lf 5436416071) (lf 62129856897103) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 7315497029) (lf 62129856946281)) (node (node (lf 95118293082253) (lf 10603888670) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 8120885333) (lf 1153060608667254972)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 122610245099679) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 17046683732) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1144019321196298414) (lf 62129454227497) (lf 3539285))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 927837191354310790) (lf 12215148598) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 8120967193) (lf 140203706269886)) (node (node (lf 7896026205551422750854) (lf 12214689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 833265998702641304) (lf 141302345490593) (lf 3326251)) (node (node (lf 8191210140627843104910) (lf 138553498501216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 811075) (lf 136905372803241) (lf 3539301))) (node (node (node (lf 9597689991) (lf 15771828248) (lf 9597689991) (lf 9597689991)) (lf 101716168335497) (lf 101553310987325458780586000) (lf 2072805)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 7583703057) (lf 68725718556701) (lf 3195139)) (node (node (lf 828750302635278484) (lf 15435874371) (lf 828750302635278484) (lf 828750302635278484)) (lf 8389107765) (lf 13134568226422340206628) (lf 3391803)) (node (node (lf 88521357631633) (lf 16108052592) (lf 88521357631633) (lf 88521357631633)) (lf 56630687948871) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 125354795368476) (lf 40134926082057) (lf 40134926082057)) (lf 1532077) (lf 6241820741) (lf 17249018041)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125476) (lf 69825364451415) (lf 3457297)) (node (node (lf 981871590655615122) (lf 15435874376) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228243487) (lf 1071984270166769830) (lf 3375433)) (node (lf 1351717) (lf 5436416009) (lf 69826438291535) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 30239321546759) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 112711552966797) (lf 126454441230366) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 6510272537) (lf 14093884496544902398014)) (node (node (lf 100615582834823) (lf 131953475846196) (lf 100615582834823) (lf 100615582834823)) (lf 101167352037526) (lf 140202699579551) (lf 3227943)) (node (node (lf 52229017165847) (lf 14362173526) (lf 52229017165847) (lf 52229017165847)) (lf 4228358193) (lf 66528037642313) (lf 3539287))) (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (lf 8486285992611741450374) (lf 16040714439) (lf 974947)) (node (node (lf 114908697059465) (lf 1335368) (lf 114908697059465) (lf 114908697059465)) (lf 12819226767) (lf 6376087579) (lf 141304358969585)) (node (node (lf 1677910025) (lf 138550679928886) (lf 1677910025) (lf 1677910025)) (lf 4228358203) (lf 1153045214564942032) (lf 3391797)) (node (node (lf 2214846493) (lf 15772450916) (lf 2214846493) (lf 2214846493)) (lf 55531042054213) (lf 1117024664621449384) (lf 3457383))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (lf 128104984289417) (lf 132506252353741) (lf 8121147495)) (node (node (lf 29139004497941) (lf 16644333688) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 123709890977949) (lf 3293443)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 1892455) (lf 3408193)) (node (node (lf 123705863954577) (lf 16913358972) (lf 123705863954577) (lf 123705863954577)) (lf 118211393151111) (lf 110016824868412175078228012) (lf 3424627))) (node (node (node (lf 84122371432581) (lf 131951865233436) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 1761367) (lf 8523849851)) (node (node (lf 810733704834072708) (lf 15771959336) (lf 810733704834072708) (lf 810733704834072708)) (lf 1387141674136010772) (lf 69825364353055) (lf 3277079)) (node (node (lf 1286173) (lf 16643981384) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 62129454243941) (lf 3539273)) (node (lf 55528894308389) (lf 1679555) (lf 110621361574202983892762670) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 1695823) (lf 132507192074449)) (node (node (lf 9961593105864873598982) (lf 136350046027806) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449485359) (lf 6510256201) (lf 141304358887647)) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297269) (lf 1843297) (lf 3424553)) (node (node (lf 88521357615255) (lf 138552827412566) (lf 88521357615255) (lf 88521357615255)) (lf 175926021685280) (lf 132506789404901) (lf 3490145))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 16040714383) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 14362632278) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 122060556427418) (lf 141304224751841)) (node (node (lf 84122774184073) (lf 688195) (lf 84122774184073) (lf 84122774184073)) (lf 12819325083) (lf 1153045214564843680) (lf 3522869)) (node (node (lf 2214830105) (lf 139653278580836) (lf 2214830105) (lf 2214830105)) (lf 55531042021381) (lf 876643) (lf 3342701))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 1080978823360118928) (lf 8523800663)) (node (node (lf 29139004465157) (lf 17046986878) (lf 29139004465157) (lf 29139004465157)) (lf 1080961229026328744) (lf 139103322218653) (lf 3416479)) (node (node (lf 87421711769747) (lf 16912449603) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 108203214782563847118798886) (lf 3547567)) (node (node (lf 123705863905425) (lf 138554572243056) (lf 123705863905425) (lf 123705863905425)) (lf 1035941177349128326) (lf 9298240007368015970476) (lf 3375481))) (node (node (node (lf 756683911430455428) (lf 10603487262) (lf 756683911430455428) (lf 756683911430455428)) (lf 1417261) (lf 122609976533143) (lf 8523833403)) (node (node (lf 30238650327059) (lf 139649252048936) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579116744491030) (lf 123710025195679) (lf 3522841)) (node (node (lf 85837127663781805736230924) (lf 15033172052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015911309471) (lf 66528037642343) (lf 3260747)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 140203907735759) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 6241787981) (lf 8855513644349823500462)) (node (node (lf 9887797121270329483268) (lf 10603749406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234853) (lf 122060220711062) (lf 1711436586065559612)) (node (node (lf 84023517438318590189256710) (lf 12080283700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93696104730988573316399126) (lf 123710025097375) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 16107044948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551833759) (lf 57731273269289) (lf 3424597))) (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 113810124972175) (lf 12080021539) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 8120868889) (lf 140754603065534)) (node (node (lf 118209782145159) (lf 123157516910646) (lf 118209782145159) (lf 118209782145159)) (lf 136901614280873) (lf 141302345490653) (lf 3244331)) (node (node (lf 122606218076303) (lf 15772418144) (lf 122606218076303) (lf 122606218076303)) (lf 565315) (lf 136904835915945) (lf 3424613))) (node (node (node (lf 2617434119) (lf 125354526933016) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 62128917192777) (lf 2072825)) (node (node (lf 10403094675) (lf 15435874339) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 53332555767837) (lf 1157563659344281824)) (node (node (lf 101715631349897) (lf 15033983072) (lf 101715631349897) (lf 101715631349897)) (lf 68723570860085) (lf 57731139264549) (lf 3506487)) (node (node (lf 6509830161) (lf 138553901154406) (lf 6509830161) (lf 6509830161)) (lf 56630151028807) (lf 68727060930661) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 10469670940) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 5704933397) (lf 2039929)) (node (node (lf 99516071190675) (lf 11274879016) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 69825498701911) (lf 3383707)) (node (node (lf 120409073885339) (lf 14362001480) (lf 120409073885339) (lf 120409073885339)) (lf 4228309039) (lf 131407143297191) (lf 3162439)) (node (lf 811043) (lf 4899528713) (lf 62129856897071) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 7315628109) (lf 62129856946225)) (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 5839167513) (lf 2089087)) (node (node (lf 87421443301511) (lf 126455917625396) (lf 87421443301511) (lf 87421443301511)) (lf 855785096552431766) (lf 140202699612319) (lf 3227941)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1144019321196298398) (lf 66527500738633) (lf 3359063))) (node (node (node (lf 9463472261) (lf 86871619387416) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 1187857) (lf 1335363) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 8120770585) (lf 141304359002361)) (node (node (lf 1253401) (lf 15772074038) (lf 1253401) (lf 1253401)) (lf 1116994424628740264) (lf 141302345474257) (lf 3522863)) (node (node (lf 8191210140627843072142) (lf 139653010145376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1614019) (lf 1117024664621465828) (lf 3359079))) (node (node (node (lf 10134560903) (lf 131951596797976) (lf 10134560903) (lf 10134560903)) (lf 128104447402121) (lf 132506252353743) (lf 2072757)) (node (node (lf 29138736029715) (lf 16107044899) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 68725718491165) (lf 3227907)) (node (node (lf 828746454143238280) (lf 15436636262) (lf 828746454143238280) (lf 828746454143238280)) (lf 8389107757) (lf 13134550210374361710628) (lf 3522875)) (node (node (lf 123705863954589) (lf 16643981419) (lf 123705863954589) (lf 123705863954589)) (lf 56630687883271) (lf 68726792429613) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 6241820693) (lf 16712016057)) (node (node (lf 99516071190661) (lf 125355600674856) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125460) (lf 69825364451359) (lf 3522833)) (node (node (lf 981886983952629915) (lf 876616) (lf 981886983952629915) (lf 981886983952629915)) (lf 8523341871) (lf 127558852591782) (lf 3408201)) (node (lf 29140078370853) (lf 99135754491495030974873608) (lf 69826438291503) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 918828892453732493) (lf 10604077086) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433647) (lf 8120885321) (lf 14093884496544365527102)) (node (node (lf 118207768879239) (lf 136351522422836) (lf 118207768879239) (lf 118207768879239)) (lf 104465886920854) (lf 140202699514015) (lf 3309863)) (node (node (lf 52228882882575) (lf 15772336214) (lf 52228882882575) (lf 52228882882575)) (lf 4228259873) (lf 66528037642281) (lf 3277149))) (node (node (node (lf 11074117765) (lf 98966247473176) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 13893165199) (lf 974899)) (node (node (lf 6493974569610265067656) (lf 688163) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 14967087323) (lf 141304358969569)) (node (node (lf 2214797321) (lf 139650191573046) (lf 2214797321) (lf 2214797321)) (lf 94905178124558541550665754) (lf 1013431976714698912) (lf 3424565)) (node (node (lf 2214846489) (lf 131956697071716) (lf 2214846489) (lf 2214846489)) (lf 46734143692805) (lf 1925227) (lf 3539303))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 6789194545579406164104) (lf 123709085556881) (lf 8121147479)) (node (node (lf 46731190542357) (lf 16912449571) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 139103053766813) (lf 3318163)) (node (node (lf 17044376608787) (lf 16107724912) (lf 17044376608787) (lf 17044376608787)) (lf 103916399665309) (lf 61029942616103) (lf 3440961)) (node (node (lf 88521223381137) (lf 17046683755) (lf 88521223381137) (lf 88521223381137)) (lf 127007486173319) (lf 139104396091597) (lf 3506547))) (node (node (node (lf 92918464454789) (lf 136349911810076) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 6376054855) (lf 8389615707)) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (lf 12416622757) (lf 105784551419033653416149022) (lf 3293463)) (node (node (lf 51129237069845) (lf 16912449608) (lf 51129237069845) (lf 51129237069845)) (lf 69823216672815) (lf 66527500755045) (lf 3162443)) (node (lf 55528088969221) (lf 1794253) (lf 140203907735783) (lf 3506557)))) (node (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 5436465223) (lf 141303419363505)) (node (node (lf 87420906365063) (lf 138549069316126) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 8120967253) (lf 141304358887615)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 6510338141) (lf 3457321)) (node (node (lf 122608365609119) (lf 139652339056726) (lf 122608365609119) (lf 122608365609119)) (lf 1441185969645944864) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 1543577607) (lf 10201137176) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 1712209) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 15033172003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719401) (lf 1810525) (lf 141304224686305)) (node (node (lf 88520954929289) (lf 1597524) (lf 88520954929289) (lf 88520954929289)) (lf 104466222637210) (lf 1153045214430625952) (lf 3359031)) (node (node (lf 2214830097) (lf 15435915366) (lf 2214830097) (lf 2214830097)) (lf 97926090784102505085681668) (lf 1007723) (lf 3211631))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 5839167571) (lf 8523800631)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328720) (lf 139103053652125) (lf 3449251)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429913260) (lf 108203214755541699262988326) (lf 3178821)) (node (node (lf 725166411895472272) (lf 139654083887216) (lf 725166411895472272) (lf 725166411895472272)) (lf 44535120453701) (lf 9298226494919463764140) (lf 3408249))) (node (node (node (lf 756688309476966532) (lf 10940039198) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288703013) (lf 14899929286) (lf 8255135803)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 11437512784544503578662) (lf 123710025162959) (lf 3440925)) (node (node (lf 88521223397525) (lf 15301640276) (lf 88521223397525) (lf 88521223397525)) (lf 140200551866551) (lf 62129454243913) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 140203907735727) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 8412526040113757855906) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 86321394720901) (lf 13087522846) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 6510272597) (lf 14020088513050138345532)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091735) (lf 140202833862815) (lf 3211553)) (node (node (lf 8117288054694580748428) (lf 16643981396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551768223) (lf 66528037642341) (lf 3473749))) (node (node (node (lf 4630618117) (lf 138548129792016) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 7449862223) (lf 9445818464107210014896)) (node (node (lf 927828394321764486) (lf 12080930868) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819243183) (lf 8120967241) (lf 140754602934462)) (node (node (lf 6715326495144419672198) (lf 125356540198966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614280857) (lf 123710025212065) (lf 3260715)) (node (node (lf 8191075032088930599054) (lf 131956428636256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 581699) (lf 136905372803301) (lf 3457381))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 97318121824393) (lf 62127843385361) (lf 2040037)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 7583703081) (lf 68725987057693) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 15301640259) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094074925) (lf 55531981545509) (lf 3522871)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 56630687899719) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 51132995625029) (lf 206716307161192)) (node (node (lf 99516339626131) (lf 11274977320) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 53332689936415) (lf 3178765)) (node (node (lf 120407194820755) (lf 15033172040) (lf 120407194820755) (lf 120407194820755)) (lf 4228309023) (lf 130857454854342) (lf 3227975)) (node (lf 1351843) (lf 5436416069) (lf 69826572574799) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 98965710602256) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 14832771277) (lf 62129856913457)) (node (node (lf 95118293049477) (lf 123155906297886) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 6510272585) (lf 14093884496544902529118)) (node (node (lf 100615985504407) (lf 12080472116) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168998) (lf 140202699579599) (lf 3309861)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 1144019321196232862) (lf 66527500738601) (lf 3424599))) (node (node (node (lf 10000343173) (lf 10200834072) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 14027448463) (lf 9445818463007429755056)) (node (node (lf 82208726765350394861289480) (lf 1597603) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11745419407) (lf 6376104027) (lf 141304359002353)) (node (node (lf 18143619768341) (lf 131953610063926) (lf 18143619768341) (lf 18143619768341)) (lf 1116994424628641944) (lf 123709890896033) (lf 3244337)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 1080992019110461608) (lf 3408231))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 101716705222793) (lf 123709085573265) (lf 1876149)) (node (node (lf 29139004465171) (lf 16107462768) (lf 29139004465171) (lf 29139004465171)) (lf 97318524493969) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 828750302635278472) (lf 1925187) (lf 828750302635278472) (lf 828750302635278472)) (lf 8389107741) (lf 13134568224772871192612) (lf 3277119)) (node (node (lf 88521357598865) (lf 16644923512) (lf 88521357598865) (lf 88521357598865)) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 3359091))) (node (node (node (lf 92918464454791) (lf 10469859356) (lf 92918464454791) (lf 92918464454791)) (lf 1433763) (lf 51132995510293) (lf 141303956185273)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 1387137825643986964) (lf 69825364418639) (lf 3178773)) (node (node (lf 981886983818403986) (lf 1925192) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341855) (lf 130857387475110) (lf 3424585)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 9664266256) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 15906480269) (lf 13577312604388730732592)) (node (node (lf 1171471) (lf 15771877406) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 5839069209) (lf 14093884494345342271550)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 8265145767599913156766) (lf 3375401)) (node (node (lf 86441664369572614550798358) (lf 131955757547606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1441185969645944864) (lf 62129453998121) (lf 3211615))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 16040845519) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 1335380) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 14832853147) (lf 141304358904033)) (node (node (lf 10330320810210796666888) (lf 589891) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819341499) (lf 1153045214564941984) (lf 3473717)) (node (node (lf 2214846481) (lf 136354743648356) (lf 2214846481) (lf 2214846481)) (lf 55530236715013) (lf 893035) (lf 3178861))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 132505178579089) (lf 8121147447)) (node (node (lf 29138736029701) (lf 16912769148) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 139103322218701) (lf 3326211)) (node (node (lf 32437673631771) (lf 16643981379) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 61029808136231) (lf 3473729)) (node (node (lf 123705863938201) (lf 17047576702) (lf 123705863938201) (lf 123705863938201)) (lf 127008023044231) (lf 139104396091565) (lf 3539315))) (node (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (lf 1925307) (lf 5839052823) (lf 8389615675)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 123710025195735) (lf 3408153)) (node (node (lf 51129505521685) (lf 17046683720) (lf 51129505521685) (lf 51129505521685)) (lf 69823216672799) (lf 57731273498697) (lf 3195211)) (node (lf 55528894341157) (lf 1695939) (lf 132507192058063) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 6376005711) (lf 132507057856721)) (node (node (lf 96216999387271) (lf 139648580960286) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 6510256153) (lf 141304358756543)) (node (node (lf 100615985488007) (lf 12214403126) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297257) (lf 6510321697) (lf 3522857)) (node (node (lf 87421577519247) (lf 125359358771296) (lf 87421577519247) (lf 87421577519247)) (lf 175926021586976) (lf 128108608659625) (lf 3342691))) (node (node (node (lf 2617319431) (lf 10201235480) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 62127843434569) (lf 811059)) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 68725718605909) (lf 141303956250849)) (node (node (lf 101715631349911) (lf 14362001475) (lf 101715631349911) (lf 101715631349911)) (lf 1548349) (lf 6913040483) (lf 3408183)) (node (node (lf 6509830173) (lf 15772467302) (lf 6509830173) (lf 6509830173)) (lf 125358017388738) (lf 1941739) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 10469531676) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034107016) (lf 6107603027) (lf 7986798679)) (node (node (lf 46732801122309) (lf 100066832859176) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 1135030266232520908) (lf 3482023)) (node (node (lf 120407194837147) (lf 17046683715) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 108203214782563847118569510) (lf 3227973)) (node (node (lf 303139) (lf 138555109113976) (lf 303139) (lf 303139)) (lf 4899528773) (lf 1957999) (lf 3424633))) (node (node (node (lf 756688309946753158) (lf 92369580261406) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 122060220711062) (lf 2072701)) (node (node (lf 30238650327047) (lf 12080144436) (lf 30238650327047) (lf 30238650327047)) (lf 11437512784544503578646) (lf 140202833862871) (lf 3490077)) (node (node (lf 88521223397517) (lf 15435874388) (lf 88521223397517) (lf 88521223397517)) (lf 140200551866527) (lf 62129454243881) (lf 3342667)) (node (lf 99517413531813) (lf 1925339) (lf 140203773452495) (lf 3441023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 86871082516496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 6241755205) (lf 1974385)) (node (node (lf 95117487743109) (lf 10603790366) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 5839167561) (lf 1711436585126035516)) (node (node (lf 100615582834835) (lf 123157382692916) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 140202699612375) (lf 3293473)) (node (node (lf 8117414157133615939732) (lf 16912449620) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 860289795624386718) (lf 62129454227529) (lf 3490133))) (node (node (node (lf 2483200005) (lf 139647641436176) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 927837190414786694) (lf 12214255651) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 6510157849) (lf 1153061708313116862)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 141302345490641) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 680003) (lf 136904835899561) (lf 3506533))) (node (node (node (lf 4765048839) (lf 10201423896) (lf 4765048839) (lf 4765048839)) (lf 128104984289447) (lf 62128917192721) (lf 2039989)) (node (node (lf 84672462880915) (lf 1335403) (lf 84672462880915) (lf 84672462880915)) (lf 62125695639569) (lf 68725718556749) (lf 3187075)) (node (node (lf 720660063086346376) (lf 15302418532) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094074909) (lf 13134568226422340206660) (lf 3359035)) (node (node (lf 88521357631641) (lf 16107044971) (lf 88521357631641) (lf 88521357631641)) (lf 56629748359175) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 123155772080156) (lf 40134926016521) (lf 40134926016521)) (lf 1417379) (lf 51132995624981) (lf 17249018089)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 69825498701855) (lf 3293455)) (node (node (lf 837756402579759250) (lf 15301640264) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341879) (lf 130857454854310) (lf 3293511)) (node (lf 1368227) (lf 4899512329) (lf 69826572574767) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 15906513101) (lf 13577312605488510992464)) (node (node (lf 112710479093893) (lf 125354929586206) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 8120967255) (lf 14093884496544902529086)) (node (node (lf 118208171548823) (lf 15772057652) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168982) (lf 122609976598687) (lf 3211559)) (node (node (lf 52229017165851) (lf 126458199326806) (lf 52229017165851) (lf 52229017165851)) (lf 1144019320927797406) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 11074084997) (lf 10939990040) (lf 11074084997) (lf 11074084997)) (lf 8486322024707362447522) (lf 14966972615) (lf 1007735)) (node (node (lf 82209907429036952849072136) (lf 589859) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452263) (lf 6241869851) (lf 141304359002337)) (node (node (lf 1677910037) (lf 136351656640566) (lf 1677910037) (lf 1677910037)) (lf 1531963) (lf 141302345375905) (lf 3375413)) (node (node (lf 18144022470673) (lf 15301697636) (lf 18144022470673) (lf 18144022470673)) (lf 55530505183301) (lf 1117020816129425576) (lf 3424615))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 128105521225897) (lf 132505178595473) (lf 8523817079)) (node (node (lf 46732801122323) (lf 16643981347) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849681) (lf 139103322218715) (lf 3260675)) (node (node (lf 828750302635262088) (lf 1597547) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723570810925) (lf 13134568226422339960868) (lf 3375425)) (node (node (lf 123705863954585) (lf 16912449643) (lf 123705863954585) (lf 123705863954585)) (lf 127008023109831) (lf 110016824881924623630434348) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 15771861020) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 12544200348022960848916) (lf 140754200363192)) (node (node (lf 702645114753925252) (lf 11275165736) (lf 702645114753925252) (lf 702645114753925252)) (lf 11363464594523139899412) (lf 69825364418591) (lf 3211543)) (node (node (lf 981886983952621714) (lf 16107044936) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 1908841) (lf 3490121)) (node (lf 29139809902597) (lf 1695949) (lf 110621361578709332567638062) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 9664364560) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 8707854109071898083468) (lf 132507192107217)) (node (node (lf 43432789811215) (lf 131951999451166) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 8120885273) (lf 115457101795695841518534718)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974297) (lf 9371954918371161129118) (lf 3408169)) (node (node (lf 86441664369572614550798350) (lf 136353804124246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 175926021685296) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 14966972559) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 14362001443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 14967070875) (lf 141304224751857)) (node (node (lf 88520954929301) (lf 1597512) (lf 88520954929301) (lf 88520954929301)) (lf 12685107355) (lf 9445746397716005126304) (lf 3506485)) (node (node (lf 6509830175) (lf 138553766936676) (lf 6509830175) (lf 6509830175)) (lf 55531042086981) (lf 909419) (lf 3309933))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 132506252353681) (lf 8523800679)) (node (node (lf 46732801155093) (lf 17046683683) (lf 46732801155093) (lf 46732801155093)) (lf 797232803100295312) (lf 123709890863261) (lf 3350935)) (node (node (lf 50029859676187) (lf 16644595832) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 108203214782563847118798918) (lf 3522881)) (node (node (lf 123705863938193) (lf 136355548954736) (lf 123705863938193) (lf 123705863938193)) (lf 963883583311200390) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 103367511432038389123694614) (lf 8523833435)) (node (node (lf 47832447000599) (lf 138549740404776) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 140202833862875) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 14362001492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 96114251522628260181950494) (lf 57731273498665) (lf 3244363)) (node (lf 55528894275589) (lf 1794255) (lf 132507192058031) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 15771762704) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 7449747535) (lf 141303419314353)) (node (node (lf 113809185431687) (lf 11274616867) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 8120868937) (lf 140203773386943)) (node (node (lf 118208171532423) (lf 12214501430) (lf 118208171532423) (lf 118208171532423)) (lf 136901614297241) (lf 12986944728738600452128) (lf 3162411)) (node (node (lf 105014032031895) (lf 126458870415456) (lf 105014032031895) (lf 105014032031895)) (lf 175925887369248) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 62128917192783) (lf 679987)) (node (node (lf 1543675923) (lf 15301640227) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 68725718605853) (lf 1157564759124410608)) (node (node (lf 101715631349909) (lf 14362894422) (lf 101715631349909) (lf 101715631349909)) (lf 4094124085) (lf 106993846205060452603936802) (lf 3424567)) (node (node (lf 2214797329) (lf 131956831289446) (lf 2214797329) (lf 2214797329)) (lf 125357547602052) (lf 1958123) (lf 3342703))) (node (node (node (lf 40134925950983) (lf 13087506460) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 5704933395) (lf 7986798647)) (node (node (lf 83418980732527781374738436) (lf 11274838056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 1135028616763637916) (lf 3514795)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 4228341815) (lf 131407277777095) (lf 3293509)) (node (node (lf 319523) (lf 139654620758136) (lf 319523) (lf 319523)) (lf 40136939708425) (lf 69826572574823) (lf 3449251))) (node (node (node (lf 756688309946753156) (lf 98966650126366) (lf 756688309946753156) (lf 756688309946753156)) (lf 3288702989) (lf 14899929238) (lf 1711436586065690716)) (node (node (lf 47832447049751) (lf 13087703092) (lf 47832447049751) (lf 47832447049751)) (lf 11437512780695877238806) (lf 123710025162911) (lf 3522845)) (node (node (lf 103914654638235) (lf 876628) (lf 103914654638235) (lf 103914654638235)) (lf 105015642808479) (lf 66527500755017) (lf 3178833)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 140203773452463) (lf 3473791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x278e0d883650731 0x2796252849b12c1 0x3b4101835705e9 0x3b410082f48407) (w 0x27a6338869093cf 0x60a4f5c65b06ea 0x1e82145c28b051a 0x27b63e187a18fda)) (q (w 0xb744f7c0d705d5 0x27ce286847a93e3 0x1cea3c5c7f90f15 0x1fb43f549f58ff2) (w 0x27e62ef868e93ef 0x6140c5833702dd 0x1a4431c82fc93f7 0x1b7c3fe874313fb))) (q (q (w 0x1e363c6878f0db6 0x3fc4ffc2dd05f9 0x280e087847e9403 0x1fa4502c7f90fed) (w 0x13bc3418691140f 0x60a504c6710cb2 0x6a505c15901ca 0x4d2506c1050216)) (q (w 0x1f0a507c1b901a6 0x183c33f8a1193ee 0x285606882ea9427 0x277250bc6431229) (w 0x53250cc6470c96 0x14f42ab4a1b839e 0x1fdc3fc87d8943b 0x1ccc3ef86fa943f)))) (q (q (q (w 0x28863f687508df7 0x1902511c7e70ee9 0x23d23e6c6e30f9a 0x1cca512c321064a) (w 0x27d43974a278fbe 0x28ae1c1830e9453 0x1bee0bc86fb05dd 0x1e62516c6e30e5d)) (q (w 0x288439847998f36 0xbb2518c395145f 0x1e0a519c6d90e62 0x13fc23f47838fbe) (w 0x236c1938912946b 0xd9c3484a25944a 0x28e63fc874e946f 0x1d3a51dc7f90fd1))) (q (q (w 0x289c1784a3d93ea 0x29061ca8a3f8ea6 0x290e439832710ad 0xbea377c6ef0205) (w 0xb741764a458e76 0x29263fc87c0948f 0x191c50b4a4b8f56 0x1b4e36986f2942f)) (q (w 0x261236fc6df0df9 0x192c48146f38c86 0x1c9c3cb877a8dfb 0x244a526c26307da) (w 0xc42527c64b0c86 0x191c4804a518446 0x29560fe82f494a7 0x1ca252bc35d061d))))) (q (q (q (q (w 0x1f6a394c2630dae 0x152a52cc7310fda 0x14445014a5b8c7a 0x218c074890294bb) (w 0x29863f6873094bf 0x255e46889570035 0x298e477831b1251 0x1cda532c5d30d11)) (q (w 0x210a533c7870f36 0x9da534c84b0b0a 0x28e43fb4a6b86f6 0xe7a536c39d1473) (w 0x18fc2374a6f945e 0x1e6c3c34a7185de 0x7540e3888c8f0f 0x7940f3825894e7))) (q (q (w 0x29de3ef87dc94eb 0x29ee3328a798ea6 0x13fc23e4a7d873a 0x2a063fc87aa94ff) (w 0x2a162ad8a838f3e 0x1144543c4d50a61 0x1c9e39382629513 0x2a2e0e785050a71)) (q (w 0x2a364748327134d 0x14d2524ca490fed 0x29243474a8f896a 0x2a4e113825a9523) (w 0x27e20b0c1610971 0x6a54ac6571472 0x1cf254bc1130212 0xb7439882fd0db2)))) (q (q (q (w 0x6a523c655148e 0x424442c87b110a 0x222a54cc10f0226 0x2a6445c893f141a) (w 0x2a662628178941b 0x2a6e0f383111151 0x1fba54eca3d0731 0x2a7e1758a27944e)) (q (w 0x1a0a550c7df0fdd 0x2a961788aa3944e 0x2582553c4c50d05 0x25da554c4a7093a) (w 0x261a555c9630932 0x240a556c9730932 0x1a02557c9010932 0x27d43f44ab1940e))) (q (q (w 0xe6428e86829567 0x1fe43a787e9156b 0xd9c32d82fb0e76 0x2acc17d4ab78ce2) (w 0x19c41b3865b0d06 0x20cc18c88349567 0xc7c19288fa9573 0x126448f4ab99572)) (q (w 0x126441e4abb923a 0x18cc1744abd9076 0x1b6c3fb873313d2 0x1a0c3f487ef0dc6) (w 0x1a7427089750ce2 0x454187847f06ba 0xb141b28396957f 0x1b644b788870ea2)))))) (q (q (q (q (q (w 0x25d439886b114ba 0x2aec16e8ab305d2 0x13044b381f1157e 0x2afe1a4820b0932) (w 0x2624560c36705f5 0x260c2a586b10c62 0x8ec11e82c507ce 0x1b7439d87170f4a)) (q (w 0x1cc439a86e30db2 0x7c416e82e90e5e 0x1fbc55a46dd8b1e 0x1ccc36c86db0ea2) (w 0x1d3c1cc46db8e62 0x1fdc0d686e3156b 0x18cc06486910292 0x19c436d82e905e2))) (q (q (w 0xd7434e84e11312 0x247c08a830f08fe 0x25844bd81f10dba 0x2abc1a48abd157e) (w 0x190c3238645155a 0x6a36dc20b0cd2 0x2aaa36ec0e701c2 0xbea36dcaa90db6)) (q (w 0x2afe32d8367153a 0x2b0e471849911c9 0xe64510ca210fd5 0x6dc1b28687158b) (w 0x29744b788870b86 0xd2455989750d62 0x1264260896705ba 0xbec3178680958f)))) (q (q (q (w 0x1b8c36c873b0fd6 0xd941cc874f0ea2 0x260c44485c3036e 0x2adc4c486b114ba) (w 0xb74563897b0692 0x2abc56182251576 0x190c3238645155a 0x2aac10586db157a)) (q (w 0xd2455b46db9552 0x2b1e16e8989156f 0x13044ba83491565 0xb743518ac70932) (w 0xc9c1168abb0556 0x2ab45578abd063e 0x1b6c33786430c8e 0x16410581e71552))) (q (q (w 0x1c5a36dc5630ac2 0x8ec557c7310fda 0x7c4162858905d2 0x2b26073814e958f) (w 0x2b2e38c87df0ea5 0x2b36246848512c1 0x1b843c846db8db6 0xba23c8c74508ee)) (q (w 0x8d41944acf9546 0x2b4e0db882a95a3 0x2b561f68a230f75 0xdb41ce4ad78bda) (w 0x1f7c3b64ad9836e 0x1ff43ef873e8edb 0x2b6e34882fb0e7f 0x1b2a56ec0671005))))) (q (q (q (q (w 0x1c3918adf8fae 0x1c663ef871895c3 0xfb40038adf0eed 0x1b643f5868295bf) (w 0x2b9616e82e895c7 0x2912573c6350a91 0x196c56046e38dc6 0x2ba631e82fa948b)) (q (w 0x196c575c2dd05f5 0xd541ac827695db 0xd660f8854a86ab 0x6ac0d283390711) (w 0x1b5636b86d48713 0xfb437287e50ee5 0x1b9631d85468daf 0x8ea3c7c79b0f1d))) (q (q (w 0x2bc62c48aef83e2 0x2bb2579c6710cfd 0xd9c56d4aed86ce 0x7c42c7854a95eb) (w 0x2be63f4868295ef 0x24b257dc34913e1 0x1a0a57ec9250b86 0x28bc1cc4aff958a)) (q (w 0x188a581c2eb1603 0x2802144c62b0512 0xa242ed4a018cc2 0x90c1164b058c46) (w 0x28843404b078546 0x2c2e1a4839f1613 0x1dba586c5c70d01 0x182c340476f8f36)))) (q (q (q (w 0x1be637086f8961f 0x1fba069c0d310b1 0x1b2c0034b118f06 0x103c2ed46cb8d9a) (w 0x69a366c6250c56 0x170c4b74b1382b6 0xec44844b1592ce 0xec448e4b179202)) (q (w 0x102433f4b19924a 0x1c76370871c9637 0x1ce23a2c6e10e89 0xecc4b347398dc2) (w 0x2b8413143b38772 0x1c8e391826295c3 0x2c7647182251239 0x26ca58fc6350a8d))) (q (q (w 0x1ddc1f64b218b1e 0xd5c1a982768eef 0x2c8e510868686a7 0x2bc23e3c7c90f8d) (w 0x1e8438b4af1858a 0x185437087ca964b 0x28a456046e18eae 0x35c0694b278cb6)) (q (w 0x110c223881481a7 0x2cae042818a9653 0x1a42596c319061d 0x2b065608b2f8c72) (w 0x1b1636386c5000d 0x191450b81f1136d 0x2cc63e4871a8d8f 0x2cce33083650601))))))) (q (q (q (q (q (q (w 0xbe2583c1e7160d 0xbfa17cc3010c66 0xd9c57f430185ba 0xd243404b358ce2) (w 0x2ce61c186a8966f 0x11fa59dc669061d 0x2cfe0798b3d89c2 0x2da5a0c3ad07ad)) (q (w 0x18e43414b438112 0x1fac5a3c2eb168b 0x2da36cc6d90e62 0x5640634b4985a6) (w 0x1fcc39b8b469697 0x2d3e03880b4969b 0x2bd616e865b15e9 0x19ba5a8c7f90e29))) (q (q (w 0x71c0a44b53864e 0x227443b86dd16ab 0x2d5e0d681488dbb 0xba25acc36515d5) (w 0xdb43484b5b9602 0x2d7e2e1867e96bb 0x1e525b0c36d13d1 0x2ca3cac3ed1446)) (q (w 0x2145a74a23855a 0x2d8e19b835a969f 0x1fc25b2c2c3073d 0x18e438d86810f92) (w 0x170c1a48ac715e2 0x1a3452486108e37 0x138c3388a3696cf 0x1b344ed4b698cb2)))) (q (q (q (w 0xd2416e8265158e 0x8b447c89e11372 0x190c32289171266 0x191c18f8327160e) (w 0x79c10589d50cde 0xc7c193822c8d9b 0x1b3435182ab0cde 0xbaa366c05903ce)) (q (w 0x28f417c4b6b9452 0xf5a5b7c39d16db 0xeb42b186a1085e 0x12844b243d780b2) (w 0x2dce420897916e3 0x1a025bac6a109fa 0x2dd41eb4a9f953e 0x26221ebc6db0ac6))) (q (q (w 0x2dde4ba8b758942 0x158c36683d710a2 0x19144dc43d78ac2 0x2d6407986dc8d9b) (w 0x1a1c31784c905fe 0x1f7c39e87ef0d02 0x82c39887330fda 0xd2402c83ad03ce)) (q (w 0x121c4cd46dd85ba 0x5244ba8075152e 0x36c43b81d5029e 0xb7436e82eb0192) (w 0x170c47c82251266 0x19a44dc89890e36 0xd245bb88510c8a 0x27841d681e70416))))) (q (q (q (q (w 0x26ac35e89db0d72 0x14ca36ec3d70db6 0x191c48b4a97884e 0x19144ce46dd8dba) (w 0x191c483871b16f3 0x269435589a90416 0x1b7435986db0d62 0x1c7411d4b7b87ae)) (q (w 0x2d64318854696fb 0x1fb43ef873d0f46 0x1e7a3f5c7eb0fde 0x151c39d8b7f8ff2) (w 0x1a04317863515d6 0x161c1d883650fd6 0x170c52e8965111a 0x121c4b2473b8692))) (q (q (w 0x1cec5c0c98b0fd7 0x23a411289230416 0x19144ce897916f6 0x191c48386b1134a) (w 0x1b7435586b31352 0x262a39dc6db07ae 0xd7407b86a90a22 0x2d6457582ff111a)) (q (w 0x1cf43f786810c5e 0x1cc439987ed0fbe 0xb7439d884113e2 0x25e448385c30692) (w 0x248c3228647133a 0x26a45bd88e9044a 0x1aac35886b3134a 0x158c10583d70dba)))) (q (q (q (w 0x13bc5ae43d78db6 0xc7c086830e8dbb 0x1cce31e85488e63 0x8fa39dc2ad0151) (w 0x2dee2ca8b5d80d2 0x1a32548ca910c21 0x55c5264b838bbe 0x2dfc3fb4b8582aa)) (q (w 0x2e1e524861296ff 0x15aa5c4c7df0ff9 0x2240c54b8b8b36 0x2e3e55087a2971b) (w 0x2e4e2a78b918d02 0x11ea5cac4fb08f5 0x18c40a4b9789ea 0x14143524b9980d2))) (q (q (w 0x1a0451d87aa9737 0x28ee29e85c30ab2 0x2e7602b80590621 0x29325cfc4310c09) (w 0x1f125d0c5e90bd6 0x2e8e3d786110fbe 0x15625d2c2ab0461 0x1340a64ba39746)) (q (w 0xc3c5ce8ba4974f 0x2e9608a84810622 0x28ee33885df1475 0x14f42ef85c31745) (w 0x2eae4f686109753 0x36c1a884c914e1 0x2eb631a855694e3 0x2c462378b110d09)))))) (q (q (q (q (q (w 0x1fda3d1c7df0f45 0x2e243d747f7945a 0x1ec63e487b0945b 0x14e25c4c44b0a71) (w 0x45454d4baf89fe 0x14e25d2cba51763 0x14ea5d9c44b09f6 0x2ede2288bb589ae)) (q (w 0x2ee627a84d10a69 0x1a023d5cb510f55 0x10ec29d4b518b86 0x2ef62ee86a09777) (w 0x2e4a5dfc4871209 0x226a5c9c3b10b86 0x2f064cc89e109de 0x2f0e2a78b8f0d09))) (q (q (w 0x1e163c2873514e1 0xc42533ca6708dd 0x4542b0c4810ac2 0x1e963e487a494e3) (w 0x2f160a6802d0291 0x2f1e35e859f0cdd 0x1f725e4c2290619 0x56c19d47dd9542)) (q (w 0xb401782f48677 0x165c2c089689543 0x260c2ef897c9797 0x2f3e027856a979b) (w 0x2f4633f8a110c29 0x1a5e9c40f0a75 0x2045c246d58daa 0x2060d7817702f2)))) (q (q (q (w 0x11f20bcc67117a1 0x8ac18841af89fa 0x24b407f8896970b 0x2f5e05081aa97ab) (w 0xc342fd85f30461 0xdb45044bd98d46 0x29ae1c08a6a9413 0xc325edc43b0a71)) (q (w 0xaac1884bdd855e 0x1d441cd4bdf861e 0x2f8e29e855897c3 0xc2a5f2c4fd08fd) (w 0x18425f3c20b06ba 0x17743544be98bbe 0xb14161882097d7 0xd342648a0897db))) (q (q (w 0x1d5e3ac875697df 0x6aa5f8c8010736 0x2fce1bf830b055a 0xc3a5fac4450c29) (w 0x115c05d4bf794d6 0xf1429e855a97f3 0x19c43414bfb8cba 0x209416389d897fb)) (q (w 0x300624a897097ff 0x200a3d7c7df0f5d 0xbdc5d84c03888a 0x301627085349763) (w 0x301e2e18b230735 0xdb43388bf10db9 0x19c45c94bf18cb2 0x2ac655889e89727))))) (q (q (q (q (w 0x1b72604c6710d1d 0xd3443046dd8ce2 0x1a92606c9731817 0x18e417e8c0f86ba) (w 0x1b741b68a6c9823 0x165c2c9896e9827 0x305e0868a2a982b 0x30664b983b1136d)) (q (w 0x81a60dc4ef13d1 0x1cea019c033051a 0x794019420780a2 0x8be0f3822e8067) (w 0x180a146c5bf0c01 0xeb41ec46018b7e 0xef61d583bc87b3 0x8b21d5c3ab077d))) (q (q (w 0x79c119422d83ce 0x8c60f382308467 0x175a1dfc5bf0c09 0x16f42ec45d78b7a) (w 0x176e2de85da8bb3 0x812104c1e50411 0x190c363420583ca 0x181618b8c168c07)) (q (w 0x1742363c5bf173d 0x16d42e745d18b6a 0x17362da85cc8b9f 0x87a10dc1df0435) (w 0x77c10e421f83be 0xf361d283cc843b 0x17ba0fcc1dd03f1 0xe8c1dd45ef8b6e)))) (q (q (q (w 0x17c62db85f08777 0x14fa2f6c5b70bd9 0x7740fd453f8b72 0x1cee0e98b4e83f7) (w 0x27e25a7c57517f5 0x193c3484b9f8cae 0x28de32d8a3697f7 0x1b72599c0ff1665)) (q (w 0x196460d46dd8cb2 0x1e3632d878c9837 0x28ea5d4c5711751 0x161c5c94a3b8ae2) (w 0x2b6e32d8ada9727 0x2e82609c6591825 0x18bc6084ba18b6e 0x2e9617b8ba49823))) (q (q (w 0x1a368c6d1000d 0x1b3c00346c98d92 0x1b3e38f8262800f 0x98a38fc72104c5) (w 0x1cac15042638e4a 0x1c863a383328543 0xcca392c7490665 0x1dcc1f643338e96)) (q (w 0x1d1e3ba83ec8e57 0xfb23a4c77907d9 0x1df41f6474b8ef6 0x14fe3ce853e87db) (w 0x19023b9c7cf0c81 0x1f5432047758fa2 0x19063e986408ef3 0x1c82380c7f90e01)))))))) (q (q (q (q (q (q (q (w 0x1fb439247218ff2 0x1dce3f687728e4b 0x1dd2374c7c90dd1 0x1e6c37b47758fbe) (w 0x1c0e3cd87028def 0x1baa37fc7590dfd 0x1d6415046eb8eb2 0xcce3ac83328543)) (q (w 0x1b3a3acc7e50ec5 0x1f9439546cf8fca 0x1b263f386c88e57 0x1d1a38fc7e70e3d) (w 0x1f5c38547478fce 0x1c463eb87108e17 0x1d923aec7d70eb9 0x1ef400347638fae))) (q (q (w 0x98e3de8262800f 0x1b9a3a4c7bd0e91 0x1e5c38346e78f2e 0x1d7e3cb875e8e0f) (w 0x1b423b2c7970ecd 0x1e5c3a546d18f2e 0xfd61fa801a8e97 0x6a3b3c94f0035)) (q (w 0xeb400d43a18742 0xfc61f8801a875b 0x6a1fdc3fb0035 0x251c00d477b91c2) (w 0x1e5e49b801a8efb 0x6a3cdc93b0035 0x257c00d479d92b6 0x1f264a9801a8f7b)))) (q (q (q (w 0x6a3e7c93f0035 0x252c00d47d19236 0x1f5641c801a8fa7 0x6a3ebc9430035) (w 0x204c00d47df91fe 0x6e42f801a8fcb 0xffa00cc01907fd 0x3c1ff47e7915a)) (q (w 0x5600a83fe801f 0x1d9a1ffc8c90fcd 0x22ac1d04767918e 0x14fe0f1853e8743) (w 0x1df23bdc8a10ef5 0x22c43cb477d9182 0x1e6e45a879a8f2f 0x1ef23cec8d50f39))) (q (q (w 0x23343e447bd91b2 0x1f3e45c87ce8f93 0x1f4a3e8c8a90fa1 0x20bc3ea47d3918a) (w 0x1f5e45e87d68fab 0x1f923efc8a50fbd 0x215400d47e59012 0x1f9e32b8ba88037)) (q (w 0xe7a3f6c6571475 0x296c17447f994f6 0xdb453e480983e2 0xd1c1a488749027) (w 0x165c2c689669073 0xb8416f8ae090ab 0xbc417581ef10bf 0x29843d08808915b))))) (q (q (q (q (w 0x5400c89569013 0x1d42458c9cd001e 0x13241cf88c78db2 0xba2464c0db068e) (w 0x1fbc39c87a30e66 0x16242e186810fea 0x3fc17e473383e2 0x8942b548e186ca)) (q (w 0x13dc280801491ff 0x24de1ba8a009237 0xb743328a5905d5 0x199453c83989277) (w 0x2fd24a1c36d127f 0x25824a3c2c90b86 0x29324a5c4890926 0x152c2da82810812))) (q (q (w 0xacc1c3494f8a92 0x242a4a9c6a10d4a 0x25d24adc9110bbe 0x24ca4afc9b90762) (w 0x29f251dc36d06ca 0x29ec4f14a598592 0x25d42c589b894b7 0x223c2c5888694f7)) (q (w 0x16142c8896694fb 0x24942c5891c9753 0x25ec2c5896097eb 0x25ec2c28982983b) (w 0xd241a68858983f 0x308e22585309843 0xd9448e4c258a02 0x162c4b94c27910e)))) (q (q (q (w 0x2dac5004c29936e 0x1f7a615c36505ba 0x159a616c111020e 0x30c62f98c2f844a) (w 0x18d439a87a50a91 0x7c42c4873305d2 0x29bc1744c338b86 0x1ccc31c8c3294df)) (q (w 0x30d625389708e67 0x2ca61bc43b0175 0xeea158c2a50562 0xcc0c5475b8eb6) (w 0x18d433f4c3985ea 0x30ee3d089f70a92 0x2b7e22f845d15bd 0x30f6107821515c1))) (q (q (w 0x1a8261fc21317c5 0xe7a620c5dd09c2 0x16dc3084c43858a 0x77411d4c458b6a) (w 0x4640634c4783be 0x312e07281591893 0x1f82626c2e505f9 0x16244da4c4f9662)) (q (w 0x14443524c518b26 0x3156090847e98a7 0x30d262bc2130ab5 0x18e417d44a98952) (w 0x3166079847e986b 0x1ef262dc21105fd 0x31764ea800f002a 0x317e29e85df0aad)))))) (q (q (q (q (q (w 0x318604d80890165 0x22fa631c3710d21 0x31960ee81e30a92 0x27f2633c0f505f9) (w 0x170c2a349fd940a 0xe8c1d4894512b2 0x16ec34089ce98d3 0x19c45a84c6b8b6a)) (q (w 0x31be4c3897b18db 0x31c62e184c11875 0x1a0a639c50f08f9 0xa643474c758cea) (w 0x4842404c77852e 0x1cac3da85ce98f3 0xa042e7472b8b6a 0x31ee35686a08b9f))) (q (q (w 0x152263ec3830d49 0x18f42ad4c7f8b72 0x31d61a08c749903 0x2f8a022c0450ab5) (w 0x1f82641c299052a 0x10c0224c858f4a 0x321e29e8546808b 0x3226203840b0a9d)) (q (w 0x322e2dd85b70d19 0x1a0263fc5b518fd 0xe62646c5cb04fa 0x2c7c3404c8f86c2) (w 0x172c5738c8c9923 0x324e013823c991b 0x3c00c80150ef9 0x1aa42f986c2992b)))) (q (q (q (w 0x192c4c346c38d4a 0x313e6278240992f 0x11f264cc1210625 0x2b264dc3c109c2) (w 0x19e434740998132 0x32762fc86a0815b 0x113e051844f016d 0x327e3a587b70b99)) (q (w 0x323a650c7bf0bd9 0x8a42b34c8f8682 0x543e745f78bee 0x328e4c98019001e) (w 0x8fa1bbc74d06ed 0x32961ce874d9596 0x1a4a653c7570731 0x28e4349c6950c5e))) (q (q (w 0x48444c4695873a 0x27f64fa89fc9953 0x8fa655c65f187d 0x2c9411e47ab8f56) (w 0x32b629e82130a96 0x151a657ca050d21 0x108c2ad4cb1971e 0x197c29e8577187e)) (q (w 0xf0423e4c3f8426 0x2ff265ac0f31967 0x172c5e14ac5958a 0x1a825e1c1ed0696) (w 0x1d143d94cb78be6 0x13141a68afe9973 0x2c26584839895ff 0xe52371c6e30e29))))) (q (q (q (q (w 0x6462e4cbb9596 0x196c3474c5d93aa 0x2b065028ac0997b 0x1a4a65fc8010d25) (w 0x14444414cc18bba 0x1eac2ad4cc392ba 0x15dc29e865f0426 0x33160908a2a8f57)) (q (w 0x12a2590c5951641 0x130449844a98c8e 0x33261ea8480998f 0x315a665c7a10a8d) (w 0xb3c05b4ccd8cbe 0x6400a87c8999f 0x27d417e4cd19392 0x196c4fe4cd38e9e))) (q (q (w 0x2c8e591839e93fb 0xe7a66ac34b0b8e 0xd9c4fe4cd79442 0x1594157822c93fb) (w 0x84c6524cd98ad6 0x1806159860099b7 0xbe266ec6a50d42 0x2a541ce4cdf81e6)) (q (w 0x19c43464a958ce2 0x338e2fc8b0499c3 0x2da672c08b0315 0x258a673c2cf0142) (w 0xdb434a4ce9894e 0x1ebc3a94ceb89ce 0xebc2e4854699db 0x3d41b282fc875f)))) (q (q (q (w 0x33c602383cc99df 0x197c1b1821705f5 0x33d610c82fe99e7 0x33de20f841b0aad) (w 0x33e605c802b016d 0x159a618c5a11861 0x33ee345856507ae 0x157c67ec43107b1)) (q (w 0x10bc23c8b4099ff 0x3140b74d0180ae 0x177c3388a129a07 0x341e3b987fa9a0b) (w 0x195c2ef867116cd 0x34264fb8b5096cf 0xe2e1c5826f071d 0xe3e2e186711521))) (q (q (w 0x28da548c5611749 0x1b942374d0b89c2 0x1a1c3f787830f46 0x34362e18c908dcb) (w 0x2c4631a863b1621 0x1fc423786370d09 0x151c3d387a50f0e 0x34463c3846e9a1f)) (q (w 0xf62689ccff0d41 0x120427d8d15809e 0x43c51a4d1788fe 0x346e03884589a33) (w 0x114400a800f00f1 0x1345e74d1d88ae 0x347e06d8856979f 0x3486188804d0295))))))) (q (q (q (q (q (q (w 0x1a1a686c3491a19 0x32c61a485c31962 0x1fea691c11508fd 0x53a571c67115c6) (w 0x349e0738d2580e2 0x19ba694c1150901 0x111c30a4d2b8d62 0x20e36b8082888f)) (q (w 0x11fc36bc42f07b1 0x42c0a64d2d8902 0x155a697c06b039a 0x1a4a1e1c5e10786) (w 0x2a840a54d318bbe 0x12c0a74d3381d6 0x39c3bd4d358292 0x1b6c2b34d3781c2))) (q (q (w 0xdfc3984d398aca 0x39c03881449a77 0x34fe32c89e89a7b 0x8c25eec2b317b9) (w 0x166c69c4d4180aa 0x2e0e32b8b829a87 0x177c5c18a490c1d 0x30ee0f48c3a9493)) (q (w 0x15226a2ca2d0d1d 0x25626a3c53d0ae2 0x126449c4d498ce2 0x25726a6c9351a97) (w 0x128449c4d4f86ce 0x354e41b8d51926a 0x25446aac3490e65 0x251435c86bd12b2)))) (q (q (q (w 0x35344a086450a6a 0xc9c46f847f027a 0x354e25a84b71aa6 0x23f26abc4a11269) (w 0x354e6a98d598c8e 0xd3426481b91669 0x14d4359895912ba 0x217424e89410c86)) (q (w 0x4ac092819902ba 0x11fc06289391232 0x25726adc4b5096e 0x357e3598d5d958a) (w 0xd346af86a51ab9 0x59c19c81b106ca 0x220c25b81710992 0x1c435e84589abb))) (q (q (w 0x7540a785350a66 0x25646ae885d01ce 0x12dc1f983f70c86 0x24d26afc4b51272) (w 0x357c6b0c9410932 0x24e46ad8837021e 0x246423f80c50742 0x2b226a9cd53096e)) (q (w 0x168c1ec4ac980ea 0x14d43598d4e9ab7 0x24f424a89349a9f 0x358e1b2839c9abf) (w 0x1e36277878d08ed 0x24f46b2c48d1269 0x34445a64d679aa6 0x1ae44ac8c210992))))) (q (q (q (q (w 0xe8c1d38d651282 0x359649c88fd10ba 0x1fa41cb8b0f0d1d 0x1dcc3e687510ff6) (w 0xea41d382dd0692 0x53a587c3670ce2 0x217268dc5331a36 0x73c0ea888317de)) (q (w 0x2c3c47e83251a36 0x1ae44ae895112b2 0x2fbe33086b30d7a 0x217444180db1855) (w 0x12d425b816102ca 0x73c6b2853482cb 0x24e442e8d5d01b6 0x346e25b84b511fa))) (q (q (w 0x7540738bef0a69 0xd240b283a11a36 0x191c32188fd12b2 0x20dc49c8d671282) (w 0xfcc1fb89191abe 0x354c49e84b5096e 0x2fbe0e7853482cb 0x24e2642cc850a8d)) (q (w 0x354e49a8d1b893e 0xe8c2c28c850cc9 0x127c49a4c858752 0x357e22b85369abb) (w 0x2ad26b2cd5312a9 0x257433883670f9a 0x14cc29881ad0d6a 0xd2416e83a9074e)))) (q (q (q (w 0x5960b28d64956b 0x359e1a684c91589 0xb741a487cd15f1 0x2a5a57cc3a9074e) (w 0x23c4fd4a9789f6 0x7540e781689ad3 0xe9c1d2878c9ad7 0x3c1d0478d81fe)) (q (w 0x35b622583a18032 0x6aa533ca6705d5 0x36c1754d6f885a 0x35ce2fe856c9ae3) (w 0x315e1d483a518ad 0xd626b6c4511ad9 0x1ea26bac3a90746 0xac0a34b7d96fa))) (q (q (w 0x20da6bbc0e70316 0x190c4aa4d798942 0x113429c4d7b9aa6 0x35fe39c87a89afb) (w 0x10bc2404d8185da 0x358449c4d8388fe 0x361e2818d7c9b0b 0x36263e6872f05d5)) (q (w 0x319a5bfcb7f0a8d 0x36c5334c6785ba 0x27ca533c3a3074e 0x160c62b4d8b879e) (w 0xb743e64d8d8cbe 0x364666983989b1f 0x2d626c9c2c30739 0x2a761b28349153a)))))) (q (q (q (q (q (w 0x35b26cac5dd0aad 0xce43524d6d929a 0x2a2c0ea816b1b2f 0x28da6cccd6d0a72) (w 0x35b455a4d9b8ce2 0x2c3c57c89510976 0x356455ac6710cb6 0x237a6cec95915f3)) (q (w 0xb741a489451866 0x23f43228951064e 0x1acc3238d990cde 0x15bc4ac8d9d12ba) (w 0x280433087909867 0x220c49e836501fe 0xe9c1d2850509fa 0x341c6cd4a0189c2))) (q (q (w 0x257432d8d078ce2 0xea41d384e11402 0x12ec5f74a0185ba 0x23f41598cb1070e) (w 0x25144a886a10d4a 0x19146cc8d970c8e 0x25641d483a30d66 0x25546bd8d851866)) (q (w 0x2fbe48c81651aa6 0x2572619ca2d0aad 0x25646c28bef15f2 0x5946a989551af6) (w 0x19146344af99232 0x365e1a48b5097df 0x191c6ccca0111f9 0x35ec4ac891915f2)))) (q (q (q (w 0x2be66a989551b0a 0x367649e84871269 0x363c3cf4d9f89fa 0x191c3228c6911fa) (w 0x2e0a6c7c3a9074e 0xea41d285df1866 0x1ffc6cd4c338ce2 0xc8c6cc4da18f62)) (q (w 0x196c6d08c5711be 0x6b45ed4d9989c2 0x10ec25d853297b7 0xe7430a867f035a) (w 0x1e943ab87c30fe2 0x170c63487a90f42 0x11da6d0c959128a 0x1e845f74da381ee))) (q (q (w 0xe9c1d28da297df 0x319e1ba8c669b47 0x368c49e84ff1106 0x19043bc878f0e8a) (w 0x196c1d483a705ba 0x19066ac84e10ce2 0x1e3e6a9864712a9 0x19043c78ab511f9)) (q (w 0x354c4aa81651232 0x20dc6c28d7b12b2 0x67c092416595f2 0x2f9427e80c50d4a) (w 0x67c245893c833f 0x1acc57c88371272 0x25546c2816512ba 0x2a0c62b41659aa6))))) (q (q (q (q (w 0x2a045de8556833f 0x3602320c3a9074a 0x14e23c7cd7503e2 0x15c23f4ab583a2) (w 0x1af429d4af988f6 0x5344a8806f1a3a 0x546cc8c3309ae 0x13fc27d895d02d2)) (q (w 0x444a684fd1ad6 0x358425b84e10226 0x2be449c856f02d3 0x27ac4414bbd92b2) (w 0x281427e84ff12ba 0x31a424c879f1282 0x25242cf8951126a 0x138449c856f177a))) (q (q (w 0x25225dec95915f2 0x2be45de859b02d2 0x20dc4ac856f1272 0x190c0b289191aa2) (w 0xf461e8847c82d3 0x2ef61b281b70739 0x1d0a619c64112b9 0x1c0e1b281950e06)) (q (w 0x25142bb819f1ae9 0x67e32388fd0c8a 0x1c0e07a870319dd 0x7043818d071985) (w 0xe9c16e8a011282 0x1c0e6ac84e10752 0x52c0a6817b01e1 0x44c323832700de)))) (q (q (q (w 0x67c46f8703106e 0x2be4004801102a2 0x1c0e3218958833f 0x67e0b28919033e) (w 0xf542b580550901 0x5a40cf894918af 0x13f457c416982ca 0x196c4ae8d4d1282)) (q (w 0x5960b2891902d2 0x183a0b4c1d50a69 0x35620cfc54713da 0x35246c749ed961e) (w 0x330e337856f0c86 0x24e2683c1cb0a69 0x59449e8935090e 0xb741b382fc82cb))) (q (q (w 0x1ecc3a28a449a3b 0x35461098ada9a93 0xbaa6b0c2dd05d5 0x2f4c3444d6b868e) (w 0x5960b28d6497a7 0x14ca3b9c2dd0ee5 0x12dc5474d6588a2 0x35d60d98398951f)) (q (w 0x31a6b6c0151ad9 0x14c26c0c10901c6 0x541d04d8589fa 0x112c4a68d6c8743) (w 0xe864a683a09adb 0xf426c7c3cf08f5 0x366627d83d18226 0x12e22ecc2910bb1))))))))) (q (q (q (q (q (q (q (q (w 0x13ec1d04da389ea 0xd9c1cb4da589ea 0x36a627b84b89b4f 0x36ae214842b0d4d) (w 0x299a5cac3cf1729 0x25646d6c85d06a2 0x36be25d84d509ae 0x1e4607f8791126d)) (q (w 0x25644a8865b13d9 0x1acc35c86bd12ba 0x27b6243893c926f 0x2544587c65b161d) (w 0x1ae435e895d12b2 0x28043814db18d66 0x36bc49c4db391fa 0x36bc50085309b5f))) (q (q (w 0xb746d88d7b12b2 0x35ee48c8d5312aa 0x3562586c34b1619 0x35ee6a989551af6) (w 0x1902619cc5f1865 0x197c62f895d1b3e 0x36be4a28a81074a 0x75429c8da513d9)) (q (w 0x355c06d883710ba 0x168c49a88df0f1e 0x251416e8daf1292 0x191c32288fd1272) (w 0x35ec6a989551232 0x2804320478f8ade 0x197c2b88c5f12ba 0x36b2320ca81074a)))) (q (q (q (w 0x36a44f6c4bb09a2 0x280667d85fd0742 0x257432d86710f99 0xb7432089491402) (w 0x23f449c8959128a 0x1e3c32386430c8a 0x59448c83a9074e 0x19066bd8d5312aa)) (q (w 0xb745008b0f12b9 0x190c47e893912b2 0x25540b289190c8e 0x15c44a2478f9aa6) (w 0x2806321864518d2 0x354c4aa878f1292 0x1e3e320879f1af6 0x184a55ac5051569))) (q (q (w 0x25526abc2c9088a 0x19043cf8d531402 0x237c57b8d589403 0x166c2d18935128a) (w 0x1e7c3c78a011292 0x25541d483a30c82 0xdd444146419aa6 0x14c427084f90d2e)) (q (w 0x19c43ba87fd13da 0x17cc1d0895d0cb6 0x2c1416e85dd0bea 0x191447e893912b2) (w 0x25342cf86470c86 0x220a34bc3a9074e 0x13e43bac95d0f22 0x13841d383a509ee))))) (q (q (q (q (w 0x140c28087748f1f 0xe9c1d2878f0742 0x35646d2893d09c2 0xd244ac47758cbe) (w 0x1e2439c82eb0c86 0x20dc49c80d708de 0x354c4aa83a3074e 0x246447e82dd0976)) (q (w 0xd1c53389388f13 0x12ec3c481d510ba 0x191c48c88fd05ba 0x25243ba85310a72) (w 0x35ec32089510d2e 0x24dc48c8d5312aa 0x19066a989551232 0x82c4a48b8b18d1))) (q (q (w 0x1e84540823f1b1a 0x1dc43b587690e3a 0x1654163806707d6 0x109c4a889351022) (w 0xe941d08d6d089a 0x1a5e33e843b0746 0x24e43b8c2dd13d9 0x1a5c32384b911fa)) (q (w 0x354c4aa81651232 0x354c4aa87030c82 0x220c1ba878c8d2f 0x198427b84f912ba) (w 0x3694214893d0742 0x1a5e32089190d2e 0x1984191878f11f9 0x330c2d489508e07)))) (q (q (q (w 0x257433087030cde 0x369429384f7127a 0x24e43b889588e07 0x191c32188fd0972) (w 0x354c4aa81651232 0x354c4aa86410e06 0x59634b88df1232 0xfac3b48a811865)) (q (w 0xe94193883700ca 0x169c4a2856f0746 0x1962d189490cbe 0x19466186a112b9) (w 0x1962d189490cbe 0x1c0e1938d791271 0x24dc032c0650cde 0x10ac4a889351022))) (q (q (w 0xe846b68429089a 0x354c4aa891902ca 0x1a5c46f86410876 0x197c661895c82cb) (w 0x168c49c89491b3e 0xc8c6d943a18cde 0x354c4aa89190742 0x19040b2845112a2)) (q (w 0x19143218c688743 0x19c1f5876b0f42 0xe941d088df0b2a 0x10ec6a989550746) (w 0x20442288951126a 0xe86320816508a6 0x1a5e1f5876d0ea5 0x19c1f58bef0ed5)))))) (q (q (q (q (q (w 0xa321d1c3a3074a 0x1c0c33785a319ba 0xe8a032c95100ca 0x190c03288df0b2a) (w 0x354c4aa89190742 0x254449a83ef0876 0x594229881108a2 0x161c6d040658c82)) (q (w 0x19c41648645128a 0x149c4ae89591a9e 0x19435986b90a5e 0x114c49a89511022) (w 0x19040b2840d08a2 0x1966a989551232 0x24d40328d4b1281 0x596162861280cb))) (q (q (w 0xba2146c3490d0d 0x1d1465f43a18692 0x115404580ba8747 0x1c0e11a85ae8c83) (w 0x11ea3b4c1bd0731 0x346c4aa476b87b2 0x345a3b8c9350c8a 0x19408a8311044a)) (q (w 0x1e2611282588eeb 0x5223c6c1111a41 0x35744aa478f83aa 0x1c6c3ba88de8f23) (w 0x1af42948951029a 0x25643b889450cde 0x35344a0847f0c86 0xc44105864711fa)))) (q (q (q (w 0x1c6e032831f022a 0x2e7438d8d5b1521 0xc7c23f848109f6 0x19408a8d4d1282) (w 0x90238dc9391b3a 0x4545f247718586 0x1c6e38d87908eeb 0x24e23c8c2250621)) (q (w 0xcd4344471b8e36 0x21760278d289023 0x53246fc6450755 0x13f43504919835a) (w 0x25162808c9c926f 0xc4a4f6c711043d 0xd241cc4a018706 0x2664243898694cf))) (q (q (w 0x112c6714a9192e6 0x1e6a5c5c6b507de 0x260400a800f0032 0xcee1be833a97df) (w 0x30ce07180eb0f35 0x327607080e70f35 0x32fe26b808b0309 0xbfc1af80bf15c1)) (q (w 0xefa661c2fb19e6 0x12b41f642a98552 0x15ec1e14ce38816 0x70c0db88068787) (w 0x2b4e0e08ad29a37 0x348606780dd0da9 0x3c00a80190fa9 0x133c6d14d4b9092))))) (q (q (q (q (w 0x5b619c816c9a9b 0x353e2bf8591137d 0x33426a9ca6b0d45 0x338a668c9c9001e) (w 0xbac34080270daa 0xbaa6acc2e90d06 0x5b40d2485f90be 0x19c41a88aa682db)) (q (w 0x356e08a847c954f 0x1c2c0808c5b03f5 0x316e39387230da2 0xd3c17482830d0d) (w 0xd6a6aec9f714c2 0xe826b6c26504de 0x2c041d0c1dd03c2 0x22fa580c8a30692))) (q (q (w 0x1d3c1cb4d798c8a 0x3636112830c9af7 0x77c32e83c50ab5 0x29c45d24d9d83c6) (w 0x22cc24f88ae94e3 0x368624988ae9b3f 0x24fa528c12314a1 0x152a6d1c34d0362)) (q (w 0x78c0ee8da58762 0x88c08883109b5b 0x36c66d088ce9b5f 0x2e26d9c1b10731) (w 0x233a6dac45703b2 0x36de3238d9f9b3e 0x233a6dcc73f0d1d 0x2b542f74dbb8912)))) (q (q (q (w 0x159c2188b408bdf 0x228c53083a09b7b 0x170c4654dbf9b6e 0x169c2d488bf18ca) (w 0xe844514c658ade 0x164c3324dc19b6e 0x22ec3598b9a9b87 0x21e446b835d090a)) (q (w 0x77c5ac8aed15d6 0x37164598db71146 0x33ea6e3c4851175 0x2a0c6d64dc98be6) (w 0x22bc45f88c3169e 0x15bc0ef85a50b3e 0x372e39c8dc09507 0x1cf26d8cdc51b61))) (q (q (w 0x36726d8cdb11b7e 0x1e7c45788c31502 0x31962b78c650b46 0x232c44f8ac7117d) (w 0x19bc5418c650c8a 0x228c1a481e103be 0x233c18f88b31b6e 0x2a0e6d888a71b42)) (q (w 0x19c43e687e916a1 0x1acc35e88d71196 0x371c0f0c1e303c2 0x36dc451834908b6) (w 0x2a0c4598da1119e 0x116e6d088cf1af2 0x36dc451834903c1 0x116c245882c83c3))))))) (q (q (q (q (q (q (w 0x36b445f445b9166 0x190c6dd4a83915e 0x116e459845b11a6 0x14ea519ca330e79) (w 0xdb41cc44298852 0x31962cf8dc8958f 0x2d446bccdcb0fe9 0x190c45f88d30692)) (q (w 0x18bc6db88a30c8a 0x194c4678c651196 0x1974461865911ae 0x36dc580445b88b6) (w 0x20b418f866e9187 0x22ec1b2849d114e 0x1a9428884fd10f2 0x116c45b88c306ba))) (q (q (w 0x230e32188d31166 0xc141ae82f9114d 0x2f9433786a501e6 0x116c45b81df09fa) (w 0x20b452e8878919f 0x22ec46181c1036e 0xe8439789f5119e 0x116c45b8db71146)) (q (w 0x370222dc64311a6 0x15bc4578dad1afe 0x234c32288bf1166 0x1ac422d482d8c86) (w 0x163c6d6445b905a 0x19bc18e889f115e 0x27d43d28aed114e 0x77c1d0872f0e6a)))) (q (q (q (w 0x228c32288bf1166 0x116c46b882d1b6e 0x1a0a0efc64311a6 0x1af445d84c11af2) (w 0x116c46b867103be 0x190c45988d30692 0x1a0a0efcdb71146 0x22ba22dc6710fea)) (q (w 0x232c1628c470b2a 0x20b639a8b3103be 0x22ec46b81e1119d 0x1304232862f0ce2) (w 0xd24343854d0d02 0x190c45f88d30b86 0x232c0f181dd0c8a 0x36dc45188b303be))) (q (q (w 0x1cd43d2872f13ea 0x2a0a0eec7390fea 0x774459856f0b4e 0x1cd43d2882d113e) (w 0x190c1d088d283bb 0x7760ee8db71146 0x14d20efc10f16a9 0x115c5d741e189fa)) (q (w 0x174c228862c83c7 0x119626a8bd28743 0x15360ec84570a71 0x367a416c85d07e1) (w 0x1a7418741dd83ba 0x1c6c41b487988fe 0x14fe1d4853e8e37 0x30922ecc4150bb1))))) (q (q (q (q (w 0x75c65f48378d6a 0x228e2da8ce2913f 0x2382453c57118bd 0x161c4a348af8cc2) (w 0x22de0088d2c9167 0x24ea45dc3f91715 0x6f457f48bf8caa 0x232e0db8cea9187)) (q (w 0x296a467c64f1285 0x193c40948d38caa 0x235e2bb8cac9027 0x3352470c27b1919) (w 0x2403f493b8582 0x15dc655407d80fa 0x229e32b88a680ff 0x20ea1acc53d06b1))) (q (q (w 0x1a824a1cb9915ba 0x2b824a3c5fd0a02 0xa5c19880bf008a 0xbfc11d82ed05d2) (w 0x1d1438e873915d6 0x774109865f05ba 0x8ec13e82e8852f 0xb7438e8739052e)) (q (w 0x1b8c11d42978426 0x197c2bb8c83053e 0x1b42371c07f0426 0xbfc0148045017e) (w 0x1e844fa82ed0a96 0xb7438b871514c2 0x197c29e82f700ca 0x774109857703e2)))) (q (q (q (w 0xa5c00f82ec94b7 0xbdc03282dd0e72 0x19cc22f8778852f 0x182c2e786d10776) (w 0x253c01183df0812 0xa5c3d4854b0a92 0x296c11e823b007e 0x1c9c367875f0f6a)) (q (w 0x156c61f82f700ca 0x14f432f82130aee 0x16dc0f882dd0dc6 0x1de222fc1dd00fe) (w 0x1de2230c67b08c2 0x1d7433a83bb15be 0x77420487770e56 0x1b1422e875a8b9f))) (q (q (w 0x173c33d84610ef2 0x1024305828108be 0x1ea42a5854907be 0x30fc17b8065052e) (w 0xfc11d807f0b6e 0x84c2bb855b047a 0xf7e0ee853d0cbe 0x17610a805d0479)) (q (w 0x357a10ac6af0d41 0x35fc2a544098d6a 0x2ba42ac446185da 0x19ee1e285568b9f) (w 0x26c464a46e38a7a 0x1d6e27e854c8e57 0x1ef23aec03d0435 0x3c23afc1130212)))))) (q (q (q (q (q (w 0xbfa078c0110012 0x253e3308b4f1972 0x296e07d82e505fd 0x522541c0eb1a49) (w 0x24ca56ec10901c6 0x25ba56fc64f0caa 0x2b865d489b30b16 0x2d42574c5ff0d51)) (q (w 0x177415b4ae795ce 0x2bfe18d8790856f 0x14d255bc2dd156d 0x1aac35044298852) (w 0x114426b85369603 0xa5414e861296ab 0x2e6666983969717 0x2f4e1b3865b05ba))) (q (q (w 0xbf417d80430205 0x15402c847c984b 0x12c027847c987f 0x287e50f8664988f) (w 0x317e27f811908fd 0x29325c3cb870d25 0x13b60ee84e909da 0x320e3fa8757072d)) (q (w 0x3a4f7c2df13dd 0x31f2646c453089a 0x7740404c7d8d5e 0x2e860ee8ba08103) (w 0x30f2456c1dd1159 0x7743624c3d83ba 0x1e0ee80068d8b 0x1b52364c1dd0d91)))) (q (q (q (w 0x77436546d583ba 0x1b460ee86d08d97 0x1ca2393c1dd0e4d 0x774391472983ba) (w 0x1b3e0ee86ce8e47 0x98a38fc1dd0e3d 0x774526426383ba 0x32560ee8cc2949b)) (q (w 0x356242fc1dd10bd 0x7746904cab83ba 0x7760ee8c5a995b 0x35d262dc4b30a29) (w 0x129c4714cbf86da 0x2cbe3198b2e9987 0x33564c2849912e1 0x338e07080e712ad))) (q (q (w 0x872675c6491369 0x3352389c6d10e26 0x1040cb4d2193ca 0x12344b84041832a) (w 0x35663688726832b 0x27a46afc6431559 0x35d6690836d09ce 0xc426bcc11515fd)) (q (w 0x35c5814d9d822a 0x36862d18d389b3f 0x36b64be849912d1 0x195c3278cd51b42) (w 0x139c34985dd1aea 0x19144d64da186da 0x239a6d8c8ed03e2 0x259a6dbc98d03e2))))) (q (q (q (q (w 0x7c46ddc97b0932 0x2d6c6d88d431586 0x195c3278cd51b42 0x1a4c59785dd1aea) (w 0x35d60db84e706da 0x34b26d0c07704a5 0x25dc08a8a5115fe 0x2002528c961091a)) (q (w 0x6dc1b68d75194e 0x7ec368870c994f 0x34b603b814c8e1b 0x1c4410d4d7583a6) (w 0x110c309421b8e46 0x3c00a87d69b63 0xfb26dfc9a30032 0x134c6a54dc18daa))) (q (q (w 0x36e457544d389b6 0x36e610b85eb06e6 0xbb26e2c11b08fd 0xbc12a4dc783e2) (w 0x300c41d4dc984b6 0x12844714c039096 0x26126e6c8e51b97 0x27126e7c4ab0942)) (q (w 0x218a6e8c64f0ca2 0x62a6e9c0d701a2 0x2f7a147c291051e 0x311c0a34bdf862e) (w 0x9c3864dd58226 0x183a386c2e905d6 0x28142f2868d083a 0x1a363f087c70fb2)))) (q (q (q (w 0x375e11383d50ad5 0x2d1a6ecc2990bd9 0x27dc53084c901b6 0x24e1488092968f) (w 0xd9417e8a3d13c5 0x35c61a38d709bb7 0x252c4b1849f12ed 0x377e24f896c9bbb)) (q (w 0x53a6f0c1f10481 0xbf26f1c14d0182 0x170c6874a339466 0x2baa687c3510992) (w 0x19c44fc4de58426 0x379e2ef838e93f3 0x1a3c4f484eb1741 0x1dae57c876a9743))) (q (q (w 0x2932659ccb30ab9 0x84c11f4de98b8e 0xdbc142845e9bd7 0x195c16e8de505d2) (w 0x1c5454089f514c2 0x7c438b87a10a92 0xc3a6f6c5770a7a 0x15226a0c30d1a82)) (q (w 0x37b411d4b7d96fa 0x37c62568a4c9bdf 0x243a6f9c4851325 0x4445a04df58e66) (w 0x2e9e02a8ba69bef 0x27a26efcddf1301 0x124c4b64df9943e 0x37f66ef89cc9bf7)))))))) (q (q (q (q (q (q (q (w 0x2bac1a48d090e79 0x191c4e48671121e 0x196c1b389d11362 0x190c322892b178e) (w 0x90c11289a307ae 0x159c69c85650416 0x34266fe85bf0b46 0x268c35e84570c45)) (q (w 0xb5c16c859f1a72 0x16fc1358dfd1a12 0x532684c5bd04e2 0x3841d64dff822a) (w 0x38060e9814701ce 0x30ba701c34913a1 0x1d145604c2f8b7e 0xe72560c7e30fb2))) (q (q (w 0x207a702c36d0366 0x2932703c9c905aa 0x10141428cf719e6 0x2b431c86350cee) (w 0x177c5cf8be90c26 0xae44a685b30af2 0x27d468489bd0ca2 0x10161b38a051502)) (q (w 0x24da2d9c10d0615 0xc741c349378b7e 0x1a8c350866f0a0a 0x9d413885bf0d66) (w 0x260424c896c8d47 0x1a8c705c9a31c13 0xc2a706cddf139a 0x28bc1cb4e0f8242)))) (q (q (q (w 0x379e2b88de6945f 0x17a4451ccad1145 0xbac3408bfd0432 0x27dc575868f146e) (w 0x1d444fa8a0514c2 0xd9c16e83970e9e 0x17a61a486710cae 0xc34188810d0719)) (q (w 0x3846193827504e2 0x2732709c5e913a1 0x274270acddf0c8e 0xae46f38e178c86) (w 0x34244de8de78cae 0x377c4e68e0d13aa 0x24ac35b8e129c33 0xc9c708866f1302))) (q (q (w 0x34244de82b9129a 0x377c4e68e0d13aa 0xbaa4a6ce15121e 0xbf409786431c06) (w 0x34244de865705ba 0x380e24e89a2825f 0x19bc35e8e119302 0x2984097892b063a)) (q (w 0xe743a7875113ea 0x207c4a68849037e 0xae470c89c905aa 0x377c4e68e0d13aa) (w 0xc32097ce15121e 0xd741b3892b063a 0x384e32289b0929b 0x38344ea894d025e))))) (q (q (q (q (w 0x37ba097cddf139a 0x37be2bb821303e2 0x37bc706c647121d 0x26f415c86451362) (w 0x37ca70cc8f11a12 0xc444c0838d0242 0x19bc35e89a31a82 0x4bc16c8d0904ea)) (q (w 0x38426f9c27104d6 0x2124334862308ae 0x38644958df3063e 0xb6416b85bd0b7e) (w 0x1a2c138826b025e 0x84c6408a449be7 0x2a043f187450cae 0xdb45fd4c818fb2))) (q (q (w 0x348c68c84e1112a 0x37ac1f18c809c23 0x21244c98e111256 0xae44b684ab0926) (w 0x28143f1871d0ce2 0x1aec4e886650fb2 0x16f416b84570c46 0x9c413582d90b7e)) (q (w 0x195c47885811346 0x27340978d09137a 0xd2c52643e39be6 0xec41ac4e118682) (w 0x1b2636486ee9c33 0x12944b646ef85ca 0x37cc4e683e31c37 0x43408a851487c7)))) (q (q (q (w 0x188a1fcc3fd07f2 0x16f42df84570d6a 0xb641f189d51c16 0x9c4135812f05ae) (w 0xf8e70d89cc825f 0x19fa1fcc3f90d51 0x24aa1fec673097a 0x53c06488bf061a)) (q (w 0x6b41ae84ab1092 0x243c1a487f9072e 0x19943f187570c9a 0x944127896d0b56) (w 0x273416c89d10ca2 0x9ac359861f0d5e 0x34244de82b904e2 0x38244d1812f0ade))) (q (q (w 0x1456243898084a3 0x24dc6f9c96d1326 0x94670489a304a2 0xc2a28ac51512d9) (w 0xe34495831f022a 0x153448784ff1bde 0x26f415c82750c8e 0x23c412889d51a12)) (q (w 0x268c2d289b105ae 0x9ac16c861f1c12 0x14544c9812f04e2 0x1e8470c89808a2b) (w 0xae40f882410e2e 0x26c42b78d09137a 0x145442480690b4a 0x9ac16c896d11e2)))))) (q (q (q (q (q (w 0x1456706812f04e2 0x27242d38de71361 0x275409785150b52 0x379e68489bd04a2) (w 0xd9c44a8e0f1255 0x379c6f7c35d06da 0x1454127825113aa 0x170c70b4de7825e)) (q (w 0x19ec54087c10c22 0x25b432b856f0572 0x177c2d389b10a7a 0x4bc28a85a91392) (w 0x34244de825113aa 0x19ee09084828a2b 0x264a705c10f08f9 0xf8c28ac5151bce))) (q (q (w 0xf8e23f84ff1346 0x1d3c6f581330739 0xbe43a089f51662 0x6fc70341338426) (w 0x1f1c6d3839d080a 0x1f8c3ec87e10eae 0x212409988f10cca 0xae41f180f3021e)) (q (w 0x26f432b812f0ade 0x9444ea83671a12 0x2b02099c515139a 0x14e447884e10426) (w 0x207c30f862105aa 0x6b40da89a31392 0x369c1ce8ad9080a 0x1f643f087570f8e)))) (q (q (q (w 0x195c09782b90fc6 0x27541b38d09137a 0x199428a89cd04a2 0x26f432b812f0ade) (w 0x273412889d51a12 0x4cc44a43e38a2a 0x19242d7413387c6 0x11fc27089e913a2)) (q (w 0x34244de86570242 0x1f6450281331256 0x9444ea8515025e 0x101608a831287c7) (w 0x22541c681b31092 0xae413a839d07c6 0x1d5c099892b04a2 0x51a1f1c2710fc6))) (q (q (w 0x22522d7c4811a2a 0xf8c1ae836d1932 0x4cc495825113aa 0xc34090838c87c7) (w 0x9c41f1824f0622 0x24ac128812f04ea 0x4bc2b786650266 0x275468489bd0cae)) (q (w 0x4be28a89cd04a2 0x264c28a8dfb1399 0x454119412f825e 0x8c2099c14d174e) (w 0x1efa122c04d048a 0x1641ec42518e52 0x14562f18a4c87c7 0x91c6ef866f1399))))) (q (q (q (q (w 0x385a2f1c12f0486 0x273415c839f0692 0x71c5d3461f9bbe 0x90c4c08d7110de) (w 0x298417b82710466 0x197c5ac88950ea2 0x1d3c4fa8d09137a 0x243c097820b05ba)) (q (w 0x6b45d346219c2a 0xbdc11986210c3e 0x4bc1218d0904e2 0x37ca30fce15121e) (w 0x342412281ad0266 0x4ce097824304e2 0x11fc34e819b0719 0x9d408a814d1676))) (q (q (w 0x90c1388d09048a 0x273430f892b025e 0x33b45a7419b9bbe 0x2cec1ae896d0736) (w 0x4cc10589bd0572 0x26c4684819b1326 0x190c4e883490c8a 0x273430f892b025e)) (q (w 0x91670a890f1bbe 0x2fc44ea86a307f1 0x9140868309112a 0x16fc32189d10692) (w 0x243c09782470572 0x273430f892b1c2a 0x66c4c981331bbe 0x91c6ef89cd0cde)))) (q (q (q (w 0x2732099c12f0486 0x27220cdcddf0c8a 0x1acc35e89d50fce 0x27444c0849d1346) (w 0x178c0cd89b10c86 0x26f415c81331092 0x2734097820b1a12 0x2c9457741339bbe)) (q (w 0x16944b689b11c32 0x34244de82b90ade 0x377c4e6812f0416 0x9c413582d911e2) (w 0x115c701419b8266 0xb5c2de85bf0c46 0x9ac099827105b2 0x1af470142458336))) (q (q (w 0xb646ef89cd048a 0x916138826b0266 0x268c6538d2f1129 0xb5c35886bd13aa) (w 0x190c4e883490462 0x8bc13582d9063e 0x342409782710266 0xc7c3378ddf139a)) (q (w 0x8bc0cd82451092 0x342409782710266 0x27347068ddf139a 0x2742097c9811bbe) (w 0x18944e486431aaa 0x243c2de85bf025e 0x384c18e88f10c8e 0x27d41628d7a8267))))))) (q (q (q (q (q (q (w 0x212424e89808337 0x19c4340422f864e 0x1ce44ea87f5048b 0x21244d189f10d46) (w 0x1ccc4788327045e 0x26c44c083490b86 0x385c3238645121e 0x18944e481331256)) (q (w 0x19bc2de85bf025e 0xbf405f870c8267 0x86416e8de505d6 0xd245768b0d16a2) (w 0x200439c87450ce2 0xd9c4fc87fb13ee 0x24ac1058aec845f 0x91e2df8c2f0ace))) (q (q (w 0x1fb44fc820b1299 0x1d1412389bd0cae 0x2d443f48a050fea 0xd2435989d50ce2) (w 0x1af44e48647121e 0x190c4e88e091346 0x1ccc47842478266 0x4cc35e89c9048e)) (q (w 0x268c323890f0692 0x384c32189d11c12 0x212469489928267 0x12841e083c51256) (w 0x19c3b783eb11ae 0xd640f8881f0f4e 0xec4478843b08ae 0x27244b685a90c52)))) (q (q (q (w 0x15bc09785bd0b7e 0x121c4c9412f8266 0x260470489a3126e 0xe445cf424792da) (w 0x1f043ff8b510c22 0x1eb454087b113ee 0x9ae33885df0b86 0x26044fc83b116fd)) (q (w 0x2f8c4c9820b1bde 0x195c2ef826b0dc6 0x27442e1824713aa 0x27244b6856f0c86) (w 0x169c4d8853d0b52 0x199c09985a3137a 0x243a123c13311e2 0x38244d18647025e))) (q (q (w 0x26c42cf89bd1302 0x4be09989c90b4a 0x4ba138c3491c19 0x8c2097c1330cce) (w 0x9c46fa4275974e 0x190c4d889d10c8e 0x4be123812f0c8a 0x336a123c1f105d1)) (q (w 0x2b2c120427186ce 0x8be32b822e85af 0xe5a1fccc8316a1 0x16f632b89f91472) (w 0x6ac2dfc05307b1 0x19ac09745e388fa 0x2fc6ac412f8266 0x1b3c3da4133804e))))) (q (q (q (q (w 0x188661e855a8c3f 0x18960f983b90a95 0x1b2a056c3610159 0x1852314c7230422) (w 0xb141cb469d858a 0x19cc256867e8d47 0x19d41a186808edf 0x1ed618a830e8f4f)) (q (w 0x2d0213ec27d1499 0x19c45c147bf80ae 0x207e3278df88fcf 0xd2c424c2c1072d) (w 0x225638f870e90df 0x183a478c4030c29 0x27dc2e2867f0806 0x100e3f087c70fb6))) (q (q (w 0x1c9a44ac8950439 0x2e7a1b0c36b06c2 0x34641c6490f975a 0x4be0978dfc9257) (w 0x2e0c49bc6350ab1 0x404365494d8bbe 0xe5c11b8aea92db 0x264e28886c29303)) (q (w 0x1e61280070de1 0x7c429e82970479 0x1bc606e86ca852f 0x1076212841d0c25) (w 0x1a924d1c50518f9 0xab411849b18d5e 0x28041c181ab00a2 0x280442942ad8396)))) (q (q (q (w 0xab24dec85b10ee 0x1e4c26642ad8a0a 0x1ad435344cd8e92 0x172c34047498706) (w 0x272633a86808f27 0x27360f8834705e1 0x27461a281f505e1 0x22323c9c34b0f25)) (q (w 0x181444349d58c0a 0xb8c3934ac1923a 0x2b6666085689597 0xc424eac9d51245) (w 0xd044e44b25862e 0x2e0e1628c4496ff 0x15aa4f6c9ed0e45 0x7c6494bad8456))) (q (q (w 0x106c211860e803f 0x7ac1a282f0984b 0x318e33c8c62985f 0x1dda63ec5e70d25) (w 0x8c2641c4c7097a 0x10e4354405180a2 0x73c4294c938356 0x133420588f09983)) (q (w 0x1562478c41d095a 0x18f417082df187a 0x30f60f3830c85c3 0x1572676c2df0f99) (w 0x2754420455d8426 0x248c35d892c93ab 0x313607d8c4c9a13 0xd5213bc12f04ed)))))) (q (q (q (q (q (w 0x4bc1a94355825e 0x2c160978b0486a7 0x2fda535c12f14d5 0x4bc0074bf7825e) (w 0x560978014801f 0x246a00cc12f0031 0x4bc6a9491b825e 0x4be0978c8c9aa7)) (q (w 0x323633a82e30f99 0x275648389d51355 0x21da6bdc00f0fbd 0x377e42d88530c0a) (w 0x1f426f3c3630e4d 0x1e726f5c00f0032 0x546bd4def8032 0x1dea6fac0191be7))) (q (q (w 0x15226fcc00f0032 0xe1413b4dfb8a7a 0x380e04280369bfb 0x37ba703c63905d1) (w 0xe5a6f7c00f002a 0x3826174870d04f6 0x383619f83450e4d 0x1a0a707c34d10ad)) (q (w 0x6fc4024e079c0e 0x212c06b89109c27 0x20a406d88329c2b 0x35c42140d381a6) (w 0xe161c28ae89c2f 0x219a70dc5dd0d4d 0x53a539ca731982 0x170c2a74cc180ee)))) (q (q (q (w 0x29ac1a98a548a9f 0x6d44014a558702 0x387e1118b249c3b 0x1f5a710c6af0a69) (w 0x9da711c0e101ce 0x22ba1bcc37f06f2 0x10c435048af85ba 0x6400a801a9c4b)) (q (w 0x3b43ea4e27801e 0xba2714c82901ca 0x2012715c34503ea 0x37e2716c1d503b2) (w 0x546f54df9802a 0x38be14d821c9bd7 0x38c6037810b0289 0xba2719c5e70d1d))) (q (q (w 0x37641cb4e358506 0x2c4c13b4dd98d1e 0x31dc1cb4b1386f2 0x38e62f386109c6f) (w 0x8266e4820904a9 0x38ee08681cf0291 0x38f608e811712ad 0x36f62d18dbd0ad5)) (q (w 0x29aa71fc6c70acd 0x39061868253050e 0x304004811101dd 0x191c244897081df) (w 0x121c4808e43890e 0x28465088b509c8b 0x22c2723c4d11161 0x9da724c44d08a6))))) (q (q (q (q (w 0x3945a5433b8676 0x393622b853a9c97 0x140c4584e4f8d76 0x31860368c609ca3) (w 0x301a729c2a50355 0x121c4b84c078592 0x286a72bc4891cab 0x19ba085c06f0216)) (q (w 0x396e2d48e598d7a 0x33ea58fcb1f16bd 0x1e7272ec5a30bfe 0xbd272fc07500de) (w 0x1f2a730c0e906a6 0x17742b34e638eae 0x399e63b8e389ccb 0x3182734c5e70e25))) (q (q (w 0x17146f44c6185a2 0x39ae243883a9bd3 0x135c00c4e6d8916 0x398c1ce4e6f89a2) (w 0x39ce24389009ce3 0x39d630a841f0c21 0x391a73bccb71381 0x39bc6f94e4789ae)) (q (w 0x39e626b8df389a2 0x39ee26784d51be9 0x1a0a71bc36b1c6d 0x38e273ec2eb08d6) (w 0xf144534e39857a 0x3a060ac89569cff 0x3a0e3ab87391c11 0x1de26dec2251b79)))) (q (q (q (w 0x25a23bcccad0a7e 0x35145f14cad8b46 0x3a1e5ce83ac9d0b 0x97412c82a30465) (w 0x35c4513828c8467 0x12f45264e898992 0x187c2e64e8b898e 0x1c1e38387268c3f)) (q (w 0x3a365fe8a0716d1 0x396a747c37f0625 0x29846b84e91864e 0x41c08887969d27) (w 0x341e2828d069d2b 0x95274bc3830e61 0x370274cc1e503ce 0x1cf21e5c3cb0792))) (q (q (w 0x1b841cb4dc19d26 0x3a4e0e1839e8dc3 0x22c274dc2c917a5 0x111a74ec4cf09aa) (w 0xd7c6f344478592 0x3a7e1b68d309bcf 0x1332750c31d0f21 0x36c43b4ea38882)) (q (w 0x3a9e54083de9d4b 0xbb4230872f0772 0xb740f8853d1bda 0x1e7c38e8ea69bdb) (w 0x14f40f885490f52 0x161c4eb4ea785ba 0x1542b54ea9936a 0x215c2c988709d57)))))))))) (q (q (q (q (q (w 0x1ec431283de9d5b 0x1cf43a087a11662 0x3abe16e81f10a7a 0x1e5a71fce3f0ad5) (w 0x3ac600c800f002a 0x15dc757ceaf1bc9 0x15dc6fd4eb386ce 0x3ad651c8b2e9bf7)) (q (w 0x37f275bc1b910cd 0x15dc6f6437d86fa 0x2eae5d58d469bdb 0x2ec05a82a705b1) (w 0xc7c086814c9bfb 0x3aee3688e0c9d73 0x3af64048751072d 0xd741b28b9b10fd))) (q (q (w 0x3b060ea853a9d7f 0x35c2114c2291d1d 0x7546024e8f85ba 0x14562f085149d87) (w 0x2caa762c1eb05d1 0x28145974b2b81ce 0x3ad675a8b029d8f 0xbaa25bc4b702dd)) (q (w 0x1d445028a61165e 0x8fa764c3970e9e 0x28bc175405f80be 0x24a765c2dd06ce) (w 0x1abc4a24093882a 0xd662bb8358928b 0xe823adc6b50eb5 0x198452d43a18d76)))) (q (q (q (w 0x3b363278ce094b7 0x2e0a626c6611899 0x196c68e4b838b26 0x1b8e32e86e29a3b) (w 0x27e2135c57104d5 0x163c70c49f98cae 0x379632f8de49c33 0xcea2aec65f0ab9)) (q (w 0x196c6dc433b86a6 0x295618a8a549b73 0xf2a6f4c5b51bd1 0x16dc28a43a5874a) (w 0x145606d8d0e8797 0x3a9a4a6c6571299 0x15c45d54d0f8aee 0xf7e0f883de9757))) (q (q (w 0x23c2528c31b14a1 0x197c64a48f1988a 0x77633081dc992b 0x3182371c5750dc5) (w 0xd445a34c618392 0x3a9e0e9814e968f 0x26fa602c1ad1809 0x20d2767c5950b06)) (q (w 0x259a768c327063a 0x12143f54ed38c8a 0x3b565148de48fd7 0x3b5e5408b3107bd) (w 0x2c4a728c4f91ca1 0x156a5ebc37917ae 0x15f411d4ed99972 0x94612885f09db7))))) (q (q (q (q (w 0x5222f8c15d034d 0x3ad41cc4edd99c6 0x3b7e3218e549d6b 0x3b860de81c11051) (w 0x2402771c071028d 0xe22772c86101b6 0xe8c67943899ca6 0x35ea1d1c3670bd6)) (q (w 0x246e27b891b0032 0x21126bdc7451a39 0x14d2729c8310b02 0x122476f4ee789f2) (w 0x162c2b989689dbf 0x259c2bf89ac9dd3 0x7540784ee99dd2 0x3bb60798d1c9dd7))) (q (q (w 0x3bbe4b7857912d1 0x3bc646d858f1211 0x274417881f710bd 0xf601e821e90bf) (w 0xc4210fcedf0de5 0x1ab44d549d183ce 0x4bc05a46ad8d76 0x87a097c15d033a)) (q (w 0x28c0d5419d892e 0x20ea77ac5031de7 0x6760ce8ef78926 0x15c47f4ef9843e) (w 0xdda6dec5a31b7a 0xa9413b426384c6 0xdde26c8862854b 0x4ba77dc3ad11fd)))) (q (q (q (w 0x3ad2097c0850396 0xb7c1754efd86da 0x3c062268bee9dff 0x3b2a600c4971801) (w 0x2d72781c3450582 0x7ac0ee4f058416 0x16244b341dd83e2 0x772590cb2112de)) (q (w 0x77617b806505ba 0x1c8a783c2dd19dd 0x1bb406f41eb83d6 0x1a72784c71b0d8a) (w 0xb244054f0b8876 0x41c3c84f0d858a 0x26c05a4f0f8636 0x3c4e22c85329e23))) (w 0x328278ac4511bd5 0x2abc1784ca18e52 0xaaf8482 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3456776133339973017135667135255494038388785156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940888539839766533),(25,125355601207437),(30,10847144912193109417993),(32,86441664369572614550798343),(34,108203214755541699262603271),(40,1035923583082487951),(46,89464348038143194538647559),(47,89464347903039054343880711),(50,1491011),(62,92369178460297),(63,13208364209366676987945),(64,3166850113202627131669033295454382120826470417),(65,2150158270771006118234128973406212),(73,130302598054029),(76,370272078236985594391291418254612587675654),(86,1720444884563640379),(105,810733705034899477),(119,824244503850426503),(120,98966516703367),(133,8301863588420138508423),(151,557121078272726585324201902213),(153,2150098843603384418180325745795078),(176,999920078253432979),(178,13577312605488242360361),(180,9445746397716004708505),(182,4503234731599910820776388678795406),(188,314474553079800153584981114928),(202,136347495702615),(205,1400681610680434729),(206,139098422452311),(207,279807698323500494243930701892),(215,1148541614467629206),(238,421967749017621098016838501415330152333316),(239,7932928701448255119508),(240,9445881507354093740192),(241,77380144799407919582142609),(245,119687567112829833253822501),(252,10773132750418941878276),(253,10773348923201055662084),(257,828761848849604741),(258,1026919682631073957),(259,113260906135695),(260,574473093789347045242760929446),(266,1148557009174143198),(269,262460819745340580137078677510),(270,10847144907794660253702),(271,16979525719),(276,1040432130981879958),(278,819750800968704134),(279,38388006967746290856157237),(280,1035923583082487942),(281,574473698252265855907775185030),(290,1711437685778645052),(291,11363649245956354228265),(296,311994441502579288907440308268),(305,311992928758686608703401328670),(309,13245334270803194994789),(312,314468205850073573737623715848),(314,69520023813379008008290457),(315,102266259734690),(318,2150158270771006118243477641109550),(324,9445818464106941382829),(325,6383316631413488566420),(326,1711436585126035509),(327,8744747577974843482260),(331,589428548463732511108972005697780283940902),(336,130870278536229392593764366),(338,860289795288826018),(340,1144046262788145329),(342,631418941572030865646854316182),(344,7047444454062500708488),(347,7010555477762455486575),(363,11843278096073809494024),(368,3991994022093203360272889059534160422334963716),(380,1396149973036613654),(384,11437512780696078565398),(409,130870721258093759498174490),(413,77075699505508196780597405),(425,851279847053607069),(426,1139514621251829917),(428,13134545706772720951337),(432,1819524075560099884),(443,1139534415614607388),(444,860288145685758111),(446,1148522919883980959),(450,1148544913472086175),(452,628940642055373859503874424974),(453,139650796011678),(455,2576175540341064627155385100779568),(464,9335137996365679403184),(465,4685936917164583174191),(466,262474421489161483201370275844),(469,15302434948),(470,896305396087570564),(471,107599010100150317097787465),(473,125350030385157),(477,11953868503918762827780),(478,15302492357),(479,1144046262788145326),(481,108203214796074095909396553),(485,279808000370424893023302664236),(486,12027664488512367419398),(488,999917328669024391),(491,1121523314164293758),(492,126457663250566),(495,7261835529744121302002566739337220),(497,126457663250599),(502,15053020595190753755202),(504,923326993851793540),(506,932334193106534532),(508,37783433377473434231472176),(509,986377388634980484),(510,1711436585126027349),(511,119860593524899),(513,113945870734198511432958029),(514,968378385771577497),(516,77077913344508114605703313),(526,13577312602189103489072),(532,1153045214430617760),(547,13577312604388730871825),(551,72845418376549429549342860),(557,1945624866401779772),(559,886396201694690895436865437737),(560,257522057164172478927826354196),(562,9445872500153832145056),(596,12147499033),(603,1004404982089474194),(614,2515281263158786803703400460992540),(617,9335047910074916995096),(630,2576128491667288936085707345477676),(650,2535581006341135292618278774939677),(671,224307217989731),(678,9445818456959444263057),(679,107599010140684363212816420),(686,108202919607636518030991401),(688,8597223188072423153814),(727,69521167655622367090229396),(729,7010591510957521100953),(734,38388006967746290587762736),(735,126457663250575),(742,13429734148748914294828),(743,7261870196599025378302320429162534),(744,13429788191944442740780),(747,1080994217999302828),(748,138554573168781),(749,1135037413527748780),(753,569519521387291336055482212502),(756,314474552710761668426156384304),(758,13503521126143398363182),(759,2555860942180513008015369606545454),(760,67103463518288104782012566),(763,1085495069048758447),(768,1080995317645164735),(769,136897519493157),(770,1148518522441425049),(783,277331515939669825596911108140),(784,32702415023542671729326757736682564768141433520132),(786,107598235323386772274356229),(788,17613609726801645310645872814238875652),(800,72845344589573134576918664),(829,999917328065290399),(838,933445177517486532621052477519),(841,1720444884026638398),(842,4685968442362444513312),(843,97020134307169429919137800),(846,13577312604388730732585),(849,1441214007326769193),(854,1157564208629399648),(865,77078319276465475716628670),(866,1751936540138848260),(867,1144046262788087982),(868,212945635140021792123253735428),(869,1787965337157812228),(870,139654687866980),(871,1751958533056086060),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,126458804101254),(876,15385147558008749203476),(877,1121523314164293729),(878,1720444885033213983),(879,3514653),(880,34156139369251541321482288),(881,13208364209366677250121),(882,2535568626940742411793932019531796),(883,3318031),(884,3481873),(885,3547409),(887,1744450650623841049373604325670916),(888,119989023840511190087385094),(889,16979525716),(891,3514649),(892,3547417),(893,1866130252360779871084523250941964),(894,16979230772),(895,3547421),(896,3383583),(897,1117020816129425449),(899,1301598570319036460),(901,3252517),(902,51177306242105847302383458256748167174),(904,3252519),(905,252559716987521837668862312452),(908,3449129),(909,548888),(910,3547433),(911,1769972931565568044),(912,124826092160020613624643610),(913,1783483730447679532),(914,126035017979635242799349786),(915,1819512527466643500),(916,1842030525603495980),(917,1026940575633997924),(920,1121500773102117017),(921,4612194980714644938793),(924,3547445),(925,7674552683927042113669),(927,3137847),(930,3547447),(931,14499618272979467206722),(932,77077913403056559163367583),(933,14942340130748496445506),(934,11843278096073809510408),(939,3547457),(940,3187015),(941,9408924968811555397777),(942,10846928735012546469897),(943,9371914347487110922366),(945,3252551),(946,3318087),(947,80273342496875),(948,1441205211233746973),(949,126458737123534),(950,3449161),(951,1711436585126060123),(952,10920940888539705516040),(953,126035018231857714196570165),(954,1148541614467506329),(955,14610298737421724516418),(956,4817127040285854007762667425721030200919236614),(957,756685010740740136),(958,1026900988382969956),(961,3449173),(962,128150748948012475185659933),(963,3514709),(964,70126220762173494038659208),(965,3383639),(966,828762947018981511),(967,8301863581822666064020),(968,1040432681274646678),(969,1711436586065633325),(970,12950091770787864870978),(971,80273342496840),(972,3514721),(973,80273342496852),(974,1134987379439861884),(976,3416421),(977,3449189),(978,3481957),(979,1711436585125765173),(981,31133566412661804285370376),(983,3449191),(984,3481959),(986,855784546662424726),(990,1143994578694602878),(991,117661570228375),(995,3481969),(996,1080944183911415920),(998,15237560108916392214578),(999,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1002,684627416702812184),(1003,1008886589873487968),(1006,3121529),(1007,810728206269186100),(1010,657604719426961424),(1011,14093884498193834369118),(1013,15033098325),(1014,38388006967746293205008422),(1019,3137845),(1020,4464643547772372779040),(1028,126034354072493372836585513),(1032,9445872506202152755387),(1033,4686017987454964072479),(1039,4686036011203080994878),(1046,532376181093206766191595561092),(1051,1148550411231920335),(1052,138548934582325),(1060,1441214007326769197),(1066,125352446599209),(1070,968374535467376775),(1071,6247244631740855176926266120110086),(1079,1441220607819104301),(1084,9482774990001538523286),(1090,711649014467035166),(1098,262474118076930293647676858374),(1103,8301958157414907936913),(1105,2211017883516157902312198535028742),(1107,13208440776058035019846),(1110,51177427936563469212387987541813526534),(1111,1396163716932083743),(1112,1117012568181407864),(1113,13577366650332836864017),(1115,126458266828947),(1117,77078319244940828349309135),(1119,4464580473187998277652),(1121,563017030140674077),(1123,11843372695856515293204),(1124,4612068853535994019869),(1125,572017632325533727),(1127,4686017987455769378847),(1129,4464580473187998097437),(1131,31133566403654604560826376),(1135,16711721092),(1136,114861087508177387602190381),(1144,61147003104702867452716371966354128924),(1151,1044962120432017577),(1159,63477898215840277688793395428265082942),(1164,828746454143139873),(1165,77077323039681759478710324),(1173,76775091548741057620852889),(1179,108203399286036679835312166),(1181,563012082002665504),(1183,4464643547772507095072),(1185,83572547723273),(1186,1148557009375469775),(1187,1153061707843379407),(1189,991319),(1190,945894393560867997995703713830),(1191,255046176679795867854066466838),(1193,9445881505702544326814),(1195,1116972980930379896),(1197,8855473082259450224692),(1199,1144039658134085701),(1206,119989097627488584571437060),(1216,6491138631658490816576476275875877),(1225,631425591512805177070152302751),(1233,1148557008301383839),(1240,1148557008301703358),(1246,50176177573767325092659228),(1252,1711436585125773371),(1254,11363649242107258052628),(1256,101167352012950),(1258,67704494910301063121977368),(1265,1441184869798633501),(1266,991329),(1267,6936804533563372576901),(1268,14093884498194169839678),(1269,14093884498192558907423),(1270,262474118076966323544475885574),(1271,11363577188362718978073),(1272,11363577188362450542617),(1273,140202162643142),(1274,3383607),(1275,3416445),(1276,14093884498193834369086),(1277,544759509646406076895413289100),(1278,1860056471401062422),(1279,11437512784544503603222),(1280,1148518521434792086),(1281,122060220391577),(1282,3383679),(1283,3137917),(1284,4686035995259021262879),(1285,56826191963905616159858828),(1286,689133764974657566),(1287,10330559503190271901704),(1288,13614260143428863828028),(1289,309521886228302930912586989648),(1290,11363464594523139842073),(1291,16711122996),(1292,12147720312),(1293,8301863582922177691784),(1294,108203214782563847118823494),(1295,210564597858408),(1296,3121473),(1297,53199193175658590463164552),(1298,833250051756556328),(1299,3121461),(1300,2548021),(1301,1148519072331456662),(1302,3137895),(1303,169878707732528),(1304,1391646373744869408),(1305,292172589650934338006909370388),(1306,123709487833238),(1307,1720444884831944759),(1308,3137857),(1309,139650191056927),(1310,2629943),(1311,1445688469291827220),(1312,18740564052032768300023828),(1313,6825997952935096811548),(1314,1396185707164614694),(1315,36572293687334791498874900),(1316,314473646385435442613838397520),(1317,3023207),(1318,262470492037476332793191841836),(1319,16979525684),(1320,824251650809798740),(1321,16710697012),(1322,631407152995754114171500994708),(1323,101167351906367),(1324,36574359983907864647565329),(1325,1396163716931960851),(1326,140202162249881),(1327,689132662241525788),(1328,3416373),(1329,833250050884157480),(1330,9445872508950931939516),(1331,1441220604396478496),(1332,8855464059666629992472),(1333,1148522920622260386),(1334,210560637861920),(1335,2213848007116409045024),(1336,8597151113435887763609),(1337,725163659088871452),(1338,1044936279962443912),(1339,3449209),(1340,3088705),(1341,1144039658134380649),(1342,1026907584580100126),(1343,1013428126947205270),(1344,3383655),(1345,6789217058628868120709),(1346,107900983300638041969311782),(1347,9445872500154973159629),(1348,9445872508951267623117),(1349,9445881507353287975065),(1350,8264974595073636040744),(1351,1153045214363123867),(1352,16913186940),(1353,70126220762169645747732615),(1354,38388006967746290587664416),(1355,8302025743298712887456),(1356,703187724824897537175839735820),(1357,101166009729078),(1358,37783285542285676277661727),(1359,37783433354932895502188564),(1360,846777897163235461),(1361,1391681012522254396),(1362,37783433282875301464145940),(1363,14020097521897922011165),(1364,794649),(1365,14362091606),(1366,16912449633),(1367,257509664014224383754369138696),(1368,314474553411886585107184074812),(1369,38388006873147058443141158),(1370,9445881507353287975057),(1371,4686035998005652791334),(1372,1121498015665127448),(1373,12214607926),(1374,10201341976),(1375,4685743240939793858592),(1376,9408654713241897189406),(1377,11275083816),(1378,4686035995257343541280),(1379,1441221703773716511),(1380,6789163015433608175749),(1381,14905446623357811671084),(1382,794711),(1383,37783433282875301464260644),(1384,833265998702510121),(1385,86871619936289),(1386,13540387581146570522690),(1387,2271904730338006202848682145497134),(1388,945856316234855744563084771390),(1389,38387896201690914952200230),(1390,7932928713543084351635),(1391,139650191532151),(1392,131956697145449),(1393,1724948484660625468),(1394,1387141674270367780),(1395,7708197100478707265419444872511524),(1396,1148544913472209071),(1397,11437512784544503603238),(1398,1396185707164639270),(1399,89464348029142593159110694),(1400,10920981453922841731110),(1401,1711437685778645084),(1402,4686022485557503238182),(1403,107598124629397786098835497),(1404,14899929223),(1405,11363757346091440709657),(1406,8855464076159572877366),(1407,1040432130579177622),(1408,1148557009912447198),(1409,2287666510258040471572),(1410,633901471333153050184327495884),(1411,833265998501306502),(1412,4612235516959716245536),(1413,4612235516959112167456),(1414,1711436586065731629),(1415,4686036006802551136309),(1416,309517654471344368206515503124),(1417,4503148070659668846165739286274198),(1418,1080989263283986504),(1419,1026919676791791668),(1420,1026920776303419446),(1421,14020088513049064480837),(1422,1040423327975784488),(1423,7708197100478707265419444872773700),(1424,131956697014313),(1425,4612172457768705720352),(1426,824258248752439446),(1427,1391682107537244198),(1428,79172421296209),(1429,66497856775238581711151237),(1430,1121500773102297238),(1431,1720444882952634419),(1432,3481897),(1433,1396163716931960863),(1434,4686035995257209282592),(1435,1711436586065690677),(1436,1148548761762848927),(1437,1157562006184059030),(1438,14429634655),(1439,14429184023),(1440,117661570228358),(1441,62870636653085369849487502),(1442,1711436584052031539),(1443,1878069769794920477),(1444,72845455256526777146785932),(1445,716158662482231443),(1446,15790975927630359339028),(1447,13208332683068834390054),(1448,14020088513050473963580),(1449,1153058409375146137),(1450,77380144799411770892746909),(1451,828746454143238177),(1452,11437512780696078565407),(1453,2287666510258040504352),(1454,89464347903039054343880729),(1455,14020088513050473963612),(1456,14093884498194169839647),(1457,1135011022027194523),(1458,1441184868859117585),(1459,314474553079800153585719427120),(1460,14093884498192760496183),(1461,1400652473018236948),(1462,1445689568937689110),(1463,2287643989510319243286),(1464,123151745458201),(1465,15033630816),(1466,139646433042457),(1467,17046683673),(1468,136904230862944),(1469,89464679944432381115809817),(1470,267426484283635801780595769380),(1471,208915598770235),(1472,123159664394325),(1473,1657391190910001193),(1474,1040432681274491015),(1475,314470926191642825358326612016),(1476,9445818456959444705440),(1477,13577312602188096593959),(1478,66497856833787026402869393),(1479,3121509),(1480,1607853794636169276),(1481,314474553079768617940953825316),(1482,127008694264015),(1483,123709756727494),(1484,35665599345142918206062614),(1485,1153061707440439455),(1486,109413756493959),(1487,14093884496544566927422),(1488,4259615217133407037068699517697311712884391967),(1489,2393604140929220610521119093817382),(1490,8486470648993630453913),(1491,828754151395762311),(1492,125352446664809),(1493,34156213174254881670037540),(1494,1044962120432017543),(1495,9445746393866908729503),(1496,968375087236669593),(1497,9445818456958974943392),(1498,9445746390018416705693),(1499,9445818456958303469725),(1500,9445746396066401747101),(1501,1153045214430232657),(1502,1441205210763886623),(1503,963869282008637492),(1504,9372081014208897974367),(1505,309521885896220996390659399721),(1506,828750302635278469),(1507,1121528813870391480),(1508,1040435979876753583),(1509,126451958226985),(1510,1080990362929848404),(1511,127558852092039),(1512,309521886228293921513503588400),(1513,4685743240939995267094),(1514,8855256897381701705751),(1515,4503148070054836992469201363058833),(1516,5192928280799654395763060313964678),(1517,1153045214563803169),(1518,131403989049519),(1519,824258249356419222),(1520,1873531533873512480),(1521,108203214782563847118823462),(1522,140202833797270),(1523,828762946816958503),(1524,111225861386506744800010288),(1525,140202632265839),(1526,131951059410985),(1527,119860593524820),(1528,38388006850629059836379167),(1529,67102172214685994126139542),(1530,1026920778719633462),(1531,9408668240540165488790),(1532,72846082459336082153635976),(1533,14093884496545103724606),(1534,1711437685778513980),(1535,9298239956233342033961),(1536,16643711001),(1537,1080947483116970008),(1538,1153045214429700129),(1539,309519165702405850142901272593),(1540,14093884498194169970750),(1541,85770296164413),(1542,138548934672445),(1543,140754602934335),(1544,93701196901639459355156502),(1545,4686035992507624718367),(1546,131949516365865),(1547,1148519072331456665),(1548,1135032458745126981),(1549,14093884498192089202719),(1550,125352446599252),(1551,1080989263015518292),(1552,98966516506685),(1553,9445818456959444811983),(1554,13577312604388730724423),(1555,100066161918015),(1556,1135032458745421929),(1557,3210003715043230998548),(1558,6752319063033396625460),(1559,1387137825308483604),(1560,1148550411634270377),(1561,815235655193903188),(1562,11437535333329435811878),(1563,6493974569610130817105),(1564,4624934140076169162931527503552660),(1565,126036604683378749644513372),(1566,104465954168995),(1567,122060220457095),(1568,140754602025055),(1569,1441214007192395808),(1570,1657386792460812336),(1571,122060220211335),(1572,968361341395042451),(1573,968373436358566035),(1574,1396163717401862163),(1575,13909313432329279275016),(1576,1117018059497611305),(1577,1153061706769350815),(1578,122060220588191),(1579,127558852731015),(1580,14899929111),(1581,8265145769249180598430),(1582,1144034165945630846),(1583,123709487833235),(1584,6383334645262242160775),(1585,14093884494344268242975),(1586,140204444623079),(1587,93696437024583479422345241),(1588,13135216812939207835715),(1589,208924121587772),(1590,14020097521898996146236),(1591,114857251049293462823927868),(1592,1032479775865302696979031826468),(1593,968387732626989206),(1594,208915598639163),(1595,14093884496544902029359),(1596,118210789040287),(1597,1148557009375576286),(1598,14093884491595489198127),(1599,1603340298196131876),(1600,113945944440104512735600681),(1601,119688268305299409180672066),(1602,4464643552723396763715),(1603,13134568226422474448964),(1604,13134550210374026240036),(1605,1720444884563615838),(1606,124826203092707527279206455),(1607,1441221708136013856),(1608,940942028867007175288410374204),(1609,77077212287150924137488534),(1610,421967749342159458715783104809592705564676),(1611,12147720276),(1612,968378385771577503),(1613,118207567093831),(1614,707149264137011284),(1615,2271899778577775274351287710793772),(1616,277332120402588641210264829996),(1617,981902380337037398),(1618,31434358922440823179313160),(1619,572010483016966175),(1620,9150553435095270621214),(1621,34714098371530974360876913147404806476809793323014),(1622,1121524411662123080),(1623,15237582629114894598206),(1624,309519165813126866775161995317),(1625,7261652348470038079608838326902822),(1626,122060219670551),(1627,1153061708514517214),(1628,2941239),(1629,1337603178216423456),(1630,14093884496544365264951),(1631,1441221703773708313),(1632,6789163015433339699345),(1633,92365486620697),(1634,1148536114828992671),(1635,9297978721614351212598),(1636,127008022642823),(1637,15385071003414905503812),(1638,108202698242201285109932073),(1639,72845455265533976401526924),(1640,1080983771162443888),(1641,11843341154166113714198),(1642,16643981409),(1643,209460992016416),(1644,8560329690579020873862),(1645,257522660298858163390787092488),(1646,9445881515601102094542),(1647,1396198901773951014),(1648,14093884498194169970782),(1649,9150292209824074612856),(1650,66498484090639526938181777),(1651,72845455265533977341075596),(1652,117654254436377),(1653,139104864895076),(1654,124826092412243085021896757),(1655,11437512780695877181465),(1656,12027664488512367419431),(1657,1396172513025081391),(1658,93696104915636158038458375),(1659,108203214755541699263078479),(1660,7674638256168252850309),(1661,1148554810150944999),(1662,131407076188294),(1663,131407277514886),(1664,14966907031),(1665,981886983952621719),(1666,314474553079800153585719410768),(1667,9445881507354093281437),(1668,9482765964655509372982),(1669,1720497661725851703),(1670,940942028867029693286547226677),(1671,32644797613767974375989252),(1672,15827720793143261036564),(1673,9445881511752274337926),(1674,126457663250569),(1675,1035951623782973577),(1676,123709487833241),(1677,86871083065377),(1678,1396185707164639254),(1679,6198808617041080418325),(1680,2031713),(1681,122060220588185),(1682,6789122479188067098757),(1683,6789122481387425898629),(1684,118210789040281),(1685,1148554810352271544),(1686,6789163015433339715729),(1687,828749752879423623),(1688,14093884491596093440062),(1689,6936804533562298777733),(1690,828750302635262087),(1691,6198813158030546354216),(1692,1121527164670107745),(1693,1121496924274548889),(1694,55616491367525793297211525),(1695,14093884498192559169598),(1696,8486358059002946240680),(1697,1121527164602982497),(1698,13245334269154263154750),(1699,13134590746619634556964),(1700,1616862088905768998),(1701,981897982155882520),(1702,1139534415481462938),(1703,1080990362527146057),(1704,314473646016437487651898409001),(1705,9445881514498435940514),(1706,563012082606710825),(1707,13577312605488242302993),(1708,262463237744553761983627837444),(1709,999917328065290393),(1710,15385147558008279416877),(1711,16711123041),(1712,1387141674270367764),(1713,1441182120549810207),(1714,8892344075504718553248),(1715,4686035991409052614685),(1716,4462669916623847844076646281920645),(1717,1387137825643929620),(1718,138551150149807),(1719,67103094659984316997820566),(1720,1387155418031472669),(1721,1148544912465641638),(1722,6789163013784072274065),(1723,66497856775238581711192197),(1724,1040449723704877209),(1725,1950128461331210262),(1726,9445746397715132317841),(1727,2924853),(1728,968373436022988947),(1729,14430101654),(1730,9445881507354093740240),(1731,9445746389465640984721),(1732,302093036513242585241462652948),(1733,140203236450511),(1734,1040435979876753577),(1735,127008492937423),(1736,35665599345142918205931542),(1737,1441185968370745361),(1738,108207678930658481849253958),(1739,14020088513050473963573),(1740,1013428127551135879),(1741,1720444885033271351),(1742,968375087236694169),(1743,25691961333321128002977817),(1744,55617081717386495296479377),(1745,37783396506504934216425501),(1746,107598235323386772274618404),(1747,1441221703773904944),(1748,1148541614803345562),(1749,1153061706366836926),(1750,15435874401),(1751,828762948092764295),(1752,111225344864159682557190192),(1753,1441185969645805597),(1754,72846082459332233862955144),(1755,8412679160296561352741),(1756,4686022490505305563183),(1757,15301640289),(1758,9187518997881305768087),(1759,1008926177124515936),(1760,1400666216913584157),(1761,1693419988264558633),(1762,122060220588179),(1763,11363649242107862130708),(1764,8560118009301034123397),(1765,92364681314329),(1766,11274616857),(1767,16643596313),(1768,139653412757623),(1769,85765463941141),(1770,8191322730618124664967),(1771,1044962121572753543),(1772,520012275326686678888326205888518318178364),(1773,35665525535645875176710166),(1774,1753209),(1775,54709649410832983379918876),(1776,89464348029142593159110664),(1777,828750302635253896),(1778,11437445230550093045801),(1779,1819512527802261548),(1780,309519165997544756919495245870),(1781,981897982156128310),(1782,314467903544966805623409025044),(1783,1135026966690889852),(1784,2150170654704944627616125928456236),(1785,68010231742057156204273716),(1786,981897982156111924),(1787,7896134314484615553175),(1788,981897982156013608),(1789,13134568225872583925796),(1790,594274089346039146732810502280),(1791,7932928714642595979400),(1792,492749102924242514252317917318),(1793,59243416400319521383055493),(1794,1441221702968401945),(1795,114859316620739711664037924),(1796,435612606965043339685143058709363996901382),(1797,999917328065093785),(1798,1819512527668027438),(1799,756690507694317608),(1800,309517049676330112222436499502),(1801,702640708921819161),(1802,8855247886883912065045),(1803,8412399899736201928725),(1804,107598198429891477224464425),(1805,1153061707239112815),(1806,684626310412361752),(1807,6752323575429251383431),(1808,9408979012007554154656),(1809,8264848494286016135264),(1810,1153061707239252167),(1811,981897982155915292),(1812,6678405983748827086872),(1813,1387164214124494893),(1814,1013398437112283152),(1815,10847144917140509089798),(1816,55616823422433217687486599),(1817,115457101795695841719599151),(1818,11363685274753373192237),(1819,115464222261428491102158895),(1820,13577375657532561621039),(1821,8301863596116719902868),(1822,9150409306713055330424),(1823,9372026980913873535142),(1824,5172482445883365803653988177166472),(1825,12147417173),(1826,5839167540),(1827,9150598491985956544632),(1828,9150598490336890331256),(1829,815238954265788563),(1830,9445818456959310102673),(1831,9335137992517052792977),(1832,9150598493085333971064),(1833,8486258962214796730392),(1834,136347495620693),(1835,16643711061),(1836,1121528813937500344),(1837,1121528813467402409),(1838,1148554809680715945),(1839,9297920205609078169724),(1840,55617266207344130883035289),(1841,3023169),(1842,127558852329583),(1843,7748791630851748451635522859499567),(1844,21103786620224270886010820349346758660),(1845,83568722878488),(1846,10201260117),(1847,1013431426018943123),(1848,202864056467488),(1849,98961885667380),(1850,13577312604388730724400),(1851,77380661411839072690700390),(1852,8302030241948725649460),(1853,9335065932723052249140),(1854,940927521757234839684985036850),(1855,108203546837467422882717769),(1856,74959267587872811111186552),(1857,71946493676245762537683182017566621702),(1858,2576168112700718207387145928687654),(1859,7342632904284024488068),(1860,4612172453919945277469),(1861,2535563671855448907461402672087084),(1862,38388006895682650913603639),(1863,1387155418165714973),(1864,1121528813467279513),(1865,1441205211099430929),(1866,824242854582845512),(1867,1148554806459359385),(1868,1044936280432255139),(1869,38387564007171352424529937),(1870,9335169517714511872120),(1871,14093884491596093440031),(1872,1121523313090568342),(1873,168798831488399070400004514319924462108700),(1874,9371648620261259255829),(1875,6789108968389184987272),(1876,9150666049822886010953),(1877,1044962120431755399),(1878,8855193845888011018268),(1879,2393581855892634949342602126073897),(1880,119860593524808),(1881,314472437090649410864499040297),(1882,38386863039906499495460884),(1883,1008892084880678937),(1884,9187302795410767290504),(1885,262463237855265752722788368388),(1886,257522056057340816755981156393),(1887,77380661308222735485689908),(1888,9445746396615687774361),(1889,9445746396612265189471),(1890,11363464594523139973161),(1891,1860056471401119795),(1892,38386863039906499495591956),(1893,4685743240939995267092),(1894,14093884498194371297374),(1895,1080990361453142057),(1896,1121498023382663192),(1897,16710926408),(1898,11400551742402673942569),(1899,8621046651157975999391358970568708),(1900,93998336375069806460190758),(1901,89464680079540369936924708),(1902,614073875976916142143262736504),(1903,16979255381),(1904,85772108308513),(1905,5903647236803349586053),(1906,810733700538499093),(1907,9445746396616425996447),(1908,126459139006569),(1909,8301845569623179829383),(1910,1396198906136027189),(1911,1080990362527146056),(1912,8412526037910505988148),(1913,67103020796430335752716433),(1914,68009715161141307633746065),(1915,83571004596248),(1916,16979787863),(1917,574474000446768720772995268740),(1918,38386863030895450540728340),(1919,1387141674538803220),(1920,8302016732800721494100),(1921,4685981931720245878804),(1922,89466672332417674561003545),(1923,11437512780696078508057),(1924,25388475337673277540712452),(1925,13577744952702006001705),(1926,92368641335345),(1927,1040432130579177619),(1928,62870046294216368882516103),(1929,594279229125681128751108456592),(1930,72846082648514208632062006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11941bb842917dd 0x91a1bbc33d068e 0xb741234a2f945e 0x1ce400f8dc697df) (w 0x343c6fd87a90e3a 0x84c16e857703e2 0x343e39c8246803f 0x25926fdcc651189)) (q (w 0x35fc1784f178926 0x3c6e27b8cb69e33 0x152a78ec213169d 0x152e2c781f3076a) (w 0x3bba77bc4971ded 0xb0c5f04d4f9a9e 0x3bbe24a896897c3 0x3b3c4b7857d12d1))) (q (q (w 0x343e68787b29d9f 0xa5a78fc2d504b5 0x3c5a14bc71d0426 0xaec1ce4f21891e) (w 0x1dc603387709e47 0x9da791c36b1e45 0xf411d42cf859e 0x98e14f8262807b)) (q (w 0xa7e2f083c91439 0x18421e4cb83138d 0x1c43cb45e197d6 0x2b06560890097d7) (w 0x7940f38da10fc9 0x368600b800d0026 0x1c7a07dc0fb12d9 0x16444ba496d86be)))) (q (q (q (w 0x24b42c8891c9e4b 0x3ca62c588689e4f 0x25d2792cf2513b5 0x2402795c9c50afe) (w 0x14144154f2d9e3a 0x7642994f2f8d4e 0x3cce08e83129e63 0x27f26d9c3471b65)) (q (w 0x259a277c4ef01fe 0xae46d34f358926 0x26742c589649e6f 0x3cee1b583969e73) (w 0xc32799c22b1e65 0x3c2279ec225062a 0x6544d34f3f817e 0xd1c0de8b5a832b))) (q (q (w 0x1234248883a9e83 0x6f40e188049e87 0x3d1e24689669e8b 0xb5a7a4c7311119) (w 0x163c75e839707ce 0xcfc17442d783e2 0x1c4c38781f70e3e 0xbf40808e2b043a)) (q (w 0x1d1439c8aeb189a 0x288c129410185ba 0x2141008e61059a 0xc8403b81d3001a) (w 0xb361a48b08843b 0x13f433783050d49 0x273c6aa89ae87cf 0x31943218645138e))))) (q (q (q (q (w 0x3136255896a9447 0x3af64b584a51341 0x3134423811517ca 0x288c323890c9e97) (w 0x264408a8aff11de 0x12844bf4a239376 0x288c7a6c84712d6 0x26444948f4b1396)) (q (w 0xf8c1854a2393a6 0x25ac24c897e9e97 0x3d46252896a9e9f 0x7543ab8db310d9) (w 0x3d563ba89289ea7 0x1a9a3eec7dd0cc9 0x11ec57c830519fa 0x272c35984fd17ca))) (q (q (w 0x344a67ec551189a 0x1acc337847b15f2 0x31344e54f5789fa 0x3d544238cfd1eae) (w 0x24a44c88f4f1342 0x2432511ca2313a6 0x16ec59b4c4d966e 0x21743b34cfd8b6a)) (q (w 0x15642bf896a9e9f 0x1a4a2dcc5b90b6e 0xc2c23f835d09c2 0xc7c08a830e9eab) (w 0x27dc3238c4c9eb3 0x16ec2da86930ff6 0x273c7ac835d0b6e 0x313608a8b3d0c86)))) (q (q (q (w 0x4545e28f4f0299 0x19942cb896a9e9f 0x138464587fd14ee 0x298c645c64f08fe) (w 0x24a462689cb022a 0x272c08a8c8a94c7 0x34cc3b34c8b989a 0x1d9e19a83391b02)) (q (w 0x1d9c7a8892b1341 0x1ebc2dc89bb0456 0xd74105868f0ffa 0x16ec5ef830f0622) (w 0x193c08a868b0b6e 0x20022dccc4d1396 0x3d3c449835d1ea6 0x3c3c68c830b1eaa))) (q (q (w 0x1d9e08a85b7044a 0xdb46d98a390d1d 0x73c0ea889310da 0x532495c5b70b76) (w 0x24ac08a8d179a2e 0x31344e5864f0ece 0x243464588ef1d7a 0x298c62689cb0b72)) (q (w 0x17d42b245b99252 0x288c2dc8f4c8ecf 0xdb416645b99322 0xec428a42cd8366) (w 0x1396272851e9253 0x1a52314c20d0c51 0x12fc784492b8bba 0x1c6c36587771906)))))) (q (q (q (q (q (w 0x26a435e89d8897f 0x1a3c3058b369447 0x1cbc39c8a050fea 0x19c416e82eb1d96) (w 0x35bc2994a638cb6 0x16546d845038a06 0x25e45538986989b 0x260c7488643154f)) (q (w 0x1d3c3f4839b0592 0x25e2645c3470376 0x190c4c34d3394a2 0x1bc45b879a9adf) (w 0x143c1ec4ebd80ea 0x34ca287c47f0902 0x286e086831d1436 0x1a0c69f851b12f1))) (q (q (w 0x260c4fb87ff1d22 0xd243f687ad0f62 0x25ec4c38b4f0ce2 0x191c32289030c86) (w 0xc444c4835d0416 0x25844bb8a2b0e62 0x2bfc4be8a1b1d7a 0x260a28dc31d021a)) (q (w 0x306c4c486b11166 0x2a043d887c10ffe 0x190c4bd8987169e 0x92c1ae866f0c8a) (w 0xc4418789770416 0x3c3c08388b712fa 0x1bc3cd8961102e 0x222418e807500ee)))) (q (q (q (w 0x16a469547ed8a36 0x2d3c52588b29437 0x3d5c0ec8977102e 0x19144bd8a5112f2) (w 0x82c4b0897d063a 0x261c3f6814d0622 0xc7450d89830c86 0x281c6374a4b95fe)) (q (w 0x94a528c67d0dba 0x239415c8077064e 0xf940f4869d0c2a 0x2d3c6438d470416) (w 0x1fbc3d187e91502 0x22cc40b85870b86 0x125441e87f10f8e 0x170c2c48610969f))) (q (q (w 0xdcc10b8e849837 0x16411642178cb6 0x1a12116c5670aca 0x36c26482eb144e) (w 0x196c633437386a2 0x319e3578cdc8d0b 0x31419b817f02cd 0x373c4b843378332)) (q (w 0x73c699c84d1a57 0x20fa742c4cf0a6a 0x20f2787c9630942 0x190c7424f4d892a) (w 0x3d3e6e7883c9d0b 0x73c742866312c2 0x20fa7a8c4cf0a6a 0x12e40cc847f0946))))) (q (q (q (q (w 0x73c742819d1ea2 0x24020ccc4cf0a6a 0x309c58e8ee5148e 0xdc11a81e9093e) (w 0x185c1fd822d0ace 0x9bc32580930c3a 0x4ec0b3868904e6 0x31419b8115026e)) (q (w 0x1dac23f8af901e6 0xef40ea81991a9a 0x14d40ec84590c92 0xfcc26783f70a62) (w 0x79c13b40939bba 0x4941ec85670bee 0x185c23f847b15f2 0x5fc34485d50c3a))) (q (q (w 0x14d41fb8d4d02c6 0x133c0b081990a62 0x4ee24f883a826f 0x24e04981618946) (w 0x19242eb845703b5 0xcdc0b3868904d2 0x14d41f9847f018a 0x35340cc84cf0a62)) (q (w 0x75c09b845882cf 0x14d41f983f702ce 0x265a09bc4cf0a62 0x3b7c09b81678c86) (w 0x28a44f8417f8126 0xb746e08d1c833b 0x21cc4ef8337925e 0x45409e8bc7149e)))) (q (q (q (w 0x1dac65b847f01e6 0x7540ec845902ce 0xfdc76f809302fe 0x133c298853507e6) (w 0x59e1a388ce8127 0x262437986fd183a 0x32dc44488630c92 0x7540ec876b08b2)) (q (w 0x14c41f983f7026e 0x6642678535035a 0x24c3798ddd0126 0x6fc0d988068127) (w 0x5fe10f8996826f 0x34aa0ccc7a1190d 0xec464345d78946 0x1df406d8dec8bef))) (q (q (w 0x1f7c00d87d30ebe 0x424089877b0fa2 0x109c00a83d88c2f 0x1bf627d8d7c8c3b) (w 0x15923afc4f50125 0x1c32514c5fd079e 0x13b2523c5c70b86 0x2ea527c34b0682)) (q (w 0x379c5cc4b1d85a6 0x311662289c69733 0x15924d8c4fd1361 0x4145f5459b8b36) (w 0x52469a8887102a 0xd3c7624beb829e 0xfe01f855a990f 0x2a263af8a891d61))))))) (q (q (q (q (q (q (w 0x1ef26bec3ad08f5 0x379e2ee85f30d1e 0x1a3a0f1c1d103c5 0xd9c0f882e90fee) (w 0x1f443bd865b05ba 0x12843ea831f064e 0x19c43ef87970692 0x191c3be879b0bba)) (q (w 0x2f1c32285670f3a 0xfe26f6c59f0c86 0xa321fcc3670ce2 0x10ec4fb85310976) (w 0x303c1cb86e10ea2 0xfe43de84fd0d66 0x1ee42e84e858b86 0x12344b045d18e52))) (q (q (w 0x1d3a762c9790f73 0x2f1c5534caf995e 0x1fd457889830c86 0x273439a87391662) (w 0x191c4818e971312 0x1e4447283110416 0x2a9e18f864512f6 0x260a7a8c347194d)) (q (w 0x31944c38f539aaa 0x25ec32389030c86 0xd443994f598c8a 0x190c5e389871306) (w 0x3d644c48f5112f2 0x19144bd8aa71112 0x8ac4728c9d10c6 0x240c18f83110f22)))) (q (q (q (w 0x31ba553c0c90c8e 0x19f41a882ef144e 0x246602d89189eb3 0x25ea7adcd55130d) (w 0x190c7ad4f5d8c8a 0x19144bd86471206 0x23942cf89831ebf 0x1e8c2a44f618b46)) (q (w 0x2d447ac87ef0c7a 0x25ec33885c306a2 0x3d8e7a889789eb3 0x25ec0f885891eb1) (w 0x260c5e38f629eb3 0x3d4a7acc6451eb2 0x261c7ac898918ca 0x3d843c4864311ca))) (q (q (w 0x1914431803512f6 0x4e44448c9d0f36 0x2a9c0868111020e 0x191c481831f0192) (w 0x1a6c6c688e48273 0x19bc4c38cfb1aaa 0x19147b0864312f6 0x31944c186471206)) (q (w 0x25ea3c4c31f1312 0x35ba553c6451aaa 0x191c4818ca70692 0x363608688890f12) (w 0x2a9e3238aa71205 0x35bc6c68ea111ca 0x23946bc89769b1b 0x25ec1a48d5514a2))))) (q (q (q (q (w 0x38ec4c386451112 0xc7c6c689790c86 0x1e2409c86471206 0x71c46188629b1b) (w 0x434398814906ba 0x4e41a48ca71112 0x261c33886471206 0x2f1c4bc87890c86)) (q (w 0x4e618f8d8d1306 0x22243c4c349194d 0x9041ae8cba9b1b 0x19144bd81f117b2) (w 0xb0c5f889890d62 0x25842c18817036a 0x53c472805b00e2 0x4e44be88b51592))) (q (q (w 0x434444811512ee 0x218c64e81070f36 0x190c4c383490222 0x3d4e3238903063e) (w 0x218c7a981d51d89 0x9027a9c11512ee 0x32ee16180671976 0x76403880871639)) (q (w 0x25e465d881708ae 0x2f641ae8a6b091a 0x23942b7896103e2 0x25dc45a8a1b0cde) (w 0x41c088879b022a 0x6c43238903068e 0x1ac408688891ea6 0x21e18f864512f6)))) (q (q (q (w 0x1b7440087571b65 0x26241b68643130e 0x191c4818f53010e 0x434444811512ee) (w 0x1e347758ba6810f 0xc3c18882ab0462 0x3b143c6c31f1d22 0x2c763238139010e)) (q (w 0x25dc09c831f1749 0x36344c44b1d963a 0x25e458e8a1b0a36 0xc7c0438d6f0f1a) (w 0x21e09c86471206 0x329c525ca4b1311 0x35bc32389030692 0x1a3c5028c8a963b))) (q (q (w 0x195c3388bcd06da 0x4e44be86471206 0x218c40b8a4b010e 0x190c0ea81d9130e) (w 0x1fb40a68b1d12f2 0x19cc6f447ed863e 0x3d7c4724a4b8cea 0x1fb604389830fda)) (q (w 0x260a58ec349072d 0x146c4728087154e 0x146e6b787ed1112 0x146c08a87b912ed) (w 0x11dc62086e28fdb 0xf1432e878b1502 0x7d41e5860e88ef 0xebc686854907ca)))))) (q (q (q (q (q (w 0x19cc23b879f0f82 0x2d444e486b30c6e 0x14f42e18b4f1312 0xd2449c897b14a2) (w 0xb142de43e58af6 0x258432283e48dc7 0x1fb44bc8643130e 0x45408689771112)) (q (w 0x21c4c1851b01e6 0x191c481813912fa 0x4e60df8b64810f 0x25e21f2c0871e99) (w 0x13441ff451b9dbe 0x1e2e2d48e9887ff 0x1fb63be8d0f00fd 0x954119807705b5))) (q (q (w 0x79c0f2801304ce 0x1d5c74941e584da 0x355c74287cb117a 0x4c00680170592) (w 0x532119c5870692 0xe7c1b281ad141a 0x18443e58757072e 0x1f946d080770572)) (q (w 0x11c42c385c30466 0x4c0068bb10fa2 0x2302119c349002e 0x8ce11982678c8a) (w 0x1dec4e4cd5504cd 0x5c009800d0466 0x1dea119c64311aa 0x286c3228dfb0fda)))) (q (q (q (w 0x1f4416e82330f92 0x5c009800d1762 0x8ce32188d50692 0x91c45a8d7f1b49) (w 0x1df429e857703e2 0x286c3228dfb0ef6 0x1fb6009800d002e 0x1b841b28a5d10f5)) (q (w 0x5c74288bd0886 0x15ec1a48013001a 0xb246d046e18b86 0x169c4604a1b8572) (w 0x286c2a886e103ca 0x1fb446689c91142 0x1f4416e88d50692 0x190c32387df1762))) (q (q (w 0x4c00680170f2e 0x23142d1856683cb 0x23344e488a103ca 0xd2411985dd0fda) (w 0x1f4446a87df05ba 0x79c5d886430c8e 0x5c009800d0f2e 0x8ce4e488cc83cb)) (q (w 0x8cc370c64311a9 0x1f7c193877b1bf6 0x3400981e5064a 0x91c13347ed802e) (w 0x22145ac873d14c2 0x190c46a834914ba 0xb743f682130cbe 0xc7c3bd87df0fa2))))) (q (q (q (q (w 0x5c0f28327064a 0x22d20f2c013001a 0x19143bd877d1d66 0x22ac11787c91d22) (w 0x4c32387df0cb6 0x38fa133c017001a 0x1f4413388c51bda 0xe346538405117a)) (q (w 0x9cc13681e7110a 0x1f7c1a481e511b2 0x4c00680170c8e 0x2fc013871284e7) (w 0x8dc14a838d8086 0xe5c68e8ae505d6 0x20043ab87450e72 0xd9c16e8ab71bce))) (q (q (w 0x4c00680170cb6 0x23141a486711156 0x1f4418f8a9a846f 0x1016009800d002e) (w 0x1b1c6f682371179 0x5c462856b0ace 0x9b40f38013001a 0xae42f4423791b2)) (q (w 0xc9c53a878b1d7a 0x22f455b82131142 0x154411782670f92 0x9cc0878405046e) (w 0x5c45586470fbe 0x79446c8013001a 0xd9c76a8ae4846f 0x1f4408a840484cf)))) (q (q (q (w 0x9b6009800d002e 0x1dec133c1f104cd 0x1f242d285a90efa 0x4c0068017045e) (w 0x1dea139c3491156 0x23142cf85a30466 0x4c006801704e6 0x8cc32388a48467)) (q (w 0x9b40f288d9046e 0x32e478e41e58dc2 0x121c45a42339bca 0x5c00680130f2e) (w 0x20bc46881e51172 0x8de26b83fe83cb 0x19c43278a1f0d1d 0x9ce3ca84f284db))) (q (q (w 0x12021ffc4fd0429 0x101608a8d230dae 0x4c00680170f35 0x5c24f879689e7) (w 0x7942798013001a 0x33c06e800683cb 0x1cb416544f385ba 0x33c37842cb836a)) (q (w 0x1b8621383d88daf 0x232a378ce711b61 0x33c42ab472d8bbe 0x27dc146478b8ab2) (w 0x1cbc76b87348f2b 0x128445a47ed85ba 0x3400b882f8f2e 0x14d2450c1e50026)))))))) (q (q (q (q (q (q (q (w 0x284430848ab881a 0x170c2b885df0ce2 0x20be41781e4916b 0x1e5a460c4a10f2d) (w 0x5c00688c58956 0x23144ab400d8026 0xb240df839e8027 0x232e24b88b8918b)) (q (w 0x1e6a466c12117ad 0x43c53f48d99182 0x286e4508d7c9393 0x1f6433285911d61) (w 0x22c250fc65b13fa 0x1f4450f8a518c86 0xfd41fd80f3022a 0x120427088a107e2))) (q (q (w 0xfec46c8d4b1436 0x22841f883f5075a 0x29d627e8d7c91b3 0x236645088d90f7a) (w 0x29fe2bc85df04d9 0x1f7c50f86471161 0x366c40087451a3a 0x120407981150fa2)) (q (w 0x1ef444281b31a96 0x286c27084fd09fe 0xeb41fd88d90f3a 0x236645083f107ea) (w 0x283445083ad0901 0x36fc0e081b71a96 0xfc41fa83fb11b2 0x1a0a46cc4711142)))) (q (q (q (w 0x228453a4a1b897a 0x29d424c8dbe94eb 0x22841fd83f107ea 0xfec1f883f51d62) (w 0x364253ac79b1142 0x3c2254dc2dd0692 0x334c1ce4aa78982 0x1e5c5908f04969f)) (q (w 0x177438c859b0ada 0x2a5434a87530fa6 0xeb430382c5073a 0x168c77d459b9142) (w 0xf6e1ed8546952b 0x191c3be8d970fbd 0x3a7c3fd89f70c8a 0x166c3bd8a950fa6))) (q (q (w 0x1384321879d0ce2 0xeb4442836d08f6 0x29d43de88d91142 0x166e45083ad18f2) (w 0x36fa54ac4e11af9 0x494253847b09fe 0x166c75884810256 0xfc41fa83ad07f6)) (q (w 0x287a009c0131142 0x22841f883f507f6 0x389a092ca750f7a 0xd241a687df01d2) (w 0xc9c321814f0f3a 0x1f943bd807703b2 0xe641ce82c9058a 0xfd41fd89fd0e9e))))) (q (q (q (q (w 0x49445888a107e2 0x43c08a85170fa2 0x23641d6848101e6 0x4c6a58a750f7a) (w 0x22841fd83f507e2 0x4964508d7d09c2 0x4941b68a0d0901 0x29d43de80131a96)) (q (w 0xfc41fa83ad07f6 0xefa009c4711142 0x4962b58565055e 0x1e5a157c4fd08f5) (w 0xfd40098ca3090e 0x1e6c45083fb07e2 0x159411285b08a2f 0xc6c6d7459b8ada))) (q (q (w 0x283627d8af891b3 0x304a50fc4f515f1 0x17947664a75836a 0x3ac3e7441d883a) (w 0x44470f4ba581c6 0x41c08887ce9763 0x1c403587ce979b 0x31063598d069827)) (q (w 0x310a63cc9f70d0d 0x381a645c6871442 0x2d141234ca393ee 0x2d925a2ca6113ee) (w 0x29846514b658386 0xb0c0da839e9947 0x266c243897499a7 0x11342298c5c99e3)))) (q (q (q (w 0x2a4e0368a929a1b 0x2df23b3c3cf0ecd 0xc025bec2130a7a 0x10b405943018426) (w 0xb1476d442d8176 0x35fe1a48b5a9a1f 0x2d426c6c2c51639 0x1fc41748da18c72)) (q (w 0x351c3d487a50e72 0x10d423d4daf8b86 0x3aac66c44358aca 0x379e27a847e9b63) (w 0x37b606080c50305 0x199225ac4b502dd 0xd741864c4f989e 0x6145b1818a9bf7))) (q (q (w 0xd340dd839e96c7 0x387e21e8ea29c0f 0x389e22586bd0a61 0x1ce43f88da105dd) (w 0x170c6a387a90f4a 0x39c624c89749c7f 0x84c5424e859312 0x2a162bb853d06b2)) (q (w 0x91c54283b50fd9 0x33aa1dac65f05ba 0x3445814a858c86 0x1a3a675c2dd0372) (w 0x281425f8d9b084a 0x1d3c01380cd0086 0x35fc5818d910996 0xb7455f8b350732)))))) (q (q (q (q (q (w 0xd9c675865b0ce2 0x36c76444bf869a 0x364a265c8751072 0x30846454ceb836a) (w 0x3a4e182847e9b27 0x16f21f3c3e717c9 0x34645df4e9986ce 0x366a751c9011206)) (q (w 0x4ac55c8c2115c6 0x3aae739890495c7 0x11f263ccc790f85 0x10a4298813d084e) (w 0x19c1384eb189f6 0xfcc26b8d689d7b 0x10a45478df49ad3 0xac047814f0cd2))) (q (q (w 0x39c0ea818b030e 0x37d45ca8eaa951f 0x308454784d709a2 0x3b3650b8903067a) (w 0x281448286dd10fd 0x23ec3f48115021a 0xb1476683f90d02 0x19c432289090b86)) (q (w 0x161c4804ed5942e 0x6c456488589daf 0x23ec1b2839b035a 0x241468c811510fe) (w 0x7640a7439b9c8a 0xb2412e880d006a 0xe6a76dc0750572 0x170c34087f50eae)))) (q (q (q (w 0x2b221cdcedb0ce2 0x28941cd8c2103aa 0x24243318ed511b6 0xe6e4818a170c8a) (w 0xcf46108e79151d 0x306c3e58757072e 0x289455c82c51d7e 0x251c67d866f0bba)) (q (w 0x4ac1cd89170d66 0x285c32289090cc6 0x2a3e3b683ea8737 0x10ec67580670d2d) (w 0x153429c8ef1101a 0xf0423c8901162e 0x4f41b28cd90252 0x236c43f831f1572))) (q (q (w 0x3a4435e8ea3178e 0x1914095839b1222 0xe6e48180090016 0x13bc6cd8b3d1209) (w 0x12ec5714479940a 0x1c429d84e11c02 0x203422b81d90a9a 0x336423c874f19d6)) (q (w 0xc7c55c891706ca 0x2f1c63288db10fe 0x229474886bd1d46 0xe6c50b80090256) (w 0xb1476683f888f3 0x198c0958a251572 0x13be50b86451212 0x308448282c917e1))))) (q (q (q (q (w 0x75423f880d10fe 0x6b429481d9039e 0x285c277866f178a 0x11e623c89110736) (w 0xc7c277cb4119b1 0x251c5f2866f16a6 0xe6c23c89170d66 0x13f4755439b8012)) (q (w 0xb145d185dd0d42 0x242c2bb853d0b86 0x1d043d88f2c88f3 0x242c10989051666) (w 0x22961ec82ae8d2f 0x1a5a59ec2b50151 0x3a8c45d887f114a 0x84c32f84791222))) (q (q (w 0x19bc4818a251572 0x2424331812b0d66 0xe6c48580090c8a 0x10dc59e44798cfa) (w 0x15340388db50c56 0xae4161880d08ae 0x351403f44378012 0x4fc01b46978cae)) (q (w 0x104420984150a76 0x2c141448623040a 0x24040da8ebc827f 0x14ea102c457101a) (w 0x188c09f84130286 0x21fc21b8205160a 0x15dc193867d1d46 0x2ae41b386970bba)))) (q (q (q (w 0x19c43318a250256 0xe6c4858479122e 0x256c35e86451212 0x289455c83670d2e) (w 0x191448486630256 0x245c338839b1216 0x37ec1c7413f88f2 0x82c10982c511f6)) (q (w 0x24442b8826b17c6 0x1914484866f0d7a 0x7a45d541438cae 0x236c03a8edb04b2) (w 0x9ac5f1820b0286 0x24444ad85c30ae2 0x195c09f866f0d7a 0x19144848479122e))) (q (q (w 0x4fe50b839b1216 0x33aa0a1ccdb1215 0x2444102c8b31cc6 0x19c0da81430b3e) (w 0xd94480856f0586 0x39c6b48df28287 0x19ac09f42898016 0x53c01880ba8737)) (q (w 0x76403884570063 0x3a4446d82c3101a 0x1e8c2fb44118572 0x308434389030fde) (w 0x168c0ec890b1592 0xb1416488db101a 0x15bc20889110b86 0x19144848a17027e))))))) (q (q (q (q (q (q (w 0x308458b86e48823 0x242406480e71206 0x3a8c4a382888827 0x245c70386b310b2) (w 0x11143e581790eae 0x1d440685ad1166 0xe6c208814f00e2 0x170c20986071202)) (q (w 0x15bc50b84bb1212 0x22ca0bcc645027e 0x7544068c2118f2 0x24242e1817903b2) (w 0x240425d8a170c8a 0x104e23d890482f3 0x240c350848719fe 0x1af4480813f0012))) (q (q (w 0x11e61b68ac4886f 0x14946108437122e 0x12ec50b81ad03aa 0x5e44888ea310fe) (w 0x6d46108ac48dcb 0x1534225880d0512 0xdb425d8a170a72 0xa2635e8ea310fe)) (q (w 0xe5c4068d271841 0x1a44400875719d6 0xdb432b828909c2 0x3a4446d8a170ce2) (w 0x2f1c4858ea310fe 0x22965df89028513 0x245c21b894789fa 0x5e448886e50512)))) (q (q (q (w 0xe6c48084bb0822 0x27ac5038b5e82f3 0x364a1cdc6710513 0x75442c84c9035a) (w 0xcf450886148823 0x20340c582c7088a 0x39c2e180710056 0x23c22c42c78ce2)) (q (w 0x10a419e8b2b0316 0x19b416283f90a76 0x4ac163814f1572 0x4fc2b786451212) (w 0x181c4808179142e 0x246a047c0e703aa 0x341c29a84291ad2 0x39c04789170d66))) (q (q (w 0x23e0bc800b03aa 0x4fc2b78f0b0a65 0x1f1c2e1841102f2 0x24243388b5f0fe2) (w 0x285c48184c90c8a 0x23ea163c08f10b2 0x21fc0a48375022a 0x138427f8ae30d22)) (q (w 0x3242438905058e 0x151c318863b08de 0x1fbc50287830f46 0x15bc3388b5f0fd2) (w 0x104458b8901027e 0x132432289090b86 0x23c42c8a171206 0x14d427e8bbe811f))))) (q (q (q (q (w 0x104404789170d66 0x170c48081791206 0x23e50b86451212 0x241427e8d13055d) (w 0x2435989031c8a 0xf0420942c7827e 0x240413588a71cfe 0x242c50b86451212)) (q (w 0xb1c48b813f0b46 0xc2208c08f11b6 0x111415c880d03b2 0x13845248b670876) (w 0xb1c48b86710822 0x28942d180751216 0x198c2e1808f11b6 0x4fc2b786451212))) (q (q (w 0x240a018c901142e 0xd3423c408f9ce6 0x21640d682c78992 0x37d42288ec10a76) (w 0x23c48284fb09ea 0x21fc0bc8a171206 0xc448886bd1d46 0x29d46ad89048823)) (q (w 0x20340a182c311f6 0x1044713854d07b2 0x285c00486451212 0x236c09f859f02f2) (w 0x1af4751887f1d22 0x1a820a1c0311222 0x245c4a385310c32 0xc448886bd0286)))) (q (q (q (w 0xc609f81791202 0x13f409fc08f1209 0x185c68b4143922e 0x24420bcce910b3e) (w 0xc417b81790512 0x13fc43f85250d16 0x2b8c33789030ce2 0x13840a186451212)) (q (w 0x135c73d89150976 0x148c25984fb1bea 0x345a0bcc08f120a 0x5e447d81150ac2) (w 0x245426b8ae30cde 0x241427d8e7b1bea 0x148c2598525011e 0x23e0a184e10976))) (q (q (w 0xdb461081b11589 0x50c42c84ff10fe 0x13d4452413f827e 0x10a448084511bea) (w 0x75404786bd0a76 0x1fa45028d0a82f3 0x4fc0bc891116be 0x191448481430ce2)) (q (w 0x1f7c42e8eaa82f3 0x1e3c0a680e114be 0x23ec55c8c2d0513 0x4fc0b881d502f2) (w 0xa2209fc0310256 0x4ac55c817103aa 0x5e601888fb185a 0x5e442c84c91205)))))) (q (q (q (q (q (w 0xd2c7454179827e 0xe3c1fc85e50682 0x162432d8367058a 0x10462f28e8a8513) (w 0x1794307843d1201 0x2c3471c83411d16 0x1ffc4fb87c716a2 0x13fc43f89eb0ff6)) (q (w 0x243447e8e45120a 0x3b5c2e1867109c2 0x191448481791206 0x393209fc13f0286) (w 0xb0c53a417983b2 0x366c51c8cea8827 0x236c0a184e106ea 0x2034751887f1d22))) (q (q (w 0x4fc48886bd02f2 0x2f1c3c6408f811e 0x23ec55c8c2d0287 0x4ac09f8911011e) (w 0x1f7a047ca170062 0xc423f8af90212 0xc648088a5011e 0x32dc57c88bb07b1)) (q (w 0x229a047c66b08f6 0x3843c7413f84d6 0x196c61a8696886f 0x1fc3d987450426) (w 0x47c08c8d7c80ff 0x1ebc2e7411988fe 0x1b8429c411f8e8a 0x13ec506847b0967)))) (q (q (q (w 0xc425088328a9b 0x1e8c1ed8a1c8063 0x14f43f487ef1502 0x1586171862887b7) (w 0x1a3c400811f0ff9 0x994104411f8cb6 0x159c02c8b068413 0x6d440940598aca)) (q (w 0x173e3ee8af28acb 0x240221cc4391679 0x109c4f94617893e 0x19b61b38cbc8c33) (w 0x243a348c1d91a59 0x1a5e2ef8a81140a 0x1b8632787dd17f9 0x319a372c04519e9))) (q (q (w 0x143463d478389fa 0x16643b345f98bf2 0x1e360358f108ecf 0xc423d7c1c91199) (w 0x6643e147df8236 0x6662ba88b30b86 0x195c13585711439 0x34c45f3894c8ffb)) (q (w 0x204e0eb8532901b 0x3242419c3390549 0x1f0c42cc7a113ee 0x21fe2e185870c1e) (w 0x35a2452c2b3077d 0x22ee0ea800b01ce 0x240443080e91075 0x3a7c51688a6919b))))) (q (q (q (q (w 0xf343ac877e914f 0x11c20d82c90892 0x15643fe8a4916ce 0x195c2ef857104d6) (w 0xf362e186710a7a 0x106e47b8327109d 0x156608881070f35 0xa9619a82870549)) (q (w 0xcd66c18d150901 0x1ce45868639190d 0x1d663ed89f70fc6 0x8fc308820b1cc9) (w 0x1dc1938f1e8eff 0x236e01183ba8ffb 0x25da47dc34d10c5 0x145c3e448fd8946))) (q (q (w 0x24161ea8bac8f93 0x2132484c49f12dd 0x24360b0890b8bae 0x20fa487cef711f9) (w 0x243c4cb49119dee 0x2444426490f9802 0x246e0d98852922f 0x238a4a3c1111709)) (q (w 0x3b43e4494d893e 0x3b7c41f495b81ca 0x2fb411f4a0d907a 0x6d44464a119286) (w 0x6dc3784a259036 0x29266e7884c945b 0x8ae11583d31ae5 0x1c7c1d383a919d9)))) (q (q (q (w 0xa042f687bb0e8e 0x12b414c860d0816 0x2ff459b8c6b084a 0x2fec34783970cca) (w 0x28143a887db0fea 0x193c3978a610e72 0xe9e1a486710cfa 0x182c21284ad15ad)) (q (w 0xe5c5fd868f0532 0x28143f187570c9e 0x102c33e8c6b0fb2 0xd245fe8671166e) (w 0x381a14cc7db13ee 0x102c56a43a98586 0x193c37086811bb2 0x19c434184ad0ce2))) (q (q (w 0x1f6c4fb87e30eae 0x193c33287d9140a 0xf4e136881f084a 0xbfa204c1d70811) (w 0x1aa22f6c2fd1c5e 0xa04340460d9b2a 0x3ae2140c34b072e 0x13d429c4747839e)) (q (w 0xe5c5108bfc8f77 0x6a253ac367069a 0xdd456d415b82b6 0x190c0bf4ab985ba) (w 0x656790819495ab 0x3152571c1151799 0x14245014af389fe 0x243e095890e8a13))))))))) (q (q (q (q (q (q (q (q (w 0x3bd2583c1d31655 0x16a43fe41d183a2 0x8be587822e8ffb 0x174214fc65d053d) (w 0xf3c21a45d18b6a 0x2c3e2db8ca0886b 0x2f5a1efc2dd07bd 0x195c34b4b178392)) (q (w 0x2cae32f8eae8d2f 0x2a2259ec65f1d65 0x15dc5be4a898d76 0xf6e2ba83da96cf) (w 0x16ba372c65f0dc9 0x15dc14b45af9b06 0x13ce38d84f2852f 0x23a080c6610201))) (q (q (w 0xa9c054408f8d66 0x249a153c0bb016a 0x24525bec91d0afe 0x2d8a5d1c84f01ae) (w 0x3c6a147c5d9051e 0x150c3e645d98d6a 0x21842bf886a8a87 0x221c2c888969757)) (q (w 0x2efe00787c8975b 0x1f420aec15d02b2 0x1a0a5e6c3ad1a52 0x2d7a5ebc673095a) (w 0x127c4b24b5f8ce2 0x28561a88a1497cf 0x2fc608481130fad 0x50a0b4c4d102d1)))) (q (q (q (w 0x191458a4143863e 0x47a600c68717f7 0x13f47104c2186ce 0x13fc4558bae985b) (w 0xa261448b5e9157 0x14ca61ac457199d 0x25f2633c44d09f6 0x270463cc969093e)) (q (w 0xd1c74d4c7b8c86 0x14643598a2313c2 0xd7433082fc9923 0x3cc0878b9b1332) (w 0x1a842af89c29943 0xbf427e847b0cbe 0x226c45783651332 0x2784359866f1942))) (q (q (w 0x157e16e80f31a3a 0x32864c384a112e5 0xbe40a9827f0c51 0x1b7c0bb86fb1482) (w 0x20e40d8832f13ea 0x7c41c3872f0e6e 0x25644e7841b1ae2 0x36c44d82dd05ee)) (q (w 0x19ba13fc35d10ea 0x26dc00e827f19fe 0x1a9432283fb0566 0x2be407981090d42) (w 0x14240b4847f172e 0x12ec20686191bde 0x1acc46a85350a72 0x9fe427898709fa))))) (q (q (q (q (w 0xb2447b8e9113b1 0x29843a883950586 0x209441c83651ae2 0x73c0ec88751136) (w 0x261c13f81ad03aa 0x14e213fc2dd109e 0xc7c7ab42b38c32 0x285c13f8931070f)) (q (w 0xf9a13fcca1109e 0x103429c43e78d66 0x20e458146fb8a6a 0x285c16e88d581b6) (w 0x21d413f89e106ce 0x25664988539035a 0xf640a68eeb0295 0x2a442408d83066a))) (q (q (w 0x19ac2d186631432 0x21d2520cca1109e 0xb740d681d511aa 0x6c441c8eb491ab) (w 0x11ec2708cbd86ea 0x2b241ec80c910ea 0xdd446a854d029e 0x226c72f89310026)) (q (w 0x42408a811313c2 0x261c50b827f1a32 0x16a44ec866b0cce 0x2904650884f0b46) (w 0x424548454d9522 0x106c0ea814f1cbe 0x36c06b8ba310ea 0x285c3318a190192)))) (q (q (q (w 0x25ca333c8f7130e 0x20e4175466b890e 0x235439e8ac914c2 0x1e741b682dd0abe) (w 0x44c084889b1262 0x27845488d19022a 0x213c20d8b530d66 0x261c50b86671942)) (q (w 0x21d22afc8f70a9a 0x4c3a784371b66 0x14a44988bc513fa 0x3a445a98aff13b2) (w 0x153450b884f0836 0xdb4664847f09c2 0x226c13f89e111ee 0x199e650855f146a))) (q (q (w 0x213a453c8a71445 0x229c5a98a419942 0x138444d86671386 0x11fc51a89e10782) (w 0x26dc28c827f0902 0x157c47b854d0c8a 0x28d444d455f9522 0x24c407b80f51332)) (q (w 0x3cc47b841b063a 0x32f443a441b8abe 0x2f140648013086e 0x24c407a884f0292) (w 0x229c4e18c570f22 0x1384294889b13b2 0x396c33789e10782 0x9fc240847f146a)))))) (q (q (q (q (q (w 0x153454880f30a32 0x106c50b8645136e 0x330220dc8f70abe 0xb74581454d83b2) (w 0x199e2c78de08abf 0x1e462b385dd0cd9 0x2662453c7a11b49 0x261c13f8aff8cd6)) (q (w 0x2ebc2138dee84ff 0x73c4e485091156 0x2c40534ba39522 0x2c631d8d10814f) (w 0x371c23084bb0e6e 0x306422982dd0a76 0x180c6f78931136e 0x1bf46f38a710c8a))) (q (q (w 0x32407189151522 0x4403c81d90292 0x261c20d82350016 0x2f12660c66f0ade) (w 0x24c43ce837511aa 0xcd4538848107aa 0x278420d8235142e 0x19bc5d1889b04fe)) (q (w 0x266219accc1130e 0x261c19a8cc1890e 0x2ffc120433592e6 0x270c3a0859f1662) (w 0xdd416e88d705fa 0x26dc60c80710cb6 0x1914301879d1262 0x2a440848115142e)))) (q (q (q (w 0x16c19a80f30096 0x226c13f89e10836 0x19bc2b789871746 0x3cc0648a32866b) (w 0xb7446a814d029e 0x29c4498865b06ea 0x106c11a8a170c06 0x2e8c44d827f13c2)) (q (w 0x330419a866f130e 0x256219ac98712e6 0xcd418f81d50a4a 0x32f2292c9871522) (w 0x37bc26b887501b6 0x14e43dd84e109f6 0x226c13f89e10a4a 0x2a4418f89311746))) (q (q (w 0xcd41928915130e 0x20945308be08a4b 0x20e40d681d91ae2 0x1494760853b10ea) (w 0x9fc4f083750836 0x24c416e8ba31136 0xcd41928915063e 0x199c4db4525930e)) (q (w 0xe743a986450e32 0x180e41281b500ce 0x25cc228845317fe 0x235429a84f51bde) (w 0xc9448a841b1d62 0xcd418f893106ea 0x2e8c44d827f13c2 0x1eee29289871522))))) (q (q (q (q (w 0x3cc43a8dc105f9 0x235e16e847f1772 0x11f40da80f3169d 0x11342138bff104a) (w 0x14b446b8def0896 0x14943dd8521081a 0xdd416e8a91130e 0xc9449889150cb6)) (q (w 0x2e8c44d8335063e 0x9fe20d827f13c2 0x24c46758a3d1a39 0x11f46ad889b01e6) (w 0x113421388251392 0x1d3c6758824866b 0x27d419e8839160e 0x42468e8bd30f3a))) (q (q (w 0x180a206c0f30226 0x379c6f7897308a6 0x14ac51182c5081a 0x1acc4f08527066a) (w 0xcd620d827f0a32 0x226c19a8d231261 0x2bfc13f85271a32 0x140c5d380a6866b)) (q (w 0x3ae45f9830b0356 0x24c444d810d063e 0x27841ae836706da 0x14bc293852b0d66) (w 0xcd450b40a784fe 0x4545e040a7814e 0x32441b689310996 0x76443a889b104a)))) (q (q (q (w 0x1acc4f081d5039e 0x146413f8a23058a 0xcd650b80f30836 0x5ba290c11515fd) (w 0x2146fe818304d2 0x39c41284d100e2 0x226c3ce8ceb081a 0x2a4408781130212)) (q (w 0x27d419e88390e9e 0x24c41b38d1d17a6 0x3cc50b83350a42 0x1acc4f086bd046a) (w 0x146413f8a23058a 0x105a19ac0a70836 0xa3c03c808b11be 0x138429184cb01c2))) (q (q (w 0x1e746c1847f1bde 0x106c16286bd046a 0xd9c46a82e7014e 0x9fc51186b313c2) (w 0x29e19a8de70a32 0x2f12147c04f0901 0x235414780a70cd2 0x9fc35989e106ce)) (q (w 0x19a40a640a7866a 0x27841b388d5066a 0x2a44053827f0d66 0x53442e8a90814f) (w 0x1d341cb440d863e 0x38418888390416 0x2f1402d840d0f3a 0xc7c162814d0292))))))) (q (q (q (q (q (q (w 0x2f02206c9730b2a 0x7540e784cb08fe 0xc7c52b840d0a52 0x1acc4f080a71262) (w 0x146413f8a23058a 0x261c50b83350836 0x15f45f440a79482 0xcd624f897284ff)) (q (w 0x1d5c4c0440d930e 0xb0c65244cb8e8a 0x148e2f98d388a43 0x26a2292c1ad0ff1) (w 0x2774053852b955a 0x4245f2452d881a 0x199453c8cea8a5f 0x2c8a301c3650caa))) (q (q (w 0x19a615f834b0b96 0xa4614884150bb5 0x240a20ac2c91c0d 0xc448345db8c2e) (w 0x244c48189010932 0xb8c6c840318bb6 0x2f746a045db8682 0xb3e16982ce8c2f)) (q (w 0x2c123a6c1cb1769 0x132453a47bb8862 0x235e745867e91ab 0x137246fc4c91669) (w 0x1e4a26ec3ef07ee 0x24061a582bf19ae 0x356a481c0891691 0x3b8a483c3cf09f6)))) (q (q (q (w 0x32d417c491381ce 0xd9c10985811902 0x296248ac7e30e8a 0x256632a8365036a) (w 0x16fa4c0c3f719b9 0x14045c445bf8866 0x36c1a88d60942f 0xd1c51882ea9447)) (q (w 0x2c6a518c0db05ba 0x12844bb4407880e 0xb8c1b787249467 0x130c4c3436f8cf2) (w 0x6a40c08ce68987 0x1d220c0c0a10392 0x1aec54341a98be6 0x3e407e8f088393))) (q (q (w 0x1d266c88679804e 0x51c0a480770655 0x29d60e183989483 0x10945268e33193d) (w 0x2b9253cc9e90d1e 0x259a265c7390996 0x33243e44a878942 0xb96172856095ff)) (q (w 0x27aa2b0c6711561 0x11fa342c6850e7e 0x13245514ab18a0e 0x288e5118b0586a2) (w 0x2c6e091811b0f91 0x23f23eec7dd0489 0x122443148fd892e 0x12c1854b2390ca))))) (q (q (q (q (w 0xa0c178404b809a 0x9161a782450507 0xc2e26084c510c5 0x247a28dc51b1315) (w 0x2d3e48e8b498942 0x2e8e58e8a21166d 0x18aa5dacabb1245 0xcfc4f7405980b2)) (q (w 0x2f76043883c9783 0x20fa5f0c4a71579 0x142c2f84be999d2 0x17c631c8b368a17) (w 0xb325f9c0a71351 0x1a6c3374bff8ce2 0x23fc2b38431114a 0x89418e85a3061a))) (q (q (w 0xf961f28960914b 0x247247fc8a51769 0x2b2442d4bb58942 0x2c4411385170992) (w 0x76406482591bc6 0x20d2113c54d00ee 0x203c1138bb5976a 0x1e8c3e385471166)) (q (w 0x31b40f487ef0fe2 0x24cc1a48b931632 0x1acc018891f0b86 0x19bc32186470836) (w 0x24742c385a3046a 0x3b42113c645124a 0x23fc48e82271692 0x14ea113c8a5125a)))) (q (q (q (w 0x136434448a588a6 0x2e4e5a7883491ff 0x355460cc6470061 0x190c49888dd1903) (w 0x1914113892d124a 0x2c240d888569923 0x23e41ae84370ce2 0x2f945e2830f179a)) (q (w 0x454538887d18ae 0xc7c11388a11a32 0x121c4714cb59922 0x19ba660cd55197b) (w 0x29c46918cb50a52 0x170c1138cc111ce 0x324418f83491aaa 0x2f741138d551062))) (q (q (w 0xd2c39445299922 0x14a62948c1894e3 0x1df2464c1b11191 0x10dc45d814d10ba) (w 0x1cac464886903aa 0x346408a888f1bce 0x259a395c31f120e 0xb14395898d090e)) (q (w 0x210c4758bdd1832 0x89c64886450a52 0x18fc31b8a9e8a53 0x17c4175472b8692) (w 0x23946aa8dca8be3 0xdb47644a9f9aaa 0x2a7c543897a996b 0x306429482270c8a)))))) (q (q (q (q (q (w 0x2a1e24589608a53 0x218a54fc4a110c1 0x35544344cc18942 0x335e2298df8999f) (w 0x14a466dc643014d 0x33b625089628a53 0x34f40a684371059 0x36cc5f68e2d10e2)) (q (w 0x20243a8839719a6 0xc7c450834906da 0x23cc7ab89db022a 0x225c6f38cd1063e) (w 0x20b64838d19022a 0x212c41684871329 0x25bc59084a10762 0x190c05389b30062))) (q (q (w 0x25ba416c98311e6 0x191c4164cf58942 0x324411386450a52 0x20b61c08bc88a53) (w 0x2bfa5e4c4851305 0x12644c14aff9636 0x14a467fc9a51637 0x12344c64d0b92de)) (q (w 0x2662688cd5512ce 0x33a2688cd110922 0x33a60188d111df2 0x3446471848d11cd) (w 0x344e648831f1579 0x34564b38d5512e5 0x344c3218cc3094e 0x324468583190062)))) (q (q (q (w 0x25ea689c645044e 0x345e68a84a11eb6 0x330c5ee849911c5 0x34a2661cc91044e) (w 0x324436dc3110db6 0x12645ee4d139a26 0x344e6488d131076 0x213a696cc811085)) (q (w 0x344c08a8d2d0c86 0x330c6858c910c8a 0x34b624c88869a27 0x190c68b84a90061) (w 0x330c3228d131a16 0x342c0958ce88953 0x330e32282e70952 0x258c68a8edf17b9))) (q (q (w 0x344e6aa899899d3 0x34566488cc317b9 0x34d408380710a2d 0x345268bc149029e) (w 0x12a46618ce90932 0x32463228c911a16 0x89c64884a91a21 0x324624288e48953)) (q (w 0x2b9a254c4a91831 0x2b9e2e187a113ee 0x2672661c4a11081 0x33a64748c819902) (w 0x33a4688c6431351 0x14a432282271a16 0x12d40c142278952 0xe6448c823c8953))))) (q (q (q (q (w 0x82c40487510e2e 0xc441a4858f0762 0x2cec5f9896506ba 0xc7c08a86430cde) (w 0x7c42cf8b711082 0x248c322899d12f2 0x28fc09c4529844e 0x121c4bc491981ae)) (q (w 0x14a451fc98b12ca 0x2cee66189648a53 0x3a825b8c9791af2 0x14a44748b711b7a) (w 0x25da294cc191246 0x2f1c11343e587ca 0x2ee45aa800e96e3 0x163c1d883ea96ab))) (q (q (w 0x3a1f5c8431076 0x32ea661c4d709a2 0x205c674c58f06da 0x342e4bd89611112) (w 0x210c4018ce91055 0x246440a4ce98942 0x7a46858ce91076 0x12e40be817b006e)) (q (w 0x14c422883bd001e 0x6b40eb807d1986 0x34045a08b550242 0xd242b3856b0bea) (w 0xc411a80090c8a 0x89c2cf86bd0c8e 0xde5b88307063e 0x1f61f58a0f153d)))) (q (q (q (w 0x1f45ee8139102d 0x1fbc3ab86f90eda 0x10ec25d86830fea 0x76c4a185390a6a) (w 0x1284415407d8692 0x2b141b68889110e 0x14c429c84bb035a 0xf04680807d08ae)) (q (w 0x19c407981210ad6 0x1af432380310692 0x1f632282270b3e 0x1f41f28e6d1e1d) (w 0x2dc418f8307006e 0x1f65138bfc806f 0x1e9439b80b115ed 0xd4406d878505e2))) (q (q (w 0x330a058c4c903e2 0x14e429a885b0896 0x247458c8d010162 0x33643378ad1027a) (w 0x249448f86470062 0x167c35e8645006e 0x336c11a8009044e 0xc746e68830806f)) (q (w 0x2f1c01b817b863e 0x3a445da417d844e 0xdc0be88dd123e 0x31944994037844e) (w 0x21420bec037044e 0xbc64ba81db8942 0x2f1c6328989063e 0xde113803702fa)))))))) (q (q (q (q (q (q (w 0x4242778d011711 0x4f46d88057075a 0x22a45c98e91178e 0xdc11386bd0b3e) (w 0x23043ea413d8a52 0x1efc08d879b02fb 0x15ac2b380570bea 0xc7c113859f006e)) (q (w 0x89c09e8bc7060e 0x128444340378a52 0x89c5e38528827b 0xf942458f0e8973) (w 0x89c32380370286 0x6cc77e44ef8a52 0x35c178813d0df3 0x3b1c6bf47858692))) (q (q (w 0x6cc65f836d0e9e 0x26244bd888903e2 0x13841a4878511ca 0x190c053847f146a) (w 0x50c32284ef07ce 0x14a43238031006e 0x12e418e82270b3e 0x10e414880b687cf)) (q (w 0x115c315862d18ae 0x6b440182b9107e 0xe6466983970dba 0xd2440487510ff6) (w 0x2f741d880310cfa 0x20c432288430b1e 0x50c415836d063a 0x14a435e8647006e)))) (q (q (q (w 0xa4625c82270b3e 0xa4451a8487107d 0x50c5ee8643014e 0x89c2948647006e) (w 0xf9c63288511076 0x14a432380370286 0xf9e5a78291844e 0x12e622884d71d81)) (q (w 0x24845ca8de71bd6 0x2c64058848710b6 0x190c01880a7123a 0x20d4748864711ba) (w 0xa44492891f07ce 0x191429486bd006e 0x89e55d8037844e 0xa462fa83cf0ad1))) (q (q (w 0xc7c01b81150db5 0x126401b43e7844e 0x2f841f3c3e712c6 0x127441d44ef806e) (w 0xf9e01b83e709de 0x129c01b449d92c2 0x12741f3822717ba 0x127615c8dc887cf)) (q (w 0xf9c113848517b9 0xf9c01b8491006e 0x89e1628c1a806f 0x31721f3c349048d) (w 0x1af45ca8bb90972 0x26ac2a781d513b6 0xec439a84990f4a 0x2c443b83e719e2))))) (q (q (q (q (w 0x163c1d881f105e2 0xbc601b82dd12ea 0x1b321f3c4991355 0x190c4f042f185e2) (w 0x332c3a842f185e2 0xd945d18b1d0c6a 0x257c44e85c30b0e 0x190c68c841b1372)) (q (w 0xbc467889750c8a 0xf9c4ba81db006e 0xd400943e792ea 0x1534549825d1bc6) (w 0x168c193807703b2 0x209c73889ab03b6 0x23e44ba8cf10592 0xf9e1f382b905e2))) (q (q (w 0x39c44d58e9103b5 0xbc447c83e713b6 0x76e4c48c1912ea 0x170c3d089f7163d) (w 0xf9e1a48d6085e3 0x402248c35f0bb5 0x1b2225cc397052a 0x3d045818027019a)) (q (w 0x13be55f8d910086 0x1e42294c5110231 0x2acc3f4820b140a 0x20f22edc67117fa) (w 0x153440b45f5864e 0x298c1fc80c90592 0x1a2c33e89830d82 0x19144bd803706ce)))) (q (q (q (w 0x18ae2fa8349107a 0xc2c4448c9d03bd 0x18ac35e89790f12 0xb744bb8dd70bb6) (w 0x17d41a4883d006e 0x29d440b41df8b46 0x82c40087fd0eae 0x1af44bc8ab716d2)) (q (w 0x77c31583670692 0x17d4337883d006e 0x17d433741df8b46 0x1acc762462b8b46) (w 0x18b60ef81db0c56 0xd94516849d0f35 0x222408483d70b0e 0x297423f847b12c2))) (q (q (w 0x1a6431689771bae 0x191469c897b0bba 0x260c31586b312f2 0x20f40ef81db18ca) (w 0x30642fa85a3006e 0x151458841df9ade 0x1fa439c87cd05de 0x36c1a886830fea)) (q (w 0xc9c5e342ef8992 0x176a24ec83f132a 0x2f1c4b7454588d6 0x1274243883b064e) (w 0x12760ef8b8103be 0x77a28bc1050a2d 0x11ac3ca45f59702 0xd244578c2b0e7a)))))) (q (q (q (q (q (w 0x1acc2ed81da8c57 0xdc16e85a30cde 0xc9c41d462d8692 0x77c01884870c5a) (w 0x31045a9882a8d93 0x1fd463681db0d66 0x12ec23582eb0e72 0x77c2d1862b0d92)) (q (w 0xc41a4803705ba 0xd946c846c98b86 0x3242a688188db7 0xd9c1fc8a630592) (w 0xc9c5a986b303b6 0xd2401b85a3107e 0xd9c2358a628f0b 0x2d4c31686b303b6))) (q (q (w 0x1e143648829064e 0x77c2d185c31d12 0xdc16e849d0bea 0x1512364c0310692) (w 0xd2401b82dd0b46 0x1e160ef803103b6 0x1e143c8c36714c5 0xc41a4803703b6)) (q (w 0x1e5632288428f0b 0x1b243c286b316a6 0x191c24e85f50b46 0x17d63218bf2893b) (w 0xec443f449d893a 0x31944ca89630886 0x26341a485db03b6 0x168c69c85dd0c8a)))) (q (q (q (w 0xdc323803105ba 0x1b263218a910982 0x38c456485170291 0x145e4308887038e) (w 0x12740ef84850d91 0x1b2602184f2893b 0x3cc349873f1a39 0xd9c23d848109c2)) (q (w 0x1d143648d1c8f0b 0x2adc6538bfd0fea 0x1efe1a4865b06ce 0xb7417e86c905f5) (w 0x347407984828d93 0x74c41c8a6e8907 0xd416d814f035a 0x96415c81e903fe))) (q (q (w 0x4243e480751b92 0x1a6423d847f07ae 0x76c6328cfb1cba 0x19bc321803705ba) (w 0xd62d18dd7064e 0x1b1c15485630411 0x182c2128ad683ff 0x2cdc1cb8e370cda)) (q (w 0x27dc3a7880118d6 0x2b6c39e89f50e8a 0x7fc2b3820b15da 0x18b433884c7097a) (w 0x494360841b0692 0x8d417b80650aa2 0x190c322803105ba 0x196c34585a30cde))))) (w 0xffc03706ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3456776133339973017135667135255494038388785156),(6,10939736089),(7,119860593524869),(9,968354193227153521),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,3984960646211910934569),(24,1474612),(25,125355601207437),(26,75264155635139558824198197),(27,16711999542),(30,49187399129987718660769329979488239625),(31,886400735277397600360252645383),(32,86441664369572614550798343),(34,108203214755541699262603271),(37,855785096552194183),(40,1035923583082487951),(44,633898146676441623362977341622),(46,89464348038143194538647559),(47,89464347903039054343880711),(50,1491011),(62,1391682112235208764),(63,38387453520386983515840553),(64,3166850113202627131669033295454382120826470417),(65,2150158270771006118234128973406212),(67,136901479833684),(71,5172638445975500418363717364408505),(73,1153060607929073883),(76,370272078236985594391291418254612587675654),(83,138555177050236),(86,1720444884563640379),(88,309515538334565630801816657949),(105,810733705034899477),(119,824244503850426503),(120,98966516703367),(125,14647106643980540108804),(128,589386673847065438610858651662851745628200),(133,8301863588420138508423),(140,999917325649174660),(143,314473646274736963220564008998),(146,9372026980913873797318),(151,557121078272726585324201902213),(153,2150098843603384418180325745795078),(155,86871082541081),(156,1441184868859060241),(157,83571004579864),(158,86867123093529),(159,4686036006804967432262),(161,75264524615064727682490518),(173,67102393593621030745907342),(174,72543150154257864512987270),(176,10201538645),(178,13577312605488242360361),(179,38387859353233814460817437),(180,9445746397715937599641),(182,4503234731599910820776388678795406),(188,9445818456959310045329),(189,136901614297128),(190,684627416702812245),(191,139104865665144),(192,4888610422728648514998616997470353),(202,16644833367),(204,37783101291044111924101137),(205,1400681610680434729),(206,11474257652804707852313),(207,279807698323500494243930701892),(212,77077913371531361771774111),(215,1148541614467629206),(228,9335137992517187403981),(232,8301967182756440096913),(237,139654688727166),(238,421967749017621098016838501415330152333316),(239,1121523312150347800),(240,9445881507354093740192),(241,9445818456958974550161),(242,1335320),(245,119687567112829833253822501),(252,10773132750418941878276),(253,10773348923201055662084),(255,5050914272351189888159319149502549),(257,828761848849604741),(258,309519165702320281748706156561),(259,113260906135695),(266,1148557009174143198),(267,314473646274736963223181254703),(269,262460819745340580137078677510),(270,6678482549341814923397),(271,16979525719),(275,13577366650333441073193),(276,1040432130981879958),(277,1148544912465518727),(278,8781695141205104771240),(279,4686036006804967055413),(280,1035923583082487942),(281,255046176679795871702692831273),(283,1013431426018992285),(290,114859316629765052390809620),(291,11363649245956354228265),(296,311994441502579288907440308268),(305,311994441502403637526588129310),(307,38387195256940211869229097),(309,13245334270803194994789),(310,4686036011203483729982),(312,314468205850073573737623715848),(313,2150173131189928875084353894891550),(314,69520023813379008008290457),(315,102266259734690),(318,2150158270771006118243477641109550),(319,111225861386506744732450857),(320,14020966716627682312237),(321,11363685274753373151252),(324,517250301749840556949409895101721605423145),(325,6383316631413488566420),(326,1711436585126035509),(327,118207567437959),(328,8892375605649576943782),(331,1072164276793168497290850508841),(332,933445177628180501812059029557),(335,108203030288100962368938063),(336,130870278536229392593764366),(338,105016045478050),(339,515045321926098099812703469702),(340,1144046262788145329),(342,631418941572030865646854316182),(343,140202833797318),(344,7047444454062500708488),(345,77380661308245835431665824),(347,7010555477762455486575),(355,4686035991407039340573),(357,980482362844958496335333695519),(358,38388007008281435408949273),(359,1085469776657268881),(363,30528070449160314058833961),(368,3991994022093203360272889059534160422334963716),(370,262463237633895815541051154436),(375,20771662180297450013018200686637498397),(376,126035128889807458127282244),(380,1396149973036613654),(384,93696104915636158239940630),(389,85770296369245),(409,130870721258093759498174490),(410,138546787590229),(411,614073270296354555387726503958),(413,77075699505508196780597405),(425,851279847053607069),(426,1139514621251829917),(428,13134545706772720951337),(432,1819524075560099884),(439,15385156547615750807578),(441,37783433354946639397535773),(443,633901772974222031898284630069),(444,860288145685758111),(446,1148522919883980959),(450,1148544913472086175),(451,9408960997608574607513),(452,628940642055373859503874424974),(453,139650796011678),(454,252559716987521837670137520149),(455,2576175540341064627155385100779568),(461,314474553079768622890031177759),(464,9335137996365679403184),(465,4685936917164583174191),(466,262474421489161483201370275844),(467,93394205601241306692567093),(468,1441220602986995729),(469,15302434948),(470,896305396087570564),(471,107599010100150317097787465),(473,125350030385157),(474,255046176163273525740431646761),(477,11953868503918762827780),(478,15302492357),(479,1144046262788145326),(481,108203214796074095909396553),(484,1657456612388724777),(485,279808000370424893023302664236),(486,21104030014091578386176649453187465288),(488,999917328669024391),(489,21104030033901339282340340698035241020),(492,126457663250566),(493,943345977305908542641271349321),(495,886454532439467932373360123908),(497,126457663250599),(498,136903560454228),(499,1387177408398270484),(501,6653194896597979484634947533340680),(502,15053020595190753755202),(504,923326993851793540),(506,932334193106534532),(508,38388006967745190941876272),(509,986377388634980484),(510,1711436585126027349),(511,1148557009174143191),(513,113945870734198511432958029),(514,1035946124077375622),(515,1711436586065436741),(516,77077913344508114605678737),(518,16912449657),(520,172884213875458018691234231915361341915180),(521,4686035992507154948113),(522,1441220607818833937),(525,1135044010395533352),(526,7748791630851859145610763730280496),(532,1153045214430617760),(534,7637744768020833730696),(538,127558852731087),(539,8301863581822666064019),(540,131402243891334),(547,13577312604388730871825),(551,72845418376549429549342860),(557,1945624866401779772),(559,886396201694690895436865437737),(560,257522057164172478927826354196),(562,9445872500153832145056),(571,8377269068681075484414153811632150),(572,4686035995257209094175),(577,93699942342885268139728949),(584,4612217475622701891606),(590,1121523315170943000),(596,4482878044082744748514611005898892),(601,77379738971042148879958150),(602,995397782834733202),(603,1004404982089474194),(604,39555456323795998403752824171376449187611891007527),(607,38388006936194704312893469),(609,1134975282328608797),(613,130870573684141169553350697),(614,2515281263158786803703400460992540),(617,9335047910074916995096),(622,138553499295951),(626,106389051208812818512216095),(630,2576128491667288936085707345477676),(631,95043462122083156992642803124510361613875886202003480),(633,421969742839399216664811600057862973464582),(641,68010194853064910488985750),(644,120410952949913),(645,77077101530108795473338518),(647,1035946122466738310),(650,2535581006341135292618278774939677),(651,455613017218268940672721731612),(653,139103255052384),(656,31434358890913976117501960),(657,9408961006405808873569),(658,5940396592167553302576),(660,1148536113352401028),(661,16913268860),(662,2064508),(663,1148541614467260563),(671,224307217989731),(673,1022575349041126888143673770021),(674,4706090994733344225664626745294869),(677,13134536697924534214661),(678,8301863588419735814289),(679,107599010140684363212816420),(684,824242854582845524),(686,108202919607636518030991401),(687,2287666511357753425940),(688,38388006990267039651184700),(690,4686017987454964064273),(717,74962256325246109626187959),(727,8486470635797477507220),(729,7010591510957521100953),(732,7181353014),(734,38388006967746290587762736),(735,15436669071),(742,13429734148748914294828),(743,38388007003783337031303260),(744,37480722248663321169739820),(747,16643694617),(748,1148550411634614491),(749,574473998380535187645242204210),(752,911200946126250429721539838000),(753,569519521387291336055482212502),(756,314474552710761668426156384304),(758,6288274921542192697173355966676998),(759,2555860942180513008015369606545454),(760,114859316620748507757060116),(762,16711123040),(763,107598382910852910686052425),(764,1148557009375387855),(768,1080995317645164735),(769,4464580470438279503889),(770,1148518522441425049),(774,7261734054629726838555180886933574),(779,8818579599613415055528),(780,140202162659535),(782,1035947775090065607),(783,277331515939669825596911108140),(784,32702415023542671729326757736682564768141433520132),(786,107598235323386772274356229),(788,2150098843603716459575852614696964),(789,37782916751536983489552415),(800,72845344589573134576918664),(819,89464237222577361335427080),(820,4612140932570307436576),(821,138546787311701),(822,1720444884832075831),(828,207990550695162275771933974549),(829,999917328065290399),(834,38388006882151508784439321),(838,933445177517486532621052477519),(840,8301863588419735830673),(841,1720444884026638398),(842,4685968442362444513312),(843,124826276857169123924820030),(846,13577312604388730732585),(849,1441214007326769193),(854,1157564208629399648),(865,77078319276465475716628670),(866,1751936540138848260),(868,51509978373950099690528759772688351253),(869,1787965337157812228),(870,139654687866980),(871,1751958533056086060),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,14647097636781151133702),(876,15385147558008749203476),(877,35665525535645875243835414),(878,1720444885033213983),(879,3514653),(880,4686036011203080978492),(881,38388006967746290587762729),(882,886458763716739102561779728391),(883,3318031),(884,3481873),(885,3547409),(887,1744450650623841049373604325670916),(888,279807698175895001061283725344),(889,16979525716),(891,3514649),(892,38386863030895450473570324),(893,1153045214564819104),(894,9445746393866841620625),(895,3547421),(896,3383583),(897,1117020816129425449),(899,1301598570319036460),(901,3252517),(902,51177306242105847302383458256748167174),(904,3252519),(905,252559716987521837668862312452),(908,3449129),(909,548888),(910,3547433),(911,1769972931565568044),(912,124826092160020613624643610),(913,1783483730447679532),(914,126035017979635242799349786),(915,1819512527466643500),(916,1842030525603495980),(917,563009332619681812),(918,4685981958111477760031),(920,1121500773102117017),(921,4612194980714644938793),(924,3547445),(925,7674552683927042113669),(927,3137847),(930,3547447),(931,9187491959239500570760),(932,1315858311891326248772165446524498745701367829),(933,14942340130748496445506),(934,9445746390018416697501),(939,3547457),(940,13909408043656387338281),(941,9408924968811555397777),(942,10846928735012546469897),(943,1153060607929049303),(945,3252551),(946,3318087),(947,1085494519158989007),(948,1441205211233746973),(949,126458737123534),(950,3449161),(951,1711436585126060123),(952,10920940906132227260433),(953,126035018231857714196570165),(954,1148541614467506329),(955,14610298737421724516418),(956,4817127040285854007762667425721030200919236614),(957,756685010740740136),(958,1026900988382969956),(959,61150491973822808911970412143250317320),(961,77078356133924276428005582),(962,7932991734247697342517),(963,3514709),(964,572025878662783007),(965,59489565169092874325779411905010057288),(966,62870046294220767264604295),(967,8301863581822666064020),(968,38388006967722650617946132),(969,1711436586065633325),(970,136899399024664),(971,80273342496840),(972,3514721),(973,80273342496852),(974,1134987379439861884),(976,3416421),(977,3449189),(978,3481957),(979,1711436585125765173),(981,31133566412661804285370376),(983,549710363957796167558068674705),(984,3481959),(986,855784546662424726),(988,6510272596),(989,5192920853160968408155732638793927),(990,1143994578694602878),(991,21104029974474172029588657176305664021),(995,3481969),(996,131951194325124),(999,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1002,684627416702812184),(1003,1008886589873487968),(1006,38388007003783337031303228),(1007,968375087236694163),(1010,657604719426961424),(1011,14093884498193834369118),(1013,15033098325),(1014,93393320049403090404974596),(1019,3137845),(1020,4464643547772372779040),(1030,63477898356985088577031112086896042078),(1032,9445872506202152755387),(1033,8302034753246813462673),(1039,4686036011203080994878),(1046,1148544910922014895),(1047,89619996655748),(1049,860284847150874779),(1051,1148550411231920335),(1052,138548934582325),(1060,1441214007326769197),(1066,125352446599209),(1068,126035128867289459990233148),(1070,968374535467376775),(1071,6247244631740855176926266120110086),(1079,1441220607819104301),(1084,9482774990001538523286),(1087,309519166034487785762796896316),(1090,711649014467035166),(1098,262474118076930293647676858374),(1103,8301958157414907936913),(1104,163),(1105,2211017883516157902312198535028742),(1106,9445746396615486472337),(1107,126034354072509867188887588),(1109,9445746393866707402911),(1110,51177427936563469212387987541813526534),(1111,1396163716932083743),(1112,1117012568181407864),(1113,13577366650332836864017),(1114,38388006967746293205008432),(1115,126458266828947),(1117,8301958157964865118341),(1119,4464580473187998277652),(1121,563017030140674077),(1122,1441214007192264721),(1123,11843372695856515293204),(1124,4612068853535994011677),(1125,117658683908121),(1126,671075930386694168),(1127,4686017987455769378847),(1129,4464580473187998097437),(1130,4686035991408582983709),(1131,517249969381982002508503476739809894318124),(1132,100616656593031),(1133,11953868503918762827785),(1135,38388006841621861051400221),(1136,114861087508177387602190381),(1144,61147003104702867452716371966354128924),(1149,85770296262717),(1150,14362288153),(1151,9445872506202488275101),(1152,4612235513110284541984),(1153,72845455256526777952116878),(1154,1044962121572868231),(1155,8523409190181364228249),(1156,131949516423253),(1157,136349643374677),(1158,16644243541),(1159,16644751385),(1160,117657945710616),(1161,5903665252851260727429),(1162,933473892936837314568285249577),(1163,136353804386328),(1164,25691887514813037763829777),(1165,711654505246326809),(1172,2535581006341135292618279110483997),(1173,8818115676067049373728),(1179,108203399286036679835312166),(1181,563012082002665504),(1183,4464643547772507095072),(1186,1148557009375469775),(1187,1040432681274515591),(1189,991319),(1190,92367097602088),(1191,255046176679795867854066466838),(1193,9445881505702544326814),(1195,1116972980930379896),(1196,4464621029773900242961),(1197,1080963426908545158),(1199,1144039658134085701),(1206,14499618258134516482092),(1216,9445881515601102094555),(1225,631425591512805177070152302751),(1233,1148557008301383839),(1240,1148557008301646014),(1246,50176177573767325092659228),(1252,1013428126947205273),(1254,11363649242107258052628),(1256,101167352012950),(1258,67704494910301063121977368),(1265,1441184869798633501),(1266,991329),(1267,6936804533563372576901),(1268,14093884498194169839678),(1269,14093884498192558907423),(1270,262474118076966323544475885574),(1271,11363577188362718978073),(1272,11363577188362450542617),(1273,140202162643142),(1274,3383607),(1275,3416445),(1276,14093884498193834369086),(1277,544759509646406076895413289100),(1278,1860056471401062422),(1279,11437512784544503603222),(1280,1148518521434792086),(1281,122060220391577),(1282,3383679),(1283,3137917),(1284,4686035995259021262879),(1285,56826191963905616159858828),(1286,139102583455768),(1287,10330559503190271901704),(1288,89469365773264254690205734),(1289,309521886228302930912586989648),(1290,11363757328498918924313),(1291,9445881516150522241184),(1292,12147720312),(1293,14020088513048997437500),(1294,108203214782563847118823494),(1295,123709756727431),(1296,3121473),(1297,4612235504314862706717),(1298,1008893187614048289),(1299,3121461),(1300,1148545463832207567),(1301,1148519072331456662),(1303,30527664611779644701933609),(1304,25691961310803129731907613),(1305,117653516132377),(1306,123709487833238),(1307,1720444884831944759),(1308,3137857),(1309,139650191056927),(1310,2629943),(1311,15034138720),(1312,614073272251889608575939674257),(1313,6825997952935096811548),(1314,1396185707164614694),(1315,419248647526212502388084480795719975976966),(1316,136349643374665),(1317,37783470270965980770877486),(1318,262470492037476332793191841836),(1319,2576175536713622981926657091674158),(1320,1139530566318260344),(1321,16710697012),(1322,631407152995754114171500994708),(1323,101167351906367),(1324,36574359983907864647565329),(1325,1396163716931960851),(1326,140202162249881),(1327,689132662241525788),(1328,3416373),(1329,314474553079592963810383011860),(1330,9445872508950931939516),(1331,1441220604396478496),(1332,8855464059666629992472),(1333,1148522920622260386),(1334,210560637861920),(1336,15089999660526044921902),(1337,725163659088871452),(1339,3449209),(1340,285857938298936282707408083334315654616395251412582444),(1341,1144039658134380649),(1342,1026907584580100126),(1343,4686036011203685048382),(1344,3383655),(1345,6789217058628868120709),(1346,16979525732),(1347,5839061017),(1348,76473450434700799683182664),(1349,9445881507353287975065),(1350,8264974595073636040744),(1351,127243279797535159286792200),(1352,16913186940),(1354,7932829615108083712095),(1355,8302025743298712887456),(1356,703187724824897537175839735820),(1357,37783285573811974187515926),(1358,37783285542285676277661727),(1359,85767611449369),(1360,846777897163235461),(1361,1391681012522254396),(1362,37783433282875301464145940),(1363,2535541388932638598572930024652804),(1364,794649),(1365,14362091606),(1366,16912449633),(1367,257509664014224383754369138696),(1368,140202431144086),(1369,38388006873147058443141158),(1370,9445881507353287975057),(1371,4686035998005652791334),(1372,38387896201687066527186975),(1373,12214607926),(1374,10201341976),(1375,4685743240939793858592),(1376,9408528567920901914654),(1377,11275083816),(1378,4686035995257343541280),(1379,1441221703773716511),(1380,6789163015433608175749),(1381,14905446623357811671084),(1382,794711),(1383,37783433282875301464260644),(1385,86871619936289),(1386,16980295800),(1387,2271904730338006202848682145497134),(1388,945856316234855744563084771390),(1389,38387896201690914952200230),(1390,7932928713543084351635),(1391,139650191532151),(1392,131956697145449),(1393,824242854582845526),(1394,1387141674270367780),(1395,126035128889807458127020068),(1396,1148544913472209071),(1397,11437512784544503603238),(1398,1396185707164639270),(1399,89464348029142593159110694),(1400,10920981453922841731110),(1401,123709488029855),(1402,4686022485557503238182),(1404,14899929223),(1405,11363757346091440709657),(1406,8855464076159572877366),(1407,8855477605104289464452),(1408,1148557009912447198),(1409,2287666510258040471572),(1410,11400650854581838192669),(1411,8117414155484079988869),(1412,4612235516959716245536),(1413,4612235516959112167456),(1414,1711436586065731629),(1415,33854018585804027250196524),(1416,309517654471344368206515503124),(1417,4503148070659668846165739286274198),(1418,1080989263283986504),(1419,549700692145365843257385468049),(1421,131948912320585),(1422,1441220604396478512),(1424,131956697014313),(1425,117658214146076),(1426,824258248752439446),(1427,1391682107537244198),(1428,79172421296209),(1429,257522661737839316826474324009),(1430,1121500773102297238),(1431,1720444882952634419),(1432,3481897),(1433,1396163716931960863),(1434,4686035995257209282592),(1435,1711436586065690677),(1436,1148548761762848927),(1437,123155503644757),(1438,38387195256953955764576297),(1439,14429184023),(1441,62870636653085369849487502),(1442,126035128835757662777286697),(1443,1878069769794920477),(1444,100060457517081),(1445,716158662482231443),(1446,15790975927630359339028),(1448,14020088513050473963580),(1449,1153058409375146137),(1451,828746454143238177),(1452,11437512780696078565407),(1453,2287666510258040504352),(1454,89464347903039054343880729),(1455,14020097521898996146268),(1456,14093884498194169839647),(1457,623988277361513036796581281932),(1458,1441205211099373585),(1459,32644797613767974040444964),(1460,14093884498192760496183),(1461,1400652473018236948),(1462,1445689568937689110),(1463,2287643989510319243286),(1465,15033630816),(1466,139646433042457),(1467,17046683673),(1468,136904230862944),(1469,89464679944432381115809817),(1470,1035927977974374454),(1471,208915598770235),(1473,1657391190910001193),(1474,1040432681274491015),(1475,314470926191642825358326612016),(1477,13577312602188096593959),(1478,66497856833787026402869393),(1479,3121509),(1480,1607853794636169276),(1481,12215058486),(1482,127008694264015),(1483,123709756727494),(1484,8194385665763294277821554506432534),(1485,1153061707440439455),(1486,109413756493959),(1487,14093884496544566927422),(1488,4259615217133407037068699517697311712884391967),(1489,4612235516959716188208),(1490,7896021699202881994838),(1491,828754151395762311),(1492,125352446664809),(1493,1035913684323213340),(1494,1080950780108546078),(1495,9445746393866908729503),(1496,824258248953766023),(1497,9445818456958974943392),(1498,100065759371318),(1499,9445818456958303469725),(1500,9445746396066401747101),(1501,1153045214430232657),(1502,1441205210763886623),(1503,8855419053362740609158),(1504,1387155418434150425),(1505,309521885896220996390659399721),(1506,828750302635278469),(1507,1121528813870391480),(1508,131948912320599),(1509,126451958226985),(1510,64985740238497216365363254),(1511,127558852092039),(1512,309521886228293921513503588400),(1513,4685743240939995267094),(1514,8855256897381701705751),(1515,1711436584253612092),(1516,5192928280799654395763060313964678),(1517,1153045214563803169),(1518,136901479268376),(1519,824258249356419222),(1521,108203214782563847118823462),(1522,140202833797270),(1523,123153423269973),(1524,117657945514070),(1525,55616491349508640773226512),(1526,131951059410985),(1527,11363649245956488470569),(1528,8265109703064537825376),(1529,138555176222816),(1530,1026920778719633462),(1531,9408668240540165488790),(1532,72846082459336082153635976),(1533,1121528257000087624),(1534,1711437685778513980),(1535,4686036004052832346137),(1536,114857140422871115174051900),(1537,1080947483116970008),(1538,1153045214429700129),(1539,309519165702405850142901272593),(1540,14093884498194169970750),(1541,85770296164413),(1542,138548934672445),(1543,140754602934335),(1544,93701196901639459355156502),(1545,7895895594564756512854),(1546,131949516365865),(1547,1148519072331456665),(1548,2039860),(1549,111225787599531549271654441),(1550,125352446599252),(1551,1080989263015518292),(1552,38387896273771601955577894),(1553,9445818456959444811983),(1554,13577312604388730724423),(1555,100066161918015),(1556,1135032458745421929),(1558,9408979012007419895968),(1559,1387137825308483604),(1560,1148550411634270377),(1561,815235655193903188),(1562,72846082454832482526281868),(1563,6493974569610130817105),(1564,4624934140076169162931527503552660),(1565,126036604683378749644513372),(1566,104465954168995),(1567,122060220457095),(1568,9408960997608909955229),(1569,1441214007192395808),(1570,1657456611449176112),(1571,122060220211335),(1572,968361341395042451),(1573,968373436358566035),(1574,111225344864155832655675433),(1575,36574359943344680266399752),(1576,1117018059497611305),(1577,1153061706769350815),(1578,122060220588191),(1580,14899929111),(1581,8265145769249180598430),(1583,123709487833235),(1584,6383334645262242160775),(1585,14093884494344268242975),(1586,140204444623079),(1587,8302025743298712567953),(1588,13135216812939207835715),(1589,208924121587772),(1590,14020097521898996146236),(1591,114857251049293462823927868),(1592,1032479775865302696979031826468),(1593,968387732626989206),(1594,208915598639163),(1595,14093884496544902029359),(1596,15436030054),(1597,16980426854),(1598,14093884491595489198127),(1599,1603340298196131876),(1600,75264044995183321272811561),(1601,119688268305299409180672066),(1602,4464643552723396763715),(1603,11363757328498919055401),(1604,13134550210374026240036),(1605,37783101313557161385992224),(1606,124826203092707527279206455),(1607,1441221708136013856),(1608,92365487005736),(1609,77077212287150924137488534),(1610,421967749342159458715783104809592705564676),(1611,12147720276),(1612,968378385771577503),(1613,118207567093831),(1615,2271899778577775274351287710793772),(1616,16912449561),(1617,15385147558008749203492),(1618,31434358922440823179313160),(1619,572010483016966175),(1620,9150553435095270621214),(1621,34714098371530974360876913147404806476809793323014),(1622,1121524411662123080),(1623,11843381719552337100862),(1624,309519165813126866775161995317),(1625,7261652348470038079608838326902822),(1626,38386863030895451614470164),(1627,1153061708514517214),(1628,2941239),(1629,257513593355233567821487407121),(1630,92364815900712),(1631,1441221703773708313),(1632,85766806143001),(1633,1013431426018943109),(1634,1148536114828992671),(1635,9297978721614351212598),(1636,127008022642823),(1638,108202698242201285109932073),(1639,68914527665196939723743260),(1640,1080983771162443888),(1641,1441184868859109393),(1642,16643981409),(1643,68010121075104611535298600),(1645,16711950460),(1646,9445881515601102094542),(1647,1396198901773951014),(1648,14093884498194169970782),(1649,9150292209824074612856),(1650,66498484090639526938181777),(1651,72845455265533977341075596),(1653,1441185968370737169),(1654,117653516230681),(1655,11437512780695877181465),(1657,1396172513025081391),(1658,131948912222233),(1659,108203214755541699263078479),(1660,7674638256168252850309),(1661,1148554810150944999),(1662,208915598762037),(1663,131956428636233),(1665,981886983952621719),(1666,314474553079800153585719410768),(1667,9445881507354093281437),(1668,9482765964655509372982),(1670,9371959419221404950654),(1671,10920981455021548027940),(1672,136904231059552),(1673,76170222351147474696445993),(1675,55617339931263982684479601),(1676,123709487833241),(1677,86871083065377),(1678,1396185707164639254),(1679,6198808617041080418325),(1680,2031713),(1681,122060220588185),(1682,6789122479188067098757),(1683,6789122481387425898629),(1684,118210789040281),(1685,16643981337),(1686,86867928850462),(1687,828749752879423623),(1688,14093884491596093440062),(1689,16644243576),(1690,828750302635262087),(1691,6198813158030546354216),(1692,1121527164670107745),(1693,1121496924274548889),(1695,14093884498192559169598),(1697,1121527164602982497),(1699,13134590746619634556964),(1700,1616862088905768998),(1701,981897982155882520),(1702,1139534415481462938),(1703,131956831363177),(1704,314473646016437487651898409001),(1705,9445881514498435940514),(1706,563012082606710825),(1707,13577312605488242302993),(1708,262463237744553761983627837444),(1709,999917328065290393),(1710,15385147558008279416877),(1711,16711123041),(1712,1387141674270367764),(1713,1441182120549810207),(1714,8892344075504718553248),(1715,4686035991409052614685),(1717,1387137825643929620),(1718,138551150149807),(1720,1387155418031472669),(1722,6789163013784072274065),(1723,66497856775238581711192197),(1725,1950128461331210262),(1727,4611965270744698748960),(1728,968373436022988947),(1729,14430101654),(1730,9445881507354093740240),(1731,9445746389465640984721),(1732,302093036513242585241462652948),(1733,140203236450511),(1734,11806479219254102499369),(1735,127008492937423),(1736,35665599345142918205931542),(1739,14020088513050473963573),(1740,1013428127551135879),(1741,1720444885033271351),(1742,968375087236694169),(1743,25691961333321128002977817),(1744,14020088508101865996339),(1745,37783396506504934216425501),(1746,107598235323386772274618404),(1747,1441221703773904944),(1748,1148541614803345562),(1749,1153061706366836926),(1750,15435874401),(1751,37783101291044111051563044),(1753,1441185969176043549),(1754,72846082459332233862955144),(1755,8412679160296561352741),(1756,4686022490505305563183),(1757,15301640289),(1759,1008926177124515936),(1761,1693419988264558633),(1762,122060220588179),(1763,11363649242107862130708),(1764,8560118009301034123397),(1766,11274616857),(1768,139653412757623),(1769,85765463941141),(1770,8191322730618124664967),(1771,1044962121572753543),(1773,35665525535645875176710166),(1774,1753209),(1775,54709649410832983379918876),(1777,828750302635253896),(1778,11437445230550093045801),(1779,123709756727446),(1780,309519165997544756919495245870),(1782,6936696433976968110220),(1784,2150170654704944627616125928456236),(1787,7896134314484615553175),(1788,981897982156013608),(1791,7932928714642595979400),(1793,59243416400319521383055493),(1794,1441221702968401945),(1796,435612606965043339685143058709363996901382),(1797,999917328065093785),(1798,1819512527668027438),(1799,756690507694317608),(1800,309517049676330112222436499502),(1801,702640708921819161),(1802,8855247886883912065045),(1803,8412399899736201928725),(1804,107598198429891477224464425),(1805,1153061707239112815),(1806,684626310412361752),(1807,20605326109423714648438051064108302364),(1809,8264848494286016135264),(1810,1153061707239252167),(1811,9187564039927511089359),(1812,6678405983748827086872),(1813,1387164214124494893),(1814,1013398437112283152),(1817,115457101795695841719599151),(1818,11363685274753373192237),(1819,115464222261428491102158895),(1820,13577375657532561621039),(1821,8301863596116719902868),(1822,9150409306713055330424),(1823,309519165776233357734404456468),(1824,5172482445883365803653988177166472),(1825,12147417173),(1826,5839167540),(1827,9150598491985956544632),(1828,9150598490336890331256),(1829,815238954265788563),(1831,9335137992517052792977),(1832,9150598493085333971064),(1833,8486258962214796730392),(1834,136347495620693),(1835,16643711061),(1836,1121528813937500344),(1837,1121528813467402409),(1840,55617266207344130883035289),(1841,3023169),(1843,7748791630851748451635522859499567),(1844,21103786620224270886010820349346758660),(1845,83568722878488),(1847,1013431426018943123),(1850,13577312604388730724400),(1851,77380661411839072690700390),(1854,940927521757234839684985036850),(1856,74959267587872811111186552),(1857,71946493676245762537683182017566621702),(1858,17046683745),(1859,7342632904284024488068),(1860,4612172453919945277469),(1861,2535563671855448907461402672087084),(1862,38388006895682650913603639),(1863,1387155418165714973),(1864,1121528813467279513),(1865,999917327595544759),(1866,824242854582845512),(1867,1148554806459359385),(1868,38388006967746290453504048),(1870,9335169517714511872120),(1871,14093884491596093440031),(1874,9371648620261259255829),(1875,6789108968389184987272),(1876,9150666049822886010953),(1878,8855193845888011018268),(1882,38386863039906499495460884),(1883,1008892084880678937),(1885,262463237855265752722788368388),(1888,9445746396615687774361),(1889,9445746396612265189471),(1892,38386863039906499495591956),(1893,4685743240939995267092),(1895,131956831232041),(1897,16710926408),(1900,93998336375069806460190758),(1902,614073875976916142143262736504),(1903,16979255381),(1904,85772108308513),(1905,5903647236803349586053),(1906,810733700538499093),(1907,9445746396616425996447),(1908,126459139006569),(1910,1396198906136027189),(1911,126450683011097),(1913,67103020796430335752716433),(1919,1387141674538803220),(1920,8302016732800721494100),(1921,4685981931720245878804),(1923,11437512780696078508057),(1924,25388475337673277540712452),(1926,92368641335345),(1927,117657945423957),(1928,62870046294216368882516103),(1929,594279229125681128751108456592),(1930,72846082648514208632062006),(1931,123153423269975),(1932,1607818055877165076),(1934,108202661339699891323461673),(1937,1441221702901375008),(1938,1144046255204147305),(1939,1080963974248079414),(1940,8412417925680925843484),(1941,1144040757646008425),(1943,633902377916778726823949484056),(1944,8302034753246813429905),(1945,1040435979809448071),(1946,125352446558295),(1947,1441249196060934199),(1948,1026943868463816800),(1949,1441221703773847599),(1950,1040435979809628329),(1951,25388475337674377253666820),(1953,10201342039),(1954,85771571437601),(1955,125351037247575),(1956,75263897268140232787361822),(1957,69520835582720337681768598),(1959,136349643079753),(1960,572010482547023901),(1962,945851176566060885467527635054),(1963,1148554809278390456),(1966,16710926420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce417483490a55 0x11fc27086931002 0x37240f483ad0212 0x186c3c2856304aa) (w 0x8261b382dd0bba 0x2acc576846b16d5 0x159c5f9820b0692 0x7fc35e82091a72)) (q (w 0x19bc3218dd7086a 0xc416e85a3064e 0x21020ffc0370c8e 0x8262d18e5b1a72) (w 0x12740f281ff1579 0x6b45dc425583be 0x11ac6a588291606 0x10d42ed84510992))) (q (q (w 0x95442086bd00b2 0xb742d182f70412 0xc41a4803706ce 0x7fc321884f0c8e) (w 0x1660ef849d03ca 0x27dc175846b17f9 0x19b440087fb0e72 0xd2433880590bba)) (q (w 0xc416e8643109e 0x7940ff80370c8e 0x298a02cc1df093a 0x190c42783490a8a) (w 0xd9c0ff80591096 0xb740f2849d0b46 0xdc323803103be 0xc401a8abc80b3)))) (q (q (q (w 0x7fe24e80590c8e 0x300c41481d70a71 0x170c43f8e890876 0x191441d88430762) (w 0x7fc42086b309fa 0x212c1a48cfb0bba 0xd43218c65109e 0xc416e805903b6)) (q (w 0x77c2d180370c8e 0x2cfc4f54035893a 0xdd439e87fb0606 0x44c3e440598cb6) (w 0x19bc323832883bf 0x1af42cf803705ee 0x20aa0ffc841006a 0xd94401843b156a))) (q (q (w 0x1f0c1cb88b30d3a 0x20ec1d888590ea2 0xdc1fc81db0d66 0x212c2c485c3058a) (w 0x942104c0351062 0x8fa12ac36706c6 0x1544128820d07d2 0x20c42c48847006e)) (q (w 0x71212cc41f006a 0x1c7c526870509d6 0x110412c8e391b36 0xd3417b80651166) (w 0x9541ce87fb0e2e 0x170c2c4869d083e 0xd2c1a087c3044e 0x20f432288430412))))) (q (q (q (q (w 0x213c2a88037108e 0x1d440ff884b058a 0x20ec42080351062 0xe3c2f3828884ab) (w 0xbdc032865b06ce 0xfaa12cc589058a 0x1d143b682fb0472 0x108c34e87cb0f8a)) (q (w 0x20ec4218589087a 0x1a740eb8bba8473 0x1d0459887c71422 0x8e4128820d05f6) (w 0x20a41a0834b0aa2 0x12ec2a78209069a 0x151c318863d05e2 0x76c359883b0762))) (q (q (w 0xdc42389f704b2 0x170c01a88310b12 0x191442181ff1096 0x1e84420883d109e) (w 0xd94797423984aa 0x1acc2ee823906ba 0x9544fb825903b6 0x191442181ff1096)) (q (w 0xd4418883d109e 0x8e64208037108e 0x12ec1b28d071055 0x3e4620882a8513) (w 0xa2417e82fb0c52 0x8e411387cb0e8a 0x12ec0f9863d0c62 0xec4178854f0a8e)))) (q (q (q (w 0x9640ed86b31076 0x20a412a87a113ee 0x8241a6834b0682 0x7fc42585c30b12) (w 0x19442786451086 0x20c4423803705ee 0x7ce420883d006a 0x19417e82e505f1)) (q (w 0x190c0f941ff85ee 0xdc1b381da83e7 0x105473188b28413 0x2fcc76f88888473) (w 0x21f444b888b1aaa 0x1a9427e8505111e 0x19141b286470062 0xd7401b86b318ca))) (q (q (w 0x2fcc629851a84ab 0x26944ce80311aaa 0x23a463286450c8e 0xdc1b2888d06ba) (w 0x96601a820904aa 0xa261a4873316f1 0x26943558bf311d2 0x95412c8c190d62)) (q (w 0x3202104c0350412 0x26943218bf30c8a 0x216212ac8e918ca 0x95212cc5c30762) (w 0xd2460c4255806a 0xb6c1fc8b7885b7 0xdc01a88e9058a 0x1732172c25503b6)))))) (q (q (q (q (q (w 0x1edc12f82bb145e 0x102c212874b15ae 0x1a046cd868f095a 0x1fd44008bfd04bf) (w 0x191c01882dd0996 0x82417b80650aa2 0x196c01a88e91342 0x9540ed8671006e)) (q (w 0x9562fa82db05ca 0x6b40ec8bed0729 0x25ec6b8886885cb 0x2ff4635825e8607) (w 0x19c426587f51002 0xb7417b80650cb6 0x12c4390425f8692 0xca62128b0f15ae))) (q (q (w 0xe562fe84270ad9 0x2c844b78da51305 0x26521ebc9b30c62 0xfa627e850517aa) (w 0x260c4ca848712dd 0xe546688de707d7 0x3cc1f485390df6 0xf5c57582fd0416)) (q (w 0x27d43d2875105ca 0x2fbc397873514c2 0xb7417b89b303e2 0x76c63286b30692) (w 0x8243218bf304be 0x7cc12a8551006e 0x1d1445742e58c8a 0x13e440088e710fa)))) (q (q (q (w 0x13846fc8d9b09ea 0x3b04214853508a2 0x132425d8a4303aa 0x31940ed88e50bb6) (w 0x23cc2cf8bc70d7a 0x198c16e834905ca 0x9543218bf3006e 0x11fa172c03503e6)) (q (w 0xb9460c41df83be 0x1d14776814885cb 0x2d4458487f5035a 0x298c06486710b86) (w 0x84465543958692 0x366c3368aed0bca 0x2fc1ebc9f514c2 0x1d3c3a887f51002))) (q (q (w 0xb146c684cb17a6 0x298c1ca89af11d6 0x191c01882dd0692 0xb9417b80650c8a) (w 0x2fcc33880370cb6 0xd40f982090c86 0x2fc2da83d6872b 0x1d3c3a887f51002)) (q (w 0x36342658bd31746 0x196c17b8065058a 0xd2453182dd0ce2 0xfa632288ea87af) (w 0xc94018834918da 0x38cc1c6441597e6 0x281468e8aed05d2 0x1fd43f487450e72))))) (q (q (q (q (w 0xd2453183d7082a 0xe54192803105ba 0x1942a8865b0ce2 0x2fcc172803705ee) (w 0xd40f982090c86 0x330c68f88e4871b 0x375437e85350ef6 0x239c06484fd0a5e)) (q (w 0x6b439c810105d6 0x2c243fa8f0d057a 0xbdc0328b511746 0x170c477834905ba) (w 0xaf402181328203 0x2bac17e82e905d6 0x1d1439c839710de 0xb7417b80650eae))) (q (q (w 0x13dc66b41338692 0x76429a853b0852 0x202c45988e2872b 0x1fd414684bb072a) (w 0x18bc33a81330f96 0x23bc47585c30202 0x191c01886450aa2 0x18a2080c0370d66)) (q (w 0x19d457582fd017e 0xb7417b80650c5e 0x5cc23380de8267 0x14fc39286ed191a) (w 0x2fc36a86290d8a 0x19457582fd0422 0xba40f7813305ee 0x2984643834905d6)))) (q (q (q (w 0xc0a06fc9f505ba 0x263427e853503aa 0x1a0c25d80df0cc2 0xba417581ef0266) (w 0x27d453089f7190e 0x1ccc3a78751135e 0xb741a481011b1a 0x1acc32286470062)) (q (w 0x2fcc172838d03b6 0x82401b85510c86 0x37e0f98255006a 0x4060ef810908fd) (w 0x22220b9c10f18e5 0x31940ed41df8932 0x8260e6878c83e7 0x3d1a12ac36704bd))) (q (q (w 0x2632172c0df0c8a 0xb9617283038c8a 0xc416e81f11afd 0x148c0ed438d8c8e) (w 0x167c06f803706ce 0x105655580de872b 0xc45e48d551921 0xb9406f80350c8e)) (q (w 0x10d6303841f882a 0x200447787570971 0x1945b48ab704be 0x7cc1a4867d05ee) (w 0x37c01a80370aa2 0xe5421a841505ca 0x4a172c41f1832 0x2b740748a831a6a))))))) (q (q (q (q (q (q (w 0x19144474013864a 0x346c00980311aaa 0x20ac44b887d10a6 0x6f40d682e5006a) (w 0x170c475441581be 0x158432283d7083f 0x13840ed865b06ce 0xd40f281010a52)) (q (w 0x10d61728349006e 0x244c42b8645199d 0x37c0de81ad006a 0x3554322881c887b) (w 0x43c21a843d1016 0x37c0e182e5006a 0x10d606f8031157a 0x10d221ecabd01bd))) (q (q (w 0x97c01844358c8e 0x14a40ed83670c8e 0x21c4410810f1226 0x105421a884b11e6) (w 0x15440d681bd0386 0x79406f8035006e 0x95220ac2e50cfa 0x29740ed42558cfa)) (q (w 0xdc2a8803104aa 0x10d601a88f305ca 0x2c2224eca5d05c9 0x19c432283d7083e) (w 0xd2424e81db06ce 0xd43238031086a 0x313444343d7806e 0x1d546a187c70bba)))) (q (q (q (w 0xd246aa8c43111e 0xd443e82c501be 0x10541eb88971832 0x4cc52343d7887a) (w 0x19449d828d0d06 0x2c0c6bf802705ee 0x29843a789f505ba 0xe643a889f718d6)) (q (w 0x2a9a099c67d0692 0x2fc07e8133098a 0xd945818d7f004e 0x4ce0db82dd0692) (w 0x1a0c5a884c112f5 0x19140998a9b0c5e 0xd241cc875113ee 0x6dc01b83650062))) (q (q (w 0x4ce32380df07ae 0x23cc322838d1365 0xf5c1b281b70266 0x4ce06f8037006a) (w 0xfc40d180e11891 0x22c23f8209016e 0x43c6fc891308aa 0x202c42b82910a12)) (q (w 0x97c105883110fa 0x19f40f28551156e 0x1da42cf860705ca 0xe640e181b7035a) (w 0xd2406f83970572 0x4cc1ca86470062 0x4ca0d1c037006a 0xa74194420998ca))))) (q (q (q (q (w 0x27a43478e2b0802 0x14245028a611bf2 0x21f43a787510522 0x68c10588ef1062) (w 0x19c46538ab704be 0xd2410481db0cb6 0x1544323803105ba 0xdc01a82f700ca)) (q (w 0x181c17280df0cfa 0x68e09983950b3e 0x191c018825f07d1 0x19f401b80350aa2) (w 0x68c09983950c0e 0x25ea01ac13303e6 0x2ab406f41338932 0x136c4fd4035806a))) (q (q (w 0x238c1d888e481bf 0x4e00980308347 0x190c01a41f383a6 0x330c73783ac806b) (w 0xefc15a80b68413 0x383c47b425f8552 0xaa624a896e8523 0x2efa15ac34d10c9)) (q (w 0x39bc26882e5802a 0x12844c1432989ae 0xb9600c82e4871b 0xb921cac1d71149) (w 0x75c1ca8bb90dfa 0xefe2298812875b 0x218a1ebc4a112f1 0x21422c43e98472)))) (q (q (q (w 0x576004815d030a 0x1a820c2c73f0cd9 0x37a220ac5fd0a1a 0x2254522441f8bca) (w 0xa5414e86f0886b 0x12765548034887b 0x3472256c33f1605 0x31b20c2c671030a)) (q (w 0x2d444bd44b193ee 0x31943228c111306 0x34740ed86b309fa 0xdc60c897912ee) (w 0xd4098864317e6 0x304458a83728973 0x1acc27e8c650c8a 0x1cbc4fa8d1d03b6))) (q (q (w 0xdc60c82dd142a 0x12844b18965006a 0x27d41a881310972 0x285439c87f50e5e) (w 0xb74321849d17e6 0x4c601a80371832 0x285439b86f7141d 0xd401b8c1905ba)) (q (w 0x3d451a888686a3 0x258c4b2835101e6 0x190c24e8bf30942 0xd460988035006e) (w 0x3cc07a8a351111 0x4d21b9c037006a 0x25e44bb83730372 0x1cdc37b813106a2)))))) (q (q (q (q (q (w 0xb7424e8bf3142a 0xd40688643006e 0x330443041319832 0x6b429a4351806a) (w 0xd9c2ed8a9b0976 0x3cc32d82dd0692 0x4f4444437388fe 0x138427f86850973)) (q (w 0xdc2cf86bd06e6 0x33d21b9cc19006a 0xd9c1a480d714c6 0x1fd40968d7a89f3) (w 0x170c5318c6f1612 0xd9c27c897b1306 0xdc33883730692 0x30643218bf3006a))) (q (q (w 0x205c3e388b2825b 0x1d544b0897b1306 0x6b41a483991b3e 0x1a9429a83ad06ba) (w 0x13f46c58c650652 0xb7409681db0d66 0xd4401a80371832 0x1e4201bc64317e6)) (q (w 0xf5c01a412d8692 0x1274322803712ca 0x28cc01a40378262 0x358201bc03712c6) (w 0xda098c681144e 0xd20edc035092a 0xd60ed8037150e 0xde1a78e350d01)))) (q (q (q (w 0x33ba0edc4871305 0x14144c7888b0cbe 0x1914047435189fa 0x1cbc4fa835112c6) (w 0xd433e834913e2 0x191c0188a8705ba 0x247432180a712c2 0x1acc5a9883b063a)) (q (w 0x389466e408f9cb6 0x122c4b184fd08f6 0x2d4c01a883b12c2 0x202047c08f0d66) (w 0xda437f8a81053e 0x300460387f50fd2 0x3b9428a84c9076e 0x7640ea881510c2))) (q (q (w 0xd2429e896b126a 0x2064b78edf014e 0x55c1e583a50aad 0x2a040bb815302aa) (w 0x7d43fa87e90dfe 0x38fc1db83b31802 0x218477285150992 0x14f44b7896b126a)) (q (w 0x3b7c053865d12ce 0x3a5421b87c8853f 0x32b4040829f1592 0x390c18e85a712ce) (w 0x3b7c0538e450692 0x15bc245883b0b52 0x2b2474a8d748103 0x6c40da8861102a))))) (q (q (q (q (w 0x23644438081035a 0x2584245883b1d2e 0x23c18e8f5712c6 0x38408587c88103) (w 0x29cc28b88871592 0x3a24193862b10c2 0x2a4416e883b162a 0x146476f8e450916)) (q (w 0x11c42d4896f0b4e 0x23c040891d12c2 0x11ec712876a8103 0x258c085c4fd011f) (w 0x20635980350102 0x31b214fc3230061 0xda63f38351940e 0x12fc5fe817505d5))) (q (q (w 0x26320bac34d05ba 0x259a1b9c88f09fe 0x1f9c32287fb0962 0x20401a896912ea) (w 0xb6c4b780a709c2 0x11b434342db814e 0x29844fb885905d6 0xf2c6128a1c8767)) (q (w 0x2dfc1fe84c71d16 0x10de2b885c30d0e 0x221a16dc64305b5 0x13fc3218ca10d0a) (w 0x2474018848b12c6 0x138472d831d0646 0x3a4441d808112ea 0xd8216dc96105b6)))) (q (q (q (w 0x351c308876504f6 0x1e8c3e3878b13f2 0x1fbc3f88cf7140a 0x195c5af8a130fd2) (w 0x170c2ef826b0a7a 0x320a18ec6710ae2 0xf34210878b0ec6 0x177c2b8831d098e)) (q (w 0x25bc053826b027e 0x24d428c86bd0d72 0x25a429e865712d6 0x10841394323806a) (w 0xb3425e84c706d2 0x2c5418e813f0692 0x15044b589350ce2 0x25a428c85f512de))) (q (q (w 0x2044ba8a53006a 0x1eea166c961150e 0x11ec3b583ef0896 0xc8c16685a90c86) (w 0xb6c01a8a8712c6 0x15044b0808112ea 0x11ec1e0813e859b 0x29c01a896912c6)) (q (w 0x75426f43238c86 0xfdc1f785310a72 0xd242398368879b 0x25bc0538323027e) (w 0x20ec5298e910c86 0xd44b482db059a 0x206769808112ea 0xb3629e85711961)))))))) (q (q (q (q (q (q (q (w 0x170c4fb8da10765 0x32fc51c89f885b7 0xd9c54d432386da 0x10860dc8e128767) (w 0x11b616e83671605 0xe52239c2131a1d 0x2ee46fc849d89ae 0xb3c67c44b18dfa)) (q (w 0xd427b898089f3 0xee40fb84608a2b 0x145e2898c9288c3 0x1ea289c5131de5) (w 0x23d228dc0b919f2 0x75c2584523929a 0x14a627d8e268963 0xc20e4c4510391))) (q (q (w 0x141c3b540e981d2 0x14ae59680308a0f 0x141a29fc1cd1dc5 0x31dc309450787ee) (w 0x114c78045458bce 0xd5e1ab80308ac3 0xc20fec1fd0061 0x80c0184325864a)) (q (w 0xc6618c80308407 0xc217ac2f50061 0x279c01845639416 0x3b607680308b13) (w 0xc2072c0e50061 0x3ac01840e381c6 0x167e325803081d7 0xc22d1c64d0061)))) (q (q (q (w 0xc8401842f385e6 0x80610080308643 0xc218ac3150061 0xb9c1954317862e) (w 0xd6e173835a8657 0xc22e6ca190061 0x2a84018435386a6 0x181630280308bb7)) (q (w 0xc2305cc4b0061 0x30e4018461b992e 0x18b66c080308c57 0x35b2323cc330061) (w 0x2b74018464b85ce 0x1a0654180308c9b 0xc2078c2e701e1 0x1ed4018468597be))) (q (q (w 0x1a6659280308d27 0xc2069c2e701a5 0xcec01846a19c52 0x1aae1738e148677) (w 0xc2362ce4b0061 0x377c01846c794aa 0x1bb673080308dab 0xc2378c2e71dc9)) (q (w 0x87401846f79e7a 0x1c161738b62843b 0xc238fcbb10061 0xb9c0a1472192b6) (w 0xc65d280308287 0x2ea173c2e71481 0xd44be445588aa 0x12ac4b0473f930a))))) (q (q (q (q (w 0x1d960788d348ec7 0x1a3c4f4842504e5 0x281420e47698ce2 0x10763f087c70fb2) (w 0x9f23b6c0e71c05 0x18443b7833118ee 0x1f6c4fb87dd0d1a 0x338413687e10f8e)) (q (w 0x199420187d9140a 0x8c213ec6710c9e 0x5341888ba70496 0xcc61a68c8a8497) (w 0x30ea3b7c8c71885 0x1dee31582f50976 0x170c3bd833d15cd 0x29341db82f08ef7))) (q (q (w 0x170c4fb83fd1d16 0xd4c5c6833a85e3 0x1e2e36386f687fb 0x18bc1758a27086d) (w 0x1eb46d781f50c72 0xd242b882db0f86 0x4d43ae803e886f 0x18cc39180450e22)) (q (w 0x1ce417589ef10be 0x10dc0988b370fea 0x35c2e1839f057a 0x1d446d781f50a7a) (w 0x15c416d87ad0dea 0x18bc49b403f8692 0x4c62d8822c808b 0x2dec1058c99121d)))) (q (q (q (w 0x306c3e589710e3a 0xb141c18b390bba 0x275c47a89b5109a 0x31c40e589a6826b) (w 0x177460d87c30ef6 0x26144e083850262 0xcb417a81e916ce 0xcf41628135125e)) (q (w 0x31441a688730692 0x275c4da85c311ea 0x4d61a08a708263 0x1b42116c5111c15) (w 0x36ba02fc62900be 0xc3a15ec34f03ea 0x27dc2f8432d862e 0x2f343ea45f194c2))) (q (q (w 0x1b643ed462983ca 0x19c45d046f58cca 0xbec31e8ccc8ebb 0x1f8c3ec87451502) (w 0x3ac19082f48ef7 0x19ae76f866a8f1b 0xaca3c8c1d90d01 0x197c3bd42b389fa)) (q (w 0x386c2ae477b8426 0x1f643bd8a8106ba 0x1dee59188728abb 0x146a254c4a90315) (w 0x3f417f451b88ae 0x137c21447b58422 0x14ea1f7c3ef07ee 0xfc226fcbb31d3a)))))) (q (q (q (q (q (w 0x36423dbc0e701c2 0x26523ddc2dd068e 0x1ae635c86bd1a26 0x176a3e5c213156d) (w 0x13644cc8349064a 0xac016833d0316 0xec44bb47cd83aa 0x1f562a688190332)) (q (w 0x1ff62bd853d1251 0x26343fe86431331 0xc443289770c8a 0x3a444ca800901ce) (w 0x202601a898f0102 0x19144cc82391319 0x75440c88650c86 0x2654404814f0a9a))) (q (q (w 0x15360408e91064e 0x25dc058c3b10161 0x190c4cc8c1912c6 0x239c0a781d510ca) (w 0x23fc4cc48098a9a 0xcf41a3834910ca 0x1fb42e08bef1027 0xc9449086b9003e)) (q (w 0xd44c78809063e 0xc0c2a688e7003a 0x1e9470c89628607 0x19144c689cd0e6a) (w 0x39c018886512ee 0x153447383030192 0xc0e0048035131e 0xd741b68bd91335)))) (q (q (q (w 0xd244ca81b51976 0x344c4458db70d72 0x190c71d8c191332 0x206401680091172) (w 0x19144c6800b1826 0x1d447389630b06 0xb601a898f0606 0xb747158c9505d9)) (q (w 0x263449e89911b6e 0x27d460c88e70426 0x1c5c38a83c714c2 0x74161823f0f56) (w 0x2c609881900b6 0x258c2c18645131a 0x239c01689210426 0xd44c7830300ea))) (q (q (w 0x1f341a388648017 0x24846db87ed15ca 0x2634005831f064a 0xc0c03a864511ce) (w 0x2e01a898f003a 0x1e9411e802306b1 0x2fbc39a87ed1662 0x84c00f85c11026)) (q (w 0x50c4ca40238aee 0x24843218ae31a26 0x239c6db86b90046 0x26340058035131e) (w 0x22cc34888188047 0x1f5406485f10f86 0x2b8c4cc83490b86 0x2c01a898f0c86))))) (q (q (q (q (w 0x3a444ca83270102 0x25dc67984368017 0x17c4395873d1b12 0xd242e187d50192) (w 0x20429e893d1322 0x197c7488995064e 0x248416e8035131e 0x2b544cc400b8016)) (q (w 0x265c4c680230016 0xc42005c9971832 0x177c1358be30416 0xd444fc40238cae) (w 0x18e46a48044805b 0x1120a1c367023e 0x177c3a0811f0f62 0x2d6208fc36715da))) (q (q (w 0x301211ec9e3147a 0x84c61043038976 0x265c322800a86a3 0x1efc03e82ea8017) (w 0xf1e26082dd0692 0x10de0058aab1315 0x371c1ac802907bd 0xd7c22f402985ba)) (q (w 0x1cbc4fa8a8115d6 0x84c00f8bef0b96 0x3a40a743df8cbe 0x17c624b898a8a9b) (w 0x1eea348c6b311f1 0x34da07fc36501fe 0xc7c68b814d10ba 0x4c11788dd022a)))) (q (q (q (w 0x86e023821a8027 0xe5a35cc33f1dfd 0xa161608611050a 0x1eee1b68caf158d) (w 0x17823dfc94d11c9 0x9e42e382c106fa 0x2394322852284f3 0x148e1b58c7c86fb)) (q (w 0x178604280ed0315 0x23d213dc27b15c9 0x35c36447cd8f7e 0x2e5c50f83d88d93) (w 0x202624c88e88fab 0x195c2a28b8b0089 0x1f645028a810bbe 0x2b22a2c7e10f8e))) (q (q (w 0x187e64f861f084a 0xfb627584f107d9 0x204e4738cbd11c9 0x1f5601a83f70fa9) (w 0x213e575804313fd 0x1a42221c4431c3d 0x202c0ea84b10026 0x23dc25081991062)) (q (w 0x68c47188e50c86 0xdf401a88ed11d6 0x239440487bf11ea 0x2edc6fc401391c6) (w 0x4c47986bd1766 0x75456188e90faa 0x373424f883111ea 0x23944718ac311d2))))))) (q (q (q (q (q (q (w 0x36c60c40139026 0x18dc5828d708963 0x2d343c3846f0c7e 0x239447b82911832) (w 0x23ac0d1801310ae 0x23da0d1c64306fa 0x23940d184c90c86 0x2394258801310ae)) (q (w 0x4e3e6801310ae 0x25820d1c4d514c9 0x13d44584291892a 0x198c24f8f4e86fb) (w 0x11bc0b0896088df 0x374c069883c8963 0x19402f872681a7 0xd8c4b6405f85ee))) (q (q (w 0x2fc2f689ff0e1e 0x1632a82dd000a 0x2fe50684951465 0x377405f821f0015) (w 0x19416e8e088017 0x6c407f40bf85ee 0x1b44ab40ff8cc2 0xb14059801300e6)) (q (w 0x43c0bf406d8572 0xfdc1f9845880e7 0x2b41b584ec82ff 0x177c4fc87e70806) (w 0x27dc58687d9140a 0x2e7a10fc6710fb6 0x177c5408a05008a 0x100e6e1801287ef)))) (q (q (q (w 0x20f22f6caf31221 0xd2416d46378276 0x19863398a1a8c7f 0x11436b80470aad) (w 0x1a0c36c87230c6a 0x11e1a489f718ea 0x4c290c0670a41 0x32da2abc20b044a)) (q (w 0x3a4a348c6b509fa 0x17da387cf5709fa 0xd9c14c45f78aea 0x1efe663891e8f0f) (w 0xc2e18584c310e9 0x130e48f84891241 0xb923e6c4371e1d 0x25c0cb4395872a))) (q (q (w 0x2c4b1409789e2 0x20266ee8436832f 0x4a405c3471d69 0x3ca4430425d84ba) (w 0x20c665c8ccc9027 0x1a1242bc6811045 0x44c4ab485f822a 0x170420b487d8212)) (q (w 0x53c01787c890ff 0x2f744c248a59a6a 0x1be03780129153 0x22be01a8109116d) (w 0x20604087330025 0x2fda14ac2950e25 0x3a02389c115062e 0x1cce0d581a70136))))) (q (q (q (q (w 0x19b4212c425161d 0x22e631c8b2f116f 0x3cfa01ec03d189d 0x16444e048c1804e) (w 0x8841a948c78af6 0x236618a8c3d061a 0x224246eca050ed1 0x2faa471c8450c0a)) (q (w 0x181418b8889093e 0x306444c48e581d2 0xbdc30286d511ca 0x331448848e58d16) (w 0x1832473cc19109a 0x20fc288867b0782 0x1f64244853d1502 0x168c332883d1086))) (q (q (w 0x8c2306c6510706 0x1ebc0d582650136 0x1832474c3830a22 0x213447383151ca6) (w 0x238c4728ad31832 0x6b40de81b70386 0x238e60c884c8c1b 0xd5c0448ded0951)) (q (w 0x4ec42644a984d2 0x239660c813b907a 0x218c7228dff10c9 0x37fc44548e7862e) (w 0x239c0d888891c8a 0x6b413281fd0dda 0x2212473c077062e 0x1c7c0d681b10d02)))) (q (q (q (w 0x18144738bf7020e 0x23ae47281e5062e 0x87610e8c190ef5 0xfd416a82071b69) (w 0x87403b87c90fae 0x2fdc186810711d6 0x7944738a6b0e26 0x1c7c18b86050c1a)) (q (w 0x23643bd421d91ca 0x306472081150612 0x80403a878d028a 0x183618b81ad01d6) (w 0x1dee3f281b51109 0x1dec08380e30291 0xc5c30281ad0c1a 0x6c4403460d8e3e))) (q (q (w 0x79410e860d0376 0x1a6210ec8e50c0a 0xc5c13ac68504ea 0x2b0424988988c1b) (w 0x183408a888b1832 0x255a306c60505ee 0x1a0440b469990ae 0x1f3a38fc3170ab2)) (q (w 0x1c7c24488190d02 0x45418b8c190d32 0x1c7e0da81070222 0x23940d6821d0c1a) (w 0x239418b821d04ea 0x284028421d835a 0x14141c181ab0d26 0xbdc2108853137a)))))) (q (q (q (q (q (w 0x6e40d9868b035a 0x12244444051843a 0x62c204872084eb 0x6cc15684b88813) (w 0x2212156c051043a 0x1b1c111820301ca 0x28ac4e8831117ee 0x14415683150d26)) (q (w 0x262a028c21d0366 0x1a4c47489a71e2e 0x22341c18a010a56 0x14443388bd1036) (w 0x6cc0e081bf035a 0x652028c21d0372 0x2234090898b1832 0x1f2435a8b9a832b))) (q (q (w 0xe0c18a88d90b12 0x208c2448816855b 0xc6448744219032 0x14ae10e80510242) (w 0xab429586171671 0x14141c1811d022e 0x7040d98051032a 0x8740d984b9043a)) (q (w 0x21942458862832b 0x1440ca88530242 0x14610e81b30372 0x94414e8b5d10c1) (w 0x9e45bf82271cea 0x1f8438e89f70f8e 0x170c16287e30fb6 0x21c43298ead0806)))) (q (q (q (w 0x21cc434887510ca 0x154434581b910da 0x14140d488a10b46 0x1bdc00980351346) (w 0x89a0cac0510706 0x7b41cb8b7f04c6 0x2b9c3ab89f70f8e 0xb143f187db0fc2)) (q (w 0x194c20185c3069a 0x14b441f884b1052 0x21344218a69108e 0x168c34582f7032a) (w 0x268c28281a9031a 0xe0c37b8013006a 0x177459c419580a2 0x1f1c4bd8013044e))) (q (q (w 0x122432984030fc2 0xe0c28286f70b46 0x12ec1c283fc83db 0x1dfa10ec5c30d0e) (w 0x1fd43f8871d0f8e 0x25c42d88069043a 0x208c09889b50b86 0x22842d182c503da)) (q (w 0x1c8437b8013006a 0xe0c79985050352 0x275c244898280d3 0x6a40348131806a) (w 0xd40988c510a0a 0x1bdc54880130b46 0x268c28281a90706 0x1a4519896280d3))))) (q (q (q (q (w 0x4840ca8917037e 0x14401a81ad021a 0x226424b888a80d3 0x1a402880350366) (w 0x4c60288035122e 0x3a441688a50dd9 0x6b44508131062e 0x9a46a9413180a2)) (q (w 0xd4c01981831a06 0x2284074882d0dda 0x15b20f6c5a3062e 0x7b4093805500ae) (w 0x4c42f985d90d6a 0x1560348051035a 0x1a7c34d83290a69 0x1c84743859b0456))) (q (q (w 0x30c445086c701da 0x6b402a83150dee 0x15602885a3006a 0x29ac1a9828b05e9) (w 0xbd202bc3050702 0x20b41a98ded0066 0x5c060878b0b46 0x17f428086a8824f)) (q (w 0x16c2098c1871cde 0xd435385670d6a 0x4dc70e882a83db 0x13dc2808019113e) (w 0x4c41a985ff03da 0x1e2c02b8127060e 0x5c0608107018a 0x1442d181ad00aa)))) (q (q (q (w 0x6c4415401780d2 0x246c41440558372 0x6b438f405580aa 0x15e034801700aa) (w 0x22140dd8681100d 0x15c02a81ad0daa 0x15418b8947020e 0x14434582f7002e)) (q (w 0x17f4354401780d2 0xd4a02bc5e11986 0x4ea02bc05715d2 0x45402880350366) (w 0x29ac02b40c1802e 0x221409b80ed0952 0x154060882b10f6 0x45427e811b0246))) (q (q (w 0x1440d68069002e 0x22340d98840802f 0x454090805795a6 0x7042f889a680d3) (w 0x14400b8069006a 0x20fc24789d48183 0x15c0c680c1109a 0x14401a868b05ee)) (q (w 0x12d2060c01700d2 0x316c0c186c306f6 0x1bb431584dd0066 0x3a4416878b06a6) (w 0xc5c45081070b3e 0xd40d680c10c0a 0x5c03480510b46 0x1f5c0de801a8067))))))))) (q (q (q (q (q (q (q (q (w 0x6f40db885280d3 0x27540d888668183 0xbdc09586050182 0x31601980170d16) (w 0x49e7708eb71081 0x5e00b8033018a 0x49c00b8be50329 0x125c432403380aa)) (q (w 0x62c28b8cc280ab 0x1c840ac87c9011a 0x6a40d38b1306a6 0x8a4500850503ce) (w 0x221a046c3831e66 0x2264062c889093e 0x6b400b808d006a 0x222a046c0510366))) (q (q (w 0xd409d413184ea 0x2360198051011a 0x20f42448993107d 0x200c28983fd09a6) (w 0x213442086a10386 0x15c0d68171006a 0x1b0c2888cec8277 0x178426d89790912)) (q (w 0x2246df85630fae 0x70440d89a70a26 0xcec1a9813b037e 0x8a4500850b03ce) (w 0x23402b83831e66 0x5c01a81ad0066 0x3a40a4403380a2 0x2212046c31700af)))) (q (q (q (w 0x3ac071801b0362 0x251c04681490277 0x5c0198605062e 0x201a00bc1ad00a2) (w 0x214c44281bb00e2 0x6c03888048067 0x41c01981b1036a 0x6b40a48d35029e)) (q (w 0x3bc5d383108037 0xc5c0d6801b0276 0xce02683108037 0x53418b801b021a) (w 0x6c0868317035a 0xc424488b080a3 0xfd431483fb1832 0x3ac071864707e2))) (q (q (w 0x38ec09581e505ee 0x6e18b801b00a2 0x6c07483171c75 0x3a418b8b568063) (w 0x6d434c40518036 0x1562046c1ad1132 0x4c2077cae30912 0x3bc0388421036a)) (q (w 0x4440838c19011a 0xc418b8051022a 0x6b400d80e9029e 0x6dc442401b862e) (w 0x346c51240318fae 0x41c018868100a3 0xc5c0d6810d0222 0x6ec43340318036))))) (q (q (q (q (w 0x1a143768f451036 0x3ac0a28071005e 0x4ac0f28317035a 0x1f5a017c0310036) (w 0x3a40a280331696 0xc5c0a44033862e 0x1a2046c1ad0062 0x23407180699a5e)) (q (w 0xcc43381bb1036 0x6c18b81ad111a 0x3d12019c02f0062 0x3a407180c100d2) (w 0x2d5c017801b062e 0xbe18b80310066 0x6c40db805710cd 0xc5c00d8031005e))) (q (q (w 0xbe258801b835a 0x2142ed812f0305 0xce0268f108063 0x238a026cc19134d) (w 0x6c017804d0382 0x114c194815c809b 0x21467c8c35089a 0x1f2202bc0a101da)) (q (w 0x88415180570a36 0xc340508117023a 0x3b4018405786fe 0xc460c8e3c8063) (w 0xc602b88a106a6 0x15e44c81b31099 0x6c0d680311832 0x238a018c04d005e)))) (q (q (q (w 0x208a034c02f0036 0x23603481bf1832 0x232018c02f0062 0x22c788408d805e) (w 0xde458b804b1ca2 0x115c468809b1206 0x80c36289568183 0x30418780e386f2)) (q (w 0x234407140c191a2 0xe3c2e640e3861e 0x26d403680130aee 0xde42d1808918c2) (w 0x195c2ef830f06ba 0x445c2809b1382 0x277c06089d701c6 0x6cc60c889911a2))) (q (q (w 0x134018808d00d2 0xbe00b81ad005e 0xc643981b91099 0xbc0dc84ab10c1) (w 0x1b660c8030809b 0x13600d804d0c6d 0x1b2046c48717b9 0xbe00d802f009a)) (q (w 0x15400d8af3024d 0xbc18c80310372 0x17b4018404d8036 0x6c093802f0632) (w 0x344684031809a 0x1ec66185e0801b 0x240c05d844f0136 0x22422b82d306ae)))))) (q (q (q (q (q (w 0x1a2026c4ff0f5e 0x13440b88230946 0xc6400d81ad001a 0x6fc018802f062a) (w 0xd5c2f0400d80d2 0x255a026c733162e 0x339c1a985e10066 0x391c0268e510116)) (q (w 0xce22b831303a2 0x113c0d08e470311 0xd4c04482d31206 0x13622b837f06f2) (w 0x1342f08e3d0065 0x30d40458e508067 0x115c1a981810142 0x38f40ad84f880ab))) (q (q (w 0x391c72881d10146 0x61a036c45709ae 0x1b4019815901ca 0x23f4411804d00aa) (w 0xc640188069037e 0xce00681ad005e 0x3401988cb11a1 0x36034802f0632)) (q (w 0x361c1948ee70729 0x5c35f8031035a 0xbc18c859f001a 0x208c2558814801b) (w 0xc6403481bf001a 0x12ac4b2400d805e 0x7040068319134e 0x15a006c02f00d2)))) (q (q (q (w 0x3401783190962 0x1aec0d1400d8036 0x6e0e98912802f 0x3612017c3f301bd) (w 0x127c3cd40318d6a 0xfec52880338f2e 0x20bc1fa83f10f3a 0x1565548abc809b)) (q (w 0x145202bc6430835 0x19544ff40698d66 0x1ee11b820880db 0x1db204dc4d7077d) (w 0xd466e40a180e2 0x30632a884e8147 0x85a06fc1b31ac5 0x16d464f40e38bd6))) (q (q (w 0x3b632785ce81cb 0x962077c64f0fb9 0x37423041178b0e 0x49e0d88166823b) (w 0x298a097c5e7083d 0x19c471b41318692 0x51614d843c8277 0x8a0adc1ef03b9)) (q (w 0x35c27940238ae2 0x59e16e8b9882bb 0x19bc0c0c3270025 0x6862d48012832b) (w 0x4a0d1c2d10025 0x169c00941a983fa 0x7462ce8012837f 0x4a0eec5a10025))))) (q (q (q (q (w 0x93400941e785aa 0x7f6127801283db 0x4a101c2430025 0x1d4009407780ee) (w 0x806100801280eb 0x4a104c31b0025 0x8940094217862a 0x8861248012843b)) (q (w 0x4a111c2230025 0xa7c00942258642 0x8a61298012844f 0x4a115c25b0025) (w 0x8d4118401384ae 0x8de11a82d88463 0x16b2121c2350b61 0x8d403c4249846a))) (q (q (w 0x8d611a832a80f3 0x87a126c6570eb9 0x16d453c421f8cae 0x6040d08e58849f) (w 0x1e6c24c879684a3 0xcc4ab82510fae 0xf7c3be42538f92 0xc943e886450692)) (q (w 0xd43e9804d063e 0x95e129803312ae 0x1f2c5e684850f9d 0x1f4c35887bd04a6) (w 0x4ac01a81e50f36 0x95c33786bd0fae 0x13401989570f92 0x95e01989571832)))) (q (q (q (w 0x9660198c1912ad 0x96e3cb84870f35 0x2fbc3cd811d0fd9 0x96c21b8bcd05ba) (w 0x1df429e82590692 0x94c12b856f0b4a 0x255c01a81e50fa6 0x1343e4812b0066)) (q (w 0x1363cd817d0067 0xbe4171829d1171 0xd9c336879305fa 0x75c5fc417d8ce2) (w 0x1320f2c08503ce 0x94e10480750fbe 0x115212bc2091b39 0xd44dd425983ce))) (q (q (w 0xbc1de425b9396 0x21f408480850142 0x7ea017c1d300e6 0x1b3c08187090006) (w 0x383419f83450da6 0xbf410c82eb05da 0xb7432f82fb0d92 0x2ef2001c7390e8a)) (q (w 0xd941628de5147a 0x40e21f84e480e7 0x12ca131c4fb06f9 0x11ec07983b3035a) (w 0x366c2708af908fe 0xd432d8c1900ae 0x3c02640578d7a 0x1f5400cc019002a))))))) (q (q (q (q (q (q (w 0x9d635e86fb1766 0x9e64bb84ff1111 0x2da145c59112c5 0x266a024c0bb0092) (w 0x13214dc99901de 0xa766f1814d0222 0x12e14e804b0099 0x13214ec06f0099)) (q (w 0x360c7a5429f81c2 0x127c43142a38902 0xd1442442ad90c2 0x52442e829e85a3) (w 0x2f1414fc115029a 0x444083804c85ab 0x31e0af80c6820f 0x25e2088c21d04ad))) (q (q (w 0x30620afc965093e 0x1444d482d99536 0x1cec580865f06ca 0x10c40798bf11246) (w 0x360c69184270866 0xd44cf850d13e6 0xb62171ca5d111a 0x197c1b2814f035a)) (q (w 0x2fc449187b700ea 0x22f407981150226 0xb660c08035133e 0x248a176c3650abd) (w 0x6b41a482ed04ae 0x52c0a680c901d2 0x12041ec83e300de 0x60432189a905b2)))) (q (q (q (w 0xb8c6df8a5d111a 0xf6216cc0350a0e 0x45418f8481173a 0x19245f94305806a) (w 0x1d3c5788d8d133a 0x37943a089f51662 0xc1e01a899f0426 0x206c02880671949)) (q (w 0xd94109830703e6 0xb6416283051246 0x25944cf857b05c6 0x7ce52e888d006a) (w 0x267c0ca8b2b12f1 0x1ec401442d9806a 0x1d0453087a11662 0x6846f280298e7a))) (q (q (w 0xd44cf836505b2 0x4546c1830485b3 0x15d416c892305c7 0x30643588645133a) (w 0x297444681f3134a 0x7ce4b28035133e 0x363216ccc3f0461 0xd945ac8305947a)) (q (w 0xd741828de4860f 0x57c0f989a6860b 0x11d466641f396e6 0x19744fa8a8105fe) (w 0x3ec0b342ff8426 0x19cc2e287770e96 0x3ee1a486830d0e 0x2cca0adc35f02b5))))) (q (q (q (q (w 0x59e10983650336 0x1cba0cdc1f3147d 0x14f416e8bef05fe 0x45415141f38aee) (w 0x33cc0ad84728547 0x27d459882fb14b6 0xb7432f872f0e6a 0x2f9c4d3415b8426)) (q (w 0x36c26486f485f7 0x2c45bc42ff868e 0x219c4bc86431352 0x57c4d3819b12ca) (w 0xc560af89a71832 0x68418cc6b10329 0x25943fe89a50637 0x190c4cf899d1352))) (q (q (w 0x219c18a80350c8a 0x25e417d89790336 0x25e460c82fa8337 0xfa0cdcb730336) (w 0x82c659403f9aaa 0x28144068f5509c2 0x6aa17dc5df1502 0x379218ac47d0b7e)) (q (w 0x33ac40d43219062 0x29cc0e9832786da 0x3244e6832b90ce 0x66c4d5814b029a) (w 0x66c19589aa8677 0x34c464d86968657 0x3e475d4357940a 0x27dc502817c86f3)))) (q (q (q (w 0x1f8c3ed87d90e8a 0x267c2ba896482fb 0x2de40af89a7006a 0x269a1bdc15f134e) (w 0x6521bec15f1a22 0x67a1bfc6b70342 0x4fc2e183dd07c2 0x6fc4b2899d0a7a)) (q (w 0x181c2ef86c1032a 0x26ac33e8035133e 0x1e14491413f8336 0xf144c58c191a52) (w 0x267c0cd89ab0782 0x3d244914195806a 0x3024336835d06da 0x65450e87b10ffe))) (q (q (w 0x19c401a899f0cae 0xf8a0cac19b1356 0x348c12b8d29085e 0x3b64576419f806a) (w 0x17a415c822b0416 0x1fac4c5819f1246 0x195c4a08c1912f2 0x66c4d58035133e)) (q (w 0x4fc4d281a1151a 0x57c4d3837b06fa 0x248c2708af4827f 0x15544c5819f08f6) (w 0x306409f83c1078a 0xd44cf853d032a 0xdf40cd89ab0ce2 0x2de40af89a706f6)))))) (q (q (q (q (q (w 0x4fe4b2815f134e 0x4543ab87390675 0x1fac70c898b0f52 0x19144ce897912ca) (w 0xc7c09f8035133e 0x38620cac15f134e 0x30620dfc1f11e32 0x6560af89a7032a)) (q (w 0x3a40d688df10cd 0x66c4d5814b029a 0x269c19281951246 0x219a12bc37d02be) (w 0xe6426481ad0a9a 0x27d44fb874f17fa 0x95c07982f90e7a 0x84c0cd89ab06ce))) (q (q (w 0xd44cf81951246 0x57c4d38325027e 0x2db4195425786fa 0x3a40a5814f01e6) (w 0x66c4d5836710ce 0x267c0ca89230426 0x269c192813f006a 0x95c4bc432582be)) (q (w 0x95e1be8325069a 0x2cdc140840b0c3d 0x1fd44008bd70e9e 0x132c56d8ab313ea) (w 0xd2416e8de504ce 0xd442f585df04ae 0x65449183670426 0xdec1be8671027e)))) (q (q (q (w 0x267c32b89a11282 0x26ac0af89a7006a 0x80417a413f8336 0x7a4009415f81d6) (w 0x29b434740138416 0x4fe09f8b72832b 0x190c5028d9b1351 0x26ac109823f0e2a)) (q (w 0x160c09f805b0336 0x8064b28035133e 0x269c100885d1245 0x259440d849f0586) (w 0x13845b9806f00d6 0x8064bc813f188e 0x143a12bc0350809 0x248c1388051021e))) (q (q (w 0x206c2c182c304ae 0x267c026807100ea 0x127c4d38035115e 0x16c0cd89ab12ca) (w 0x1461008979027e 0x1f7c18782ab0461 0x14459d411b8236 0x4fe51f805192f2)) (q (w 0x5240a6806f1c45 0x8c603a814e8403 0xe443d9871d15dd 0x84c1198f1d076a) (w 0x24fa119c3c50b06 0x7442b542578322 0x1c1c0e24267843a 0x30220e2c34d0682))))) (q (q (q (q (w 0x2aba155c36b0bd6 0x47a030c06103de 0x152208fc57d0426 0x2e440fac5cb03ea) (w 0x62192c34f0b96 0x308a195c4d5099e 0x103c408433b89f6 0x1d7c298800f12a6)) (q (w 0x26c40808d191a46 0x3e27e84150656 0x6ba1a7c44b0799 0x157417c83c101e6) (w 0x1f8c3a284fd0426 0xdae2258018835f 0x1321bdcbb30031 0xe06037837d80ea))) (q (q (w 0xc421c1c9e50335 0x48e10b82230246 0x1d40af828704b9 0x16ac0b5862d009a) (w 0x9a40d485a30dda 0x1814389885f0246 0x273a091c2251142 0x86405f416b99fa)) (q (w 0x2fe3288b5906ca 0x88e27e86af011d 0x14da1c2c2091bfd 0x1e0c1ff84d90856) (w 0xaba1c7c4fd0d5e 0x25cc3c183ff0862 0xf2a1cac48912c6 0xa346ae80470b8a)))) (q (q (q (w 0xf9c679846b18ea 0xe041c2891d05ba 0x1984486852f03aa 0xe545a3834910c2) (w 0x1d1439c89f71502 0x19943f187db0fb2 0x25a44b789630ca2 0x198c24f893512d6)) (q (w 0x11e1c184891a9e 0x53a111c2230a59 0x3a40ea8dd506fa 0x27c1724395844a) (w 0x27e02480b90116 0x27c229844d05c9 0x234c68c8886813f 0xe540918861123a))) (q (q (w 0x353c331852f0a0e 0x11c258896309fa 0x2e624f83830912 0x14bc11183951815) (w 0x258c05c84b109fa 0xe0c2448047093e 0x2e61b28888808f 0xb96079810f00da)) (q (w 0x6b40e780b9127d 0x22fc06482e5028e 0x14bc1c08d23123e 0x19943f1874509fa) (w 0x19446a784b10173 0x296440b42e592fa 0xe3c1ae81ad03ae 0xd1c4c388631362)))))))) (q (q (q (q (q (q (w 0x260c6a782e50692 0x2222172c97d0ca2 0x218c48f88d31a32 0x14bc28383950246) (w 0xb9427e8d4f0cc6 0x48e2588383008e 0x14bc111839511f5 0xb9409184b109fa)) (q (w 0x11e6ee80470706 0x1a22091c1c90031 0x1ad42fc85d50656 0x9dc19c8d4c8447) (w 0x5c11185fb0032 0x88e4d883ff0bf2 0x62172c4d70031 0x141c1a781d50df6))) (q (q (w 0x12c21a7c4fd0d6a 0x1ad408543bf9a46 0x37741c18047078b 0x66e24d819a808f) (w 0x8a21e6c1d50a99 0x10e2114c309054a 0x81c2b3856b07aa 0x3e357800e854b)) (q (w 0x2ca184c365112d 0x205458e80850572 0x27d40d681b50e9e 0x376c0368a9b055a) (w 0x43c4438c27054a 0x7445148be501e6 0x19542978381008e 0xf661a4891d05ba)))) (q (q (q (w 0x259c33282db0fb5 0x19541a483d915c2 0x3c4b7891d12e6 0x198c486849f0202) (w 0x37741c184fd008e 0xefe27e83be85b7 0xb6e6ee838305b6 0x37721ecc4510031)) (q (w 0xb6c0cd83dd8d22 0x4141c042db808e 0x167c19a4105829e 0x14bc1ca43df85b6) (w 0x1dd448e439589fa 0x198c48683e3893e 0x368c44343f18336 0xe5468c82ad184e))) (q (q (w 0x168c570890d093e 0xf7c1f882f70caa 0x37740cd82db0cc6 0xb6e0cd804707ba) (w 0xb6c1cac9e512f1 0xd242c880b887bf 0x2e61ef82db12c2 0x261a1f9c3bf1bb9)) (q (w 0x11c258800f0172 0xfcc48f86551306 0xf746ee82db07be 0x30da05cc04707be) (w 0xf76308860f0572 0x4021f9c3f307bd 0x11bc1fac2250f22 0x1f843e388b3102e))))) (q (q (q (q (w 0x16442d1866512f6 0x13f42cf8961130e 0x19541ef89830172 0x377416d83f3123e) (w 0xb6c34883948173 0x11e6ee80470172 0xc0205cce191249 0x43c44842db98b2)) (q (w 0x363406483650292 0x75463d89c307ce 0x249c11a8e8f10d6 0xc064df86630eea) (w 0x21121efc3e30335 0x1d1439c82db0602 0x195433287e30eae 0x128c023859307e2))) (q (q (w 0x127c4b7819b09fa 0x74c67242db9bba 0x1b41bc84ca8603 0x1ed45ac8365041a) (w 0x1b632a82dd0e8a 0x8d442d8d27101d 0x22ec46482ac86f3 0x241c08a8ab10032)) (q (w 0x634162849f123a 0x1b21f1c047066a 0x1f8c3ed89f702d6 0x11c1f186551b86) (w 0x5ae00e812b0e36 0x22021f1cd191135 0x17c61343f39a32 0x132c067835f06c6)))) (q (q (q (w 0x1f8c3ac88bf0e3a 0x224c6e182c50692 0x1dd41f98d190caa 0x40400e816b07c6) (w 0x66c27e82db001e 0x17e0b080470b26 0x24220b5cc15008d 0x128c425405f80be)) (q (w 0x17e02f8ddc85b7 0x12d42fe83390d51 0x13f420481831986 0x1aa2004c0850012) (w 0x241a985ff0562 0x14bc27e8071010a 0xf3c661400981d6 0xcf40798d7708fa))) (q (q (w 0xd9443786a303fe 0x245f68c45003a 0x84c66f847e80e3 0x7fa0c1c969184e) (w 0x19541b283c910de 0x1d140c142b181e6 0x1c427e818d0fc6 0x3a46ea87c9093e)) (q (w 0x1d5c3ba852f09fa 0x1f843e387e30e8a 0x164c1ef86550cca 0x167c296818d008e) (w 0x1c602f88a10336 0x127c1568c0d11a5 0x164c2cf80710307 0x1c61ef805f008e)))))) (q (q (q (q (w 0x60a19cc05f0b3d 0x1c419c81d50b26 0x1c61ef819b008e 0x13f424f8a03110d) (w 0x1c60b080710336 0xb6a0b0c6031041 0x60e038819b0eea 0x3cc087830905f1)) (q (w 0xb6c10984fd08fe 0x160433287e30e8a 0x582184c655137e 0x2f9408788970012) (w 0x4040b588a103aa 0x60c496830909fa 0x11c02f80710336 0x586087853e8013))) (q (q (w 0x20840b088d3112d 0x24438834d0752 0x276427e810101d6 0x19943f187570b3e) (w 0x24b432a805f02d6 0x11c0cd80710306 0x266ee807105b6 0x1dd448f405f872a)) (q (w 0x1c6258805f0012 0x7468c806d1111 0x13f449c897f0202 0x164c33287e300be) (w 0x195402380091306 0x186a0b5c4b100e2 0x2f920c1c16b0012 0xac400d42db821e)))) (q (w 0x297c6ea8033003a 0x205c6d181d910c6 0xb6c444860306ca 0x17c27e85930a5e) (w 0x1f8c3a2875702d6 0x60c6e187e10f8e 0x244c180710caa 0x33808e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,39553070139976034612785375034876251129868921847832),(2,51510039270701649893425175606079954963),(3,3456776133339973017135667135255494038388785156),(4,140203839660117),(5,139103322161225),(6,12281348129),(7,77078356133924826183819417),(9,8560081958505124519973),(10,119860593524871),(11,1139543211977056444),(12,14631420108),(13,707149264204210309),(15,3984960646211910934569),(17,455617248347862558440222941285),(20,11474338740137988890665),(22,38388006967746293205024828),(23,344406966016780810838220261890705048346744),(24,9408924968811891450064),(25,1148549860804468857),(26,2040039),(27,114859316620756203868667949),(30,402943174017699983725922910143338999259172),(31,20771479608898945047860731481235390489),(32,86441664369572614550798343),(34,13208422760010325221414),(35,17113751592),(36,7674638256168252833927),(37,57430765657760713921413252),(38,9798992004),(40,15034146912),(42,1245281),(43,945861454538645612339241869352),(44,1030031097134276649949784752159),(46,89464348038143194538647559),(48,257509664014224383753630941189),(50,1491011),(52,1148554810285105371),(54,8782582971909649793328207500664836),(55,84121834545192),(57,34155954870271862334890015),(58,84121834528808),(59,84122371432488),(60,648593671881523241),(61,8302030241950000717958),(62,1391682112235208764),(63,38387453520386983515840553),(64,616562146253667680506291388469),(65,2150158270771006118234128973406212),(67,136901479833684),(70,1121496918368264216),(71,1153061707776245975),(73,1153060607929073883),(75,708140088780875086135868735505),(76,370272078236985594391291418254612587675654),(77,1013431975707648145),(79,4868335443787030466444542472159367),(80,7231862353554964619397),(81,9445881520549575508174),(83,138555177050236),(86,1720444884563640379),(88,37782658488106155097006109),(92,7221102374567834008921491200450601),(95,3568541233077613930667585919190540994719506450),(96,11437526295343385714695),(98,10604191774),(99,842259452048605331),(105,85772107948053),(111,1441182120549802009),(113,38387896246749454301323311),(114,277331515718263861816842534956),(116,86321931657268),(117,84122639835188),(118,4686036011203349512284),(119,4686036011203349512252),(120,85771907293237),(125,284361177856539911402049558135943037685206432252002308),(127,391843407708020765),(128,1080985970789261444),(129,106389641527147772424486943),(130,55616491376532992619085864),(131,100615582834820),(133,1153061707776270551),(136,1040449723704746024),(139,126035128889805807785943100),(140,999917325649174660),(141,69521167556555819269013545),(142,31435797993682744155455493),(143,4685981958108659228713),(145,9335137992517187485902),(146,9372026980913873797318),(147,4686017987455299608605),(150,4686036006801745813524),(151,314474553079813667132507963450),(152,38388006967723750129573908),(153,125351037247561),(154,1842040974185308206),(155,86871082541081),(156,1441184868859060241),(157,115464222261430140369600559),(158,86867123093529),(159,1835104),(161,4685968447862754172966),(162,34155991763769904955973664),(173,765081100343942785382335553577),(174,51509978373950099690528759772688326662),(175,6936804518167793008680),(176,7932816108158431928453),(178,13577312605488242360361),(179,34155954825238614974472223),(180,9445746397715937599641),(182,4503234731599910820776388678795406),(185,968387732626989209),(186,940927521831035338323241902109),(188,9445818456959310045329),(189,136901614297128),(190,7646782895129944035435735413088278),(191,131956093886608),(192,136901614051368),(194,4686036005152478371862),(202,38387896309803694757904416),(203,139103322161238),(204,37783101291044111924101137),(205,140202765918293),(206,11474257652804707852313),(207,1121514516997414952),(208,136905372803112),(209,97318390079528),(212,95118829191208),(215,62645062229640125383686083987034791977),(223,255046176606008894308208680980),(226,20771337607260222950027690909901193232),(228,1139543211977195725),(232,128108608659496),(237,131948912238665),(238,132506789404712),(239,86867928752158),(240,9445881507354093740192),(241,9445818456958974550161),(242,72846082373759442292351016),(243,132503030603816),(245,119687567112829833253822501),(246,101716704960552),(249,31133566489225747199598633),(250,107599010100150317097590829),(252,10773132750418941878276),(253,10773348923201055662084),(254,128105521225768),(255,6287839163020111044943508718927876),(256,554652754091217888948104462376),(257,101716705206312),(258,309519165702320281748706156561),(259,113260906135695),(260,101717107744808),(266,1148557009174143198),(267,101717106917416),(269,262464748901864310168371920935),(270,127005875298344),(271,7646782895129759540974500199456834),(272,101716033871912),(273,77078356138425126604996770),(274,101715093651496),(275,136901613223976),(276,3874408231249658874001166062125096),(277,8560118009300832550952),(278,1148536115768320153),(279,4686036006804967055413),(280,6789122479188067000360),(281,31133566489232894025179177),(282,1116994424627699753),(283,1080961229026328617),(284,4612194980715517157393),(286,35665525535647524913930269),(289,1117024664621449257),(290,114859316629765052390809620),(291,11363649245956354228265),(292,1080992019110461481),(293,576949578330841122805711577238),(294,63473212974265539158703144723340951583),(295,34894767858756870447681648983888226573354873077804),(296,1121528813467148328),(297,64986515060298955814387752),(298,38388006963242140734758953),(299,299617156656091301471316074519),(300,72845344517507293060857896),(301,8053940326),(302,8560118009300698333224),(303,628946084324630586615332479116),(305,9150598493086072537208),(307,1040457421293019176),(309,13245334270803194994789),(310,4686036011203483729982),(312,314468205850073573737623715848),(313,2150173131189928875084353894891550),(314,9187564039927511048352),(315,102266259734690),(316,1013432517476909086),(317,11363464595622852960301),(318,2576175541247758991868556340953154),(319,111225861386506744732450857),(320,14020966716627682312237),(321,11363685274753373151252),(322,111232981829720296198225965),(324,75263896975367770275749929),(325,963836848294928470),(326,1711436585126035509),(327,118207567437959),(328,5839159321),(330,252559717098202302111119622148),(331,1072164276793168497290850508841),(332,933445177628180501812059029557),(333,628949710179360359769969442876),(334,689131016531509288),(335,64986552030352146531819652),(336,130870278536229392593764366),(337,8486470652292232568985),(338,8560329699926480240783),(339,515045321926098099812703469702),(340,131948912238617),(341,14093884498194169913391),(342,10469974044),(343,140202833797318),(345,9445881507353758130336),(346,963856090553565245),(347,7010555477762455486575),(350,4612194981816908029997),(355,4686035991407039340573),(357,980482362844958496335333695519),(358,37783101291044113199169589),(359,1085469776657268881),(360,1441214007326711853),(362,64986552030352146531819670),(363,30528070449160314058833961),(364,8486502191232848289833),(368,3991994022093203360272889059534160422334963716),(369,136903627563161),(370,1013431426824650909),(371,614073271513988318780764332085),(374,2213857015963857444884),(375,20771662180297450013018200686637498397),(376,4649875533854591027643909413584288548213080108),(377,12416491572),(378,846777896022474804),(380,1396149973036613654),(381,68625756456078315395662742737931534439),(383,37783396506504935760109597),(384,66498484090637877402304657),(385,1153045206041075745),(386,57730820081580356913242153),(387,309520677302235588063108841503),(389,138548934877277),(394,69521425950588288814538902),(395,101717107744820),(396,9408961006405808234536),(397,1148554810351624232),(398,2576175538829649066693219435855944),(400,257522661627091298389806456873),(401,38388006967746290453307417),(402,37783433336941040000999469),(403,96722330359103527628120095),(404,1080987620459790493),(405,139103322218702),(406,855784544783220788),(408,37783101313557160110850077),(409,130870721258093759498174490),(410,138546787590229),(411,614073270296354555387726503958),(413,9445818456959310553295),(423,631425591254546256988346753177),(424,38387896273771601955577897),(426,1139514621251829917),(427,1022603457747123634779745738814),(428,13134545706772720951337),(429,1135011022429847605),(432,1819524075560099884),(436,38388006967746293205286972),(437,1085491219885859020),(439,15385156547615750807578),(441,8412728730129971986462),(443,633901772974222031898284630069),(444,41209759664067315555034271928505565200),(445,77380144799409572540940448),(446,689131016531525672),(447,1139547611096883240),(448,84122438541352),(449,17114595449),(450,7932924198398114988072),(451,9408960997608574607513),(452,628940642055373859503874424974),(453,139650796011678),(454,131948912123929),(455,631425893449107672498221351069),(458,15033376852),(461,314474553079768622890031177759),(464,9335137996365679403184),(465,4685936917164583174191),(466,262474421489161483201370275844),(467,93394205601241306692567093),(468,1441220602986995729),(469,15302434948),(470,77380107905922524633079953),(471,107599010100150317097787465),(473,38388006990237899841339414),(474,255046176163273525740431646761),(477,11953868503918762827780),(478,15302492357),(479,1148541614467506297),(481,108203214796074095909396553),(482,1148550411567505623),(483,314474552489405253586629599256),(485,279808000370424893023302664236),(486,8301863581822665949236),(488,999917328669024391),(489,21104030033901339282340340698035241020),(491,123151745359897),(492,1085491219885859022),(493,943345977305908542641271349321),(494,7464322918785112699623181562773608),(498,136903560454228),(499,1387177408398270484),(500,47152719159951254069256209),(501,16107880560),(502,123315119551120690450546719),(503,9445867996554338762908),(504,1148536110600331318),(505,8302003207155009110046),(506,594279229125658581611953160232),(507,124826276857169123924754470),(508,38388006967745190941876272),(514,1035946124077375622),(515,1711436586065436741),(518,16912449657),(520,172884213875458018691234231915361341915180),(521,4686035992507154948113),(526,933445177628180507861923258416),(530,33854018585813373099032620),(532,1153045214430617760),(534,7637744768020833730696),(538,421971238626584755520611895132466763333638),(539,117658012811350),(545,2515298597341651348065471051612188),(547,13577312604388730871825),(557,1945624866401779772),(559,886396201694690895436865437737),(562,9445872500153832145056),(566,4685743240939995136020),(567,10201538633),(571,8377269068681075484414153811632150),(572,4686035995257209094175),(577,93699942342885268139728949),(584,4612217475622701891606),(590,1153045213423575185),(598,2287662006658413101076),(600,1245305),(603,1004404982089474194),(607,38388006936194704312893469),(609,117659958976566),(613,130870573684141169553350697),(614,2515281263158786803703400460992540),(623,5192923331156999191128259740041336),(630,2576128491667288936085707345477676),(631,95043462122083156992642803124510361613875886202003480),(641,68010194853064910488985750),(643,140203169374423),(644,120410952949913),(647,1035946122466738310),(656,31434764813860839572635665),(657,1720444884227964975),(658,5940396592167553302576),(660,9187564039927376830671),(662,2064508),(663,1148541614467260563),(673,1022575349041126888143673770021),(674,113945944480637461352546351),(677,13134536697924534214661),(679,107599010140684363212816420),(683,571983612667773991404710395921),(688,1013429776952729684),(690,4686017987454964064273),(719,2072628),(721,1876020),(727,8486470635797477507220),(729,7010591510957521100953),(732,7181353014),(734,38388006967746290587762736),(735,15436669071),(742,8322482228),(744,37480722248663321169739820),(747,16643694617),(748,1148550411634614491),(753,569519521387291336055482212502),(756,314474552710761668426156384304),(759,2555860942180513008015369606545454),(762,16711123040),(763,13134568225872584286281),(768,1080995317645164735),(769,4464580470438279503889),(773,968361341596360756),(780,140202162659535),(781,8322187316),(782,1035947775090065607),(784,32702415023542671729326757736682564768141433520132),(786,107598235323386772274356229),(799,126035128889807458127224885),(800,72845344589573134576918664),(805,138551150108725),(806,7932928701997742448692),(816,1711436583985127484),(819,89464237222577361335427080),(820,4612140932570307436576),(821,8322211925),(822,1720444884832075831),(828,207990550695162275771933974549),(829,999917328065290399),(832,6789122479187865673780),(838,933445177517486532621052477519),(840,1148550411634614487),(842,4685968442362444513312),(843,124826276857169123924820030),(846,13577312604388730732585),(849,1441214007326769193),(853,8855121764102300934165),(854,1157564208629399648),(860,169328750534676),(868,6287839156976330528628998995689493),(869,1787965337157812228),(870,139654687866980),(871,1751958533056086060),(872,1823994134176776196),(875,14647097636781151133702),(876,15385147558008749203476),(877,35665525535645875243835414),(878,1720444885033213983),(879,3514653),(880,4686036011203080978492),(881,38388006967746290587762729),(882,886458763716739102561779728391),(883,3318031),(884,3481873),(885,3547409),(887,1744450650623841049373604325670916),(888,702608275946250261),(889,16979525716),(892,38386863030895450473570324),(893,1153045214564819104),(894,9445746393866841620625),(895,3547421),(896,3383583),(897,1117020816129425449),(898,623988277066311086771828523061),(901,3252517),(902,51177306242105847302383458256748167174),(903,9408960997608574673079),(904,3252519),(908,3449129),(909,548888),(910,3547433),(913,1783483730447679532),(914,126035017979635242799349786),(915,1819512527466643500),(916,1842030525603495980),(917,563009332619681812),(918,4685981958111477760031),(920,1121500773102117017),(924,3547445),(927,8053899348),(930,3547447),(931,9187491959239500570760),(932,1315858311891326248772165446524498745701367829),(933,14942340130748496445506),(934,9445746390018416697501),(939,3547457),(940,13909408043656387338281),(941,9408924968811555397777),(943,1153060607929049303),(945,8120860697),(946,6789122480837670002741),(947,1085494519158989007),(948,4259615217133325877717608864581077478777798686),(949,126458737123534),(951,309519165370220336678976094228),(952,10920940906132227260433),(953,126035018231857714196570165),(954,1148541614467506329),(956,4817127040285854007762667425721030200919236614),(963,933445177628180501812058972213),(964,572025878662783007),(967,8301863581822666064020),(969,1711436586065633325),(970,136899399024664),(971,80273342496840),(972,3514721),(976,3416421),(977,3449189),(978,3481957),(979,1711436585125765173),(981,31133566412661804285370376),(987,7563894739682481840262),(988,6510272596),(989,38387896309794898530533407),(991,1135007168165814326),(995,3481969),(996,131951194325124),(997,38388006922706995309355049),(998,117655797940309),(1002,136904298946775),(1011,14093884498193834369118),(1013,15033098325),(1014,93393320049403090404974596),(1019,3137845),(1020,4464643547772372779040),(1022,309519165776233371479642120221),(1028,14362550358),(1029,38386863039902649795452948),(1033,1026906485068472348),(1039,4686036011203080994878),(1049,860284847150874779),(1051,1148550411231920335),(1052,138548934582325),(1066,125352446599209),(1068,126035128867289459990233148),(1071,968374536943902772),(1084,9482774990001538523286),(1086,9150553418602596302968),(1087,8117504253867792105581),(1098,262474118076930293647676858374),(1104,163),(1105,2211017883516157902312198535028742),(1107,126034354072509867188887588),(1108,100613367693336),(1109,9445746393866707402911),(1110,51177427936563469212387987541813526534),(1111,136903627317395),(1112,1117012568181407864),(1113,13577366650332836864017),(1114,38388006967746293205008432),(1115,63473212966840619965446290012455157804),(1117,8301958157964865118341),(1120,25388807397082652425232390),(1121,563017030140674077),(1122,1441214007192264721),(1123,1117019159009239113),(1126,671075930386694168),(1127,4686017987455769378847),(1130,4686035991408582983709),(1131,517249969381982002508503476739809894318124),(1133,11953868503918762827785),(1134,4605276767710550536411412497807127082120495134),(1136,114861087508177387602190381),(1144,61147003104702867452716371966354128924),(1152,4612235513110284541984),(1154,1044962121572868231),(1155,8523409190181364228249),(1157,136349643374677),(1158,16644243541),(1162,933473892936837314568285249577),(1164,25691887514813037763829777),(1173,8818115676067049373728),(1183,4464643547772507095072),(1186,1148557009375469775),(1189,991319),(1191,255046176679795867854066466838),(1196,4464621029773900242961),(1199,1144039658134085701),(1240,1148557008301646014),(1252,1013428126947205273),(1254,11363649242107258052628),(1265,1441184869798633501),(1266,991329),(1268,14093884498194169839678),(1269,14093884498192558907423),(1270,262474118076966323544475885574),(1272,11363577188362450542617),(1274,3383607),(1275,3416445),(1277,544759509646406076895413289100),(1278,1860056471401062422),(1282,3383679),(1284,4686035995259021262879),(1291,9445881516150522241184),(1295,123709756727431),(1296,3121473),(1297,4612235504314862706717),(1300,1148545463832207567),(1301,1148519072331456662),(1303,30527664611779644701933609),(1304,25691961310803129731907613),(1305,117653516132377),(1307,1720444884831944759),(1309,139650191056927),(1314,1396185707164614694),(1316,136349643374665),(1317,37783470270965980770877486),(1318,262470492037476332793191841836),(1319,2576175536713622981926657091674158),(1321,16710697012),(1323,101167351906367),(1326,140202162249881),(1327,689132662241525788),(1328,3416373),(1331,1441220604396478496),(1333,1148522920622260386),(1334,210560637861920),(1337,725163659088871452),(1339,3449209),(1341,1144039658134380649),(1342,1026907584580100126),(1343,4686036011203685048382),(1344,3383655),(1346,16979525732),(1348,76473450434700799683182664),(1349,9445881507353287975065),(1351,127243279797535159286792200),(1354,7932829615108083712095),(1355,8302025743298712887456),(1356,703187724824897537175839735820),(1357,37783285573811974187515926),(1358,37783285542285676277661727),(1359,85767611449369),(1361,1391681012522254396),(1362,37783433282875301464145940),(1364,794649),(1366,16912449633),(1369,38388006873147058443141158),(1370,9445881507353287975057),(1371,4686035998005652791334),(1372,38387896201687066527186975),(1373,12214607926),(1374,10201341976),(1375,4685743240939793858592),(1378,4686035995257343541280),(1379,1441221703773716511),(1381,14905446623357811671084),(1382,794711),(1383,37783433282875301464260644),(1388,945856316234855744563084771390),(1391,139650191532151),(1392,131956697145449),(1394,1387141674270367780),(1398,1396185707164639270),(1400,10920981453922841731110),(1401,123709488029855),(1405,11363757346091440709657),(1406,8855464076159572877366),(1407,8855477605104289464452),(1409,2287666510258040471572),(1411,8117414155484079988869),(1412,4612235516959716245536),(1413,4612235516959112167456),(1414,1711436586065731629),(1415,33854018585804027250196524),(1416,309517654471344368206515503124),(1418,1080989263283986504),(1421,131948912320585),(1422,1441220604396478512),(1427,1391682107537244198),(1428,79172421296209),(1431,1720444882952634419),(1432,3481897),(1434,4686035995257209282592),(1435,1711436586065690677),(1438,38387195256953955764576297),(1441,62870636653085369849487502),(1442,126035128835757662777286697),(1443,1878069769794920477),(1444,100060457517081),(1448,14020088513050473963580),(1452,11437512780696078565407),(1453,2287666510258040504352),(1455,14020097521898996146268),(1456,14093884498194169839647),(1458,1441205211099373585),(1463,2287643989510319243286),(1466,139646433042457),(1467,17046683673),(1470,1035927977974374454),(1473,1657391190910001193),(1475,314470926191642825358326612016),(1479,3121509),(1481,12215058486),(1482,127008694264015),(1486,109413756493959),(1492,125352446664809),(1493,1035913684323213340),(1494,1080950780108546078),(1495,9445746393866908729503),(1497,9445818456958974943392),(1498,100065759371318),(1504,1387155418434150425),(1505,309521885896220996390659399721),(1506,828750302635278469),(1509,126451958226985),(1511,127558852092039),(1512,309521886228293921513503588400),(1513,4685743240939995267094),(1517,1153045214563803169),(1518,136901479268376),(1522,140202833797270),(1524,117657945514070),(1526,131951059410985),(1527,11363649245956488470569),(1529,138555176222816),(1530,1026920778719633462),(1533,1121528257000087624),(1534,1711437685778513980),(1535,4686036004052832346137),(1539,309519165702405850142901272593),(1540,14093884498194169970750),(1543,140754602934335),(1544,93701196901639459355156502),(1546,131949516365865),(1547,1148519072331456665),(1548,2039860),(1550,125352446599252),(1551,1080989263015518292),(1556,1135032458745421929),(1558,9408979012007419895968),(1559,1387137825308483604),(1568,9408960997608909955229),(1569,1441214007192395808),(1571,122060220211335),(1578,122060220588191),(1580,14899929111),(1583,123709487833235),(1585,14093884494344268242975),(1587,8302025743298712567953),(1588,13135216812939207835715),(1596,15436030054),(1597,16980426854),(1599,1603340298196131876),(1602,4464643552723396763715),(1603,11363757328498919055401),(1604,13134550210374026240036),(1607,1441221708136013856),(1617,15385147558008749203492),(1620,9150553435095270621214),(1623,11843381719552337100862),(1624,309519165813126866775161995317),(1626,38386863030895451614470164),(1631,1441221703773708313),(1636,127008022642823),(1641,1441184868859109393),(1642,16643981409),(1645,16711950460),(1649,9150292209824074612856),(1653,1441185968370737169),(1657,1396172513025081391),(1658,131948912222233),(1662,208915598762037),(1663,131956428636233),(1666,314474553079800153585719410768),(1668,9482765964655509372982),(1670,9371959419221404950654),(1676,123709487833241),(1678,1396185707164639254),(1680,2031713),(1681,122060220588185),(1682,6789122479188067098757),(1683,6789122481387425898629),(1685,16643981337),(1686,86867928850462),(1687,828749752879423623),(1689,16644243576),(1690,828750302635262087),(1693,1121496924274548889),(1695,14093884498192559169598),(1699,13134590746619634556964),(1702,1139534415481462938),(1703,131956831363177),(1704,314473646016437487651898409001),(1706,563012082606710825),(1707,13577312605488242302993),(1708,262463237744553761983627837444),(1709,999917328065290393),(1711,16711123041),(1712,1387141674270367764),(1714,8892344075504718553248),(1715,4686035991409052614685),(1717,1387137825643929620),(1723,66497856775238581711192197),(1727,4611965270744698748960),(1734,11806479219254102499369),(1735,127008492937423),(1739,14020088513050473963573),(1740,1013428127551135879),(1741,1720444885033271351),(1743,25691961333321128002977817),(1745,37783396506504934216425501),(1747,1441221703773904944),(1748,1148541614803345562),(1749,1153061706366836926),(1750,15435874401),(1751,37783101291044111051563044),(1753,1441185969176043549),(1754,72846082459332233862955144),(1756,4686022490505305563183),(1757,15301640289),(1761,1693419988264558633),(1762,122060220588179),(1768,139653412757623),(1769,85765463941141),(1770,8191322730618124664967),(1773,35665525535645875176710166),(1774,1753209),(1778,11437445230550093045801),(1779,123709756727446),(1780,309519165997544756919495245870),(1784,2150170654704944627616125928456236),(1787,7896134314484615553175),(1794,1441221702968401945),(1800,309517049676330112222436499502),(1803,8412399899736201928725),(1804,107598198429891477224464425),(1811,9187564039927511089359),(1813,1387164214124494893),(1814,1013398437112283152),(1827,9150598491985956544632),(1828,9150598490336890331256),(1831,9335137992517052792977),(1834,136347495620693),(1835,16643711061),(1843,7748791630851748451635522859499567),(1844,21103786620224270886010820349346758660),(1845,83568722878488),(1851,77380661411839072690700390),(1854,940927521757234839684985036850),(1857,71946493676245762537683182017566621702),(1858,17046683745),(1861,2535563671855448907461402672087084),(1862,38388006895682650913603639),(1863,1387155418165714973),(1868,38388006967746290453504048),(1871,14093884491596093440031),(1874,9371648620261259255829),(1875,6789108968389184987272),(1876,9150666049822886010953),(1882,38386863039906499495460884),(1888,9445746396615687774361),(1889,9445746396612265189471),(1892,38386863039906499495591956),(1893,4685743240939995267092),(1895,131956831232041),(1897,16710926408),(1902,614073875976916142143262736504),(1903,16979255381),(1908,126459139006569),(1910,1396198906136027189),(1911,126450683011097),(1921,4685981931720245878804),(1923,11437512780696078508057),(1924,25388475337673277540712452),(1929,594279229125681128751108456592),(1930,72846082648514208632062006),(1932,1607818055877165076),(1937,1441221702901375008),(1938,1144046255204147305),(1939,1080963974248079414),(1941,1144040757646008425),(1944,8302034753246813429905),(1946,125352446558295),(1947,1441249196060934199),(1948,1026943868463816800),(1949,1441221703773847599),(1953,10201342039),(1960,572010482547023901),(1966,16710926420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c202fc2c501bd 0x2f1402540338066 0xcc4a589768097 0x3462140098012) (w 0x1f8c3ab87590696 0x1c608a832c8067 0x66c35a84fd0d49 0x37e6ee835d0012)) (q (w 0x2402386911795 0x5ae023859712c6 0x321a0c1c0c90e09 0x24c09142b185ba) (w 0x24e27e86b5128a 0x1994319862f1cf9 0x1d4c53089f714ee 0x48e1a483970ea2))) (q (q (w 0xcd216dc3f11bb9 0x1d5c1cb833d0446 0xb6c32a86650fc6 0x66c00488a101be) (w 0x21ac1a784b08613 0x88c184834d0d22 0x2435a88a1035e 0x1f8c3ab8397067a)) (q (w 0x66c16d86550cca 0x37e6ee80df008e 0x66c06f848902d5 0x5ae1a48ace81bf) (w 0x2052111c4d105c9 0x127c00484b10eb6 0x66c06f80470586 0xd2426540df9bba)))) (q (q (q (w 0x37741df83828337 0x199460781ae85b7 0x2435a804709fa 0x247c1c18ddd0caa) (w 0xe0a0d7c0df05b6 0x37c0d7897d0d22 0x2582004cddd0012 0x37c02380090b2e)) (q (w 0x11e0d180b28013 0x1e9a059c08b04b1 0x23a06fc26101ca 0x16e20d1c6910d6a) (w 0x6be2dd85b70cda 0x69e0d381590701 0x25d44e28e191371 0x5ec104884c84b3))) (q (q (w 0xb6e16f84ac84c3 0xb9624c864312e1 0x604184c10f0299 0xc22196c1c700ee) (w 0x22bc1c08309838e 0xb9437943358302 0xcd619a805485cb 0x205c41e832d1111)) (q (w 0x70e0e181c1036e 0xcb6422857b1075 0xd9432f87491afd 0xce61a482dd05da) (w 0x26121a9c0f50db5 0xd7e17289dd0982 0x129c45483390f7d 0x130439f830b02e2))))) (q (q (q (q (w 0xd8c19a888886c7 0xc2c26081c312c2 0xd4a0e1c2e506be 0x19ba185c2dd0cbe) (w 0xd4e48f833582f6 0x70e17281c31559 0xb960f88f1906b1 0x3d7219cc1b70671)) (q (w 0x8b41e08961076a 0x1f2c4c483391112 0x1cfc41e88a90f7e 0x13141a489851552) (w 0x70e0e1867d0982 0x1cfa16ac31f05a9 0x45416a43598932 0x70c6af8cd486bf))) (q (q (w 0xdcc37c88428387 0x2cc43aa8e0486c7 0xc403182411312 0x127444488170586) (w 0x1f5400c84510e9a 0x1af44bd81f10aee 0x25e441e86450a52 0x1f541ec40638e7e)) (q (w 0x14a435e8ec106e7 0xeca1dac9790707 0x4dc32f898901ea 0x127448f80311112) (w 0x640bd84510e9a 0x14a435e87d50cde 0x68439f8979107a 0x32d2031c3b500c6)))) (q (q (q (w 0xd241b141378692 0x140c2f1436389c2 0x9e462a8888876b 0x8bc1dfc323123e) (w 0x28a1e4c34908e2 0x1acc27e85310c32 0x20f41e489890147 0x18c39f898312f2)) (q (w 0x1acc0f043c997e6 0x754117898903c3 0x1cfc4c18979123e 0x2fcc03183c9010e) (w 0x18e0e184bb0c86 0xd9c4fa8eed06ad 0x74c3a783268793 0xc7c1af82fb14e6))) (q (q (w 0x195c08f8923022a 0x142193c57d02e2 0x4408d43df8386 0x23743974011806a) (w 0x71c08782008237 0x7a445380588403 0xe04115825d0416 0x14f44b288af0aea)) (q (w 0xd44cf8645133a 0x17a415c818105ba 0x25040d083191356 0x248c0c08201111a) (w 0x16601a899f033e 0xe62100ce1706c5 0x2464403422b995e 0x18cc115425d9056)))))) (q (q (q (q (q (w 0x7c412e836d16b6 0x13841a486710402 0x35c23482e48403 0x8044e289b910a2) (w 0x14c43a6853b035a 0x64228849d0062 0x191429486bd0faa 0xd2401a84bb08e2)) (q (w 0x113422980188403 0x3a6462a892484bb 0xc664d989ad058a 0x26fc35581bf12dd) (w 0xc620dfc3491aaa 0x13fc1a480350c8a 0xd462081bf0d9a 0x20ac1b686e28633))) (q (q (w 0x35c37c43639096 0x4f21f1c8451122 0xd241b18cf50646 0x2814127413d8632) (w 0x93e3a785c70c66 0x38145ff8b0305b6 0x35c16281b306da 0x252442289bf1122)) (q (w 0xd2401a8541027a 0x26ca09ec6710632 0xd8c0df888f0646 0x35544df41bf8692) (w 0xd409e81bf135a 0x18cc170413d8632 0x2f0461782eb0796 0x1d3c3a88a8114c2)))) (q (q (q (w 0x15f4162839f00c2 0x276c4ae89d30366 0x28c42880d7113a 0x2712030c3190692) (w 0x80409e80610146 0x131c25e80350976 0x18c0e1864317e6 0xd946a8406187be)) (q (w 0x4f6496889705ba 0x3a640dfc36d1101 0x37a100c2c50dc6 0xafc3fa8a4d167a) (w 0x17a46dc84cb09e2 0x24b444b813d06ca 0xd2432b8201138e 0x119c3bc40df8ce2))) (q (q (w 0xc1c2658ecb0422 0xb141b682dd0cb6 0x26fc44889271aaa 0xd43388d1901be) (w 0x1c6c26384bd0692 0xe0c0ea835f0256 0x84c18340df8976 0x276c499813d8cbe)) (q (w 0x34640f089c5113a 0x7541af838301be 0x18c01a84bb00c2 0xf7c0e1864317e6) (w 0x8ac1b381be80c3 0xd2433883e30cae 0x197c0ce8f0681bf 0x21444e2889d1266))))) (q (q (q (q (w 0x14ec27081ad01be 0x114401885310e9a 0x1f54337801902f6 0xd40d085290d7a) (w 0x46c4f840df8692 0x271c425892d06ce 0x2ed208dc0650692 0x11c432b811b045e)) (q (w 0x46e579818d01be 0x26fc49380d70259 0xd4579811b108a 0xa0c126411b81be) (w 0x1d3c3a88a0514c2 0xdb45ff8cbf05b6 0x1aac42588970366 0xfa0cec34912a2))) (q (q (w 0x223c01688b50726 0x6fe1a483231106 0x20ac421836d0059 0x8bc2dc8645037e) (w 0x93a0cec349033a 0x32fc6cf82db0b86 0x35c0d9836d17fe 0x252442289bf1122)) (q (w 0x11c4338811b033a 0x46e06f8349006a 0x231441387d51a19 0x24cc4f88a610ea2) (w 0x276c4288af30a66 0xd2462084ff0396 0xfc4dc419d81be 0x274c0d98645138a)))) (q (q (q (w 0x276c4ae8851113a 0x37c08d819d0146 0x39c02640df806a 0xe040a6814f0226) (w 0x37c0ea8181115e 0x12f426383df00c2 0x12ec031864317e6 0x195c5b040618386)) (q (w 0x28144c484e104f2 0x114439780310a62 0x1f544bd8019139a 0x11c432285290d7a) (w 0x262423683be80c7 0x11c403189830146 0x2622031c1b90692 0x114448f8031097e))) (q (q (w 0x1f54337801902f6 0x25fc0d085290d7a 0x1914011897a81bf 0x247c444817b0242) (w 0x28c4c484bf0646 0x374c03180df1306 0x25e4431883d0372 0x17d41a4873f12fe)) (q (w 0x18e2648a9e8047 0x28c2988e2706e5 0x20a2051c6b309fa 0x8c2fa84c900c6) (w 0x8e03081c30976 0x18e438811f10b5 0x25f206fc36d04f1 0x6b406f822b0cae))))))) (q (q (q (q (q (q (w 0x1144298853b09c2 0x14a435e87d50032 0xfca06fc03508e2 0x47c371836d010e) (w 0x25f433880df1306 0xd43218bf31072 0x4fc0518989027e 0x46e128898281bf)) (q (w 0x21c48f822f1311 0x190c5f9811b0e7e 0x37e09f80a301be 0x6b453986570f75) (w 0x14c429d886b09c2 0x20e422884c90ce2 0x1f54321801917e6 0xd425d85290d7a))) (q (q (w 0x29cc025411b80a2 0xc7c1ae836d0022 0x21c403186e3022a 0x190c5f988390992) (w 0x13242fa40118236 0xd4008886b00c7 0x4403188768023 0x4625d80510146)) (q (w 0xda41e1836d04e5 0x20429e826b005a 0x21dc43888690cae 0x12f4263886b10da) (w 0x190c5f988390992 0x28c00882510c8a 0x4ac38d80df00a2 0x11c401a80610046)))) (q (q (q (w 0x2614008c1c30976 0x15f44788e9e8047 0x242c011402d858a 0x21402640238022) (w 0x1460eb842d013e 0x98a030ca051811 0x1aec26f853508a2 0x2a4132870480c7)) (q (w 0x190402480b70282 0x60c09b409f8116 0x3b7205bc2b905a6 0x22c05b8049013e) (w 0x1e204fc9dd1132 0x27044da8599179e 0x195c5308147048e 0x8ac3a880c90c66))) (q (q (w 0x208c0da8ceb1d6a 0x19c41b6887d013e 0x98c4ef88bb08a2 0x226427084fb09fa) (w 0x18c4ee83491a32 0x379412a409f83aa 0x348c3a7892f13ea 0x277c411836d19d6)) (q (w 0x14d429986b508ae 0x181c68c8899013e 0x27e0ea806313ba 0x94a059c0770165) (w 0x524497806f0442 0x8ac064865b028e 0x2cc41181b51d6a 0x22ec338836d10fa))))) (q (q (q (q (w 0x138427e826313be 0x2de1a4889903aa 0x8ac02184f11145 0x11b455f83b31612) (w 0x348c49782dd0cb6 0x208c338836d036a 0x14cc35a845713be 0xd2404f80b70a6a)) (q (w 0x25544c2806313ba 0x8c68c889903aa 0x4425d81c3134e 0x13842358ec88087) (w 0x34644ef889906da 0x70c4d384fd130a 0x10c4eb82c50046 0x8dc02440df8022))) (q (q (w 0x12dc671826904de 0xcf40c4818b0186 0x8c68c81d501be 0x13d472480430976) (w 0x70c4d382630116 0x14f43b940c38022 0xf7422e86770ba2 0x2e1c3fd87c10886)) (q (w 0x177c74f83a30792 0xcfc4b889c1118e 0x3c0c16e865b0ad2 0x7f410180531d92) (w 0xa9c064892f0572 0x51c1c280bb016a 0x26140618077029a 0x22c35f825f0cfa)))) (q (q (q (w 0x25544e583ad1c92 0x13ec27081d502e2 0x22641b6840109ea 0x10c4eb84fd13be) (w 0x346413188bb10fa 0x8c0e189a70976 0x1b5c0f540538022 0x298476482e90e4a)) (q (w 0x27b45788a848177 0x10405d8345067e 0x261433b84af146e 0x25544e5867d099a) (w 0x1d44131840102e2 0x1c6438085e50bce 0xb2434a85df0ea6 0x1d3c5028b2f036a))) (q (q (w 0xdb4029882319d6 0x275c0118d191132 0x13f44ef84e10086 0x10600881c3134e) (w 0x51c2b6804f00f1 0x32449789710aae 0x2c2c09b8d9b0c12 0x270402089dd0ce2)) (q (w 0x1d3c2ee85df140a 0x13840ea8ceb0d2a 0x21f427e89df06da 0x22640da82631176) (w 0x70c4d380231a32 0x275c02988230592 0xa7a020c0110086 0x1332027c12b04c2)))))) (q (q (q (q (q (w 0x281451b867713d6 0xe7434a874f0bca 0xb24020804f125e 0xdb40298823036a) (w 0x98c4ef84011176 0x25544e584e109fa 0x346444c81d502e2 0x275c0e189a70046)) (q (w 0x402020c0110086 0x75469182351a4e 0x2ee483845880a7 0x8d44978eed1789) (w 0x270408088bb0176 0x27d450287c7005a 0x208c675874f0eaa 0xdb435f867d00a6))) (q (q (w 0x22640b889550d16 0x14cc02189d71a32 0x8c0ea80410a6a 0x12ec0e18011134e) (w 0x338c11a8d24805b 0x392450f8d230202 0x27ea029c1d50a66 0x53c080802b02fe)) (q (w 0x8d449783e70192 0x334c3a88a611a46 0x27741a480531046 0xb44ef852f185a) (w 0x14cc0218d191132 0x269c01181d50082 0xb625d81c30022 0x1c2c017854103f5)))) (q (q (q (w 0xdbc572872303d2 0xa4c39e82c114c2 0xcf41aa8d1d17a6 0x39c00d8b0701e6) (w 0x5444978101003a 0x392403b8d4d070a 0x1afc29989d71396 0x22840ea85350d16)) (q (w 0x4545e2804e805f 0x1162027c12b04c2 0x11f454b81011176 0x1d3c4fa8d1d01e6) (w 0x208c0da82c9073a 0x346444c836d005e 0x104299804313ae 0xb4027892f0976))) (q (q (w 0x8c0e189a703aa 0x2a402340bb8022 0x2c1c042864b06b6 0x36a450f81630202) (w 0x30b42998c671c92 0x11e297838103aa 0x26d40e88a2908b1 0x18bc32f8b511382)) (q (w 0x13407988bb1536 0x3244fb8dd5028e 0xb241ce82ed0ea2 0xd240238823036a) (w 0x14bc616838113ba 0x24bc05d836513be 0x104299802d009e 0x346444c804313ae))))) (q (q (q (q (w 0x269c25d802303aa 0x62016c1c30022 0x1aec0e4875f0676 0x277426489848083) (w 0x3cc08a83368087 0x6c4270880a810b 0x2ee27f889906da 0x24ba061c0db1309)) (q (w 0x37e1a3846d1a46 0x14cc4118de71c91 0x21406f81ad0376 0x12ec06180bb0de6) (w 0x269c011802d10e6 0x21cc02181c30022 0x141a042c011005a 0x20dc22880190bb2))) (q (q (w 0x10c430040318062 0x8544d882af001e 0x277c021803109fa 0xb44398023010a) (w 0x12ec0e18011134e 0x8e2f384108023 0x21f2016c07510f9 0x5240c5814f0056)) (q (w 0xc65518d608057 0x20a021c3491669 0x16fc33d408382ae 0x30e4508276810b) (w 0x46206fc8a114d5 0x228454a41199142 0x48645088328237 0x1eda09bc8a1059d)))) (q (q (q (w 0x228411441639142 0x21604281aa8307 0x269a0cec2fb0f81 0x19d46ac41ab99aa) (w 0x8640a280f901b2 0x8f46ed82ed1186 0xb741a381bd06ca 0x87418841458cbe)) (q (w 0x67430941c38412 0x26120cec5df0cae 0x278c3a88a611d1e 0x34cc4978d191132) (w 0x72643981ab068e 0x379c0e7816d0109 0x356c2df8dc5022a 0x34cc05d8d22810b))) (q (q (w 0x277a05dc98501b6 0x72408a80bb17ca 0x2ee69981ab10e6 0x18d419083e10a3d) (w 0x139c2c182131572 0xdd46f287430f32 0x72652b8b2e82db 0xb7406680d9000d)) (q (w 0x1d1439c83e7000f 0x2acc0d887f50432 0xd1c1b384bf17fa 0x932066c65f05ba) (w 0xe0206cc36d02aa 0x7860a6814901c2 0x3e607e80f90d95 0x7ae32f82131539)))))))) (q (q (q (q (q (q (q (w 0x170420b86490755 0x149c45d808b07ba 0x1dc01783ad04c6 0x13646ab8d191046) (w 0x8bc1e489dd0f82 0x754027892f0bbe 0x15ec05d8d330356 0x7ee4b889c113ae)) (q (w 0x208a0fecd191a65 0xf4400a81b50136 0x24bc0648ce305da 0x2ec69981d5009e) (w 0x14415c8b1c8403 0x27d445888230e9e 0x2a6c17e88bb036a 0x8040a380f310fa))) (q (q (w 0xd240fe889906ca 0x13f41c7838113ba 0x7ec4ef85070a5e 0x13c497865f05ba) (w 0x2ec69981ab03aa 0x7f40d540519382 0xd2403e83e683f7 0x3664723806313ba)) (q (w 0x440a380c919c6 0x1f669980bb03aa 0x1f2031c4d900c5 0x208c03b81e510fa) (w 0x24bc0088043036a 0x75403189dd009e 0x277a03ec0bb1a66 0x277405b807d0346)))) (q (q (q (w 0x1440fd889900c6 0x34cc05d81ab03aa 0x83c04a82a080a3 0x3a7c2e880b51002) (w 0x138470c81410116 0x14cc4c2829f1162 0x13646bb85af18ce 0xcfc411843b0882)) (q (w 0x9fc0b289dd067a 0x363414286a319d6 0xd5c3a7879f0f82 0x379c0fd889906da) (w 0x177c08f892f022a 0x34cc05d81d513be 0x25c44e085830356 0x25602889d7058a))) (q (q (w 0x226409e8775125d 0x2541c789dd03f6 0x6ac0ea89c113ae 0x2560288d330176) (w 0x379449781150b5d 0x1d140fd889906da 0x277c6718bfd0fea 0xd3c27d83d10692)) (q (w 0x27c0318e4713ba 0x27040088051012a 0x34cc05d81ab03aa 0x18e03e89de80a3) (w 0x1d1474180fd05f9 0xb7432d8bfd0fea 0x3c4a03ec34906ca 0x391c45d8047808e))))) (q (q (q (q (w 0x277c27e8a290202 0x444da81d100fa 0x346444c892f12aa 0x2ec0ea8051009e) (w 0x363204ac1ab1a66 0xd241b68bfd1442 0x5966648ce2816f 0x68e69980bb00a2)) (q (w 0x2afc06e80fd1cd1 0x6d47658bd3170e 0x208c05e82c9088a 0x68c0a382e70702) (w 0xb744c2855112aa 0x754027892f06ca 0x161c00789df1132 0x13844eb8971150a))) (q (q (w 0x6ac05d81fd08fe 0x2e1a07ec0511a66 0xb2422280c3056e 0x208c0528091018e) (w 0xe0403781ed0442 0x5940a382e70316 0x11fc27080fd067a 0xd946f381e11162)) (q (w 0xe2c4ef8899125e 0x161c0ea804f001e 0x2e544eb8971150a 0x1440d581fd09b2) (w 0x14ca037cd330176 0x22c4017809182fe 0x1bc43e88bb04c6 0x136400789df172a)))) (q (q (q (w 0x34cc05d81d500a2 0x3472017c1ab03fa 0x2543a2839b0322 0x10c5fe80cf0fea) (w 0x26144eb80110262 0x754027892f06ca 0x7f444c80bb1a66 0xbc4ee83490356)) (q (w 0x2e547238046805f 0x277c27e81011176 0x2ec0ea8051005e 0xbe0d581fd1a66) (w 0x492023cb9500a1 0x2ec6998ce307aa 0x90c19e802b00a2 0x2a1411a8541145e))) (q (q (w 0xb140ea82f705ba 0x3c4ef836d13ae 0x11c44c80511a66 0x7f401780bb09b2) (w 0x38457f402b8356 0x1d546758822809f 0x199c19e8b310602 0x51c02d8a8505ae)) (q (w 0x379c45888bb009e 0x11c015892f022a 0x136400789df06da 0x14405d81d512e2) (w 0x6ac0fe88991a66 0xae4eb802f058a 0x242023c4fd1b1d 0x11c72388b100a6)))))) (q (q (q (q (q (w 0x277c27e81011176 0xbc01589dd016e 0x444eb81fd1132 0x2ec0d581d500a2) (w 0x1a44031402b9a66 0xac0fe889900a2 0x2e54723402f8356 0x6ac015802f013e)) (q (w 0xae02880bb1a66 0x161c4d6402f8c86 0xe3442540478af6 0xf0c525828c809f) (w 0x1cf43d687f519e6 0xc436c87390c6a 0x197c1a482dd07ce 0x195c1ed8d048063))) (q (q (w 0x1462e18b5f0bbe 0x2222029c4a112f9 0x13845c98c55037e 0x1fa42dc8a050fce) (w 0x2dd45fe8323045e 0x11c432280530692 0x1e52031cbf3006a 0x2114428832d00a2)) (q (w 0x2fcc01a801100c6 0x13c0158055005e 0x72c185888880c7 0x374c19482b3035a) (w 0x2d241a4803101ae 0x1a94387806500a6 0x4fc05184fd0d66 0xec41664031806a)))) (q (q (q (w 0x211441e86451086 0x18c02780350062 0xac008802f17e6 0xc74769403180aa) (w 0x25ac238864312e6 0x25d44b7803512d2 0x13f4359808e809f 0xc44b2804f00a7)) (q (w 0x15401580350022 0x271405b88908063 0x1be24c897c80c7 0x12644c4408f806a) (w 0x205c1f489868123 0xc240a681cd0932 0x51419c4095821e 0x25fc4c38889057a))) (q (q (w 0x4cc04a84990e36 0x21c48f40958256 0x254051c499013f 0x191401a804700de) (w 0x60432188af0702 0xc4015813f1636 0x324716814e812b 0x18ec58888b305de)) (q (w 0x32c43e1863d0c62 0x19c41d881170b86 0x11c4e2897d135a 0x257c16640a58692) (w 0xbea05dc9b91312 0x195c49287e9022a 0x2ec028822f17fa 0x11e0238349014a))))) (q (q (q (q (w 0x10c372819102b9 0xd9c68e83e71b36 0x5da021c65705ba 0x225c064887101b2) (w 0x1d1c0a581ad03aa 0x10c4968115070a 0x2a0450287a3075e 0x1fbc3a287390dfe)) (q (w 0x1a0c19287f50fd2 0x19c41a485750a7a 0x26fc4ed89831366 0x1c6c01a8471008e) (w 0x22bc1c086450256 0x604321851917e6 0xd4008809500a6 0x3a9a021c0310056))) (q (q (w 0x3a3c1f388610192 0x2a640418176808f 0x32444388610206 0x52c51581ad03a6) (w 0x11c48e8115070a 0x7dc40a8961076e 0x1e640fa8d47088e 0x1ce437f87a30f8e)) (q (w 0x1fbc3f887f312ca 0xb3414680810fea 0x190c4b98b150692 0x259c2b8853d009e) (w 0x10c4b5896912de 0x4432281810702 0x1c6c01588af006a 0x242021c0310256)))) (q (q (q (w 0x11e051808f023e 0x1a8c0d6835d0095 0xc7c17d874f1886 0x219c4918347022a) (w 0x26ac32b8327023e 0x3b3c4578047133e 0x22ac30e4047806a 0x116a025c9c9175e)) (q (w 0xd9c32d83490336 0x14663d89c2809f 0x20e01a89c5009e 0xc52025c1cf0095) (w 0x43c27f81cf060a 0xbc053813d113a 0x10c01a8083023e 0x20e008802b0062))) (q (q (w 0x13fc0e782d50109 0x29c08a8063010b 0x18e01a8643124e 0x22041ae831f0545) (w 0x29c05b83490b7a 0xb1401a86431a32 0x45401a8084811f 0x754752876e810b)) (q (w 0x1f22048c349035a 0x24416a8765178a 0xc7c32180a7013e 0x18c0478933022a) (w 0x10c02388af0106 0x11e008802b0062 0x44321804f014d 0x18e01589db0086))))))) (q (q (q (q (q (q (w 0x6b40d882d510e1 0x29c44b834908f2 0x24b408a8643010a 0x11c4ed8cff00c6) (w 0x11e01580310022 0x77a031c06f133d 0x18c09f807314ba 0x26a2031c0a3006a)) (q (w 0x14c32180630512 0x6dc0f54063806a 0x1bc52e889680df 0x21e4337406f937e) (w 0x45418f86450492 0x1bc4ec4083806a 0x24b401a89a50c86 0x11c02980630106))) (q (q (w 0x10c0158031006a 0x34bc5e28796808f 0x1cb45948887039a 0x25cc05b888680c7) (w 0x18c4b28643010a 0x247408a831f033a 0x3b3c4578975023e 0x25bc162803512d2)) (q (w 0x1cc52e888680c7 0x24744b7803512d2 0x14c4b2406f8106 0x10c023806300de) (w 0xac01a80110062 0x24941c3899c8063 0x1eb433a845e8087 0xd245a2816b0b96)))) (q (q (q (w 0x14e35e8334808f 0x25e435e805706a5 0x14c48e40638342 0x18c57d84a1027e) (w 0x1fd43f48739140a 0x2ddc1a481a117fa 0x14e02a864317e6 0x1fa441a8a0500ad)) (q (w 0x19bc1a48bfd02f6 0x210435e8643014e 0x684029885100aa 0x1c5c02e86d080a7) (w 0x328c06a80cb06c2 0xd243388aa5158a 0x25cc0f885770cd2 0x24d44b5896912ce))) (q (q (w 0x191401a802f094e 0x44015803100a6 0x2222017ce850382 0x1af4250881703c6) (w 0x1af40f1405787ae 0x15c4b28815110e 0x1fd43ab8139197e 0x190c5f9834917fa)) (q (w 0xc4029802f16ee 0x20a2017c0110056 0xdea02bc0d3139a 0x1af402b849d03ae) (w 0x200c55e88410faa 0x1ea438e87390ee2 0x160c0f8883d1c32 0xbc422883b1086))))) (q (q (q (q (w 0xd4008864500a6 0x42a017c0310056 0x15409f86b1006a 0xbe0158031005e) (w 0xc2428780f10295 0xf1c4404053821e 0x2ab474287891112 0xdfc1c0819f00a6)) (q (w 0x4ac01a84710302 0x9544e14053915e 0x1543e58aac80ab 0xd43218e851576) (w 0x46a02bc0530c0e 0x73469781c9178a 0x12644b38815048e 0x1d5c39c8a0516ca))) (q (q (w 0xd245fe87f50fd2 0xc7c08788af155a 0x19143218e85010e 0x249a02bc05300ae) (w 0x6dc0b6405d80aa 0x18e3e5889b12e6 0x18c44087891261 0x1e24696405d80ba)) (q (w 0xd402e8aad010e 0x190c02b80530c0e 0x1af402540539d0a 0x14c09f8509006a) (w 0x219c066892280af 0x2fcc4bc8059033e 0xdfc4d5899f1342 0x1c6c01a847104a2)))) (q (q (q (w 0x21aa02cc0530256 0x11e46d981ad05aa 0x249c448811506da 0x2ff43fa8757006a) (w 0x191405c405d8692 0x38644474063923a 0x9d4433406f910e 0x27a40d684e105aa)) (q (w 0x1bc1b684791b66 0x195c03181150c8a 0x28143d1809f00ba 0x1fa43f7804f0eae) (w 0x2fcc1a48bfd0fea 0x16402980570c86 0x1d945e2804c80af 0x76408a831f05aa))) (q (q (w 0x1dc414b88271266 0x1e7c0f8871d1502 0x191412c89b90f52 0x25d44c489ab0b06) (w 0x16402b89c513a6 0x14e457803500a6 0x226c4db802916b1 0x36b2014c65f0426)) (q (w 0xd741904057806a 0x144411686a50782 0x164023802880b3 0x14f40f88577003e) (w 0x1ac416e86431b76 0x15c029831b0c8a 0x2c4435401f9576 0x26b4049834f17e6)))))) (q (q (q (q (q (w 0x19144b4899f12fa 0x28c2014c31b006a 0x21a40dd82c306ba 0x13f41a7881d0d4a) (w 0x25ec4ce80430eb6 0xd4322831b0d62 0x152c4b040438c86 0x1cd43f687a5023a)) (q (w 0x15dc29e82dd17de 0x2c41a7885a808f 0x11c04f8923123a 0x190c5f983490086) (w 0xc6c171801f0052 0xc4017803500a6 0x159a008c0110056 0x8aa00fc21d03a2))) (q (q (w 0xd243388e8d0a3a 0xae0d381468053 0x265c4b884871309 0x124054402f8022) (w 0x192c14380891686 0x12fa018c18b0e0a 0x3d0c5f440438376 0x1ee2023c13f0022)) (q (w 0x11c21b813f0fd6 0x97455a40478022 0x15e21b883e80a7 0x222c46280531031) (w 0xbb43a886b300d2 0x35841178a611336 0x190c4c7892117e6 0x146401780350022)))) (q (q (q (w 0x14e0dc80d1068e 0x1660178cdb008d 0x14146088bfb166d 0x221c4fa87f50d66) (w 0x3fc397873912ea 0x247407b8d61045e 0x14c02c8eef092a 0xd1c023802f006a)) (q (w 0xaa44ca405381a2 0x14e008805300bb 0x444b180111465 0x1be66d802e80c7) (w 0xf92031c49500c5 0x443228967007e 0x25a44b589350372 0x1bc017803500c6))) (q (q (w 0x11c008805300ba 0xbc0058bf2807f 0x25f2005c0110a32 0x247a029c035090e) (w 0x116202ec22f090e 0x2a2c1f786fb0ac2 0x73c35980690a0a 0x121c444883d1312)) (q (w 0x1914492406381fe 0x174031891f0ffa 0xbc005867d00a6 0x4401f8057008e) (w 0x14e0408ed28017 0x11c017800b00de 0x234017400b868e 0xbc029801100ae))))) (q (q (q (q (w 0x11c005806f068e 0x76c4b7400b807e 0x4401f80570016 0x218424388628017) (w 0x2e005801110ca 0xfe0e3810503c1 0x1764be848712d1 0x18e00887cd12ed)) (q (w 0x1a6031848b0522 0xf9c39584770e5d 0x34d405e812880df 0x1bc0648f09007e) (w 0x253c6d7821903ee 0x1acc322897b0b86 0xb7411780f31312 0x247c0ea818103c2))) (q (q (w 0x25f45ee883d12c2 0x5c401780350022 0x1641a480470016 0x14a01fc06900c6) (w 0x18c01f8349090e 0xfe0178059008e 0x15c017803500b9 0x20f2029c01100d2)) (q (w 0x1cc4443405d813e 0x174243891d1076 0x8bc2de835d06da 0xb1402c834900a6) (w 0x1a402b802f007e 0x66c3fa40638022 0x10646d580fb06ba 0x2a2c01384bb0652)))) (q (q (q (w 0xac41f38ae51882 0x1acc0b3815b1112 0x25fc41e898900ba 0x197438d82c50692) (w 0x9c2438ed2804f 0x1a402b806300a6 0x11c005802f0022 0x2e02c803f1aaa)) (q (w 0xb741098b2707cd 0x2c00883ea804f 0xfe01a89688017 0x25ca023c13b1159) (w 0x271202cc83b06fe 0x181c017803500aa 0x8cc7ae40558016 0x15c01a897d00ba))) (q (q (w 0x1a441e82510022 0xf62031c00b005e 0x13dc35e8ec10852 0x88c0ea86bd0a6a) (w 0x1be35e81d5142e 0x1a402b8e6b1079 0x123402c40738022 0x2c0178251027e)) (q (w 0xa4008806900ae 0x94409f84e306ce 0x15c32c800b005e 0x3a1402e801100d2) (w 0x1cc128813f090a 0x1a402b800b005e 0x1ee402b40298022 0x4fa02cc01100d2))))))))) (q (q (q (q (q (q (q (q (w 0x1664b0805900c6 0x19ac027846b004d 0x15c02c8edf00aa 0x25d4014801100d2) (w 0x1a402b8059090e 0x34ec12540278022 0xc7c01a81cf021a 0x12ec0bc8814806b)) (q (w 0xd44438a090826 0x1af448e831f0cde 0xd2424380730052 0x164242813f0cd6) (w 0xbc008806900ae 0x121c4ba80270016 0x44034805700b2 0x1a45668056804f))) (q (q (w 0x7cc4b340298022 0x15c2438062806b 0x440348029027e 0x218c1a381f2809f) (w 0x191402b803f12f6 0xa409f806f0636 0x1cc013801100d2 0x156027802f0016)) (q (w 0x3b7c41c803500a5 0xc6c322805700aa 0x1a4014813f00de 0x2c03980270022) (w 0x188201ac04f005e 0x55c0a98155074a 0x221c0fa81b102ee 0x305c54087a50dbe)))) (q (q (q (w 0xedc39787350e6e 0xb944e6831f0772 0x2184378891d0992 0x20e4335871b12d6) (w 0x4fc037805d1dbe 0x1a402b865d0052 0xfc2bb853d0022 0x9c01a8ed30636)) (q (w 0xbc005804f00e6 0x4606088948017 0xcca013c9e50015 0xb7c6318371031e) (w 0x1f6450287e30686 0xa6338800b0c9e 0x24ca017c46f0015 0x244e240358012))) (q (q (w 0x13e27a8018807f 0x2272029c00913c1 0x244d540558012 0xc6045803080b3) (w 0x274a02ec45106d5 0x95c36440638012 0x1d141b38d1d146e 0x19943ec8a050fc6)) (q (w 0x369a034c00b0c9e 0x2302037c34504f6 0xf9c57280c100d2 0x2c1b38d1d02ea) (w 0x2bb2034c3490ce2 0x4600583670022 0x2582039c0091371 0x20600584a3005e))))) (q (q (q (q (w 0x120c10584e115b1 0x1f8c3a2836715da 0x259a041c7d9140a 0x244ba40858c92) (w 0x2260048876810f 0x11a046c0091311 0x11e005864f0692 0x29844fb824501c9)) (q (w 0x102c25e846b09e2 0x2c2423c822b0ea2 0x2c338864f158e 0xbc41d408f86da) (w 0x162c4c6402f8102 0x2c088808192c6 0x2460058ee9005e 0x4442188df70385))) (q (q (w 0x31e4017801f04ce 0x2a00fc00b0122 0x79c6da40919752 0x30401b870c8127) (w 0x1fec3a2873913ee 0x11fc27089e91002 0x1c6c1c080bd0212 0x195416e802f0256)) (q (w 0x1fa201bc6710016 0x33c341807d0a86 0xf9c174846308d6 0x29f41b383a70692) (w 0x4ac38d86711a32 0x2fd432a82dd005e 0x256005800914f6 0x188c15c81b51255)))) (q (q (q (w 0x174c1d084e1102a 0x64544817908a2 0xbc35d875f0656 0xae40d6892a813f) (w 0xe84270853b0c46 0x6402084510ba6 0x1d7c1b38b950656 0x307404a8c290d76)) (q (w 0x7c5fa8ae10ade 0x2c040800914f6 0x2c774800b1e72 0x2566ee800a8083) (w 0x247c48e849f0015 0x317c1c081468147 0x296017810f039e 0xde1b38349006d))) (q (q (w 0x10c0da86790765 0x4ac4bf8889102e 0x1f44434043805e 0x10c24f846b019e) (w 0x29415280370126 0xe9c1758ae50192 0x4ac38d834906ce 0x2b7c00582dd005e)) (q (w 0x262201bc00b0012 0xdc021c087093e 0x15042b787670146 0x260a01bc00b0012) (w 0xdc049c96f093e 0x254020813f0016 0x19242064037803e 0x10401b80a38016)))))) (q (q (q (q (q (w 0x2a01bc00b18f2 0x1f2020c0370516 0x1c6c096846b019e 0x25ca03ec02f0256) (w 0x34645d6807d0c92 0x3c9c0048f250b0a 0xbc303896512c2 0x244020800b0b22)) (q (w 0xba00fc037003e 0x127c48f40379012 0xa6451d83f28083 0x24095871b0f0e) (w 0x1f6005802f0222 0x444020c0411239 0x35aa048c00b005e 0x4ac38d8127000e))) (q (q (w 0x30416e8739005e 0x19943f1874506ce 0xcf479b40078016 0x6420680170742) (w 0x20c07983cf1bce 0x77403e80911a3a 0x19943f187450eae 0x24017811115be)) (q (w 0xa541cb40838016 0x227451d8b590182 0x32400281f7014a 0x1c6c1a483e715ca) (w 0x2456f802f0256 0x1600582dd1c56 0x14ec19e82b90a49 0xcac22880170742)))) (q (q (q (w 0x1ab43af8b950032 0x1cc01a800500a6 0x1d1439c808300c6 0x7c33287e30eae) (w 0xbc0888adf03ba 0x2a002c00b0012 0x1601b80050126 0x14200bc11514ad)) (q (w 0x1c6c10480170532 0x3744332802f0256 0x14200bc00b0012 0x27dc00b892700d2) (w 0x1f8c3ed87450e72 0x7c017812b0cca 0x246e8803f1376 0xdc00280178016))) (q (q (w 0x19c46cb4005827e 0xdc0cb8998806f 0x193c33287db13ee 0xde4c6800b027e) (w 0xdc01fc0091335 0xde002801f0016 0x5a028c111005d 0xab2029c0370122)) (q (w 0x7c005864f000e 0x1ce062800a80c7 0x138435c85230021 0x6c17381010192) (w 0x2c303802f0cc6 0x205a008cd1d01e6 0x44041c815093e 0x75468c807312b2))))) (q (q (q (q (w 0x144029806f00c6 0x1d1439c8a05035e 0x19943f187d90eae 0xbc002801f002e) (w 0x16005864f006e 0x2c008c0090085 0x1609f8005006f 0x2c327807d0cc9)) (q (w 0x146002801f0146 0x82410e85b31115 0xa64490835d06da 0x4ac38d800b0f0e) (w 0x2662029c98f005e 0x193c33280530c92 0xfc002801f0016 0x5c02880058016))) (q (q (w 0x2c0048043000a 0x252c0054005827e 0x23041754017800a 0x7e017812b05d2) (w 0x6f41a38f5109dd 0xb74017812b0e36 0x10e1b3800b0caa 0x2c2a889e5002d)) (q (w 0x14624d813e802f 0x19c40b580131565 0x1ca2009c34905ba 0x233c1f680290502) (w 0xbc095871b06da 0x1d5c1a4800b0ce2 0x207c3ed89f70fc6 0xd24341840b06da)))) (q (q (q (w 0x27dc0058671166e 0x1d7c1bb40298fb6 0x14e00f89830d76 0x2ecc3af83d90a75) (w 0x14c24f896f0d76 0xab40ea840d09b2 0x1f64017813f0792 0xb7401380050e72)) (q (w 0x30468e8471000e 0x19943f1874506ce 0x5c04a80091ba2 0xcec78a40078016) (w 0x24b4684875f0a76 0x10ec2a240539246 0x2b4270821b0a66 0x3a7c34b83f705a2))) (q (q (w 0x13640ea80530bbe 0x1d5c093836d10b6 0x28140d780050fc6 0x246e886650fb2) (w 0x248c0058471002e 0x12a029c02f012a 0xd741ab8d090ebe 0x43c0e784ff062a)) (q (w 0x24c449180531102 0x19943ec802f000e 0x2c00b80091ba2 0x2542388027000a) (w 0x12e24f8086800f 0x1e00580070021 0x43c27f835d0769 0x12ec4408a730ed2))))))) (q (q (q (q (q (q (w 0x1984014840b05fe 0x2cdc48f89230dc2 0x1c6c03483490556 0x1ce43a2802f0256) (w 0x28143ed89f70fc6 0x246e886650fb2 0x11c4002800b002e 0x33f40138671012a)) (q (w 0x19943ed89f7000e 0x2c00b80091ba2 0x238407c82ca8023 0xbf453381230c7e) (w 0x4ac38d8365017e 0x27dc3d08757005e 0xb7467983490fb6 0xf9c06e80cf0e8a))) (q (q (w 0x374433287e30e72 0x14e00580170012 0x43c27f835d0055 0x75402980550d92) (w 0x3a3c1f380890192 0x444c4803500b2 0x1ce40138005000e 0xbc33287e30e8a)) (q (w 0x2540048dd108e2 0x25ca003c00b002e 0x142bf8573010a 0x1c04a8471004e) (w 0x1fdc00f40118016 0x8642a981851812 0x7e1b382dd0692 0x10c00f84a512d1)))) (q (q (q (w 0xbc09583c7156e 0x2540048dd108e2 0x44003800b002e 0x319c0278f30803f) (w 0x115c05980130976 0x23c0da881500ee 0x7544b085e90572 0x1c6c5d58d4f12ca)) (q (w 0xd242b780170256 0x142bf85790ae6 0xbc04a84710016 0x1d3c2a980608057) (w 0x37440158db3047a 0xd2400580170012 0x254238800506ce 0x131c25e87688057))) (q (q (w 0xe0400180131002 0x4ac38d815912c2 0xd9c00580091ba2 0x6944b58471000a) (w 0x73c00b89c90b7e 0x221c087896509fe 0x2582001c095005e 0xe240018bab1446)) (q (w 0x43c0e784ff0b7e 0xac4b288871392 0x142b9857f1b72 0x11c400b802f003e) (w 0x15bc00580950012 0x2df40088671000e 0x3cac003800b002e 0x2c0048017000e))))) (q (q (q (q (w 0x16093800a8007 0x5c2028b9d0901 0xbc00181150412 0x23c4b94003812a) (w 0x1c6c1b681b1013e 0x1e1a3802f0256 0x274c01a806d00a9 0xc15d8f3a8023)) (q (w 0x5e013813e8027 0x4ac38d80131159 0x7e0018c2f005e 0xde444082c30ac9) (w 0xc331802f1a3a 0x13400e80110016 0x3cc084810f0e8a 0x19940a48d350fc6))) (q (q (w 0x1c6c3318adf046a 0x2c00480030256 0xbc00b81d502e2 0x319c18080188023) (w 0x1e200ec02f03aa 0x13646bb801d051e 0x2c19e8349081a 0x7540a38de70006)) (q (w 0x393c4b7401d805e 0x393c4c1402b902a 0x1364015849f102e 0x334c01486a3081a) (w 0x74062801306da 0x11c417b85b903aa 0x193c33287e30eae 0xbc08a800b0006)))) (q (q (q (w 0x5c68c80170022 0x2092008c037005e 0x2c498889b0c06 0x1594407401d8006) (w 0xbc095871b00da 0xc32786650fc6 0x9040f780c50016 0x7423286bb17da)) (q (w 0x1ac62384f5002a 0x198c11a814d00b6 0x1c740898d9903aa 0x6bc023801f067a) (w 0xe4095871b08e2 0x28143ab8c2f009a 0x19943f187390fb2 0x39c00580030c9e))) (q (q (w 0x44064802f01c2 0x484189401d802e 0x62435f820705a6 0x22c24e80b50092) (w 0xdb4675882504ba 0x2400186631136 0x5426b81d50016 0xbc6cc81131bce)) (q (w 0x2fb42b280828057 0x379c00a84650d76 0xcf40ea8d990226 0x1f6450281af003e) (w 0x13401c80c908e2 0x1d5c01780e101ce 0x193c33287e30e72 0x2c062800b0006)))))) (q (q (q (q (q (w 0x5bc1348236806b 0x2d40248189013a 0x1aec01a825d0116 0x5426b802b08ca) (w 0x7414f8de70282 0x6bc023801f067a 0x1d5c39c8a05185e 0x193c33287e30fb2)) (q (w 0x2c001812b0e36 0xe406481d508e2 0x13408980171b32 0xbc00880e101ce) (w 0x2624025800a802b 0x560058009002a 0x272427f83d50ed5 0x39c0268d99002a))) (q (q (w 0xbc00b801101c2 0x1401488748023 0x1f8c3ab88390026 0x4e005864f0cca) (w 0x214c44d8b471111 0x6bc3ed80110026 0x193c33287d9140a 0x2a009c00b08e2)) (q (w 0x160088005055a 0x36c4e68649111d 0x1442980031112 0x19943f187390026) (w 0xdc008800b0c9e 0x1601780171a32 0x4540a380790005 0x9544b94011805e)))) (q (q (q (w 0x2154043891d0c92 0x2c2c085930b2e 0x42009c0050006 0x22ec26b81630062) (w 0x1144003886103aa 0x379c324801912c2 0x164c443802712ca 0x21c01781150b1a)) (q (w 0x241460a87670b2e 0x2c5e5856f10aa 0x1e00980050006 0x1c0138d1912c9) (w 0x2c00180050b2e 0xf3c0b94003805e 0x1e035804c800b 0x2452001c0030129))) (q (q (w 0xc60c400b89c2 0x4e00185a28023 0xd4200ac1370c4d 0x21f423f40178bbe) (w 0xbf41068aca803b 0xd9c53f401f85f2 0x323c45b8d9a804f 0x1a72014c6711e46)) (q (w 0xc529402b9bd2 0x1994005881e805f 0x5a005c3670b02 0x1a0402640178afa) (w 0xc07481d31a6a 0xd600182f48063 0x7e201bc00301d5 0xc2cf40398006))))) (q (q (q (q (w 0x11e00182f28087 0x1732024c00314bd 0xc305404b8006 0x13e001861a809b) (w 0x2332029c0030c99 0xc18b40558006 0x18e00180e880c3 0x892034c003044d)) (q (w 0xc006406b8006 0x1b60018216801b 0x217a037c0030351 0xc0af40738006) (w 0x1e600183cc80ef 0x1c203ec00307e9 0x444eb40038006 0x51c00d800680e3))) (q (q (w 0x6d4290400780c6 0xd041a584248037 0x20e1e9881f04da 0x13241a681b11669) (w 0x22607c81fe810b 0x17ba047c4a30ec5 0x18d4022855b0846 0x2462558086808b)) (q (w 0x2772017c02f12e1 0x4bc46b409397e6 0x27dc2f284eb161a 0x12440ca820d13fa) (w 0x6cc5b7874f0ea2 0x19c432d80f500be 0x2f4202fc2c506ce 0x14d4097843b0976)))) (q (q (q (w 0x366c27084eb0a72 0xd9c338865b1812 0x1bf472383ac812b 0x64c248409d83aa) (w 0x1ba46cd8095015e 0x6d43a78755140a 0x208c033844519d6 0x17c42681d5013a)) (q (w 0x5c12d83670cb6 0x1a2c35f85950ce2 0x2354439867d0c0e 0x375403d4017858a) (w 0x18c4e480050a6a 0x261202fc1cb09fe 0x1644d3407b811a 0xfe01f899680b3))) (q (q (w 0x75403c802d0291 0x582016c06b00c6 0x27608c808d806e 0xc3a04fc49f00f5) (w 0x28e1ae836d1952 0x21ca052c3951309 0x196c49740a79ace 0xb1408840a98c9e)) (q (w 0x1d5c1fb839d12fa 0x307c33287e30fb2 0xd74327800d0c0e 0x454188820b0006) (w 0x292056c01300c2 0x44028c1ab00a2 0x177c1098142814b 0x259c24f897a815f)))))))) (q (q (q (q (w 0x4c00880b1936a 0x14c69a837c8167 0x4c5fa40b580f2 0x5345e2829c816f) (w 0x73c08780530173 0x10c29640bb80d6 0x3754029837c817b 0x1ac03181d500f2)) (q (w 0x193c6d182ac80f3 0xd9c40f84e100f2 0x29405d80c5014a 0x204c0ea80b4817f) (w 0x162c53e808500aa 0x1ac05980bf183a 0x15600980a50176 0x138403c8d2310b5))) (q (q (w 0x193c1b68da3103e 0x29405d80c5014a 0x2dc0888ee880f3 0x2f402a80790026) (w 0xec37740559bba 0x8fc11d8a450042 0x5f415d820d0322 0x2c6cd80830052)) (q (w 0x1d143ab871b06ce 0x27dc3c987e30e3a 0x6bc05e86710fb6 0x163433287d9140a) (w 0xb62005c64f0166 0x207c04184e10aa2 0xc039831106ba 0x3408a80611e46)))) (q (w 0x163433287e30eae 0x2c020864f0166 0x28140d780bd0e36 0x1542c686650fb2) (w 0x12c46ee864f0166 0x17 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,118210252169369),(2,1040449725315408025),(3,5903665252851260735633),(4,2089081),(5,572023680646430744),(6,1499169),(7,77078356133924826183819417),(8,249),(9,229),(10,72846562344937562891042961),(11,22655784505127769509299042014570543737986372411423),(12,14631420108),(13,31434764813860839572627473),(14,9150584977884982575224),(15,8194861038366854454673730475204630),(17,21104030014093996422269803700605632556),(19,4686036011203685048375),(21,500916415587225361473194432826106771259433),(22,74961702819300419946086440),(23,983112),(24,828748653367804049),(25,13909669259035871125545),(26,103366442385556),(27,10268876933),(28,1315075283132653572),(30,402943174017699983725922910143338999259172),(31,136353804173398),(33,253),(34,32702504249664993133997266748570980147811265658918),(35,1515685),(36,84122639433756),(37,1015928),(38,118208171581587),(39,1015892),(40,2031840),(41,968375085693083795),(43,117655797940248),(44,136354475262048),(46,132506252427473),(47,77379775864526445323985049),(48,12416639129),(49,10537345173),(50,1491011),(52,16711622696),(53,12416393256),(54,12416639016),(55,11611185192),(56,16107110512),(58,84121834528808),(59,846777895284154408),(61,16644030548),(62,72543851211628244825677864),(63,38387453520386983515840553),(64,1026938370905677910),(66,4686035991408582844445),(67,8456708168),(68,540419908648873741938703177397980929187844),(70,968361341327908997),(71,991257),(72,8456708121),(73,138546787582048),(74,34896206392941436456810946217110491974451553763359),(75,708140088780875086135868735505),(76,370272078236985594391291418254612587675654),(77,1013431975707648145),(78,999917325447798929),(79,136347898552393),(80,7231862353554964619397),(81,74961333744821649212899391),(82,224),(83,614065412278549597539829006368),(84,136351656697975),(86,64986515001737865933496404),(87,4685981958661636284457),(88,16644866148),(89,100),(92,6789122479188201324584),(93,1013428124329910312),(94,124),(111,140200551833772),(113,38387896246749454301323311),(118,4686036011203349512284),(119,4686036011203349512252),(128,1080985970789261444),(131,100615582834820),(154,1842040974185308206),(159,1835104),(180,9445746397715937599641),(193,472950223541218124266982146088),(202,38387896309803694757904416),(204,37783101291044111924101137),(226,20771337607260222950027690909901193232),(258,309519165702320281748706156561),(270,127005875298344),(271,7646782895129759540974500199456834),(277,38387896309794898664980512),(278,1148536115768320153),(280,6789122479188067000360),(284,4612194980715517157393),(294,63473212974265539158703144723340951583),(305,9150598493086072537208),(310,4686036011203483729982),(312,314468205850073573737623715848),(318,2576175541247758991868556340953154),(333,628949710179360359769969442876),(346,963856090553565245),(355,4686035991407039340573),(376,4649875533854591027643909413584288548213080108),(384,66498484090637877402304657),(385,1153045206041075745),(408,37783101313557160110850077),(428,65977543565385),(468,1441220602986995729),(469,15302434948),(477,11953868503918762827780),(478,15302492357),(482,1148550411567505623),(508,38388006967745190941876272),(515,1711436586065436741),(526,933445177628180507861923258416),(538,421971238626584755520611895132466763333638),(609,117659958976566),(630,2576128491667288936085707345477676),(662,2064508),(663,1148541614467260563),(679,107599010140684363212816420),(732,7181353014),(747,16643694617),(763,13134568225872584286281),(786,107598235323386772274356229),(816,1711436583985127484),(838,933445177517486532621052477519),(840,1148550411634614487),(846,13577312604388730732585),(849,1441214007326769193),(871,1751958533056086060),(878,1720444885033213983),(880,4686036011203080978492),(883,3318031),(885,3547409),(893,1153045214564819104),(896,3383583),(897,1117020816129425449),(904,3252519),(909,548888),(910,3547433),(913,1783483730447679532),(915,1819512527466643500),(927,8053899348),(930,3547447),(933,14942340130748496445506),(939,3547457),(941,9408924968811555397777),(945,8120860697),(954,1148541614467506329),(967,8301863581822666064020),(976,3416421),(981,31133566412661804285370376),(995,3481969),(1020,4464643547772372779040),(1039,4686036011203080994878),(1068,126035128867289459990233148),(1086,9150553418602596302968),(1087,8117504253867792105581),(1108,100613367693336),(1113,13577366650332836864017),(1117,8301958157964865118341),(1130,4686035991408582983709),(1133,11953868503918762827785),(1152,4612235513110284541984),(1158,16644243541),(1183,4464643547772507095072),(1189,991319),(1252,1013428126947205273),(1269,14093884498192558907423),(1274,3383607),(1275,3416445),(1282,3383679),(1316,136349643374665),(1319,2576175536713622981926657091674158),(1334,210560637861920),(1344,3383655),(1351,127243279797535159286792200),(1392,131956697145449),(1406,8855464076159572877366),(1415,33854018585804027250196524),(1434,4686035995257209282592),(1473,1657391190910001193),(1479,3121509),(1492,125352446664809),(1505,309521885896220996390659399721),(1517,1153045214563803169),(1530,1026920778719633462),(1539,309519165702405850142901272593),(1580,14899929111),(1588,13135216812939207835715),(1599,1603340298196131876),(1602,4464643552723396763715),(1604,13134550210374026240036),(1653,1441185968370737169),(1657,1396172513025081391),(1680,2031713),(1685,16643981337),(1695,14093884498192559169598),(1714,8892344075504718553248),(1735,127008492937423),(1761,1693419988264558633),(1779,123709756727446),(1784,2150170654704944627616125928456236),(1800,309517049676330112222436499502),(1827,9150598491985956544632),(1834,136347495620693),(1835,16643711061),(1843,7748791630851748451635522859499567),(1851,77380661411839072690700390),(1861,2535563671855448907461402672087084),(1876,9150666049822886010953),(1889,9445746396612265189471),(1937,1441221702901375008),(1944,8302034753246813429905),(1946,125352446558295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2612010c58f005d 0xb444c8873010a 0x44014c0a50176 0x3416388a88077) (w 0xb444c892f10e6 0xec00880a50176 0x98c798403b8096 0x18c00884570602)) (q (w 0x2c3c38080968083 0x6543a78271041a 0xb0c67580670036 0x61c0a880411046) (w 0x18c00883670cb6 0x17da00dc0a503aa 0x29b202ac67f171e 0x1724313824d0572))) (q (q (w 0x1c0c2ee80550b82 0x24041b3855100fe 0x2702039c0130ce2 0x98c22580731b1e) (w 0x6c25d84d71c8e 0x19c4480833d0682 0x21443989710166 0x6e0528011130a)) (q (w 0x1d2c4fa8c59003d 0x131c3a784e109e2 0x2cd41cc822b097a 0x2cc33889010036) (w 0x26144e583670cb6 0x21fc42c401b8022 0x22ec04587fb0756 0xcf4270826313d6)))) (q (q (q (w 0xec422b80411e62 0x444c2818d12e2 0x22200fc013014a 0x1fec3a287a10c4a) (w 0x1c8c2e4824d1002 0x19c429e80e300aa 0xcbc00a40418cb6 0x15402085dd0b82)) (q (w 0x363c4e0870300fe 0x135c7238bc304c6 0x25c41d8801f0976 0x6c0da882308ae) (w 0x272c1b386710166 0x444c2808510e6 0x6200ac013014a 0x27040028e471aca))) (q (q (w 0x16c41182c30f56 0x379c0268147000e 0x73c27f801100c6 0x664e483c1021e) (w 0x2354161809d1045 0x13fc00c8873130a 0x4401080151132 0x2cc02580a50e36)) (q (w 0x1e3a00ac0710076 0x2614053801980c6 0x3408a80610146 0x4400dc0a5125e) (w 0x213200ac04b002a 0x2c02b80150022 0x3b4263883c8017 0x128c00540158b92))))) (q (q (q (q (w 0x2c695800b0ec6 0x7e4a5800b8022 0x2e4c28e570015 0x2a010c489009d) (w 0x2bc005c011003e 0x1b84181893e803f 0x3b0a01dc0a5103e 0x3b440f82b50976)) (q (w 0x1dc08040418536 0xcf4005860700d6 0x26b40028458809b 0x7142e180ab111e) (w 0x14e437d80950d3a 0xb141ce81ad17b6 0x1d5c50287c7009a 0x1f841a0834b09c2))) (q (q (w 0x16dc2f387e30fb2 0x9b4332803b103e 0x181c28c80271752 0x2941b3871b0016) (w 0x5c44c40058026 0xd34439898500be 0xb1400f83f91382 0x26d40178ea90052)) (q (w 0x1afc38d80a5000a 0x1a2c00586070cfa 0x170c02040058026 0x144c680570102) (w 0x1afc05480a506ce 0x2c30380bd0cfa 0x247a002c0130d16 0x17941a0834b1d16)))) (q (q (q (w 0x3b413e80ef0bce 0x16e44978afd17ea 0x2f438d800b0c0e 0xd2c6f840178026) (w 0x207c2f385e50682 0x3b413e80ef002a 0x211c42685c30b0a 0x5c1b380051086)) (q (w 0x4c38d800b017a 0x1f6c1788868800b 0xd041a585e70bca 0xec1368665069a) (w 0x6c32780ad15c2 0x454001801906ba 0xbdc0058607014a 0x8a001c01300c2))) (q (q (w 0x3b413e83410696 0x170c2c289770536 0x2c345898d00ae 0x1417b85b90e36) (w 0x5e00980430a5a 0x12f42f385e51c21 0x3b413e80ef107a 0x21342e18585002a)) (q (w 0x14b400b80031086 0xbdc2dc80430d7e 0x2c303868b000a 0xe00880130e36) (w 0x2e443e80370461 0x23c001400580a6 0xe00880031a56 0x5636787090071)))))) (q (q (q (q (q (w 0xa00bc0210005 0x10d200cc0131e6a 0x151c00a863d0002 0x1e844fb84071912) (w 0x16dc2f384ed0e8a 0xd041a587e30fb6 0x3bc332826d103e 0x19642e1858501da)) (q (w 0x2c01386710006 0x5600c8367002e 0xe741a08bdb0055 0x13a43ab87c70d46) (w 0x1f8420e85e709c2 0xb14136881f0fc6 0xd9c00a85931b86 0x1afc0018659014a))) (q (q (w 0x5c33e800b0c0e 0x194261868b0cc6 0x20f200ac00308e2 0x26200dc0350092) (w 0xeec46d8001004a 0xe4430a84930892 0x1d843c086e71a7e 0x322409a8727149e)) (q (w 0x122428c854f18fe 0x1b741a58341014a 0x5c2e186711cce 0x2c2c280030cb2) (w 0x7a424b801a8003 0x1e8450287c70002 0x1a3419e834d0dd6 0x1f8c3ed87d90fc2)))) (q (q (q (w 0x3b4642866501de 0x1b400c85c30b0a 0xc24486590016 0x5400680170ce2) (w 0x6c030883c8003 0x125c388803d03d2 0x31a45c1821f0e46 0xcf41a683411e46)) (q (w 0x1d5c38e87a10f8e 0x1f6c3f080330ff2 0x164c6e182c50fc6 0x5417b800d0002) (w 0xc24486590016 0x600980170cfa 0x2e034806b1099 0x44c28e570005))) (q (q (w 0x4c05840018022 0x2c00488508007 0x21a005c00100d6 0x275a006c001013e) (w 0x1ec1d88199078a 0x140ec882312e2 0x21344cb8d2100b2 0x1544005800d13be)) (q (w 0xe0008003017a 0xc69580010122 0xc244807a8007 0x395403d40058002) (w 0xe00080050006 0x4fc002c35912e1 0x27044ef89970d22 0x12005c0010006))))) (q (q (q (q (w 0x301a002c00d0006 0x208c1b281b1069a 0x1f444c89dd0992 0x2ec007873f10e6) (w 0x1402c802d09fa 0x26d4426800b13ae 0xc4e0892f13be 0x4c000800d132e)) (q (w 0x2e2eb873e800b 0x121c001800d000a 0xc006873f12e2 0x1d40c18076800b) (w 0x2132007c06d020e 0x37c037800f0016 0x874188830d13be 0x34002806d1382))) (q (q (w 0xe00880010006 0x18e41098cf30089 0x1ea002c0030002 0x277a005c0010022) (w 0x277c24f8001010e 0x25c2006c00b0002 0x12a007c00d0012 0x5e00680158012)) (q (w 0x7540b4805d0a71 0x14435a84fd121a 0x39da00cc00b001a 0x1a0c2e4862f000a) (w 0x2a044fb88590cc2 0x272c3a7875113ea 0x181c00489b512aa 0x2922002c0130016)))) (q (q (q (w 0x141d488230eb6 0x64439834d0992 0x3c2c783b1125e 0x1ad427e8009136a) (w 0xc0068051002a 0x2432002c0130016 0x14400280158eea 0x282002c00b001a)) (q (w 0x1c1de887d008e 0x13f429780310136 0x1e00981d70012 0xd941028823121a) (w 0x10c04989d7136a 0x2c00180090a32 0x2a3c3e240198026 0xf0403388b3088a))) (q (q (w 0xec4003822d1046 0x24c4eb89b50b1e 0xc00485190086 0x2264486800b0026) (w 0x144007892f0032 0x2c0068009000a 0x2c0068051002a 0x740468898800f)) (q (w 0x213441183310362 0x128411c85c30992 0x13f400789b5002e 0x21cc00289d700a2) (w 0x2c0068009000e 0xfa001c0130006 0x2c0078003090e 0x110002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h64 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,Z923,Z1905,Z2853⟩,⟨⟨Z261,Z3965,Z261,Z261⟩,(R u21 Z1080 21),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z532,(R Z4038 u100 100),Z532,Z532⟩,(R Z1366 u28 28),Z2416,Z3460⟩,⟨⟨Z705,(R Z4119 u106 106),Z705,Z705⟩,Z1597,Z2656,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,(R u37 Z1969 37),Z2904⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,Z1154,(R u44 Z2238 44),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,Z1434,Z2463,Z3519⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,Z1659,Z2680,Z3776⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3931,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1015 u28 28),Z2023,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1197 32),Z2341,(R Z3314 u96 96)⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,(R u32 Z1504 32),Z2541,Z3577⟩,⟨⟨(R u32 Z796 32),Z4151,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1765,Z2753,Z3826⟩⟩,⟨⟨⟨Z155,(R Z3949 u100 100),Z155,Z155⟩,(R u21 Z1046 21),(R u57 Z2083 57),(R u57 Z3015 57)⟩,⟨⟨Z486,Z4021,Z486,Z486⟩,(R u57 Z1245 57),Z2382,Z3339⟩,⟨⟨Z651,(R (R Z4103 u100 100) u106 106),Z651,Z651⟩,(R u32 Z1557 32),Z2630,Z3641⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4167,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u44 Z1823 44),Z2812,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,(R u37 Z1911 37),Z2860⟩,⟨⟨Z287,(R Z3970 u106 106),Z287,Z287⟩,(R u85 Z1106 85),(R u44 Z2226 44),(R Z3208 u125 125)⟩,⟨⟨Z542,Z4042,Z542,Z542⟩,Z1384,Z2421,Z3488⟩,⟨⟨Z721,(R Z4123 u106 106),Z721,Z721⟩,(R Z1601 u96 96),Z2660,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R u101 Z1986 101),Z2909⟩,⟨⟨(R Z352 u69 69),Z3986,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u44 Z2242 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z564,Z4059,Z564,Z564⟩,(R Z1441 u96 96),Z2471,Z3525⟩,⟨⟨Z774,Z4139,Z774,Z774⟩,(R u37 (R u1 Z1678 1) 37),Z2691,Z3783⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3935,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z2033,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,(R u32 Z1202 32),Z2348,Z3319⟩,⟨⟨(R Z614 u108 108),Z4089,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u32 Z1513 32),(R Z2563 u58 58),Z3591⟩,⟨⟨Z805,Z4155,Z805,Z805⟩,Z1782,Z2770,Z3830⟩⟩,⟨⟨⟨Z161,Z3953,Z161,Z161⟩,(R u85 Z1062 85),(R u44 Z2128 44),(R u122 Z3091 122)⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,(R (R Z1310 u28 28) u58 58),Z2394,Z3395⟩,⟨⟨(R Z666 u69 69),(R Z4107 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1561 32),(R Z2643 u113 113),Z3652⟩,⟨Z883,(R u44 Z1836 44),Z2823,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,(R u85 Z1112 85),(R u44 Z2230 44),(R Z3234 u64 64)⟩,⟨⟨Z546,Z4046,Z546,Z546⟩,(R (R Z1391 u89 89) u123 123),Z2427,Z3501⟩,⟨⟨Z731,Z4127,Z731,Z731⟩,(R u32 Z1608 32),Z2664,Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3922,(R u65 Z66 65),(R u65 Z66 65)⟩,Z985,(R u101 Z1996 101),(R u57 Z2920 57)⟩,⟨⟨Z386,(R Z3994 u100 100),Z386,Z386⟩,(R u85 Z1169 85),(R u37 Z2291 37),Z3295⟩,⟨⟨(R u44 Z574 44),Z4063,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u21 Z1449 21),(R Z2482 u108 108),Z3564⟩,⟨⟨(R u32 Z780 32),Z4143,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1726,(R Z2699 u100 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1034,Z2051,(R u57 Z3001 57)⟩,⟨⟨Z471,Z4012,Z471,Z471⟩,Z1220,Z2359,Z3325⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,Z1519,Z2594,Z3615⟩,⟨⟨Z812,Z4159,Z812,Z812⟩,Z1809,Z2778,Z3837⟩⟩,⟨⟨⟨Z178,Z3957,Z178,Z178⟩,(R u85 Z1068 85),Z2170,(R u57 Z3106 57)⟩,⟨⟨(R Z510 u106 106),Z4029,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1314 u28 28) u58 58),Z2402,Z3427⟩,⟨⟨Z671,(R Z4111 u100 100),Z671,Z671⟩,Z1569,Z2648,Z3660⟩,⟨Z898,(R u101 Z1890 101),Z2832,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,Z1958,Z2891⟩,⟨⟨(R Z326 u5 5),Z3978,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1133 21),(R u44 Z2234 44),Z3245⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1424,Z2435,Z3510⟩,⟨⟨Z751,Z4131,Z751,Z751⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2674,Z3762⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z992,(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨Z404,Z3998,Z404,Z404⟩,Z1182,(R (R Z2325 u105 105) u125 125),Z3302⟩,⟨⟨Z593,(R Z4081 u106 106),Z593,Z593⟩,(R u85 Z1487 85),(R Z2486 u108 108),Z3570⟩,⟨⟨(R u32 Z789 32),Z4147,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1732,(R u37 (R u21 Z2719 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R Z2060 u100 100),(R u57 Z3011 57)⟩,⟨⟨Z476,Z4016,Z476,Z476⟩,(R Z1230 u96 96),Z2371,Z3331⟩,⟨⟨Z645,Z4099,Z645,Z645⟩,Z1546,Z2616,Z3620⟩,⟨⟨Z821,Z4163,Z821,Z821⟩,(R Z1814 u100 100),Z2803,Z3858⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3961,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1076,Z2214,(R u57 Z3118 57)⟩,⟨⟨Z524,Z4033,Z524,Z524⟩,(R Z1362 u28 28),Z2412,Z3439⟩,⟨⟨Z697,(R Z4115 u106 106),Z697,Z697⟩,Z1591,Z2652,Z3666⟩,⟨Z904,(R u101 Z1896 101),Z2840,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u37 Z1907 37),Z2855⟩,⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1083 21),(R (R Z2222 u105 105) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z534,(R Z4039 u106 106),Z534,Z534⟩,Z1367,Z2417,Z3465⟩,⟨⟨Z718,(R Z4120 u106 106),Z718,Z718⟩,Z1598,Z2657,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u37 Z1970 37),Z2906⟩,⟨⟨Z335,Z3983,Z335,Z335⟩,(R u85 Z1156 85),(R u44 Z2239 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z558,Z4056,Z558,Z558⟩,Z1435,Z2464,Z3521⟩,⟨⟨Z765,Z4136,Z765,Z765⟩,(R u37 (R u1 Z1666 1) 37),Z2682,Z3778⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,Z2028,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u65 Z437 65),Z4003,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1199 32),Z2342,(R Z3316 u96 96)⟩,⟨⟨Z608,Z4086,Z608,Z608⟩,Z1507,Z2545,Z3578⟩,⟨⟨(R u32 Z797 32),Z4152,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1771,Z2764,Z3827⟩⟩,⟨⟨⟨Z158,(R Z3950 u106 106),Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u44 Z2121 44),Z3052⟩,⟨⟨Z488,(R Z4022 u100 100),Z488,Z488⟩,(R u57 Z1248 57),Z2388,Z3341⟩,⟨⟨Z654,(R Z4104 u100 100),Z654,Z654⟩,(R u32 Z1558 32),Z2639,Z3642⟩,⟨(R u21 (R u1 Z849 1) 21),(R u44 Z1827 44),Z2813,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u37 Z1913 37),Z2863⟩,⟨⟨Z288,Z3971,Z288,Z288⟩,(R u85 Z1107 85),(R u44 Z2227 44),Z3211⟩,⟨⟨Z543,Z4043,Z543,Z543⟩,(R Z1388 u89 89),Z2424,Z3491⟩,⟨⟨Z723,Z4124,Z723,Z723⟩,(R Z1602 u96 96),Z2661,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3919,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R u101 Z1987 101),Z2910⟩,⟨⟨Z353,Z3991,Z353,Z353⟩,(R u85 Z1166 85),(R u44 Z2243 44),Z3291⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R Z1442 u96 96),Z2475,Z3543⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,(R u101 (R u65 Z1692 65) 101),(R Z2694 u100 100),Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3936,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,Z2045,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z462,Z4009,Z462,Z462⟩,Z1205,Z2349,Z3321⟩,⟨⟨(R Z615 u108 108),Z4090,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1515 32),(R Z2565 u58 58),Z3596⟩,⟨⟨Z807,Z4156,Z807,Z807⟩,Z1785,Z2771,Z3832⟩⟩,⟨⟨⟨Z172,Z3954,Z172,Z172⟩,(R u85 Z1064 85),(R u44 Z2130 44),(R u122 Z3093 122)⟩,⟨⟨Z499,Z4026,Z499,Z499⟩,(R (R Z1311 u28 28) u58 58),Z2398,Z3399⟩,⟨⟨(R Z668 u69 69),(R Z4108 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1562 32),(R (R Z2644 u113 113) u123 123),Z3653⟩,⟨Z894,Z1841,Z2824,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨(R Z297 u69 69),Z3975,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1129,(R u44 Z2231 44),(R Z3235 u64 64)⟩,⟨⟨Z547,Z4047,Z547,Z547⟩,(R (R Z1393 u89 89) u123 123),Z2428,Z3505⟩,⟨⟨Z742,Z4128,Z742,Z742⟩,(R u32 Z1614 32),Z2665,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,Z988,(R u101 Z1997 101),(R u57 Z2922 57)⟩,⟨⟨Z400,(R Z3995 u106 106),Z400,Z400⟩,(R u85 Z1170 85),(R u101 Z2304 101),Z3296⟩,⟨⟨(R u44 Z583 44),Z4064,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1470,(R Z2483 u108 108),Z3566⟩,⟨⟨(R u32 Z783 32),Z4144,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1727,Z2700,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1036,Z2052,(R u57 Z3002 57)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1224,Z2365,Z3326⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1532,Z2601,Z3616⟩,⟨⟨Z814,Z4160,Z814,Z814⟩,Z1810,Z2793,Z3840⟩⟩,⟨⟨⟨Z179,Z3958,Z179,Z179⟩,(R u85 Z1069 85),(R u44 Z2175 44),(R u57 Z3111 57)⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,(R u122 Z1329 122),Z2404,Z3428⟩,⟨⟨Z678,(R Z4112 u100 100),Z678,Z678⟩,Z1571,Z2649,Z3661⟩,⟨Z899,(R u101 Z1891 101),Z2837,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,(R u37 Z1959 37),Z2894⟩,⟨⟨Z331,Z3979,Z331,Z331⟩,(R u21 Z1140 21),(R u44 Z2235 44),Z3246⟩,⟨⟨Z554,Z4052,Z554,Z554⟩,Z1428,(R u44 Z2436 44),Z3512⟩,⟨⟨Z760,Z4132,Z760,Z760⟩,(R (R u32 Z1630 32) u64 64),Z2675,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3928 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z405,Z3999,Z405,Z405⟩,(R u32 Z1187 32),Z2329,Z3304⟩,⟨⟨Z596,(R Z4082 u106 106),Z596,Z596⟩,(R (R Z1496 u89 89) u125 125),(R Z2487 u108 108),Z3572⟩,⟨⟨(R u32 Z791 32),Z4148,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1734,(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1040,(R u57 Z2067 57),(R u57 Z3012 57)⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R Z1232 u96 96),Z2375,Z3333⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,(R Z1548 u96 96),Z2618,Z3632⟩,⟨⟨(R Z824 u96 96),Z4164,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1819,Z2804,Z3859⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3962,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1077 21),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z528,Z4034,Z528,Z528⟩,(R Z1363 u28 28),Z2413,Z3454⟩,⟨⟨Z698,(R Z4116 u106 106),Z698,Z698⟩,Z1592,Z2653,Z3668⟩,⟨Z906,(R u101 Z1898 101),Z2841,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z931,(R u37 Z1908 37),Z2856⟩,⟨⟨Z284,Z3968,Z284,Z284⟩,(R u21 Z1085 21),(R u44 Z2224 44),(R Z3183 u58 58)⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,Z1373,Z2418,Z3470⟩,⟨⟨Z719,(R Z4121 u106 106),Z719,Z719⟩,Z1599,Z2658,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3916,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R u37 Z1972 37),Z2907⟩,⟨⟨(R Z348 u69 69),Z3984,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1157 85),(R u44 Z2240 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z559,Z4057,Z559,Z559⟩,Z1436,Z2465,Z3522⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,(R u37 (R u1 Z1672 1) 37),Z2684,Z3780⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,Z2030,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1200 32),Z2345,Z3317⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,(R u32 Z1511 32),Z2551,Z3579⟩,⟨⟨Z799,Z4153,Z799,Z799⟩,Z1773,Z2767,Z3828⟩⟩,⟨⟨⟨Z159,Z3951,Z159,Z159⟩,(R u85 Z1060 85),Z2122,(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z491,(R Z4023 u106 106),Z491,Z491⟩,(R u57 Z1251 57),Z2391,Z3372⟩,⟨⟨Z657,(R Z4105 u100 100),Z657,Z657⟩,(R u32 Z1559 32),(R (R Z2641 u113 113) u123 123),Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z1829 44),Z2814,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,Z941,(R u101 Z1933 101),Z2866⟩,⟨⟨Z290,Z3972,Z290,Z290⟩,(R u85 Z1108 85),(R u44 Z2228 44),(R Z3232 u64 64)⟩,⟨⟨Z544,Z4044,Z544,Z544⟩,(R (R Z1389 u89 89) u123 123),Z2425,Z3495⟩,⟨⟨Z724,Z4125,Z724,Z724⟩,(R Z1603 u96 96),Z2662,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,Z983,(R u101 Z1988 101),Z2911⟩,⟨⟨Z374,Z3992,Z374,Z374⟩,(R u85 Z1167 85),(R u37 Z2278 37),Z3292⟩,⟨⟨Z566,Z4061,Z566,Z566⟩,(R Z1445 u96 96),Z2476,Z3547⟩,⟨⟨Z777,Z4141,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3937,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z2046,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z465,Z4010,Z465,Z465⟩,Z1214,Z2353,Z3322⟩,⟨⟨(R Z616 u108 108),Z4092,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u32 Z1516 32),(R Z2566 u58 58),Z3610⟩,⟨⟨Z808,Z4157,Z808,Z808⟩,Z1787,Z2776,Z3833⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R u85 Z1065 85),Z2135,Z3096⟩,⟨⟨Z502,Z4027,Z502,Z502⟩,(R (R Z1312 u28 28) u58 58),Z2399,Z3412⟩,⟨⟨(R Z669 u69 69),(R Z4109 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1563 32),(R (R Z2646 u113 113) u123 123),Z3654⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),Z2829,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3906 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,(R u101 Z1941 101),(R Z2885 u64 64)⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,(R u21 Z1130 21),(R u44 Z2232 44),(R Z3236 u64 64)⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,Z1422,Z2430,Z3508⟩,⟨⟨Z747,Z4129,Z747,Z747⟩,(R u32 (R Z1627 u28 28) 32),Z2666,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z401,(R Z3996 u106 106),Z401,Z401⟩,(R u85 Z1171 85),(R u101 Z2311 101),Z3298⟩,⟨⟨(R Z586 u28 28),(R Z4079 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1475 85),(R Z2484 u108 108),Z3568⟩,⟨⟨(R u32 Z785 32),Z4145,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1728,(R u37 (R u21 Z2710 21) 37),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,Z2053,(R u57 Z3003 57)⟩,⟨⟨Z473,Z4014,Z473,Z473⟩,Z1227,Z2369,Z3327⟩,⟨⟨Z621,Z4097,Z621,Z621⟩,Z1536,Z2613,Z3617⟩,⟨⟨Z816,Z4161,Z816,Z816⟩,Z1811,Z2794,Z3841⟩⟩,⟨⟨⟨Z181,Z3959,Z181,Z181⟩,(R u85 Z1073 85),(R u44 Z2179 44),(R u57 Z3112 57)⟩,⟨⟨Z518,Z4031,Z518,Z518⟩,(R Z1335 u89 89),Z2409,Z3433⟩,⟨⟨Z684,(R Z4113 u100 100),Z684,Z684⟩,Z1572,Z2650,Z3663⟩,⟨Z901,(R u101 Z1894 101),Z2838,Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z959,(R u37 Z1960 37),Z2897⟩,⟨⟨Z332,Z3980,Z332,Z332⟩,(R u21 Z1142 21),(R u44 Z2236 44),Z3247⟩,⟨⟨Z555,(R Z4053 u100 100),Z555,Z555⟩,Z1429,(R u44 Z2448 44),Z3515⟩,⟨⟨Z761,Z4133,Z761,Z761⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2677,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3929 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),Z2017,(R u57 Z2927 57)⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,(R u32 Z1191 32),Z2335,Z3307⟩,⟨⟨Z597,Z4083,Z597,Z597⟩,Z1500,(R u57 Z2490 57),Z3574⟩,⟨⟨(R u32 Z793 32),Z4149,(R u32 Z793 32),(R u32 Z793 32)⟩,(R (R Z1759 u100 100) u106 106),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨Z149,Z3947,Z149,Z149⟩,Z1041,(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,(R u57 Z1239 57),(R Z2376 u106 106),Z3335⟩,⟨⟨Z648,Z4101,Z648,Z648⟩,Z1553,Z2619,Z3635⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4165,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u44 Z1820 44),Z2806,Z3860⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3963,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1078 21),(R (R Z2218 u105 105) u108 108),Z3158⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,(R Z1364 u28 28),Z2414,Z3456⟩,⟨⟨Z699,(R Z4117 u106 106),Z699,Z699⟩,Z1595,Z2654,Z3670⟩,⟨Z920,(R u101 Z1901 101),Z2849,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u37 Z1910 37),Z2859⟩,⟨⟨Z285,(R Z3969 u100 100),Z285,Z285⟩,(R u85 Z1104 85),(R u44 Z2225 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z541,Z4041,Z541,Z541⟩,Z1375,Z2420,Z3473⟩,⟨⟨Z720,(R Z4122 u106 106),Z720,Z720⟩,(R Z1600 u96 96),Z2659,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3917,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u101 Z1985 101),Z2908⟩,⟨⟨(R Z349 u69 69),Z3985,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),(R u44 Z2241 44),(R Z3261 u125 125)⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,Z1440,Z2469,Z3524⟩,⟨⟨Z773,Z4138,Z773,Z773⟩,(R u37 (R u1 Z1677 1) 37),Z2688,Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1022,Z2031,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4007,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1201,Z2346,Z3318⟩,⟨⟨(R Z613 u108 108),Z4088,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1512 32),(R Z2562 u58 58),Z3589⟩,⟨⟨Z804,Z4154,Z804,Z804⟩,Z1775,Z2768,Z3829⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,(R u85 Z1061 85),Z2124,(R u122 Z3089 122)⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,Z1288,Z2392,Z3388⟩,⟨⟨(R Z665 u69 69),(R Z4106 u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1560 32),(R (R Z2642 u113 113) u123 123),Z3649⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z1833 44),Z2815,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R u101 Z1934 101),(R Z2880 u64 64)⟩,⟨⟨Z291,Z3973,Z291,Z291⟩,(R u85 Z1111 85),(R u44 Z2229 44),(R Z3233 u64 64)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,(R (R Z1390 u89 89) u123 123),Z2426,Z3500⟩,⟨⟨Z728,Z4126,Z728,Z728⟩,(R Z1604 u96 96),Z2663,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3921,(R u65 Z64 65),(R u65 Z64 65)⟩,Z984,(R u101 Z1995 101),(R u57 Z2919 57)⟩,⟨⟨Z378,(R Z3993 u100 100),Z378,Z378⟩,(R u85 Z1168 85),(R u37 Z2285 37),Z3293⟩,⟨⟨(R u44 Z569 44),Z4062,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1447,Z2481,Z3563⟩,⟨⟨Z779,Z4142,Z779,Z779⟩,Z1724,(R Z2697 u100 100),Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1033,Z2047,(R u57 Z3000 57)⟩,⟨⟨Z469,Z4011,Z469,Z469⟩,Z1218,Z2358,Z3323⟩,⟨⟨(R Z617 u108 108),Z4093,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1518,(R Z2567 u58 58),Z3614⟩,⟨⟨Z810,Z4158,Z810,Z810⟩,Z1808,Z2777,Z3835⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,(R u85 Z1066 85),(R Z2142 u58 58),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z507 u106 106),Z4028,(R Z507 u106 106),(R Z507 u106 106)⟩,(R Z1313 u58 58),Z2401,Z3424⟩,⟨⟨(R Z670 u69 69),(R Z4110 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1566,Z2647,Z3658⟩,⟨Z897,(R u101 Z1889 101),Z2830,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3907 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,Z1957,Z2888⟩,⟨⟨Z309,Z3977,Z309,Z309⟩,(R u21 Z1131 21),(R u44 Z2233 44),Z3237⟩,⟨⟨Z550,Z4049,Z550,Z550⟩,Z1423,Z2432,Z3509⟩,⟨⟨Z748,Z4130,Z748,Z748⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2667,Z3756⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z990,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨Z403,Z3997,Z403,Z403⟩,Z1180,(R u101 Z2317 101),Z3301⟩,⟨⟨Z592,(R Z4080 u100 100),Z592,Z592⟩,(R u85 Z1481 85),Z2485,Z3569⟩,⟨⟨(R u32 Z787 32),Z4146,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1729,(R u37 (R u21 Z2716 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,Z2057,(R u57 Z3010 57)⟩,⟨⟨Z475,Z4015,Z475,Z475⟩,(R Z1229 u96 96),Z2370,Z3328⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,Z1543,Z2615,Z3619⟩,⟨⟨Z818,Z4162,Z818,Z818⟩,(R Z1813 u100 100),Z2802,Z3854⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),Z2196,(R u57 Z3117 57)⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,Z1341,Z2411,Z3437⟩,⟨⟨Z694,(R Z4114 u106 106),Z694,Z694⟩,Z1579,Z2651,Z3665⟩,⟨Z903,(R u101 Z1895 101),Z2839,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3913,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R u37 Z1961 37),Z2903⟩,⟨⟨Z333,Z3981,Z333,Z333⟩,(R u21 Z1144 21),(R u44 Z2237 44),Z3257⟩,⟨⟨Z556,(R Z4054 u106 106),Z556,Z556⟩,Z1430,(R Z2459 u64 64),Z3517⟩,⟨⟨Z762,Z4134,Z762,Z762⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2678,Z3775⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),Z2019,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4001,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),Z2339,(R Z3312 u96 96)⟩,⟨⟨Z603,Z4084,Z603,Z603⟩,(R u32 Z1501 32),Z2511,Z3575⟩,⟨⟨(R u32 Z794 32),Z4150,(R u32 Z794 32),(R u32 Z794 32)⟩,(R (R Z1762 u100 100) u106 106),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩,⟨⟨⟨Z151,Z3948,Z151,Z151⟩,(R u21 Z1044 21),(R u57 Z2074 57),(R u57 Z3014 57)⟩,⟨⟨Z481,Z4020,Z481,Z481⟩,(R u57 Z1242 57),(R Z2380 u106 106),Z3337⟩,⟨⟨Z650,Z4102,Z650,Z650⟩,(R u32 Z1554 32),Z2626,Z3639⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4166,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1822,Z2811,Z3861⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3964,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1079 21),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z531,Z4037,Z531,Z531⟩,(R Z1365 u28 28),Z2415,Z3458⟩,⟨⟨Z700,(R Z4118 u106 106),Z700,Z700⟩,Z1596,Z2655,Z3689⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z2850,Z3884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
