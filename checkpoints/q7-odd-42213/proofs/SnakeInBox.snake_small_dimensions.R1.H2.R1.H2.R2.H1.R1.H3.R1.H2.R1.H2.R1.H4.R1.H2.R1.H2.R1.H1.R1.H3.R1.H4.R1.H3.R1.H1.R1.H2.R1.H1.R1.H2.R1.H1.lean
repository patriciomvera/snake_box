import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358756543) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 1597475) (lf 99517413531813) (lf 99517413531813)) (lf 14430101703) (lf 12986944727638820388896)) (node (node (lf 24740957921293) (lf 3309863) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094009381) (lf 136351656640566) (lf 4094009381) (lf 4094009381)) (lf 7449862223) (lf 128108608659625)) (node (node (lf 83417800140907063963435012) (lf 3539297) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 16107044971) (lf 33538661720085) (lf 33538661720085)) (lf 52232775721031) (lf 140203773452463)) (node (node (lf 121508719730843) (lf 136349106503696) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810909) (lf 68725987057693) (lf 7852564565))) (node (node (node (lf 1089541) (lf 141304224686305) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1925283) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14564237449) (lf 107598678058756990325784612)) (node (node (lf 113809185431687) (lf 3424565) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485359) (lf 16107044931) (lf 7449485359) (lf 7449485359)) (lf 15101206735) (lf 16712016041)) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 999917328870719638) (lf 13577312605488510992432)) (node (node (lf 105014032031895) (lf 15435874328) (lf 105014032031895) (lf 105014032031895)) (lf 8523341871) (lf 139103322218701) (lf 13872496543863466164312))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 89464347790445215167578120) (lf 125355600674856) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1794255) (lf 61029808365639)) (node (node (lf 7674638247921714299016) (lf 3342663) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16040452239) (lf 138552693194836) (lf 16040452239) (lf 16040452239)) (lf 5839167571) (lf 68726792429613)) (node (node (lf 963870386419851410) (lf 3506553) (lf 963870386419851410) (lf 963870386419851410)) (lf 3557105689) (lf 16711885015) (lf 9445818464107210014896)) (node (node (lf 6509830175) (lf 123155772080156) (lf 6509830175) (lf 6509830175)) (lf 499761) (lf 53332689936415) (lf 17114816731))) (node (node (node (lf 11208417415) (lf 3375385) (lf 11208417415) (lf 11208417415)) (node (lf 876603) (lf 12080472116) (lf 876603) (lf 876603)) (lf 15906513101) (lf 1044962122311188646)) (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (node (lf 797232803100295312) (lf 136354475212896) (lf 797232803100295312) (lf 797232803100295312)) (lf 102762974726248130400632852) (lf 1957999)) (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (lf 16845889723) (lf 14967070931) (lf 811091)) (node (node (lf 123156108132496) (lf 117658348077086) (lf 123156108132496) (lf 123156108132496)) (lf 11953940561512599404548) (lf 140202833862863) (lf 139104127525053)))) (node (node (node (node (lf 286739) (lf 1153061709118554302) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 14228414548) (lf 125906229469349) (lf 125906229469349)) (lf 14430036103) (lf 9445746397716005126304)) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315234829) (lf 14228676692) (lf 7315234829) (lf 7315234829)) (lf 14966972615) (lf 16712016103)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 16912449643) (lf 103915996881045) (lf 103915996881045)) (lf 103367511432038939215151174) (lf 9372026984762365821102)) (node (node (lf 8117288054694580748428) (lf 10603446296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 68725718491165) (lf 8121147495))) (node (node (node (lf 2483134469) (lf 1157564758855909600) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 16644333688) (lf 100616656707719) (lf 100616656707719)) (lf 972891882010476680) (lf 130307766132901)) (node (node (lf 1187857) (lf 3375425) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 16912449603) (lf 7449600047) (lf 7449600047)) (lf 123709085573265) (lf 1007723)) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 48934106603545) (lf 132507192107241)) (node (node (lf 8191075032088930599054) (lf 16643981336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200551866551) (lf 121510330736797) (lf 17181909208))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 131952670539816) (lf 128104984289447) (lf 128104984289447)) (lf 1679437) (lf 108203214755541699262988326)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 126458199326806) (lf 7583703087) (lf 7583703087)) (lf 5839151123) (lf 139104396091621)) (node (node (lf 1677910037) (lf 3375485) (lf 1677910037) (lf 1677910037)) (lf 991273) (lf 16711950553) (lf 9445818463007429755056)) (node (node (lf 53328528777233) (lf 15771861020) (lf 53328528777233) (lf 53328528777233)) (lf 565315) (lf 69825364451359) (lf 2072701))) (node (node (node (lf 1122313) (lf 3277083) (lf 1122313) (lf 1122313)) (node (lf 1532077) (lf 138550545711156) (lf 1532077) (lf 1532077)) (lf 13758931085) (lf 62129454243941)) (node (node (lf 15944596496403) (lf 3539287) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959857203) (lf 15301697636) (lf 3959857203) (lf 3959857203)) (lf 119311307530389) (lf 69826572574799)) (node (node (lf 981886983952629915) (lf 10939924496) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 9224371956933029675162) (lf 2056403)) (node (node (lf 417827) (lf 15771877406) (lf 417827) (lf 417827)) (lf 15369674949) (lf 140202699612319) (lf 1139548160517701820)))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 15033720928) (lf 125905692565637) (lf 125905692565637)) (lf 14564253893) (lf 6913040483)) (node (node (lf 918828891648401540) (lf 3326251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992677) (lf 15033983072) (lf 12684992677) (lf 12684992677)) (lf 16040714383) (lf 16175145189)) (node (node (lf 117110136283269) (lf 3424615) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 136355548954736) (lf 846776247694688404) (lf 846776247694688404)) (lf 103367511432038939215052822) (lf 62129856946257)) (node (node (lf 1302559) (lf 12080021528) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 139103322218715) (lf 8523800663))) (node (node (node (lf 9463472261) (lf 3195139) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 17046986878) (lf 127005875364007) (lf 127005875364007)) (lf 1044953874766004360) (lf 1044961022799544484)) (node (node (lf 26939175837705) (lf 3506497) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (lf 132506252353741) (lf 2056427)) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (lf 450585) (lf 66526963769429) (lf 141303419363561)) (node (node (lf 8191210140077751713934) (lf 10469269532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200551833759) (lf 1826911) (lf 8523849851))) (node (node (node (lf 2617434119) (lf 3326221) (lf 2617434119) (lf 2617434119)) (node (lf 8560081976655523119240) (lf 100067638165556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436448781) (lf 131407277777063)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (node (lf 7583703081) (lf 136353804124246) (lf 7583703081) (lf 7583703081)) (lf 14698602707) (lf 139104396091565)) (node (node (lf 32437673631771) (lf 3473789) (lf 32437673631771) (lf 32437673631771)) (lf 4228358203) (lf 8255152219) (lf 958547)) (node (node (lf 6509830169) (lf 139648446742556) (lf 6509830169) (lf 6509830169)) (lf 1614019) (lf 105785658228184424664121374) (lf 14020088513050675216444))) (node (node (node (lf 92918464454791) (lf 3440925) (lf 92918464454791) (lf 92918464454791)) (node (lf 1925295) (lf 116560447045686) (lf 1925295) (lf 1925295)) (lf 8707854109071898083468) (lf 62129454243881)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 121510599237781) (lf 110620845065368920025317422)) (node (node (lf 51129237069845) (lf 13087408144) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860085) (lf 53332555816989) (lf 1728691)) (node (node (lf 1466531) (lf 139648580960286) (lf 1466531) (lf 1466531)) (lf 125907840311429) (lf 9371954918371161129118) (lf 14093884496544902529086)))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 15436374118) (lf 1368103) (lf 1368103)) (lf 15638143175) (lf 59930162520133)) (node (node (lf 43432789811215) (lf 3227955) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218125) (lf 15436636262) (lf 15906218125) (lf 15906218125)) (lf 53331750412305) (lf 15638241449)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 139654620758136) (lf 30239992635415) (lf 30239992635415)) (lf 999917878962176198) (lf 62129722695729)) (node (node (lf 86441664369572614550765582) (lf 14227767320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1564735) (lf 139103053766813) (lf 7986667575))) (node (node (node (lf 10000375941) (lf 3260675) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 13087604776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1695949) (lf 57731273482311)) (node (node (lf 114910844559501) (lf 3227973) (lf 114910844559501) (lf 114910844559501)) (node (lf 11745419407) (lf 14227955796) (lf 11745419407) (lf 11745419407)) (lf 16174948497) (lf 62129722662957)) (node (node (lf 118209782210711) (lf 3408249) (lf 118209782210711) (lf 118209782210711)) (lf 8120623129) (lf 14564384981) (lf 141303419347121)) (node (node (lf 2214846493) (lf 100066027552796) (lf 2214846493) (lf 2214846493)) (lf 4228358193) (lf 53332690001999) (lf 8523833403))) (node (node (node (lf 11208302727) (lf 3277077) (lf 11208302727) (lf 11208302727)) (node (lf 368675) (lf 117659824472116) (lf 368675) (lf 368675)) (lf 7315628109) (lf 127008828350631)) (node (node (lf 10403094675) (lf 3473749) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 126458870415456) (lf 132503030849705) (lf 132503030849705)) (lf 1744981) (lf 139104127393965)) (node (node (lf 10404369013426366930962) (lf 3383707) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819341499) (lf 8255135771) (lf 974899)) (node (node (lf 123705863954577) (lf 98966650126366) (lf 123705863954577) (lf 123705863954577)) (lf 1613893) (lf 123710025195679) (lf 141304224768221))) (node (node (node (lf 11342520453) (lf 3178789) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 5436465167) (lf 66528037642281)) (node (node (lf 29139004465157) (lf 3408225) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824083) (lf 131956831289446) (lf 12550824083) (lf 12550824083)) (lf 972894631594852500) (lf 132507192058031)) (node (node (lf 51131384602653) (lf 125353990062096) (lf 51131384602653) (lf 51131384602653)) (lf 4094009373) (lf 53332555767885) (lf 8121131093)) (node (node (lf 55528894341157) (lf 12080930868) (lf 55528894341157) (lf 55528894341157)) (lf 56630687948871) (lf 12986944728738600517712) (lf 141304358985967))))) (node (node (node (node (node (lf 155653) (lf 140204578824383) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 1335363) (lf 95119098552453) (lf 95119098552453)) (lf 15503843527) (lf 123710025179345)) (node (node (lf 42333143965709) (lf 3326247) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 138550679928886) (lf 3020201997) (lf 3020201997)) (lf 7449731087) (lf 136905372803303)) (node (node (lf 83418980840616371454885892) (lf 3375461) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025196665124454420) (lf 16108052592) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 48934106488855) (lf 131407143362735)) (node (node (lf 88521223348365) (lf 138548129792016) (lf 88521223348365) (lf 88521223348365)) (lf 68723570745373) (lf 68725718556749) (lf 7852564533))) (node (node (node (lf 872488965) (lf 141303956250849) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 16107044899) (lf 100617059377319) (lf 100617059377319)) (lf 14564335753) (lf 107598678076773038304034852)) (node (node (lf 96217938927759) (lf 3506485) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228243495) (lf 16107724912) (lf 4228243495) (lf 4228243495)) (lf 16174948559) (lf 893035)) (node (node (lf 47830836371475) (lf 3408241) (lf 47830836371475) (lf 47830836371475)) (lf 104465887019174) (lf 1777753) (lf 13577312605488510795824)) (node (node (lf 122606218076311) (lf 876568) (lf 122606218076311) (lf 122606218076311)) (lf 8523341855) (lf 123709890863261) (lf 141303956185305))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 1794243) (lf 61029808136231)) (node (node (lf 7674638256168252850316) (lf 3162443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 6107603027) (lf 110016382146554406048989228)) (node (node (lf 963870385950048390) (lf 3539321) (lf 963870385950048390) (lf 963870385950048390)) (lf 8120606761) (lf 15101272277) (lf 8892402629997261095088)) (node (node (lf 2214830105) (lf 125354795368476) (lf 2214830105) (lf 2214830105)) (lf 499745) (lf 69825498701855) (lf 17114816699))) (node (node (node (lf 13355901063) (lf 3408153) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380318609442) (lf 15772057652) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 14027432077) (lf 1071984270166769830)) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328744) (lf 138553498501216) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 102762974708232082422267924) (lf 69826572574823)) (node (node (lf 102814874558611) (lf 3539327) (lf 102814874558611) (lf 102814874558611)) (lf 12550824091) (lf 16846151899) (lf 679987)) (node (node (lf 1335331) (lf 123155906297886) (lf 1335331) (lf 1335331)) (lf 14295867589) (lf 123710025097375) (lf 1153060609606910172)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153061709118423230) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130181) (lf 14362001443) (lf 125905424130181) (lf 125905424130181)) (lf 15503777927) (lf 9445746397715736690848)) (node (node (lf 112710479126669) (lf 3244331) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686309) (lf 14362001475) (lf 11879686309) (lf 11879686309)) (lf 16040714439) (lf 136904835915945)) (node (node (lf 99516339626117) (lf 3506533) (lf 99516339626117) (lf 99516339626117)) (node (lf 103366241173668) (lf 16913358972) (lf 103366241173668) (lf 103366241173668)) (lf 103366625961301253300994070) (lf 9372022478413690945710)) (node (node (lf 8117414157133615939732) (lf 286744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103915996946589) (lf 105181121531399715726917660) (lf 8121147479))) (node (node (node (lf 2483200005) (lf 1157563659344281824) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 16912449571) (lf 127005875314855) (lf 127005875314855)) (lf 1044949476048404616) (lf 130307497435301)) (node (node (lf 26939175854089) (lf 3408193) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449468943) (lf 16913031292) (lf 7449468943) (lf 7449468943)) (lf 15101206733) (lf 1941739)) (node (node (lf 47832446984199) (lf 3539313) (lf 47832446984199) (lf 47832446984199)) (lf 855784546461073558) (lf 66526963769431) (lf 141303419363565)) (node (node (lf 8191210140627843104918) (lf 16912449560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866527) (lf 139103053717661) (lf 16712007896))) (node (node (node (lf 2617319431) (lf 3178761) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 5436448837) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 14362173526) (lf 62125695672361) (lf 62125695672361)) (lf 14430150867) (lf 132507057823949)) (node (node (lf 2214797333) (lf 3391869) (lf 2214797333) (lf 2214797333)) (lf 991257) (lf 1117015867454570708) (lf 974965)) (node (node (lf 6509830173) (lf 131951865233436) (lf 6509830173) (lf 6509830173)) (lf 581699) (lf 69825364418639) (lf 68726792364093))) (node (node (node (lf 22541666230281) (lf 3293467) (lf 22541666230281) (lf 22541666230281)) (node (lf 1925293) (lf 139650057355316) (lf 1925293) (lf 1925293)) (lf 15906611405) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 3391835) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959873587) (lf 15772450916) (lf 3959873587) (lf 3959873587)) (lf 121510330785941) (lf 69826572574767)) (node (node (lf 981886983818403986) (lf 92368640737296) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124085) (lf 1810525) (lf 2056371)) (node (node (lf 811043) (lf 131951999451166) (lf 811043) (lf 811043)) (lf 14295801989) (lf 140202699514015) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 141304359002353) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 15301640227) (lf 125906229436549) (lf 125906229436549)) (lf 15637995717) (lf 15504023779)) (node (node (lf 918828892453732493) (lf 3522863) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611185293) (lf 15301640259) (lf 11611185293) (lf 11611185293)) (lf 8781650092566125265038) (lf 132506789388457)) (node (node (lf 810733704834072708) (lf 3457383) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103366241058964) (lf 138554572243056) (lf 103366241058964) (lf 103366241058964)) (lf 119311441748119) (lf 62129856913489)) (node (node (lf 52231030431771) (lf 12214255640) (lf 52231030431771) (lf 52231030431771)) (lf 851282596235411612) (lf 123709890977949) (lf 8523800631))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 98967321215016) (lf 127005875298439) (lf 127005875298439)) (lf 647245) (lf 1062975421309026468)) (node (node (lf 44531361882121) (lf 3522881) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702671) (lf 123159530176596) (lf 11879702671) (lf 11879702671)) (lf 123709085556881) (lf 1941613)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 991287) (lf 53332287332377) (lf 141303419363505)) (node (node (lf 1318945) (lf 10940022812) (lf 1318945) (lf 1318945)) (lf 140200551768223) (lf 53332690034775) (lf 8389615707))) (node (node (node (lf 4764917767) (lf 3326223) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 12080144436) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6241755205) (lf 128108608413863)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (node (lf 7583703057) (lf 138552827412566) (lf 7583703057) (lf 7583703057)) (lf 14430134419) (lf 132507057627309)) (node (node (lf 50029859676187) (lf 3506557) (lf 50029859676187) (lf 50029859676187)) (lf 4094124083) (lf 6241869851) (lf 1007735)) (node (node (lf 6509830161) (lf 10603487262) (lf 6509830161) (lf 6509830161)) (lf 1630403) (lf 105785658223678075989245982) (lf 14020088513050138345532))) (node (node (node (lf 9731907719) (lf 3522845) (lf 9731907719) (lf 9731907719)) (node (lf 1532067) (lf 117659958689846) (lf 1532067) (lf 1532067)) (lf 5436465223) (lf 66527500754985)) (node (node (lf 46731190542357) (lf 3211615) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 139653278580836) (lf 12148170899) (lf 12148170899)) (lf 119311307415701) (lf 110621361574202983892762670)) (node (node (lf 51131384569883) (lf 116557896908816) (lf 51131384569883) (lf 51131384569883)) (lf 68723570860061) (lf 68725718605909) (lf 137454121795762)) (node (node (lf 1859747) (lf 11274616867) (lf 1859747) (lf 1859747)) (lf 125908377182341) (lf 1843297) (lf 14093884496544902398014)))) (node (node (node (node (lf 1335443) (lf 141304358904033) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 876579) (lf 56628003282983) (lf 56628003282983)) (lf 14564253833) (lf 59930430971973)) (node (node (lf 9961593097067841052678) (lf 3277107) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1433647) (lf 1925187) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 16712081641)) (node (node (lf 47830433718291) (lf 3211631) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642841255) (lf 139654889193596) (lf 105015642841255) (lf 105015642841255)) (lf 999917878962176150) (lf 62129722499121)) (node (node (lf 105014166282391) (lf 14362001432) (lf 105014166282391) (lf 105014166282391)) (lf 8523341883) (lf 123709890928845) (lf 2039929))) (node (node (node (lf 11074117765) (lf 3293443) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 61029942616135)) (node (node (lf 114910844690577) (lf 3211591) (lf 114910844690577) (lf 114910844690577)) (node (lf 16040452263) (lf 15772319828) (lf 16040452263) (lf 16040452263)) (lf 132506252353681) (lf 68727060930637)) (node (node (lf 118209782145159) (lf 3424633) (lf 118209782145159) (lf 118209782145159)) (lf 434217) (lf 136903762043093) (lf 132507057660081)) (node (node (lf 2214846489) (lf 13087506460) (lf 2214846489) (lf 2214846489)) (lf 4228358177) (lf 69825498701911) (lf 17114833147))) (node (node (node (lf 13355786375) (lf 3211543) (lf 13355786375) (lf 13355786375)) (node (lf 385059) (lf 123157382692916) (lf 385059) (lf 385059)) (lf 7315496973) (lf 131407143297191)) (node (node (lf 12013707411) (lf 3490133) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 15033262176) (lf 97318390276241) (lf 97318390276241)) (lf 51132995510293) (lf 8855504637150434525356)) (node (node (lf 10404369013426501148690) (lf 3408255) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 104576584825608357357961242) (lf 1007715)) (node (node (lf 123705863938193) (lf 100066161770526) (lf 123705863938193) (lf 123705863938193)) (lf 55531042086981) (lf 123710025162959) (lf 141304224768189))) (node (node (node (lf 11342585993) (lf 3227941) (lf 11342585993) (lf 11342585993)) (node (lf 3288703013) (lf 12214689846) (lf 3288703013) (lf 3288703013)) (lf 6375989319) (lf 132506789404901)) (node (node (lf 46731190509573) (lf 3473761) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 990909030104334484) (lf 140203907735759)) (node (node (lf 85837127663781805736280084) (lf 126453501706256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107757) (lf 68725987057749) (lf 8389566565)) (node (node (lf 55528357404677) (lf 12214255651) (lf 55528357404677) (lf 55528357404677)) (lf 56630687883271) (lf 12986944728738600517664) (lf 141304358985951))))) (node (node (node (node (node (lf 286725) (lf 140204578693311) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 1597603) (lf 125905692598437) (lf 125905692598437)) (lf 13893165191) (lf 9445746397716005191888)) (node (node (lf 9887797121270329483268) (lf 3375401) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (lf 14027448519) (lf 16175145191)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996995749) (lf 16643981419) (lf 103915996995749) (lf 103915996995749)) (lf 47834326425623) (lf 140203773255855)) (node (node (lf 103914654638229) (lf 139647641436176) (lf 103914654638229) (lf 103914654638229)) (lf 103916399665309) (lf 51132995575837) (lf 7852433461))) (node (node (node (lf 2483101701) (lf 1157564759124410592) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 16107462768) (lf 96218610196615) (lf 96218610196615)) (lf 15638143113) (lf 128108474425509)) (node (node (lf 113811198713999) (lf 3522869) (lf 113811198713999) (lf 113811198713999)) (node (lf 3154436111) (lf 16643981379) (lf 3154436111) (lf 3154436111)) (lf 14027448465) (lf 909419)) (node (node (lf 47832446984211) (lf 3441009) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019158) (lf 53332287348821) (lf 13577312605488242360368)) (node (node (lf 122608365592727) (lf 1925144) (lf 122608365592727) (lf 122608365592727)) (lf 69823216705567) (lf 139103322218653) (lf 140754200363224))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 11275165736) (lf 92919941079177) (lf 92919941079177)) (lf 1925339) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252850312) (lf 3195211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62125695688745) (lf 123159664394326) (lf 62125695688745) (lf 62125695688745)) (lf 5704933395) (lf 110016824881924623630434348)) (node (node (lf 963870386419851398) (lf 3187075) (lf 963870386419851398) (lf 963870386419851398)) (lf 8120606745) (lf 136904298930389) (lf 9445818464107209818288)) (node (node (lf 53328528777241) (lf 126454307012636) (lf 53328528777241) (lf 53328528777241)) (lf 1441185969645944864) (lf 69825364451415) (lf 16846119099))) (node (node (node (lf 13356032135) (lf 3424537) (lf 13356032135) (lf 13356032135)) (node (lf 1433773) (lf 131953475846196) (lf 1433773) (lf 1433773)) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 139653010145376) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 102762974726246480931749908) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 9663873040) (lf 120407060603027) (lf 120407060603027)) (lf 16845856923) (lf 14967070875) (lf 111830139851395718072385586)) (node (node (lf 303139) (lf 125354929586206) (lf 303139) (lf 303139)) (lf 15369609413) (lf 140202833862815) (lf 1153060609606910140)))) (node (node (node (node (lf 1106053) (lf 1153061708313116862) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (lf 127008023044231) (lf 9445746396616225063072)) (node (node (lf 95118293049477) (lf 3260715) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685025453) (lf 14362894422) (lf 12685025453) (lf 12685025453)) (lf 16040845519) (lf 15638257833)) (node (node (lf 117108525670533) (lf 3359079) (lf 117108525670533) (lf 117108525670533)) (node (lf 103366241173652) (lf 17046683755) (lf 103366241173652) (lf 103366241173652)) (lf 103367511432038939215151126) (lf 1974385)) (node (node (lf 8117414157133615939724) (lf 1335320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971885) (lf 105181121517887267174711324) (lf 8121147447))) (node (node (node (lf 4630683653) (lf 3162371) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 16912769148) (lf 127004935774343) (lf 127004935774343)) (lf 1044953874094915720) (lf 1062977070778040516)) (node (node (lf 44531361898505) (lf 3440961) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122137102) (lf 17046683715) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16174948557) (lf 1958123)) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450613) (lf 53332287348761) (lf 132507192107217)) (node (node (lf 8191210140627843104910) (lf 17046683672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 105015642808479) (lf 139103053652125) (lf 140754200363224))) (node (node (node (lf 4764803079) (lf 3227913) (lf 4764803079) (lf 4764803079)) (node (lf 792726454291169416) (lf 138549740404776) (lf 792726454291169416) (lf 792726454291169416)) (lf 6241787981) (lf 108203214782563297027211302)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (node (lf 3288702993) (lf 15772336214) (lf 3288702993) (lf 3288702993)) (lf 14698586323) (lf 132507057823917)) (node (node (lf 84628054144109948558278664) (lf 3416479) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8120508441) (lf 1794139) (lf 1007733)) (node (node (lf 2214797329) (lf 136349911810076) (lf 2214797329) (lf 2214797329)) (lf 680003) (lf 52232641437727) (lf 14020088513050675347548))) (node (node (node (lf 9739988966106397196292) (lf 3326235) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433763) (lf 12214362166) (lf 1433763) (lf 1433763)) (lf 14832738445) (lf 57731273498665)) (node (node (lf 29139004465171) (lf 3178845) (lf 29139004465171) (lf 29139004465171)) (node (lf 92484965266054652776169490) (lf 131956697071716) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 117112149942421) (lf 69826438291535)) (node (node (lf 981886983952621714) (lf 98965710602256) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124061) (lf 53332555817045) (lf 1859795)) (node (node (lf 1351843) (lf 136350046027806) (lf 1351843) (lf 1351843)) (lf 15369543813) (lf 9371954918371161194702) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 15302156388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277897) (lf 8634112179769926238370)) (node (node (lf 918828892453707908) (lf 3211569) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218149) (lf 15302418532) (lf 15906218149) (lf 15906218149)) (lf 1712209) (lf 16712016101)) (node (node (lf 954848892909928580) (lf 3506535) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 122610110881991) (lf 62129856716849)) (node (node (lf 86441664369572614550798358) (lf 548888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913260) (lf 139103053766869) (lf 7986798679))) (node (node (node (lf 11074084997) (lf 3227907) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 745551) (lf 1062977070777794724)) (node (node (lf 44533509398541) (lf 3547567) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 16175079633) (lf 68727060930661)) (node (node (lf 100615985488007) (lf 3252619) (lf 100615985488007) (lf 100615985488007)) (lf 3691323417) (lf 66526963769369) (lf 141303419347177)) (node (node (lf 18144022470681) (lf 92369446043676) (lf 18144022470681) (lf 18144022470681)) (lf 1144019321196232862) (lf 69825498701915) (lf 8389615675))) (node (node (node (lf 4765048839) (lf 3522835) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915957384) (lf 13087703092) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7315497029) (lf 131407143526599)) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14698569875) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341811) (lf 6376087635) (lf 974947)) (node (node (lf 88521357631633) (lf 10940039198) (lf 88521357631633) (lf 88521357631633)) (lf 1728707) (lf 123710025195735) (lf 114852565098911132447113276))) (node (node (node (lf 11342520455) (lf 3359007) (lf 11342520455) (lf 11342520455)) (node (lf 1925307) (lf 123157516910646) (lf 1925307) (lf 1925307)) (lf 6376005711) (lf 66528037642341)) (node (node (lf 46730922074117) (lf 3318163) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550856883) (lf 15435915366) (lf 12550856883) (lf 12550856883)) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 33537319477269) (lf 117657408552976) (lf 33537319477269) (lf 33537319477269)) (lf 4094074925) (lf 51133398294557) (lf 8389599349)) (node (node (lf 1351717) (lf 11275624488) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 53332690051153) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597587) (lf 141304224751857) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1925155) (lf 56628540203047) (lf 56628540203047)) (lf 15637995657) (lf 107598678076773038304280644)) (node (node (lf 9961593105863934074886) (lf 3309875) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719399) (lf 1597547) (lf 3288719399) (lf 3288719399)) (lf 62128917192721) (lf 136905372803241)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841239) (lf 972895731106496662) (lf 62129454063665)) (node (node (lf 122606352326807) (lf 15033171992) (lf 122606352326807) (lf 122606352326807)) (lf 8523341879) (lf 139103322218709) (lf 8121147481))) (node (node (node (lf 13221601413) (lf 3326211) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (lf 1794253) (lf 61029942616103)) (node (node (lf 6493974569610265067656) (lf 3227975) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819226767) (lf 131955623329876) (lf 12819226767) (lf 12819226767)) (lf 8855446076609906966672) (lf 68727060930605)) (node (node (lf 819742003734659206) (lf 3449251) (lf 819742003734659206) (lf 819742003734659206)) (lf 434201) (lf 15101272279) (lf 141303419117745)) (node (node (lf 53328528793625) (lf 116558702215196) (lf 53328528793625) (lf 53328528793625)) (lf 516145) (lf 53332690001951) (lf 16980599003))) (node (node (node (lf 10134610055) (lf 3227927) (lf 10134610055) (lf 10134610055)) (node (lf 876591) (lf 125356405981236) (lf 876591) (lf 876591)) (lf 14027432133) (lf 1071984270166999238)) (node (node (lf 14161191059) (lf 3539285) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 15772418144) (lf 132503030833321) (lf 132503030833321)) (lf 102762974726248130400632900) (lf 9298240007368015970476)) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 14967087323) (lf 1007699)) (node (node (lf 88521290514576) (lf 13087522846) (lf 88521290514576) (lf 88521290514576)) (lf 55531042021381) (lf 140202833862871) (lf 141304224653501))) (node (node (node (lf 1155085) (lf 3326245) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 15772074038) (lf 3288702989) (lf 3288702989)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 85837127663781805736230924) (lf 9664552976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8389107741) (lf 53332555767837) (lf 8389566549)) (node (node (lf 88253503491431971867082756) (lf 12215148598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12027664488512300269574) (lf 12986944728738600452128) (lf 141304358985919))))) (node (node (node (node (node (lf 286727) (lf 1153061709118554334) (lf 286727) (lf 286727)) (node (lf 99517145063557) (lf 14227767331) (lf 99517145063557) (lf 99517145063557)) (lf 15503909063) (lf 8302034753247350751392)) (node (node (lf 86321394720901) (lf 3162411) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315365933) (lf 14227767363) (lf 7315365933) (lf 7315365933)) (lf 16040730831) (lf 132506789404841)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995733) (lf 16644923512) (lf 103915996995733) (lf 103915996995733)) (lf 52232641372183) (lf 8855513644349823500462)) (node (node (lf 6936696433977169445004) (lf 10469212184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 68725718556701) (lf 8523817079))) (node (node (node (lf 4630585349) (lf 1157564759124345056) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 16643981347) (lf 127005338443943) (lf 127005338443943)) (lf 1044953874766020804) (lf 125909316706469)) (node (node (lf 927837191354310790) (lf 3350935) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7449468967) (lf 16644595832) (lf 7449468967) (lf 7449468967)) (lf 132506252353743) (lf 876643)) (node (node (lf 47830836371463) (lf 3457393) (lf 47830836371463) (lf 47830836371463)) (lf 100617260679318) (lf 66526426882133) (lf 13577312604388730732592)) (node (node (lf 7010483411371519295630) (lf 16107044888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105015911309471) (lf 139103053717709) (lf 17181909224))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 15771959336) (lf 128104447402149) (lf 128104447402149)) (lf 1053962173398220994) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719377) (lf 125358687682646) (lf 3288719377) (lf 3288719377)) (lf 6107619411) (lf 110016824868412175078228012)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (lf 335897) (lf 16711885013) (lf 9445818464106941382832)) (node (node (lf 2214830097) (lf 10469859356) (lf 2214830097) (lf 2214830097)) (lf 1597507) (lf 52232909938719) (lf 9372081034554964132026))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417379) (lf 136351522422836) (lf 1417379) (lf 1417379)) (lf 15906480325) (lf 1908841)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (lf 102762974726248130400518164) (lf 62129856897071)) (node (node (lf 102815008776339) (lf 86871082516496) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150620029082) (lf 14698569883) (lf 2056419)) (node (node (lf 319523) (lf 126454441230366) (lf 319523) (lf 319523)) (lf 13758931077) (lf 140202699612375) (lf 1153060609606779068)))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 15033172003) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 112711552835717) (lf 3309867) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906250925) (lf 15033172035) (lf 15906250925) (lf 15906250925)) (lf 14966972559) (lf 136905372803301)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517749035156) (lf 17047576702) (lf 99517749035156) (lf 99517749035156)) (lf 103367511405016791359471638) (lf 62129856946281)) (node (node (lf 8117414157133615890572) (lf 11274616856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 123709890978005) (lf 8523800679))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 17046683683) (lf 100617059360903) (lf 100617059360903)) (lf 1044953874766020744) (lf 1062977070778040484)) (node (node (lf 44533509398543) (lf 3473729) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702695) (lf 17047249022) (lf 11879702695) (lf 11879702695)) (lf 14027432081) (lf 1925347)) (node (node (lf 100615985488019) (lf 3391859) (lf 100615985488019) (lf 100615985488019)) (lf 450601) (lf 66526426882073) (lf 132507192107185)) (node (node (lf 8191210140627843072142) (lf 86871887822876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551833775) (lf 9298167940976811278492) (lf 2056315))) (node (node (node (lf 1543626759) (lf 3178765) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881915957412) (lf 139649252048936) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7315529805) (lf 128108608643239)) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (node (lf 7583703085) (lf 131955757547606) (lf 7583703085) (lf 7583703085)) (lf 14295916691) (lf 139104396091597)) (node (node (lf 17044376608787) (lf 3441021) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 6376104027) (lf 958563)) (node (node (lf 53328528744465) (lf 138548935098396) (lf 53328528744465) (lf 53328528744465)) (lf 811075) (lf 69825364418591) (lf 14020088513050675347516))) (node (node (node (lf 9740061023700435124228) (lf 3391773) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1532079) (lf 13087719478) (lf 1532079) (lf 1532079)) (lf 15906480269) (lf 66528037642343)) (node (node (lf 46731190509587) (lf 3277149) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 136354743648356) (lf 12282405043) (lf 12282405043)) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (lf 8389107771) (lf 68725987057755) (lf 1859763)) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (lf 125908377247941) (lf 8265145767599913156766) (lf 14093884496544902529118)))) (node (node (node (node (lf 1335431) (lf 141304358969585) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 15435874339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14564335815) (lf 1876069)) (node (node (lf 25840603766799) (lf 3309873) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906349229) (lf 15435874371) (lf 15906349229) (lf 15906349229)) (lf 62128917192783) (lf 136904835899561)) (node (node (lf 954862087049461892) (lf 3178861) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309015) (lf 138555109113976) (lf 4228309015) (lf 4228309015)) (lf 119311441649815) (lf 62129722695761)) (node (node (lf 86441664369572614550798350) (lf 1597464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1135011022429847708) (lf 121510733455517) (lf 7986798647))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 11274838056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12175328519692063703106) (lf 1892455)) (node (node (lf 97317584773263) (lf 3178821) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 15101206673) (lf 62129722662989)) (node (node (lf 118208171532423) (lf 3375481) (lf 118208171532423) (lf 118208171532423)) (lf 8120623145) (lf 123709622509781) (lf 141303419347153)) (node (node (lf 18144022470673) (lf 98966515908636) (lf 18144022470673) (lf 18144022470673)) (lf 516157) (lf 53332690034719) (lf 8523833435))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915941000) (lf 116560312827956) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5167947789) (lf 131407143526567)) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (node (lf 97318524493969) (lf 125359358771296) (lf 97318524493969) (lf 97318524493969)) (lf 8043744303020015894674) (lf 139104127590573)) (node (node (lf 10404369013426501156891) (lf 3359103) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8254873627) (lf 6376087579) (lf 974931)) (node (node (lf 123705863954589) (lf 92369580261406) (lf 123705863954589) (lf 123705863954589)) (lf 1859779) (lf 140202833862875) (lf 14020088509751603462204))) (node (node (node (lf 92918464454789) (lf 3522847) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944579064430754) (lf 125356540198966) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 7449747535) (lf 62129454227497)) (node (node (lf 46732801155093) (lf 3375457) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 15772467302) (lf 12282388627) (lf 12282388627)) (lf 990910679573217428) (lf 132507192058063)) (node (node (lf 51129505521685) (lf 123154966773776) (lf 51129505521685) (lf 51129505521685)) (lf 8389107765) (lf 68725718605853) (lf 8121131109)) (node (node (lf 55528088969221) (lf 12080021539) (lf 55528088969221) (lf 55528088969221)) (lf 1630279) (lf 53332689952801) (lf 14093884494345342271550)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137479) (lf 1335403) (lf 56628540137479) (lf 56628540137479)) (lf 15638143173) (lf 107598678076773038304280612)) (node (node (lf 87420906365063) (lf 3391797) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259887) (lf 1925315) (lf 4228259887) (lf 4228259887)) (lf 12396716465226540220432) (lf 16175145129)) (node (node (lf 47830433718279) (lf 3342703) (lf 47830433718279) (lf 47830433718279)) (lf 100617327796375) (lf 999917878962077846) (lf 13577312605488510992464)) (node (node (lf 87421577519247) (lf 15301640216) (lf 87421577519247) (lf 87421577519247)) (lf 4228243487) (lf 123709890928797) (lf 8121032793))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 123156577386536) (lf 2751782949) (lf 2751782949)) (lf 1695939) (lf 57731273252903)) (node (node (lf 7674566190327676371080) (lf 3293511) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (lf 1728595) (lf 68726792429645)) (node (node (lf 963857191810515078) (lf 3473785) (lf 963857191810515078) (lf 963857191810515078)) (lf 991285) (lf 136904298930391) (lf 9445818464107210014928)) (node (node (lf 2214846481) (lf 117658213859356) (lf 2214846481) (lf 2214846481)) (lf 516129) (lf 69825498701903) (lf 16980598971))) (node (node (node (lf 11208351879) (lf 3277079) (lf 11208351879) (lf 11208351879)) (node (lf 483363) (lf 126455917625396) (lf 483363) (lf 483363)) (lf 14832771277) (lf 1071984270166999206)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 131956428636256) (lf 132503030800529) (lf 132503030800529)) (lf 102762089264516544363790356) (lf 9298226494919463764140)) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (lf 12819325083) (lf 14832853147) (lf 1007667)) (node (node (lf 123156108132508) (lf 116558836432926) (lf 123156108132508) (lf 123156108132508)) (lf 11953868503918561476612) (lf 123710025162911) (lf 141304224522429))) (node (node (node (lf 15944059559941) (lf 3227943) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315267629) (lf 131953610063926) (lf 7315267629) (lf 7315267629)) (lf 5302181903) (lf 15638257893)) (node (node (lf 46732801122309) (lf 3514795) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074901) (lf 139653412798566) (lf 4094074901) (lf 4094074901)) (lf 1761367) (lf 132507191861423)) (node (node (lf 103914386186389) (lf 131951059927056) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810925) (lf 68725987057741) (lf 8389566517)) (node (node (lf 88255274378863047984037892) (lf 548899) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12027736546106338197510) (lf 12986944728738332016672) (lf 141304358887615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c761fc85b90a11 0x2c7e558852b1565 0x2c7c29885271589 0x494095800a963f) (w 0x8341c583129643 0xbbc1924b238216 0x42c1038312964b 0x2ca63d887f2964f)) (q (w 0x61a595c4c10a19 0x1372596c2910526 0x1fca597c7cd0eba 0x10aa598c7570eba) (w 0x25344824b338d1a 0x142a59ac923120b 0x242285c5110eae 0x14b4285451188d2))) (q (q (w 0x256446f4b378b7a 0x2cee4a6894a9673 0x17ec3e68b3d91f2 0x2d0635f857f167f) (w 0x62c236855d088d 0x1dbc32f4b43830e 0x2d1e37187f0968b 0x2d263f1876909ed)) (q (w 0x255a5a5c7bb0fc5 0x2d3e4a48b4d92b2 0x1e442e787d10fe6 0x4140c34b518f62) (w 0x100428f4b5382ba 0xfac27c4b558bb6 0x2cec4914b578222 0x2d6e38f87cd16b3)))) (q (q (q (w 0x5ae17b82f502d5 0x191259bc11d166d 0x151c52b4b5d8c22 0x151c4cc4b5f94ce) (w 0x15244ce4b619352 0x25344374b639352 0x255c4ac893690df 0x2d9e35087ac96cb)) (q (w 0x237c5b4c95911a5 0x2db64a688aa96d7 0x1f9a5b7c9471189 0x256447b4b718f76) (w 0x17fc5bac95716e7 0x2124496876496ef 0x1eec1c687e6925b 0x24a44724b79902a))) (q (q (w 0xec41944b7b9226 0x2dfe40b87a896fb 0x23525c0c3b10649 0x2e1647c8b83929a) (w 0x2e1e4cf86951351 0x26245c4cb811359 0x2dcc46f4b8b9326 0x19825c6c50916e7)) (q (w 0x263c2038b8f8456 0x2e464c989a11336 0x17f447ec8ff11f9 0xd5c0ad4b9392c2) (w 0x2e244c943578ab2 0x263c3468b908ab3 0x101c28e4b899342 0x2e5649e88d69723))))) (q (q (q (q (w 0x21c60be84e510e2 0x1f425cbc75d0fdd 0xf8c27a4b9992a6 0x2e763dd87e49737) (w 0x9da5cfc4090a3d 0x7b4100820915d6 0x2e8e1ce87f29743 0x22a25d2c5dd173d)) (q (w 0x20545b84ba792b2 0x2eae3bc84e49753 0x4b25d6c9591291 0x1a6c3d6485b90b6) (w 0x2ec61008276975f 0x1fa25d9c3e309f9 0x25644904bb588de 0x1eaa5dcc90d176f))) (q (q (w 0x23d44654bbb8d42 0x2ef61318437111e 0xc325dfc229064d 0x2f0e0848bc185e6) (w 0x139a5e2c2010625 0x224226fc4df0ea2 0x19a273c263107e 0xe3c3f340678452)) (q (w 0x2f1e3c88b189123 0x13da42ec93510b9 0xbbc1864bc98b56 0x10b422e842e9797) (w 0x2f36145827688bb 0x7a44fc94d113d 0x1faa553ca29154e 0x23625e7c5ad0d9e)))) (q (q (q (w 0x138c5e8c9091252 0x2e143004bd38c42 0x269c33a899e97ab 0x2f6617b801e97af) (w 0xc325edc22b0cc5 0x2f7e0878bdd871e 0x9da5f0c2230651 0x1ad44cf4be38752)) (q (w 0x2e9e5d3895697cb 0x1e9a5f3c8ff11b5 0x15ec4d54be99022 0x7b40f7825297d7) (w 0x2fbe49e893a97db 0x24325f8cb831271 0x1edc3f94bf392b2 0x2fde364873e97eb))) (q (q (w 0x111a5fcc771064d 0x223c1314bfb8b32 0x2ede5db8956911f 0x8b412a4bfd8fe2) (w 0x16944484bff8d1a 0x300e14682769803 0xc9a602c4670e7d 0x2f66115840b17b2)) (q (w 0x59626a81650ad1 0x95a26acbf10f41 0xb743a44c0785ba 0x7a605c6d11813) (w 0x5f24eec9d513ba 0xc9c4fe4c0d8b02 0x2f72607c1ef03e2 0x24f44a74bdd85de)))))) (q (q (q (q (q (w 0x304e35a87d69823 0x1f425d9c5a91765 0x2d3c3e74c158ea6 0x30663ec8772982f) (w 0x1b725b6cb6d1295 0x148c3d54c1b88ce 0x17b260fc653183b 0x6bc0d384890aca)) (q (w 0x30861f48630834f 0x1eaa3e2c7c50ee5 0x30963298c238a8e 0x238a613c1c11311) (w 0x30ae4ae8c29927a 0x24d441a4c2d8a12 0x30c6005888b185f 0x1b725f2c62d17c9))) (q (q (w 0x30ce3168631052a 0x1b74147829504ad 0x30de1c68276986b 0x30da61cc33b1321) (w 0x30ee1868c37870e 0x10dc0058c2f118d 0x6c40ea816a985f 0x1f3a0b5c325035e)) (q (w 0xcbc4c94c3d8d66 0xec43b5880e987f 0xc92620c9890ab2 0x310e17b87730ffa) (w 0x1f42622c32d1321 0x31263008c47967a 0x231a5d8cbb1061d 0x1d6c30f4c4b926a)))) (q (q (q (w 0x313e177830e989b 0x1e44628c5bb0a11 0x3156196899298a7 0xe261c4839104ed) (w 0x11c25fdc5ad17f5 0x9dc00f86d90082 0x5840af80d9088e 0x2fec1c4818f031a)) (q (w 0x7c3de81648db3 0x1b640458087088e 0x2dd43f9416597f6 0xe8c2e185ff0db3) (w 0x20f641f883c97f7 0x306a41fc2f301c9 0x95c318828f0e72 0x9da60dc2090c5e))) (q (q (w 0xc3c18683a70522 0x7a62bc2ef164a 0xc340858c59820a 0xdf44c8898705de) (w 0x1dca62dc36906ee 0x23f42fc4c5d85ea 0x2ce44a44c5f92c2 0x2f963598be498c3)) (q (w 0x1f5a473c8ff11cd 0x17ec1ec8be50786 0x234c47b894909ba 0x23fe2bd877d0982) (w 0x23e42fd81c11881 0x316c3e8894b1082 0x1d4c3cc81191326 0x212446f85090a16))))) (q (q (q (q (w 0xfdc26083d311fe 0x31063f6857b0efa 0x1bcc2fb82a90789 0xf8433b87210e4e) (w 0x20bc41988b71236 0x112421b88c3118a 0x203c16887c1088e 0x8ac62d83b1131e)) (q (w 0x268c4d281ef0c6e 0x267a2fbc7ed132a 0x10dc22483db1866 0x2c8441a8837118e) (w 0x17dc4c987990a1e 0x13841ec802d17ca 0x22ac49188d709ba 0x2124420884311be))) (q (q (w 0xf4c4a4894b129e 0x196c329806507ee 0x262c4d28c1f0cb2 0x130420189951346) (w 0x26ac2bd877d134e 0x16cc2dc8c251332 0x101c4cd85bd1312 0x2c8c62c83128bef)) (q (w 0xeac11a82770402 0x203c4c88987056e 0xda41bb837d18b6 0x7bc3e687d70f5e) (w 0x10443d546f3934a 0x26242fb86f317ca 0x1df42bd8c410b7a 0x17cc1e989ab104e)))) (q (q (q (w 0x1964329806503de 0x101c4cd89a70cb6 0x17de60f8c251332 0x69c0d680df0285) (w 0x59415c82b70462 0x7044b289871312 0x125424e81b30396 0x17cc1e985f90bf6)) (q (w 0x16ec4d2806503de 0x2f020b2c99b135a 0x2c9c00f81a7820a 0x263c4c8838f0cb7) (w 0x1bce1e9832f065a 0x30e4419c10517b9 0xbd413b4b219326 0x31060858bdc97cb))) (q (q (w 0x263c590801f1872 0x261c37989930456 0x212447b81650afa 0x1e442dd850911be) (w 0x269c2fb8811135a 0x100c03281ef07a6 0x2664203899b0982 0x5961fb8c1f184a)) (q (w 0x17ec3e883bb1651 0x210c47b894912ba 0x142446f88e31092 0x1ec43be857b0777) (w 0x26b44d587910b76 0x13040b28817103a 0x307c1fb84071336 0xeea0b2cc251332))))))) (q (q (q (q (q (q (w 0x1df43d884c10f22 0x3340aa43bb8af6 0xeec203899a819b 0x205c40e89ad1356) (w 0x30944cc8c1f07ee 0x1f320aac1650b62 0x14543d545f78f62 0x264c11883888a2b)) (q (w 0x72c4c386f31686 0x13842fd80e70366 0x237c42488d311ee 0x17b43c885650a12) (w 0x17cc1e98811135a 0x16c44d2806503de 0x266c26081650912 0x307c6128999080e))) (q (q (w 0x2c944c8456587ee 0x2c864c7833b1326 0x1e6408c89930456 0x212446f85090a16) (w 0x26ac41388ff1002 0x196432985f30aca 0x266c26081650b62 0x26640aa89a7080e)) (q (w 0x5561fb8c1f184a 0x25741778ba31325 0x15843de88430ee6 0x13fc28485ed11c6) (w 0x266a2b2c9ad0b62 0x26ac40885650a2a 0x1d443c2877d1322 0x12241fb874b0e9a)))) (q (q (q (w 0x194c28a81648acb 0xc6c18f8b208a2b 0x1ef44c987730456 0x14542f686f30ac2) (w 0x15ec4c389ab1022 0x12242b281550afa 0x1940f785f302ca 0x266460f86590ca6)) (q (w 0x3f42704155984a 0x1e9a0b2c7850afa 0x5560aa831b8ca6 0x17ea28acb3d0c01) (w 0xcc45284565971a 0x238e0e885fa8de7 0x23fe53b86b514fd 0x1d0424286d3088d))) (q (q (w 0x1382242c3d30e8e 0x311c2fd4b218982 0x1d1c147873e967b 0x30e65b985fa9687) (w 0x1b7a59bc1bd166e 0x9da623c73f1686 0x211c4334c638f86 0x319624e85fe90cf)) (q (w 0x26da379c33d0de5 0x12543004c6781e6 0x31ae5ca894e98d3 0x1acc1ec87cd09be) (w 0x31b63be862f0c62 0x31be3e8875d09c1 0x210c422894f11b6 0x2a450c8a11146))))) (q (q (q (q (w 0x228241ac837106a 0x235c27048378efa 0x2dac62848a19086 0x31c6260879109c2) (w 0x1b7a639c3770fa1 0x1b7e3a0874708c2 0x212447b814b0bf5 0x16ec6388c5111be)) (q (w 0x1f420a5c4c10f22 0x16ec1dd4c5186d2 0x1f1626887c48777 0x1d0a48fc4e7123d) (w 0x11543e64c718d66 0x31de07384de98eb 0x1dca63cc2ef0615 0xbcc00f4c7b86c2))) (q (q (w 0x9da63ec30d164e 0x1ad45244c7f844e 0x211e42388a49903 0x1f32452cc3104c5) (w 0x83c63c4c318d66 0x321619e8a329907 0x1382445c88b04c5 0x32263e68c8798d6)) (q (w 0x322e3be87530eae 0x2524270875d0f99 0x3222646c77d11a6 0x323e3be875f0ec6) (w 0xcc4527822b1509 0x1d6c30e4c91868e 0x231e46384369927 0x32561c5838504ed)))) (q (q (q (w 0x2db43eb4c7d98fa 0x1dac1ae8bb096db 0x1d743e84bb18d62 0x23544a584dd192f) (w 0x24a449348419082 0x1c9c493c8fb11ab 0x7d4189494b8c02 0x326e3b086211933)) (q (w 0x3276578881115e5 0x327e40888171625 0x327c58d881d1629 0x328616d8276993f) (w 0x8ac651c3311505 0x329e1a38a4d194b 0xc32654c0f31395 0xa441864cab807e))) (q (q (w 0x32be40e87a6995b 0x6aa658c03304ad 0x319a05bc1b1016e 0xd1c51a41ab81ee) (w 0x1b5c31741b18662 0x319e3af87f2946b 0x2a659cb8310c5 0x3162416c82f105a)) (q (w 0x325463c830d007e 0x3843b9482f85de 0x329e653815498b3 0x310a65ac1190a15) (w 0xfc00f80dd01ae 0x310e1778c79061a 0x318a59bc5bd166d 0x32cc2704c638d62)))))) (q (q (q (q (q (w 0x7bc118882e9967 0x7bc63e8234905f 0x32de1ec84dc98fb 0x28f265cc33114e5) (w 0x32e41158cbb868e 0x26e265ec155080e 0x29f407380f318fa 0xdf432d89b898fb)) (q (w 0x210c4a787d706d2 0x23fc63e84e111ae 0x324453e88171836 0x1bcc3d5841b0662) (w 0x1940f783d3044e 0x13043be86590ca6 0x30542874c7d8362 0x212442188df129e))) (q (q (w 0x3cc27088d311ae 0xc944da811906d2 0xbbc41783b11886 0x32145278a4713ae) (w 0x52c63e822b068e 0x15ec65e84c1166e 0xf4c653831b0efa 0x196403281ef07ee)) (q (w 0x238a0a5c155183e 0x237c42488f70b76 0x19661fb84c118a6 0x291c519882f1369) (w 0x20be115833d068e 0x20bc2be86591975 0x307c03283d30456 0x26e41c4865a8cb3)))) (q (q (q (w 0x212447b85fb0afa 0x13042dd8c5311be 0x7441988a7314fa 0x6c411383f707a6) (w 0x204464886590de6 0x194c03281ef0f4e 0x24f44324653983e 0x16ec61c8c528cb3)) (q (w 0x20be3dd88088cb7 0x52a421c4c118a5 0x52e0aa84070ca6 0x247a329c11d13b5) (w 0x1fcc15486f10736 0xcc40aa48498fde 0x8ac1a38a3a90cb 0x5540a5886514e2))) (q (q (w 0x8d41778c3a8297 0x30940a5415583de 0x21961f986308297 0x254a46bc53b0f55) (w 0xcc45384845908a 0x1dfc1bb87ce91bf 0x247e1d8880e91c7 0x17fa59bc0890185)) (q (w 0x293a60fc50b16e6 0x1dca612ca3d0b76 0x39261dc4cf05ee 0x203a621c10702ba) (w 0x15f44da4c7d8756 0x15f45ea8164990b 0xe8c3f94bd58982 0x32f635a87cc994f))))) (q (q (q (q (w 0xd8e1b283630ee5 0xd962fd87531719 0x174c21b8b6f11e5 0x2dbe3e18c7c8ba7) (w 0x14225c6c2d30789 0x254c65e4c7d8eba 0x33061488396997f 0x135a609c77b1825)) (q (w 0x2edc3904cc381c2 0x1ec45d14cc58fde 0x26b2663c7910b76 0xcc44ce4c919922) (w 0x20640a5822b14ea 0x2672664c31b1922 0x333651f8ccb868e 0x324440c814b1992))) (q (q (w 0x134c3b9431b8636 0x329e2e78ca69923 0x1c82664cc6b0fa1 0x330c3b94bfd97fa) (w 0x1ac422286af153e 0x6c00b813e9987 0x33463b08644999f 0x3cc4dc4cd38a1e)) (q (w 0x335e29f87a899ab 0x138266cc6e30fdd 0x54c5de4cdb8b0e 0x2edc3924cdd82a2) (w 0x337e49e895c976f 0x1e9a670c5450f51 0xb8a671c6831046 0x339615883b504d2)))) (q (q (q (w 0x339e13282690769 0x33a633e86130cc1 0x33ae007800d027d 0xe5a676cc11120d) (w 0xfc0858c7906b2 0xbbc6558c7899df 0x13442ea85189957 0x4cc269851c99e3)) (q (w 0x33d60998aa699e7 0x2dae5958b6b09c1 0x53267bc8670299 0x2eb44864cb39966) (w 0x184435a86470f9e 0x2eb634a87aa921b 0x321c3e84cf98a92 0x1ec467dc587190f))) (q (q (w 0x143a67fc77d19fb 0x2432325c64b16f6 0x3cc67f490d8ef6 0xbc410a830a9a03) (w 0x1941934d0384d2 0xfc5534d0580c6 0xbbc1868c7901ae 0x342624587089a0f)) (q (w 0x342e37686ef1779 0x197a686c7610c91 0x1a243d54d0f8c26 0x2492689c5491a23) (w 0x191c4888721127a 0x1ec4371890c924b 0x1b8c35a8924921b 0x2cd43904d158c22)))))))) (q (q (q (q (q (q (q (w 0x191268bc61f166b 0x12ac3064d198eb6 0x31ac3ea4d1b8b42 0x24f44834d1d89ca) (w 0x347e676861e920f 0x345a5e8cbd10c39 0x34543bd86b5047e 0x5ea68bc6e30c22)) (q (w 0x337c4884d2182a6 0x255e5b4895699bf 0x345a489c9291225 0x25c66e4b698f1e) (w 0x345e35a87ce812f 0x348e37083f70cc9 0x2b4c58d85cf13dd 0x242649489089a4b))) (q (q (w 0x1eb2494c67d0f55 0xd646604d278d06 0xc32660c30f061a 0x8c41914d298ed6) (w 0x1f44608893a9a57 0x1dd43d8893b8f42 0x3436686850e9823 0x1e82696cb39126d)) (q (w 0x34b42864b6596ca 0x149c2608d2d8f42 0x34c60af83669a5f 0x2caa699c3d90851) (w 0x2d945944d359856 0xf643104b658f0e 0xcc01a83129a6f 0x34ee06b8b249a73)))) (q (q (q (w 0x2fc63d08bf109c1 0x2ada69ec6c90fc9 0x2f3269fcabd0dc6 0x1e2c6974bcd8562) (w 0x35061b48c169a5f 0x20226a1cc6b0f99 0x1dbc1854d458ece 0x35263b7830e9a8f)) (q (w 0x352e34884b50e8d 0xc9a41ec83d0015 0x1e446534d4d8466 0x35461ac83b49a9f) (w 0xc8c37e86f5046d 0xe8c5a84d539012 0x2f8e1d78be29aab 0xa5c6abc4b50e91))) (q (q (w 0x356e13783969ab3 0x33226aec213061d 0xaec1914cc98f62 0x1eec1d788091abf) (w 0x2c9415b83269ac3 0x2e9c3fb4d6385de 0x9da5d3c6e3078a 0x191a6b2c7bf1ac6)) (q (w 0x358c6a84d678c22 0x135466d4d51964a 0x13563bc84c10a4e 0x146a656ccad061d) (w 0xb445d34d698bba 0x8641cc83289ad7 0x1c826b7c7f71adb 0xda464c4d718dc6))))) (q (q (q (q (w 0x13563c584d49933 0x35526b9ccad17c5 0x35d61be85870efa 0x22ca6bbc32f1501) (w 0x258c1e288b3916a 0x35ee1d183c49af3 0x6ba6bec3990645 0x6be1d683290572)) (q (w 0x19226bfcbe31649 0x30ac2864d818c22 0x36162e78ca71b07 0xb8a6c3c7910f62) (w 0x315c6a84d898516 0x362e177830d1ac6 0x30da6c6c7b10fa1 0x34026c7c2ef1ac2))) (q (q (w 0x17c05e4d018982 0x3743b94d9180b2 0x51400a81409b27 0x208c5b187a88283) (w 0x26a42f982d1134e 0x4520a2c3470692 0x365e00a8d95801a 0xc8a6ccc3af1a55)) (q (w 0x15243d44d9b80c2 0xd1c1a489a91b3b 0x199c5b48b869b3f 0x2d8c68987ab1342) (w 0x26ac40c89ad0be6 0x26a441189a7103e 0x244649e891096d3 0xd1c1a48b691b3d)))) (q (q (q (w 0x1de46974145828a 0x2e1e2ce84f696d3 0x2daa5b2c77516c9 0x2db41e24b6b8982) (w 0x35e46534b6d8d6a 0x34be3c883a30f62 0x211646d88450fad 0x2ca243bc8b510ed)) (q (w 0x1ec43f848db982e 0x26441a68a66982f 0xd0c1a089a89af3 0x15245d743419af2) (w 0x35e61a389908687 0x329a5e3c78b178d 0xdf44dc4ca78f62 0x1bf46314d9f9506))) (q (q (w 0x27126d0c80d1016 0x22e26d1cafd06fa 0x312e1f084371896 0x318c13b83ab1015) (w 0x369e2e78b289b4b 0xa4e01d82930429 0xa4a01ec03d0a21 0x1ac43e3429383da)) (q (w 0x1c2e356870a8a23 0x1c1a207c3d3081d 0xf5c30a47078d5a 0x135e1ea84d68c2b) (w 0x2d521fac3d107e9 0x7bc11a47c78a7a 0x8e60f78238846b 0x1c2211bc1ef046d)))))) (q (q (q (q (q (w 0x1aac36d47098d5a 0x1b7635586dc8db7 0x85a10ac1ed0429 0x7b45e6421783da) (w 0x2f363568d0896ab 0x1b1a1a1c8230685 0x1a8c36246c78d46 0x1b0e35186c28d8b)) (q (w 0xbb2110c1e70441 0xf241f042ed83d2 0xff61e583fc87c3 0x7f21ffc3cb07fd) (w 0xf241ef41fd83ca 0x1bc635286f087bf 0x2e920ffc1e503fd 0x1d45ff4ba58a7a))) (q (q (w 0x210e292884297ff 0x2c72684c78f168d 0x1e1c3f94b1d8f2a 0x2e8e3c98ba29b53) (w 0x336a6d5c5410f55 0x1e446534cdb8efa 0x30463c38c10994f 0x12126d3c7911b4d)) (q (w 0x1aac61a448584d6 0x340e1398d02986b 0x34025eac52517a9 0x19a468a4d018a52) (w 0x2436334890c9a2b 0x2f625a0c77b1681 0x14941dd4bd987a6 0x192e3ca864a8777)))) (q (q (q (w 0x2db2644c77d1911 0x1e3c6b54b6d8ef6 0x2e9e3c78ba69ad7 0x315a685c6a51a15) (w 0x265c62d4c579ac6 0x20ee41d800a98b7 0x2a418c8310015 0x215406a400b9072)) (q (w 0x20e6443826281ab 0x98a42ac88904c5 0x224c1564263911a 0x221e44c82ec855b) (w 0xbb2444c89b05d9 0x230c21b42ed913a 0x224e4628436911b 0x10da44cc8c9086d))) (q (q (w 0x233421b489b9196 0x156e475855a886f 0x1d9244ec92f0ec9 0x24cc3b248c39262) (w 0x21d64ac88748ecb 0x22722adc94d0ab5 0x24f4461489d929a 0x21ce45a88729187)) (q (w 0xab206ac8b501a9 0x251441c42ad916a 0x22364a2888c9073 0x2152418c9471061) (w 0x251c4494855928e 0x213649a884c9127 0x21fa43dc93510f5 0x24d445c487f926a))))) (q (q (q (q (w 0x22e649a88bc916b 0x2a443c935110d 0x2474131400b923a 0x226648e889884c7) (w 0x22fa435c8f510d5 0x23d441d48bd91ea 0x226e47a889a9077 0x21f2429c8a710a5)) (q (w 0x229c436487d914e 0x220e453888290db 0x7a428c8a710a1 0x10fc00f48a7953e) (w 0xf561ea801e887f 0x7a1e8c3d1003d 0x2a7400f48bf9402 0xf1e1e3801e918b))) (q (q (w 0x7a1e9c3d3003d 0x10ec00f43d787ae 0x110e221801e8877 0x7a464ca39003d) (w 0x2a2400f48cb952a 0x23ae555801e919b 0x7a47acaaf003d 0x2a3400f491d9546)) (q (w 0x24c6537801e925f 0x7a499ca99003d 0x2a4400f4935932e 0x251652a801e927b) (w 0x7a4a3c971003d 0x74223401f9376 0x25365028446803b 0x111a009c013088d)))) (q (q (q (w 0x28844a640198032 0x229e51088a6888f 0x22fa30ac1f30c29 0x287c46248bf83c6) (w 0xf1e50183c6918b 0x23221ebc1f307ad 0x285446548c993ea 0x233650488cc9197)) (q (w 0x23d2475ca2d11d5 0x289448e48f59462 0x24be506892e923b 0x24ca498c9fd1261) (w 0x263449a49339432 0x24f6508893c926b 0x251a4a2c9f91289 0x26cc00f494792d2))) (q (q (w 0x25363c78d14803f 0x2fea486c78f1219 0x1a5c60d49598382 0x25c64c68c5a92d3) (w 0x13f426783eb07a9 0x8524cbc59d09ee 0x26ce1878cad006a 0x4c00c801d154d)) (q (w 0xfb421849bb960e 0x345a500c691096a 0x33041914a038ef6 0x1b8c6b78d66940b) (w 0x28e614b87e69443 0x119c3b48a558db6 0x2a2615882e494df 0x2ffc129828b042d))))))) (q (q (q (q (q (q (w 0xc32546c22d0d1a 0x1dac3e18cad072e 0x824179830e9523 0x2a665f18324952b) (w 0x2a7625a869f085d 0x2a7e3bc87771569 0x1a8c13f84551779 0x294213fc61f0c42)) (q (w 0x297a551c333067e 0xc3a555ca650dc6 0x2fee1778aaf840e 0x306e335867515f1) (w 0x316e1bb837d136d 0x2fe65fc822907a9 0x2bc252aca550fc5 0x295268ac7750eee))) (q (q (w 0x2d2c3dd84f508ce 0x1fc4384d178b3a 0x2d526b7c78107ba 0x95412983230752) (w 0x8ac37a8687168a 0x65404b81989b5b 0x197a04bc1990132 0x36be37a80998456)) (q (w 0xc2a6d8c9090c3d 0x340c1788db3807e 0xf7e45b83de9a07 0x2cec30f875b0f99) (w 0x30ba6dac77b120a 0x326a6dbc4c50986 0x1e0426f84dd01ce 0x1ea264dcb83120a)))) (q (q (q (w 0x1eec4054db98a76 0xfc14a82149b77 0x1f9c3b5830b061a 0x340c1864dbd8fd6) (w 0x16d45fa4d0385e2 0x125c24d843697eb 0x370608288cc9b7f 0x34c22dbc5b70bf5)) (q (w 0x4c40724dc385e2 0x4140ae82f309a6 0x226c48c86c69b8b 0x371e5ba85fa8d8f) (w 0x37262b685b517ea 0x15b46e5c5b50bf5 0x16de2b685b69b9b 0x2e0c5a68b3109c1))) (q (q (w 0x373e2fd88f911ee 0x1f9a6e8c6e10e49 0x15c46e54dd38f7e 0x375614582149b97) (w 0x13da6ebc6e31acd 0x11ac3f34dd9821e 0x37762d38b9a9bb7 0x19126efc11109ed)) (q (w 0x2f26f0c6110dc6 0x18026f1c09f0112 0xe943f94de58936 0x7ac30f8a12874b) (w 0x7d463c41e583ca 0x37a6371871e9bcf 0x187209bc137173d 0x2a4c5548b9f8d6a))))) (q (q (q (q (w 0x18021e7c3c9079e 0x1ec45014deb8af6 0x1ad42bd8db49bdb 0x18042ab8dbe9bdf) (w 0x15f4079817b0bf6 0x37ce3da87d09be3 0x4ec67a4df586e6 0xa7c15087f099eb)) (q (w 0xf341e484dc9bef 0x223448b86c49bf3 0x223446746c58d46 0xec46dd48cf893e) (w 0x37ee353861e922f 0x221e1aa88871115 0x7bc35682bb186d 0x37ce1b78df29bfb))) (q (q (w 0x359a6ffc0530c91 0x24fa700c2a1053a 0x12043224e039212 0x37fa702c47b0903) (w 0x1bd43a34dff80a2 0x3826308861c9c0f 0x23bc07580e90b19 0x3a64638899106a)) (q (w 0x382e188876b0fcd 0x383635486a50fdd 0x383e1cd87b91b51 0x652708c4590c39) (w 0x101c32e4e1382b2 0x1e243088dfe9c2b 0x385e25c842a9bff 0x37ea6c0c7891b01)))) (q (q (q (w 0x10c1e84dfb8d46 0x386e308892c9c33 0x4c00e80191195 0x203c37a882a9c3b) (w 0x1e246b34e1f9016 0x388e37a86629c43 0x3862712c3990fe5 0x1b445ce4e1983da)) (q (w 0x204c5b84e27871a 0x38ae00e83d29c53 0x1b0e44d89190d85 0x197a48cc37b1149) (w 0x389a716c6f90462 0x644974e2f9026 0x38c6566801d0026 0x3632719c3691b19))) (q (q (w 0x4ec28e4e359676 0x2f8c4054e378812 0x389e3dd88131c4e 0x1fd63fb87530fe9) (w 0x1efc3f447f7969a 0x38ee09c89ec9c73 0x1fca71eccdf0fe9 0x33b430e4e3f969a)) (q (w 0x390e39787e49c83 0x340a5e7cbcf1375 0x1efc3f24e4586ba 0x137430d87cc9c8f) (w 0x371e6e38b288c37 0x392663c8cab0429 0x1f92725c6f90cc5 0x393613b8c370da2)))))) (q (q (q (q (q (w 0x170c727c7b11679 0x394e40287729ca3 0x2c946a88ce71c91 0x39562b5818c9aa3) (w 0x201c72bc7670cbd 0x396634188170dea 0x52c40387670cb9 0x205c3418e590dea)) (q (w 0x16fc2da889a9cb3 0x16fc2da88c69cb7 0x15f40798dce9cbb 0x382e1c78e0a9cbf) (w 0x234a3fbc7f711ed 0x14ec27b4e61925a 0x4e45c04e638996 0x399e4088b9c9ccb))) (q (q (w 0x17ea734c29518f1 0x15ec6e74e6b8af6 0x39be2c085fa9cdb 0x39c60f881ed0615) (w 0x2a0a739c76b061d 0xda44204e758af6 0x44400f4c9b9936 0x10247154e77821e)) (q (w 0x4241e94e2b8802 0x39ee2658b569cf3 0x1f3273ec3e70861 0xfd42164e7f8f66) (w 0x42473b4e8188ba 0x197415d82349cef 0x1abc30a42358cc2 0x10bc01b84269d07)))) (q (q (q (w 0x3a1e1fa84269d0b 0x14641eb87fb0ee5 0x42427c4e8999e6 0x2e165c284e09d17) (w 0xe3c08a4e8d8bf6 0xc32747cc4f18f2 0x3a2c1e94db39b66 0x39ec26584090826)) (q (w 0x3a4615f87068827 0x26e26edcddb1ccd 0x3a4e2b5857d1122 0x3a56204813b0a3d) (w 0x2dd62fd8b750fdd 0x399274bc7b10fdd 0x363c7244e9985de 0x3a761d68d2a9d37))) (q (q (w 0x3a7e0878c950619 0x363c74d8e690fc9 0x1c22734c8110f76 0x3cc66d4487890e) (w 0x3a8643d81fc9d37 0x2dbc16e82d904ed 0x38142ff4ea38e86 0x3a8e37a8ea29c0b)) (q (w 0x13721fec05507f9 0x2cba752c90b17ce 0x2e0c3bd86bf07b6 0x11cc3224b2f9676) (w 0x38167028ea788ee 0x326a751c6871d45 0xc40614c9b8ef6 0x88c1914031818a))))) (q (q (q (q (w 0xa1614281fc8187 0x137a6d7c6871b5d 0x191a754c3dd01ea 0x1d6c4078eab8dc2) (w 0x24ea756c7d10f5e 0x197a3abc7570eba 0xc6e3f6865d0636 0x24ee29685bd1679)) (q (w 0x1ff4757c3610a21 0x3ace07084d69d63 0x85275ac8fd1281 0x151c5d74eb787d2) (w 0x3ae66898a42975f 0x1e3c37187b11989 0x3af640f87a89d77 0x2ff275fc8190f51))) (q (q (w 0x2fc25fec6b50f62 0x35ea5f8c5270982 0x20843f14ec19166 0xc9a762c6c91d87) (w 0x1b243f14ec785de 0x1e844a98c149d93 0x30565c1893917ce 0x1acc35a86331481)) (q (w 0x1d6c3b08d1c9d97 0x242c5f384e48ec3 0x1d843ea861d0eba 0x1d7428644e58ef6) (w 0x1ad472087d68ec3 0x14323c1c78306ee 0x5f23eac5fb16e6 0x1a0c3d5490b88ae)))) (q (q (q (w 0x390640e87a89a3b 0x20441698d7b149d 0x35ee72087a91492 0x293c3eb88171901) (w 0x2cf447c87b11676 0xc5c3f94c818bf6 0x1e6459c8b4d0a1a 0x214642880849d9b)) (q (w 0x16c42de851b1479 0xb4c24e894a9d9f 0x3b3c2698a3c9297 0x1b8c3fa4ed18b7a) (w 0x3b561d185c31da7 0x3b5e39289270c01 0x147a76cc69b0f55 0x3b4451e83d51a0a))) (q (q (w 0x27d42d885bd1d9e 0x3b4667687d69d9f 0x32b43b986270429 0x1d743ea4627861e) (w 0xfac75b4edb967a 0x3b766a486309d6f 0xf8276fc4950855 0x1f5a770c82d116e)) (q (w 0x1ee45de45158a2a 0x1fd43f9847d0dd6 0x3b8e59c8b4d0a12 0x1fca772c4cd09f5) (w 0x184c61d4ee78e9a 0x3bae34187a69dd3 0x3bb632e814b0cbd 0x3b3647b874d1d99))))))))) (q (q (q (q (q (q (q (q (w 0x3bbe0e085bd0bfd 0x18ba778c9370f41 0x2ce42864ef38c26 0x3bde34787a69deb) (w 0x7042b24ef9902e 0x19f4309862c9df7 0x28c15780bc9dfb 0x3c063c88b289dff)) (q (w 0x12fc2a38eb709f1 0x8c452187950a1a 0x358c1d781190646 0x43c74f8c4f195a) (w 0x15ec2c08a3b136a 0x27d4523852d0bf6 0x28cc0d882ef03a2 0x263c1a58a4b067a))) (q (q (w 0x3a22781c8f911c2 0x235c2098e7b1c6e 0x28ec6dc853b0996 0x28cc0d882ef13ea) (w 0x263c1a58a4b067a 0x39ae2998e6a8827 0x28f434d8413104d 0x148c29687ab0f52)) (q (w 0x263c1a58a4b0be6 0x386427d44138f92 0x275c25f812f026a 0x1e443d88d4f0a1a) (w 0x28f408c8f03149e 0x3a7c6278e631ac6 0x15ac2c089b5021e 0x39ac51d84130bf6)))) (q (q (q (w 0x291c47088f912b6 0x6c417781d113ea 0xd2c525833d1466 0xafc6af4413931e) (w 0x4bc09a88c89abf 0x361c52089d70426 0x3c0e08c87510ef6 0x342c10986c11481)) (q (w 0x3c0452188c90736 0x258474e812f0fde 0x14346c388e713ae 0x4641778a3713e6) (w 0x3c163d887911ac6 0x275a783c54709ed 0x12fc6c38f05026a 0x1ec478187cf1e0e))) (q (q (w 0x15bc2098b3b149e 0xc341b48c4f0afe 0x27d474f8d630232 0x14b40d882ef148e) (w 0x26d40878e63147a 0xcf4519856b0b02 0x3c164c7834b1496 0x68c0ce803b0311)) (q (w 0x133c407813f1192 0xc8c1178f070ed2 0x358c6278f05075e 0x357c2b5810f1cc6) (w 0x27d42c089b51d3e 0xcf451982ef148e 0x263c0d8834b1496 0x28f42918f028077))))) (q (q (q (q (w 0x313c73184f7033b 0x13e446b819c8347 0x14443b986270c4a 0x293c6b181a30b2e) (w 0x9bc177830d072e 0x290410982650f92 0x3c0a0cecc4f0ef6 0x132c51e81a38a5a)) (q (w 0xc341b48d8d033a 0x6c46b182ef189e 0xcf4519834b1496 0x36320ceca4f131e) (w 0xdf463c8a3d0346 0x23244da83970276 0x67406b8111021e 0x9bc13287c9149e))) (q (q (w 0xcf451981b11ac6 0x444464419d931e 0x1d7449d41a381ae 0x14b43ca87d50ea2) (w 0x4cc0978a3d13ae 0x205c404493b8232 0x1f4435a87af1492 0x84c520877b0fae)) (q (w 0xc341b4893b1192 0x8bc52181a3189e 0x6741d783230462 0xbbc0e88d631abe) (w 0x292c19e8a330362 0x104c59d898f0696 0x205c6a9419d8076 0x1f5c52786b51492)))) (q (q (q (w 0x29041ae877b1b1a 0x32b46608d5d04ee 0x1f240068cab0222 0x27d474f89b506fa) (w 0x3ba2117ca4705de 0x85413b8a4306ba 0x313c1868cad1276 0xdf40e881a31192)) (q (w 0xbbc4fa8e9f136a 0xec0ce822f148e 0xd2c52584131676 0x263c0d8833d1466) (w 0x2c405e896a8347 0xf140a682c30163 0x5f4459886700fa 0x33042fd80e71202))) (q (q (w 0xc8c0ef852d0732 0x17409a8057147a 0x4640d1813b00c2 0x21bc3e481d10be6) (w 0x26d41be803b0826 0xbbc4fa819d1d3e 0xcf45198a470362 0x2ac4b541a3931e)) (q (w 0x4740cc8d91029a 0x293c5c089d703be 0x2d341e28f010586 0x23dc459886710ee) (w 0x17cc29685fb1202 0x4244648399064e 0x5f403e8b3b045e 0x68c5928cc101ce)))))) (q (q (q (q (q (w 0x26d41be81d10f92 0xbbc4fa819d1d3e 0xcf45198a470362 0xec4c7834b1496) (w 0x1472055c41310de 0x28f429d886f8996 0x4244648d050156 0x8bc0d18b251982)) (q (w 0x291c01d819d1d3e 0x28cc0d882ef13ea 0x263c1a58a4b067a 0xee2098b3b0f92) (w 0x3400a81151981 0x14847418e528157 0x13045f18a3d041e 0x373c2708a4f097e))) (q (q (w 0x32541868c7901ce 0xc9c1cc82330156 0x27d45238b251ac6 0x104c5c187c903a2) (w 0x28ec2bd877d0a66 0x28cc1778d050076 0x2ae4c781b1067a 0x138452780e71ae5)) (q (w 0x275c26083991b4e 0x18409a8a3d0646 0x27d452380ab0276 0xcf451981b105de) (w 0x1df429984131706 0x39ac47b8b4d0af6 0x263c0e8803b1476 0x290464088088157)))) (q (q (q (w 0x232464a8d5d1abe 0x28f40798133136a 0x1d745f18b2b09c2 0x1f4452787af0ea6) (w 0xc3465683691b1a 0x6c417789f5148e 0xd2c525833d1466 0x14cc2098b3b1706)) (q (w 0x23dc59c857b0efa 0x74401d8a3b1cd6 0x67608c80ab131e 0x23243ae8c511955) (w 0x67407380d709c2 0x2e0c19e8a330362 0x263c29984131676 0xec51d857b0efa))) (q (q (w 0x414464419d8156 0xdf465581a3936a 0x13843ae87d106d2 0x3302117c77d01ce) (w 0x358c117830d192a 0x15ec055819d164a 0x2cec01d8a3b0a66 0x291c3e484131706)) (q (w 0x28cc0d882ef13ea 0x2c201dc98f067a 0xaf415883c503be 0x1f40348399075a) (w 0x2c63ca8b2a8157 0x2f44b585411af5 0x28f409c89d703be 0xae41578a430162))))) (q (q (q (q (w 0x2ae05583230462 0x5340be806900fa 0x22cc43388731672 0x3cc2fd890111ee) (w 0x26d40e885f30a66 0x358c08c836917ba 0x291c177830d186e 0x6c44fa803b149a)) (q (w 0xcf4519834b1496 0x1f7c731407d931e 0x10c313419d9b72 0x1e443ea84bf09f6) (w 0x1f7c3ed8811149e 0x8be186819d147a 0x8bc209c5470f51 0x30dc6b18119189e))) (q (q (w 0xbbc18689f5148e 0x28ec0ce8a3d0a5a 0xec52681d100fa 0x28cc0d882ef061a) (w 0x263c1a58a4b067a 0x151c75b84fc80fb 0x1f42b5857d1476 0x2f746278cad136a)) (q (w 0xcf451981b105de 0x29344c7834b1496 0x424464419d8076 0x2ac0be422f8222) (w 0x219c4398b39029a 0x46448088f71166 0x30dc2be8d630bf6 0xcc01c89b506d2)))) (q (q (q (w 0x27d45238c411956 0xd2c52581d10be6 0xec52681b105de 0x8bc51d853301ce) (w 0x263c19e8a33033a 0x373c3c88ee68157 0x15044088a3d149e 0x2d3434487ab0f4e)) (q (w 0x8dc2be85fb11ee 0x358c19389b50732 0x232406b8105164a 0x8bc51d85330156) (w 0xbbc0e8819d01ce 0x292c19e8a330362 0xec526898f0696 0x189e1198ce88157))) (q (q (w 0x293c6e7878f1dcd 0x291c5928d7f0732 0x17ec47b8b4d13ea 0x4ec0588a3c9277) (w 0x189c521893b0232 0x2ce41778d05041e 0x229249dc5fb11ee 0x373c26283a10736)) (q (w 0x1e0413c8a4f09c2 0x29047248e691d52 0x17ec47c8b831276 0x291451b89f3148e) (w 0x14cc02381d113ea 0x1364747830901ce 0x292c01d8a4d0362 0x2ac00a800d0696))))))) (q (q (q (q (q (q (w 0x22964c7833d1466 0x24ee1778d9b1649 0x19a46848cdf0c8d 0x290c308878f0dc6) (w 0x4d419382190466 0x1fa452487af19ce 0x36f414a8a4f103a 0x291c5208e491cd2)) (q (w 0x24ec1cc82ef13ea 0x23f476f85fe946f 0x18ac5248ed512c2 0x1fa44eb86290d92) (w 0x9dc02c8361074e 0xbbc6828d63064e 0x27d41078be3149e 0x1a3c5fb4c51948e))) (q (q (w 0x125452486e1103a 0x25842ff8ed50fea 0x2c459c88e711ee 0x4ec09a8a3d13ae) (w 0x290c5278c510232 0x28dc107862717c6 0x291c18488a50ad6 0xbbc68281d113ea)) (q (w 0x3a3c299893b0732 0x6c419e8a3309b2 0xd2c525803b149a 0x2ac00a800d131e) (w 0x2f74642807c914b 0xcf451981b1114a 0x1f601d8a4d131e 0x3bda452c0c512d5)))) (q (q (q (w 0x1274452496b903a 0x363c3f348a5892a 0x3bd25fbc7bb1022 0x17fc4ac88f70eba) (w 0x339445249598f22 0x20745d748a58e1a 0x14b44ac88a51492 0x15c51e89d703be)) (q (w 0x46409d805d026a 0x2ac49d81d10be6 0x28ec5ef834b1496 0xbbc01d8a4d00fa) (w 0x263c19e8a330362 0x18a43f448a5949e 0x9dc29183610f56 0x28dc521820f18a2))) (q (q (w 0xc9c61b823318f2 0x291c5fb88a51ac6 0x293417781d113ea 0x292c055893b0076) (w 0x6c419e8a330696 0x193c30a40ab931e 0x22943b983270c4a 0x1f7c40887d918f2)) (q (w 0x13c427587ab0f52 0x1f451d819d0156 0xbbc523803b149a 0x292c19e8a330362) (w 0x8da01dc98f0696 0x184464407d80c2 0x2ae192832301ae 0x3bb20cec6d90bf5))))) (q (q (q (q (w 0x1e9a275c67d0c26 0x2dec32246158cfa 0x1e3c66c46258a16 0x18443bd8b9e8c9f) (w 0x1f663c88b6a8db3 0x1e9a452c6951b55 0x2dee40b8a378d36 0x2e7e4c7834b1496)) (q (w 0xec2de85411479 0x263c1a58a4b0f52 0x202c6af8c6297bf 0x8da5fbcbe3101a) (w 0x203449d83230ca2 0x9945ef89d70762 0x27d452387a717ee 0x28cc177803b0b62))) (q (q (w 0x6c41a58a4b067a 0x31a42154bdf931e 0x2e0c34488f918a3 0x1604260877d09c2) (w 0xcc4da814b1476 0x8dc073822f0082 0x7441328cad1646 0xc8c5ef8811149a)) (q (w 0x232474c8a3d0a5a 0x24ec1778b81025e 0x6c419e8a330762 0x31a64c7834b1496) (w 0x3b2c3be884509c1 0x8bc01f80411476 0x23f4628484581ce 0x1dec35a87d712a6)))) (q (q (q (w 0xc3c4d98a410086 0x1dcc25f88451aba 0x26d432b86510b02 0x8dc64a880f0296) (w 0x16c44fa8a4718c6 0x2e7c52481d10076 0xc8c5ef8811149a 0xda474c8a3d0a5a)) (q (w 0x2e0409788c91956 0x6c41d8893b05de 0xcf4519834b1496 0x280a328cc69131e) (w 0x1ad433486111a3e 0xc3c52081f50ef6 0x42c3d786579aba 0x357c1cb8a43101e))) (q (q (w 0x31a4328826f0462 0x4bc4648cab06d2 0xec45c0893b0646 0x28cc177803b0b62) (w 0x2e7c52481b1067a 0x292c5ef8811149a 0x195a328c98f0696 0x32ac1b483970216)) (q (w 0x4cc40788c90f5e 0x9bc1d78d631abe 0x195e52682ef04ca 0x3a0c3b984bf1089) (w 0x15ec2a087ab0d2a 0x32ac51d83690a66 0x4cc65688c9045e 0xc8c1938be30ffa)))))) (q (q (q (q (q (w 0x291c5218657046e 0x28cc17785b113ea 0x2e7c52481b1067a 0x292c5ef8811149a) (w 0x16f451e898f0696 0x195e01d865113ae 0x28f4422c5411a21 0xec32889d70b7a)) (q (w 0x195c4c7834b1496 0x4ec2a08ece8caf 0x16f451e8657001a 0xbbc01d865113ae) (w 0xd2c525833d1466 0x147a328c98f0362 0x195e1778d050a82 0x160466d877d1991))) (q (q (w 0xda461b89b5149a 0x3744648cab1646 0x52c2998521097e 0x195c11782371476) (w 0xc9c07383a704ee 0x4e46c58d63164a 0x293c61285c313ae 0x28cc52582ef0ca2)) (q (w 0x291c0d8833d0696 0xec2d8898f13ea 0x150c1f484f48077 0x2ce45f98cd2845f) (w 0x195e15782368ca3 0x138a51dc1730329 0xe2c6414b9f97a2 0x31461b48de697bf)))) (q (q (q (w 0xbbc65580ab0619 0x263c0d8833d1466 0xec6ce8a3e8157 0x31a64c7834b1496) (w 0xc8c49d8d13046d 0xcf451981b105de 0x28fc4c7834b1496 0x42c6ae4c818076)) (q (w 0x243467c8a409907 0xda464082311486 0xbbc19180ab0432 0x293c0d8833d1466) (w 0x29344118a491032 0xd2c5258c69103e 0x2ae01d8a3f131e 0xc9a437c13b10dd))) (q (q (w 0x33e45254c81826a 0xec51f898f0696 0x147c2ef8d50990b 0xbbc682853f0276) (w 0x24341e0894c9993 0x6c410c82331486 0x208c5248819149e 0x292c634881f149a)) (q (w 0xec51f898f0696 0x39224a6cc851482 0x275c6738ca71a82 0x28f44a68327026a) (w 0xcf451982ef1992 0x206452787b10362 0x290435a877b0156 0x29344118a49190a))))) (q (q (q (q (w 0xd2c5258c69103e 0x253601d8a3f131e 0x25245a68d091d71 0x293c3d888231492) (w 0x31a440f8a4d1032 0x28fc4c7834b1496 0x2ae05583990076 0xdf465581a30619)) (q (w 0x28cc0d882ef06d2 0x31a440f8a4d067a 0x28fc4c7834b1496 0x1f3a0d1c94d0076) (w 0x1dec35a81a30156 0x29343d88c851482 0x208c40f8a4f1492 0xd2c5258c691032))) (q (q (w 0xee4c7803b147e 0x2ae30886690c3d 0x15bc2d984c70fa9 0x153c2aa84e08347) (w 0x2536090850e8aab 0x19d41e78e030f41 0x10427b43cf9526 0x71430049d789ea)) (q (w 0x26541988a6c947f 0x15ec3be8df89483 0xc341798e189487 0x1e9a536c4fb0626) (w 0x15f426f4c698d42 0x1b842754c8581e6 0x15f40e585fa99a7 0x13f266cc5250b76)))) (q (q (q (w 0xc4a086c10d07d6 0x1bd44034d1f8412 0x1bec2f0880c9a83 0x35ce1f484f89aa7) (w 0x20326bdc5e51019 0x3a1a406c6fb0bd6 0x20446dd4d9b9d0a 0x32162998c849b73)) (q (w 0x2e8a6dec1c10bf5 0x239c4b08ba38f62 0x335e40c8cd69bcf 0x146a701c8190f4d) (w 0x1b6a729c51900c6 0x8b43304e6388ce 0x1e9641187a49d0f 0x1b243174e8f8a7e))) (q (q (w 0x3ae634e87a69d6f 0x202a765c6970f4d 0x1e9a403c8071d22 0x1a846114e918cce) (w 0x3b9e0e78c649d9f 0x4da774c40b0859 0xfa427e41378bbe 0x391e3648e469deb)) (q (w 0x18c214cc2990db9 0x1f042b44f038c26 0xa5c36e45698bae 0x3c1e34587aa9e0b) (w 0x1c92784c5410f51 0xddc3eb4f0b85a2 0x3c3e5bb87f49e1b 0x94a788c5bd0bf5)))))))) (q (q (q (q (q (q (q (w 0x134428d4f13845a 0x3c5e25a84309e2b 0x18c278cc22b04a5 0x205c3d34f1b8416) (w 0x3c7e11583269e3b 0xcaa790c683195d 0x8246274f238762 0x3c9e1a589949e4b)) (q (w 0x94a279c4f30c61 0x1e41294f2980ea 0x2b9a796c68d1e57 0x2332797cac70f2a) (w 0x2aec00c8013003a 0x370e1d58dc29e63 0x3cce2d1808b0311 0xc2a79ac2b50e11))) (q (q (w 0x210a79bc20905e2 0xb6412a4f3987f2 0x16c2074f3b844e 0x3cf621384310916) (w 0x1df42bd87b1167d 0x192415382209e7f 0x184c5c74f418c8a 0x3d163d88b749e87)) (q (w 0xcf462a4f478af6 0x309e0e88c269e93 0x3d2e13b83891c71 0x3d3607880ff1079) (w 0x24d27a7c57b1081 0x26940098019003a 0x133c084883e9ea3 0x3d565f1882e9ea7)))) (q (q (q (w 0x1f8c14b835904ed 0x14ac2fd4f578fce 0xfc019824c9eb3 0x3d0e3408f429eb7) (w 0x1c1a5cdc59b1735 0xffa7aec2c10922 0x239c5954f5f88e6 0x14943c885bb0eca)) (q (w 0x7a60f581e90982 0x7ae517890d1445 0x281c7b0c69b1845 0x288c1a18a0f03d2) (w 0x7a60f387b1121a 0x3d8e2c0837d1679 0x26c27b2ce9f1361 0x31e42fd838b0b02))) (q (q (w 0x9dc4b0820111fa 0x274c1cc83a71652 0x46408e8b251ac6 0x1e442968a1d03c6) (w 0xd1c01d81d10b76 0x198c1fb850a9ecf 0x257450b8c290d16 0xe643bd8b2903d2)) (q (w 0x3c9419183691426 0x43c6af8223061a 0x160450389b11d3e 0x28740f185fb1cd6) (w 0x16ec3c8852d05de 0x3d9c1a3803b03a2 0x16041118f6483d3 0xe641db8d8d0646))))) (q (q (q (q (w 0x14345948a070ea2 0x2cec59c8b4d1656 0x3d9c0f488f911ee 0x14b41778a1d03c6) (w 0xd1c01d85bb0f22 0x22fc61b8caa83d3 0x24ec191812f0446 0x353c1cc89d3164a)) (q (w 0x2d34286875d1662 0xbbc50e81e31672 0x35c45f4f658f22 0x88c61b8cab061a) (w 0x78c592893b0646 0x7927b3c2ef143a 0x8243598a230e26 0x3d5c18587e9103a))) (q (q (w 0x79650e81e3186e 0x5640b980af0789 0x6640ca80af813a 0x21dc0f283ad13a6) (w 0x10dc474886910a6 0x1d3423b850d1132 0x1fd45988bf50f5e 0x96c00480070fe6)) (q (w 0xbbc50d89ff04be 0x22a47b383990f22 0x15ac2ff844d1206 0x16ec7b288f70bf6) (w 0x21a442980ae82e7 0x11e42a98899086e 0x1c2ff85fb089a 0x27fc12f825b0012)))) (q (q (q (w 0x1e3c6eb40079436 0x1a2c5118a13142e 0x1eac72086670d2e 0x6640ca80070a46) (w 0x22cc43b891111fa 0x79c4b1895d12c2 0x2fea003c5c30382 0x1a8412a40099eb6)) (q (w 0x5ca0f2c057015f 0x1e9c40f8a0f000e 0x3af450740078d42 0x6ec00385230a5a) (w 0x22fc0998a0b1316 0x2608c800903ca 0x3af20b9c3471315 0x5cc4f9425b8a92))) (q (q (w 0x274c517800902e7 0xeb415b82b1075e 0x3072004c3991ac6 0x340c0f280070496) (w 0xc2c1cc81bb076a 0x274c4c583210232 0x22fc09d8a0b026a 0x32ac177830d01ae)) (q (w 0x78c50e8009186e 0x80473440078fda 0x2461b830b17c6 0x97e17781e3143a) (w 0x3a0c23cc3611b25 0x8a41158277117e 0xbbc50e81e30402 0x1c19381731b27)))))) (q (q (q (q (q (w 0x32ac186825f145e 0x28740048c370616 0x452003c2ef03c6 0x8240b9425f81ba) (w 0x2461b830b000e 0x1e1778a1d03c6 0x3d9c004c34713e5 0x22fa003c0071316)) (q (w 0x274c4d881350216 0x5ce06b81bb0386 0x224f9c5491d7d 0x2f8c1c5830b0402) (w 0x14a42608d87145e 0x24ec09d89d31416 0x42c50388bf026a 0xbbc50e81e3021e))) (q (q (w 0x35c08c80071456 0x18412581e49baf 0xd641588c0283cb 0xec0f28c79049a) (w 0x28740f187ab068e 0x79649d806100ae 0x80463c828d0499 0x28bc1a3803b17c6)) (q (w 0x7942a28a0f03d2 0x4ec03081151416 0x78c006893b00ae 0x28ac6eb80d7143a) (w 0xa347ad41e5800e 0x300e1908cef0497 0x1804054845110a1 0x288c1728c0d1be2)))) (q (q (q (w 0x2e0c40b887311f2 0x7a466d8a2f11ba 0x15245058a0f0982 0x95c291828d0a82) (w 0x88c35087ab0f4e 0x9640028c030646 0x39c1778a1b13fe 0xfc655837d02e6)) (q (w 0x44450385870066 0x28ac06b81e5117e 0x166eb89b1000e 0x288c509890d142d) (w 0x208c34a8845145e 0x5ce5058a0f1032 0x5ca002c0050011 0x1ea40f385290a66))) (q (q (w 0x7aa0b9c5230f56 0x7960f388191046 0x7945098f250011 0xc341b480071456) (w 0x344c50b41e585de 0x220f2cd9d03ca 0x209a0f3c7a70d42 0x91c34e832317c6)) (q (w 0x7ae0048a1d03c6 0x22fc5d88e8318b1 0x78c03082230456 0x81c79282ef061a) (w 0x4cc45f4259989e 0x9540f480571416 0xd645f18b55145e 0xec10382590646))))) (q (q (q (q (w 0x28740f181eb068e 0xc340f28a0f195a 0x1c5158c4f05de 0x282a002c1e7000a) (w 0x206429f8a2f1a02 0x4745c089d283cb 0x13040f48cb3145e 0xbbc66080e70386)) (q (w 0xda40b9877d164a 0x26c40038a2b0b0e 0x28740028d63192a 0x1504505417383c6) (w 0x1a40f28a0f02e6 0x1a843d587a704ae 0xda45158109140e 0xd6413b8291051a))) (q (q (w 0x2c9464a8cc11362 0x1c0f18d63143a 0x95a0b9c2ef000a 0x22fc0f2c0330d42) (w 0x3304193822902e6 0xa3400382ef192a 0x2c941ac82770522 0x28740028d6303c6)) (q (w 0x8246c940078012 0x3140c180c082e7 0xc9c0b980088307 0x1c1868cab0616) (w 0x145928d6305de 0x44455740059316 0x2609d8bbe800f 0x39ea0b9c34b1315)))) (q (q (q (w 0x5cc51341e38a72 0xcc1294005800a 0xac41274173840e 0x7a61188d0e83cf) (w 0xc3a0f5cb970a19 0x83c51a42598ee2 0x26c637a882e917f 0x274e35983690fd1)) (q (w 0x262a4ffc0d906cd 0x1600289fb0662 0x3c724fdce3d0c8d 0x39c6364a078d3a) (w 0x1ec42dd87ee9417 0x284e41387a6941f 0x392a50bc57b1641 0xcf44fb4a1b844e))) (q (q (w 0xfa427d4005800a 0x16002898a93ef 0x19824c5c1bd1e21 0x95a50ec22d0816) (w 0x15e46f24a238406 0x28ae2d287e6944f 0x1632517c7b71139 0x7447ac458d889a)) (q (w 0x150c3064aaf8b76 0xbd46984b21896a 0x300e40b8eea972f 0x193a606c7bf18b9) (w 0x11bc14c4cef99be 0x4de29e81368533 0x3602237c8131361 0x19ac71049b18cd6))))))) (q (q (q (q (q (q (w 0x34c63358dfe9a1f 0x3cca6c0c6871e75 0x1a1c50d4d9383b6 0x265e2a189969437) (w 0x2a426cec6691bc1 0x160c5974a918f76 0x375e3dd8dda965f 0x2a324a6c7991299)) (q (w 0x205468b4a8d801a 0x21063be88409a2f 0x2fc2363c6a30d8d 0x1dd460a4bf18f16) (w 0x1d5e3a88756982b 0x19421e7cd15079d 0x3ec6b746518f2a 0x7ae3c881ea9a2b))) (q (q (w 0x25626b7c1c51cbd 0xd2401d49598b76 0x36763c78d9c9bb7 0x283a6ebc8111bad) (w 0x1d45464a0f8f22 0x2fc63bc8bf0951b 0x3a026b7c5331add 0x26026f0c42d0082)) (q (w 0x2a9a6f2ca4b00f6 0x6326f8ca4b00ea 0x27ea234c46508d2 0x15e421b49fb8f1e) (w 0x34a44484dff8ada 0x34a62d5810f071e 0x32ba710c0051dc1 0x3a0c3b94e3d8d3a)))) (q (q (q (w 0x397e25a86089c97 0x336a73dc3b11015 0x1d7c3b187d118d6 0xabc6504e818efa) (w 0x82479b825304ae 0x1e2c3ca8afa9943 0x3c4615a84869dc3 0x1dca70ecaeb1c39)) (q (w 0xe343f54f338f76 0x12c1104f3b8da2 0x3d9608d850c8097 0x3ad63d08eb50c01) (w 0x142408d83f9185d 0x1742617c0050162 0x39e22e8c89311e6 0x104427b48f38222))) (q (q (w 0x137273cc8f309f6 0x20f471084370ae6 0x31d426e4f67800a 0x31d659d8b830b06) (w 0x13743e8802d1231 0x1459d8b8309c2 0x20b442b81009233 0x11b40494101800a)) (q (w 0x2b52049c4ef008a 0x27c2236c5c30b7a 0x11b623689e10b76 0x1dca277c7010cc5) (w 0x1e3453947f98ff2 0x1c04407478d8f16 0x2a043cc8ad090af 0x2dcc285478d8f1a))))) (q (q (q (q (w 0x31366268a029ed3 0x34b2768ced10155 0x2dcc5954d2d8a56 0x3dae2bd85250bf2) (w 0x484092812b0201 0x12c42d186089edb 0xa7415387248963 0xa9e5bb864e853b)) (q (w 0x147a5bbc37b0fa1 0x1fd228fc05700b6 0x1ae45de4bb7976e 0x14310861f08aa) (w 0x33c62038cf09edf 0x3dc63db85c50fdd 0xffa0d4c1d90351 0x12a40094f739182))) (q (q (w 0x205448b4f758966 0x3dde3b684fa922f 0x3de62ff844d0bf5 0x3372424c0051091) (w 0x146854cdd800a 0x9fe002827e9a17 0x2a416c0051059 0x14418400b800a)) (q (w 0x36de0028db69063 0x20d241ec0051079 0x1441d4835800a 0x223e002888e9077) (w 0x139a04bc005012d 0x1444544e7800a 0x20e600288389117 0x98a42ac00510a9)))) (q (q (q (w 0x145de4263800a 0x221e0028886977b 0x3b8a074c00501d1 0x147a64ee3800a) (w 0x1d663ac8c66800b 0x266a633c6970f55 0x127a7a6c9a90a76 0x224c5de88d1059a)) (q (w 0x3de438a8477059b 0xa844ca86a50bfe 0x139c6ff85fc893f 0x1a9416787150dd2) (w 0x1a8460e45fd8542 0xf1424f89a911a3 0x228c44f88fd1156 0x1ee45fa87f50382))) (q (q (w 0x127e1d185c30fe6 0x3b544d0822b1e91 0x227e19d803b067a 0x3d340ac81651331) (w 0x6640cb8c5301a2 0x23dc43b8b831672 0x120c2ff890111f2 0x1eac378849908fa)) (q (w 0x1ee45fa87f51662 0x373a068c5c30fe6 0x207455e41659bfe 0x2d843d546f19582) (w 0x34437681651147 0x704127889f05aa 0xcf44ca833f0e9a 0x139c161833b0076)))))) (q (q (q (q (q (w 0x21a442a891b112a 0x1fd435282a104c6 0xe8c2e187f30f72 0x7d413d88d10d42) (w 0xcec01d849f0606 0x1d343ac833f067a 0x3461d185c30fe6 0xcec0b2c6a10075)) (q (w 0x225619f88a310ab 0x32bc4d3489f867a 0x2ca419e88a39356 0x22d40fc83e09237) (w 0x138c4638bbd005e 0x1ba43d585231ef2 0x1a94598891b0dd6 0x26543dc8bf50fea))) (q (q (w 0x2e0c3f9874d067a 0xf1445888fd1156 0xc0c068889f0d42 0xcf419d803b093e) (w 0x1d343ac81c1067e 0x26a41d185c30fe6 0x29e2068c33f067a 0x20f224fca770cd6)) (q (w 0x3b40ca8197009e 0x65a076c0f902e2 0x13e0ac8195009e 0x3b42c680f1000a) (w 0x10dc446886d11da 0x17ec2ff8f7908ee 0x23f445488750d4a 0xcfc4d440ed9162)))) (q (q (q (w 0xcec01d40f9867a 0x163641d888e82b3 0x3e243ac8810441 0x22c60ac85231776) (w 0x228a45accaf1355 0x1a841d185c31652 0x21ac027883a9147 0xb3c480888f10ee)) (q (w 0x3c407f88a30bfa 0x2fd435281c101fa 0xa844ca87f30f72 0x13e2e183a30fea) (w 0x13c3cd8b611775 0x26540ac80ed078a 0x2ca43fa81c1067a 0x170c3f987b917ea))) (q (q (w 0x22c407c80d10746 0x34619e899a809f 0x2d1419387ab0a2e 0x2684115868b0cc6) (w 0x1e3c3c887f50dc2 0xe8c2e1804f067a 0x13c19e87931326 0x1a0432f40ed82b2)) (q (w 0x26a22fec6130456 0x13c3c3833d01da 0x3b66578a82809f 0xc0a3c3cc2314e1) (w 0x139c00281f505d2 0x36fc42183fb04ae 0x25942ff899b00f6 0xb3c16985230a82))))) (q (q (w 0x22d44d387ab0592 0x26643c2857b0ada 0x30a442385c31846 0xb0c4b088fd12ba) (w 0x21544ca8159078a 0x258c459833d1346 0xba60e083a3009e 0x26623c9cc1d0bf5)) (q (w 0x2592423c57b1846 0x22d44d382d300f6 0x26841158255108e 0x3d2442a879305d2) (w 0xf14161833d02b2 0x23f41d189631166 0x170c0e0804f12c2 0x13e19f833d1352))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,959366238378991749),(4,968374537145360519),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,7674638256168252850309),(29,1376296),(30,108313439240333),(37,10846928735012546469897),(39,572010483016966175),(51,59848580340445931772117127),(62,1035923583082487959),(73,36724325193856739998499791847440842885),(75,3189150858733424164177580376726053472253952017),(76,8781695141208057634985),(85,107598678099293235598630948),(87,1121493075581255816),(88,103366958029716727928627222),(91,67102393548584484380786833),(97,855784546461147305),(102,10404224882845128286229),(104,14362001461),(106,130869245464505973024653331),(116,168797668150216573936684183442075429158916),(118,9187564043773116645430),(124,2031669),(128,163423802254450952530827460612),(134,990910679572783237),(155,123709487833223),(160,117659959279767),(162,1843241),(165,1121523314164293729),(170,626468388717354948293882445958),(172,1376309),(178,16712015912),(181,549711270910464833507912982670),(185,8560104494653659848837),(193,62870636581021727692275848),(206,2576168112700238546999185020272672),(209,309520676712101926535528972310),(211,103366241001619),(212,68010268423848631332905102),(213,810733700538114069),(215,8191178623676855869590),(216,12215189529),(241,118211795656837),(242,9187271275161513533573),(243,8560149533948669903012),(244,8781695141208258961583),(245,945889557857576023181557948438),(254,10773132750418941878276),(255,10773348923201055662084),(266,1026915284316102788),(267,1026919682631049348),(272,10846928735012546469894),(279,1031448024491663570),(282,70126220951332925597876358),(283,1035923583082487942),(284,1035927981531652230),(293,6973648475517619445893),(300,116010624778388),(301,16980582625),(303,954879129949479044),(305,1806001728584532012),(319,3969690553638714945877731433676775144420655140),(322,10773389459995748507652),(329,125355601207437),(332,138554573168781),(334,13577312602188096593959),(339,2576168111189302646921681460396064),(342,130870278536229392593764366),(358,18611342099260499994968268333337944110),(374,14905230450026009223186),(397,9408961004756541432034),(416,16644472873),(417,16712081633),(427,1270082716897075218),(433,124258908332187),(434,2494976570029928184136791969284128),(452,9335106447525364908189),(466,115457101795695840444506143),(477,4686035998007800537158),(483,80273342496835),(487,76170738896019683243917379),(488,887298196832829572),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(495,1747442840008957956),(496,1459221259950268420),(506,1026937276964839556),(510,1468220762757849127),(511,1468229558850871302),(519,1035945575865442438),(521,17181909205),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,986377388634980484),(547,119860593524899),(558,1044953874564694152),(564,7564052382712339865754),(566,1144031963700273247),(567,1148557009375518910),(572,8338788611661828890771),(576,886400735277397600364078424134),(578,633898146676441616215547707565),(579,1144046262788169902),(591,8486529194685113376822),(600,77380144799411770892746909),(618,37783396443445195127889940),(619,981902380739747986),(623,12544200349672429617172),(626,63140865368410444705342629295335899156),(627,1842030525603495980),(629,1121527164602982497),(631,9408884439712303276198),(633,70126147164367078200475797),(645,12617996333166656798742),(648,1144052860663316666),(650,2535588435190149223542019976560672),(655,999917878961578119),(682,102762974739760578751537172),(684,6567757045053180526616),(685,126035018123768025208995866),(690,2393564522011669832017055712854048),(692,9408852908469007302810),(710,262463237744553761983627837444),(731,106389051204313617334009887),(744,2555846082366163931527589801771038),(745,2555846082063747991168796903096350),(763,14020097521899197530204),(766,1071983720276615337),(778,140754200355045),(781,517285692445250616277695290870702271012946),(786,19608344260406572436277187413438677014),(787,9187519006128649724039),(805,2231322579062941979623303044972566),(807,14093884496544566927454),(808,1022571721747150195846537592854),(809,6715326459403781218327),(811,1035925232349929606),(812,3449113),(813,314466089824209518745889587232),(865,2271899778577775274351287710793772),(866,307042983687519092713074475052),(867,307042076661112988414421516332),(876,107599010140684363347304516),(877,1080994217999302828),(878,1135039063399170220),(879,5192920853161189796119410466226348),(888,9482747966750479745108),(889,12215287833),(899,1080995317645164718),(900,1144046262788145326),(901,1144045712428351662),(939,37783396443447944108728380),(940,1720444882952634419),(944,103367696007569365969592342),(946,129359564235807841105625138),(961,309519165813126866775161995317),(963,1121523862778576950),(966,136353804632183),(978,1121528813937500376),(994,1017933926738911410),(995,123709488226454),(1002,2393564522011669832017055712542742),(1004,2576153250166027710283027342082068),(1018,1720444884026638398),(1019,1589840494832894014),(1020,9482775003198496850098),(1027,77380661420845722727334094),(1030,9445881516149314142367),(1046,1751936540138848260),(1047,1153061709319880894),(1048,1769950938648330244),(1049,1139511323186667667),(1050,1787965337157812228),(1051,93394131665628081068408852),(1052,1751958533056086060),(1053,1823994134176776196),(1054,1842008532686258180),(1055,7748447747163028619411),(1056,126035128795223068785541180),(1057,12618144956902162473030),(1058,16711999703),(1060,63473212966842433723160157218182643756),(1062,3252489),(1064,15089778950056423038980),(1065,3350799),(1067,9408965504507206680751),(1069,118476722705714804257079302),(1070,3252503),(1074,8560320698775009263749),(1075,3547417),(1077,3318043),(1078,3350811),(1079,7969961830873688367239),(1080,19275672131039408277628379748389519372),(1081,3547421),(1082,14905212431228647825414),(1083,3547423),(1085,3252517),(1086,3350821),(1087,3252519),(1089,3350823),(1091,262462330902642123870004674578),(1092,14757656497436332810258),(1093,1783483730447679532),(1094,14352044320389790793794),(1095,1819512527466643500),(1096,9445872513898734067869),(1097,14499618272979467206722),(1098,136894835236888),(1100,14794766178158820032578),(1101,14942340130748496445506),(1102,126035018231867610875183154),(1103,16710795317),(1104,127243722573444371188432916),(1106,16711983319),(1107,129202415255684),(1113,3547457),(1114,1121528813936672792),(1116,3252551),(1118,3318087),(1119,9335097462319832539309),(1121,127243944051482240049889330),(1122,80273342496875),(1123,14610298737421724516418),(1124,756685010740740136),(1125,1026900988382969956),(1126,954843394345042004),(1127,277330608654923736974124138512),(1128,16711491673),(1130,3481969),(1131,136904768676053),(1133,2576175541550174941234547688718396),(1135,116560447045657),(1137,1711436586065690677),(1139,3514711),(1141,1134987379439861884),(1145,7859209291242790887558),(1146,1143994578694602878),(1150,3514721),(1151,8855464076159572877366),(1154,3416421),(1155,3449189),(1156,3481957),(1157,703177750449056501326776868884),(1158,38388006967746293205008422),(1160,3449191),(1161,3481959),(1163,9408979012007553851551),(1164,312047864918742110069964463629549589350593176681988102),(1166,1080944183911415920),(1167,9408965508355497320607),(1170,2393604140929220610521119093817382),(1171,3023201),(1172,136904701681880),(1174,124826092412252981700476978),(1175,963850593599782998),(1176,819735405523927094),(1177,1035908187637710950),(1178,80273342496792),(1181,104465887043719),(1182,1008886589873487968),(1186,810728206269186100),(1187,657604719426961424),(1189,279807093712985204193801535505),(1190,103366404595866019574505497),(1195,3137877),(1196,314466089676631058704939343894),(1204,5213203265182545509298726564601992),(1205,139104932995301),(1208,824232407476969496),(1221,106389051208817217095589913),(1227,9335065928322052685958),(1240,13208413748962578186278),(1241,8412530547011919970441),(1245,1117012568181407864),(1257,1139548159443050557),(1259,990910679573217413),(1262,711649014467035166),(1273,17114800353),(1275,1031445275242807444),(1277,314470019275912684102266372134),(1279,75564874335441879278198931),(1280,8892362091552226476165),(1281,14020088513050473963580),(1282,76169078959302015932661908),(1283,140204444623017),(1285,38552257109160265760026323714493317205),(1287,14093884498193632993367),(1289,9372081033455855272160),(1291,841837009926003066741935742996),(1293,1085494517078286505),(1294,1044962122310951047),(1296,520010943320057725025138860516317256786014),(1297,8560081978854747472005),(1299,106389641527145573804253216),(1301,9445872513899069669533),(1303,1032480380512733986576573022258),(1306,9335097462319832473764),(1307,17181909233),(1308,9445872513899875238061),(1309,5801001907481576369783034735730710),(1311,106389051208817216625811481),(1312,1491011),(1313,12544348973408136634435),(1322,77380587633869427754893516),(1334,66498779337639292866560134),(1335,633901773527709959895014596805),(1348,1080968925809049744),(1350,1040456870329131143),(1352,1148555905836744852),(1354,1031423831812767891),(1356,77077654900915705845399702),(1358,8892344072204706979976),(1359,125358553636981),(1361,12215287929),(1363,1116972980930379896),(1365,8855473082259450224692),(1367,106390158144070977000759321),(1422,103366958043227526810714191),(1423,1008923978503233625),(1424,9445818456959310536864),(1425,99517413433477),(1426,104465887043734),(1427,846776247090651269),(1428,14093884498194169839678),(1429,103367511432038939215175702),(1430,6383316631413488566420),(1431,15385147562958430838861),(1432,1720444882952806462),(1433,8523332619641111781512),(1434,13171484235866900856880),(1435,62870636653085369849487502),(1436,3383639),(1437,3416445),(1438,2535603292888472296343975930331168),(1439,2535603292888878138225496202870816),(1440,309521885785522518650746675232),(1441,9445818464106941382829),(1442,1071984270166614182),(1443,115457101795695841719935038),(1444,77380587570808037050065044),(1445,1153061709319864540),(1446,3383679),(1447,3137917),(1448,314474553190408551085338230815),(1449,56826191963905616159858828),(1450,1053947328648847525),(1451,972894631594729605),(1452,3121521),(1453,2535603292889062664220725840937040),(1454,108203214782563847118823494),(1455,977380083239649332),(1456,119305065365528),(1457,119305065463832),(1458,38388007003775639510253630),(1459,140754200232105),(1460,4464580491881843695638),(1461,2393611563733162676467502080507924),(1462,309519165702405850142901403680),(1463,1148548761762881695),(1464,1153061709319733436),(1465,2892119),(1466,2576168112700718175857000131002400),(1467,14020088513050675216429),(1468,9408979012007419617453),(1469,17114800369),(1470,1148518521434792086),(1471,140204444623064),(1472,1148518522240098454),(1473,3416405),(1474,106691983639995675218427924),(1475,9335065929974743187604),(1476,8338387735761333321752),(1477,6567716499457562624024),(1478,11806425148020893155345),(1479,8560329705973257527465),(1480,1040450275608510614),(1481,14130642861308592652320),(1482,3449173),(1483,75564874335441879613825181),(1484,15790975944126792171580),(1485,1013428677710069965),(1486,1153061709319864508),(1487,19275996696640531701773557191911440404),(1488,6863004042621361627236),(1489,1720444885033271351),(1490,1148541614467235975),(1491,314470925933343354736590848032),(1492,1148557008301686972),(1493,102763159193687218027266068),(1494,16711983320),(1495,140754200436949),(1496,75867068865325044331724948),(1497,972894631258988692),(1498,9335178522163913654413),(1499,314470926191642825358326612016),(1500,3023207),(1501,16711876777),(1502,262470492037476332793191841836),(1503,824256599686299783),(1504,103366240927891),(1505,117110606307475),(1506,846776247359185044),(1507,139654620700759),(1508,9335025395928627650708),(1509,103366375415956),(1510,1144046262788087982),(1511,5192923331156999159598113203921016),(1512,103065206253218178899132484),(1513,19275915559573569796066474858350149652),(1514,29319661241973535297241117),(1515,1080989263015518232),(1516,69822808711137822655037572),(1517,8781695141206178586793),(1518,1139511323186667668),(1519,1031424932129906845),(1520,855784546259771542),(1521,9408893424920318804130),(1522,8633900483645847994530),(1523,3514709),(1524,140204713124072),(1525,1134960438653132824),(1526,127554691555464),(1527,3449209),(1528,4464580490782332067860),(1529,3383655),(1530,14093884494344469831742),(1531,633902377769191259588846256290),(1532,63777589254200074196631684),(1533,824258248953725061),(1534,2576175540341064627155385100779568),(1535,127005405552775),(1536,9445872513899069612189),(1537,140204444623079),(1538,77380144857964063808397509),(1539,8892375573760652378248),(1540,77380144848956864553394345),(1541,77380587593332631719485609),(1542,1139534964633067703),(1543,10939973686),(1544,38388007003775639376035900),(1545,14020088508101866258492),(1546,103065538353158300222816316),(1547,14093884498194169970750),(1548,9482765988852080984242),(1549,1080990362527146085),(1551,240188780625143531241661005846),(1552,1044961022799683748),(1553,16712007893),(1554,9371909852130196578344),(1555,10603995169),(1556,3449175),(1557,3137879),(1558,115759001083088888255889478),(1559,2096542207671053905721006649448592403062715895584928088068),(1560,14020592917858611003484),(1561,623994323983129723818510745796),(1562,76171182140357687318487176),(1563,9335106447525834768546),(1564,12654903335411828588576),(1565,1126024165952250003),(1566,14020592917858611003452),(1567,12214149144),(1568,1139511323186667653),(1569,64383048328718116948459667),(1570,12080046104),(1571,5192920853161189796119410466488524),(1572,2535603292888472287334577115463712),(1573,262473514794756239832709087236),(1574,63145550647122476797166260155119534116),(1575,100617461989524),(1576,100617461145637),(1577,103367843486943064869191750),(1578,12214247448),(1579,70728912771027388083650708),(1580,1126024163603177619),(1581,98966516506685),(1582,1126024165750956215),(1583,14130642861308592717904),(1584,3121495),(1585,1148555905367113890),(1586,106389641527148872540094481),(1587,136904567357609),(1588,17181909161),(1589,3121493),(1590,38552257109160264874569080884609851412),(1591,7708157486397560741648699153154068),(1592,8892402627796626964589),(1593,14020088513050675216437),(1594,1032479776197398126353701290061),(1595,12544457057050414456900),(1596,103366375415972),(1597,1017928977325973682),(1598,103367696007569365969592390),(1599,70730683680981960566825122),(1600,824256599485046919),(1601,1031423832416821381),(1602,12544222866020157857817),(1603,2535603292888287801877792377241620),(1604,309521886043754414385807376404),(1605,37783322674486047780020244),(1606,124523971592764575579807764),(1607,37782916774056632907096084),(1608,1126024166086426771),(1609,107598936367221066481573956),(1610,8633927506343123763357),(1611,14020088509750529646652),(1612,99515734925349),(1613,8458212976799737115084156371116100),(1614,9482747975546707083364),(1615,1157562001888608368),(1616,4746658320650659259604897197334664),(1617,138550679928857),(1618,9298199437583477342233),(1619,1720444885033213983),(1620,8855139778500810186773),(1621,103366375415941),(1622,99517749108884),(1623,139104932995304),(1624,8560081976655388778629),(1625,19275672138467955724088101795205906440),(1626,12618253041644019048518),(1627,102765963206876661629493330),(1628,117659958689817),(1629,117659019165721),(1630,114852565098911132782731356),(1631,129359674934286682879205468),(1632,9298019300196190748820),(1633,1058463574404776087),(1634,2576168112700828914875934930878512),(1635,14093884498192760496183),(1636,5152348602384162128301071193669767),(1637,15033172009),(1638,15033761888),(1639,117658684211351),(1640,108203214782563847118676038),(1641,1121523316177100897),(1642,6715317451105014849557),(1643,140204444491991),(1644,12987079838376353505309),(1645,102763306749625409193877524),(1646,2150128559605231334346751075393563),(1647,3137895),(1648,140754200305877),(1649,136905372786913),(1650,9372026958370261237918),(1651,139650795937950),(1652,1121523316177813670),(1653,117658348609669),(1654,3121509),(1655,13245334269153927553118),(1656,1040455223679320279),(1657,972895730301067411),(1658,9150553435095270719608),(1659,130869466744369514490789896),(1660,16711983329),(1661,2535603292888140214412753074626580),(1662,2576175539735679267542296971943956),(1663,314474552157359355011298205716),(1664,38388006850642804537008153),(1665,1026924081684324520),(1666,109413689344135),(1667,74960337616136971368841336),(1668,14093884496544566927422),(1669,314470321470415540720478142508),(1670,59489889687644719326815724927050891286),(1671,13208413752811003355174),(1672,16711999704),(1673,16711999713),(1674,2048751176628746425861783922286597),(1675,631425893449098665299034153170),(1676,108203399286036679835312198),(1677,9445872500154570481824),(1678,136905372786904),(1679,1031427680908943508),(1680,703177750965524787600768081940),(1681,1040455769877504071),(1682,9372081014208897974367),(1683,1153058409979633880),(1684,1153060607123431581),(1685,1040435979809603759),(1686,2454463750953809599534917992726550),(1687,38388006850629059836379167),(1688,13208413748962577801223),(1689,972891882009985093),(1690,115759001083088888255914006),(1691,107601666485341776270606372),(1692,103366240837765),(1693,855784546662260883),(1694,9445872513900143747260),(1695,8855473099851636269140),(1696,9445881521099398504670),(1697,12581242475301330321500),(1698,1153061708313157822),(1699,124807187701924),(1700,124806717800596),(1701,9445818464106740195504),(1702,1040432131183132807),(1703,1720444884831887391),(1704,76775202085084813036077206),(1705,9445881516150522241214),(1706,38388006981251043833643039),(1707,9445818463007429894320),(1708,77380144830938616478171309),(1709,1135011021691650204),(1710,1031423832416747653),(1711,131403921899695),(1712,9445881522744773197999),(1713,100617462079638),(1714,626473528607483721824894992534),(1715,108203214782563847118823462),(1716,9408852906269715611798),(1717,314470925933343354736590790688),(1718,100615380787239),(1719,314471832406347149468475039769),(1720,111225861386506744800010288),(1721,1031443076219551892),(1722,4686035992510107738141),(1723,136351656640553),(1724,12080021545),(1725,9445881514501254660255),(1726,100617260679231),(1727,77077654900917355112841366),(1728,1085494515534733448),(1729,115759001083088888255889430),(1730,314473646569812802011127865366),(1731,38388006855147505152417814),(1732,1080961229026295973),(1733,76775423446013697147977876),(1734,14020097521899197399100),(1735,633902378470221580884208165026),(1736,6494006103054195196039),(1737,8301958157414907936913),(1738,954848892909928583),(1739,116558702747783),(1740,1148544910854865071),(1741,70126110225840185393381574),(1742,13208440776058035019846),(1743,1135007172124975158),(1744,77380661380303427791585442),(1745,1135033560404377661),(1746,633902377769191254640641196191),(1747,14093884498192089202719),(1748,14093884496545103724606),(1749,16712007895),(1750,77077913385045456571408520),(1751,9408924972110828724393),(1752,128452648465125391567962148),(1753,103366241173637),(1754,126035128867289459990429732),(1755,262468981064678267941168398340),(1756,1148557009912316094),(1757,1153061709319749822),(1758,12986944728738600517663),(1759,123314603042287727034376258),(1760,64079746868077093224218708),(1761,77078245219249011094184093),(1762,968373436358566035),(1763,2576175540340474259280834415018016),(1764,314472436869243447634991497248),(1765,106390158035981287140098077),(1766,106390158035981287140532256),(1767,21103847432788343848839105142306635796),(1768,13577880060690558484528),(1769,1153060607593251003),(1770,1026918033095172228),(1771,1148557009912176828),(1772,8117540287063797440669),(1773,1376377),(1774,1139529467276443853),(1775,8117540287063797440645),(1776,70126110225840184721842312),(1777,435807185773826451725500874887),(1778,1116968032187777040),(1779,1544804499565822007),(1780,111225861386506744800010320),(1781,106390084249003342833516576),(1782,14020097521898996146236),(1783,1032479775865302696979031826468),(1784,9150242661430939549736),(1785,1711436585662906427),(1786,14020088509750529450013),(1787,14093884496544902029359),(1788,12544308438262711230531),(1789,13134604256868827963428),(1790,1139542110049312935),(1791,123314344747336099095494722),(1792,108203214755541699464142895),(1793,140204444549345),(1794,59490092511740755843565005894603890720),(1795,77380661380308928101482672),(1796,107598678076773038438522948),(1797,77380587498728999045275796),(1798,1720444884563615838),(1799,1720444884764835899),(1800,881448370657337264750505599044),(1801,389329884951174371177438968872876080545810),(1802,1071984270166999255),(1803,8892375587506359509128),(1804,108312969494662),(1805,1022575349041176428840361803826),(1806,1026940575633997924),(1807,631425591586668718407550746814),(1808,30225949706249592599789572),(1809,9408924972660920205478),(1810,14094172729670101811294),(1811,631425893486019173392735183010),(1812,1148557009375428796),(1813,70730204196258027511496836),(1814,8892375605650314944687),(1815,1148557009375109293),(1816,981902380337037398),(1817,14020376746176210174044),(1818,15385156583353704218684),(1819,972895731106373767),(1820,1139540462862303419),(1821,9150553435095270621214),(1822,139104932995241),(1823,15237582629114894598206),(1824,139104932995288),(1825,77380587633869978248642737),(1826,1130528863346401448),(1827,9445872508951535780027),(1828,8412562074958963245224),(1829,1126026365982359730),(1830,5192923331761462141452026243301538),(1831,2576175539736011349473519827648544),(1832,2576175539736011340464119670374431),(1833,999917878962176135),(1834,6936696433977169379421),(1835,1130534363924848806),(1836,9408961006405741690977),(1837,122408425186410819356295234),(1838,119688342092277903713206338),(1839,9445818456959444811936),(1840,103065427659189656555765810),(1841,1080994217999245484),(1842,1148536114761842847),(1843,1148557009912430780),(1844,5172640921855320734684142732902562),(1845,106390084249006641368006681),(1846,21104030021517404974869058380454166548),(1847,106390084249006641569333277),(1848,12617949347),(1849,138000857333908),(1850,9297978721614351212598),(1851,959366236432547868),(1852,66498779337645340180627590),(1853,9445881521098123042975),(1854,8560262142083711697029),(1855,14020088509751603462235),(1856,309512818362206001125778497556),(1857,15436906723),(1858,1044953874766020741),(1859,8560329705973257412743),(1860,42706621913894438075605797736637579396),(1861,7969952822025031950483),(1862,2352999702804366491168061698342932),(1863,1121528813937500375),(1864,17181909097),(1865,5192923331759285186911614091829302),(1866,999917878961954951),(1867,14093884498194169970782),(1868,1148536114761867423),(1869,102763306749625409193877529),(1870,1040432131183337631),(1871,70730019575680607756501149),(1872,14646949005897947717636),(1873,42374031010737102727923642424743968927),(1874,107900909459610304393134148),(1875,108203214755541699263078479),(1876,102762421323925919113617413),(1877,108207678930658481849253926),(1878,34714656067124385479087459189928223306220388712486),(1879,1144052860663316671),(1880,1157563659545428159),(1881,981902380739747991),(1882,2454463750953809599533818548191264),(1883,9335137996365948010660),(1884,140754200436905),(1885,314474553079800153585719427120),(1886,139104932864216),(1887,140204444491992),(1888,15975452357973718073375),(1889,9335178533710866424028),(1890,9335178533710396661980),(1891,100617462005910),(1892,9445872513900143747292),(1893,140754200338601),(1894,874024055447212738552437293111),(1895,16711852201),(1896,2535588436701712375976671587041316),(1897,14093884491596093440062),(1898,14093884491596093464607),(1899,2292184663456931934276724996833312),(1900,16712081624),(1901,170160791926406762045179126039182974386198),(1902,8560320682280187363476),(1903,1044943978355556433),(1904,136354877857879),(1905,309054892208587513470924364779992073607717573655773228),(1906,990912328840544404),(1907,106389641527148872540037137),(1908,8560329700475564785799),(1909,140754200436967),(1910,9187550532977523703905),(1911,12986944725439730024479),(1912,15200662117170553880664),(1913,1062977070912282788),(1914,1031445275444158612),(1915,140754200436965),(1916,140204444623077),(1917,2393564522011669832017055712854047),(1918,1121526065091354820),(1919,52896666541324006669254792),(1920,14093884498192559169598),(1921,1044962122512498852),(1922,1135039063399170237),(1923,136904701575337),(1924,17181909207),(1925,13577312605488242360361),(1926,14020088509751603462197),(1927,314470019017617729175188652064),(1928,1144046262788169905),(1929,8560329674634894049415),(1930,999919528296767638),(1931,8892375602351109079176),(1932,8560329682331811217544),(1933,8560320698773868454021),(1934,140204444623080),(1935,1040432131183288470),(1936,139104932995303),(1937,9408663734191356371094),(1938,1031424932129874068),(1939,991299),(1940,1044928033423917191),(1941,1044928033423917189),(1942,1040424433796546693),(1943,1035953272983052388),(1944,981901280825409620),(1945,1148557008368713906),(1946,1144046262788145329),(1947,1031427681311695017),(1948,103367843513969610435764303),(1949,9445872508950931742893),(1950,72241878047170970334658756),(1951,314474552895283167754157989920),(1952,59488916131983744046680402108340305926),(1953,1040457421293019305),(1954,2576175540340953888138649525747744),(1955,2576175540340953888138649257287712),(1956,1490997),(1957,626468995135826796303411855517),(1959,1032479775975951629076266516540),(1960,119860593524760),(1961,959366236768223379),(1962,633902378470239620021729198242),(1963,633901773896631326170330546338),(1964,106389936675054052161806368),(1965,792726454291046533),(1966,131957436235919),(1967,1468229559052197894),(1968,16712081621),(1969,309521886338924840862032855069),(1970,846786653651262990050518048787),(1971,254429624301692745535431551915748568815979434134781956),(1972,13023824702788266934294),(1973,309520676712115436784521445398),(1974,215421516141055859897210675204),(1975,32519705027659348935003224510071125509804759826468),(1976,14093884494345342246999),(1977,1837524728295251974),(1978,8634089656273022886021),(1979,1022438075987951764),(1980,12986944728738331992096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2c3b58223064d 0x19a44fd42e98fd2 0x212a3c9c6110dc6 0x882037c06f105a) (w 0x36aa423c88b10fe 0x14fc75e484b8d42 0x16ec2928dce90ab 0x16cc2b68e8c9147)) (q (w 0x4c00c893c9163 0x1cfa476cadd003a 0x40248dc6cf095a 0x32c029889d05fa) (w 0x2cac01681750c32 0x13743e887cd0a12 0x2e0c59d8c2909c2 0x3d1c507895b12ba))) (q (q (w 0x1e0426089950f62 0x10da60ec7910b76 0x14c2398f4d907a 0x17e401683db0196) (w 0x138426e85091656 0x25845c18c2911fa 0x1e04260895b12ba 0x3d427bdc7910b76)) (q (w 0x39ba7bec5ad0b32 0x4cc28d4e6f8396 0x1fa44d54f7f89a6 0x24d27c0c56b0af6) (w 0x2ffc12a8f8380f2 0xd41274f858d1a 0xd0401d4f8784aa 0x1dbc346865e8683)))) (q (q (q (w 0x31fe0f78c7e9f13 0x18d27c5c5291655 0x11d438f42118422 0x24dc5a686e90fde) (w 0x216a7c6c93f11aa 0x9bc1c948319062 0x32c080439384ca 0x16e42d988c690b7)) (q (w 0x2fd63c88bf49f1f 0xc945f2c22317c9 0x2f9454c4f918652 0x2f8c4074be58652) (w 0x3e562bd8dbc9f27 0x14327cbc11109f5 0x3e663c885cf023a 0x229a7cdc4e90ee5))) (q (q (w 0x36cc186877301ba 0xffa453c6af0d62 0x1fc27cec8c71172 0x1ec45a34f9f9a16) (w 0x2ff63718bfc968f 0x1fc459485c91a15 0x2ca635e8bbc8fe3 0xc9276fc3f71dbd)) (q (w 0x3dca03ec32300fa 0xfdc65a4f73907a 0x4942864cb58656 0x3e8e0a2803a9f43) (w 0x9ac342868d05c5 0xccc53e4fa584e2 0x1cfa7d3c65f0456 0x3bb456e88230976))))) (q (q (q (q (w 0x3ea635786ab0d5a 0x16f440783b113d1 0x27a635686b10b62 0x3ea47d5cddb160d) (w 0x9c413582e305c2 0xb843418faa85c3 0x9ae138826b05c6 0x1ab47768b071f4e)) (q (w 0xb8656e8fa50d5e 0x9c45758ba10c5d 0x9d635786ab04ea 0x26635786ad0131) (w 0x1a2c575c5490f55 0xb841358333160e 0x3e9e1a589a485c3 0xb8453e8fa50131))) (q (q (w 0x1cf4215426b84d6 0x3e96177832285c3 0xa0614082870c3d 0x135a143c33d1349) (w 0xc9c07085131846 0x29f453182ef0ee6 0x11143588331067a 0x26947d38b070d5e)) (q (w 0x144e7d38b070f56 0xc9a7d4c54915b9 0x2ff27d5c2ef1986 0x3a047304bfd8cd2) (w 0x39861be8cdb0b0e 0x291c7d6c3471349 0x3ec61bd8bbc9f5f 0x34361fd812b1a19)))) (q (q (q (w 0x291c7d386a1160d 0x2c1a289c5131f5a 0x15cc3e64fb39f4e 0x1e4c13a4fb58f66) (w 0x3ee62a18a9c9f6f 0x3eee12482430c69 0x135a7dec6e71779 0x1dcc27480dd1096)) (q (w 0x8e43d582ef189e 0x1abc22282710d62 0x3e9c583824304d6 0x2692121c5130492) (w 0x90c1148a7d0662 0x14942fd42438a26 0xa1c53142498af6 0x1f3a121cfaf0486))) (q (q (w 0x3edc11b426b8f62 0x135c59280150732 0x3eac3b98cc30432 0x111413886b105de) (w 0x20745818811161e 0x207c56e8eed15ee 0x16ec35786ad0f4e 0x2c3c40f8add09fe)) (q (w 0xcc453e87a71022 0x308c4d2833d14c6 0x9c44258acc84e3 0x9c64d28347148e) (w 0x23f456689e91cd5 0xa1e3eb89530a82 0x13a6082800909ad 0x1dec4d281d1050d)))))) (q (q (q (q (q (w 0x15ec40b8b030d6a 0x2c2c3d3881915ba 0x13a44e4428784e2 0xda41be8bcb114e) (w 0x308c3b98abb050e 0x291c53182ef04ea 0xcc41a3833d14fa 0x1abc22286b10f56)) (q (w 0xa1e4d282711616 0xedc3c78dc91f3d 0x2d346f98d8d16ee 0x23e447b8b3b165e) (w 0x209c3a184950c02 0x1ab42f981d10af6 0x1ec41218a9b0d56 0x29f404c8af7161e))) (q (q (w 0x1dec1a38a470662 0x308c55d8fa91616 0xcf45238a6304ea 0x1e9c3d58523068e) (w 0x26614389a504e2 0x3422121c5bb0bf1 0x257c50187210772 0x2fcc4898b3b1242)) (q (w 0x1ec437186b5121e 0x2643508a4684e3 0x1adc5de40999f5a 0x30b432742758d72) (w 0x1a412a42878f1e 0x16fc37687ee8773 0x177c29b8606888b 0x4bc62144e98b3e)))) (q (q (q (w 0x1882289c4cf05ee 0x181a0fbc1f707ba 0x51c5f84537896e 0x47c41e45bf96d2) (w 0x1ec432746ab8236 0x1abe164888e8d5b 0x223a358c6b50e3d 0x3eca376c3a10736)) (q (w 0x130463a40998132 0x107420a8634911f 0x229e3ad8646883b 0x2ef24d2c6e30c9e) (w 0x16cc21b49c98b66 0x87e10f8d0c93d3 0x291e15182a90c8d 0x298e08581051195))) (q (q (w 0x245a53ec05310b5 0xfec28749178bca 0x1c9a54dc6ab107a 0x20846004abb8d76) (w 0xf6c70884dc959b 0x984444892c95bb 0x169470542618d52 0xfe42404af79042)) (q (w 0x11f474b4481985e 0x231a581c5cb0a12 0x2c41a82610902 0x9865f98b390982) (w 0x120644c88ef0b15 0x1f3a477c4350b15 0xd541764b078d82 0x1f3e3da87ce86ab))))) (q (q (q (q (w 0x29aa585c34d0075 0xbb2587c9d91702 0x223c21b4b779076 0x30b62e285cb0f62) (w 0x2c1a621c1d11d69 0x8f46b34b0786f6 0xc9c0f78d7e847b 0x24b263ac09905de)) (q (w 0x15447b883ff0c82 0x1d2221acb4d086a 0x1f3a661c6c90d22 0x1cd421347cf86de) (w 0x3e0444888290e6e 0x261c1c785f30ad6 0x34362bd89ab0afa 0x35b64d28d6d1da5))) (q (q (w 0x19826b2c0991ac9 0x38941924e0b8466 0x16147a64e118f5e 0x3002712c0fb0aea) (w 0x1eec53a89b9102a 0x1aa4353892c9f03 0x11cc23e871e8d4f 0xe963dc83a49f3f)) (q (w 0x1fcc23e87b7086d 0x3dc46254fa78fea 0x12027d4c3f90dc6 0x36a43fa87b708fa) (w 0xd5423e889a9f57 0x38343af87590fde 0x1ee41a887f286ab 0x160c2b988c686a3)))) (q (q (q (w 0x1b2434886348eb3 0x389423f81969f5b 0x23ba0b8c17702e2 0x11543eb41778866) (w 0x20d43ac8f6709ba 0x14240168a7c832f 0x24dc5c18b3909ba 0x1de43d08b691272)) (q (w 0x265429384c10f16 0x23be0e088308867 0xc8a53ec1d71cbd 0x143a712c1f103de) (w 0x217c23d85cd025a 0x1304002800b086e 0x1607880ff132a 0x18b242fc7670c59))) (q (q (w 0x9da7d7c6130cf6 0x26462b42778132 0x25a604c896898af 0xe2236fc0990dbd) (w 0x26464a43898132 0x30ce04c8c32992b 0x552623c099188d 0x2645aa41558132)) (q (w 0x2f8e04c8be296ab 0x369261bc099186d 0x2646c54da58132 0x363e04c8d8e9b17) (w 0x2a626bfc0991afd 0x2646d64a998132 0x4e04c80129b5b 0x7200cc0990031))))))) (q (q (q (q (q (q (w 0x264713401d8132 0x393604c8e4c9c4f 0x3a8a74fc0991d3d 0x2647344ea38132) (w 0x38ae04c8e2a9cd3 0x3d5a5fbc09917ed 0x2647aa4f578132 0x3d2e04c8f4a9eab)) (q (w 0x3dd2650c0991941 0x2647c84f758132 0xba604c82e89f23 0x31fa7c9c0991f25) (w 0x2645f24c7f8132 0xbae175892c8133 0x72c21b844b0c01 0xb44ca8101107a))) (q (q (w 0x3ece11d8dda97cb 0x3ede4ca80cb1061 0x2512175c7b505d5 0x4d41944fbf8026) (w 0x2654093885a9f83 0x36d464c87d690b7 0x3f0e6af8f929933 0x3f16009801d1261)) (q (w 0xc347c98d5f186d 0x2f8c4054fc7995a 0x264c40a87bb16f2 0x26444ce89ad1356) (w 0x2bdc53f4fc9931a 0x744754af79372 0x7400c89329f97 0x2a6c21b4fcd8026)))) (q (q (q (w 0x13746fc80eb07b6 0x1de42608ea909c2 0x3262754c5270f16 0x1a1c7114c999676) (w 0x1e8464c89389c47 0x1a4c76e4c998d6a 0x1bf46a54fcf8412 0x3f460348cb29a97)) (q (w 0x3efe00e80191f7d 0x1a4c10286cd0c5d 0x7c40f6830e9fa7 0x81436686349fab) (w 0x82c1294fd78d26 0x3f6e308861e9fb3 0x2f2a7eec3b304ed 0x3a8c53c4fdf9b1e))) (q (q (w 0x276c6da8ea90d66 0x2e0c541899314ee 0x1e8449b8b391272 0x376c3c585270ef2) (w 0x294407b89929d47 0x203c3988f3c9fc3 0x20ac1ec8e1f0e63 0x13643cd84ff0a96)) (q (w 0x262407b89d89c3f 0x297c0758a9a9e7b 0x149c3c584c11322 0x12e434f84309fc7) (w 0x18040e9896500f6 0xf644a088fd1886 0x1e8449c8b8309ba 0x2f2c7514fe58ef2))))) (q (q (q (q (w 0x7d47f284950666 0x16c41898fcf03da 0x39c2d985b90b7a 0x24e45c184dd07b2) (w 0x1de4260878b0f42 0x376c4158bf10a4e 0x13643cd84ff0a96 0xcfc7f14ea38be6)) (q (w 0x10dc70f87671b5e 0x20ac01684950896 0x2a8c1d88fe50f36 0x16e42de85b11e7a) (w 0x37e449b8b390b66 0x1e8449c8b8309ba 0x149c3bc84c10f16 0x152c6ed882b17e2))) (q (q (w 0x17cc26c879b09fe 0x3f9e1a589929c3f 0x88c1158bb10e61 0xf6427f83231c4a) (w 0x2622398c2ef092a 0x1cc41d88fe98696 0x3a8c7f283331fce 0x39c2de85b11c3e)) (q (w 0x1e8449c8b8309ba 0x149c3bc84c10f16 0x152c6ed882b17e2 0x17cc26c879b09fe) (w 0x387e04380448e63 0x3a8e1a583331325 0xbbc4c68cad17ed 0x39c2d88ea30696)))) (q (q (q (w 0x3b727f2c73117e2 0x2a8a76ec2090d32 0x31cc4d54aa39fca 0x31ce3bc834b1fc6) (w 0x112c4478c431355 0xc8c1158c73086e 0xec4405876b0f5e 0x24dc59c8b3b1e7a)) (q (w 0x2e0c26e802d1bf2 0x13043c587a11272 0x2a8c5f885270ef2 0x16c47d98fe50076) (w 0x1cc42d985b90b7a 0x2a8e1998a848e63 0x1cc61a587311359 0x10aa621c34b1355))) (q (q (w 0x1a047814c7380f6 0x4c00c8fca9fc7 0xb746ac83129f97 0x1a7c40d8bf70402) (w 0x26344cf8c99134e 0xbbc3bc899d135a 0x16c46ed834b1e4a 0x1e2c5f880e70e62)) (q (w 0x296a398cea30a4e 0x264264cc99d01ee 0x1cc46acc34b067e 0x3f961a589908e63) (w 0x88c4758c95164d 0x38941918135025e 0x3f9e17783b11702 0x30da398c7311885)))))) (q (q (q (q (q (w 0x1b2431a4feb8dfa 0x39c7e34fed8d26 0x26b44c687bb17e2 0x16c4751834b05de) (w 0x184431047318e62 0x3f0e3dd8fc29f8f 0x3fbe4d380f714c9 0x6ac4c380fd1321)) (q (w 0x297407b899e8357 0x22404586da9fe3 0x2cca7f9c18f0fd2 0x215a7fac4a50806) (w 0xfec00248578766 0x1cc63988d58800b 0x198c24a82c31ba1 0x8ac3468b331f0e))) (q (q (w 0x27bc7f389ce9ba3 0x32b47e18c369fcf 0x3f0e1778bcb1faa 0x2f8c21d82290645) (w 0x39c410082090db6 0x31047148c790fd2 0x1eec177838f1066 0x38a61a589869067)) (q (w 0x15ac6ed8fe71066 0x1cc42be857b0b7a 0x1a7c12a4ff79d46 0x1ad43114ff985be) (w 0x3fee1048fe28c47 0x24d27fec34b1339 0x32545938fff8696 0x3894191812f0446)))) (q (q (q (w 0x3fa41d88b81026a 0x161c71482ef1bb6 0x2f8c06150018e62 0x2f2c1c58c952007) (w 0xc9a803c2ef200b 0x1d62804c1ef199e 0x1b9c7ce500b90f6 0xdbc4d38721177a)) (q (w 0xb741e2834b0f96 0x9e4100824d0586 0x15c191839917c6 0x402409f80470452) (w 0x23544a188b305de 0x143c806c7a1127e 0x24d411483270232 0x2ce427183c90696))) (q (q (w 0x1e8449c89371706 0x401c07381050216 0x149c3c587790982 0x1cc46ed85830a9e) (w 0x40040c890090b9a 0x6cc27f8ea305de 0x2f8c64a8bc4a00f 0x37c0c54bc5875e)) (q (w 0x8a4111813f192a 0x40245e28b250646 0x6fc4b2500f85de 0x80412682db201a) (w 0x46402b8be30a1e 0x24d411483270646 0x414085834b132a 0x1e8449b8b39201e))))) (q (q (q (q (w 0x17348048e29200e 0x130427f90010322 0x153c293878b0ef2 0x161c6ed858305de) (w 0x153e398856b1d46 0x153c18a834b1f91 0x15ac2d88ff71d46 0xb5c05e454f8e62)) (q (w 0x6240c7819f0712 0x153c7f245cd810e 0xb7413b454f867e 0x1a7c128873185b2) (w 0x3f261048c789c53 0x3fde1d683a704ed 0x26b2800c6111e81 0x153e2a790078696))) (q (q (w 0xc4c3b582091fe5 0x23ba7f9c38f061a 0x3d6401680530b7e 0x23f426e8df90a12) (w 0x25040658b831672 0x2da45f88939126e 0x1e2c3bc84c10f42 0x20cc4c345bf8a4e)) (q (w 0x376c4c889ab1326 0x15ac2bd857d0696 0x3eda2dfc54f0b7e 0xcfc2df483381fe) (w 0x2f8c04c45bf8666 0x1d2415a8c368133 0x1b3c256891b0fca 0x1cc437e874491df)))) (q (q (q (w 0x1f9422f8387186e 0x117e3dd86cf0fc6 0x31e237ecbc51649 0x6400f491b8402) (w 0xe227acc013003a 0x22c063818f05ae 0x33544c9500d895e 0x403e0fa861e99ab)) (q (w 0x4741778b8113c5 0x404608c899d14ea 0x4744ed86fd135d 0x39c5b481190866) (w 0x245c7c0443397e2 0x40446ed84331886 0x3f7c4d546fd96d2 0x1bf40b780f319aa))) (q (q (w 0xf12621cbf101ce 0x267c4d081b91c02 0x222c079837d1f6e 0x3c7c13c84330732) (w 0x2647928b81164a 0x376c6f98ea305de 0x2cec4a188b301ce 0x1424029883517e6)) (q (w 0xb406589371672 0x37e45f884c109ba 0x1e2c3d089391706 0x46460785270ef2) (w 0x26aa219c54f16d2 0x1bf462180f3102a 0x4648088c0f0866 0x16fc2a78b6917e2)))))))) (q (q (q (q (q (q (q (w 0x27bc08e89aa8867 0x3d7c23e86b08dfb 0x1aac61788c1086e 0x14c49f88d507ba) (w 0x2ce428483cb16d2 0x149c3bc87a1126e 0x26ba358c4c10f16 0x2c945e28987023a)) (q (w 0x376c75182ef1702 0x310e5b48119181e 0x18d461a84610855 0x24c4104869900ea) (w 0x1ac4082810b14ee 0x376c4c98a7f1372 0x24dc59c850907ee 0x39c27183d90f92))) (q (q (w 0x1e8449c8b830982 0x37e63bc85270f16 0x261c082810b1269 0x2f7c35888ca9c03) (w 0x26bc4f581050216 0xc9c1148e01023a 0x37e417780991702 0x130462180e709c6)) (q (w 0x1e8449c8b831bb6 0x303c3c585270ef2 0x29f2358cb690232 0x26e408e89db0bca) (w 0x2f1253ec81b1326 0x2772621c9871c02 0x26bc5918bc5020a 0xc9c1148c43023a)))) (q (q (q (w 0xbbc04c8b81164a 0x160c2b986b114fa 0x303c2b58ddb0b0e 0x1bf2358cb690232) (w 0xbbc04c8b8116f2 0x46460786b11d46 0x15ac7fe8ddb16d2 0x3f942df854f0866)) (q (w 0x153e3d9855a8867 0x1d1a219c3330865 0x10ca2dfc4b50d3e 0x15c1264433867e) (w 0x1bf61158e228d63 0x1d0253ec6e70e41 0x1d0634386f505ba 0x27425bcc0191f89))) (q (q (w 0x2f744e84c0f8afa 0x401a621c0e701e6 0xbbc78f44338866 0x3c7c3b78b8e9bf3) (w 0x10da7c0c68d1ebf 0x37347bc86ab08e6 0x16ec0a380f50bfe 0x1dac5da41478796)) (q (w 0xc347f982010122 0x2465938313031e 0x2ed6499868d171d 0x30b27e2c22b0645) (w 0x3f7e29387790d56 0x30f631783691879 0x9da7f9c2291f81 0x3fdc5f0501186ce))))) (q (q (q (q (w 0x40561c69013986e 0x53411182d90771 0x405e39882548773 0x297a80cc7bf04ed) (w 0x4d449e501b9da6 0x16ec7fe501d825e 0x3d441e501f8866 0x33c176502181d6)) (q (w 0x37cc2fb8619125a 0x1de401684db1896 0x24d2067c89b0f62 0xf5c5da42ed97f6) (w 0x3d454d8bfb0c33 0x1e2c26082ed01d6 0xfdc1e58b390a4e 0x376c1a582ec976b))) (q (q (w 0x408e7518135025e 0x188430e802b0509 0xa164cf89a10c22 0x75c0c581af1929) (w 0x2ed44e28a1902ba 0xa14810804707f6 0x33c26e856b0b0e 0x2e0c49b8fb30982)) (q (w 0x17142d88b3b120a 0x1ec4447901f0b96 0x24e41e58c2d10fa 0x149c3c584330f42) (w 0x376c6fc8f250ef2 0x3245df82ec8c3b 0x26841ee83fb107a 0x3c9417783cb133e)))) (q (q (q (w 0x1874271834b1bf2 0xf2c6168ddb1706 0x130449b8b390a1e 0x1e2c21987a11272) (w 0x3a8c81187790a4e 0xbb621985cf1fd2 0x2f8430ec12f1269 0x32b461b8ff71fe6)) (q (w 0x26344d58bfb1796 0x2f744e24bb585de 0x270a5dfcdf915fa 0x26227f4caf117ba) (w 0x408e1a58bb5976a 0x173c6ed82ed1d46 0x21f414242ed8866 0x13044ca8c2d019e))) (q (q (w 0x2cec48289371f66 0x24e444785cb0b8a 0x1de43c585270f42 0x3f7a067c4330f62) (w 0x24e406780f51e4e 0x1e2c29387790f42 0x4646fc8f250866 0x33e6ed8ea305da)) (q (w 0x267c4d08d312001 0xc4c0af8ba0850b 0x75c0d78c950316 0x3c947ea89c313ca) (w 0x220c1428fdf07ba 0x13542b583c9185a 0x13040678bf109c6 0x2fcc49c8b831f66)))))) (q (q (q (q (q (w 0x149c3bc87a1126e 0x10cc2e785b10f16 0x37e47928507203e 0x376c75182ed0232) (w 0x173c6ed8ea32046 0x352461e40cf8866 0x37a44d0415f8626 0x18c47d68613134e)) (q (w 0x11544cf82090d32 0x20f421b83db0896 0x33a0d7c3d9005a 0x8a464040cf8666) (w 0x264c70082ef05db 0x173c26a834b1312 0x269a225c43301ce 0x8847148d0f0dc6))) (q (q (w 0xe1c61b829b0446 0x45410380331b66 0x26341ff883d0192 0x4521ffc99305de) (w 0x8ac34680d702e6 0xffc62544559f02 0x22ec44d8881086e 0x3f221ffc3c91126)) (q (w 0x267c06b84d5a02a 0x136401083dd022a 0xfec4d0487d931a 0x172c2e283ff08aa) (w 0x136428783f71326 0x2ce4293878b0982 0x26244c9887d17e6 0x135414244558b9e)))) (q (q (q (w 0x115408c85071e3e 0x26244c989ab05de 0x2fcc7d9878b131a 0x171444d88810b9e) (w 0xd2c1e484330b96 0x24dc225848102de 0x17145f884530b76 0x39c27183c90b96)) (q (w 0x1e8449c8b830982 0x1de4293878b0866 0x33e6ed80cf0666 0x286457e8c371f91) (w 0xac4126428595ce 0x1d6448c444b986e 0x2d9409683a110ba 0x383c49c8ca70f62))) (q (q (w 0x142402983cb169a 0x1e8449b8b390982 0x2da43c585270ef2 0x3d4355412d8866) (w 0x223c0968573086e 0x2ce428483cb0f62 0x138c06584dd126e 0x1e8449c8b830982)) (q (w 0x2da43bc85270f16 0x37e44d0412d8866 0x11f409644559326 0x13042848b4d1d2e) (w 0x10cc3d089371672 0x4b63c585270ef2 0x130427180e72045 0x1e2c3d089391706))))) (q (q (q (q (w 0x2b7226ac7790a4e 0x141e4828b830c22 0x29dc1048de915ed 0x3dcc22c844d0a0e) (w 0x23c421a81770b16 0x3cc8108b771182 0x264c53a8a8301ea 0x235449b89390982)) (q (w 0x149c3bc87a1127e 0x5de07383cb0f16 0x26844cf85071f55 0x13541a583a302e2) (w 0x21dc0bb8f251bf2 0x2d347078ddb1286 0x142402983cb0232 0x39c26e89371672))) (q (q (w 0x2e0c26084e30196 0x149c3c587a11272 0x4b42198b690ef2 0x2f744d54171819e) (w 0x33640a38993130e 0x138c073812d02e2 0x250447e89391706 0x1304067850916d2)) (q (w 0x10cc3d089371672 0x4b63c585270ef2 0x5c606584db1231 0x190444e80d306a9) (w 0x5c45f885731f3a 0x3a5c44783a108fa 0x383c49c87b116ca 0x142402983cb169a)))) (q (q (q (w 0x1e8449b8b390982 0x2da43c585270ef2 0x28bc75441718866 0x2efc7f483f90c22) (w 0x1e2c3bc84c11e4a 0x24dc59c89391706 0xc343b58acc82ef 0x75c1c785a50122)) (q (w 0x29d44ed8a8319aa 0x4647db80f302ee 0x6ba048c0e700a6 0x26ac22a87b707f2) (w 0x24dc5a6834b1a9e 0x10cc3d0893f11aa 0xf2c3c585270ef2 0xb426d809082ef))) (q (q (w 0x142408c805302ee 0x2da40658b390982 0x149c3bc87a1126e 0x3edc55784330f16) (w 0xb426d8b7702ee 0x376c4a088fd0196 0xf2c08c8b4d1c1e 0x2ce4260850900a6)) (q (w 0x149c3bc87a1126e 0x5c42198b690f16 0x376a048c0cf025a 0x4b406781712046) (w 0x6be1048f0282ef 0x3f220bbc1771d45 0x26244cf887d071e 0xd561a583dd1356))))))) (q (q (q (q (q (q (w 0x14c1e5834b1061 0x13043c585270a12 0x3a8a21ac9371672 0x10d46ed817706aa) (w 0x1e840678b6902e2 0x4b43c585270ef2 0x2084764899e82ef 0x3b4c41e89a707ba)) (q (w 0x26ac22a87af1f4e 0xd2c6a783a3133a 0x4646ed8b4d02ee 0x130428480530796) (w 0x1de43d089371672 0x5c45b4878b0a4e 0x2fc4229856b019e 0x5de09684330122))) (q (q (w 0x227456687b707fd 0x38445108611134e 0x3eb21aac99305de 0x3ea44cf89a70412) (w 0x11545da83f906aa 0x34c4ce89931356 0x5dc001811b0246 0x2fcc49c8fb309b2)) (q (w 0xf2c08c8ddb169a 0x2ce4260850900a6 0x149c3bc87a1126e 0x5c41ec8b690f16) (w 0x2445f88453019e 0x3432001c12d0866 0x1fb44c982ef1c22 0xfdc5b48119169a)))) (q (q (q (w 0x24dc59c84c10a12 0x1e2c29387790f42 0x1e6c27f85f30a96 0x2fc4001834b09b2) (w 0x33c09683d90122 0x17f2001c3330866 0x3f92048cf43179a 0x405a001c33f0006)) (q (w 0x3e0478f841b05ea 0x1c82067c69f0456 0x1e46e840d38dd6 0x4bc287893507ee) (w 0x3c7c50c412d8232 0x343c4d0417183e2 0x3e020bbc2190456 0xe9c5aa435597b2))) (q (q (w 0x88443f88c687ff 0xc1a589a28867 0x10d61778a048007 0x11560f68c4f13f1) (w 0x32b464a8ff70185 0x2a9a061c2ef061a 0x93222cc135025e 0x2340c3828d00f2)) (q (w 0xc8c7fb81a1165a 0x135609a812f128a 0x162e486834314c9 0x299455582711acd) (w 0x297c67c8a5d0686 0x115426a82190456 0xc53381d70f22 0x21f63508aea90bb))))) (q (q (q (q (w 0x299a447cbcd0cbd 0x115406188c190fa 0x27b2478c00301ce 0x3cc4d44a0590fa) (w 0x23c443e8a21939a 0x23c600185cf140a 0x267406180f31381 0x11544788a5b13c6)) (q (w 0x23c62e785bb01ce 0x28be4ec8bdd13dd 0x2abe17790051631 0x1982575c00310fa) (w 0x15245b34af79a0a 0x299c5358819165b 0x2d9e001845515d6 0xc8c1d7846d15c9))) (q (q (w 0x30c1868c950446 0xf642154b6985de 0x135c22087069743 0x32da5dfc773101e) (w 0x2344a78045172a 0x1ebc6318cbd0406 0x136430b8e83177e 0x1125ecc4c109fe)) (q (w 0x82c022c6350532 0x29945ec8a5d07da 0x1a8403c87a7102e 0x4bc111822b128a) (w 0x3fcc22a8b0f0646 0xec46dc8a690af6 0xc5338a6b13b2 0x9da14ccb6714b6)))) (q (q (q (w 0x3e1c12982b50516 0xbd418f86a100f2 0x1c925ecc2f7128a 0x127476b4bf1924e) (w 0x11040b5896d05a6 0x2f8411587071eba 0x1b845328bd916fa 0x1dac405880f102e)) (q (w 0x744534857b0532 0xec44c88db91fe6 0x29ac52d85bd13b2 0x13fc5b38b6914ce) (w 0x5ae2d8800308aa 0xc8c126828d17c5 0x274407989ac8533 0x3a0c62c8bbe96d3))) (q (q (w 0x10d440b8d5f0456 0x35fc5f18bf71f26 0x32b45b48a911f86 0x13641778f251442) (w 0x16c4073800309fe 0x1154478816b0356 0x3f1c57d48f181ce 0x37e41ee802b120a)) (q (w 0x46408e885b12b6 0x2bbc2608d871a9e 0x2c5c3d8816f1e4a 0x216e00180e717ba) (w 0x30b622a80c31409 0x23e4065836f1231 0x9243ea8b3d0dde 0x1ec43c884c11e8e)))))) (q (q (q (q (q (w 0x30f61dd83fb0af6 0x2bec61e81d11351 0x2b845fd84591bf2 0x2c5c42d8c2d13da) (w 0x2a9447880e717ba 0x216e0018a210006 0x21f44d5898b15c5 0x2bc43ad862109b6)) (q (w 0xe6478087f3145e 0x30c64a82230646 0x3c943c8845517ba 0x313c0fa82ef061a) (w 0x15ec4e04c5981ce 0x2b8a640cd8d0b0e 0x278a65bc9cf19b2 0x2672686c9af19b2))) (q (q (w 0xf12687c9c101e6 0x309c77789cb0e2a 0x1fd46868d0f19b2 0x88c1918399075a) (w 0x320465b8e3d186e 0x23dc4b08c5910fa 0x239c45989051676 0x2cac47488e11672)) (q (w 0xc346c583690232 0x39c22a82ef10b6 0x1c563c887ed11e2 0x264242dc0031182) (w 0x4643ea88c183a2 0x230461e4c598f22 0x3d7a61eca5314be 0xfdc62c8c3d0d16)))) (q (q (q (w 0x30f6260857b0776 0x4bc0ea85cd1289 0xe8c1d28e1298b3 0x1ec0238c5913b2) (w 0x36fc4b680e910da 0x31946e6856b092e 0x7443ea8f790bfe 0x25844c880eb01ea)) (q (w 0x2ce4473887711ee 0x130408c8b2b11d2 0x5bc529879101ce 0x3a65348e3d14ca) (w 0x3e2419482bf1799 0x31661158f811e3e 0x23f459581470a11 0x51e3c884c111ce))) (q (q (w 0x51c4b089151ad9 0x3a44c88c5914be 0x30f45348e3d14ca 0x39c22a885b14b6) (w 0x299c3c887ed11e2 0x1c540d580030e2a 0x2cf43a987d481d3 0x26b457281d10af6)) (q (w 0x4641d78b1b15d6 0x32541118d630646 0x13045ee830d06d2 0x32b404c471585de) (w 0x1dcc07083d490b7 0xc8c1158aeb9d06 0x2a446bf8be31276 0x313c656820716d2))))) (q (q (q (q (w 0x39c1778f250e2a 0x2d9e0738b66987b 0x142c52f83f7171d 0x184c52e4c818162) (w 0x1e5452f8cbd1902 0x15ec26087d50ea6 0x23dc59c88f91676 0x29a40a48c818492)) (q (w 0x1e9c40b881114ca 0x296c4c881d10d42 0x30f45338a6b16ce 0x39c22a88f101d2) (w 0x3a461e81ab0006 0x3a6073845511e2 0x5264d780f31311 0xe6447389610fe5))) (q (q (w 0x4746c348f19656 0xe841cd8fb096cf 0x22c44518b3d1682 0x7442bd8afb07f2) (w 0x2b846fc85bb0776 0x27b46168bfb08b2 0x2c5c3d889a916ce 0x13047928bdd15de)) (q (w 0x30b60018aa501d2 0x173c4f68459064d 0x120261ec22905de 0x1fd4241855308a6) (w 0x25840cc819509c6 0xe8c0dd88771706 0x23a447088e71b0e 0x11645b58f8b13da)))) (q (q (q (w 0x1e4455284c10232 0x3fdc64a891a9a1b 0x34341934d31875a 0xc17785f3187a) (w 0x138a61ec22902de 0x25645c184951a66 0x18c7c589ed11c2 0x130408c845900ae)) (q (w 0x34360e885bb0f22 0x2bbc0fa89051fb5 0x3f2463c86b311c2 0x4741c782e91f16) (w 0x27b46738b170ad6 0xe646988e6d1146 0x34346fc832915f6 0x2b842a585bb03a2))) (q (q (w 0x26a45538229187a 0x136461681050216 0xc51480e909fe 0x2e12616c7910fda) (w 0x2e162608cd90afa 0x404a61ec7b11cc1 0x30f458b830d195a 0x11646fc8afb0c22)) (q (w 0x3c945778a2905de 0x1d6c13f4c3d97f6 0xe943fa827f8906 0x25841e281991a9e) (w 0xa6c4598877120a 0x2384473836903ea 0xc3c61b857511d2 0x2c5c5b58f8b061a))))))))) (q (q (q (q (q (q (q (q (w 0x173c1d18d75023a 0x26a40e18c3d13da 0xbbc2608f2515de 0x27343c88a29154a) (w 0xc242254c3d8006 0x1ec41be8cfa8897 0x191c025814c99f7 0x22a44568bf30cb2)) (q (w 0x24ac0258cf68cb3 0x1bb435c8721124a 0x1b8c3088659078a 0x12e463889b10fe) (w 0x16141ed808310e1 0x17142e5804a8cb3 0xfe402545c58f22 0x17145b586250aea))) (q (q (w 0x1a6457786110cb2 0xb5c58889810dc6 0x3d6c57d82c30e62 0xa6c1118e9d02e6) (w 0x36cc1b48c37070e 0xc5411d811908b2 0x1e445148aa505de 0x33ec58b89a90386)) (q (w 0x4042025c0030982 0x3647fb8d6517c2 0x36cc63c81150402 0xbbc26c804b202a) (w 0x273467d8b171452 0x3d32025c0030982 0x9c0a784830092 0x6540cc84e30fea)))) (q (q (q (w 0x21dc5c18961029a 0x23a447088e710ce 0x2dac7c585850aea 0x27b42e783a3023a) (w 0x30f44d481c30096 0x13043c88c2d139a 0x12e0018aa501d2 0x2f8c64a82010615)) (q (w 0x2a9c1148323075e 0xbbc55781050216 0xc0258b191452 0xc5fd84588b8b) (w 0x8c1fd82608cb3 0x143c3eb814f08b6 0x2ce44a9817b02fa 0x234c5f385c710e6))) (q (q (w 0x336c6598b6b11ba 0x3aca011c4c10b0e 0x2c5c3b98fc30ac2 0x184432c89ed0046) (w 0x13647708afb1d06 0x2a94177831509fe 0x4640018f2515de 0xa642c38fd084c3)) (q (w 0x2f8c61b8201162e 0x9841158323075e 0x28a417784c10232 0xbbc42d83690006) (w 0x2a445e580031452 0x98600189cd0386 0x16c45f989531d59 0x336c5b588d317ce))))) (q (q (q (q (w 0xda461b8b170b0e 0x36cc0018a290982 0x88c1158ee115f6 0x33ac1d883230432) (w 0x136408c80d7022a 0xc4e682ef09fe 0x2f9c3ad8b9888b7 0x2c5c2c38cdb0046)) (q (w 0x2a942608369186e 0xc2c08e80031452 0x8047708afb13da 0x2646fc8b811ac6) (w 0x26a40e1826108b6 0x12c58c85c5139a 0x3a418a80031452 0x15ec451402385de))) (q (q (w 0x26244f1804b83a2 0x9862608d87140a 0xe943fa855304fd 0xf140ca81991a9e) (w 0x22cc43b890512c2 0x6ec47488e111ce 0x34945178b6b1f16 0x9844d58af11552)) (q (w 0xa6c11183230732 0x30c0fa8369192a 0x3c945ee8c4f061a 0xc17784ff08aa) (w 0x4fa061c7910fda 0xc8c69882b10d62 0x9fe1778c950446 0x5c025887d1279)))) (q (q (q (w 0x26347128399145a 0x13fc1c7830904fe 0x262222dc10b020a 0x3daa2e2ce01026a) (w 0x10ac80e84950b76 0xc8c123824510fa 0x4d47fb8e1907a6 0x278a122c1190f22)) (q (w 0x24ec1cc804b10fa 0x361c2e28245027e 0x46417784c109fe 0x88c80c42458402) (w 0x23ac1ea83230ee6 0x171609a8ff707ae 0x1edc37586e91edd 0x353c1d287f50eb6))) (q (q (w 0x2384473890512c2 0x38f42e789a71656 0x26544d5899f1312 0x16ec5db45c78f22) (w 0x9544f184950586 0xf64350887d0856 0x18444f58bd30dc6 0x27bc4f289e71c7a)) (q (w 0x2b404e46598982 0x10dc240885312b2 0xaac24183c908a6 0x66427187f50aa6) (w 0x2e0c4b0814d032a 0x2384473886710ee 0x6ec5b58f8b11d2 0x2763c884c10b9e)))))) (q (q (q (q (q (w 0x3cd421c83f51fe9 0x1a2c12a86631512 0x27bc32c8e3d015b 0x15c1cc85c7013a) (w 0x11c49d82291a0a 0x80412285c5027e 0x31e47e48e7103ea 0x30c082810b08b6)) (q (w 0x3a427f84d90232 0x1fb4011816f05de 0x2fe41eb8c7a8187 0x34c4082810b076a) (w 0xc9c0f782291b16 0x1fb40618b251ac6 0x5ac38a40c385de 0xc2413f424588aa))) (q (q (w 0x88c631445b820a 0xf5c1ea83230ee6 0x154e09a8ff711ea 0x1e9c12a873d104d) (w 0xf64350887d0856 0x209a2e2c61117a6 0x954331873310fa 0x171457f868b0f4e)) (q (w 0x39545b545c595e6 0x11b41af80bb0172 0x9545728b551512 0xf64350887d0856) (w 0x13fc3ca861117a6 0x2bfa05cc1f50982 0x171471e80b9015a 0x341402b8be315e6)))) (q (q (q (w 0x154c09f893b0452 0x31e47e481f50402 0x130427f84d908b6 0x464085810505de) (w 0x333c1d88e24815b 0x2b627f80ad1462 0x23d463c82011afd 0xc9c0f78229192a)) (q (w 0x41408580ad1ac6 0xbbc07480c3048a 0x1f6c63440ad8046 0x3c9405cce830ee6) (w 0x198a05dc2ef061a 0x1a2c3d582550836 0x4fc07080bb0187 0xf247a640bb89fe))) (q (q (w 0x1fd4013814f0906 0x5340ca819909c6 0x219c43b8b8312c2 0x15d447488e111ce) (w 0x2745b58f8b0b0a 0x1a2c32c85cf0376 0x11c682805704aa 0x2d542e38d5f0176)) (q (w 0x33041ac8261186e 0x13041cc83211fee 0x3c9408c87910006 0x7d41778cad061a) (w 0x3a401180ad189e 0x8ac5d88aea804f 0x24ec19180bb8446 0x313c1868207004e))))) (q (q (q (q (w 0x3fda013c2ef1e4a 0x95a122c3210496 0x1a8475c840f05c2 0x243475989cb0882) (w 0x13fc74189c30ee6 0x1b8c492424b938a 0xb0c39c860f1396 0x1e9c12b86310d66)) (q (w 0x301a130c6970c6a 0xd744e583970d42 0x9844e1824b121a 0x130426c8cfb138a) (w 0x92e1b4879105de 0x273c5c2887d15c5 0x8ac61b824b04c3 0x91419182190446))) (q (q (w 0x33ac10380330082 0x35c08a800d1956 0x3a427f84d9004e 0x9e056802305de) (w 0x6c00881151fa9 0x9e05684d9004e 0x2702125c8231d71 0x33ec4c3804b10fa)) (q (w 0x1dca130c2610982 0x80474180dd1aca 0x32ac63c8fc9022a 0x7bc6c58261186e) (w 0x2c946b183270732 0x13643f680271bf2 0x2b401182ef01d2 0x30c17780b8804f)))) (q (q (q (w 0x2d5447a8d5f01c2 0x10d41ac8be3186e 0x32b41868f250646 0x2ec627820705de) (w 0x81c177830d1e4a 0x2d5405740b9989e 0x24ec114805706b2 0x1154627830d0172)) (q (w 0x91409f40af85de 0x2f8a05cc0d7022a 0x32ac63c88f50402 0x35c17783230172) (w 0x2ee26c81148173 0x95c41383f705c1 0x1a8443e850f0f4e 0x336c3ca88d31672))) (q (q (w 0x13044e88b1b15fe 0x36fc14488508187 0x5f451386010fae 0x2f9c43988f912a6) (w 0x336c45888dd1706 0x2b6457c81c30b0e 0x130454b89a1138a 0x2fcc3078eaa84c3)) (q (w 0x16c44698bbf16de 0x1f5421ac4e105c3 0x261c4e081d10af6 0x1e5426084ff09b2) (w 0x336c1708b6a88b7 0x9843ca845b0b0e 0xb9413b8c630152 0x1e9c12b8817051a))))))) (q (q (q (q (q (q (w 0x13fc26c86a110fa 0x10d2054c3690982 0x15f43ea827718c6 0x95c5718817051a) (w 0x1e54350887d0f4e 0x26ac7f38afd0386 0x1040c880c30152 0x2ec0108ceb0066)) (q (w 0xbbc2608309186e 0x88c10c80d70232 0x2bc05c83210456 0x8c056802701d2) (w 0x2ea054c4d909fe 0x2bc06b80a91956 0x2a601180ad004e 0x45205cc0d71b29))) (q (q (w 0x35c05c80a90022 0x2b401184d9015e 0x30dc66040a9804e 0xa8413140af861a) (w 0xd5c3ad88690c8e 0xf140bd87d11be6 0x22cc4398bf312a6 0x1e5446e88d317ce)) (q (w 0x70c2c38cdb0322 0x274458d8ce715fe 0x9e41cc84c1135a 0x30e2bd87d48177) (w 0x18d43d5842104ad 0x1ff463442618d2e 0x2ec1308e830ee6 0x2ee17780c901ba)))) (q (q (q (w 0x3a0446987af1c35 0x18cc3b98e1d0f2a 0x24cc475858719b6 0x110c21d843f07a2) (w 0x13045fc801f07ae 0x794193822903de 0x9dc14682970176 0xda41848359186e)) (q (w 0x7bc05782191bf2 0xbbc5928d63064e 0x9dc23c88f48177 0x3f241008e830132) (w 0x2bc05d8cab18f2 0x358c19381ef0452 0x9c0548df9164a 0xbbc0748023015a))) (q (q (w 0x16ec2bd8b6a8047 0x9e3ca858b14b6 0x21dc0a680490331 0x27459588e910ce) (w 0x1f244ec81bb0b9e 0xe644fc83951fee 0x1352024c79106b2 0x27e467380a98336)) (q (w 0x2b63f6831d0642 0x2b4024c0491321 0x93a056c11902de 0x2ee148828d0d42) (w 0xc840568a6b17c6 0x8c4fc800314ce 0x2dcc63240ad81d2 0x16ec0e8896d1656))))) (q (q (q (q (w 0x21f47c38a5b05ae 0x1e440018a670d42 0x27641d1809c83cb 0x27608c8047026a) (w 0x25140f2c1e514c9 0x1f2471e8991013a 0x27e4074839504ee 0x5bc001802314ce)) (q (w 0x98e17a82f70232 0xc53383230176 0x1f62150c0ad0046 0xb8652d85bb0af6) (w 0xd5e6c389d910ba 0x88c18f838914d2 0x27e407484c10542 0x31a2150c1190046))) (q (q (w 0x2ec1ca84359022 0xc533832305ea 0x116e43e8a5a872b 0x29a43ca8b6b0af6) (w 0x88c115838914be 0xa840b58a6b072a 0x299c4fc80e9015a 0x2b608c80030046)) (q (w 0x91606b8245022d 0x13641228ce70091 0x1263f6811913f2 0x9161468f5b022d) (w 0x1364024832304c6 0x8c05680d702de 0x1ce4413404981d2 0x18d43d3825704c7)))) (q (q (q (w 0x9c52e869719f2 0x29a40198041007e 0x8ac1c4894514be 0x12410c82230452) (w 0x27e40018a670fda 0x2b406b83690232 0x2f8a013c0e90046 0x27e426c8395048a)) (q (w 0x3d740d6404981ae 0x15ec5b585b11f26 0x1e9c701881714b6 0x318c52f879513f2) (w 0x4fc3508257051a 0x25145348033007e 0x8a411583210712 0x9c53580490446))) (q (q (w 0x2b406b818502fe 0xc53380e909fe 0x9e08c802313f2 0x13046c380a913b1) (w 0x12618e811913f2 0x70414082cf0789 0x17f42408bbd14ba 0x1ba4375875b0aa2)) (q (w 0xe9422986e11556 0x258427187f50fe6 0x239c4598b83120a 0x1f6459588e911c2) (w 0x1e4452984c10b9e 0x299c5348e3d14ca 0x2340c340a98006 0x3fdc0d0819b128a)))))) (q (q (q (q (q (w 0x2a44ec8135025e 0x27e407483990092 0x9c08c816f0046 0x1a7416c8f868093) (w 0x2b60018a6703ca 0x80c0cdc6a11e55 0x2b64a280ad04ee 0x361c4ec81351322)) (q (w 0xc53389f90982 0x68617a82f70232 0x6844c8809d0159 0x12419182f705ea) (w 0x8c53389f901d2 0x12608c816f0006 0x15ec534881116e1 0x2dac2b5887d14b6))) (q (q (w 0x2304640409d8f2a 0x29944088a5b14d2 0x1a2c60187a71c06 0x5ac535809d14be) (w 0x8c53380e90092 0x12601381190006 0x2b608c84c106ad 0x239c48989611349)) (q (w 0x296c2dd80b111ca 0x1e9c71e881f14ca 0x1a843ca80ad14d2 0x2b60018a670232) (w 0x2b40b5809d14d5 0x864115831f14be 0x8c53380e90092 0x9e01381190006)))) (q (q (q (w 0x35c08b803f0335 0xc533802709b2 0x269453240498046 0x29a448989611c7a) (w 0x3e2c2bd88e511ce 0x21f452d85bb0fb2 0xc5338a5f0f2a 0x3b7c30040ad9322)) (q (w 0x2e0c59c88f90a1e 0x7442bd84e111a6 0x380c4088a5b14d2 0x26440568a6b0f4e) (w 0xcc02087950d42 0x8a4115894514be 0x9c06b80490432 0x299c07484c10232))) (q (q (w 0xb82013c0030046 0x1260018a6710fa 0x2c2056c81f1455 0x16ec769896111ce) (w 0xeb41c480ad14b6 0x2a471e89d914ca 0x3a452f804914d2 0xc9c3b5816f13f2)) (q (w 0xe64001802314ce 0x2f32024c0270652 0x2e3c3d582bf019e 0x1dbc194868b168a) (w 0x12c22d40a9864e 0xca41cc80e91322 0xc0118a67004e 0x1254639896c815b))))) (q (q (q (q (w 0xf641fb85ff18ca 0x2644271850903a2 0x1a845c18c2911fa 0x3b4c4ad895d12c2) (w 0x33e3c884c10b76 0x3d5c08e83ad13b1 0x296c40f85a51322 0x27e471e8a65019e)) (q (w 0x2b453441a18732 0x2a452f80490342 0x1dac4fc80e90fda 0xc0118a67064e) (w 0x272024c0270652 0x16f422d409d8176 0x27640018a67013a 0x4744c8409d94be))) (q (q (w 0x2764ec8a6b013a 0x1a2c5a287ff0f4d 0x29ac04c8b7d013a 0x3a419383290092) (w 0xc0118a6713f2 0x16ec0614049804e 0x21f44c88a5b03a2 0x1e540018a670982)) (q (w 0x23e204ec22b14be 0x39ac1d0839b1232 0x47c2dd804b0af6 0x264452d81d10236) (w 0x13043d8809d10fa 0x8c5338a5301d2 0x9e45de404b8006 0xe841cd85791f22)))) (q (q (q (w 0x33c3ea88b10732 0x264452d81d10b76 0x192c3d383f9103e 0x27e452984c10d42) (w 0x2aac5328a5f0f2a 0x8640258a691c7a 0xc53380e9004e 0x27601180490456)) (q (w 0x251437680211075 0xc947c882f704f2 0x46c08f80cf0732 0x27443e899114b6) (w 0x12c5348e3d14ca 0x299c4fc8a5301d2 0x297c11480270006 0x12e01180490456))) (q (q (w 0x2763ad860f18d9 0x1e40ea8f5d017d 0x45c4b6880f011a 0x12741d8876b05ee) (w 0x2c3c2d8816b092a 0x262c2fd860113b2 0x15ec2708b8311f2 0x205c0e88a6914ca)) (q (w 0x1e9c4c88a5b1022 0x29ac04c86a110fa 0x9c024822b0096 0x27e407484c109b2) (w 0x9e001802314ce 0xf12024cb8508b5 0x2ef438d875b148e 0x37cc3e887d70512)))))))) (q (q (q (q (q (w 0x5f458e8601144e 0x2ce45f988f912a6 0x2e0c5f388b310e6 0x138462d88dd11a6) (w 0x15f45348a651162 0x296c40888170386 0x1a8443e87a71322 0x294c2608a5f0f2a)) (q (w 0x299c4db804914d6 0x3a401180270006 0xc8c7f98bd88097 0x29741d88b7d09d6) (w 0x1f5c2de86b513b2 0x2f9c47c89531cde 0x15f462d8cdb1706 0x29944088a5b14d2))) (q (q (w 0x300c11587a71c06 0x124535804b0d16 0x3a42608027136e 0xc0118a6713f2) (w 0x2eec00189a88047 0x8e01185290a46 0xac46f880d70651 0x1a640b9824f04a6)) (q (w 0x88c1048f250476 0x2c5c5778fc9186e 0x3c947f440279452 0x9fc1c78a2c8093) (w 0x1e9a025c2091f92 0x3f24531408d8d16 0xc9c0f78229192a 0x72c3ea40ad9ac6)))) (q (q (q (w 0x270c56b85bb0afa 0x2ee3c0874b0982 0x298c2dd88f11275 0x13fc08c804b15ae) (w 0x2b40b78049020a 0x126177816f0092 0x95c7dd8c3704c5 0x5cc03c80410446)) (q (w 0x3f2406b81150022 0x46405d8f250412 0x27ea056c7ed09b2 0x38f42dd8aed0dc6) (w 0x38fa05dcaf115ae 0x32dc57188f70b76 0x7bc05d8fc9186e 0xc9c1cc82850432))) (q (q (w 0x2b46fc8b251ac6 0x1a8443e87a70092 0x1e0401382ef0e9e 0xc3a5874d0efa) (w 0x2b664e8c688093 0x12bc05dc40f0855 0xa3417286dd0872 0x8ac12b8fbb186e)) (q (w 0x5cc03c80410446 0x1c3405c81150022 0x1e9c06b8c9f0096 0x1a5c79282091f92) (w 0x91c63c404b815a 0x2bc464e8c370f4e 0xa5c13040ad83de 0x30dc64a8397051a))))) (q (q (q (w 0x2b41048fc906b2 0x2c946b1832703de 0x124025c2ef0096 0xc27f84d9004e) (w 0x9a024c7810efa 0xc02485231776 0x297a024c7810efa 0x2b632787ef19a6)) (q (w 0x1dbc05cc2051469 0x276419383291fee 0x2644323811d0432 0x4647a18a5f1556) (w 0x24442848b2b07ee 0x16ec056895d1852 0x207c4088a5b14d6 0x29943d587a70a46))) (w 0x29a452e8e3d0d2e 0x1e040248a6713f2 0x1d2c3a6874f0efa 0x8e00184c10046)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,2096542207671053907082136117132346256694830871834158891029),(3,959366238378991749),(4,968374537145360519),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,55314591724304939516338228),(19,74960153139682436136763492),(24,7674638256168252850309),(29,1376296),(30,108313439240333),(34,5111761501465224958596606862622853),(37,5050849893725900841471296094044260),(39,572010483016966175),(51,59848580340445931772117127),(55,19948751844240868136501252),(62,8486358058452854882472),(70,140754200354985),(72,76775645023141753464930473),(73,36724325193856739998499791847440842885),(75,3189150858733424164177580376726053472253952017),(76,9408663730893022838934),(78,4706086054155750978646836198940692),(84,628948804112464204020376158358),(85,107598678099293235598630948),(86,519992833521680273716852104938723656581172),(87,57732886409689628006383764),(88,103366958029716727928627222),(91,67102393548584484380786833),(92,9335097462319832473769),(93,574473699359187614263772512390),(102,10404224882845128286229),(104,14362001461),(105,111225861386506744799559727),(106,130869245464505973024653331),(118,9187564043773116645430),(124,2031669),(128,163423802254450952530827460612),(134,990910679572783237),(150,18481884135750919790896894750250682956961373603617452369526808),(155,123709487833223),(160,117659959279767),(162,1843241),(163,71282427402458385694621018403612336149),(164,711654508736004117),(165,1121523314164293729),(170,76471236595698683505442950),(172,1376309),(175,7707890122783544810511422930763892),(178,16712015912),(184,824251651481321574),(185,8560104494653659848837),(187,886420382720331310691951353880),(193,62870636581021727692275848),(203,2329647651740452757450222912820385707669254405858401501188),(205,1121489227089215621),(206,2576168112700238546999185020272672),(209,309520676712101926535528972310),(211,103366241001619),(212,68010268423848631332905102),(213,98966516178965),(215,8560329707622390735017),(216,12215189529),(241,118211795656837),(243,8560149533948669903012),(244,8781695141208258961583),(245,945889557857576023181557948438),(251,881448370657337264749968433157),(254,10773132750418941878276),(255,10773348923201055662084),(264,8707908163811694452869),(266,1026915284316102788),(267,1026919682631049348),(271,7261949424761318277199185171636231),(272,10846928735012546469894),(279,1031448024491663570),(282,70126220951332925597876358),(283,1035923583082487942),(284,1035927981531652230),(286,7261394825205866787613916289900581),(289,106390158035981836896362576),(292,106390084249006641502658592),(293,136905372737705),(300,116010624778388),(301,16980582625),(303,954879129949479044),(309,14020097521899197530172),(312,108505778346419773464436837),(314,2292182188181463838263381710028846),(315,102266259734690),(320,107598678058756990325727277),(323,2576168111189302633407583976308806),(329,125355601207437),(332,5172482445580949881309593787973768),(334,13577312602188096593959),(339,2576168111189302646921681460396064),(342,130870278536229392593764366),(358,18611342099260499994968268333337944110),(372,42041622560114869826175201392704331926),(373,1022576255735541137062188507191),(374,824256599686373511),(397,9408961004756541432034),(416,16644473000),(417,16712081633),(424,14093884494344268259387),(426,8523220013705227059332),(433,124258908332187),(434,2494976570029928184136791969284128),(452,1139514621251829917),(457,103915929854108),(466,14093884494344268242975),(476,381156298650796266667956779018948014424084),(477,4686035998007800537158),(483,80273342496835),(487,76170738896019683243917379),(488,887298196832829572),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(495,1747442840008957956),(496,1459221259950268420),(506,1026937276964839556),(510,1468220762757849127),(511,860288146021327007),(519,1035945575865442438),(521,17181909205),(526,1062975419496824969),(537,17614096554156082120619037040904036358),(538,140204713124009),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,986377388634980484),(546,115457101795695841048797263),(547,119860593524899),(549,5131922579947303091869184766943368),(554,100616253898804),(556,9150409306713055330424),(558,1044953874564694152),(559,633902378470253114877558464674),(564,7564052382712339865754),(566,1144031963700273247),(567,1148557009375518910),(578,633898146676441616215547707565),(579,1144046262788169902),(591,8486529194685113376822),(600,77380144799411770892746909),(619,981902380739747986),(623,12544200349672429617172),(626,63140865368410444705342629295335899156),(627,1842030525603495980),(628,68010010412655666762342557),(629,1121527164602982497),(631,9408884439712303276198),(633,70126147164367078200475797),(643,8458052038247732569181269674049613),(645,12617996333166656798742),(648,1144052860663316666),(649,959367336615452819),(650,2535588435190149223542019976560672),(655,999917878961578119),(667,8302034753247350358161),(679,126035128804232467466305562),(682,102762974739760578751537172),(684,6567757045053180526616),(685,126035018123768025208995866),(690,2393564522011669832017055712854048),(692,9408852908469007302810),(710,262463237744553761983627837444),(731,106389051204313617334009887),(735,9445818464106471358633),(742,2821343744180241810753128682455294829202047109),(744,2555846082366163931527589801771038),(745,2555846082063747991168796903096350),(763,14020097521899197530204),(766,1071983720276615337),(778,140754200355045),(780,59848580340443732211957862),(781,517285692445250616277695290870702271012946),(782,6752224486340569366552),(785,881451091183207301929778053156),(786,19608344260406572436277187413438677014),(787,9187519006128649724039),(807,14093884496544566927454),(808,1022571721747150195846537592854),(809,6715326459403781218327),(811,1035925232349929606),(813,314466089824209518745889587232),(851,15237542093418975084594),(853,15089828501747556081668),(854,14093884498193834369118),(855,14905478176593219559468),(865,2271899778577775274351287710793772),(866,307042983687519092713074475052),(867,307042076661112988414421516332),(876,107599010140684363347304516),(877,1080994217999302828),(878,1135039063399170220),(879,633901471333153050184327233708),(886,1819524075560099884),(888,9482747966750479745108),(889,12215287833),(894,9408924972108949676201),(899,1080995317645164718),(900,1144046262788145326),(901,1144045712428351662),(920,1085469776657326242),(928,77380661380311127124451497),(939,37783396443447944108728380),(940,119688268305299409180672066),(944,103367696007569365969592342),(946,129359564235807841105625138),(961,309519165813126866775161995317),(963,1121523862778576950),(966,136353804632183),(969,38387564200851427920691238),(978,1121528813937500376),(994,1017933926738911410),(995,123709488226454),(999,1711436585663037499),(1002,2393564522011669832017055712542742),(1004,2576153250166027710283027342082068),(1016,4259615217133407037068699517697311712884391967),(1018,1720444884026638398),(1019,1589840494832894014),(1020,9482775003198496850098),(1027,77380661420845722727334094),(1030,9445881516149314142367),(1046,1751936540138848260),(1047,1153061709319880894),(1048,163424406791147737239764647940),(1049,210466129132569437224426446854),(1050,1787965337157812228),(1051,93394131665628081068408852),(1052,1751958533056086060),(1053,1823994134176776196),(1054,1842008532686258180),(1055,7748447747163028619411),(1056,126035128795223068785541180),(1057,12618144956902162473030),(1058,16711999703),(1059,262460819745340580137078677510),(1060,63473212966842433723160157218182643756),(1061,16711868585),(1062,3252489),(1064,15089778950056423038980),(1065,3350799),(1066,139104932864215),(1067,9408965504507206557855),(1071,1130533264413204676),(1074,8560320698775009263749),(1075,3547417),(1077,3318043),(1078,3350811),(1079,7969961830873688367239),(1081,3547421),(1082,14905212431228647825414),(1083,3547423),(1085,3252517),(1086,16711950505),(1089,3350823),(1091,262462330902642123870004674578),(1092,14757656497436332810258),(1093,1783483730447679532),(1094,14352044320389790793794),(1095,628946084066479763372562038950),(1096,9445872513898734067869),(1097,14499618272979467206722),(1098,136894835236888),(1100,14794766178158820032578),(1101,14942340130748496445506),(1102,126035018231867610875183154),(1103,16710795317),(1104,127243722573444371188432916),(1105,2576153251072722070489298540691476),(1106,16711983319),(1107,108203399286036679835312166),(1112,2352999701897524548000900513529876),(1113,3547457),(1114,1121528813936672792),(1116,3252551),(1118,3318087),(1119,9335097462319832539309),(1121,127243944051482240049889330),(1122,80273342496875),(1123,14610298737421724516418),(1124,756685010740740136),(1125,1026900988382969956),(1126,954843394345042004),(1127,277330608654923736974124138512),(1128,16711491673),(1130,3481969),(1131,136904768676053),(1133,2576175541550174941234547688718396),(1135,116560447045657),(1137,1711436586065690677),(1139,3514711),(1141,1134987379439861884),(1142,1008926177124515936),(1143,633901773896662857965731487906),(1145,7859209291242790887558),(1146,1143994578694602878),(1150,3514721),(1151,8855464076159572877366),(1154,3416421),(1155,3449189),(1156,3481957),(1157,703177750449056501326776868884),(1158,38388006967746293205008422),(1160,3449191),(1161,3481959),(1163,1148557008301383839),(1164,312047864918742110069964463629549589350593176681988102),(1165,846777347407716521),(1166,1080944183911415920),(1167,9408965508355497320607),(1170,2393604140929220610521119093817382),(1171,3023201),(1172,136904701681880),(1174,124826092412252981700476978),(1175,963850593599782998),(1176,819735405523927094),(1177,1035908187637710950),(1178,80273342496792),(1181,104465887043719),(1182,1008886589873487968),(1186,810728206269186100),(1187,657604719426961424),(1189,279807093712985204193801535505),(1190,103366404595866019574505497),(1195,3137877),(1196,314466089676631058704939343894),(1204,636377351706831180215142916232),(1205,139104932995301),(1208,824232407476969496),(1227,9335065928322052685958),(1234,7748766872050815147554488925798438),(1240,13208413748962578186278),(1241,8412530547011919970441),(1245,1117012568181407864),(1252,17614238573116594006839822205619388460),(1257,1139548159443050557),(1259,990910679573217413),(1262,711649014467035166),(1268,1010191112170186332089059213378),(1273,17114800353),(1275,1031445275242807444),(1279,75564874335441879278198931),(1280,8892362091552226476165),(1281,14020088513050473963580),(1283,140204444623017),(1285,38552257109160265760026323714493317205),(1287,14093884498193632993367),(1289,9372081033455855272160),(1291,841837009926003066741935742996),(1293,1085494517078286505),(1294,1044962122310951047),(1296,1116978477548609557),(1297,8560081978854747472005),(1299,106389641527145573804253216),(1306,9335097462319832473764),(1307,17181909233),(1308,9445872513899875238061),(1309,5801001907481576369783034735730710),(1311,106389051208817216625811481),(1312,1491011),(1313,12544348973408136634435),(1322,77380587633869427754893516),(1329,8412530535465772695652),(1334,66498779337639292866560134),(1335,633901773527709959895014596805),(1342,111225344855152483704897583),(1350,1040456870329131143),(1352,1148555905836744852),(1354,1031423831812767891),(1356,9408663734191759048854),(1357,556758779173054506858215528194726961496068),(1358,8892344072204706979976),(1359,125358553636981),(1361,139650191573113),(1363,1116972980930379896),(1365,8855473082259450224692),(1373,111225787599528249327722544),(1382,9335178533710127866013),(1390,59157542118927522824365464420080042061),(1403,70126220951324678992216199),(1409,7748727257969816292311925057536079),(1411,14020088513050675290157),(1413,11275280409),(1415,55314997876959025681563678),(1422,103366958043227526810714191),(1423,1008923978503233625),(1424,9445818456959310536864),(1425,99517413433477),(1426,104465887043734),(1427,846776247090651269),(1428,20771479616327491572077834781940203566),(1429,103367511432038939215175702),(1430,140754200305833),(1431,15385147562958430838861),(1432,1720444882952806462),(1433,8523332619641111781512),(1434,13171484235866900856880),(1435,62870636653085369849487502),(1436,3383639),(1437,3416445),(1438,2535603292888472296343975930331168),(1439,2535603292888878138225496202870816),(1440,309521885785522518650746675232),(1441,9445818464106941382829),(1442,1071984270166614182),(1443,115457101809206640602046526),(1444,77380587570808037050065044),(1445,1153061709319864540),(1446,3383679),(1447,3137917),(1448,314474553190408551085338230815),(1449,56826191963905616159858828),(1450,105015844151461),(1451,972894631594729605),(1452,3121521),(1453,2535603292889062664220725840937040),(1454,108203214782563847118823494),(1455,977380083239649332),(1456,119305065365528),(1457,119305065463832),(1458,38388007003775639510253630),(1459,38388006855147505152417817),(1460,1144000075715485717),(1461,2393611563733162676467502080507924),(1462,309519165702405850142901403680),(1465,2892119),(1466,2576168112700718175857000131002400),(1467,163425616602537183589726994436),(1468,981897982156128310),(1469,17114800369),(1470,1148518521434792086),(1471,140204444623064),(1472,1148518522240098454),(1473,3416405),(1474,314471832406320128971765948436),(1475,9335065929974743187604),(1476,8338387735761333321752),(1477,6567716499457562624024),(1478,11806425148020893155345),(1479,8560329705973257527465),(1480,1040450275608510614),(1481,14130642861308592652320),(1482,3449173),(1483,75564874335441879613825181),(1485,1013428677710069965),(1486,1153061709319864508),(1487,19275996696640531701773557191911440404),(1488,1044949476047913029),(1489,1720444885033271351),(1490,1148541614467235975),(1491,314470925933343354736590848032),(1492,1148557008301686972),(1493,102763159193687218027266068),(1494,16711983320),(1495,140754200436949),(1497,972894631258988692),(1498,55315034729913676808306712),(1500,3023207),(1501,16711876777),(1502,262470492037476332793191841836),(1504,103366240927891),(1505,117110606307475),(1506,631407152995754114171500994708),(1507,139654620700759),(1508,9335025395928627650708),(1509,103366375415956),(1510,1144046262788087982),(1511,5192923331156999159598113203921016),(1512,103065206253218178899132484),(1513,19275915559573569796066474858350149652),(1514,29319661241973535297241117),(1515,1080989263015518232),(1517,8781695141206178586793),(1518,1139511323186667668),(1519,1031424932129906845),(1520,855784546259771542),(1521,1148522920622260386),(1522,32154218092820232636417983421318350711761481646086),(1523,3514709),(1524,140204713124072),(1525,1134960438653132824),(1526,127554691555464),(1527,3449209),(1528,13023910283276955811888),(1529,3383655),(1530,14093884482799195054142),(1531,77380661294713593589498018),(1532,63777589254200074196631684),(1533,824258248953725061),(1534,314474553264290111771061502000),(1535,127005405552775),(1536,9445872513899069612189),(1537,140204444623079),(1538,77380144857964063808397509),(1540,77380144848956864553394345),(1541,77380587593332631719485609),(1542,1139534964633067703),(1543,9371648620262064889941),(1544,38388007003775639376035900),(1545,14020088508101866258492),(1546,103065538353158300222816316),(1547,14093884498194169970750),(1548,9482765988852080984242),(1549,1080990362527146085),(1550,21104030006663333539962590202551771160),(1551,240188780625143531241661005846),(1552,1044961022799683748),(1553,16712007893),(1554,9371909852130196578344),(1555,10603995169),(1556,3449175),(1557,3137879),(1559,2096542207671053905721006649448592403062715895584928088068),(1560,14020592917858611003484),(1561,76171182117838041390874820),(1562,76171182140357687318487176),(1563,1139514621721690274),(1564,12654903335411828588576),(1565,1126024165952250003),(1567,12214149144),(1568,1139511323186667653),(1569,628950011267387356729242230805),(1570,12080046104),(1571,633901471333153050184327495884),(1572,2535603292888472287334577115463712),(1573,262473514794756239832709087236),(1574,63145550647122476797166260155119534116),(1575,100617461989524),(1576,100617461145637),(1577,103367843486943064869191750),(1578,12214247448),(1579,6752323571581363339412),(1580,9372026980360896454806),(1582,1126024165750956215),(1583,14130642861308592717904),(1584,3121495),(1585,1148555905367113890),(1586,106389641527148872540094481),(1587,136904567357609),(1588,17181909161),(1589,3121493),(1590,38552257109160264874569080884609851412),(1591,7708157486397560741648699153154068),(1592,8892402627796626964589),(1594,1148518522441531542),(1595,12544457057050414456900),(1596,103366375415972),(1598,103367696007569365969592390),(1599,1040433780048076967),(1601,1031423832416821381),(1602,12544222866020157857817),(1603,2535603292888287801877792377241620),(1604,309521886043754414385807376404),(1605,37783322674486047780020244),(1606,124523971592764575579807764),(1607,37782916774056632907096084),(1608,1126024166086426771),(1609,107598936367221066481573956),(1610,851279847053607069),(1611,14020088509750529646652),(1612,1008905279020638229),(1613,8458212976799737115084156371116100),(1615,1157562001888608368),(1616,574473396168380401240396406920),(1617,138550679928857),(1618,9298199437583477342233),(1619,1720444885033213983),(1620,8855139778500810186773),(1621,103366375415941),(1622,99517749108884),(1623,139104932995304),(1624,8560081976655388778629),(1625,19275672138467955724088101795205906440),(1626,6937076842015235608097232731701335),(1628,117659958689817),(1629,117659019165721),(1630,114852565098911132782731356),(1631,129359674934286682879205468),(1632,9298019300196190748820),(1633,9445872508951535943856),(1634,2576168112700828914875934930878512),(1635,14093884498192760496183),(1636,5152348602384162128301071193669767),(1637,15033172009),(1638,15033761888),(1640,108203214782563847118676038),(1642,819740899793092629),(1643,140204444491991),(1644,12987079838376353505309),(1645,102763306749625409193877524),(1646,2150128559605231334346751075393563),(1647,3137895),(1648,140754200305877),(1649,136905372786913),(1650,9372026958370261237918),(1651,139650795937950),(1652,1121523316177813670),(1653,117658348609669),(1654,3121509),(1655,13245334269153927553118),(1656,1040455223679320279),(1657,972895730301067411),(1658,9150553435095270719608),(1660,16711983329),(1662,2576175539735679267542296971943956),(1663,314474552157359355011298205716),(1664,38388006850642804537008153),(1665,1026924081684324520),(1666,109413689344135),(1667,74960337616136971368841336),(1668,14093884496544566927422),(1669,314470321470415540720478142508),(1671,1008892084881104917),(1672,16711999704),(1673,16711999713),(1674,2048751176628746425861783922286597),(1675,631425893449098665299034153170),(1676,108203399286036679835312198),(1677,9445872500154570481824),(1678,136905372786904),(1679,1031427680908943508),(1680,703177750965524787600768081940),(1681,1040455769877504071),(1683,1153058409979633880),(1684,1153060607123431581),(1685,1040435979809603759),(1686,2454463750953809599534917992726550),(1687,38388006850629059836379167),(1688,57732960210173972947656861),(1690,115759001083088888255914006),(1691,107601666485341776270606372),(1692,103366240837765),(1693,855784546662260883),(1694,9445872513900143747260),(1695,8855473099851636269140),(1696,9445881521099398504670),(1697,12581242475301330321500),(1698,1153061708313157822),(1699,124807187701924),(1700,124806717800596),(1701,77380661380307278431125679),(1702,1040432131183132807),(1703,1720444884831887391),(1704,76775202085084813036077206),(1705,9445881516150522241214),(1706,38388006981251043833643039),(1707,9445818463007429894320),(1708,1474681),(1709,1135011021691650204),(1710,1031423832416747653),(1711,131403921899695),(1712,9445881522744773197999),(1713,100617462079638),(1714,76473819180408546650243222),(1715,108203214782563847118823462),(1716,9408852906269715611798),(1717,314470925933343354736590790688),(1718,63477898354499234011857771059120758878),(1719,314471832406347149468475039769),(1720,111225861386506744800010288),(1721,1031443076219551892),(1722,4686035992510107738141),(1723,136351656640553),(1724,12080021545),(1725,9445881514501254660255),(1726,100617260679231),(1727,9408663735841026490518),(1728,1085494515534733448),(1729,115759001083088888255889430),(1730,314473646569812802011127865366),(1731,38388006855147505152417814),(1732,1080961229026295973),(1733,9371770247692936200340),(1734,14020097521899197399100),(1735,77380661434328480908484770),(1736,6494006103054195196039),(1737,8301958157414907936913),(1739,116558702747783),(1740,1148544910854865071),(1741,70126110225840185393381574),(1742,13208440776058035019846),(1743,1135007172124975158),(1744,77380661380303427791585442),(1745,1135033560404377661),(1746,77380661294708645384437919),(1747,14093884498192089202719),(1748,14093884496545103724606),(1749,16712007895),(1750,9408924972107942928520),(1751,9408924972110828724393),(1752,128452648465125391567962148),(1753,103366241173637),(1754,126035128867289459990429732),(1755,262468981064678267941168398340),(1756,1148557009912316094),(1757,1153061709319749822),(1758,12986944728738600517663),(1759,123314603042287727034376258),(1760,64079746868077093224218708),(1761,77078245219249011094184093),(1762,968373436358566035),(1763,2576175540340474259280834415018016),(1764,314472436869243447634991497248),(1765,106390158035981287140098077),(1767,21103847432788343848839105142306635796),(1768,61149173533008073363884276367995314280),(1769,1153060607593251003),(1770,1026918033095172228),(1771,1148557009912176828),(1772,8117540287063797440669),(1773,1376377),(1774,1139529467276443853),(1775,8117540287063797440645),(1776,70126110225840184721842312),(1777,435807185773826451725500874887),(1778,1116968032187777040),(1779,1544804499565822007),(1781,106390084249003342833516576),(1782,14020097521898996146236),(1783,1032479775865302696979031826468),(1784,9150242661430939549736),(1785,1711436585662906427),(1786,14020088509750529450013),(1787,14093884496544902029359),(1788,1040432131384615062),(1789,13134604256868827963428),(1790,1139542110049312935),(1791,123314344747336099095494722),(1792,815233455163146264),(1793,140204444549345),(1794,59490092511740755843565005894603890720),(1795,77380661380308928101482672),(1796,107598678076773038438522948),(1797,8560329705973257527431),(1798,1720444884563615838),(1799,1720444884764835899),(1802,1071984270166999255),(1803,8892375587506359509128),(1804,108312969494662),(1806,1026940575633997924),(1807,59243416400319521383055493),(1808,30225949706249592599789572),(1809,9408924972108949561510),(1810,12752183459),(1811,77078356138423475190014114),(1813,8043748802220791185540),(1814,8892375605650314944687),(1815,1148557009375109293),(1816,981902380337037398),(1817,14020376746176210174044),(1818,15385156583353704218684),(1819,972895731106373767),(1820,1139540462862303419),(1821,9150553435095270621214),(1822,139104932995241),(1824,139104932995288),(1825,77380587633869978248642737),(1826,1130528863346401448),(1827,9445872508951535780027),(1828,8412562074958963245224),(1829,1126026365982359730),(1830,633901773896662832675353378978),(1831,2576175539736011349473519827648544),(1832,2576175539736011340464119670374431),(1833,999917878962176135),(1835,1130534363924848806),(1836,9408961006405741690977),(1837,122408425186410819356295234),(1838,119688342092277903713206338),(1839,9445818456959444811936),(1841,1080994217999245484),(1842,1148536114761842847),(1843,1148557009912430780),(1844,631425893781140035533712720034),(1845,106390084249006641368006681),(1846,21104030021517404974869058380454166548),(1847,12987070831177568550941),(1848,12617949347),(1849,138000857333908),(1850,9297978721614351212598),(1851,959366236432547868),(1852,66498779337645340180627590),(1853,9445881521098123042975),(1854,8560262142083711697029),(1855,14020088509751603462235),(1857,15436906723),(1858,1044953874766020741),(1859,8560329705973257412743),(1860,42706621913894438075605797736637579396),(1861,7969952822025031950483),(1862,2352999702804366491168061698342932),(1863,1121528813937500375),(1864,17181909097),(1865,5192923331759285186911614091829302),(1866,999917878961954951),(1867,14093884498194169970782),(1868,1148536114761867423),(1869,102763306749625409193877529),(1870,1040432131183337631),(1871,7859128224801036189853),(1872,14646949005897947717636),(1873,1491065),(1874,107900909459610304393134148),(1875,108203214755541699263078479),(1879,1144052860663316671),(1880,1157563659545428159),(1881,981902380739747991),(1882,2454463750953809599533818548191264),(1883,9335137996365948010660),(1885,314474553079800153585719427120),(1886,139104932864216),(1887,140204444491992),(1888,15975452357973718073375),(1889,9335178533710866424028),(1890,9335178533710396661980),(1891,100617462005910),(1893,140754200338601),(1894,874024055447212738552437293111),(1895,16711852201),(1896,2535588436701712375976671587041316),(1897,14093884491596093440062),(1898,14093884491596093464607),(1900,16712081624),(1901,170160791926406762045179126039182974386198),(1902,1031432078955454612),(1904,136354877857879),(1905,309054892208587513470924364779992073607717573655773228),(1906,990912328840544404),(1907,106389641527148872540037137),(1908,8560329700475564785799),(1909,140754200436967),(1910,9187550532977523703905),(1911,12986944725439730024479),(1912,15200662117170553880664),(1913,1062977070912282788),(1914,1031445275444158612),(1915,140754200436965),(1916,140204444623077),(1917,2393564522011669832017055712854047),(1918,1121526065091354820),(1919,52896666541324006669254792),(1920,14093884498192559169598),(1922,1135039063399170237),(1923,136904701575337),(1924,17181909207),(1925,13577312605488242360361),(1926,14020088509751603462197),(1927,314470019017617729175188652064),(1928,1144046262788169905),(1929,8560329674634894049415),(1930,999919528296767638),(1931,8892375602351109079176),(1932,8560329682331811217544),(1933,8560320698773868454021),(1934,140204444623080),(1935,1040432131183288470),(1936,139104932995303),(1937,9408663734191356371094),(1938,1031424932129874068),(1940,1044928033423917191),(1942,1040424433796546693),(1943,1035953272983052388),(1944,981901280825409620),(1945,1148557008368713906),(1946,1144046262788145329),(1947,1031427681311695017),(1948,103367843513969610435764303),(1949,9445872508950931742893),(1950,810734800049782805),(1951,314474552895283167754157989920),(1952,59488916131983744046680402108340305926),(1953,1040457421293019305),(1954,2576175540340953888138649525747744),(1955,2576175540340953888138649257287712),(1956,1490997),(1957,76473265944715673285705885),(1958,262470492037476332790507159556),(1959,1032479775975951629076266516540),(1960,119860593524760),(1961,959366236768223379),(1962,77380661434355418943291554),(1963,77380587633858430155210914),(1964,981897982155915292),(1965,792726454291046533),(1968,16712081621),(1969,309521886338924840862032855069),(1970,846786653651262990050518048787),(1971,254429624301692745535431551915748568815979434134781956),(1972,13023824702788266934294),(1974,215421516141055859897210675204),(1975,32519705027659348935003224510071125509804759826468),(1976,14093884494345342246999),(1977,30830486412040401280090116),(1978,1013429776952729733),(1979,1022438075987951764),(1980,12986944728738331992096),(1981,521333689767496322760230690213159968088130),(1982,1139532215585316888),(1983,999917878961954963),(1985,761188610569453592),(1986,8523188488508103868440),(1987,1044931881915957381),(1988,1071983716921057446),(1989,103367511432038389324652566),(1990,933445177517486532621052477519),(1991,119687567288493311217205314),(1992,7010587001310781128854),(1993,77078245444448234050519202),(1994,106390084249006641569767455),(1995,8117526774614708363397),(1996,103367843446410118131081241),(1997,9224389969681868800149),(1998,262474119257666047147430658054),(1999,13577312604388730724423),(2000,846786653651262990050518294547),(2001,1843368),(2002,104465887043750),(2003,67798375979971741657494453086925111358),(2006,1139543212245418148),(2007,1085497268072390852),(2008,2535563670948496279326199804018734),(2010,14020088509751603454037),(2012,8892344070555439538312),(2014,18777597050402363529304283675741339692),(2015,981897982156111924),(2016,855784545655709831),(2018,1040435979809603753),(2020,1031427681043259561),(2021,1135026966690889852),(2022,1035947774888738918),(2023,8892362075606959333524),(2025,1085493419445690537),(2026,12148039828),(2027,1085493417432424617),(2028,8560320667435773526149),(2030,9408699767386824523935),(2032,819754093932625941),(2033,1040457421158686884),(2034,12080586804),(2037,77078356138432821441503394),(2038,9335137994714465509540),(2039,1080962874132307989),(2040,1026919677798555669),(2041,855784545857036423),(2042,8523328114940160647304),(2043,860288145685758111),(2044,1085460430070096008),(2045,1040457421158785193),(2046,15033376864),(2047,80273342496889),(2049,77075773310500540066898082),(2051,17046683769),(2052,963870937517940894),(2053,88558428450222707931988034),(2054,42041298004417267048426539611791171720),(2055,107600485893723258083909730),(2056,619027450555899340452879679642),(2058,626454788375702785757317161110),(2061,945855709890058257017306857524),(2062,8264965591174996852832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2024cb591405 0x1ec7fc40c38662 0x3a60618a80819f 0x379c59541178006) (w 0x379412a416b8b76 0x68611d82c305a6 0x26ea08bc023022d 0x370a0f2c4a90966)) (q (w 0x395a122c27718c6 0x89c34688570e02 0x1a7c16c8256848f 0x16f40e087d484c3) (w 0xb64112825484c7 0x4a6094826284ff 0x397c3de85e3179d 0x2c5c1c78acd1042))) (q (q (w 0x1bfc3a2428583ae 0xa8661b87e105b2 0x2e0c4828add1f4d 0x3ec47c875b107a) (w 0x16ec7bd865b0fe6 0xe745c28cd91b92 0xb860e5857d0982 0x1fd4167848319b9)) (q (w 0x25841e28199032a 0x23a447388b310ee 0xc760dc85cf1656 0x346218fc0711bc5) (w 0x1a4c31743578dc6 0x28d413b43958d92 0x116e1698b6c88a7 0x26a223cc68d1e25)))) (q (q (q (w 0x351c22944818a52 0x95c1578c371e6e 0x324c65e445384a6 0x1a2c380831a8907) (w 0x1b841d9880e8637 0x10dc10f883c8967 0x272226ac799163a 0x39bc24b82cf0592)) (q (w 0x3a943104551869e 0x2fb422945538f02 0xb5c12744538412 0xcc44d3458b844e) (w 0x171e19889aa8b8b 0x269a319c331133d 0x1e045cf464b8d6a 0x1ac619889ac8cb3))) (q (q (w 0x45a38acdf701a5 0xf7464d471b90fa 0x2e8c23e895b1ee6 0x4942dd857b0776) (w 0x1cf62bd8c1d0256 0x256c59d8df31231 0x1cf437787b11746 0x16ec60e81250256)) (q (w 0x1e6452084c102d6 0x267c3c080231326 0x1c6c4ce89ab0af6 0x1c842a8898682d7) (w 0x1b8464a827716b6 0x1d6c3078eed0636 0x241c26e861f07b6 0x23e4491894f172a))))) (q (q (q (q (w 0x7d41b48def0fae 0x1304187830d195a 0x1ad42bd8781131a 0x95a2a8ca07134e) (w 0xc4c1468bff1f06 0xbcc18d82770402 0x1a842a8876f05e2 0x1d423c431b931a)) (q (w 0x7d41be8e0108f3 0x24244a9861f0fae 0x13843ad88d917ce 0x130418d80e71912) (w 0x269c35a857b0f02 0x12cc390431b940e 0xb3c4c485b1192a 0x7f41318b2b130e))) (q (q (w 0xf7443d812501de 0x2b7405588c717ca 0x2c7410f87b309ba 0x2e5448388d511fa) (w 0x254c59c8bf3125a 0x1f5c4a4894f12a2 0xc4c173876b06d2 0x1e644c684c1061e)) (q (w 0x184435a857b0f02 0xa6c13b421f81ce 0xdec1868bbd05e2 0x32f43eb87b306d2) (w 0xf6c58e82eb12a2 0x154c47089031212 0x7d41008def0156 0x8ec26080e7043e)))) (q (q (q (w 0x1e044c98799131a 0x281c4d386b50af6 0x45c18d89a10c22 0x55a10fc0231482) (w 0x2264131837d10d2 0x2c7409280d50fae 0xf6c1ee84d512a6 0x23745f38b3917e6)) (q (w 0x323c32c87b30f6a 0x87c64484e1191a 0x1ad418d89a10c22 0x5ac4d68a07134e) (w 0x290426089ab0af6 0x1e6438d899d022e 0x267c3c080231326 0x37f415a824e81ab))) (q (q (w 0x35241898eed186e 0xb8409587d482af 0x13042be80ef0396 0x3be2dd87810f32) (w 0x31fc0b5c2b51f09 0xbc41798eed04ee 0x261c1c7830d0ede 0x39c0ab820101de)) (q (w 0x2cca10fc98d0d42 0x3cd4243843907ea 0x2ffc2058663056a 0x2f02170c075045a) (w 0x2c9c17089351c02 0x2e1418dc987071e 0x1a8426c8e3d043e 0x87e3f6899f0f02)))))) (q (q (q (q (q (w 0x18843db84db1ef5 0x3b4c4ad8905113a 0x38f40fa82e7134e 0x261c1c78313061a) (w 0x1e6426080e701de 0xe7430885bb0f02 0xf7409284d481df 0x13842718b2b0ada)) (q (w 0x2e0c2838c291222 0x269c769895b12ba 0x13041ce80ef1c7a 0x16ec4cf87810f32) (w 0x26b2077c21f1342 0x267406a80ef17d2 0x1a840118a411326 0x3c0206ac71b022e))) (q (q (w 0xdbc5a689190742 0x23e447b811f0236 0x74473587d5167a 0x15ec3be87910982) (w 0x29d4077c5bb0f62 0x286a092ca411506 0x9da10fcd810836 0xc3418982f10402)) (q (w 0x492243cc9505cf 0x35438d80230662 0x12ce16d831e824b 0x27a226ac33114e9) (w 0x2c7454d8e6b144e 0x29e447088f90f2a 0x9540fa82271bde 0x3d424382d704ae)))) (q (q (q (w 0x13040738cd501d6 0x3a8226dc9fd1482 0x1f5c1ee8f8f06f6 0x196430f8e6b144e) (w 0x1d6c48488f912a6 0x322446c8b8317ce 0x25bc03d84db09c2 0x29fc47f81d11296)) (q (w 0x2a143be857b102e 0x13045418a770f4e 0x13543508a410476 0x45c38d80d5024a) (w 0x41447541258046 0xcc409244db8216 0x6f43ea412581aa 0x29e443a89a4837b))) (q (q (w 0x11c1708a7f1076 0x121c498829b1c7a 0x33541c78b27034e 0x1a84520823b09b2) (w 0xcc40738fd50fda 0x16ec0a38961122a 0x1e4407580f509aa 0x69c170893c8aa3)) (q (w 0xb822a9c38f164e 0x3d0239ec6a11c7a 0x37fc215888307ee 0x17fc70283d9092a) (w 0x2e0c48988f709c6 0x1d1647088e51672 0x7ec36286ed1dc5 0x138c5e9865911a6))))) (q (q (q (q (w 0x3ce4617889b07ba 0x16ec3c885790e8a 0x74426087811162 0x1cf453c8e8d0c22) (w 0x69c498804700ea 0x2e144dc838f164e 0x130426c8a770f02 0x1f243508a410476)) (q (w 0xcc40e885bb0fda 0x2a120fdc55109aa 0x2fa40fd85518662 0x1c6c06a81250d42) (w 0x57a06ac1170046 0x2e0c59d84e101ce 0x1ec42dd8f0112b6 0x15ec3be84c1073a))) (q (q (w 0x57e2108968824b 0x1eac1048edd1a92 0x6ba0fdc6a10f4e 0x57e350861302be) (w 0x6be373821d0c8d 0x25a210ec6bb1651 0xdf46a38e0100ea 0x19664d5820906d2)) (q (w 0x1f5c3e887b30439 0x26840d78659163a 0x2fcc175895302be 0x13844698be71672) (w 0x269c0fd80e7013a 0x26b477c87ab0f4e 0x1df44ce857b024a 0x13044c989ab0f32)))) (q (q (q (w 0x21f410486a11482 0x1f5c3888646824b 0x328412983690432 0x12743ca896f00f6) (w 0x254c0af860114f2 0x1eac53f8bf311f2 0x3be44698b8317ce 0x2a143d3809d09c2)) (q (w 0x2a0c3be80ef0af6 0x39c52084c113fa 0x21f40fd84d503a2 0x49419886a10412) (w 0x27606a81170046 0x2e12077c81f1659 0x26742dd8cd91d9a 0x24d454a80e71c02))) (q (q (w 0x4962608993135a 0x3f5476e8a9507a1 0x24c408289b883f7 0x3882175c331043b) (w 0x5f426f808300fe 0x23e408f88731706 0x16ec66c87d51202 0x1304542896f0f22)) (q (w 0xcc42be81d11482 0x324179830b06d2 0x1364175816f022a 0x49426a81fb01ce) (w 0x1d403c807b01de 0x82404e845317d2 0x8c35080d50c2e 0x21f44ce409d822e))))))) (q (q (q (q (q (q (w 0x45c04e85290a4a 0x45e5e884dc813b 0x45c5f3875b197d 0x135635a877d09ba) (w 0x27432cc6f31321 0x16f40de409d8046 0x26ec37f85be837b 0x1ef4367873104ee)) (q (w 0x28a43f387eb0f7e 0x208434f84b51816 0xa162d282848b7f 0x2f9c3ad89530f99) (w 0x1afc1ed84dd022e 0x1c1440741178f02 0x47480a89ec8d8b 0xa8238dca290232))) (q (q (w 0x16942df42a1894e 0x18d2253cb17071e 0x26ea2d2c6cb07ca 0x26a2365c5d70bc2) (w 0x2740018745867a 0x34e16480d28e9f 0x223a42bc33d134d 0x216e1158b8f1d3a)) (q (w 0x189242ec22b0151 0x18963c885cb07f2 0x1d3a434c33d1355 0xfb431a487190fa) (w 0x264a43ac6990416 0x3fdc7c8487f867a 0x227619e89ac9137 0x704454c7531679)))) (q (q (q (w 0x318459548ad84c6 0x23062bd85bb1b1a 0x3c62456c5bd1159 0x241c35086b5201e) (w 0x2bfa478c7d1129e 0x1e443ca8a3110ba 0x253c41988a09233 0xeec0278d8d00a6)) (q (w 0x15ec1bb87850982 0xca43ff8b449143 0x36f2495c22b1e3e 0x16f477d498b8b7a) (w 0x252e0e9894a9393 0x21c44f4c33d1339 0x144d04871813a 0x2cac270812d0b66))) (q (q (w 0x2ce45ca88d50a1e 0xf644a4894f12a2 0x269c35a84d51e1a 0x26b44c48817026a) (w 0x1e1408c88c104c6 0x45c04e833d06ee 0x1618a84c10af6 0xddc3c288a11181)) (q (w 0x4b60fa80aa822f 0xb6c49582571342 0x2594350890700f6 0x1ad4786894b129e) (w 0x26b440b8099134e 0x1e1418a8005022e 0x27419e898d0af6 0x1604e833d18aa))))) (q (q (q (q (w 0x1ad403d894b12c9 0x264c40b89a711e2 0x1e543cc89ad1342 0x143a987550f22) (w 0x21c42bd833d133e 0x1d3c04e878506ee 0xaae1558bbc800b 0x2e1226acd0507a5)) (q (w 0x24aa450c78501fa 0x1443448f18d16 0x27a404e4005813a 0x10e423080ba9257) (w 0xfb443a8f19186a 0x4d449a820b00f2 0x26b477c8989025e 0xcf434b84ff1182))) (q (q (w 0xddc2bd8119115a 0x24d205dc4c10f0a 0x4bc09a86131e36 0x13741ec89891342) (w 0x1e543e8894f172a 0x46445680bb0ea6 0xddc34b87850982 0x24d205dc33d0af6)) (q (w 0x1dbc17b863107da 0x8141d88b811fe6 0x65a04cc98d0132 0x2cec7a784e1005a) (w 0x48c09383f91706 0x3e54131856511f2 0x26461389890b7a 0x45c4d688f11342)))) (q (q (q (w 0xddc30b87850982 0x26542bd8697062a 0x1443880bb067a 0x268204cc09d0e9e) (w 0x2643ca891911e2 0x14438833d0176 0x8e2002c09d0e9e 0x147a44099855e)) (q (w 0x4d44754005813a 0x21a404e40bb825e 0x163a788d1000a 0x2ef208bc6811e31) (w 0x15cc5de41978dd2 0x1c4464448718b06 0x15ec26087b1141e 0x2e0c5a688f90bf2))) (q (q (w 0x15ec26084e111a6 0x127430047118b76 0x25846b648ad839e 0x230647288e71226) (w 0x23466c68b4f198d 0x1d2248cc3ad0655 0xfdc21549fb895a 0x1e543cc8a78940b)) (q (w 0x1d3c0028c689457 0x28be1d48b54800b 0x28d60f681ef049d 0x8ac5c7841b04a9) (w 0x31945b98f8a948f 0xfec1fc8f4c9513 0xfec1518432952f 0x3b4c4d286251ee2)))))) (q (q (q (q (q (w 0x184437185071b3a 0x2743c2823b0982 0x2584472891311c2 0xa8e3c88b2b11ce) (w 0x9da283c49d0e49 0x3c62312c2db05ae 0xb2439047258d1a 0x2abe17f804e9537)) (q (w 0x20ba566c5ad2019 0xe5256ec7010766 0x3b4a575cec50ece 0xb4c5d34b298746) (w 0x5e60bc8a3a965b 0x1b541f2885f0fc5 0x217e3c88a888fc7 0x1d3c002881f1255))) (q (q (w 0x16ec40889ac9257 0x1d3c495809d067a 0x3cd47c44a3b800a 0x3fdc6e883230806) (w 0x1e479682030086 0x2a340978f85126a 0x26344d0885d0456 0x27417d86170546)) (q (w 0x2654002881d1022 0x28ec59588e511aa 0x3192151c74f0f22 0x4bc0b54a8983a6) (w 0x217411585fd0122 0x3f6449a416b931a 0x269409a812f0432 0x1ec0b589a11182)))) (q (q (q (w 0xa8c7f889650d2e 0x2074408809d05f6 0x239448980050e9e 0x28ec59588e712c2) (w 0x20744d389890f22 0x2a244c9874f000a 0x207417f804f134e 0x27449580050e9e)) (q (w 0x28ec5958b3911ee 0x21747f0416b8f22 0x25844d289a1131a 0x142447288e71226) (w 0x2abc419805300a2 0x204417d84c1134e 0x24ac002874f103a 0x46404e87911476))) (q (q (w 0x20744d3405182d6 0xaaa0b5c0050e9e 0xdd40cc87f5092e 0x13c1d18959074a) (w 0x2682151c7910382 0x66c78c8219134a 0x24d403b85cd007e 0x7544c68135025e)) (q (w 0x23044d042ab8d42 0x26244b282ab18b2 0x23944898791130e 0xa8c4c988e712c2) (w 0x2074408816b1512 0x15ac4ca80050e9e 0x2dac2b685790afa 0x23dc47488771256))))) (q (q (q (q (w 0x2cac47389611672 0x2743c287911476 0x1b1c069416b80a2 0x125c41e84e707ba) (w 0x248427185ff1b7e 0x15e477188d311ee 0x22c46e7837506d6 0x13c1d181270246)) (q (w 0x2743c284c10382 0x28ec49580050f92 0x2fc454440d38f22 0x632151c49d05a6) (w 0x129449a8f7d02ba 0xc7c12b80c70406 0x75403d808905b6 0xe4437182a312ca))) (q (q (w 0x217444d86a11342 0x20444c689871312 0x228451d874f000a 0x34c4c9809d1256) (w 0x143a7881d134e 0x5ac08c8051132a 0x1d3c0028811135a 0x162a002c09d065a)) (q (w 0xe240438efd042e 0x62c0c487dd0722 0x26345668f5102c2 0x3fd47be86a103aa) (w 0xe646e740d380f6 0x27419e800482bb 0x38f443e8ade800b 0x62671e89a682d7)))) (q (q (q (w 0xe6c1d082cf108d 0x14634874e8317 0xaae2f58da4800b 0xbfe38f89270bfd) (w 0x1f947be86d70555 0x26343dd83890fce 0x3d447be87e28557 0xecc6dc85e90bd6)) (q (w 0xe5451242ab8556 0x10d44e8431f83da 0x143408c8d6c86d7 0x1e4459c8bf3169a) (w 0x20242468dba8723 0x1bdc33144358f76 0x162e4ab87f4894b 0x26ea2e6c54914e9))) (q (q (w 0x84c31846c78aba 0x1c0432f47e387da 0xfb41058fe28fcb 0x2fcc5a689a4907b) (w 0x223e44786609183 0x4640908c591501 0x24ae25a8cc2924f 0x255e576866f15cd)) (q (w 0x1d02252c4030949 0x31fc3f247418da2 0x1b4413b47e584ee 0x28ee5cb8276934b) (w 0x32ba546c54915c9 0x1bfc39f4acd8d36 0x1bec363880a8dff 0x1b443678f5517c6)))))))) (q (q (q (q (q (q (q (w 0x1eec5148b9d0fce 0x1ca47aa46c79026 0x1ca60e189c08df7 0x16663de85990fd1) (w 0x3f72368c6d10df5 0x38b413b46fb8756 0x3bca3dec7670f7e 0x1ebc662467b8cf6)) (q (w 0x2cce3f587e70d66 0x2aa417c707105d 0x178c3024b35966a 0x1bac0cb4b598942) (w 0x1b5c7fb8a3a832f 0x13ac4d046eb8fd2 0x29e251dc6e10dc6 0x2dbe37086e309d6))) (q (q (w 0x2dc6746874d16e9 0x2dce0ac8d791465 0x246221ac435105d 0x1b947de482f8462) (w 0x12bc04584709233 0x22e36a83e50b5a 0x38e071856709ad 0x1a238c53d19e1)) (q (w 0x1a442d2400785de 0x129634284a48acf 0x17da2d2c7911ee1 0x75c27445ad8eea) (w 0x17de03d8ff489d3 0x24aa18fc1f3063d 0xf346db46d59042 0x4064ca8100879b)))) (q (q (q (w 0x2ff2495c66f1ae1 0x19a41384b758f1e 0x2d1e3c78b4684e3 0x3dca418c9951061) (w 0x1e040fb4b978796 0x11163c7844483ef 0x188a5ccc1f12011 0x325412246238ef6)) (q (w 0x2e763bf8f0c848b 0x117a5cfc77b1979 0x3dc419445f9026 0x6be3cb81ae9067) (w 0xb9a243cfd5090d 0x1cd436842e79ce2 0x1cd67ea8c568da3 0x312a3cbc1c112b1))) (q (q (w 0xf2c7ce49598792 0x2e162928b849763 0x9d2523c68d148d 0xf2c54b42758d46) (w 0x23063c788c08797 0x362a352c6a51231 0x1e2c69649199faa 0x24e2788092952f)) (q (w 0x2ba263c4c71161 0x208415040af9faa 0x4a63cc81288543 0x2cd20dec52d0379) (w 0x1a5415548b18cd2 0x212670688488557 0x3dba04bc1b7012d 0x1e4477141b79bf6))))) (q (q (q (q (w 0xf361e68f66966b 0x1b6a5dbc38f034d 0x119c210841f04fe 0x39c4178827709ee) (w 0x29b40068295042a 0x1fa43b884fb0c56 0xc4c2d5830d0ed6 0x338220fc38f021e)) (q (w 0x754259462b903e 0x12ce29284c683ab 0x55a0dec11d0379 0x204415541578d16) (w 0x131e1c486ea8557 0xf32375c68d10b5 0x1a245f443cd8efa 0xc9c09a83b490b7))) (q (q (w 0x23d413282331276 0xbbc6818e691c92 0xe3c7388bb71882 0x23d4682862694db) (w 0x2edc536867d17d2 0x26b2536c2ef1882 0x2f067348bbf868e 0x45413b80dd1819)) (q (w 0x2fa454684eb1abe 0x19f4309820f1252 0x36cc63c8e711782 0x29b417784d9061a) (w 0x2f3e42d8a30951b 0x30dc33e8d5f03d1 0x2f3c1778a8d1782 0x2a3442d8a4e951b)))) (q (q (q (w 0xcbc5424a8d96e6 0x2f3e34487a69783 0x2a3401d885b1781 0x2a365df8a4e90b7) (w 0x363c5f186d71ccd 0x1f41d88b991cd2 0x1b5e17788111ac2 0x216c5b984ff151a)) (q (w 0x15f4448898690b7 0x130474648918ad6 0x2e661a38992951b 0x2f4601d8bc1865e) (w 0xeac726485b90b6 0xc9c09a8ce68757 0x392470082331276 0x2e144c3838f17ba))) (q (q (w 0xbbc3f6899f0f02 0x2f663c08b8497a7 0x1efc62e80dd087d 0x5546fe82771956) (w 0x1c243138ce903de 0x13ac45f8d5f179a 0xd1c5e9867d0c26 0x55679082ef0fda)) (q (w 0x5541a38b631a21 0x10a20aacb7310b6 0x3414599842b0f46 0x38042b583d900e6) (w 0x13842718965092a 0xa8c785838f17ba 0x1b8c4c388d31242 0x269c5c2839105a2)))))) (q (q (q (q (q (w 0x267c56687810cda 0x16ec17787910982 0x33940c144299342 0x24ec03980a11fee) (w 0x22c2cc8e011ea2 0x12541c78bdd17be 0x1c8478589870d66 0x23dc490896519b2)) (q (w 0xb4451d83910546 0x13044c689a70ce2 0x26844b585bb0fda 0x2b62039c3470852) (w 0x3af44ce408b84b6 0x554039834716c6 0x29d2039c85b16e6 0x2f644e240a1828a))) (q (q (w 0x18120aacad915ce 0x2f020c1c5d90b22 0x29aa039c03b00e6 0x96e6348811113a) (w 0x1ca214c6670009 0x1efc4d244eb84b6 0xe261c487e70fd6 0x25f4271807b1741)) (q (w 0x125424e83f71706 0x2c04153828712b6 0x13043548af51c1a 0x3cd22ccc5bb0f22) (w 0xbd45a282770e06 0x3e1c1018ff70646 0x8ac62c901d1e5a 0x2e413b46279422)))) (q (q (q (w 0x2e626387670f7e 0x35f2263c81f0f4d 0x1c4c13b87f505ea 0x9542ff82db05ae) (w 0x239c03d88f712c2 0x217c595896d1672 0x1fb41158c590232 0x2742dd89f90f22)) (q (w 0x66a381ca6514c2 0x4bc4a2819b8416 0xeb4111889b1fe6 0x1e8e4fc80b904ca) (w 0x1e4476a811d1a69 0x1e8c4db47e78b76 0x15ac3f3857d13b2 0x2aac3348b7114ba))) (q (q (w 0x38f4532870314be 0x29442dd81d1013a 0x130419e8a5b14c2 0x1fae35084c70f22) (w 0x3fcc097819b1269 0x9941d682231136 0x34c4b2419b8172 0x10c47b803f1512)) (q (w 0x2cac49a8b391e5a 0x316408c812f026a 0x16ec3c887ed0456 0x162a069ce3d134e) (w 0xefe5b884e1077e 0x267c1df856b0335 0x34c4d086e30cd2 0x1e9c2dd87910982))))) (q (q (q (q (w 0x1471e89a7131a 0x30a4421419b9346 0x10ac3fa83f712ba 0x259424a871300f6) (w 0x138c5448eef07b2 0x15e459a88d311ee 0xe8c2598e8d06ea 0x66c4c48c27009e)) (q (w 0x268c4c389a7000a 0x16ec3c289950982 0x1fac3508e3d1142 0x1eaa0cdc7eb1326) (w 0x66c4c8437596c6 0x1cc35087eb06ea 0x2644196819b89d6 0x4fa0cdc19b0662))) (q (q (w 0x31045db8d3105c2 0x80478c43bf98b2 0x32cc23680691fee 0xefc1b5857d1d1a) (w 0x8ac62c83230232 0x185c3c0866915fe 0x2c5402582ef03a2 0x38f45428ae5013a)) (q (w 0x13643e48a31161a 0x2fa417d84c109fe 0xefa025c6a1098e 0x15f44e5838f1f92) (w 0x316419181190faa 0x29fc51282ef0456 0x130427f84d91e42 0x18ec32d436b97d2)))) (q (q (q (w 0x10f475944e396e2 0x1efc7a587730db6 0x3a345aa82b10ad6 0x24ec3c08255064e) (w 0x3a0c275c0750452 0x3f2448e820115da 0x31041c78bb718f2 0x289426084ff09b2)) (q (w 0x15f4271458b85de 0x2be404e858b1396 0x13041b58a7f1602 0x38f42dd879105f6) (w 0x1fd4389809c86d7 0x23dc4b085ff1c1a 0xe645958b3911ce 0x8ac62c83230232))) (q (q (w 0x16ec3c882fb05de 0x1d422982e089c7 0xe3c5db8b271262 0x2dc45b78a768b17) (w 0x26e45c2857d0f02 0x130426c84e30b16 0x38f42dd879117d2 0x2b9c27589328e27)) (q (w 0xbbc26084ff09b2 0x8047388bb71882 0xe3c7e48e8318f2 0x298c09a889a89d7) (w 0x166401147eb93ca 0x1f9c3f587810cd2 0x39c47e4820109d6 0xbec1c78bdd18f2))))))) (q (q (q (q (q (q (w 0x270a275c1d10b76 0x1b8c3348b710afa 0x16ec3c884c102aa 0x1f9e21086348b33) (w 0x3f2422982090fba 0x2dc42be89c68fd7 0x5542cc86e30046 0x1e9c3d584eb0fd6)) (q (w 0x16ec3c882fb0982 0xbac0fd402383a2 0x15f4229807500f2 0x1b8c3348b7114ee) (w 0x8c53d8a79013a 0xbec260836b0e26 0x74471e85bb0f22 0x5e414d831c8047))) (q (q (w 0x161406b8877015e 0x2cac3ec813f11d2 0xc8c2e783a305c2 0x278c67589c10232) (w 0x189c2a9885d0456 0x2b5c3c086690116 0x1eac0b5809d0fd6 0x2b6c5088e3d05de)) (q (w 0x8c53a8a8f18d2 0x13fc26c804b0f22 0x1a842638be905f6 0x8ac1df83228047) (w 0x19a45c289a1130e 0x2743f5899f0f02 0xbbc3d387ab134e 0x264c45a898d1346)))) (q (q (q (w 0xbec27f84d90f92 0x19a404e404b97d2 0x2fa402589ac8117 0x66c350802306ea) (w 0x26b4198802380e6 0x12e03986a117d2 0x49603a80790249 0x19a45c2831b1341)) (q (w 0x268c4cf809d0f02 0x2fa438682fb09b2 0x554092845282ab 0x17cc3508be90312) (w 0x1eb440f899c824b 0x12c198812516c6 0x1a840cd8023062a 0x173c594402380e6))) (q (q (w 0x1ce0a2899c8097 0x263c01185290a4a 0x2672092c0230a52 0x556292852901de) (w 0x49429486a106e9 0x299a011c0230a4a 0x1fa2092c0230e8a 0xd1c4d4416b8ece)) (q (w 0xe220c4c02302f3 0x18c17482550e72 0x8046f0822904fe 0x69c63c8df1154e) (w 0x15ac1c78bdd164e 0x1e045c28e8d139a 0x13643e480270c2e 0x4942dd8a290982))))) (q (q (q (q (w 0x2c14525874f0cce 0x138c57d419b8046 0x66c0138b110cd2 0x6240e88a4b0e9e) (w 0x13fc57089a90a96 0x49458284d90f92 0x6260118a811632 0x6220cdc7c90509)) (q (w 0x27fc08a42859f46 0x2f845e58db31c9a 0x28a408c871b1aca 0x30da174c9a905de) (w 0x23a42df88670772 0x13045b5850d0ad6 0x1a7c09280231452 0xba47fb89ec85d7))) (q (q (w 0x129c60582eb023a 0x13643e482850d3e 0x2a045e381251452 0x1e040c484b51042) (w 0x2732174c0231352 0x6ec0e189ed0336 0x3e1c22c42eb9352 0x30dc80a822305b2)) (q (w 0xd9c726431b9452 0x4546b28be101b2 0xc6c5e58db31a0e 0x1a7c6058ff71fe6) (w 0x173c4f6819b050a 0x28a426c82eb05d2 0x8c54082ef1632 0x62425a8821024a)))) (q (q (q (w 0x9dc3b388be81b3 0xad461b8e471a7a 0x1b5436486910e7e 0x28a425a80d915de) (w 0x62441081250046 0x1ba43718b9681b3 0xdb41bc81968337 0x22cc4b083c50fea)) (q (w 0x23a447385850aea 0x65e260850d16d6 0x116461b82071a8d 0x173c4f68e9d0dd6) (w 0xefc4e681c3032e 0x8ac0d083230732 0x19a457d8df9124e 0x13fc142874f0cce))) (q (q (w 0x28a45528b0509b2 0x2a041778bc71632 0x26a406c8b11024a 0x3663c086170046) (w 0x3e8a0cbc3471495 0x2a0409287c9004e 0x30c01180d90312 0x128400940d98046)) (q (w 0x3fac7aa41898956 0x38bc4098a290d8e 0x2b741d5846e8343 0x246a142c8130f76) (w 0xc8c1d78be3186e 0x9c3348afb0456 0x9e51487c905de 0x8c15ac1791495)))))) (q (q (q (q (q (w 0x2c440d080e885d3 0x68401380e88343 0xba43a780d9024a 0x8c2408023160a) (w 0x3cc1a389b48047 0x1f52013c0e717ba 0x261c3c885bb0afa 0x2f742608027135a)) (q (w 0x7444c3402781ce 0x343c01380d98396 0x14944ce40278232 0x9c48c41258a52) (w 0x2f4409280e717ba 0xea013c02316e6 0x29b436b41a1865e 0xba627f8b990fda))) (q (q (w 0xbae4088bcf0dad 0x2dcc01182e919a9 0x2dcc27f82eb065e 0x9e15a803b004e) (w 0xba62f583b30d89 0x9a175c11d1b09 0x96e12d80279f46 0xc6e19683311321)) (q (w 0x297a18ecc69004d 0x1c0c530809d0cd2 0x26821b5c0f703a2 0x268c02880d30cd2) (w 0x6ac0138fe106d6 0xc6c011881d1fde 0x3fc464c825b063a 0x14601386a10046)))) (q (q (q (w 0x222a12dcecb004d 0xe8444d883504f2 0x1ee47698119023e 0x15ac0568a5f0faa) (w 0x51c3d189610e06 0x3fbc3c885bb0de6 0x96c408881d14d6 0x3ac5298a6113f2)) (q (w 0x130407a80f703a2 0x9c34b80230356 0x2c41fd8830815b 0x96e2dd84c118a6) (w 0xc8c12a82f50c49 0x15ac24d85f8863b 0x88c32680b90796 0xe6403d831d0432))) (q (q (w 0x3b4c2d289650eb6 0x23dc4b08a890fde 0x239459c88e71226 0x3fbc4d08a3b04b6) (w 0x3f843d38e3d01a6 0x26b43c885bb188a 0x264415580f101fe 0x6ac056898d1346)) (q (w 0x9c34b81910046 0x1460118c9900a2 0x9c04e866717d1 0x2b601180f714c2) (w 0x199c5f48aaf1359 0x9c4d18991000a 0x8c64c80511e7a 0x3fbc4b0901a8173))))) (q (q (q (q (w 0x38f40a383a30e06 0x309c05686f314d6 0x32640288f3d0b7a 0x2984013809d0cce) (w 0x14601180b901ee 0x3dc5308e910139 0x8c028881f004e 0x268c7488004815b)) (q (w 0x9c028881f015a 0x2a12028c02702aa 0x32a2056c9ad1886 0x39c53f89a717ba) (w 0x138c03d897a8173 0x309c12a8a891da6 0xeb415888f712c2 0xc8c59c88e70732))) (q (q (w 0x46411185bb0a1a 0x2f7448c8c371a1e 0x3f542608bcb05de 0x2fa43c8802301ce) (w 0x29da069c02700a2 0xc4c53c82090116 0x335453d838f0b16 0x2b456680b901a6)) (q (w 0xbec01180e709b2 0x9c02886a117d2 0x2bcc3348afe8117 0xc4c47a820905c2) (w 0xe3c5db809d164e 0x13645b48b0d162a 0x2fa417d802301ce 0x1fd2056c02700a2)))) (q (q (q (w 0x196c5a6812b0336 0x72c2be88f70faa 0x2edc4c380fb19b2 0xe743cc84c10192) (w 0x24d205cc3310b76 0x81c05c82090e7a 0x136419889a102ae 0x2fa401180e71faa)) (q (w 0x2e601380510d42 0x2b641c78d1f0aa5 0x39c26c80b91a1e 0x2fa405685c50046) (w 0x2b3401386a100a2 0x1d41e840ad8116 0x3b7454a845307da 0x35419889a28173))) (q (q (w 0x2b405c86330cd2 0x3f5417d8acd0b8a 0x144350802301ce 0x9c077808b004e) (w 0x26a2013c02702aa 0x9c0118a6701ee 0xcc45ee8a8080a3 0x8c07389a91442)) (q (w 0x88c12a4023804e 0x2f2c1c38c370e62 0x8e0118050804f 0x14616782c909cd) (w 0x2a02045cc3705cd 0x19cc4d040ad8662 0x1dbc19240b9931e 0x34e6ed80228193))))))))) (q (q (q (q (q (q (q (q (w 0x204c237874117c5 0x1cc424287e481ab 0x3540f98dae81df 0x2bcc3358afe81ab) (w 0xcac1cc87f481f7 0x1984331876f0dc2 0x314c28683f70232 0x4ae2dd8b39169a)) (q (w 0x8c19f8fe50045 0x55e09a88f482ab 0x3f320d5c0d5200d 0x117c7aa848d0ac2) (w 0x38bc4098a191c4e 0x12342b08e1c84b7 0x2854713845f1eaa 0x204c717825b0cd6))) (q (q (w 0x6ac74180fb1e66 0x7cc32f40fb85de 0x3ec55141ab83de 0x8c00180d302aa) (w 0x276c74981bc84b7 0x1e2c260833914ea 0x2622155c1550046 0x267444889930252)) (q (w 0x8c29384c10556 0x204c0aa828502aa 0x96c37a81ab0f76 0x34c0aa80fb0cce) (w 0x26820d5c0230006 0x127a12dc99f0cd6 0xc07d81ab0666 0x3ee0aa80d30046)))) (q (q (q (w 0x6ae4c38e0117b9 0x1fd437086631a0a 0x143447389610696 0x1e2c26085bb170a) (w 0x149c00186670ef2 0xe646fc81190046 0x34c177822b0646 0x55401180fb1ffa)) (q (w 0x98c2be81aa81f7 0x16c68781490696 0x22c0138ff71436 0x39c5ee8fd5195a) (w 0x8ac08c832301f6 0x1e2c26082ef1bf2 0x55406980030cce 0x8a07dc0230a4e))) (q (q (w 0x3ee07d81499d46 0xc0d5c34b04b5 0x358a07dc0fb0046 0x30dc020811501ae) (w 0x3a8c7e48f25071e 0x3ec104831f1fda 0x1c34069802309b2 0x87c30640fb82aa)) (q (w 0x7747a885911eae 0x1ef47fb8c0111de 0x12d425280cf1816 0xc8c4108667131a) (w 0xc1a5822b05de 0x8c069815501f6 0x30dc6e98276850b 0xc14281aa8557))))) (q (q (q (q (w 0x744ee42858046 0x28c437a865e85c3 0x522173c1ef03e6 0x4c1eb4149850a) (w 0xa84142c019003a 0x16442d087671a7a 0x82418f8aeb072a 0x55407d88210292)) (q (w 0x255a07dc0d30e1a 0xd2c5eb41499836 0x8c00180fb0543 0x1dbc17a87e4863b) (w 0xdae1158be30646 0x297a048c2bf0121 0x3a8a1baca650cde 0x3fec22984151e86))) (q (q (w 0x55401180030cce 0xc8a069c0d3063a 0x1f84155822303ce 0x18c431a81f30fba) (w 0x3f241c682ef0412 0x269c33789a082ab 0x3ec001834b03cf 0x17fa011c0d30046)) (q (w 0x1be43a340d397e2 0xc7601f84fc81f7 0xe263dd8a391695 0xe560f881ef064d) (w 0x2fa1d5c47d172d 0x67e0b0819f1eea 0xece309867f1841 0x18dc47881710151)))) (q (q (q (w 0x169c4dd40a98456 0xac413b41718b2a 0x2d3437081ea8773 0xfdc47b86631672) (w 0xefe2dd8c1f0bfe 0x299c3458b5f0f55 0x117e5b98023067a 0x117a237c4ab0861)) (q (w 0x2d1465a445f9ab2 0x1fbc1cc86e10cc6 0x16ec095875d1662 0x2e3a095cb4d1672) (w 0x3c62240c3d707a6 0x4bc2408ff70406 0x2442fe4485826a 0x21c0eb819e8123))) (q (q (w 0x37743b48ec2833f 0x173c3b0449f8d9e 0x1dbc19144a59a9e 0xfdc37083990cca) (w 0x143428581eb1662 0x308a253cb39169a 0x26646ac89a90d16 0x117e0118b7308be)) (q (w 0x3bd2263c6891845 0x29bc5a444e38a86 0x13ae2d58bc909fa 0x111c00c801d07a1) (w 0x4aa1f7c3f307de 0xfce34387910456 0x2a634580a90f4d 0x16ac2a184e309d5)))))) (q (q (q (q (q (w 0x13ae090865289c7 0x154e21c843d0bdd 0x3e822b0c2750e41 0x348c28445858992) (w 0x2fa2c5cb310fea 0x3044c04591813e 0x165426684f48b33 0x16863b883228b2b)) (q (w 0x150c68d818509c5 0x169e22383d489c7 0x3e5a2d5cf3b0555 0x7244b245bf87d6) (w 0x1d741c845c5930e 0x8cc19145eb8c9e 0x189e73889f88bdf 0x36741c8850503d5))) (q (q (w 0x2d345f98b390dc6 0xb141658bbc83d7 0x1b941fc8b5c858b 0x14340298bb08597) (w 0x15c46df43918a12 0x2a5a282c5ff0bf6 0xc5475145718232 0x114e34c84528c9b)) (q (w 0x3ccc25f857117f1 0x267c74187771876 0x264c3dd898d1bb6 0x400c61b45718c9a) (w 0xc8a329c2ef071a 0x15c4100822b17c6 0x26343298fc918f2 0x264c1778ddb000e)))) (q (q (q (w 0x42449a45718c9a 0x2f84114808b0ccb 0x1b16003898d0652 0x12944c48ff30c39) (w 0x2ce400386c50232 0xde41e244a5969a 0x17fc7bc82cd1a16 0x250c4a088b311fa)) (q (w 0x1d3458e86ef0f42 0x36a45fa8b310fea 0x2d3470784a50732 0x2654295878b1672) (w 0x376c20f89871346 0x15c44d6864d1326 0x3fb21bcc33f1322 0x1ddc4cf820907d2))) (q (q (w 0x1e2c1bc89370f42 0x376c19f89910a56 0x360c6d44379934e 0xe643d0874d0ea2) (w 0x8ac19189370232 0xde44d083f31bf2 0x376c295878b134e 0x26b4326899305de)) (q (w 0xde619f89910ae2 0x267c3bb81eb1de1 0xa8c4b2807b08a6 0x7ae295878b0dc6) (w 0x24dc1f9c7770f41 0x46404884a7133e 0x26846fc822b0646 0x26b41bc870d03d6))))) (q (q (q (q (w 0xcfc4c882ef0ae2 0x264c6ed852b0f16 0x3fcc33241eb8c9a 0xec46ac8007176a) (w 0x16ec2de89ad1312 0x264c6ed87c903d6 0x107c6ac41eb8c9a 0x7ae0f581cb130e)) (q (w 0x7aa1bccb4d0bd5 0x1a6461041eb8696 0x55e09781568ae3 0x3ea2f5c379126d) (w 0x7aa07dc5ab05b2 0x88c12741ab8356 0x3f241c38c370e62 0x6ac18f8d590412))) (q (q (w 0x3a8c0f586671bb6 0xc7e22f81ab8e1a 0x112c3de87331c85 0x339c3318255004e) (w 0x120409a806300ae 0xbbc1918df901aa 0x105427c40d58456 0x9c045821f1436)) (q (w 0x1c06a84cf0212 0x3561a5898c804f 0x7ac333831f004e 0x9e6ed8ea30356) (w 0xfa40aa834506e9 0x199c6ed814903ce 0x5260138ea303d6 0x9e01382a103d5)))) (q (q (q (w 0x6ae1d9820908bd 0x9e6ed8149004e 0x5262a1859d093d 0x109a0c1c1831ea1) (w 0xcaa0f5c43100b6 0x1adc219421f826a 0x267214ec71f053a 0x2d640c142a1804e)) (q (w 0x5260a48543096a 0x5220c1c1111269 0x33a0a4c8210b3a 0x107c2d581dd0446) (w 0x264c59081491ab2 0x16746ed8821131a 0xe4a0a4c3330542 0x295421a865309c6))) (q (q (w 0x20545d4838917c6 0x26344c989ad0f76 0xccc150859d1bb6 0x9ec495431f8292) (w 0xd1613a81b7108e 0x211c0db81f91321 0xe641cd83a1094a 0x264c4d189950476)) (q (w 0xf144e9892a83f3 0x6cc0ec896505a6 0x3b4c3d785b10c0e 0xa7424a81f91a12) (w 0x12c2d283fb1312 0x23546ce82cb1ace 0x22cc4828bf3169a 0x250c49c8937127e))))))) (q (q (q (q (q (q (w 0x265411d878b0f42 0x18443bb89a30b3a 0x5441a241d98dc6 0x6640ca82a502a6) (w 0x140c20f89870372 0x36741658d5907f6 0x21dc482891111aa 0x258c4ad895d12be)) (q (w 0xe8c2e7804b0f26 0x268c4ca823b0f16 0x7e63088777134e 0x2ed408482ed1269) (w 0x26246ac82ef000e 0x269c2a181d903f2 0x52418f899f1326 0xa846ed87c90666))) (q (q (w 0x12b4009414984b6 0xfec28541d98946 0x13247b241f9823e 0x76e0ed8536853b) (w 0x1c820a4c34b0291 0x17ac3d042cb859e 0x1db42b842ed8f16 0x16744c88209045e)) (q (w 0x5246ed833f0542 0x5261a589a10696 0x3e8c013c0271ff9 0x1db43468a1c8543) (w 0xd1622f8148863f 0x3ea10fc233043d 0x3ee3468821096a 0x265a1bac22b1f49)))) (q (q (q (w 0x150c5c3831f1faa 0x345c79a8bfe8713 0xc7c21786630942 0x3ec205822d00ea) (w 0x424088898d126a 0x150c346859d0712 0x5241a282a10696 0x6ac6ed4027804e)) (q (w 0xea013c0270292 0xd1c4d040fb868e 0x6ae1a389348293 0xa8634588f10f4d) (w 0xd1642583471489 0xe2603c869f1445 0x1b6a1a2c3451595 0x375c31482950da2))) (q (q (w 0x1e9c6c78c791cce 0xd2c1a28b048727 0x1a8c35488e2868b 0xd161a289a28767) (w 0xc92219c69f1f45 0xe8c3fa44358272 0x127e344865c88bf 0x129657188231625)) (q (w 0x132635a86770e41 0x259a271c34b1331 0xcaa281c1cd0376 0x8c52c453780ca) (w 0x8c466457194ae 0x100428c45a5804e 0x18764828e088bd7 0x17ae2ed853d0bd5))))) (q (q (q (q (w 0x3a547bf8e8507a9 0x14f425084010bd6 0x8c79846298bb6 0x1d343eb464d9c62) (w 0x4cc1e846538fa6 0x3fdc21a46658276 0x244411e861e886b 0x3aec4ad895d120a)) (q (w 0x1dec30886ad0dc6 0x1e845b0423d8d6a 0x352443246a98a46 0x59c1cb46c58426) (w 0x6041ad839682cf 0xb1c16488ce86b7 0xf4c1ea8518858f 0x29cc0118a708a33))) (q (q (w 0x1b3e41187a88d8f 0x2662027c377009d 0x35c09f46d1867a 0x1b5e1a389988dab) (w 0x30d236dc68b1e31 0xa8442e4037806e 0x1ba665d899a8543 0x1bae0f781f30cc1)) (q (w 0x19ea37cca0d080e 0x1a44610467b8d92 0x8f2381c1f303da 0x1d5c270423d8cda) (w 0x1c6e06a8aa68e27 0x1cc600b801b0022 0x24c239ec3311261 0xff4322473f8672)))) (q (q (q (w 0x15bc73f43fd8c8e 0x1d061b486528c8f 0x94c51a807b05c9 0x1d5e3ad8db08e9f) (w 0x7bc0f682670e9d 0x144fa474f84da 0x28345048a1f068e 0x1d3a3adc5410a8e)) (q (w 0x26341a389f50d42 0x1d3e38687318e62 0x189c187810f072d 0x9cc0f681f104ce) (w 0x124390426793f2 0x1ad433486e30f62 0x189e1a58aa68093 0x111a389c7790e25))) (q (q (w 0x1f423b0c59b0b1e 0xd2c7a847a38ae6 0x1d3c221843b087e 0x1ea41778e888f5b) (w 0x1f4e19e89348f7b 0x1ef23ebc33d1ea1 0x1f5c4a283d50a82 0x10fc3d689bb07a6)) (q (w 0x1ef63a7843b0886 0x1ef449883311ea1 0x1d3c221843b087e 0x1f5e19889348f7b) (w 0x14623eec2ef1e65 0x110c2f985f10a82 0x14663de874f087e 0x14fc0a28bbb1191)))))) (q (q (q (q (q (w 0x10fc221851911da 0x147228cc74f0876 0xf4c28c81390a82 0x189c39e874f07aa) (w 0x110c21f843b1ea2 0x3d441d45198e9e 0xaec38445f181d6 0x13e215dc6610cba)) (q (w 0x30cc70e47bd8a76 0x1f8638686670cea 0x23623f5c6951865 0x1d5e2708c890eae) (w 0x109c216807b0979 0x1fbe34c8c32897b 0xf44386887d0979 0x10ec21f86a107a6))) (q (q (w 0x186439e44bd8e9e 0x2743f588cb0cd2 0x151c466864d126a 0x23141eb870d097a) (w 0x146471883d307a2 0x1d3c21d843f0886 0x39dc27d44bd8fa6 0x1cfa30cc56b0b02)) (q (w 0x194c0fa836918f2 0x30cc46586b51b6a 0x186449c8b3b0e1a 0x24d42a188ed07aa) (w 0x1e84462809d119a 0x1f4c4a287e10a46 0x1dd43c583d707a2 0x146471885a511d6)))) (q (q (q (w 0x10fc22184bd154e 0x20e239fc74f0876 0x7f44988879035e 0xbc140836918f2) (w 0x184432981f50f6a 0x1ad46da8b9f1c12 0x1a6434688cb1266 0x2cec5f986190e7e)) (q (w 0x23b449c8937120a 0xf5429185430f42 0x23ac3ba878b0476 0x16943f0809d119a) (w 0xf5c1e884bd154e 0x10ec21f85191c62 0x2514462874f0886 0x314432942818fa6))) (q (q (w 0x1cfe59d86b51b6a 0x24c439f87ef1c39 0x14bc3d089390672 0xa0427a89350ad6) (w 0x23ac04e8775119a 0x2a9c3c585a50fc2 0x23141eb870d097a 0x146471883d507a2)) (q (w 0x1d3c21d843f0886 0x1dca140c7d3128a 0xcbc464433985de 0x1fe43d344bd8502) (w 0x233224fc49f0d12 0x14be29185471912 0x6140bf81ad027d 0x1f413282b9072e))))) (q (q (q (q (w 0x1fec3fe83250646 0x144424f85190f52 0x1c341e887eb1c8a 0x251417787730502) (w 0xf5421d84430fa6 0x5fe1eb874f07a6 0x151c29784c11199 0x313c63c80e702fe)) (q (w 0x127c49980ab03ea 0x253c4838e450a22 0xbbc3b987af173e 0x1ad43bd84bd1262) (w 0x1eb44dd87eb1196 0xf4c1e883d70e1a 0x110c28c8e3107aa 0x25143a7843b087e))) (q (q (w 0x5fe3e482810fa6 0x23220c2c54709e9 0x15ec4768281028a 0xf542b58185119a) (w 0x10ec21f844302fe 0x23b224fc74f07a2 0x233427a86190a86 0x15ac24f8aa70006)) (q (w 0x38c41ea83d102fe 0x10ec21f84430a32 0x5fe3e989450e9e 0x127e1778c190f51) (w 0x24d424f83351261 0x19344dd8547030a 0xf5c0bf88eb0b4a 0x146471883d507a2)))) (q (q (q (w 0x1d3c21d843f0886 0xa0446487d3128a 0x8d43ee82ba82ff 0x26ec70e89330fd6) (w 0x199c33c86770ce2 0x251414088c902fe 0x110c1eb870d0fa6 0x10ec21f83d307a2)) (q (w 0x2ef20bfc74f07aa 0x15dc1b983830e2a 0x176c72942358b12 0xcd62ea8e528503) (w 0x1f043e180ef0cb9 0x350437a86870ece 0x1df458b40ef9036 0x8a412643738046))) (q (q (w 0x12be257842a893f 0x16b47c682351405 0x24e459d86b50f62 0x24fc46a8937169a) (w 0x12f61a5899a846b 0x100e34484031b35 0xc0c3af8763190d 0x262a181c77d106e)) (q (w 0x15ec58d452f8a4a 0x16962a38ac28aef 0xc9a045c08b104d 0x10c18e45ad82ae) (w 0x10c01f87bc863b 0x165c009403f8996 0x37c0c340438b52 0x157c0b6467981ae)))))))) (q (q (q (q (q (q (w 0x157e2678e8a82db 0xe0e1c186bd0ca5 0x3c52303c5430c0d 0x3b6458c45d58baa) (w 0x2b0a344c5230a62 0x14d44d647159ec2 0x14d634487151632 0x181a344c59709ed)) (q (w 0x42427b46078b3e 0x15047204715899e 0x1d7e40d8e068e7f 0x393a369c6d313f5) (w 0x14cc6f547638b76 0x38ac20080128f5b 0x1f765a78b468f7b 0x3672160c2c1014d))) (q (q (w 0xafc13b47e184e2 0x1fbe4258a328fd7 0x1fbc3fac23b16e5 0x15c653484d90ae2) (w 0x224c72e87b70c9d 0x295a3f7c8bb1172 0x15c62b88b731d9e 0x1d243a382970fd5)) (q (w 0x119c01b47eb86b2 0xde105862f0c62 0x16ec3be85250fb1 0x15ec3be8a8c88cf) (w 0x1fe66a28eec8fb3 0x2dfa1b1c0e306c5 0x1d7474647fb8a82 0x1fbc1fe4813967e)))) (q (q (q (w 0x20565f98b4d0fdf 0x1dca072c2f901c9 0x35c06d851b0ac6 0xbe639d825681b7) (w 0x2942160c4910581 0x47409089d90762 0x158e1d886f28923 0x299a379c28b06d5)) (q (w 0x305438948318696 0x117e2e1845e8e27 0x1374270802d12b1 0xbdc0998326906b) (w 0x13042d98834906f 0x15ec26081bc906b 0x187630e89229077 0x3ec238fcbb90e3d))) (q (q (w 0x1fcc74b82a906a2 0x1dd413543518f62 0x1fce3e0880684d7 0x1c82403c35f0771) (w 0x367230ec6690c3a 0x18d242dcb2919be 0xcc02082570e5e 0x217e1038f250d26)) (q (w 0x35c01980571199 0xd6414683b89117 0x313a448c24d0773 0x81c115868b02e6) (w 0x226e0e58f629127 0x190c31e88430d51 0x18f66148bef0f22 0x32c1a9831916ed))))) (q (q (q (q (w 0x230c3e883010056 0x2cac2bd83fb09c2 0x265435486450982 0x1e442dd85230f62) (w 0x2fbc4ad8b3b1706 0x257431e89111852 0x18fc4218b608057 0xbf45bb43018cd6)) (q (w 0xf7406583530632 0x188427088c30fa2 0x1304595857b07f6 0xc0435486450056) (w 0x1dec3d889950c7a 0x2e0c3c885bb0a46 0x2fbc4ad8b3b120a 0x18444ae89111852))) (q (q (w 0xf740ba81008057 0x13743e880cb05fa 0x15ec1fd84e11186 0x192426082491656) (w 0x2e0c291877b0d52 0x30a45f7895b1676 0x258447e895d1222 0x15ec30d40cb8c22)) (q (w 0x32c3358b610982 0x148c3bd87b10056 0x2cec5c187910b76 0x1dec323402b92b6) (w 0x4062058e0a8197 0x83c31782970615 0x7a415f832a82eb 0xd645e541e98462)))) (q (q (q (w 0xafc0708b24857f 0x34ec5e542bf81ba 0xafc3b9835d06c2 0x26f215fc2ef0c26) (w 0x5d413b42fd86fa 0x6c17786130462 0x35c1934175857e 0xc42180c17505de)) (q (w 0xc66107862f052e 0xc0418c8d5f04ed 0x6c15f81750cbe 0x10fa0bac2ef0c26) (w 0x135433082bb0466 0x5d417786130fc6 0x23d41dd893c857f 0xc06466892f11d6))) (q (q (w 0x35321a9c011002e 0x1354180866100c2 0xd4c17786130fc6 0x184c080430182ea) (w 0x1d3c33d8a2486a7 0xf44316461b83da 0x1f8c15f83530d92 0xafe0ba86130c36)) (q (w 0xd2455343018602 0x8cc3f188c906a7 0xc041fb86611e86 0xf4a180c1750c26) (w 0x7bc119861b8fc6 0x5d4309865f0cba 0x38c61b90108c43 0x3ccc3dd870117c6)))))) (q (q (q (q (w 0xbbc30988bf057e 0x40470c40e38c42 0x10f436e8c330c5e 0x184c631877309ae) (w 0x1bd4071817505de 0x4041e840e38c42 0x83c18c86310082 0xafe0ba82ef0c26)) (q (w 0xbbc309823315ed 0xc067d1830089af 0xaec316872b0f4e 0x12041e9843f07a2) (w 0x18840ba861309ae 0x184c3f182bf01c6 0x1984031861a81c7 0x184c071823103d2))) (q (q (w 0xc02071c17505de 0x1cbc20a87a704a2 0x18c431786f50e56 0x7bc3a78a250dd6) (w 0x184c31080e303da 0x1d3c3818a2481c7 0x18c443283d084a3 0x8cc1e982130577)) (q (w 0x5d4309865f0cba 0x2472180c0e304a2 0xaec10984d782fe 0xc6427686308577) (w 0x200c5f18773041e 0x18c0f4832b179a 0x184c15d82330cc2 0x38c128817505de)))) (q (q (w 0x1e9c1a941e98602 0x18b446482338e56 0x4043f183e90902 0x38c128830103d2) (w 0x382a071c1750c26 0x1bdc36e41e9881a 0xc443178013070e 0xf440208e1907e2)) (q (w 0x8cc48e43018c26 0x18b410985191192 0x9dc3e283010c62 0x19743758231057e) (w 0x5d417786611e86 0x101c30980e303d2 0xe381c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,6235476935654840655957),(3,959367338091946117),(4,968374537145360519),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,16979255381),(19,139102516093015),(21,7768700182563646550120300613918744),(24,7674638256168252850309),(27,76171182117838041390588037),(29,1376296),(30,108313439240333),(31,1121514519010779269),(33,995412629462950021),(34,5111761501465224958596606862622853),(36,38388006967746293205008432),(37,14093884491596093382687),(39,572025878662783007),(40,1842034377115516977),(51,59848580340445931772117127),(55,19948751844240868136501252),(57,6442786840),(62,8486358058452854882472),(69,5213208214222250405604066105507988),(70,140754200354985),(72,76775645023141754001875113),(73,4482949852765715331848118853501061),(75,389300641935232441916208542080267184160785),(76,1035927981732978822),(78,6235476935654773530676),(80,100062001020969),(84,1121523313090568342),(85,107598678099293235598630948),(86,136351656640537),(87,7047471485557815869588),(88,103366958029716727928627222),(91,67102393548584484380786833),(92,1035920281392979992),(93,9297983259302731743356),(97,16643981367),(100,124807321936022),(101,14020088505353087230043),(102,10404224882845128286229),(103,132502493905041),(104,14362001461),(105,2292184663456931943283924251574304),(106,1335417),(108,10469777441),(109,68312389455026564260602003),(113,1044962122512392373),(114,7748474768760792842387),(116,16644489336),(118,9187564043773116645430),(119,77077913371531361771659426),(124,2031669),(125,1376281),(128,1044962122311065735),(134,990910679572783237),(139,8523427186985137373320),(146,123151275712597),(148,29319845722928921511911455),(149,68626101373407941757181506039352852567),(150,107600485893726007131431013),(155,123709487833223),(160,117659959279767),(162,1843241),(163,71282427402458385694621018403612336149),(164,15435874345),(165,1121523314164293729),(170,76473118411307575621886121),(171,9371770235597569949822),(172,1376309),(174,31737894552615939261458378806519922708),(175,636377351706840189066081116329),(178,16712015912),(179,76169300279688057769386131),(181,1139540463332327612),(182,995397782834733202),(184,9335169515514951745656),(185,8560104494653659848837),(187,886420382720331310691951353880),(188,16643981353),(191,80273342496881),(193,7859128208856238309400),(194,1121517267790217412),(196,123709689569413),(197,2576145826151499392545709246177286),(203,136350717116441),(205,38387564236863727164506116),(206,2576168112700238546999185020272672),(207,557121078272726585324201902213),(208,1376311),(209,309520676712101926535528972310),(211,103366241001619),(212,68010268423848631332905102),(213,80273342496809),(215,108203030288100962167349295),(216,12215189529),(219,3969690555134157295794631275832246199942234148),(222,35666890761360860283920409),(234,6383334645262242160775),(236,132505782591621),(237,8302034753247350333585),(241,118211795656837),(242,9150598490336890331256),(243,1080990362527146008),(244,8560329705974398378119),(245,1044953874766004359),(251,107598235323386772274356229),(252,103366958029716727928135687),(253,8449424030210194456708),(254,10773132750418941878276),(255,10773348923201055662084),(264,8707908163811694452869),(266,1026915284316102788),(267,1026919682631049348),(270,55012803184930330922893340),(271,8523251546600273862791),(272,10846928735012546469894),(279,1031448024491663570),(282,513166913346809106055698241195081309110301),(283,1035923583082487942),(284,1035927981531652230),(286,314474553264290111771061764137),(289,106390158035981836896362576),(290,77075699505508196780597405),(291,9408879931163330027679),(292,106390084249006641502658592),(293,136905372737705),(296,15369674915),(300,116010624778388),(301,1035953266741813272),(303,954879129949479044),(304,1085463728806461576),(305,292183169117072673797705031702),(307,138552760623156),(309,14020097521899533074492),(312,13245334270803194994789),(314,279807395833728110513388732462),(315,102266259734690),(319,8892375574860163776647),(320,8302007728900404797575),(322,124809201172684),(323,2576168111189302633407583976308806),(329,125355601207437),(332,5172482445580949881309593787973768),(334,103367511432038939214684179),(336,9187518980837935956118),(337,34156213156237184156237841),(339,2576168111189302646921681460396064),(341,77380587498728999716487330),(342,130870278536229392593764366),(346,16644374648),(349,4868352778273971378819967776604294),(352,131402243891334),(354,2292174755704676234238832587186217),(355,262470492148165809932798926895),(357,13577312605488510992429),(358,18611342099260499994968268333337944110),(368,65894058146376852752597022),(371,1085495069048594558),(372,1148555357825917087),(373,314473646569812802011127865369),(374,30408666569216166880081870227243728983),(380,72846525433422369961312392),(382,954848891298807869),(383,2292184664666116030829683314130976),(385,309512818362206001125912772628),(397,1474615),(398,990910679572848773),(399,127007754363015),(410,8302021240249378291847),(412,1126024165750923445),(416,16644473000),(417,16712081633),(418,876630),(424,519972560685220444057251513871489424703549),(426,8523220013705227059332),(427,886403456061535570322036416582),(429,1135028614817218715),(433,1017931177758515355),(434,2494976570029928184136791969284128),(437,77077581330114941900103842),(441,1116958686137999445),(442,1040435979809628329),(444,8377088290750082539626954920493143),(449,14020088508101261893661),(452,1085464278830751877),(456,465525886210969631695190647876940898877516),(457,77380661434361466257318050),(458,12282257558),(466,14093884494344268242975),(469,4095636590559383044100),(473,208915598762037),(476,105016045478050),(477,4686035998007800537158),(479,38552297525415483866662067206969622550),(483,80273342496835),(485,262474421489161483201370275844),(486,3791296842547965806306443742599900221635870724),(487,76170738896019683243917379),(488,887298196832829572),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(495,1747442840008957956),(496,1459221259950268420),(503,1031444175731146949),(505,13872496543862660833368),(506,1026937276964839556),(510,7261909810680282510471119617310798),(511,860288146021327007),(513,616563963442890313427863593164),(519,1035945575865442438),(521,17181909205),(526,1062975419496824969),(527,139102516584605),(532,8596943904965699231829),(537,16175145185),(538,7932924208294994919583),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,986377388634980484),(546,14093884496543895789647),(547,119860593524899),(549,5131922579947303091869184766943368),(553,1139536611954204808),(554,100616253898804),(556,9150409306713055330424),(557,309519165702405850142901272593),(558,1044953874564694152),(559,1720444884026662943),(563,314474552489432276285918461972),(564,7564052382712339865754),(566,1144031963700273247),(567,8560302678878405034120),(568,127008694296791),(572,127004935749767),(576,574474000446768720772995268740),(577,63145550647122476797166260155119796292),(578,4706091014078297540169694620868744),(579,815247201408360596),(584,77076068467364532108599319),(591,6752301057431852613767),(594,9482761497890326970464),(595,68626080972150954960494630187058257942),(599,8560212596989648576648),(600,77380144799411770892746909),(601,35062427847049946270531604),(606,14362288214),(611,16711999701),(612,111225787599531549271654441),(618,7342628397935618048132),(619,131951194325124),(621,9297974251003831173244),(623,12544200349672429617172),(625,14228070484),(626,63140865368410444705342629295335899156),(627,1842030525603495980),(628,8302003224201131188381),(629,819741999438700567),(631,9408884439712303276198),(633,70126147164367078200475797),(641,86871082541081),(642,67797767473017683897890856354648948765),(643,111225344864159682556985361),(645,12617996333166656798742),(648,1144052860663316666),(649,959367336615452819),(650,2535588435190149223542019976560672),(655,999917878961578119),(663,12986944727638753320991),(666,1144046804959764569),(667,7342659925882862485639),(679,126035128804232467466305562),(680,139650191573017),(681,1008928926440464542),(682,102762974739760578751537172),(684,6567757045053180526616),(685,126035018123768025208995866),(687,972894630655205523),(688,500914421684384458613345004665379018375214),(689,1148522920420827161),(690,2393564522011669832017055712854048),(691,132506520756388),(692,9408852908469007302810),(696,136901278269492),(699,9372080965826292457557),(706,103367511432038939214929939),(709,520008285837809994842003416201910221987902),(710,262463237744553761983627837444),(712,62870046294216368882516103),(714,1139531116745236676),(716,614081130122062079134840848400),(720,116011228913830),(722,1144051209113419860),(723,65894242622850078675615876),(725,77380587593326032837787810),(726,76773541855591934098178174),(731,106389051204313617334009887),(735,990909030104211589),(738,702640713216827416),(739,16912449591),(742,1121515616441466934),(744,2555846082366163931527589801771038),(745,2555846082063747991168796903096350),(746,1013430327178879126),(757,123709488251087),(759,1040435979809603719),(760,14942245541958624911366),(763,1040445326530781329),(766,1071983720276615337),(771,8302034749398522790045),(778,140754200355045),(780,527425932573040667241065750621),(782,287236245327382478658267021360),(785,107599010140684363212816420),(786,837766848812695697),(787,1116972980930379801),(788,8560302678328783331490),(789,139104932864213),(793,15301640247),(805,1080932637361348632),(806,9335034403677772824780),(807,14093884496544566927454),(808,1022571721747150195846537592854),(809,1711436585126035516),(811,1035925232349929606),(812,12215287860),(813,314466089824209518745889587232),(818,7932987261437885997188),(828,6936696433976968110220),(836,8080646798916378140820),(850,279808000370424893023302664236),(851,15237542093418975084594),(853,15089828501747556081668),(854,14093884498193834369118),(855,14905478176593219559468),(856,17046683703),(865,2271899778577775274351287710793772),(866,8560320691626036068485),(867,1139528367697477686),(869,9408956494009484279928),(871,136905372737752),(872,14227767349),(873,9445818460806594298029),(874,963857191810539654),(875,14227767337),(876,107599010140684363347304516),(877,9187518980837935972488),(878,1135039063399170220),(879,633901471333153050184327233708),(884,14362673238),(886,1819524075560099884),(888,9482747966750479745108),(889,631419546256301606794429767842),(892,127558852304982),(893,1148522919883980959),(894,9408924972108949676201),(895,77380144848956864553672879),(899,1080995317645164718),(900,1144046262788145326),(901,1144045712428351662),(904,2576175539736601658792478325252116),(905,309521583664725558138837106708),(906,990910679572979859),(909,1116982327584538756),(911,13245271212161739063376),(914,1040432130579267720),(916,1008892084880678937),(920,1966243),(922,824258248282652820),(926,819735405523927065),(927,139104932995287),(928,1711471770639106140),(930,16643981365),(939,170160459457165872263167716344191502286868),(940,119688268305299409180672066),(941,9187455919443673808921),(943,77077913376038260135559344),(944,1013431426489106595),(945,2576175539736011340464121482543136),(946,129359564235807841105625138),(961,309519165813126866775161995317),(963,1121523862778576950),(966,136353804632183),(969,38387564200851427920691238),(971,38386973837479377283309590),(977,114852565098911131306205244),(978,1121528813937500376),(982,106390084249001693230137369),(990,981902929958592674),(995,123709488226454),(999,1711436585663037499),(1001,80273342496821),(1002,2393564522011669832017055712542742),(1003,80273342496823),(1004,309514329740854973941332312084),(1006,14056991010046415265854),(1008,4686036006804967432262),(1009,1044961022799421573),(1010,631419546256495266526410383522),(1011,8707908163813103665289),(1013,633898146454972586095898132642),(1015,2341921085449179524859513423507037690847414707777910177858),(1016,4259615217133407037068699517697311712884391967),(1017,77380661375804228358594766),(1018,1474601),(1019,1589840494832894014),(1020,633902378322665666335762530401),(1021,140204444623063),(1027,860284847150874779),(1030,9445881516149314142367),(1033,20771540461077702513061222741056946196),(1034,309054892208587514135781786254548807814840141776257090),(1046,1751936540138848260),(1047,8523220018653901873302),(1048,136351521865753),(1049,25691666153878105062809606),(1050,3791284592382756674807702599362803007866126412),(1051,118209782268051),(1052,1751958533056086060),(1053,37783285731455555479003161),(1054,127008962322565),(1055,7748447747163028619411),(1056,126035128795223068785541180),(1057,12618144956902162473030),(1058,16711999703),(1059,262460819745340580137078677510),(1060,7748194942241508022844499318915116),(1061,16711868585),(1062,3252489),(1064,15089778950056423038980),(1065,3350799),(1066,139104932864215),(1067,16107044917),(1069,38387564200851427920756767),(1070,76775977064509790529798294),(1071,72846599206873573071593605),(1075,3547417),(1076,16912449589),(1077,3318043),(1078,3350811),(1079,7969961830873688367239),(1080,2535563671855448907461402672087084),(1081,3547421),(1082,129757741392005),(1083,3547423),(1085,3252517),(1086,16711950505),(1087,12214255669),(1089,3350823),(1091,262462330902642123870004674578),(1092,14757656497436332810258),(1093,954846144130785364),(1094,14352044320389790793794),(1095,76775645027646455489609894),(1096,57733181517058012800630920),(1097,9187518980838741319813),(1098,136894835236888),(1100,14794766178158820032578),(1101,37783433390982036238041117),(1103,16710795317),(1105,2576153251072722070489298540691476),(1106,16711983319),(1107,108203399286036679835312166),(1108,2535595865248236584062326535585824),(1110,106389641527147773028409361),(1112,287236245327382478658266857508),(1113,3547457),(1118,3318087),(1120,124826276857169123925016614),(1122,80273342496875),(1123,14610298737421724516418),(1125,1026900988382969956),(1126,954843394345042004),(1127,277330608654923736974124138512),(1128,314474553190431071833931874359),(1130,3481969),(1131,136904768676053),(1133,2576175541550174941234547688718396),(1135,116560447045657),(1137,1711436586065690677),(1139,3514711),(1141,1134987379439861884),(1145,7859209291242790887558),(1146,1143994578694602878),(1150,3514721),(1151,8855464076159572877366),(1154,3416421),(1155,3449189),(1156,3481957),(1157,703177750449056501326776868884),(1158,38388006967746293205008422),(1160,3449191),(1163,1148557008301383839),(1164,1144014922813980820),(1167,9408965508355497320607),(1170,2393604140929220610521119093817382),(1172,136904701681880),(1174,124826092412252981700476978),(1175,963850593599782998),(1176,819735405523927094),(1177,1035908187637710950),(1178,80273342496792),(1181,104465887043719),(1182,1008886589873487968),(1186,810728206269186100),(1187,657604719426961424),(1189,34156139369260889183813649),(1190,103366404595866019574505497),(1196,32040223973969267557703684),(1204,636377351706831180215142916232),(1205,139104932995301),(1208,824232407476969496),(1221,12986944727638820446239),(1227,9335065928322052685958),(1240,13208413748962578186278),(1241,8412530547011919970441),(1252,292183169117072673797705351199),(1259,990910679573217413),(1262,711649014467035166),(1268,15033172021),(1273,17114800353),(1275,1031445275242807444),(1280,8892362091552226476165),(1281,14020088513050473963580),(1282,1044949475913695303),(1283,140204444623017),(1285,38552257109160265760026323714493317205),(1287,14093884498193632993367),(1289,9372081033455855272160),(1291,841837009926003066741935742996),(1293,1085494517078286505),(1296,1116978477548609557),(1297,8560081978854747472005),(1299,106389641527145573804253216),(1301,126456051982423),(1303,1148522920622301349),(1307,17181909233),(1311,106389051208817216625811481),(1312,1491011),(1313,12544348973408136634435),(1315,8523413694878892556457),(1342,111225344855152483704897583),(1352,1148555905836744852),(1354,1031423831812767891),(1356,9408663734191759048854),(1357,13577312605488510992431),(1358,8892344072204706979976),(1359,125358553636981),(1363,1116972980930379896),(1373,111225787599528249327722544),(1409,7748727257969816292311925057536079),(1411,14020088513050675290157),(1413,11275280409),(1415,55314997876959025681563678),(1422,103366958043227526810714191),(1423,1008923978503233625),(1425,99517413433477),(1426,104465887043734),(1427,846776247090651269),(1428,14093884491596093440031),(1429,103367511432038939215175702),(1430,314470925933343354736590716945),(1431,15385147562958430838861),(1435,62870636653085369849487502),(1436,3383639),(1437,3416445),(1438,2535603292888472296343975930331168),(1439,2535603292888878138225496202870816),(1440,309521885785522518650746675232),(1441,9445818464106941382829),(1443,14093884498193834369086),(1446,3383679),(1447,3137917),(1448,314474553190408551085338230815),(1449,56826191963905616159858828),(1450,105015844151461),(1451,972894631594729605),(1453,2535603292889062664220725840937040),(1454,108203214782563847118823494),(1455,977380083239649332),(1456,119305065365528),(1457,119305065463832),(1458,38388007003775639510253630),(1459,38388006855147505152417817),(1460,1144000075715485717),(1461,2393611563733162676467502080507924),(1462,309519165702405850142901403680),(1465,1474728),(1466,38388006967746293205024816),(1467,163425616602537183589726994436),(1468,981897982156128310),(1469,17114800369),(1470,1148518521434792086),(1471,140204444623064),(1472,1148518522240098454),(1473,3416405),(1474,38387674854286575228133396),(1476,8338387735761333321752),(1477,6567716499457562624024),(1478,11806425148020893155345),(1479,8560329705973257527465),(1480,1040450275608510614),(1481,14130642861308592652320),(1482,3449173),(1485,1013428677710069965),(1486,1711436585126035509),(1487,14020088513050473963612),(1489,1720444885033271351),(1490,1148541614467235975),(1491,314470925933343354736590848032),(1493,102763159193687218027266068),(1494,16711983320),(1495,140754200436949),(1496,32040297760945562395926534),(1497,972894631258988692),(1499,139100368904339),(1501,16711876777),(1502,262470492037476332793191841836),(1503,17046683689),(1504,1490985),(1505,117110606307475),(1506,631407152995754114171500994708),(1509,103366375415956),(1511,17181909223),(1512,1491112),(1514,29319661241973535297241117),(1515,1080989263015518232),(1517,8781695141206178586793),(1519,1031424932129906845),(1520,855784546259771542),(1521,1148522920622260386),(1523,3514709),(1525,1134960438653132824),(1527,3449209),(1529,3383655),(1531,77380661294713593589498018),(1532,63777589254200074196631684),(1533,824258248953725061),(1535,127005405552775),(1537,140204444623079),(1538,77380144857964063808397509),(1540,77380144848956864553394345),(1543,9371648620262064889941),(1544,38388007003775639376035900),(1545,14020088508101866258492),(1547,14093884498194169970750),(1552,1044961022799683748),(1553,16712007893),(1554,9371909852130196578344),(1555,10603995169),(1556,3449175),(1557,3137879),(1560,14020592917858611003484),(1562,76171182140357687318487176),(1563,1139514621721690274),(1564,12654903335411828588576),(1565,1126024165952250003),(1567,12214149144),(1568,1139511323186667653),(1571,633901471333153050184327495884),(1572,2535603292888472287334577115463712),(1574,63145550647122476797166260155119534116),(1575,100617461989524),(1580,9372026980360896454806),(1583,14130642861308592717904),(1585,1148555905367113890),(1587,136904567357609),(1588,17181909161),(1589,3121493),(1590,38552257109160264874569080884609851412),(1591,7708157486397560741648699153154068),(1592,8892402627796626964589),(1594,1148518522441531542),(1595,12544457057050414456900),(1596,103366375415972),(1598,103367696007569365969592390),(1601,1031423832416821381),(1602,12544222866020157857817),(1604,309521886043754414385807376404),(1605,37783322674486047780020244),(1606,124523971592764575579807764),(1608,1126024166086426771),(1610,851279847053607069),(1611,14020088509750529646652),(1615,1157562001888608368),(1617,138550679928857),(1618,9298199437583477342233),(1619,1720444885033213983),(1621,103366375415941),(1622,99517749108884),(1624,8560081976655388778629),(1625,19275672138467955724088101795205906440),(1628,117659958689817),(1632,9298019300196190748820),(1636,5152348602384162128301071193669767),(1637,15033172009),(1638,15033761888),(1640,108203214782563847118676038),(1642,819740899793092629),(1643,140204444491991),(1645,102763306749625409193877524),(1646,2150128559605231334346751075393563),(1649,136905372786913),(1651,139650795937950),(1653,117658348609669),(1654,3121509),(1655,13245334269153927553118),(1657,972895730301067411),(1658,9150553435095270719608),(1660,16711983329),(1662,2576175539735679267542296971943956),(1663,314474552157359355011298205716),(1664,38388006850642804537008153),(1666,109413689344135),(1668,14093884496544566927422),(1669,314470321470415540720478142508),(1673,16711999713),(1674,2048751176628746425861783922286597),(1678,136905372786904),(1680,703177750965524787600768081940),(1683,1153058409979633880),(1684,1153060607123431581),(1685,1040435979809603759),(1687,38388006850629059836379167),(1691,107601666485341776270606372),(1692,103366240837765),(1695,8855473099851636269140),(1697,12581242475301330321500),(1699,124807187701924),(1700,124806717800596),(1701,77380661380307278431125679),(1702,1040432131183132807),(1704,76775202085084813036077206),(1705,9445881516150522241214),(1706,38388006981251043833643039),(1707,9445818463007429894320),(1708,1474681),(1709,1135011021691650204),(1710,1031423832416747653),(1711,131403921899695),(1713,100617462079638),(1714,76473819180408546650243222),(1715,108203214782563847118823462),(1716,9408852906269715611798),(1717,314470925933343354736590790688),(1719,314471832406347149468475039769),(1721,1031443076219551892),(1722,4686035992510107738141),(1723,136351656640553),(1725,9445881514501254660255),(1726,100617260679231),(1727,9408663735841026490518),(1731,38388006855147505152417814),(1732,1080961229026295973),(1734,14020097521899197399100),(1736,6494006103054195196039),(1737,8301958157414907936913),(1739,116558702747783),(1740,1148544910854865071),(1741,70126110225840185393381574),(1742,13208440776058035019846),(1743,1135007172124975158),(1744,77380661380303427791585442),(1745,1135033560404377661),(1747,14093884498192089202719),(1749,16712007895),(1750,9408924972107942928520),(1751,9408924972110828724393),(1753,103366241173637),(1759,123314603042287727034376258),(1760,64079746868077093224218708),(1762,968373436358566035),(1763,2576175540340474259280834415018016),(1765,106390158035981287140098077),(1767,21103847432788343848839105142306635796),(1770,1026918033095172228),(1772,8117540287063797440669),(1773,1376377),(1775,8117540287063797440645),(1778,1116968032187777040),(1782,14020097521898996146236),(1784,9150242661430939549736),(1785,1711436585662906427),(1786,14020088509750529450013),(1788,1040432131384615062),(1789,13134604256868827963428),(1792,815233455163146264),(1793,140204444549345),(1796,107598678076773038438522948),(1798,1720444884563615838),(1802,1071984270166999255),(1803,8892375587506359509128),(1804,108312969494662),(1807,59243416400319521383055493),(1809,9408924972108949561510),(1810,12752183459),(1817,14020376746176210174044),(1818,15385156583353704218684),(1819,972895731106373767),(1820,1139540462862303419),(1821,9150553435095270621214),(1822,139104932995241),(1829,1126026365982359730),(1832,2576175539736011340464119670374431),(1833,999917878962176135),(1836,9408961006405741690977),(1837,122408425186410819356295234),(1838,119688342092277903713206338),(1841,1080994217999245484),(1842,1148536114761842847),(1844,631425893781140035533712720034),(1845,106390084249006641368006681),(1846,21104030021517404974869058380454166548),(1849,138000857333908),(1850,9297978721614351212598),(1851,959366236432547868),(1852,66498779337645340180627590),(1853,9445881521098123042975),(1854,8560262142083711697029),(1857,15436906723),(1858,1044953874766020741),(1859,8560329705973257412743),(1862,2352999702804366491168061698342932),(1863,1121528813937500375),(1866,999917878961954951),(1868,1148536114761867423),(1869,102763306749625409193877529),(1870,1040432131183337631),(1871,7859128224801036189853),(1873,1491065),(1875,108203214755541699263078479),(1879,1144052860663316671),(1880,1157563659545428159),(1881,981902380739747991),(1882,2454463750953809599533818548191264),(1883,9335137996365948010660),(1885,314474553079800153585719427120),(1887,140204444491992),(1888,15975452357973718073375),(1891,100617462005910),(1893,140754200338601),(1895,16711852201),(1896,2535588436701712375976671587041316),(1897,14093884491596093440062),(1898,14093884491596093464607),(1901,170160791926406762045179126039182974386198),(1904,136354877857879),(1906,990912328840544404),(1907,106389641527148872540037137),(1908,8560329700475564785799),(1909,140754200436967),(1915,140754200436965),(1916,140204444623077),(1919,52896666541324006669254792),(1920,14093884498192559169598),(1922,1135039063399170237),(1923,136904701575337),(1924,17181909207),(1927,314470019017617729175188652064),(1928,1144046262788169905),(1930,999919528296767638),(1931,8892375602351109079176),(1932,8560329682331811217544),(1934,140204444623080),(1935,1040432131183288470),(1936,139104932995303),(1937,9408663734191356371094),(1938,1031424932129874068),(1940,1044928033423917191),(1942,1040424433796546693),(1943,1035953272983052388),(1946,1144046262788145329),(1949,9445872508950931742893),(1951,314474552895283167754157989920),(1953,1040457421293019305),(1954,2576175540340953888138649525747744),(1955,2576175540340953888138649257287712),(1960,119860593524760),(1961,959366236768223379),(1964,981897982155915292),(1965,792726454291046533),(1972,13023824702788266934294),(1974,215421516141055859897210675204),(1978,1013429776952729733),(1979,1022438075987951764),(1983,999917878961954963),(1985,761188610569453592),(1987,1044931881915957381),(1989,103367511432038389324652566),(1990,933445177517486532621052477519),(1993,77078245444448234050519202),(1994,106390084249006641569767455),(1995,8117526774614708363397),(1996,103367843446410118131081241),(1997,9224389969681868800149),(1999,13577312604388730724423),(2001,1843368),(2006,1139543212245418148),(2007,1085497268072390852),(2010,14020088509751603454037),(2012,8892344070555439538312),(2015,981897982156111924),(2016,855784545655709831),(2018,1040435979809603753),(2020,1031427681043259561),(2021,1135026966690889852),(2023,8892362075606959333524),(2025,1085493419445690537),(2026,12148039828),(2027,1085493417432424617),(2038,9335137994714465509540),(2041,855784545857036423),(2043,860288145685758111),(2046,15033376864),(2047,80273342496889),(2053,88558428450222707931988034),(2062,8264965591174996852832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5860b085d90351 0x376a0bac37d130d 0x26a20d4c0e30d02 0x6ec4d742139bb6) (w 0xafe09d8d4c8467 0xbbc6568a991231 0x41408584d68603 0x19f40d482b48633)) (q (w 0x266a071c0e30d02 0x18b20d4c9990046 0x8c568435387de 0x15cc2a74387957e) (w 0xbd45aa43ef8986 0x60e084818287e3 0x10363b387c30fc9 0xdca173c2e70e61))) (q (q (w 0x205c69343738ef2 0x14663cc858489db 0x2e6a2a7c1110d89 0x134419a45858a86) (w 0x186e3be8fb4866b 0xfca1c9c8110725 0x148c3ad43f38cea 0x18f61dc87ea8c43)) (q (w 0x1f62201c4390805 0x3f5418046438a4a 0xbae3c882ea8603 0x51a12ec25d058d) (w 0x1e4409541478a4a 0x8d633a82348257 0xb32163c791094d 0x1df43ab425d84ba)))) (q (q (q (w 0xd467068350859b 0x31c05f82b3014d 0x380403a8066817f 0x35d46c38f250232) (w 0x35644d6825b1312 0x199c29384c117b6 0x12341a58fa30006 0x178424784890bc6)) (q (w 0x26ac199834b1326 0x2f5a033c34b0046 0x34141f2840f1b5a 0x31e333845d0862) (w 0xf945eb86fd04b5 0x35c65642b3882a 0x109c207835506d6 0x1d403c843b0566))) (q (q (w 0x175c7a884ab018e 0xd2c4c68fa30cce 0x31e7518d5905de 0xfdc7008075085d) (w 0x96c28484b51e4a 0x25746fc8c2903ce 0x35d46c38ca70232 0x1e2c27f80c7135a)) (q (w 0xc33385270982 0x356403385b11f46 0xd2c01189ab1d46 0x325403a827e818f) (w 0x3c947e482b39c02 0x4646fc81e704b6 0x13046ba8d87130e 0x263400186670a4e))))) (q (q (q (q (w 0x79a1aac0231356 0x105607182090ace 0x96c3af82dd06d5 0x175c7a8841517ae) (w 0x31c3018355135a 0x26347d180030cce 0x3a8c6ac80670696 0x37e40d28374818f)) (q (w 0x17647a8841504b6 0x3e8c00180c71312 0x3a8c6ac80670696 0x2fdc3668c0880cf) (w 0x261a063cfa31036 0x31c4d68cfd0566 0x39c0f38369096a 0x199c79280e31f92))) (q (q (w 0xbbc1a5898d1f46 0x1212063cea31ab2 0x262409781351f06 0x37e41ba89ad06aa) (w 0x31c5eb825b01de 0x19c6ac8ea31356 0xdcc011834b131a 0x199c29384c10f36)) (q (w 0x135a033cfa30006 0x3682063c2f7107a 0x3545f140ef97c6 0x2ddc3538436834b) (w 0x47c08d81210d56 0xd566028c468567 0x135a1b9ca1b090d 0x16045a844158026)))) (q (q (q (w 0x9961328d5a88bb 0x1f52244c0231569 0x3db2246c1d10242 0x2e0c26e802d065a) (w 0x92474687d511f2 0x9262bd85250982 0x9a413787071f25 0x129e3d88b9e891f)) (q (w 0x2ada2ebc68f1d1d 0x9da2ecc023004e 0xbd40648be11fa6 0x1a6c74745e3864a) (w 0x50c2428fc48c07 0x2932007c00f19d6 0x8ba322c14510fa 0x288a117c4cd0b1e))) (q (q (w 0xdac58d464780f2 0x3e2c058879115fa 0x19c58b40b1945a 0xd2c58b466b8c8a) (w 0x95a353c9ab0cf7 0xd1c4d546a98416 0xf961f284ae8d8b 0x2932257c74d0339)) (q (w 0x1bd43fc46c58d8a 0x17a440546eb902e 0xdc47545e98f82 0x2e047f980c905ee) (w 0x46408e89ef0762 0x199c65282548def 0x2c243628869013a 0xc6410084788dfb)))))) (q (q (q (q (q (w 0x3c62380c487048a 0x171c5418375145e 0x2744d586670dfa 0x15c404688271612) (w 0x19ac35388690d8a 0xdd43ff8bda8dfb 0x199c37e841b1946 0x26ac04688271e0e)) (q (w 0x21a42b88b09013a 0x1bf633586a70d8a 0x21d424784391869 0x27bc3ea80bb0b62) (w 0x8e40de86f70192 0x273c06c8d970afa 0xee414683971356 0x1d9c6a48d47192a))) (q (q (w 0x1304516882712d2 0x13643358ae30a4a 0x95c12982af0f2a 0x2bf43348af10412) (w 0x1a9c2b88b130dfa 0x1b14434809d0cce 0x1e9c35342399612 0x1b14434809d0cce)) (q (w 0x35fc54146f79612 0x18d418582970662 0x26ac21082f301ae 0x1d43d5817f03f6) (w 0x1bdc413823900f2 0x2bf43348af10412 0x199c5168b130dfa 0x15c43358b09013a)))) (q (q (q (w 0x5fe35386c510d2 0x1ee40fdc25d0789 0xe8c17588b30932 0x23a42b685790f2e) (w 0xda405887d513de 0x2f2c65681190176 0x14942608aa91232 0x2c6c2dd87910e1a)) (q (w 0x744177817f140e 0x260c03c8ae31356 0x2a0c335857100f6 0x2c2404e86670b8e) (w 0x8e636286a710d2 0x15f45c28399095d 0x41406b89cf164a 0x1d4475823901ce))) (q (q (w 0x2a0c4d581d100f2 0x16ec3c885250b8e 0x15c40bf8a071636 0x2b8c35388690d8a) (w 0x12bc45142398cd6 0xbae2dd87910a4a 0xbac2be84db139d 0x2c9419383990452)) (q (w 0x281c58d866b15c6 0x15c417786c502fe 0xbae07386a710d2 0xd7c01e81e10319) (w 0xed421580cf192a 0x24ec114827f19ce 0x23ac05d84d5092a 0x273c47b810b0bfe))))) (q (q (q (q (w 0x3e2c2b5857d1672 0xbac08c80d70faa 0x1e4429284c1145a 0x5fc5038b1b0b76) (w 0x7442b882ef0472 0x274333866b15c6 0x1b1435388691612 0xf1423b825c807b)) (q (w 0x1e5c1d1845f074a 0x15b42bc88b312c2 0x1f5447488e713de 0x4641b480b10176) (w 0x24645e58cad17f6 0x130455481d1007a 0x16ec3c8870d0a4a 0x2b8c0bf8a071636))) (q (q (w 0x199c2b882ef0cd6 0x1a9c4348b09013a 0x2a0a01ec9ab0d8a 0x27da01ec03d0b8e) (w 0x11b42fd40b18b2e 0xda40fa8ed08177 0x33e35a830d061e 0xf7a0bfc7af1cf5)) (q (w 0x7443d6418d911a 0x1ed4159850c8473 0x97659c875d0f66 0x17a416e86d31f7d) (w 0x27e440b880d1b42 0x21f451942b38d42 0x357c03e42eb828a 0xf7e6358652874b)))) (q (q (q (w 0x10c61f680790861 0x4c0ec80791cf9 0x7042e1819c88bf 0x33474644778746) (w 0x342c43584c307de 0x23e41b7837b0dda 0x2cf444d819d1e8e 0x1e3c3be87b10bf6)) (q (w 0x1fd45dd8a32819b 0x16f47b4898a87df 0x136e3bd87628933 0x16ec1dd863b1e8d) (w 0x2cbc52e456d8f2a 0x281c4a2825d006e 0x37cc44482f7125a 0x2c5878ff30192))) (q (q (w 0x294408c84911676 0x23e447b80f501d6 0x39ac321848d0faa 0x15ec3be87c914a6) (w 0x20ec4ec86a10982 0x7442b68a6b0f2a 0x18e41fc83fb0a46 0x26441a38a33013a)) (q (w 0x2d7c1758a5b0ae2 0xfbc2a08a590f36 0x17c4357400b94c2 0x2e0c46a84e10e46) (w 0x145447c88fb06f6 0x1df424d86bb144e 0x2ef207ac1d10af6 0x194c1bd83b7055a))))))) (q (q (q (q (q (q (w 0x22b438b871d0136 0x2f9c47c89530472 0x20d442988dd1706 0x15ec3be80f5086e) (w 0x20d204dc5b30982 0x31244a7849b172a 0x26c3da836f1be6 0x7442bd877d0cd2)) (q (w 0xaca04dc7951076 0x26c53280f58ac6 0x18fc31d800b0b62 0x276452983fb07f2) (w 0x15b453587951076 0x29841a38a33013a 0x150452c899103a2 0x296c1f7852316be))) (q (q (w 0x2e2b8879b05d6 0x29ac41d80f513b1 0xd1c519809d0ada 0x2c2b285b114c2) (w 0x148c4c881d10982 0x15ec2a08a590f2a 0x15c41f7879b16be 0x20d204dc2eb14b6)) (q (w 0x2ce45c188f7144e 0x251207ac5b911c2 0x3247f982f7006e 0x294408c8491161e) (w 0x297407a894d0a1e 0x159404d8a650cd2 0x27642b68a6b0016 0x148c3e487951076)))) (q (q (q (w 0x744260857b0efa 0xd1c519809d0d42 0xbac52d85711322 0x150452c879b16be) (w 0x2942005ca6107de 0x27e408c81210542 0x26441a38a3314b2 0x2c52f83ef0a82)) (q (w 0x26e1018f2c806f 0xdac7f9812f128a 0x27e41d8822b0542 0x297c1a38a330d42) (w 0x130432d8a6b0016 0x12644ec899103a2 0x2d7c2bd8523006e 0x15c41f7854114b2))) (q (q (w 0x19643cd82eb14b6 0x16ec3c88f46806f 0x1e9c19187ff14d6 0x2e3c5ed876f0dc2) (w 0xdc1fb86590456 0x28cc350800b14be 0x29644c8834703a2 0xfbc291854116be)) (q (w 0x1e6c2b882eb14b6 0x2c1c424400b9062 0x27614b862e806f 0x1072005c00b1321) (w 0x8141278117051e 0x8ac7a1868106d6 0x3d62c08a3e8193 0x15fc2fc844f0f99))))) (q (q (q (q (w 0x48603c86a8822f 0x1ef2101c4410fe5 0x118c04a4205888e 0x97629184f6812b) (w 0xa0619a82810031 0xab66a384f30625 0x1222159c57d1581 0xd7413b42eb804e)) (q (w 0xc8c0648090866b 0xd5c32740918456 0xd5e548800a8193 0x2b021c8cb030721) (w 0x80a1f7cad3007a 0x15ec27042038bce 0x118e3d888da888f 0x1632244c5bb0c85))) (q (q (w 0xdfc1b882a900a6 0x1f5407880ff033a 0x196c3d887631e8e 0x1e142dd84890f22) (w 0x672154c57b0982 0xdc62dd87d50eba 0x109a1bfc5e71e29 0x4cc26b4405880a)) (q (w 0x1774077448d8276 0x10042ed84928923 0x1e2c3c48ac88803 0x182c2ae860c8927) (w 0x26fc03389bc89e7 0x16402b83288ac7 0x19941e984268adb 0x109a2b8c13b0266)))) (q (q (q (w 0x1ef400c801d07a2 0x14f431485710baa 0x33cc2ea87bc8af3 0x1be22c6c53d0266) (w 0xc741ea45c78d0a 0x26f22edc4f70e2a 0x2b222f3c57b0b02 0xbac56345d98bb2)) (q (w 0x151c2a086c685d7 0x2a2fcc9290be3 0x18540af860b90fe 0x17e65e889290bf2) (w 0x291a306c0e316e5 0x184c76586158e66 0x18342fc463998ce 0x18ee3228ae28c1b))) (q (q (w 0x31a31fc0231589 0x18e439880910202 0x19f42fc860d0bfa 0x1bcc36d40c78c26) (w 0x291c245841b1e6a 0x1a2c3988b8f0cbe 0x4bc1eb41018456 0x26c1458ce708f2)) (q (w 0x26e3b78fc50456 0xb9467583f50bed 0x10e4398809b1fee 0x357c7e287ff0e12) (w 0x22c10b409b8ede 0x35c673808b8e62 0x93c5ff83d7025e 0x357c3ff809b1f0e)))))) (q (q (q (q (q (w 0x1e9c6898c230456 0x1dbc7e2884b0152 0x26e34587ab0202 0xa2c158836b0115) (w 0x120436d825501ae 0x2f6c205841b001e 0x4043b78fc50136 0x1e9c689884b0152)) (q (w 0x8ac34587310f56 0xa34148824e801f 0x3e063800e8117 0x29c42d88f691cd5) (w 0x1dcc32a8c23101e 0x35c656840d0df6 0x50c0e882f301c2 0x145c53981411326))) (q (q (w 0x1a2c1fb852300c6 0x2a661c850a8137 0x9dc1728363016d 0x16c440782470caa) (w 0xa2c20686fb0152 0x15ec20d825504a6 0xfdc291873114e2 0x29d44c981d114e6)) (q (w 0x26c345814b1d9e 0x3c3988a751506 0x3b3c538409b9096 0x26c4ed84990af6) (w 0xfdc4258a730a46 0x209c0078a751506 0x13ba04dc68b0f4e 0x6f44ed40a9844e)))) (q (q (q (w 0x13042bd87011916 0x121c53880e71326 0x29d429187311d3e 0x1dbc74340b794e6) (w 0x121c05b8b27043a 0x2a4398816f192a 0x264c0798a168203 0x253c6118b9514e2)) (q (w 0x367c4dc85810ca6 0x1ad429184ff0202 0x2a0c0638a770ef6 0x3c3458a7f14ea) (w 0x4044258a728203 0x26c4138101801e 0x3c305868b0f4e 0x5061b28b3e8137))) (q (q (w 0x33543298c6b142d 0x16c412380b71b3e 0x81c1e982f30282 0x52c205841b04a6) (w 0x744005810107ee 0x15ec19e84c109d6 0x15045388a731326 0x148c34587310a8e)) (q (w 0x31c53b877b0d6a 0x26c53f8a751506 0x17c43458a13001e 0x17cc2e6409b801e) (w 0x3e783800f0136 0x26e3d985b3167d 0x2de4c9800f0361 0x29ca080c00f1f45))))) (q (q (q (q (w 0xdec2734143908a 0x85e64a830c8297 0x3c4d383471491 0xa2e0078158843b) (w 0x283c59580530335 0x14942dd87911086 0xa461a3899a8337 0xd1c0d48827179d)) (q (w 0x1c421b1c03b098e 0x39c16643658efa 0xbbc63c830d03ea 0x1b8416284c8881b) (w 0x3e7c2d885b3101e 0x1d546fd850f1656 0x9dc08c861f069e 0xc040578a9103ea))) (q (q (w 0x39c1ed8c4f195a 0x23545218a1709ba 0x254459c8b95120e 0x32543298949129e) (w 0x19dc35a840d06d2 0x1df429284c105de 0xd1c4cf40af8af6 0xbbc6cc80af058b)) (q (w 0x1b5a057c03d0e62 0x1cc473480af098e 0xec1b182910076 0x31c422828b0016) (w 0x87408080b7001e 0x241459d8c4c815f 0x333205bc6b50ef6 0x3e0578101001e)))) (q (q (q (w 0x197a057c16d030d 0x1352080c22b0c2a 0xee45ed8bcb01ae 0x37e41ba82ef0e66) (w 0x2574614850a82db 0xdcc65385cf07ee 0x35c0998cc1158a 0x5b412a805707ae)) (q (w 0x407408c89e30202 0x8ac1ba88931bf2 0x1c3425282ef1422 0x2b943d585231e42) (w 0x333434187a71806 0x3c53a89e90016 0x168c2c98012843b 0x1df43bd8ab48517))) (q (q (w 0x874671800e86c7 0x128c2568b78843b 0x3c3418c22881b 0x254c5818036890f) (w 0x234c5f38b39169a 0x15ec260852509ba 0x1e442dd87b10ef6 0x109c1ec8787006f)) (q (w 0x10340638a770c6e 0x1c340a18e59150a 0x122e0078683043a 0x122c1fb83bb0f0d) (w 0x50c72c8a850d06 0xeaa245c00f043a 0xf747a3811b023e 0xeec01b81d10faa)))))))) (q (q (q (q (q (q (q (w 0x29c44c9857b0982 0x1e442dd85230a8e 0x2ce45a683908237 0x366c24a824311ee) (w 0x149401b83f707b6 0x29c42bd84c10776 0x1e442dd8a7714f6 0x153421e8c23006f)) (q (w 0x3964542811b0916 0x31c53b86830c6e 0x50c10e800f0e1a 0x13b420185ec823f) (w 0x8742f9800f018e 0xac412285528487 0x1d1c5a18c4719aa 0x1bd437586430016))) (q (q (w 0x2a140e8833d102e 0x1034121811b1326 0x27f42f986830c6e 0x1c343e480c714ee) (w 0x50c27f821d001e 0x121c538811f0b62 0x46c78e8a84823f 0x31c53b86830c6e)) (q (w 0x50c10e800f0e1a 0x13b401b8a848237 0x47c2a6843d0236 0x31c31b8143090e) (w 0x87400786830e1a 0xde007868301da 0x402076ceeb001d 0x224c3d582bf07ae)))) (q (q (q (w 0x3b4007868305de 0x40601b822b106e 0x1d443be87d51561 0x16040e5889b0e96) (w 0x24bc4498a3c8237 0x266c0978135068e 0x46408d85bb08da 0xfbc3d88817043a)) (q (w 0x3b440e8037098e 0xa44612411b801e 0x1d2c0ce411f8b76 0x2c941cc811f1136) (w 0x160408d83950542 0x1ec440b821d0396 0x207401b84c707de 0x370208dc00f01da))) (q (q (w 0x39b40a1c9bd0216 0xe640738e0103a2 0x2c941808d4d023e 0x205c10e83950542) (w 0x1eac291811b05de 0x21141f783630d06 0x131c00780ed103a 0x26fa08fc0c7006e)) (q (w 0x35c233892f0216 0x90e2bd811901ce 0x11b46138e6b1335 0x25241188e9d0256) (w 0x26fa118c95311fa 0x8c464a80d90ec6 0xc3422a83691b1a 0x8c62bd82ef05f6))))) (q (q (q (q (w 0x17bc2368c2702b9 0x8c40738243026a 0x85a0aec2ef0af6 0xbbc49d8d2b0286) (w 0x53210bc9bd1412 0x2164000804d0206 0x142c23988991762 0x25744308c29053a)) (q (w 0xc84780812b077e 0x2d040d182170732 0x2ad42dd879103a2 0x2ac44cc8ab9150e) (w 0xd8c08f811902ba 0x148c1f787b10236 0xbec42287ab098e 0x87434180c70c6e))) (q (q (w 0x3b440b881d006e 0x14c4194001801e 0xeec29284e10a1a 0x15ec02787910982) (w 0x2ce45ca899b0b76 0xcf43e88949129e 0xd8c1bb86d10af6 0x562026c3ef0f62)) (q (w 0x134000800b1096 0x3b440e821d018e 0x308c000800b001e 0x2e42000c00f0d06) (w 0x404527404d8ae2 0x419e83470016 0x13e00780ed102e 0x2efa029cd1d001d)))) (q (q (q (w 0x3c07688170002 0x42d28052818f 0x40600780ed102e 0x1b5420d837316d1) (w 0x11b45ff82550c86 0xbbc44985ad02da 0x13c0058ad510ba 0x293c1158101067a)) (q (w 0x14c4d681d1018e 0x205c00082e7193e 0x1a0c10e803701da 0x1ac4000c00f0e1a) (w 0x13042928446801f 0xde011803d0efa 0x13e17981090621 0x1dec4828b3b0905))) (q (q (w 0x205c4d340538d6a 0xb40cd408d811a 0x2d345ca851909ba 0xb64a4894f1672) (w 0xb2063c4c71331 0xd94260857b0efa 0x3c1a016c5bb0a4a 0x922076c79b16c6)) (q (w 0x29042dd88d10786 0x15ec3be8799062a 0x74c31289648203 0xfdc20d814104aa) (w 0x91c05486b50b62 0x1c044cf826f044e 0x1a2c78387a702be 0x4a44c4877d131a)))))) (q (q (q (q (q (w 0x23438684c10af6 0x4940b78101001e 0x6a44d580010be6 0x266c07680c709b2) (w 0x143a054c0010636 0x1ec18b83d9140a 0x2e544b28b6d09ba 0x125424e871d1672)) (q (w 0x194c28a8949129e 0x1e9c0af899f0d6a 0x234196800b1e0e 0x3641be88d1001e) (w 0x1df42bd80a9130e 0x49400287990982 0x268c0d4899b1356 0x1a2c00080ed0be6))) (q (q (w 0x3e42580c709b2 0x129a046c63f1565 0x1a22016c57b005a 0xc3400540a9899a) (w 0x3b63d88476818f 0x3e000800f0341 0x3a12081c0590cc5 0x3cc644411b8312)) (q (w 0xdf4680411f8b0e 0x50600985a68257 0x60008331001d 0x377c088831d04b1) (w 0x5661be89be801f 0x57600e80190829 0x2ac20a0c0190281 0x17ea0afc5470a82)))) (q (q (q (w 0x12ac0ae416d8fee 0x66e5a78dec8313 0x113435241a18d5a 0x1bb20d1c7210e4e) (w 0x2ac39088bd04f6 0x241c46a83fd168e 0x253c4a88ea7169a 0x1e3c2538b5b1292)) (q (w 0x1ad437182710c22 0x1e0a0d4c7b10cd2 0x146a10bc6110cd2 0x62a098c4d30262) (w 0x126c40a418b87f6 0x19a45cf8b5b1292 0x18443c786e30d6a 0x1c7c3f7421d8f62))) (q (q (w 0x111410e857f0bea 0x19a4308878f0d5a 0x87637186b50f62 0x1304292857b09b9) (w 0x8461478210844f 0x17aa118c35d0a21 0x317c35642438996 0x92633486d8848f)) (q (w 0x1dec10e8b4f094d 0x9ee30c800a843b 0x13e214ecdb30015 0x11c408d42a18ed2) (w 0x43e087800a8237 0x2a067c0cf0015 0x1aec28a42bf964a 0x1e3c07642e78936))))) (q (q (q (q (w 0xbce179800a81db 0xc363d9856f1679 0x2a18bc8171019 0xec42f4431b9956) (w 0x3d641be8fca863b 0x23744aa8c6e86bb 0x35c6b443918efa 0x21cc0be40dd81ba)) (q (w 0x2a1d5c5870722 0x834005438b8716 0x806100800a841b 0x2a185c30b0015) (w 0x2c8c005430f861e 0xc46188800a877f 0x2a189c3130015 0x2c9c00543c396a6))) (q (q (w 0x44e17d81128807 0x2a085c10b0015 0x4240054105820a 0x446088800a8213) (w 0x2a103c2070015 0xc1400542ef85de 0xc1e183800a860b 0x2a178c2f10015)) (q (w 0x8240054385870a 0x83e107800a8413 0x2a184c3090015 0xe34005438f871e) (w 0x103663c800a871b 0x2a20ac7350015 0x3254005441b9882 0x1156627800a889b)))) (q (q (q (w 0x2a233cd390015 0x33040054471995a 0x120e61b800a88ef 0x2a243c9190015) (w 0x358c005448b9afe 0x12966ae800a8933 0x2a255cd470015 0x371400544c79a92)) (q (w 0x13765fd800a8993 0x2a273ca950015 0x2d5c00544eb9366 0x13be74f800a89db) (w 0x2a27cce770015 0x354400545179276 0x153674c800a8a33 0x2a2a9ccc90015))) (q (q (w 0x320c005457197be 0x5ce0b9800a8b47 0x2a2d2c83f0015 0x78c00545a79ea6) (w 0x16b6792800a83c7 0x2a2f6cf3b0015 0x2f2c00545ef9cf2 0x17d6694800a8be3)) (q (w 0x2a2fbc8f30015 0x3e5c0054007800e 0xd0617d83408bf3 0x2a2fecd650015) (w 0x3b1c005460b98ea 0x1856700800a8c1b 0x2a30ccdf90015 0x112c00546259f9e))))))) (q (q (q (q (q (q (w 0x916122800a8897 0x2a0d3c1a70015 0x2f1400546399f92 0x107e20f800a8c7f) (w 0x2a32acbb70015 0x55400546598fc6 0xbee17d8d5882ab 0x2a155c2ab0015)) (q (w 0x114c005437586ea 0x16ae2d5800a88a7 0x2a2a7c54f0015 0x1c5400543938726) (w 0xce619c800a8cb7 0x2a2afc55f0015 0x217c005465f9786 0xdce1b9800a8ccb))) (q (q (w 0x2a180c3010015 0x60c00542bb8576 0xc6618c800a8307 0x2a071c0e30015) (w 0x964005466b9ce6 0xab6156800a84b3 0x2a027c04f0015 0x50c00545bf8b7e)) (q (w 0x176e2ed800a8287 0x2a007c00f0015 0xc7c1ea400b9bb2 0x455b431f899e) (w 0x1b8c1fe4677957e 0x4bc49743fd8c22 0x161c389467d826a 0x6400982e08d03)))) (q (q (q (w 0x1b8c2808b5c85c3 0x21f47d145018342 0x1f0c17887728d07 0x62625081888d13) (w 0x21c45de83db00a5 0x14e35a8b3b0c36 0x135a250c63f06e9 0xc8c20180df00c2)) (q (w 0x1cc431f82ef057e 0x14a42608e9a80c3 0x1a2e26386308c37 0x52a350c753114d) (w 0x15fc173414b86de 0x382467684e485cf 0x1df43e844e58ef6 0x1d7444d457f86fa))) (q (q (w 0x61407c46a78ea2 0x6c32d858d07c6 0x275a07cc4cb0a7a 0x2a9a0c2c4cb0a7a) (w 0x135c30183e39ffe 0x14f42658e37030a 0x132c2c240f981f2 0x135c3018626830b)) (q (w 0x81428e45858306 0x17ac140813d0baa 0x3e4265813d8a7a 0x175400e4205830a) (w 0x61429e80d70f8e 0x4dc0f185848d53 0x4dc4eb8112826f 0x132c29e86a9040a))))) (q (q (q (q (w 0x135c25a84e88227 0x4340838281027a 0x3e4265853d0226 0x132c29e84f7030a) (w 0x41e3d887f081f3 0x166c2c782430039 0x17ac0ae410d81f2 0x3e42cd858f0996)) (q (w 0xf4421984268227 0x643b0801307a6 0x43408984b50486 0x14f407c858f0b36) (w 0x4360eb84b081f3 0x1214240808b08cd 0xdd409781351fee 0xf2045c22b0c32))) (q (q (w 0x158c4e6403d8046 0x2be057818e8227 0x4de34c82090c69 0xbbc1cc87dd11c5) (w 0x359c10c83270652 0x1e3c37187b104e2 0x66c5a3413d8d6a 0x6162bd821c82bb)) (q (w 0xd4a0c7c67f1dd1 0x66e2d782850d92 0xcfc3a286910f55 0x64251840483af) (w 0x78c32c843e83c7 0x35cc054876d0282 0x1a44128810f1766 0x2a61f481d70abe)))) (q (q (q (w 0x109c27a84b50335 0xf4c21d843f07aa 0x75c2af869104a2 0x7aa0a0c0a907d2) (w 0x13b20cdc1e3095a 0x5020f1c6590eda 0x75c0f183e90336 0x1dd475a41418d22)) (q (w 0x2e42e2852b0337 0x8164cd899d1356 0x35dc52541b18362 0x165411780a90362) (w 0x7ac25c84950ad6 0x1dbc26a878d0c26 0x1a440f184431ca6 0x13d42ae855f04a2))) (q (q (w 0x50426683e903ae 0x263c19b89928363 0x124c102421d9616 0x952121cb0b040b) (w 0x1940d881370e76 0x110c0f587ab00b6 0x5042af825103c6 0x16e1f4869103ae)) (q (w 0xc9c6bb834d0409 0x1d402b80590076 0x394c3d5805b085a 0x8bc054876f0c26) (w 0x13d42ae856b0b2a 0x7ac25c8495099a 0x9440f181410886 0xfa434881d70abe)))))) (q (q (q (q (q (w 0x102428f842c80b7 0x102c081818e80cb 0x2ebc03282b50486 0x18b4104872d0e6e) (w 0x125425c805b1842 0x13d42b5855d03d6 0x8bc26685950886 0x157c05481e30282)) (q (w 0x1a441f4825103ae 0x26ac05c819a80b7 0x196249803b069a 0x1714266810f0161) (w 0x1941a08b0b1ea2 0x1962a385390a46 0x2a602d85470681 0x747e583d504f5))) (q (q (w 0x128c25681d90032 0x2e658589868163 0x2e42c08b0b1355 0x2a40588ee5021e) (w 0xfa412880650ad6 0x12b425c849500b6 0x2c2c4cd40658946 0x16c29c8065004e)) (q (w 0x3ebc396865c80cb 0x1a441f480650c26 0x822032c05b082e 0x18d2054c065067e) (w 0x108c34880a905f2 0x3ff402d83e900ca 0xcaa032c05b0a86 0x2a6215805900ae)))) (q (q (q (w 0x18d2058c0630a6d 0xd4205cc6cd041e 0x189410e4103822e 0xbec02d84f107d2) (w 0x5065858212822f 0x151c08b818f8b5a 0x45e17d805b09e2 0x2a20c7c547031d)) (q (w 0xbec0c740a98162 0x5aa058c05b1d46 0x1b247d6862d0612 0xbec08b869107d2) (w 0x8240a041178162 0x5ae02d854705f6 0x209431e86390281 0x30841eb80a917c6))) (q (q (w 0x424088811702d6 0xbec05c82ef0162 0xfa412880651d46 0x16c2a185470d22) (w 0x209431e82ac80cb 0x150c12880a917c6 0x151c1f487c90172 0x1a44610876f00b6)) (q (w 0x2d842a380ac8153 0x2c626c805b00ca 0x13645b080a90159 0x2a602d854700ca) (w 0x16b40038109154d 0x11644c589ec822f 0xd6c4a985a711fa 0x4241b48f770ca6))))) (q (q (q (q (w 0x9ec3e48aa7009e 0x45c0cb404f8eda 0x13645b083311502 0x16c2a380650152) (w 0x16fc02180928153 0x53407384548087 0x24c08c82be8127 0x219c5a68f010732)) (q (w 0x16ec2ff890111ee 0x2d8403581cf0a46 0x24e5f1880880d7 0x13c24f806b1495) (w 0x10c05880931632 0x1cec39687371302 0x125425c84a30846 0x1d9c3b686b30152))) (q (q (w 0x94426c8c210c6a 0x2b442a18ae10a46 0x16c29c854700ca 0x10e1f486910172) (w 0x151c0218209032d 0x136402d806516c2 0x27dc18487e88087 0x1f7c37f8482809f)) (q (w 0x13c40b884a3018e 0x1d9c3b7876d009e 0x2c5c3648fad0c5a 0x1a441f482510086) (w 0x10e02d854700ca 0x19426c833d16c1 0x65a021c04300b6 0x37c2027c9a90d32)))) (q (q (q (w 0x157a02dc9a9068e 0xd4032c05b067a 0x26a41f4804f1842 0x35cc019806480d7) (w 0x26a41f4806b0eda 0x1e41a0854e80cb 0x424273819680d7 0x1094035805b0e8a)) (q (w 0x135202dc9a900ca 0x340618a8105de 0xaea032c251002a 0x13f47bb84cf0832) (w 0x94403285f70bde 0x30d2032c04307d2 0xfa409b845308c2 0x13c21581970086))) (q (q (w 0x19402d89a907d2 0x114c2358c34809f 0x5e45258699026e 0x16c02183e9009e) (w 0x16ec3718f448087 0x10e3a28042809f 0x2ce45f98cd10a11 0x16e2dc86e507f2)) (q (w 0x2ca2032c81b1aa5 0x154423406b9726 0x2c62c3857e8153 0xc42061c1010079) (w 0xdbc029410198ee 0x256c16482cf00a7 0x5ae198899a822f 0xce20b8ccef1b39))))))))) (q (q (q (q (q (q (q (q (w 0x16b41ab84cf1d06 0xc8c1148183126a 0x63e00382ef06ea 0x8a424f8057064d) (w 0x2f8c0c1820105ba 0xbbc4c6818f08ee 0x39c1ec8baa832f 0x33ca09bc5ad026e)) (q (w 0x1b8425e87430846 0x26c46b3800307ee 0x8ac49a89a104b6 0x93c12b82190452) (w 0x3a8c10082dd0c8e 0x66e34f899f067e 0x2ef42d8839f012d 0x26c4370847d1f26))) (q (q (w 0x268408c821902ee 0x6941b58a990646 0x26344ca869f0336 0x3a8c19f82ef1346) (w 0x1afc360864b133e 0x1ecc3598137133e 0x194c3d787530eba 0x2cec5f987d11bea)) (q (w 0x24e449b88771706 0x1de419f8ea31286 0x5da04bc58706fa 0x316430689a10dc6) (w 0x324209bc9ad134e 0x3a0c10089350bfa 0x120c31c840d053a 0xbbc0048f1f131a)))) (q (q (q (w 0x2014288419b8932 0xd842918f7f01b6 0x3a0c12d87730e26 0x36e07384d31356) (w 0x1b3420e842119e5 0xee412b82771fae 0x18e4104869306b2 0x26641be858701b6)) (q (w 0x263418081830c2a 0xbbc19280091e3e 0xcfc0cd89ab0932 0x36e751879b0282) (w 0x6964d68e35121d 0x26741fb85dd0c92 0x148c298851d1efe 0x18541be85870e26))) (q (q (w 0x183410c878901ce 0x134c3ba8ea3067e 0xee41c482768363 0x26720e7c98d06b2) (w 0x148c298869f1e2e 0x18541be85870e26 0xc4c23380e70082 0x73e103825b039e)) (q (w 0x16b434983b91961 0x81c4cc81cf0c72 0x26ac06d8935000e 0x2419284990336) (w 0x1e6c0a08f1f131a 0x36e751833f05de 0x18e42f183b90241 0x2664001866704b6))))) (q (q (q (q (w 0xbbc78f898d000e 0x262c6c68b8a8243 0x2e0c5f388f912a6 0x149c4ce857b142e) (w 0xccc3bc803d00ce 0x73e751833f05de 0x8a412783b90651 0x39c0e789990306)) (q (w 0x16b4104869306d2 0xcfc751898d0c72 0xee434f824e839f 0x60c18482290652) (w 0x96c0018999131a 0x1e6c0a08f1f039e 0x266c751833f05de 0x148c00541d781b6))) (q (q (w 0x173c6aa8b650ad6 0xe6423b8ff71312 0x11c401389ab131a 0xc4cc8ea305de) (w 0x75c18041e3867e 0x13d20ebc33f1d46 0x256c29189051a6e 0x35546538b650ad6)) (q (w 0xe647fb89890b9e 0x261c4d6832906fa 0x43c5fc8a990452 0x197c0fa82010306) (w 0x26ac0eb840d018e 0x18440018999004e 0x73c4cf825b0eee 0x268406d899b0242)))) (q (q (q (w 0x1e6c0a0898d1e3e 0x36e751833f05de 0xe8c22e8fb91339 0x261c0cb8989135a) (w 0x26ac09a806300ae 0x3a8c0138183021e 0x36c19f879b0282 0x98c4c441218eee)) (q (w 0x199c12d857b0116 0x149c00184c1133a 0x1e2c4c6803d00ce 0x43c0ba81208117) (w 0x48601389ab067e 0xbbc0458999018e 0x18e44cf80db0232 0xcfc3cd81411d46))) (q (q (w 0x4cc14e893482eb 0x5040ba84bd0012 0x3a8c19f82ef0f36 0x206c0d2417581b6) (w 0x261c27986490b0e 0x117c1fb81dd0c22 0x86416f89a1089a 0x9843148a9d096a)) (q (w 0x267412982571e32 0x14c43ce869f00f2 0xda44c685230f3e 0x81c09c877702ea) (w 0x4cc1778009126a 0x1e6c0a080db1d46 0x25c4c341a5867e 0x1e8416f844d12ca)))))) (q (q (q (q (q (w 0x1e43c4825704c2 0x26b42638b890d3e 0x26343898c1101ce 0x1ddc1b483330692) (w 0xc3a04bc33f040e 0x2404b85870c2a 0x81c75182ef097a 0x8ac7964097867e)) (q (w 0x69404b41cf84b6 0x504004893502ea 0x4cc19f82ef0f36 0x3a8c25e81391312) (w 0xb647ad409781b6 0x26ac24184dd0446 0x24d410381cf012e 0x22c25e80090266))) (q (q (w 0xbbc3cd8141131a 0x36c08c8ea3067e 0x24d2045c99f02ea 0x88c25e88370012) (w 0xbbc4c68483004e 0x25e751833f000e 0x69600481331269 0x73e177863f0645)) (q (w 0x1e841fb837304b5 0x2fbc61485230a16 0x173c2b5895d0bb6 0x73c4d68d55194e) (w 0x1e2c4cf8777131a 0x176a0ebc2ef061e 0x96c2b58b650a46 0xdd46aa85cf0746)))) (q (q (q (w 0x26340cb8477135a 0x25c4d5877706d2 0x266c090830f02ea 0x2624177899f034a) (w 0x26640038935025e 0x1e6c0a0833f0116 0x75a0eec0db1d46 0x26240ee84ef0446)) (q (w 0x4644c68935025e 0x5d404b89ab06d2 0x1c0d2899b0242 0x50419f82ef01b6) (w 0x22c4cc8ea30f36 0x1a7c13f41d7933e 0x776177898d09de 0x96c2b5825d16c9))) (q (q (w 0x16846aa85cf0746 0x65c23b89ad06ea 0x8a402b898903ba 0x266c09081d7026a) (w 0x1c04b89ab034a 0x267c3bb808b1332 0xcfc177879b0282 0x5d41b480db1d46)) (q (w 0x8a402b82528117 0x19c2a584308243 0x65e4cc879b09fe 0x4e44aa8ec11311) (w 0x71c25e89ab04d6 0x25940cb8fed135a 0x1cec16182df0126 0x95c3b386b30e72))))) (q (q (q (q (w 0xcc7eb86310c6a 0x60c30a86650082 0x1a4c06b8121126a 0xda404585ad0412) (w 0x3a8c4c680db02ea 0x22e19f879b0282 0x26b40ef85dd1f25 0x118437086e3017e)) (q (w 0xb9421a89250872 0x1acc78282970586 0x86411187670c1e 0x18c431a815504ae) (w 0x10401c803302e6 0x82431c8319134e 0x263417780911342 0x9dc307809c8127))) (q (q (w 0x12644d583590362 0x4540d2819b064a 0x82431c83190126 0xc25e89a10f12) (w 0x1e6c0a0809103ce 0x22c4c6833f05de 0x50434c8ea31332 0x112c19140918f36)) (q (w 0xa7401984830446 0xbbc4c6819b091a 0x5ec1418cdc8127 0x6e437286e702fa) (w 0x399414c898902ee 0x6a405583db135a 0x265439289a109ca 0xc3bc89a3131a)))) (q (q (q (w 0x25245f9895510e6 0x161c329894f120e 0x4da04ec6b506fa 0xbbc08a81a501ba) (w 0xcc04e829c8157 0x26745f980ab040e 0x194c29185311292 0x1ad41be85870d02)) (q (w 0xc25e80931356 0xc64048899f17ae 0xbbc3cd81410c2a 0x22c4d38ea3067e) (w 0x2f5a048c0e71332 0x1232049c1e701c6 0xc8a04ec61909ba 0x163441540ab9122))) (q (q (w 0x18fc0b4843d0406 0xd7c09e89ad0ab2 0xc9426985a51356 0x13740d289350336) (w 0x16b44cf809d1342 0xc25e80090122 0x1e6c0a0898d1332 0x24c4d382ef0666)) (q (w 0x246751833f0116 0x27617781a50601 0x13dc5f182290b41 0x14042b589ad0bb6) (w 0x243c238898d019e 0x267c18781f5016e 0xbbc06383690b5a 0x2f8c4d640bf8a46))))))) (q (q (q (q (q (q (w 0x26841ba831f03c6 0x266c3c587a1017e 0x26ac05b8939013a 0xda404b81f50eee) (w 0x31c1878471133e 0x269c177898d0b5a 0x244003808b0126 0x1e6c0a08ea3067e)) (q (w 0x37b45a78ca6812f 0x804055840c813b 0x2744d68be3016f 0x4d402b899f1312) (w 0x26341ba861901c6 0xbbc004899b0452 0x2f8c02b80b6817f 0xbbc4c6818f064e))) (q (q (w 0x14043d040b78452 0x1dd43c5823504e2 0x1a6479440db86fa 0x26b406d899f0412) (w 0xdf405f89a1016e 0x261c4cd80271356 0x60c08782290012 0x269c0498091012e)) (q (w 0x50419f82ef0116 0x268c4ca879b1d46 0x2467d1899c8013 0x2fcc5a686a11a11) (w 0x2d845d640938dc6 0x14f40ed40978f36 0x2fe31c803a816f 0x26a206dc7b30f45)))) (q (q (q (w 0x39d453841158012 0x179c15989ce8243 0x2b0c0118ad4826f 0x12740e486008283) (w 0x29c40338a7282ab 0x38f401d416994ea 0x32e20bbc29102eb 0x266c50680d10726)) (q (w 0x63e63486e88307 0x278415f831b0cf9 0xe641ce83a314e6 0x135c09786d4832f) (w 0xff20cdc517057e 0x11fc1108881117a 0xc9c08c8199054a 0x86402a88771222))) (q (q (w 0x216c3c9896312ba 0x3fdc4f0846d1daa 0x2b1c10086690336 0xbbc206831b0be2) (w 0x8ec5068a730c72 0x45648acf0f1e 0x2b540cb899b03a2 0x60c40f8ac50662)) (q (w 0x63c4cd81770dd2 0x31404a80bc80ab 0x2cb409f897500ae 0x3841cc83b9057a) (w 0x1dcc191846d03be 0x29cc11184990cfa 0x8241828e830662 0x2b540008ac9141a))))) (q (q (q (q (w 0xda4562899b03a2 0x266c22a8cb8812b 0x2561038094827f 0x2ac7fb80570da9) (w 0xc1c111819b0932 0x65c01980aa832f 0xc1c0b58a730446 0x120c1c78095027e)) (q (w 0x207c02a87db071a 0x5dc5678a0d031e 0x15606881830dd2 0xea04ac4bd15a1) (w 0x1dbc06340ab84ae 0x5de104803a827f 0xf20c1c2f106cd 0x1dac063418f844e))) (q (q (w 0x696633803a832f 0xa0d4c04315dd 0x1e5402741b18cde 0x726129803a809f) (w 0xc3a0ebc2010819 0x71462441db9f36 0x456441c58b02 0xc8c111844c83bb)) (q (w 0x3bfa0f1c2ef1c4a 0x24d41228087006a 0x1854097845508e2 0xbbc28b82bf0646) (w 0x309c4b280d90762 0x26340d981cb03a6 0x7ae1d28d7a83cf 0x148c33380050749)))) (q (q (q (w 0x206475f8e031af6 0x268c17780671352 0x99403e40058762 0x3e8a101c2ef053a) (w 0x144cc8007800e 0x4d4097899b126a 0xafc0f3899d0272 0x79c04840058762)) (q (w 0x22433c80ae8123 0x60a057c2690716 0x65c13b893501be 0x78c11180af0806) (w 0x185431f81cf057e 0x80424f41e7930e 0x1c41918be305b6 0x259404881e70452))) (q (q (w 0x144c481b9037e 0x164c681b305de 0x26bc038c3b1057d 0x24600281c30376) (w 0x8a41df810513b9 0xe54193848b0c7e 0x2447d182bf1702 0x24600281bb05de)) (q (w 0x744048807113c5 0x2f2038c0050376 0x8dc2d180a309d6 0x42c09a82ef0cae) (w 0xbbc191901d010e 0x78c20140918762 0x278c80e83b10122 0x912048c9c112ee)))))) (q (q (q (q (q (w 0x3894191822303ae 0x75e1d882ef03c6 0xbbc26b881b03d5 0x4a0f1c1d70762) (w 0x206c032810d0bd2 0x6c44b9410d8bca 0x25ec4ba898112fe 0x38640c0819f0bf2)) (q (w 0x19ac0cb81ad09d6 0x247c15c88190ed2 0xe9403e85a31af6 0x78c085810d0646) (w 0x4e409a812f03ae 0x24417785e50762 0x7440dd81c300e2 0x4360d98005039a))) (q (q (w 0x27b4303800313bd 0x178425486091032 0x3846c9856905c2 0x33ac4ee86d501be) (w 0x6b628b818193c2 0x199c3398e0313d9 0x2f45aa840c8363 0x2f8c1d4838b0112)) (q (w 0x6040d6805d00ae 0x279c01d81b113aa 0x19c4f989ec80bb 0x73a05ec59f13be) (w 0x277c08784ef0446 0x1744f989ed00ce 0x275417789e1017a 0x2de2ee80b680bb)))) (q (q (q (w 0x29605287050801 0x18416082e30061 0x11346318187101e 0xa2c7ba8065014a) (w 0x2bc5f180b70b26 0x4ec4ee810b010e 0x275402e85dd0266 0x1c4048810d0a06)) (q (w 0x7340e881bb0386 0x80a02ec1b3000a 0x44c2948e030852 0x1c4df89c7137a) (w 0x4e409a812f003e 0x1744d783b1122e 0x6ec0e180710122 0x6cc00281cd03a2))) (q (q (w 0xec41ba8fa2800b 0x5cc26e4007800a 0x388c34381f309aa 0x7e11582ef1b5e) (w 0x2f8c18c820108f1 0xdd400f87310c7e 0xc4a00fc0051f46 0x366422686790526)) (q (w 0x35c25080e305de 0x140d9801f0036 0x70c0dc8988803f 0x174119898680bb) (w 0x1e003801f00bb 0x309c4f181bb1339 0xec41ba80fa803f 0x84c0028007003e))))) (q (q (q (q (w 0x400f83b106ea 0x2672003c007000a 0x172030c0d90e52 0x17600382ef1702) (w 0x1400386191f45 0x24d4106831080cb 0x74c4b280890786 0x6cc0b7899d0c2a)) (q (w 0xd1c226801f048a 0x87c4178f2303de 0x174032801f0762 0x1c30c803b05de) (w 0xdf467f4005800a 0xafa02ec4c1000f 0x67c0c340659fee 0x1642038c08708ce))) (q (q (w 0xd2c004409180b2 0x25940e88976814b 0x7340e9899c815f 0x10345aa8d90816f) (w 0x4142268089127a 0x12647fb83a70216 0x284415f8487064e 0x375420640bd85de)) (q (w 0x15c404481d51b22 0x3fdc0858615089a 0xafc24383270932 0xbbc05e81d1131a) (w 0x7c0b780050366 0xc8a044c0b7015e 0x3fdc22680351dfe 0x11c4063830f010e)))) (q (q (q (w 0x263430a8935006b 0xd2043c16f05de 0x744508901d0216 0x22409a812f010e) (w 0xbbc00f80b7015e 0x12dc018401f8366 0xd0c26b40318146 0xabc0188459006b)) (q (w 0xeb4191812f026a 0x42c038403185de 0x1934757807c80e3 0xf5c000824b0ee6) (w 0x135c1ea843b087e 0x113403884590886 0x4d409c82ef09de 0xd0c5144071825e))) (q (q (w 0xc4038807d8e62 0x27b40dd89a88063 0x21e25b80c480e3 0x1c443e8fa3003d) (w 0x29400281b30062 0x13747d14031803e 0x4d40978615126a 0x5bc4b281bf1312)) (q (w 0x25fa038c031003e 0x86448680898686 0x19147fb83690646 0x106c1df829d12f2) (w 0x25ec008810b094a 0x4d40978001128e 0x7342818981130a 0x14177803100e2)))))))) (q (q (q (q (q (q (w 0x222018c01f014a 0x19b44ba803d027a 0x25e4114803b0aa6 0x4142b88973128e) (w 0xc9c7fb810b021e 0xafc243897b072a 0x140c4c089850002 0x29400282ef039a)) (q (w 0x3e8a038c031003e 0x121c19386150452 0x1417780710113 0x1c6018801f02de) (w 0x5bc00282ef0111 0x21a044c031003e 0x16402f82291b12 0x41408581b309ae))) (q (q (w 0x24202cc44d081a 0x3bdc11b85190526 0x16425d88230496 0xc9c24c844d081a) (w 0xbbc0008487072a 0xc400f80050366 0x69c553400580e2 0xeb47fb844d077e)) (q (w 0xc2a02cc2bf1452 0x15c40ea8b371baa 0xafc1d68ff7089a 0x3404f816103ca) (w 0x144f68a2900b2 0xc403880890376 0x6cc17780a5003e 0x27340e189a8800b)))) (q (q (q (w 0x1403080a50d06 0x29cc01386c6800b 0xc61a58a80803f 0x1c2a02cc0d507a1) (w 0x1a6c1aa86050bba 0x16451488230e7e 0x9b41fa843908ca 0x3e41e884ff0b8e)) (q (w 0x17e26b84b50a7a 0x263402f85d70c4d 0x2a9a02fc3d109ae 0x1514367406180b2) (w 0x135c1e880d51452 0x2334033807c80e3 0xf4402f892f00e2 0x19e51b84d680bf))) (q (q (w 0xd1c038c84b0075 0x3b406685bb125e 0x205c47588f50af6 0x14cc0e88067103a) (w 0x2314000898d1266 0x17c49e83d1078e 0xfd422484d7119a 0x26341e8406180c2)) (q (w 0x3b3c01d407d868e 0x18403ec07d010f 0x1861e880591452 0x226030825107a1) (w 0x31b407380f7061d 0xf440f8898d0a66 0x24f4466857b0f62 0x18475b88eb00be))))) (q (q (q (q (w 0x17e26b83d71c32 0x28a2044c6670112 0x22451880591df2 0x16603083d109ae) (w 0x17c518862116fd 0x135c347898d00fa 0x1c6c02c806107a2 0x1a7c01d405987a2)) (q (w 0x38f40d5803a80bf 0x622030c4d711d6 0x13e40a1407d896a 0x24609c867c8113) (w 0x2ba04fc61b0079 0xeec01e40a3816e 0x2de244803c815f 0x36a05ec01b0b19))) (q (q (w 0x1e3c11e40cd8efa 0x36e321803c81ab 0x111a07bc83b0079 0x206c24840f98efa) (w 0xb6016803c81f7 0x123a086c12b0079 0x1a8c361412b84e6 0x50e1e4818c827b)) (q (w 0x51a02dc79500b5 0xaa401e41478b76 0x26e2b7809a82c3 0x3220b9c79106e1) (w 0x19bc17640c98f1e 0x33e3bd80ce8303 0x1dac2388335032d 0x62634e803a830f)))) (q (q (q (w 0xea0c6c2dd0075 0x1a5c01d41978402 0x6b6349803a833f 0xea0d8c6990075) (w 0x1a3401d41b38d0e 0x6ee16f803a8373 0xea0dfc2d90075 0x1ec01d41c385ae)) (q (w 0x1de03b803a80f7 0xea03ac0750075 0x88c01d41cd840e 0x74e112803a839f) (w 0xea0eac22d0075 0x82c01d41d78456 0x1e603c803a83c7 0xea0f2c2290075))) (q (q (w 0x93401d41e7849e 0xee12a803a83d7 0x8520f7c23b046d 0x1e3c08341f18476) (w 0x18603083e2820f 0x7ce02f807b1c2d 0x135c100c1890f4d 0xd7426d4203954e)) (q (w 0xbbc277827b1196 0x1843e4805902ee 0x10fc221843b07aa 0x24c40e7833d03da) (w 0x23d4296833103a2 0x80c4118817127a 0x2a9c0c488d7125e 0x6243d5405989ae)))))) (q (q (q (w 0x39c1b480c683db 0x3c7447a80b70ec6 0x14a43be87d305de 0x135c34d80610af6) (w 0x24d401a893d03a2 0x16201ac9350e7a 0xc8c137840d03de 0x1dcc75885110462)) (q (w 0x205c13383d50886 0x1f5c49882ef00ce 0xf5c26b8035119a 0x449a80610f92) (w 0x36aa01ac7d3154e 0x2a9c26b80598312 0xd60d58035125e 0xd2030c53d1ad1))) (q (q (w 0x104428d40679ffe 0x288469041ab8a42 0x6fc13b4203939a 0x24540644205831a) (w 0x15ec5ce40c992c2 0x1aec35a83e0840f 0x78c1f680448413 0x82e0f28322808b)) (w 0x8364d580271331 0xc9c1cc876f0b15 0x75c16381190652 0x107cb4d1672))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,66527433515093),(2,12281348129),(3,38388006855146405640773652),(4,991256),(5,8117540287063797243956),(7,990910679572586548),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1139528365683712054),(17,16979255381),(19,139102516093015),(21,7768700182563646550120300613918744),(22,38387564191842029173121079),(24,136351656099865),(26,80273342496888),(27,1531277205459083284),(29,1044931881714384936),(30,8322211925),(31,1121514519010779269),(33,136354811519096),(34,623994323909329192188529123368),(36,38388006967746293205008432),(37,14093884491596093382687),(38,4706091021635264689054719474417796),(39,2576175538829538359202231343570976),(40,1842034377115516977),(41,4649875533854591027643909413584288548414406700),(42,139104932773974),(44,136905372655656),(45,1022572628441514911766288195663),(46,38388006855147505353728020),(47,16175145000),(48,1148541614467727510),(50,6752283039184717004852),(51,9798992004),(53,2576145825246059586599376893771807),(55,19948751844240868136501252),(56,16711868456),(57,6442786840),(58,9195020328),(59,79723788017704),(60,9195003944),(61,9731907624),(62,15101280465),(67,16711852072),(68,671110017394835484),(69,16174227480),(70,1139533865390080096),(72,824246153117728854),(73,124826276857169123924754470),(74,16644751446),(75,136904566276120),(76,1035927981732978822),(77,309520072655047512089650978848),(78,38388006967745192753856543),(79,1531271707766267929),(80,100062001020969),(81,15033565217),(82,121),(84,262464748901864310168371920935),(85,1044931881580167208),(86,136351656640537),(87,572010484829167686),(88,1711436586065502237),(91,4685909891720541372436),(92,8892375604548789968948),(93,871586562342371328102878609440),(94,1013428127350055059),(95,1031427681042202664),(97,4685909891720541560860),(99,103366039601204),(100,129359748680723983330164806),(101,14020088505353087230043),(102,1711436583985127484),(103,440751388853116100960460701748),(104,14362001461),(105,2292184663456931943283924251574304),(106,38388006967746293205286953),(108,10469777441),(109,3579091736499086163988),(110,9408852906269715112083),(113,127008962437172),(114,7748474768760792842387),(116,16644489336),(118,38388006922706997792669727),(119,77380661380303427321823394),(122,106390084249003342497554457),(123,4353868498393769435161),(124,102763306790159455309414420),(125,77077913344504263832076450),(128,6896484784499589166412152449826868),(129,2341937568356089564804747442473795889142201176388973117501),(130,86321663205428),(131,63473212974265539158703144723340951583),(132,117107988783156),(133,86321663090740),(134,572004987136352281),(135,117108525670452),(136,117107988668468),(137,9150598488138068492316),(138,2031640),(139,521333357602486625273169214227205371437105),(141,70126220946839223789994117),(143,309521886043736398337828691993),(144,9298113876332685008950),(146,123151275712597),(148,29319845722928921511911455),(149,631424986754742959876469121207),(150,107600485893726007131431013),(152,999917878961758355),(155,1135023664799686749),(158,277331515718263861816842534956),(159,124807187431476),(160,1144053407936053374),(161,32039855012066195602448388),(162,1843241),(163,1062190941012775680964485652501),(164,15435874345),(165,1842040974185308206),(170,106389641527147773028442129),(171,9371770235597569949822),(172,963856090553565245),(174,38388006967746293205024828),(175,136903760986196),(176,2576128492271788788931211150401568),(178,16712015912),(179,76169300279688057769386131),(180,7896161326732369723446),(181,14362001463),(182,314470019017617731374748778528),(184,38387896287281850947977286),(185,314466089824209518744547098646),(186,139104932995112),(187,125905154768936),(188,16643981353),(191,9445881505702342811771),(192,3711995430812520371103193564381271),(193,9224227824150619832372),(194,21104030014092485154350856367311069250),(195,1130499174854459444),(196,136905372803112),(197,172882219891467661308025218158220500336679),(198,132503030833192),(199,12544308441011423191108),(203,95118829191208),(205,72543445239125842685100084),(206,2576168112700238546999185020272672),(207,136904835899432),(208,38388006967746293205286972),(209,500914421643819640010615308132436888911916),(210,136904567357480),(211,103364630306868),(212,136353737015396),(213,999917328870711446),(214,132506789388328),(215,108203030288100962167349295),(216,15638241320),(217,132506789404712),(219,3969690555134157295794631275832246199942234148),(220,15638257704),(221,132503030603816),(222,35666890761360860283920409),(223,132503030849576),(225,97318524297256),(226,2535603292888472269315779217039385),(228,1044926384022028328),(230,90718635196456),(231,100617059360808),(233,96218475716648),(234,127004801294376),(235,127005875298344),(236,132505782591621),(237,75566202631633869210943540),(238,136903559790678),(241,125905155432488),(242,100616522227752),(243,1044931881714614312),(244,8560329705974398378119),(245,792724804889280552),(246,136905372663848),(247,1035923583015108649),(248,1026915284114505769),(249,1085476375001964584),(251,107598235323386772274356229),(252,103366958029716727928135687),(253,3568271695879376844661673703677926745156567072),(254,10773132750418941878276),(255,10773348923201055662084),(256,140754200436776),(257,47192624274219782528588158063958294559),(258,1085469776657268776),(259,14020088505352818696245),(260,11954053171846933159940),(261,855784546460819496),(262,558512880086581272),(263,8377207149919331982617664127950888),(264,8560320682279919001733),(267,37783101291044113199169589),(272,10846928735012546469894),(284,12987070831176964505625),(290,77075441242078467832651828),(291,2576175538829538359203331123642448),(292,13134644792563942072388),(300,116009483796532),(303,954879129949479044),(305,292183169117072673797705031702),(306,138551150108828),(314,279807395833728110513388732462),(315,102266259734690),(323,2576168111189302633407583976308806),(328,14362001449),(334,103366039478324),(336,1130522268021588116),(337,34156213156237184156237841),(339,2576168111189302646921681460396064),(341,77380587498725151291490356),(351,104465886789684),(354,15301640233),(357,13577312605488510992429),(358,20771378191898561837429411250211946516),(371,309520072839514951176740634656),(372,1148555357825917087),(373,1139536064412590180),(375,12282388532),(376,12550823988),(377,12013690932),(382,954848891298807869),(383,2292184664666116030829683314130976),(384,100615381483572),(385,309512818362206001125912772628),(389,103366039732276),(390,309520072249205631669158510624),(391,97867541938228),(393,103365100077108),(395,9408961006404130816159),(396,1080950232232017972),(397,103366375022644),(398,1153061707037728927),(412,1126024165750923316),(417,16712081633),(418,876630),(427,1148555904158957620),(433,125358553669749),(434,314474553079750605192651513876),(444,8377088290750082539626954920493143),(447,1148538315999994006),(449,14020088508101261893661),(450,103916399468596),(451,1139547059529613432),(453,103915459944500),(454,139100905906228),(455,139100905775156),(456,130568600618777928190623764),(457,9408979025199075967028),(469,309511609325593316669022961676),(473,208915598762037),(476,105016045478050),(479,95118292983860),(485,262474421489161483201370275844),(486,3791296842547965806306443742599900221635870724),(487,76170738896019683243917379),(490,950348591616016516),(495,1535796199658586172),(498,8560320687229130383496),(503,138552828133500),(504,860288146155643045),(505,13872496543863264813144),(506,1026937276964839556),(511,860288146021327007),(518,103366375276596),(519,1035945575865442438),(521,17181909205),(522,824246153050751028),(525,1139511321575858228),(527,139102516387892),(539,15053020595190753755202),(546,14093884496543895789647),(550,851275997957562420),(554,100616321007668),(556,9150409306713055330424),(557,309519165702405850142901272593),(561,314474553264303625318252920892),(563,103363288014900),(564,7564052382712339865754),(567,8560302678878405034120),(568,97868145918004),(577,1139514621251829812),(579,1144014920733589556),(582,1080982120351064196),(588,100617059221556),(595,14020097521898996146268),(597,124807187562548),(599,2576158208877692809053328533602336),(601,35062427847049946270531604),(606,14362288214),(611,124805576818740),(612,968361341596360756),(618,7342628397935618048132),(623,12544200349672429617172),(625,14228070484),(626,20771378191899166632398626289141383188),(631,7859114711802325475380),(642,67797767473017683897890856354648948765),(643,111225344864159682556985361),(649,959367336615452819),(650,2535588435190149223542019976560672),(651,104465886666804),(663,12986944727638753320991),(666,1144046804959764569),(678,1148536114761687092),(679,1044961021926613044),(680,139650191573017),(682,102762974739760578751537172),(684,6567757045053180526616),(685,126035018123768025208995866),(688,500914421684384458613345004665379018375214),(690,2393564522011669832017055712854048),(691,132506520756388),(694,104465886683271),(696,1031424931592904756),(699,9372080965826292457557),(700,574472188238806583024339402884),(716,614081130122062079134840848400),(721,1031422181739896884),(723,959351393092788276),(725,77380587593326032367927348),(731,106389051204313617334009887),(742,1121515616441466934),(744,2555846082366163931527589801771038),(745,2555846082063747991168796903096350),(746,1013430327178879126),(748,1139537163924217958),(755,954848891298914397),(758,9445872508950931677236),(762,1153060607123234868),(766,76473819180403598176731188),(769,136905372737751),(773,1148518521837371444),(774,100616455241780),(778,671110015247155224),(782,287236245327382478658267021360),(785,107599010140684363212816420),(789,139104932864213),(793,15301640247),(797,138555176222816),(798,77380144830929270763659426),(807,14093884496544566927454),(808,1022571721747150195846537592854),(809,1711436585126035516),(810,139098758209588),(812,1044961022799028276),(813,990910679572701236),(815,117110606028852),(827,116556286443604),(829,138555109113881),(833,2040033),(836,1148542163887808564),(837,8560320682279046381620),(848,13208422760010325221414),(850,279808000370424893023302664236),(851,4612122919274195607581),(853,15089828501747556081668),(854,14093884498193834369118),(867,1139528367697477686),(869,9408956494009484279928),(874,963857191810539654),(875,14227767337),(878,1135039063399170220),(879,633901471333153050184327233708),(888,9482747966750479745108),(928,1711471770639106140),(930,16643981365),(940,119688268305299409180672066),(945,2576175539736011340464121482543136),(946,129359564235807841105625138),(969,38387564200851427920691238),(978,1121528813937500376),(982,106390084249001693230137369),(995,123709488226454),(999,1711436585663037499),(1002,2393564522011669832017055712542742),(1008,4686036006804967432262),(1011,8707908163813103665289),(1021,140204444623063),(1027,860284847150874779),(1033,20771540461077702513061222741056946196),(1046,1751936540138848260),(1051,118209782268051),(1052,1751958533056086060),(1056,126035128795223068785541180),(1062,3252489),(1064,15089778950056423038980),(1066,139104932864215),(1067,16107044917),(1069,38387564200851427920756767),(1078,3350811),(1079,7969961830873688367239),(1081,3547421),(1083,3547423),(1085,3252517),(1087,12214255669),(1089,3350823),(1091,262462330902642123870004674578),(1093,954846144130785364),(1094,14352044320389790793794),(1095,76775645027646455489609894),(1098,136894835236888),(1101,37783433390982036238041117),(1103,16710795317),(1106,16711983319),(1108,2535595865248236584062326535585824),(1110,106389641527147773028409361),(1112,287236245327382478658266857508),(1113,3547457),(1120,124826276857169123925016614),(1123,14610298737421724516418),(1127,277330608654923736974124138512),(1130,3481969),(1135,116560447045657),(1139,3514711),(1150,3514721),(1151,8855464076159572877366),(1154,3416421),(1155,3449189),(1156,3481957),(1157,703177750449056501326776868884),(1158,38388006967746293205008422),(1167,9408965508355497320607),(1170,2393604140929220610521119093817382),(1189,34156139369260889183813649),(1196,32040223973969267557703684),(1205,139104932995301),(1208,824232407476969496),(1227,9335065928322052685958),(1252,292183169117072673797705351199),(1273,17114800353),(1280,8892362091552226476165),(1281,14020088513050473963580),(1285,38552257109160265760026323714493317205),(1287,14093884498193632993367),(1289,9372081033455855272160),(1296,1116978477548609557),(1299,106389641527145573804253216),(1301,126456051982423),(1307,17181909233),(1312,1491011),(1342,111225344855152483704897583),(1356,9408663734191759048854),(1357,13577312605488510992431),(1359,125358553636981),(1373,111225787599528249327722544),(1422,103366958043227526810714191),(1423,1008923978503233625),(1431,15385147562958430838861),(1436,3383639),(1437,3416445),(1438,2535603292888472296343975930331168),(1443,14093884498193834369086),(1446,3383679),(1456,119305065365528),(1459,38388006855147505152417817),(1460,1144000075715485717),(1461,2393611563733162676467502080507924),(1462,309519165702405850142901403680),(1466,38388006967746293205024816),(1469,17114800369),(1470,1148518521434792086),(1472,1148518522240098454),(1473,3416405),(1478,11806425148020893155345),(1482,3449173),(1486,1711436585126035509),(1489,1720444885033271351),(1490,1148541614467235975),(1491,314470925933343354736590848032),(1503,17046683689),(1504,1490985),(1514,29319661241973535297241117),(1521,1148522920622260386),(1523,3514709),(1525,1134960438653132824),(1529,3383655),(1531,77380661294713593589498018),(1543,9371648620262064889941),(1545,14020088508101866258492),(1547,14093884498194169970750),(1553,16712007893),(1555,10603995169),(1556,3449175),(1557,3137879),(1560,14020592917858611003484),(1565,1126024165952250003),(1567,12214149144),(1572,2535603292888472287334577115463712),(1585,1148555905367113890),(1589,3121493),(1592,8892402627796626964589),(1598,103367696007569365969592390),(1602,12544222866020157857817),(1604,309521886043754414385807376404),(1606,124523971592764575579807764),(1611,14020088509750529646652),(1625,19275672138467955724088101795205906440),(1637,15033172009),(1642,819740899793092629),(1643,140204444491991),(1645,102763306749625409193877524),(1651,139650795937950),(1653,117658348609669),(1654,3121509),(1657,972895730301067411),(1658,9150553435095270719608),(1660,16711983329),(1674,2048751176628746425861783922286597),(1687,38388006850629059836379167),(1695,8855473099851636269140),(1697,12581242475301330321500),(1701,77380661380307278431125679),(1706,38388006981251043833643039),(1707,9445818463007429894320),(1711,131403921899695),(1716,9408852906269715611798),(1717,314470925933343354736590790688),(1719,314471832406347149468475039769),(1726,100617260679231),(1734,14020097521899197399100),(1739,116558702747783),(1743,1135007172124975158),(1745,1135033560404377661),(1747,14093884498192089202719),(1759,123314603042287727034376258),(1763,2576175540340474259280834415018016),(1765,106390158035981287140098077),(1767,21103847432788343848839105142306635796),(1778,1116968032187777040),(1782,14020097521898996146236),(1785,1711436585662906427),(1793,140204444549345),(1802,1071984270166999255),(1804,108312969494662),(1807,59243416400319521383055493),(1817,14020376746176210174044),(1820,1139540462862303419),(1821,9150553435095270621214),(1829,1126026365982359730),(1832,2576175539736011340464119670374431),(1837,122408425186410819356295234),(1838,119688342092277903713206338),(1841,1080994217999245484),(1845,106390084249006641368006681),(1857,15436906723),(1862,2352999702804366491168061698342932),(1866,999917878961954951),(1869,102763306749625409193877529),(1870,1040432131183337631),(1873,1491065),(1881,981902380739747991),(1885,314474553079800153585719427120),(1897,14093884491596093440062),(1898,14093884491596093464607),(1901,170160791926406762045179126039182974386198),(1904,136354877857879),(1907,106389641527148872540037137),(1916,140204444623077),(1920,14093884498192559169598),(1924,17181909207),(1927,314470019017617729175188652064),(1928,1144046262788169905),(1931,8892375602351109079176),(1934,140204444623080),(1943,1035953272983052388),(1951,314474552895283167754157989920),(1955,2576175540340953888138649257287712),(1989,103367511432038389324652566),(1990,933445177517486532621052477519),(1994,106390084249006641569767455),(1996,103367843446410118131081241),(2016,855784545655709831),(2043,860288145685758111),(2053,88558428450222707931988034),(2062,8264965591174996852832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753261 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa072c16301c9 0xd1c0b2416382ca 0x8560f783228427 0x754331421d84ca) (w 0x79401d421f8816 0x8960dd80aa8447 0x84e29182130f55 0x89e26a886f0069)) (q (w 0xfe088803f08a9 0x2b82109c2131339 0x84e4ce82130696 0x20dc19282b703dd) (w 0x722114c2f70266 0xea04cc0ab0132 0x8ae194832707e2 0xbd419481cf04ed))) (q (q (w 0x2aa116ca9917c6 0x79401a422f831a 0x8c65c08b7d05ee 0x1432119c17708a9) (w 0x145a11ac50f08f6 0x7340cb803517c6 0x8dc0ed8162846f 0x280c57287af1876)) (q (w 0x187c48489511bda 0x18443bd82ef1422 0x2b6433486171d06 0x76e35a8ae10002) (w 0xee4193805703d5 0x44401a819b03ca 0x7d422a840d0212 0xbbc27f8a1103b6)))) (q (q (q (w 0x97c19c40358e1a 0x66c1d787fd089a 0x1a920edc40d08aa 0xb34272828308ae) (w 0xeac49287b30f6a 0x864161811f0b0e 0x42c0e480ab1382 0x115407381db00f2)) (q (w 0x13fc1098a11151e 0x3a0c3088795133a 0x2b64334870d0c2e 0x2acc26086b50002) (w 0xce20edc1650f4e 0xc8c07081cf030e 0x8dc5f1860b0336 0x209c0ed81cd032e))) (q (q (w 0x284401a81650f4e 0x3a0c3e482ef09fe 0x1c3457080010c2e 0x66c5f18ae4806b) (w 0x10340638b75032e 0xda41db83c10636 0x13fc508870d006a 0x29d41778005068e)) (q (w 0x456c833d0662 0xd64ce834b15c2 0x2d9c2608c231565 0x62478e8ae50426) (w 0x26741a58ae1068e 0x65c80e806481c3 0x2aca032ca11039a 0x19c4e0810900ba))))) (q (q (q (q (w 0xc9c24c81e5089a 0xbbc1098a11203a 0x10340c48f1d15ca 0x278c032845501ce) (w 0xcc453a834701c2 0x26741a58ae1067a 0x17602e89c083b7 0x76c088810b1566)) (q (w 0x278c032845501ce 0x62478e8ae501c2 0xcc453a83470426 0x267419e834b15c2) (w 0x161c35983de80cb 0x2acc4e08635013e 0x26742a785a30082 0x76e14b87e681c3))) (q (q (w 0x66c1dc8be30156 0x1e9c1b4882701c2 0x8cc0bb80bf0f56 0x2b7c01a8ad7033e) (w 0x13fc50887c900ca 0xbbc1a58ae1068e 0x267419e833114ea 0x2b8c043808c806b)) (q (w 0xd1c1a58ae1006a 0x72201ac99d09fe 0x1960f280750456 0x79a046c1891e39) (w 0x892070c3230772 0x1bbc60b422580ee 0x65c0f3422b8742 0x6400e80668477)))) (q (q (q (w 0x6343a440138026 0x18d200cc1ad0d9a 0x2aa00ec1ad02ee 0x103211ec28f052a) (w 0x4ec3064243832e 0xe34121413b83ca 0x14602884368487 0x92e0e880051325)) (q (w 0x6c008801700cd 0x5e16985068023 0x8ba00dc1b10089 0x1f2c0d14045832e) (w 0x1dbc080422f8ae6 0x40631a862f07b2 0x33446386bb0ca5 0x325c07c424d8eb2))) (q (q (w 0x3e62bd8b831676 0x93e19083b903d5 0x8ea128c2f10615 0xc8c1d48be3040a) (w 0x8ee0d982ef03ae 0x2aa0d1c5730345 0x94e03c81b103c6 0x262212acc0f1585)) (q (w 0x1c43a242578272 0x9760388b1084b7 0x6a212fc07b12c9 0x1e9a0d4cafb0cd2) (w 0xbd41924261833e 0x99e0088ff704ee 0x5600080150451 0x8a6589857b1579)))))) (q (q (q (q (q (w 0x322135cbeb1331 0x2b0a136c8c10152 0xa7c136426f8aee 0x23dc47e87b90d72) (w 0xa9c17f80d31e1e 0x34e33486e30bfe 0x4a136c1e5064d 0x4a138c5a90b2e)) (q (w 0x9ce29e87c70baa 0x94c31a82110db9 0x1e400d42118362 0x94e00882768037) (w 0x113213bc01118c5 0x445f1427b8022 0xa06008848284ff 0xf52142c011132d))) (q (q (w 0x44277428b8022 0xa4e0088bf6851f 0x3fda14ac0110bf9 0x4412242978022) (w 0xa6600882aa848b 0xe4a14fc0110b55 0x4431e42a78022 0xaae00883b88553)) (q (w 0x3ba156c011100d 0x4426a40ef8022 0x136008804c8567 0x3ea15ac0110af1) (w 0x440c340fb8022 0x89e0088226830f 0x93a11bc011046d 0x44102424f8022)))) (q (q (q (w 0x38600880e0840b 0x8ea116c0110459 0x386478b40118022 0x17c03380790156) (w 0x46e203811a8477 0x1ae0e085c300d5 0x96a145c4d30515 0x239c58e425b8676)) (q (w 0xfe40b880c90eba 0x172c14342b78b76 0x172c0b842b987f2 0x1ab215dc7b107f2) (w 0x13042e78f991856 0x239c63e42c18a52 0x50a064c0c902e2 0x8f46ab402f805e))) (q (q (w 0x206c077805f031a 0x50e4548eda81df 0x72c2c086a70ac9 0x81c45b820882e3) (w 0x49c59d8841105a 0x50c47c80f101fe 0x1e140e08f9501b6 0xf41bb857b0a4a)) (q (w 0x10bc788803a824f 0x78c23782108383 0xe1a0f1c1b107da 0xd456242098b3a) (w 0x34612d80d0858f 0x3443a2803d113d 0xa41418850859f 0xc0c24e849b1b7e))))) (q (q (q (q (w 0x3f45ea84b30756 0x16041c0877f0a4a 0x2f9c4a983b28053 0x225407e80370052) (w 0x1d1419e89a7132a 0xa60e582cf01a2 0xb1c014833d130d 0xa63a2868304b6)) (q (w 0x1d12068c0870e89 0x15456940fd8d06 0xb6619d80d085af 0xb6e03c807500cd) (w 0x81a16ec13500cd 0x2f9c0ff89530d7a 0x15ec1bb80370606 0x2cec25383cc83ff))) (q (q (w 0x256c24d83fb1706 0x3c407f8247050e 0xd942dd82b9141e 0x149426087b10dc6) (w 0x4bc03340f18af6 0xb644cc42478462 0xae600089a0850f 0x8c61188135048d)) (q (w 0xcf44d6887f1312 0x1ad443d81ff0042 0x2c742978207049a 0x2f9c47088f912a6) (w 0x1dfc01b80f9065a 0x15ec29284c106ee 0xa1c3a282b901e2 0x265412d899d1336)))) (q (q (q (w 0x4b20ffc2cf067a 0x253c4b28e1f120e 0x85c5ce894b07b2 0x6c4cf86b50cd2) (w 0x21fc4c4823100f2 0x14943bf87c9135a 0xcb407380f10af6 0xa416782b903fe)) (q (w 0x26744cd82870e8a 0x6e19e899504b6 0x6a014c5bd024d 0x266c14380291346) (w 0xcf44ca825b133a 0x6e07e88570676 0x10aa014c52d0425 0x1e4009840f07ce))) (q (q (w 0x8c40ec8317001a 0x624000831d0762 0x3c62d9830c8027 0xcec19e80d11331) (w 0x3f6411820081a3 0x7cc5ca83d9031d 0x36341fb80a3129e 0x26742bd80af02c2)) (q (w 0xddc4d18785132a 0x266c068803d0036 0x28e1a1825b067a 0x26b2093c7450036) (w 0x267c00d81271df2 0x49e19d8745067a 0x6c19e80a31359 0x31ac10340a38e8a))))))) (q (q (q (q (q (q (w 0x1e141ed86bf031e 0x3fc1e5412d807a 0x98c4e480db0246 0x309c4c480f10b7a) (w 0x4b4196887f0026 0x13043c2899d0af6 0x44d087951346 0x266c068803d06ee)) (q (w 0x205c093825b067a 0xd0c3a2801b0146 0x4e19d87450036 0x494051c0871331) (w 0xcf44cd87450026 0x4c29187a504b6 0xcec3a2801b0312 0x176457e4013867e))) (q (q (w 0x3460e783228037 0x19a00fc01f1505 0x36fc55d40ff83d2 0xf41064123886e) (w 0x49e2c4890a824b 0x18e0ea80630cc1 0xca40e483ff0075 0xc940e783b4825b)) (q (w 0xbdc269883701ca 0x58600a822681cb 0x10a0c7c4d9012d 0x63e0c78043814a) (w 0x63c1a380870085 0x63e19989a88087 0x15b20ecc4ab0c5d 0x7940f381c90556)))) (q (q (q (w 0x4c2cf800a83cf 0x4bc28b80668017 0x4c17783b11702 0x1e6c29d8160825f) (w 0x94a0b0c01305de 0x72c6e341e99c72 0x14942dd839d0186 0x762061c03d0af6)) (q (w 0x5dc055828d047a 0x225c16a41cb8026 0x2cec618810083b3 0x406009877d1706) (w 0x4c18984ab1415 0x3a675180e883e7 0x1dbc3b881ab0c61 0x6ae00981b102ee))) (q (q (w 0x4c32c828b0ee5 0x26b4061899283ff 0x229477c899b1456 0x3a404b80e90002) (w 0xe141284097934e 0x25ac54142018026 0x81e07480970662 0x1ec43b1836903e5)) (q (w 0x2344528a8514e6 0x484074868f02ee 0x10c538877d0f92 0x221c3b241f38026) (w 0x51c1bd86410742 0x2bc6e38f4701d6 0x1ec42dd80b70ec6 0x13040e8877d0a66))))) (q (q (q (q (w 0xd1c0f940af8026 0xcc4538853303a2 0x3ae10380970086 0x3ac04b833114fd) (w 0x3ae1978260812f 0x266a0a3c0431331 0x3a40a3803d114a 0x1fb441380ea83e7)) (q (w 0x2aa075c70d0be6 0x81e16182d304be 0x1d421083190d15 0x912106c01302ee) (w 0x2ac0e581c9055e 0x85e0098177041a 0x18bc210823d072d 0xc4c263868b05e2))) (q (q (w 0x8f60098177061e 0x23e403d815512c9 0x39c6cb80f90132 0x85c4c3837d047a) (w 0x5dc4d68989034a 0x25c38680010086 0x1a542bd877d0f92 0x4a4197801301d2)) (q (w 0x22944cd84c10a4a 0x7cc3e480eb0af6 0x264c0748097028e 0x724157825281d7) (w 0x80410680ab0396 0xb5a094c01302ee 0x4a40d241f3807a 0xcc407542018d2a)))) (q (q (q (w 0x22b403d896e841b 0x3e46cb88f90132 0x69466a8d9f047a 0x7cc090877d0402) (w 0x1c340bb88a50d8e 0x29c42998001012e 0x1a540758043041a 0x3ac1a3801301d2)) (q (w 0x3ae1998abe812f 0xc2a100c0130715 0x4c187420d8026 0x8f600983be842f) (w 0x31a122c013057d 0x4c18940c78026 0x43e009810e848f 0x442084c0130211))) (q (q (w 0x4c17941118026 0x7f600981fc849b 0xbc2128c01305dd 0x4c1c2425b8026) (w 0x98e009838e84bf 0x1052143c0130819 0x4c20d428b8026 0x9ee009827a855f)) (q (w 0xc6a15fc01308a9 0x4c23342cf8026 0xb56009847085a7 0x1262140c0130501) (w 0x4c25542d98026 0xb8600984c885bf 0xa3a171c01306ad 0x4c28b428f8026)))))) (q (q (q (q (q (w 0xa76009829c85db 0x15c2177c0130a99 0x4c2d142f18026 0xbd600985a685e7) (w 0x17d217bc0130bd9 0x4c14a42f98026 0xbee009860c852b 0x185217fc013090d)) (q (w 0x4c0d343038026 0xc160098654834f 0xa7a14cc0130531 0x4c153429f8026) (w 0xc1e009841e854f 0x197a184c0130cb5 0x4c180430b8026 0x38e00980e28603))) (q (q (w 0x962067c013019d 0x4c04442598026 0x41600981048113 0xc62007c013001d) (w 0x4c085430d8026 0xc3e00986888217 0x5da05cc0130171 0x4c0cd41778026)) (q (w 0x61e00981868337 0x4fa0c1c0130305 0x4c0e6413f8026 0x160098004839b) (w 0x65a188c0130c15 0x4c05f41978026 0x8ce0098232817f 0x112121c0130485)))) (q (q (q (w 0x4c11b40458026 0x76009801c846f 0xfa09dc0130275 0x4c125403f8026) (w 0x4600980108497 0x402009c82304c1 0x1df43d88b3b1c66 0x42e08580668203)) (q (w 0x641028d4b04a5 0x692130c4b51036 0x25c4ce43138a7e 0x33e44d443178662) (w 0xc5e19883170666 0x156a18cc63b162d 0x17242ba84c302a6 0x15240d2431b8f6e))) (q (q (w 0xfbc0f98386863b 0x7760ee8ad0863f 0x2afa0c7c331031d 0x2945704321814a) (w 0x1da43b681fe8657 0x14f45d28d690356 0x2e320d5c5dd0362 0xc5c4c941c7838e)) (q (w 0x29d4189803083ff 0xc618b81ff012e 0xc404b83170141 0x2a0418e8a748063) (w 0x25c021803102d2 0xc5c53a8145062e 0x6b44d34031812e 0x26ac14081cf01c2))))) (q (q (q (q (w 0xc405f817704a2 0xa040e780e0812f 0x2af456080a1835a 0x2fc0bb82510086) (w 0x28458b41698062 0x2fc0bb82511622 0x25c1a588a50062 0x2841a5831e8143)) (q (w 0x25e021809702d2 0x26b2050c8a50229 0x269c1818ef9000e 0x6940cf852303ce) (w 0x266c26080091352 0x2fc0bb81470142 0x25c018823301ce 0xad403c8a008013))) (q (q (w 0x99a050c4b50ace 0x229455f41478272 0x7fe021834b02d3 0xe643ea81190489) (w 0x179c2dd8dc70d4e 0x3be42918ab31586 0xd2c55f81a50026 0x5bc0ff8ab10f2a)) (q (w 0x2adc0d681e70112 0x5dc0718043157a 0xc400280bf0466 0x220b7c009012e) (w 0x1a4405041ff8696 0x14cc0d282131622 0x240bb80310a46 0x51a050c1ff02de)))) (q (q (q (w 0x3b441289ed0032 0x3840e787c90fda 0x94405f8177035a 0x2b8401880e315f6) (w 0x64c0a881fa8033 0x11442ab80190ba6 0x39ac0bd849508ea 0x22ac47c887301ea)) (q (w 0x15ec07c83ab0722 0xda45528ae1139a 0x24002823301ce 0x7fc04b816f0efa) (w 0x9ec05084ff068a 0x5dc0d680e1039e 0x229401880bf04a2 0x644528b108033))) (q (q (w 0x2044c0401983fe 0x27b411283a3020e 0xd64192813919ea 0x49c05c8253069e) (w 0x21cc5ca84df07b2 0xeac1c8894f12b6 0x39c1b48d8d0202 0x2a943be80050466)) (q (w 0x27342c380e315f6 0x6b407081cf04f6 0xc405f825102ee 0x3ec13482608103) (w 0xc4c58880811632 0x25c01880a10032 0x84a00cc1ff02de 0x1acc00e40818a66)))))))) (q (q (q (q (q (q (q (w 0x254c11886530082 0x6f458c8be713da 0x130405b857b006e 0x38c5688ee115c2) (w 0x8cc07380bf06d2 0x256200ec031000a 0x2e544678c8500fe 0x16d41d5894f08a2)) (q (w 0x2a2c4df8d8d08ea 0x15ec6248b3d068a 0x2fc1b48617016e 0xc4002823301ce) (w 0x640b7877d0012 0x2b1203fc0970f62 0x8cc073807f00ba 0x3840e7827b0102))) (q (q (w 0x25c004816f0032 0x2fc0d6825102ee 0xa2409e405d8062 0x254c228865300ff) (w 0x23e45f385b90472 0xdc07880db0756 0x2b5412a89d101f2 0x9ec02e8aad15ca)) (q (w 0x7477c80e1039e 0x9440218617035a 0x39c05f836902ee 0x1df401880050466) (w 0x20400c81ff012e 0x1fa00ec00902de 0x272c32983ab089e 0x4a42dc823912a6)))) (q (q (q (w 0x67c06d88f917ce 0x3e401b80f1034a 0x2a845888acf0452 0x185c040801d15be) (w 0x39c05f83690086 0x1f2401880050466 0x25c0b7877d0012 0x2b4200ec01903fe)) (q (w 0x1762918529034a 0x944179810500cd 0x202a03fc0310466 0x98415486cb0f86) (w 0x2fc0bb84b50ace 0x2c6440d8031035a 0x79c03f8113000e 0x2b4458884c1035a))) (q (q (w 0x39c05f81770086 0x7404b80310466 0x5bc0ff801900ba 0x1c4e540a18012) (w 0x2b3c58a830d0982 0x67c0098e0303ce 0x6400e805d0142 0x25c004816f03fe)) (q (w 0x8cc07380bf02ee 0x10c27140098062 0x93a009c04302d2 0xc8c67a80198066) (w 0x2c5c14081cf05b2 0x2fc0bb8251014a 0x38ea00ec0310466 0xf141928b190746))))) (q (q (q (q (w 0x72c16182ab0526 0x5542d88de50156 0x22ac47c81b11cd6 0x2b844e6857d01f2) (w 0x20ac08a80810696 0x94400e87c90efa 0x39c05f836902ee 0x14004870d0466)) (q (w 0x4c018813b00fe 0x336c3ae80b080bb 0x17204bcb831676 0x222c127405d914a) (w 0x10c0e782d90646 0x8cc05f817704a2 0x38ec19240a18062 0x2d1c058c3990746))) (q (q (w 0x9446c68949169a 0x33d416d81e28173 0x8cc29e81ab01ba 0xc4c004870d0062) (w 0x27342c380b91632 0x1df408a834b15f6 0xc4c009801d0f92 0x38c09d807f00ba)) (q (w 0xc400480bf06d2 0x2fc05082808027 0x76c0e5401d8062 0x17601880bf02ee) (w 0x84421c840f07c9 0x106055804105ca 0x8b413f888b0336 0x1e9c6cb882700ba)))) (q (q (q (w 0x9ec19081a5033e 0x2fc11981770142 0x38c00980090e1a 0x76021801d0062) (w 0x7467c80430641 0xf425e831e803b 0x1fe00e80130086 0x254c4f6817f0fa1)) (q (w 0x2f9c58c85b10b7a 0xdc05b80db0af6 0x20ac0528ad115c2 0x8cc07380bf06d2) (w 0x4c01880050e1a 0x1fc3be80090f92 0xeb410540a1803a 0x44c4f6827b061a))) (q (q (w 0x944021810d0582 0x2438680bf0466 0x2bec050807f003a 0x4c568803101c6) (w 0x82a05cc0a51352 0x944178830d04fe 0xc4004870d0466 0x36e05280b91632)) (q (w 0x2dac11a81910ba1 0x130407381190daa 0xf1438c86a081bb 0xc9419383990432) (w 0xe0c35d86a501ba 0x3346f987d10ca6 0x22ac470890f12a6 0x27c2c3809717ce)))))) (q (q (q (q (q (w 0x2e406d81131b2e 0x2c143ca89a90a52 0x2945528afb15a2 0x94402180a10be6) (w 0x39c05f836901c6 0x4c01880050466 0x7403f877d0012 0x66c16d8040803b)) (q (w 0x174116827f01ae 0x1c3411980e3104e 0x1fc3e480130012 0x73c0f387a7034a) (w 0x2fc0bb819f01c2 0x33e4018801d04a2 0x642464009803a 0x9440e782d90646))) (q (q (w 0x661a480088027 0x7602186d70011 0x2294004801902f1 0x373c3a584ae8033) (w 0xda408c81428083 0x3a3407380c70602 0x1304292877d0af6 0x26742de8999007a)) (q (w 0x266c00282510086 0x240a280310032 0x39c1b480c68087 0x241a3804280bb) (w 0x6414880088087 0x15ec02e8b3c8033 0xc412885bb016e 0x273202ec03d0f62)))) (q (q (q (w 0x15ec0574007800e 0x1e510800680ff 0xf43be852500b9 0x25e13281ee80bb) (w 0x28616782f30439 0xf4292857b009d 0x1740398008809f 0xc40028019003a)) (q (w 0x262202ec009068e 0x4d405040438086 0x26b42ac812f0762 0x240718251062a) (w 0x6400e80230062 0x241a3804300ba 0x6675180ac8013 0x76185829d00cd))) (q (q (w 0x8e084811100cd 0x444018c1cd042d 0x794140801c8087 0x90c14b8329039e) (w 0x4cc180405d84a2 0x4ec02180670212 0x5e41a4807384a2 0x25419080e900e6)) (q (w 0x19c11e82968143 0x94409c82e1064a 0xabc03340b98276 0x6cc70a40bf860a) (w 0x1ad457d813f1622 0x3b437080e706d2 0x5b40208b3d1e7e 0xe8c2e187b10af6))))) (q (q (q (q (w 0x2e405f89ed162e 0x4ec5778781000a 0x94405840418012 0x396c05a81d88163) (w 0x256c22883c50456 0x3e41d58c491156 0x1e3c0c287b106fa 0x9e41218afb162e)) (q (w 0xc9417d829703ae 0x35bc2e189ed0272 0x2734510857d0162 0x26a404083470082) (w 0x2bbc57080050f02 0x9441a280a5154a 0x25400480a101d2 0x2860e682468083))) (q (q (w 0x44405040cd80ce 0xc3406640a180ce 0x28618580a0819b 0x35e073811905fd) (w 0x321206dc1050215 0x1dec1ed86bf1a86 0x16402040dd8b02 0xbb406d80c681c7)) (q (w 0x67459e839906d2 0x912078c2510f62 0xb3c0cb8091052e 0xeb419140f5850e) (w 0x278407a827b039e 0x151c558857b01da 0x29cc12887ab0a46 0x38c16b81dd02d6)))) (q (q (q (w 0x3b602081890f36 0xa2c19381e50045 0x24612880430122 0x56c05a839b0789) (w 0x5ec46784c510da 0x3cc74d84370756 0x2ec0488ab101ba 0x148c0e28e511b96)) (q (w 0x11141988a730f56 0x21cc5a68b9511fa 0x25244a789531166 0x1dec2c08d8d12aa) (w 0x26fc06c87b102b2 0x7745638acb1336 0x3b40718a8b05ae 0x1e6c3f6870d0312))) (q (q (w 0x1ea2048c0090082 0x2b2c567818502be 0x2a2c16b81dd158e 0x209c004879b1e12) (w 0x24602087ed0122 0x16602080591589 0x2b1402c88271e11 0x16602087ed0122)) (q (w 0x10402c807100a9 0x94401f822680ab 0x15202cc53b0f36 0x339c0f84091865e) (w 0x1a6c1a389a68177 0x10402a85410f56 0xb646cb81ee81b3 0x37612b82fb05fe))))))) (q (q (q (q (q (q (w 0x7dc00b884d00d9 0x240c4908e5d0482 0x1adc0498793110a 0xbec1cc88b10432) (w 0x123402382ed03ea 0x98c15780bf041a 0x26640c287811356 0x1b8c128801500b2)) (q (w 0x264c16886110cda 0x2441a2899f1342 0x1540208001132a 0xd1c00480d90e1a) (w 0xc6c0db401780aa 0x8fc1b6821b120a 0x2e9c3c9895b08e6 0xe8c76a885b00d6))) (q (q (w 0x184416886710b86 0x266406e857d0f02 0x261c125801500b2 0x43f6899f1326) (w 0x3641978995002e 0x2684004804100aa 0x1541a380410002 0x5c6658054802f)) (q (w 0x2bba00bc0550522 0x26a2020c0090666 0x15600b8047824a 0x1660e783ad0651) (w 0xea035c1e51f81 0x2843f480750e72 0x1b602f8281053e 0x73c0f282810141)))) (q (q (q (w 0x94c3df806c8123 0xc2421084fa80db 0x1d416d8023099e 0x17c03681bf0076) (w 0x4640b9856b00db 0x24419183270732 0xe1c0e8824304a2 0xd2c5888b171502)) (q (w 0x454014818f09fe 0xd2c08a4093802e 0x17c6af86de817f 0x6fc12882d50f92) (w 0x944087828f0012 0x23dc1078afa81b3 0x2afc2bd8e6b015e 0x74444d89cd01b2))) (q (q (w 0x2bbc5888a810ef6 0x1ec441280bf160a 0x45401480930f92 0x16ec3c887ed031e) (w 0x21c049c009002e 0xfbc0ba8abc817f 0x13fc04981f3017e 0xac4d040d9802e)) (q (w 0x16ec5d181ed133e 0x269c0048001002e 0xae19880d90126 0x5c3c880c31331) (w 0x3c44c340c38662 0x1ec444d8993000a 0x15ec1b185bb0f22 0x37600489990a4a))))) (q (q (q (q (w 0x29c453c8121015d 0x2be3e4879114f6 0x118c1028d5f18e1 0x9441b4825f04f6) (w 0xab40f0846881c7 0x10ac01d83f50376 0xbb40f28065026a 0x65c04482db0566)) (q (w 0xb3c14380c7034e 0x23f42ff849501c6 0x16ec3c88f0112c2 0x9440c48363002e) (w 0x31a044c009137a 0xc8c06d81cf04f6 0x26f4044839905da 0x35c3ea408984a2))) (q (q (w 0x1fb4260857b016e 0x2bc04485bb0f22 0x42dd889b03a2 0x37401483630f62) (w 0x269a044c009002e 0x2c0457c8abd00fe 0x36401580bf0112 0x5c3c880930002)) (q (w 0x1fe29589a88057 0xd1c01583491351 0xb540f840898056 0x7c43ef800e8127) (w 0x94415f82d5018e 0x269a007c0090f52 0x22461180af8d36 0x28da05bc02b068e)))) (q (q (q (w 0x13fc0f98abd0de2 0x2fc19780dc817f 0x5c0158089016e 0x2a02015c02b068e) (w 0xcc402a401f803e 0x2bbc1758af08113 0x83c00d40b78012 0x257461481f88037)) (q (w 0x2fe3c98ed30442 0x2fc1cd83bd0ac1 0x220c2b582990536 0x24842828dcb0bf6) (w 0x1b8c1bc82b711ee 0x90c00285bb0cd2 0xaf46f280c4817f 0x15ac24a82990562))) (q (q (w 0x17ec2ff81df1302 0xc8c47b82971dce 0x273405f8afb041e 0x2441218aa5160a) (w 0xa433d802705f2 0x20a42dd879100aa 0x9443f6802b0e1a 0x22400f8005016e)) (q (w 0x11a013c01709fe 0x9e00b8027068e 0x1e4427f81810035 0x2a7c1f989370692) (w 0x2dc0138abf0a56 0x13fc01e8089003e 0xac00b85bb0f22 0x244cf401b8012)))))) (q (q (q (q (q (w 0x37b40658102803f 0x3e3459d8b4d11fa 0x19d449c89371282 0x16ec3c8802787e6) (w 0x1ad43bd89950f62 0x7c02ac07f1352 0x1fe00d802b002e 0x226004834b15dd)) (q (w 0x16ec3c883cf004d 0x1ad43bd87b10f92 0x35f423140278012 0x43c0e780c706d2) (w 0x226c12889cd051e 0x1dec35a80271502 0x63c03f80290112 0xac00b85bb0f22))) (q (q (w 0x2bba03fc01b0f62 0xd1c02a80090692 0x6c015801700fe 0x3ac016804080ab) (w 0x149458f8abe805b 0x1479f404189fe 0x3cfa03fcabf1502 0x140018f470e1e)) (q (w 0x1e445778ab514ee 0xe004802d0b76 0xc35a802700fd 0x6c02a802d0082) (w 0xe01580170b76 0x6e001832f010d 0xc9c14381350175 0x1e4c6b5821906d2)))) (q (q (q (w 0x444011819b0732 0x26841258251001e 0x16ec27f87ed1326 0x1c34043801f0002) (w 0x1e6c4d58b610012 0x1e44064400f89b2 0x21c00140278cd2 0xb41a3800e805b)) (q (w 0xc01580170036 0x1f244138412801f 0xc00787ed0e1a 0x6e061800f8056) (w 0xea016c28103d1 0xb40e7803b8386 0x17ec215856b1cc6 0xfdc4b988f700f6))) (q (q (w 0x9c1518379092a 0x90c002802901a6 0x59400d8a711332 0x34fc55c83ef0b76) (w 0x2ad4334870d0002 0xc3cd81f30cee 0x3c00b84ff0056 0x13fc0f986d70012)) (q (w 0x9e0078003002e 0x209c00181650f4d 0xac38680270f92 0x1453b40298fda) (w 0x242dd80d5009e 0xd1c00089991342 0x3c01380290036 0xe01580170006))))) (q (q (q (q (w 0xe0018035002d 0x162007c34b003d 0x10c147851305ba 0xd0c577401784a2) (w 0x240018aed001e 0xa540eb8e4a801f 0x19c2698133106e 0x94409d8243053a)) (q (w 0x97c123401b8012 0x8ec0338205039a 0x4cc072402781b6 0x3fa013c0db004e) (w 0x101c0268cf30eda 0x12d429e86850236 0x4ec3f680268053 0xa12013c0030a7a))) (q (q (w 0x22c4d4402b8046 0x85c01981ea805b 0x73c16c8cf5039a 0xc6400d8281037e) (w 0xd2c045403384a2 0x2a0405c8026806b 0x9e00181450662 0x2f457d8449020d)) (q (w 0x54429e823b0052 0x5f40bd82c304fa 0x22cc4398b4d078a 0x161c6c689551292) (w 0xdf41d18abf1442 0x27340da8aa500e6 0x514019877b0276 0x27b405680030be6)))) (q (q (q (w 0x4c411d4027804e 0x164133818d0a7a 0xcc4540813b0272 0xd44d480270bbe) (w 0x180c0018145001e 0xd0c04a40278006 0x269a013c003004e 0x2b3c12e80270696)) (q (w 0x9e0018145004e 0xa7c01581d300d9 0x172014c82105ee 0x43c4e6403388b2) (w 0xd61b4837d018e 0x1060f280750259 0x19c16a816705e9 0x13602180a10046))) (q (q (w 0x91c12281cd08b1 0x1162027c06b01b6 0x36c13d80590062 0xc6128806b009e) (w 0x91c22c826d01b5 0xa5c0cb8201047a 0x24c10b404f8062 0x6401640558012)) (q (w 0x166001814501fa 0x132014c2090051 0x10c00b84590082 0xb6c111404184a2) (w 0x15ac16183090476 0x1044f68d551a5e 0xa458b877b006a 0x13fc007805f0a86))))))))) (q (q (q (q (q (q (q (w 0xd2c0028251028a 0xc0138059022a 0x2d9c02789ec801f 0xf42608529000e) (w 0x3c016834b157e 0x9440018145004e 0xc0a280fd00b2 0x1c0528b10800f)) (q (w 0xc8c04b801c800f 0x3e128800105da 0x1e00386830005 0x1c5ba83c102b9) (w 0x266c0388114803b 0x85a013c003028a 0xb6467a81cd0026 0x64128801b0502))) (q (q (w 0x514003870d10aa 0xd2c00185f30632 0x4c16b8ad08027 0x2732009c0270696) (w 0xa61b4837d019a 0xb0c4c0807703d5 0x255445983c5171a 0x33d40e680291bda)) (q (w 0x2bec0eb82fb106e 0x2bbc002813b003a 0x1c38680190162 0x241a58003028a) (w 0x741de80488053 0x1c4014402d800e 0xb2014c003028a 0x77400ec01d076e)))) (q (q (q (w 0xd2c0098029158e 0x7f2009c009004e 0x29da013c83910f2 0x26a2014c0090c66) (w 0xb600180a50c56 0x75420581c1043d 0x1c38687ed0372 0x18ac00c404f80ea)) (q (w 0xa2016c003005a 0x17cc0168319003a 0x45415c80a50006 0x37b202ec01900b3) (w 0x199c1b4862319da 0xf643d580c703ea 0x2c27e877104b2 0x1514003859f021e))) (q (q (w 0x62c0ae400b8006 0x29e448680490fc2 0x2c1988d9f14f6 0xc6402c805d0002) (w 0x1c00185f3005a 0x51401480a50026 0xf44cc400b8006 0x744d040298026)) (q (w 0x2c0008029003e 0x6600c800b822a 0x17cc19885cd02c5 0x51400c800b0006) (w 0x150c027400b8006 0x9d416580a88033 0x6640a98151054a 0xfe443b88d5032a))))) (q (q (q (q (w 0x216c3c9896312be 0x2bec0d486e30096 0x2a945828315000e 0xc1c4e6800515de) (w 0x11c08e83a30b9e 0x944021803313da 0xc6401e8abf0016 0x4c05280030be6)) (q (w 0x64015401d8012 0x17cc18c801d0006 0x29401e8abf0006 0x6600181450026) (w 0x2bec035839902b9 0x5c22c81b9009a 0xd404e89ed0082 0x2945778013000e))) (q (q (w 0x94402180190f92 0x3aea00bc0090016 0x173c0d0864f022e 0x1ad43d88aa5160a) (w 0x19a400c80130576 0x2400380a515de 0x256c1648052803b 0x2d1c0ae8b7504f2)) (q (w 0x44c0188399052e 0x27b44d48529023e 0xc15d8669003a 0x1ec45528b0509fe) (w 0x2bbc00380190d6a 0x5c55f84c10016 0x760048013014a 0x25746148f8b1351)))) (q (q (q (w 0x4c3c885cf1b4e 0x46400b8abf0032 0x75c1918399064e 0x29400e8afb04a2) (w 0x38416f40138016 0x3a7422c888f039a 0x6e4193801313da 0x1fb400e8afb03ae)) (q (w 0x94405280070e1a 0x1e00181450016 0xc005c54902c5 0xe0018145000e) (w 0x1e2dc83f902e1 0x4e03382e31875 0x5e12883af01a1 0xa1a009c0230025))) (q (q (w 0x15c13f8197049e 0x4c0f283270646 0x5c1288043051e 0x66140801a8027) (w 0x65c0e68cf50459 0x91a00dc0031632 0x20200ec0db04f6 0x233a00fc5231ad2)) (q (w 0x114405a815100a2 0x16dc11c817b0b82 0x23e443983c51f2a 0x3e41c883ab1156) (w 0xcaa011c58706fa 0x7e00f802300c2 0x19c12284d30732 0x2a94582800519ea)))))) (q (q (q (q (q (w 0xbbc4f68aef0f02 0x744e681151442 0x6458b813b0036 0x4c1908017012a) (w 0x3a0c07480a51632 0xa600480030c6e 0x2c44146845b0b31 0x3bc053808f050e)) (q (w 0x17743e3827300fa 0x148c040837f00f2 0x4541778aef000a 0x744e6858706fa) (w 0x6458b813b0036 0x4c1908017012a 0xc4401486371d06 0x29458c82450732))) (q (q (w 0xae004800301d2 0x22cc58881c71301 0x237407780a70182 0xe42ee87c7051a) (w 0xcac1438e9b00fa 0x8c25f84d104b2 0x2c140028079003e 0x27b45778781154a)) (q (w 0x4541908a2105de 0x6c00e89cd06fa 0x25400c8b170276 0x5c31b8e830026) (w 0x9141cc83110052 0xac07480a51632 0x2a6a00fc0090006 0x54414180270d4a)))) (q (q (q (w 0x80c0bd817d0c3e 0xf6c439890711aa 0x13944aa894f12a2 0x2c4433486b50ca6) (w 0x18445528b05000a 0xbbc4f68aef0f02 0x27342c3837d1442 0x2c5c09d801b003a)) (q (w 0xc8400b80950032 0x3a40528b190026 0xa401086371d06 0x1eb2011c0090006) (w 0x218c47c814d0166 0xcac04080f90756 0x894022898101f6 0x1e04002807900be))) (q (q (w 0x4541908a2115de 0x6c00e89cd06fa 0x25400c8b170276 0x5c31b8e830026) (w 0xa405280e91632 0xc011801f0232 0x79400e40198012 0x9441888327032e)) (q (w 0x402c0fe401b802e 0x187445883f907ba 0x8bc35289210ca2 0x15cc35a878106de) (w 0x68a00fc03d0b06 0x22bc59d88d50f9e 0x1e0400f83c51156 0x29f200fc03d0d6a))))) (q (q (q (q (w 0x941b7802711aa 0x32cc5b682cd11b2 0x2c4435a801f09c2 0x39c16182050cce) (w 0x65c12381eb0392 0xe641d4827f04f2 0x9440f280750646 0x1e045528b05000a)) (q (w 0x45429484c1007a 0x4c1908aef0032 0x18dc74180e91632 0x7e0048003014a) (w 0x65c13f818304a5 0x19c00e818701be 0x9ec00d801f0daa 0x27b408e84ff002e))) (q (q (w 0x2940748b190462 0x6e0018019022a 0x254c0778c131621 0x32cc5f385b100d2) (w 0xdf42c3809f16d6 0x2b8400d89cd1442 0x8c44f680f7023a 0x3b845778781000a)) (q (w 0x45429484c1007a 0x29458c80130642 0x6431b8e8301d2 0x1ba00dc0090006) (w 0x143c1e583fb0106 0x474101814f1966 0x2bbc3c08aa5160a 0x14a426086371dc2)))) (q (q (q (w 0x5f40bd88d31672 0x161c04f88dd10e6 0x24510803d139a 0x17c39980aa803f) (w 0x1ebc588891f1016 0x2bbc32987d10d6a 0x240018b190762 0x2e0408c8b6b0b62)) (q (w 0x94403c801f13da 0x3b845778781000a 0xdf451080210a52 0x2f9c4a9803d0b0e) (w 0x73400e89cd013e 0xc8400b801b001a 0x3a40528b190026 0x45400c86371d06))) (q (q (w 0x23e2006c0090006 0xb4a00cca27165e 0x9440e681c901c2 0x4424681b903ae) (w 0x2bec0eb83271632 0x18a008c00304a2 0x91c16f86d50372 0x9fc0cb83b10022)) (q (w 0x75c19383231632 0x294074825115f6 0x382008c003001a 0x9fc0cb80110372) (w 0x2c6457d81d70646 0x340748251014a 0xc4d6400d8006 0x253c5ca80368023))))))) (q (q (q (q (q (q (w 0x3200dc65301ce 0xba4138401d810e 0x3200fc2a109fa 0x1c40f940238146) (w 0xea013c00d004b 0x734129806703a6 0xa612d824d032e 0x2ac0e9828d04a5)) (q (w 0xa412380990392 0xa600080cf04b6 0x6bc091814b0ca5 0x1ecc46a8953040e) (w 0x2f9c0fa8bf300b6 0xb346468c8911b2 0x1ec01480e7006e 0x9ac260894b12ca))) (q (q (w 0x58c4ce899b0a46 0x29044f9807102ca 0x19a430889a31326 0x1f2426c80011342) (w 0x269c01180270d6a 0x267c0068011011a 0xc2a880238012 0x8c00e88de804f)) (q (w 0xae1988022803b 0x9600680250039 0x194c39086e70295 0x23544a98051086e) (w 0x23645f385b90f6a 0x39c01b88131912 0x130404d807b0052 0x5944a58a7312de)))) (q (q (q (w 0x23fc00c866900e2 0x29ec53b8a7914fe 0x14cc52080010056 0x15ec3be802303a2) (w 0x9c0468025003a 0x2bb200ec009001a 0xc0048af3011a 0x2a144f98a748047)) (q (w 0xc00e800d0056 0x340438ac2803b 0x4c55e40258006 0x47418025011a) (w 0x9e004801d001a 0x74145806501b5 0xafa014c00d02ca 0x4d40ab80db039a))) (q (q (w 0xa6001801d0052 0x345405986ab1965 0x8e422888cf086e 0x12cc5c183ab11f2) (w 0x2da404f837d000e 0x3dc4f8802913a2 0x26b413784c10f2a 0x5d429a81f315aa)) (q (w 0x2bfc5568b1500e2 0x740028001161a 0x8c013878109b2 0x3aca011c003001a) (w 0x9dc095830f0882 0x2ac2d8828d04a6 0xb3c0e680790faa 0x27ac5c0812f0232))))) (q (q (q (q (w 0x269c260879501ee 0x5940b18acf0a46 0x23457c822900e2 0x136401182a7002e) (w 0x9440008e83004e 0x24006801d000a 0xa1c0d382368047 0x5c006879b04f6)) (q (w 0xbc30f4017803a 0x194c4a789070492 0xbf409b800705ce 0x1e5404d8017137a) (w 0x1c40b18ab10a46 0xd8c30886690d6a 0x2b0455b8ab9156a 0x3a0c01282a70026))) (q (q (w 0x3400e80050002 0x284a009c0090046 0x3403881650282 0x1ad400d40258006) (w 0x26844cf837d019e 0x6e004899b130e 0x231c141887b03f9 0x2e5448385550c3e)) (q (w 0x139424b894f07ba 0x145432988130756 0x64308866901e6 0x2b244df81590d6a) (w 0x145458ac71596 0x6c3be81630a46 0xa9c09b807103e6 0x1c3426c8025002e)))) (q (q (q (w 0x94401180130be6 0x240068001003a 0x213c01080848033 0x223409788ad0706) (w 0xb9c4f288f912a6 0x2e0c5f384b30756 0x3cc1be800701ee 0x2b9c4e18f2f013e)) (q (w 0x140008a9315d2 0x1df426c82a7026e 0xa1a003c00903e6 0x2f9c0fa89530e82) (w 0x33c0738037059a 0x1ad426082510cd2 0x368c1ef809e8043 0x1c35a8021138a))) (q (q (w 0x7cc291801b0032 0x944000807102c6 0x941538017026e 0x742f980230e1a) (w 0x1e00984d9001a 0x1c572800b0019 0x27cc163400b8006 0x1c006800b00e2)) (q (w 0x1eaa005c32f000f 0x4543cd8b61015e 0x4e1a38006801b 0x7c675400d801a) (w 0xa3c02a830107d6 0x5e0038251021e 0x66003803f02c1 0x26a200dcc3f000d)))))) (q (q (q (q (w 0xdf45b6401d854e 0x3c4c383990b02 0x26744d48019002e 0xb4400e89ab133e) (w 0x2d840048007000a 0x3400d8011014a 0xd1c00381451332 0x3e26c800d800e)) (q (w 0x4605280131351 0xe0018bbf000d 0x4e00187fb0021 0xbb200bcbc1000d) (w 0x85200cce951002 0xb3c5b682650732 0x4033897101b6 0x26ac008800504a2))) (q (q (w 0x2400382d1133e 0x9ac06785410032 0x26744cf89a71342 0x5478483471356) (w 0x4c00b8251054e 0x1c00180110002 0xc66b8009001e 0x2dec00140058022)) (q (w 0x2416240038022 0xa440034009800e 0x269c0108992801f 0x4400281f30af6) (w 0x3c1a3800d0a4a 0x246658007000a 0x524003800b0006 0x51400380110002)))) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h32 h64 h76 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3247,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z3990,Z920,Z920⟩,(R u100 Z1796 100),(R Z2461 u64 64)⟩,⟨⟨Z261,Z3505,Z261,Z261⟩,⟨(R u21 Z1081 21),Z4062,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1972 37),Z2677⟩,⟨⟨Z480,Z3764,Z480,Z480⟩,⟨Z1305,Z4154,Z1305,Z1305⟩,Z2175,Z2850⟩,⟨⟨Z707,Z3915,Z707,Z707⟩,Z1519,Z2345,(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z35,Z3304,Z35,Z35⟩,⟨Z957,Z4008,Z957,Z957⟩,(R u100 Z1859 100),Z2565⟩,⟨⟨Z333,Z3566,Z333,Z333⟩,⟨(R u21 Z1133 21),Z4095,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u100 Z2042 100),(R u100 Z2693 100)⟩,⟨⟨Z522,Z3826,Z522,Z522⟩,Z1384,(R Z2222 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z762,(R Z3933 u76 76),Z762,Z762⟩,(R u32 Z1562 32),Z2369,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3331,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1012,Z4026,Z1012,Z1012⟩,(R u101 Z1895 101),Z2606⟩,⟨⟨Z402,Z3651,Z402,Z402⟩,⟨(R u85 Z1171 85),Z4122,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u57 Z2067 57),Z2771⟩,⟨⟨(R Z561 u76 76),Z3863,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u28 Z1408 28),(R u100 Z2257 100),Z2907⟩,⟨⟨(R u32 Z787 32),Z3952,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u32 (R u28 Z1617 28) 32),Z2391,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1057 21),Z4044,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z1934 101),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z447 65),Z3718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1229 u96 96),Z4138,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2140,Z2806⟩,⟨⟨Z648,Z3885,Z648,Z648⟩,(R u85 Z1488 85),(R u101 Z2313 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z828 u76 76) u96 96),Z3971,(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,(R Z1735 u36 36),Z2416,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3259 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3996,Z924,Z924⟩,(R u100 Z1800 100),Z2485⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,⟨(R u21 Z1086 21),Z4082,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1995 101),(R u100 Z2681 100)⟩,⟨⟨Z495,Z3780,Z495,Z495⟩,⟨Z1331,Z4158,Z1331,Z1331⟩,Z2191,Z2856⟩,⟨⟨Z719,(R Z3919 u76 76),Z719,Z719⟩,Z1536,Z2349,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3315 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z4012,Z970,Z970⟩,(R u100 Z1866 100),Z2580⟩,⟨⟨Z353,Z3614,Z353,Z353⟩,⟨(R u21 Z1144 21),Z4099,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2046,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,(R (R Z1392 u92 92) u123 123),Z2227,Z2886⟩,⟨⟨Z772,(R Z3937 u76 76),Z772,Z772⟩,Z1592,Z2373,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,Z1905,Z2618⟩,⟨⟨Z406,Z3666,Z406,Z406⟩,⟨(R u32 Z1191 32),Z4126,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u57 Z2080 57),Z2790⟩,⟨⟨(R u28 Z568 28),Z3873,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u32 (R u28 Z1412 28) 32),(R u100 Z2266 100),Z2911⟩,⟨⟨Z792,Z3956,Z792,Z792⟩,(R u37 (R u1 Z1666 1) 37),Z2398,Z3158⟩⟩,⟨⟨⟨Z141,Z3446,Z141,Z141⟩,⟨(R u85 Z1062 85),Z4048,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1938 101),Z2648⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,⟨(R u57 Z1242 57),Z4142,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2147,Z2814⟩,⟨⟨(R Z668 u69 69),Z3899,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,Z2325,(R u121 Z2940 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3976,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u100 Z1752 100),Z2424,(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4000,Z928,Z928⟩,(R u100 Z1846 100),(R u57 Z2490 57)⟩,⟨⟨(R Z296 u69 69),Z3525,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1107 85),Z4086,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z2000 101),(R u100 Z2685 100)⟩,⟨⟨Z505,Z3787,Z505,Z505⟩,⟨(R Z1339 u122 122),Z4162,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2195,Z2862⟩,⟨⟨Z724,(R Z3923 u76 76),Z724,Z724⟩,Z1546,Z2358,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z4016,Z980,Z980⟩,(R u100 Z1870 100),(R Z2591 u122 122)⟩,⟨⟨Z365,Z3618,Z365,Z365⟩,⟨(R u85 Z1157 85),Z4114,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2051,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z551,Z3837,Z551,Z551⟩,(R u32 (R u28 Z1400 28) 32),Z2235,Z2890⟩,⟨⟨Z776,Z3941,Z776,Z776⟩,Z1598,Z2382,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1038,Z4034,Z1038,Z1038⟩,(R u37 Z1909 37),Z2627⟩,⟨⟨(R u1 Z417 1),Z3690,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1200 32),Z4130,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u121 Z2102 121),Z2794⟩,⟨⟨Z621,Z3877,Z621,Z621⟩,(R u21 Z1449 21),(R u37 Z2284 37),(R u57 Z2917 57)⟩,⟨⟨(R u32 Z796 32),Z3960,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2406,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z173,Z3454,Z173,Z173⟩,⟨(R u85 Z1068 85),Z4054,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1957,Z2654⟩,⟨⟨Z469,Z3749,Z469,Z469⟩,⟨(R u121 Z1268 121),Z4146,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2156,Z2829⟩,⟨⟨Z678,Z3905,Z678,Z678⟩,Z1507,Z2333,(R u121 Z2944 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z3980,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1757,Z2432,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z4004,Z936,Z936⟩,(R u100 Z1852 100),Z2547⟩,⟨⟨Z309,Z3557,Z309,Z309⟩,⟨(R u85 Z1112 85),Z4090,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z2020,(R u100 Z2689 100)⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨Z1355,Z4166,Z1355,Z1355⟩,(R Z2217 u123 123),Z2872⟩,⟨⟨Z749,(R Z3929 u76 76),Z749,Z749⟩,Z1553,Z2365,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z4021,Z988,Z988⟩,(R u101 Z1889 101),Z2597⟩,⟨⟨Z395,Z3635,Z395,Z395⟩,⟨(R u85 Z1167 85),Z4118,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u100 Z2056 100),Z2766⟩,⟨⟨Z557,Z3859,Z557,Z557⟩,(R u28 Z1404 28),(R u100 Z2251 100),Z2900⟩,⟨⟨(R u32 Z780 32),Z3945,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1608 32),Z2387,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1045 21),Z4040,(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u37 Z1913 37),Z2636⟩,⟨⟨(R u65 Z437 65),Z3712,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1215,Z4134,Z1215,Z1215⟩,Z2117,Z2799⟩,⟨⟨(R Z643 u5 5),Z3881,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1475 85),(R u37 Z2296 37),(R u57 Z2922 57)⟩,⟨⟨Z812,Z3964,Z812,Z812⟩,Z1712,Z2412,Z3187⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3488,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1076,Z4058,Z1076,Z1076⟩,(R u37 Z1962 37),Z2665⟩,⟨⟨Z476,Z3759,Z476,Z476⟩,⟨(R u121 Z1280 121),Z4150,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2167 u122 122),Z2839⟩,⟨⟨Z687,Z3910,Z687,Z687⟩,(R u32 Z1514 32),Z2340,(R u57 Z2949 57)⟩,⟨⟨Z901,Z3984,Z901,Z901⟩,Z1782,(R Z2456 u64 64),Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3252,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z3991,Z921,Z921⟩,(R u100 Z1797 100),Z2466⟩,⟨⟨Z262,Z3506,Z262,Z262⟩,⟨(R u21 Z1082 21),Z4063,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u37 Z1974 37),Z2678⟩,⟨⟨Z484,Z3775,Z484,Z484⟩,⟨Z1313,Z4155,Z1313,Z1313⟩,Z2179,Z2851⟩,⟨⟨Z708,Z3916,Z708,Z708⟩,Z1520,Z2346,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3307,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,Z4009,Z967,Z967⟩,(R u100 Z1862 100),Z2567⟩,⟨⟨Z334,Z3569,Z334,Z334⟩,⟨(R u21 Z1140 21),Z4096,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u100 Z2043 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z525,Z3827,Z525,Z525⟩,(R (R Z1389 u92 92) u123 123),Z2223,(R Z2883 u64 64)⟩,⟨⟨Z763,(R Z3934 u76 76),Z763,Z763⟩,(R u32 Z1563 32),Z2370,Z3095⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z4027,Z1016,Z1016⟩,(R u101 Z1898 101),Z2613⟩,⟨⟨Z403,Z3661,Z403,Z403⟩,⟨Z1182,Z4123,Z1182,Z1182⟩,(R u57 Z2070 57),Z2776⟩,⟨⟨(R Z562 u76 76),Z3864,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u28 Z1409 28),(R u100 Z2260 100),Z2908⟩,⟨⟨(R u32 Z789 32),Z3953,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u32 (R u28 Z1618 28) 32),Z2392,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4045,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1935 101),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z450 65),Z3719,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1230 u96 96),Z4139,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2141,Z2811⟩,⟨⟨Z650,Z3886,Z650,Z650⟩,(R u85 Z1490 85),(R u101 Z2316 101),(R u57 Z2928 57)⟩,⟨⟨Z830,Z3972,Z830,Z830⟩,(R u100 Z1749 100),Z2417,(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3260 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3997,Z925,Z925⟩,(R u100 Z1801 100),Z2486⟩,⟨⟨Z288,Z3521,Z288,Z288⟩,⟨(R u85 Z1103 85),Z4083,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1996 101),Z2682⟩,⟨⟨Z502,Z3782,Z502,Z502⟩,⟨(R (R Z1336 u92 92) u122 122),Z4159,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,Z2192,Z2858⟩,⟨⟨Z720,(R Z3920 u76 76),Z720,Z720⟩,Z1543,Z2353,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3316 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z4013,Z971,Z971⟩,(R u100 Z1867 100),Z2586⟩,⟨⟨Z359,Z3615,Z359,Z359⟩,⟨(R u21 Z1145 21),Z4100,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u100 Z2048 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z532,Z3832,Z532,Z532⟩,(R Z1393 u123 123),Z2229,Z2887⟩,⟨⟨Z773,(R Z3938 u76 76),Z773,Z773⟩,Z1595,Z2374,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z4031,Z1028,Z1028⟩,(R u37 Z1906 37),Z2619⟩,⟨⟨(R u1 Z408 1),Z3668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1195,Z4127,Z1195,Z1195⟩,(R u121 Z2093 121),Z2791⟩,⟨⟨(R u28 Z577 28),Z3874,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u32 (R u28 Z1413 28) 32),(R Z2272 u76 76),(R u57 Z2914 57)⟩,⟨⟨(R u32 Z793 32),Z3957,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2399,Z3178⟩⟩,⟨⟨⟨Z158,Z3447,Z158,Z158⟩,⟨(R u85 Z1064 85),Z4049,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1939 101),Z2649⟩,⟨⟨Z463,Z3735,Z463,Z463⟩,⟨(R u57 Z1248 57),Z4143,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2150,Z2815⟩,⟨⟨(R Z669 u69 69),Z3900,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1501 32),Z2329,(R u121 Z2941 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z3977,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u100 Z1753 100),Z2428,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4001,Z929,Z929⟩,(R u100 Z1847 100),(R u121 Z2516 121)⟩,⟨⟨(R Z297 u69 69),Z3543,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1108 85),Z4087,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2009,Z2686⟩,⟨⟨(R Z506 u76 76),Z3789,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1340 u92 92) u122 122),Z4163,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,Z2200,Z2865⟩,⟨⟨Z740,(R Z3924 u76 76),Z740,Z740⟩,(R Z1547 u96 96),Z2359,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,Z4017,Z982,Z982⟩,(R u37 Z1873 37),(R Z2592 u122 122)⟩,⟨⟨Z366,Z3619,Z366,Z366⟩,⟨(R u85 Z1158 85),Z4115,(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z2052,Z2753⟩,⟨⟨Z554,Z3840,Z554,Z554⟩,(R u32 (R u28 Z1401 28) 32),Z2236,Z2894⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,Z1599,Z2383,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1039 u92 92),Z4036,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u37 Z1910 37),Z2630⟩,⟨⟨(R u1 Z420 1),Z3707,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1202 32),Z4131,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u121 Z2106 121),Z2795⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,(R u21 Z1452 21),(R u37 Z2285 37),(R u57 Z2919 57)⟩,⟨⟨(R u32 Z797 32),Z3961,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2408,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3458,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u85 Z1069 85),Z4055,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1959 37),Z2656⟩,⟨⟨Z472,Z3752,Z472,Z472⟩,⟨(R u121 Z1271 121),Z4147,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2158,Z2832⟩,⟨⟨Z681,Z3907,Z681,Z681⟩,Z1510,Z2335,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3981,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1758,Z2435,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z4005,Z943,Z943⟩,(R u100 Z1853 100),Z2553⟩,⟨⟨(R Z322 u5 5),Z3559,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1129,Z4092,Z1129,Z1129⟩,Z2025,(R u100 Z2690 100)⟩,⟨⟨Z516,Z3820,Z516,Z516⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R Z2219 u123 123),Z2875⟩,⟨⟨Z756,(R Z3930 u76 76),Z756,Z756⟩,(R u32 Z1557 32),Z2366,Z3052⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z4023,Z989,Z989⟩,(R u101 Z1890 101),Z2600⟩,⟨⟨Z399,Z3644,Z399,Z399⟩,⟨(R u85 Z1168 85),Z4119,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2057,Z2767⟩,⟨⟨Z558,Z3860,Z558,Z558⟩,(R u32 (R u28 Z1405 28) 32),Z2252,Z2901⟩,⟨⟨(R u32 Z783 32),Z3948,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u32 Z1609 32),Z2388,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1049 21),Z4041,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u37 Z1915 37),Z2639⟩,⟨⟨(R u65 Z440 65),Z3713,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1220,Z4135,Z1220,Z1220⟩,Z2135,Z2802⟩,⟨⟨(R Z644 u5 5),Z3882,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),Z2299,(R u57 Z2923 57)⟩,⟨⟨Z818,Z3965,Z818,Z818⟩,Z1729,Z2413,Z3188⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3491,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u21 Z1077 21),Z4059,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1969 37),Z2674⟩,⟨⟨Z477,Z3761,Z477,Z477⟩,⟨Z1288,Z4151,Z1288,Z1288⟩,(R Z2168 u122 122),Z2840⟩,⟨⟨Z694,Z3911,Z694,Z694⟩,(R u32 Z1515 32),Z2341,(R u57 Z2951 57)⟩,⟨⟨Z902,Z3985,Z902,Z902⟩,Z1785,(R Z2458 u64 64),Z3240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3253,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z3992,Z922,Z922⟩,(R u100 Z1798 100),Z2482⟩,⟨⟨(R Z270 u5 5),Z3508,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1083 21),Z4064,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1985 101),(R u100 Z2679 100)⟩,⟨⟨Z491,Z3776,Z491,Z491⟩,⟨Z1319,Z4156,Z1319,Z1319⟩,Z2185,Z2852⟩,⟨⟨Z709,Z3917,Z709,Z709⟩,Z1532,Z2347,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3313 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,Z4010,Z968,Z968⟩,(R u100 Z1864 100),Z2571⟩,⟨⟨Z336,Z3570,Z336,Z336⟩,⟨(R u21 Z1141 21),Z4097,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u100 Z2044 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,(R (R Z1390 u92 92) u123 123),Z2224,(R Z2884 u64 64)⟩,⟨⟨Z769,(R Z3935 u76 76),Z769,Z769⟩,Z1569,Z2371,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z87,Z3337,Z87,Z87⟩,⟨Z1018,Z4028,Z1018,Z1018⟩,(R u101 Z1901 101),Z2615⟩,⟨⟨Z404,Z3663,Z404,Z404⟩,⟨Z1189,Z4124,Z1189,Z1189⟩,(R u57 Z2074 57),Z2777⟩,⟨⟨(R Z563 u76 76),Z3866,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u28 Z1410 28),Z2261,Z2909⟩,⟨⟨Z790,Z3954,Z790,Z790⟩,(R (R u32 Z1630 32) u64 64),Z2394,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1060 85),Z4046,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1936 101),(R Z2646 u123 123)⟩,⟨⟨Z455,Z3721,Z455,Z455⟩,⟨(R Z1232 u96 96),Z4140,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2142,Z2812⟩,⟨⟨Z651,(R Z3895 u76 76),Z651,Z651⟩,(R u85 Z1493 85),(R u101 Z2317 101),(R u57 Z2929 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3973,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u100 Z1750 100),Z2418,(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3262 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z3998,Z926,Z926⟩,Z1811,Z2487⟩,⟨⟨Z290,Z3522,Z290,Z290⟩,⟨(R u85 Z1104 85),Z4084,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1998 101),(R u100 Z2683 100)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,⟨(R (R Z1337 u92 92) u122 122),Z4160,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,Z2193,Z2859⟩,⟨⟨Z721,(R Z3921 u76 76),Z721,Z721⟩,Z1544,Z2354,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,Z4014,Z972,Z972⟩,(R u100 Z1868 100),(R Z2588 u122 122)⟩,⟨⟨Z360,Z3616,Z360,Z360⟩,⟨Z1154,Z4101,Z1154,Z1154⟩,(R u100 Z2049 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z533,Z3833,Z533,Z533⟩,(R u32 (R u28 Z1395 28) 32),Z2230,Z2888⟩,⟨⟨Z774,(R Z3939 u76 76),Z774,Z774⟩,Z1596,Z2375,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3353,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u92 92),Z4032,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1907 37),Z2620⟩,⟨⟨(R u1 Z411 1),Z3670,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1196 32),Z4128,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u121 Z2096 121),Z2792⟩,⟨⟨Z587,Z3875,Z587,Z587⟩,(R u28 Z1414 28),Z2276,(R u57 Z2915 57)⟩,⟨⟨(R u32 Z794 32),Z3958,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u37 (R u1 Z1677 1) 37),Z2400,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3449,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u85 Z1065 85),Z4051,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1940 101),Z2651⟩,⟨⟨Z465,Z3742,Z465,Z465⟩,⟨Z1256,Z4144,Z1256,Z1256⟩,Z2152,Z2823⟩,⟨⟨(R Z670 u69 69),Z3901,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1503 32),Z2330,(R u121 Z2942 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3978,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u100 Z1754 100),Z2429,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4002,Z932,Z932⟩,(R u100 Z1848 100),Z2537⟩,⟨⟨(R Z298 u69 69),Z3546,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1109 85),Z4088,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z2011,(R u100 Z2687 100)⟩,⟨⟨(R Z507 u76 76),Z3791,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1341,Z4164,Z1341,Z1341⟩,Z2201,Z2869⟩,⟨⟨Z747,(R Z3926 u76 76),Z747,Z747⟩,(R Z1548 u96 96),Z2361,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,Z4018,Z983,Z983⟩,(R u37 Z1879 37),(R Z2593 u122 122)⟩,⟨⟨Z369,Z3620,Z369,Z369⟩,⟨(R u85 Z1159 85),Z4116,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u100 Z2054 100),Z2764⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,(R u28 Z1402 28),Z2242,Z2896⟩,⟨⟨Z778,Z3943,Z778,Z778⟩,(R Z1603 u96 96),Z2385,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3410,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u92 92),Z4037,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1911 37),Z2632⟩,⟨⟨Z429,Z3708,Z429,Z429⟩,⟨Z1205,Z4132,Z1205,Z1205⟩,(R u121 Z2109 121),Z2796⟩,⟨⟨(R Z639 u5 5),Z3879,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1458 21),(R u37 Z2287 37),(R u57 Z2920 57)⟩,⟨⟨Z805,Z3962,Z805,Z805⟩,(R u101 (R u65 Z1703 65) 101),Z2409,Z3183⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3460,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1073 85),Z4056,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1960 37),Z2658⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,⟨(R u121 Z1274 121),Z4148,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2164 u122 122),Z2837⟩,⟨⟨Z683,Z3908,Z683,Z683⟩,(R u32 Z1511 32),Z2336,(R u57 Z2947 57)⟩,⟨⟨Z883,Z3982,Z883,Z883⟩,Z1763,Z2437,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3301,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4006,Z954,Z954⟩,(R u100 Z1854 100),Z2562⟩,⟨⟨(R Z323 u5 5),Z3560,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1130 21),Z4093,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z2031,Z2691⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,Z1379,(R Z2220 u123 123),Z2878⟩,⟨⟨Z757,(R Z3931 u76 76),Z757,Z757⟩,(R u32 Z1560 32),Z2367,(R u28 Z3062 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,Z4024,Z990,Z990⟩,(R u101 Z1891 101),Z2601⟩,⟨⟨Z400,Z3645,Z400,Z400⟩,⟨(R u85 Z1169 85),Z4120,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2061,Z2768⟩,⟨⟨(R Z559 u76 76),Z3861,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u32 (R u28 Z1406 28) 32),(R u100 Z2254 100),Z2905⟩,⟨⟨Z784,Z3950,Z784,Z784⟩,(R u32 (R u28 Z1611 28) 32),Z2389,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3425,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1052 21),Z4042,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1932 101),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z441 65),Z3715,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1221,Z4136,Z1221,Z1221⟩,Z2138,Z2803⟩,⟨⟨Z645,Z3883,Z645,Z645⟩,(R u85 Z1482 85),(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z3968,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,Z1732,Z2414,Z3199⟩⟩,⟨⟨⟨Z247,Z3496,Z247,Z247⟩,⟨(R u21 Z1079 21),Z4060,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u37 Z1970 37),Z2675⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨Z1294,Z4152,Z1294,Z1294⟩,(R Z2169 u122 122),Z2841⟩,⟨⟨Z697,Z3912,Z697,Z697⟩,(R u32 Z1516 32),Z2342,(R u57 Z2952 57)⟩,⟨⟨Z904,Z3986,Z904,Z904⟩,(R Z1787 u36 36),(R Z2459 u64 64),Z3241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3258 u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z923,Z3995,Z923,Z923⟩,(R u100 Z1799 100),Z2483⟩,⟨⟨Z284,Z3517,Z284,Z284⟩,⟨(R u21 Z1085 21),Z4081,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1987 101),Z2680⟩,⟨⟨Z492,Z3778,Z492,Z492⟩,⟨Z1320,Z4157,Z1320,Z1320⟩,Z2188,Z2855⟩,⟨⟨Z718,(R Z3918 u76 76),Z718,Z718⟩,Z1533,Z2348,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3314 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z4011,Z969,Z969⟩,(R u100 Z1865 100),Z2577⟩,⟨⟨(R Z352 u69 69),Z3613,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1142 21),Z4098,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2045,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z530,Z3829,Z530,Z530⟩,(R (R Z1391 u92 92) u123 123),Z2226,(R Z2885 u64 64)⟩,⟨⟨Z771,(R Z3936 u76 76),Z771,Z771⟩,Z1591,Z2372,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,(R u101 (R Z1904 u69 69) 101),Z2616⟩,⟨⟨Z405,Z3665,Z405,Z405⟩,⟨(R u32 Z1190 32),Z4125,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u57 Z2076 57),Z2778⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,(R u32 (R u28 Z1411 28) 32),(R u100 Z2263 100),Z2910⟩,⟨⟨(R u32 Z791 32),Z3955,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1659,Z2395,Z3155⟩⟩,⟨⟨⟨Z139,Z3439,Z139,Z139⟩,⟨(R u85 Z1061 85),Z4047,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1937 101),Z2647⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨Z1235,Z4141,Z1235,Z1235⟩,Z2143,Z2813⟩,⟨⟨Z656,Z3897,Z656,Z656⟩,Z1496,(R u101 Z2320 101),(R u121 Z2939 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3974,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u100 Z1751 100),Z2420,(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z3999,Z927,Z927⟩,Z1817,Z2488⟩,⟨⟨Z292,Z3524,Z292,Z292⟩,⟨(R u85 Z1106 85),Z4085,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1999 101),Z2684⟩,⟨⟨Z504,Z3786,Z504,Z504⟩,⟨(R (R Z1338 u92 92) u122 122),Z4161,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2194,Z2860⟩,⟨⟨Z723,(R Z3922 u76 76),Z723,Z723⟩,Z1545,Z2356,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,Z4015,Z979,Z979⟩,(R u100 Z1869 100),(R Z2589 u122 122)⟩,⟨⟨Z363,Z3617,Z363,Z363⟩,⟨(R u85 Z1156 85),Z4102,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u100 Z2050 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z550,Z3835,Z550,Z550⟩,(R u32 (R u28 Z1399 28) 32),Z2233,Z2889⟩,⟨⟨Z775,Z3940,Z775,Z775⟩,Z1597,Z2379,Z3105⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u92 92),Z4033,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1908 37),Z2624⟩,⟨⟨(R u1 Z414 1),Z3689,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1197 32),Z4129,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 Z2100 121),Z2793⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,Z1447,(R u37 Z2278 37),(R u57 Z2916 57)⟩,⟨⟨Z795,Z3959,Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),Z2401,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3452,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u85 Z1066 85),Z4052,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1941 101),Z2652⟩,⟨⟨Z466,Z3746,Z466,Z466⟩,⟨(R u121 Z1265 121),Z4145,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2154,Z2824⟩,⟨⟨Z671,Z3902,Z671,Z671⟩,(R u32 Z1504 32),Z2332,(R u121 Z2943 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3979,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1755,Z2430,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3295,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z4003,Z934,Z934⟩,(R u100 Z1849 100),Z2541⟩,⟨⟨Z308,Z3550,Z308,Z308⟩,⟨(R u85 Z1111 85),Z4089,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z2019,Z2688⟩,⟨⟨(R Z509 u76 76),Z3810,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u28 Z1347 28),Z4165,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2205,Z2871⟩,⟨⟨Z748,(R Z3927 u76 76),Z748,Z748⟩,(R Z1550 u96 96),Z2362,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,Z4020,Z985,Z985⟩,(R u37 (R Z1888 u5 5) 37),Z2594⟩,⟨⟨Z387,Z3632,Z387,Z387⟩,⟨(R u85 Z1166 85),Z4117,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u100 Z2055 100),Z2765⟩,⟨⟨Z556,Z3858,Z556,Z556⟩,(R u28 Z1403 28),Z2250,Z2899⟩,⟨⟨Z779,Z3944,Z779,Z779⟩,(R u32 (R u28 Z1607 28) 32),Z2386,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u92 92),Z4039,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1912 37),Z2633⟩,⟨⟨(R u65 Z434 65),Z3710,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1214,Z4133,Z1214,Z1214⟩,Z2112,Z2797⟩,⟨⟨(R Z642 u5 5),Z3880,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1467 21),(R u37 Z2291 37),(R u57 Z2921 57)⟩,⟨⟨Z807,Z3963,Z807,Z807⟩,(R u101 (R u65 Z1704 65) 101),Z2411,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z179,Z3467,Z179,Z179⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4057,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1961 37),Z2660⟩,⟨⟨Z475,Z3758,Z475,Z475⟩,⟨(R u121 Z1277 121),Z4149,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2166 u122 122),Z2838⟩,⟨⟨Z684,Z3909,Z684,Z684⟩,(R u32 Z1513 32),Z2339,(R u57 Z2948 57)⟩,⟨⟨Z899,Z3983,Z899,Z899⟩,Z1765,Z2444,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3302,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z956,Z4007,Z956,Z956⟩,(R u100 Z1858 100),Z2563⟩,⟨⟨Z331,Z3564,Z331,Z331⟩,⟨(R u21 Z1131 21),Z4094,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R Z2034 u36 36),(R u100 Z2692 100)⟩,⟨⟨Z521,Z3825,Z521,Z521⟩,Z1381,(R Z2221 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z761,(R Z3932 u76 76),Z761,Z761⟩,(R u32 Z1561 32),Z2368,(R u28 Z3072 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z991 28),Z4025,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u101 Z1894 101),Z2604⟩,⟨⟨Z401,Z3649,Z401,Z401⟩,⟨(R u85 Z1170 85),Z4121,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2064,Z2770⟩,⟨⟨(R Z560 u76 76),Z3862,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u32 (R u28 Z1407 28) 32),Z2255,Z2906⟩,⟨⟨(R u32 Z785 32),Z3951,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u32 (R u28 Z1612 28) 32),Z2390,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1053 21),Z4043,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u101 Z1933 101),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z443 65),Z3716,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1227,Z4137,Z1227,Z1227⟩,Z2139,Z2804⟩,⟨⟨Z647,Z3884,Z647,Z647⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z826 u76 76) u96 96),Z3970,(R (R Z826 u76 76) u96 96),(R (R Z826 u76 76) u96 96)⟩,(R Z1734 u36 36),Z2415,Z3200⟩⟩,⟨⟨⟨Z258,Z3501,Z258,Z258⟩,⟨(R u21 Z1080 21),Z4061,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1971 37),(R u100 Z2676 100)⟩,⟨⟨Z479,Z3763,Z479,Z479⟩,⟨(R u28 Z1300 28),Z4153,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2170,Z2842⟩,⟨⟨Z703,Z3914,Z703,Z703⟩,Z1518,Z2343,(R u57 Z2953 57)⟩,⟨⟨Z906,Z3989,Z906,Z906⟩,(R Z1788 u36 36),(R Z2460 u64 64),Z3246⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
