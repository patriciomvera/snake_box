import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 57349) (lf 52232909938719) (lf 136353669906516) (lf 57349)) (node (lf 8117288054694580748428) (lf 2072757) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1482805) (lf 3350935) (lf 1482805) (lf 1482805)) (node (lf 6241755205) (lf 1179664) (lf 6241755205) (lf 6241755205))) (node (node (lf 13356032135) (lf 6913040483) (lf 13356032135) (lf 13356032135)) (node (lf 123705863905425) (lf 8389615675) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819341499) (lf 3211601) (lf 12819341499) (lf 12819341499)) (node (lf 1744981) (lf 86871887822876) (lf 1744981) (lf 1744981))) (node (node (lf 46731190509573) (lf 136904835915945) (lf 46731190509573) (lf 46731190509573)) (node (lf 1384489) (lf 141304358969585) (lf 1384489) (lf 1384489)) (node (lf 851282596235411612) (lf 3506533) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14899937495) (lf 131951999451166) (lf 14899937495) (lf 14899937495))) (node (node (lf 84022336846697872777953286) (lf 13577312605488510992432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11611185293) (lf 3449251) (lf 11611185293) (lf 11611185293)) (node (lf 55531042086981) (lf 3506553) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810525) (lf 139650057355316) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1204359) (lf 123710025195735) (lf 139652339056726) (lf 1204359)) (node (lf 999903581619609754) (lf 8121147495) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1499191) (lf 3178821) (lf 1499191) (lf 1499191)) (node (lf 6375989319) (lf 92369177608216) (lf 6375989319) (lf 6375989319))) (node (node (lf 9887797121270329483268) (lf 13134568226422340206628) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10773132750418941878276) (lf 1711436586065559612) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 68723570860085) (lf 3490133) (lf 68723570860085) (lf 68723570860085)) (node (lf 12544200349672429731908) (lf 123155772080156) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 86321931657363) (lf 68727060930661) (lf 86321931657363) (lf 86321931657363)) (node (lf 1044931881915957384) (lf 141304224686305) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8523341871) (lf 3285391) (lf 8523341871) (lf 8523341871)) (node (lf 66526426882133) (lf 100066832859176) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 118757994471572) (lf 974899) (lf 118757994471572) (lf 118757994471572)) (node (lf 7449468967) (lf 3326229) (lf 7449468967) (lf 7449468967)) (node (lf 1630279) (lf 3375485) (lf 1630279) (lf 1630279)) (node (lf 68725987057693) (lf 136351656640566) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 10000343173) (lf 140202699612375) (lf 139653412798566) (lf 10000343173)) (node (lf 6509830175) (lf 8523800631) (lf 6509830175) (lf 6509830175)) (node (lf 450613) (lf 3227975) (lf 450613) (lf 450613)) (node (lf 16040714439) (lf 116558433779736) (lf 16040714439) (lf 16040714439))) (node (node (lf 3422740499) (lf 108203214782563847118798886) (lf 3422740499) (lf 3422740499)) (node (lf 1026915284316102788) (lf 2089087) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8389107757) (lf 3375457) (lf 8389107757) (lf 8389107757)) (node (lf 1761367) (lf 138548935098396) (lf 1761367) (lf 1761367))) (node (node (lf 99516071190661) (lf 139104396091597) (lf 99516071190661) (lf 99516071190661)) (node (lf 1532077) (lf 3187075) (lf 1532077) (lf 1532077)) (node (lf 105015642808479) (lf 3482023) (lf 105015642808479) (lf 105015642808479)) (node (lf 136903762043093) (lf 139649252048936) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 32437673631771) (lf 811091) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226767) (lf 3326231) (lf 12819226767) (lf 12819226767)) (node (lf 1468229558850871302) (lf 3473789) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1826911) (lf 1753174) (lf 1826911) (lf 1826911)))) (node (node (node (lf 4764917767) (lf 12986944728738600517664) (lf 139654620758136) (lf 4764917767)) (node (lf 123705863954589) (lf 1693419988264484952) (lf 123705863954589) (lf 123705863954589)) (node (lf 991285) (lf 3244363) (lf 991285) (lf 991285)) (node (lf 12396716465226540220432) (lf 131951596797976) (lf 12396716465226540220432) (lf 12396716465226540220432))) (node (node (lf 46731190509587) (lf 1908841) (lf 46731190509587) (lf 46731190509587)) (node (lf 10846928735012546469894) (lf 14093884496544365527102) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 103916399665309) (lf 3514795) (lf 103916399665309) (lf 103916399665309)) (node (lf 103367511432038939215151126) (lf 117658348077086) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 47830836387863) (lf 140203907735783) (lf 47830836387863) (lf 47830836387863)) (node (lf 3020201997) (lf 3260675) (lf 3020201997) (lf 3020201997)) (node (lf 4228358193) (lf 3375481) (lf 4228358193) (lf 4228358193)) (node (lf 136903762043033) (lf 117659824472116) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 102814874558611) (lf 2040021) (lf 102814874558611) (lf 102814874558611)) (node (lf 7583703087) (lf 3326247) (lf 7583703087) (lf 7583703087)) (node (lf 1794255) (lf 3383707) (lf 1794255) (lf 1794255)) (node (lf 53332690001951) (lf 1966192) (lf 53332690001951) (lf 53332690001951))))) (node (node (node (node (lf 155655) (lf 69825364418639) (lf 138552693194836) (lf 155655)) (node (lf 8117414157133615939732) (lf 1876149) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3557187621) (lf 3375425) (lf 3557187621) (lf 3557187621)) (node (lf 7315497029) (lf 136349106503696) (lf 7315497029) (lf 7315497029))) (node (node (lf 92919001325703) (lf 59930162520133) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351717) (lf 8523833403) (lf 1351717) (lf 1351717)) (node (lf 12819325083) (lf 3391829) (lf 12819325083) (lf 12819325083)) (node (lf 51133264076821) (lf 92369446043676) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 46732801187861) (lf 136904835899561) (lf 46732801187861) (lf 46732801187861)) (node (lf 128104447402121) (lf 141304358969569) (lf 128104447402121) (lf 128104447402121)) (node (lf 1564735) (lf 3359079) (lf 1564735) (lf 1564735)) (node (lf 14497276102) (lf 136350046027806) (lf 14497276102) (lf 14497276102))) (node (node (lf 1253401) (lf 13577312604388730732592) (lf 1253401) (lf 1253401)) (node (lf 12684992653) (lf 3383707) (lf 12684992653) (lf 12684992653)) (node (lf 55531042021381) (lf 3539321) (lf 55531042021381) (lf 55531042021381)) (node (lf 68725718605909) (lf 1490998) (lf 68725718605909) (lf 68725718605909)))) (node (node (node (lf 9798992004) (lf 123710025162959) (lf 136354475212896) (lf 9798992004)) (node (lf 999903581619609742) (lf 8121147479) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12752183462) (lf 3227973) (lf 12752183462) (lf 12752183462)) (node (lf 7449731143) (lf 98966247473176) (lf 7449731143) (lf 7449731143))) (node (node (lf 1204243) (lf 13134550210374361710628) (lf 1204243) (lf 1204243)) (node (lf 99517413531813) (lf 14020088513050138345532) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 3359063) (lf 68723570860061) (lf 68723570860061)) (node (lf 12544200349672429731860) (lf 125354795368476) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 99516071190675) (lf 68727060930637) (lf 99516071190675) (lf 99516071190675)) (node (lf 1044931881915941000) (lf 141303956250849) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8523341855) (lf 3375473) (lf 8523341855) (lf 8523341855)) (node (lf 48934106603545) (lf 1376296) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 118757524668552) (lf 1007715) (lf 118757524668552) (lf 118757524668552)) (node (lf 7449600047) (lf 3211543) (lf 7449600047) (lf 7449600047)) (node (lf 56630687948871) (lf 3391869) (lf 56630687948871) (lf 56630687948871)) (node (lf 68725718556749) (lf 138550679928886) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 11074117765) (lf 140202699579599) (lf 136355548954736) (lf 11074117765)) (node (lf 6509830173) (lf 7986798679) (lf 6509830173) (lf 6509830173)) (node (lf 991287) (lf 3293511) (lf 991287) (lf 991287)) (node (lf 62128917192783) (lf 123155503644696) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 10335977619) (lf 108203214755541699262988326) (lf 10335977619) (lf 10335977619)) (node (lf 1026919682631049348) (lf 14093884496544902529118) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8389107741) (lf 3408225) (lf 8389107741) (lf 8389107741)) (node (lf 52232775721031) (lf 139648446742556) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 99516339626117) (lf 1957999) (lf 99516339626117) (lf 99516339626117)) (node (lf 12483674284) (lf 3195139) (lf 12483674284) (lf 12483674284)) (node (lf 140200551833775) (lf 3359091) (lf 140200551833775) (lf 140200551833775)) (node (lf 119311441764505) (lf 100067638165556) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 50029859676187) (lf 13651140118577370775602) (lf 50029859676187) (lf 50029859676187)) (node (lf 16040583343) (lf 3522845) (lf 16040583343) (lf 16040583343)) (node (lf 117661570228358) (lf 3506557) (lf 117661570228358) (lf 117661570228358)) (node (lf 53332690034775) (lf 1835104) (lf 53332690034775) (lf 53332690034775)))) (node (node (node (lf 4765048839) (lf 12986944728738600452128) (lf 139654889193596) (lf 4765048839)) (node (lf 123705863954585) (lf 140754200363224) (lf 123705863954585) (lf 123705863954585)) (node (lf 991273) (lf 3293515) (lf 991273) (lf 991273)) (node (lf 132506252353743) (lf 136349643374616) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 46732801122323) (lf 62129454243941) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617059377319) (lf 14093884494345342271550) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021045) (lf 3391845) (lf 139100906021045) (lf 139100906021045)) (node (lf 103367511405016791359471638) (lf 123155906297886) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 47830433718279) (lf 1080995317645164718) (lf 47830433718279) (lf 47830433718279)) (node (lf 7315234853) (lf 3326211) (lf 7315234853) (lf 7315234853)) (node (lf 4228358177) (lf 3408249) (lf 4228358177) (lf 4228358177)) (node (lf 136904298930329) (lf 125356405981236) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 981886983952629915) (lf 2039989) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3288702993) (lf 3244331) (lf 3288702993) (lf 3288702993)) (node (lf 14631420108) (lf 3408255) (lf 14631420108) (lf 14631420108)) (node (lf 53332689936415) (lf 2031736) (lf 53332689936415) (lf 53332689936415))))) (node (node (node (node (lf 141838207991812) (lf 52232641437727) (lf 136353804124246) (lf 141838207991812)) (node (lf 8117414157133615890572) (lf 1745077) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3557072917) (lf 3522881) (lf 3557072917) (lf 3557072917)) (node (lf 5436465223) (lf 85772107743256) (lf 5436465223) (lf 5436465223))) (node (node (lf 92919001325701) (lf 55531981545509) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894341157) (lf 1711436586065690716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 3424597) (lf 1548349) (lf 1548349)) (node (lf 48933972254741) (lf 1277980) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 46732801122309) (lf 136905372803241) (lf 46732801122309) (lf 46732801122309)) (node (lf 1044931881915957412) (lf 141304358904033) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8523341883) (lf 3408231) (lf 8523341883) (lf 8523341883)) (node (lf 1777753) (lf 138549069316126) (lf 1777753) (lf 1777753))) (node (node (lf 18143619768341) (lf 1007735) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719399) (lf 3178765) (lf 3288719399) (lf 3288719399)) (node (lf 1459212463857246212) (lf 3187075) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68725987057749) (lf 116560447045686) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 2483200005) (lf 140202833862871) (lf 139653278580836) (lf 2483200005)) (node (lf 1318945) (lf 8523800679) (lf 1318945) (lf 1318945)) (node (lf 1556663) (lf 3342661) (lf 1556663) (lf 1556663)) (node (lf 14027448519) (lf 100065759117336) (lf 14027448519) (lf 14027448519))) (node (node (lf 1543675923) (lf 61029808365639) (lf 1543675923) (lf 1543675923)) (node (lf 99517145063557) (lf 1711436585126035516) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 3424599) (lf 4094074909) (lf 4094074909)) (node (lf 12544182333624451366932) (lf 126454307012636) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 99516339626131) (lf 68726792429645) (lf 99516339626131) (lf 99516339626131)) (node (lf 163831125229612) (lf 1157563659344281824) (lf 163831125229612) (lf 163831125229612)) (node (lf 105015911309471) (lf 3408241) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526963769431) (lf 123156577386536) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 118757994471560) (lf 1007699) (lf 118757994471560) (lf 118757994471560)) (node (lf 12819226791) (lf 3227927) (lf 12819226791) (lf 12819226791)) (node (lf 56630687883271) (lf 3416479) (lf 56630687883271) (lf 56630687883271)) (node (lf 68725718556701) (lf 139650191573046) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 1105927) (lf 122609976598687) (lf 139654083887216) (lf 1105927)) (node (lf 6509830161) (lf 7986667575) (lf 6509830161) (lf 6509830161)) (node (lf 434217) (lf 3162443) (lf 434217) (lf 434217)) (node (lf 62128917192781) (lf 125354526933016) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1220629) (lf 130857454854310) (lf 1220629) (lf 1220629)) (node (lf 1368103) (lf 14093884496544902529086) (lf 1368103) (lf 1368103)) (node (lf 68723570810925) (lf 3473761) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232641372183) (lf 100066161770526) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 7822230220957683957892) (lf 69826572574823) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1417261) (lf 3227907) (lf 1417261) (lf 1417261)) (node (lf 140200551833759) (lf 3391859) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904298930391) (lf 1474612) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 87421711769747) (lf 2072825) (lf 87421711769747) (lf 87421711769747)) (node (lf 1450033) (lf 3326245) (lf 1450033) (lf 1450033)) (node (lf 126457663250566) (lf 3539325) (lf 126457663250566) (lf 126457663250566)) (node (lf 53332690001999) (lf 1867876) (lf 53332690001999) (lf 53332690001999)))) (node (node (node (lf 11208302727) (lf 12986944727638820388896) (lf 11208302727) (lf 11208302727)) (node (lf 88521223381137) (lf 8523849851) (lf 88521223381137) (lf 88521223381137)) (node (lf 991257) (lf 3342667) (lf 991257) (lf 991257)) (node (lf 132506252353741) (lf 138548666662936) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 46731190542357) (lf 66527500755045) (lf 46731190542357) (lf 46731190542357)) (node (lf 100616656707719) (lf 140754603065566) (lf 100616656707719) (lf 100616656707719)) (node (lf 103915996946589) (lf 3424613) (lf 103915996946589) (lf 103915996946589)) (node (lf 103367511432038389123694614) (lf 125354929586206) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 47830836371463) (lf 1974385) (lf 47830836371463) (lf 47830836371463)) (node (lf 11879686309) (lf 3350935) (lf 11879686309) (lf 11879686309)) (node (lf 516129) (lf 3424633) (lf 516129) (lf 516129)) (node (lf 1117015867454570708) (lf 126455917625396) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 85837127663781805736280084) (lf 2072805) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7583703057) (lf 3309867) (lf 7583703057) (lf 7583703057)) (node (lf 5436448837) (lf 3441023) (lf 5436448837) (lf 5436448837)) (node (lf 69825498701855) (lf 2064508) (lf 69825498701855) (lf 69825498701855))))) (node (node (node (node (lf 1106053) (lf 69825364418591) (lf 138552827412566) (lf 1106053)) (node (lf 999887088878043278) (lf 8523817079) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 103366241058964) (lf 3547567) (lf 103366241058964) (lf 103366241058964)) (node (lf 7449747535) (lf 86871619387416) (lf 7449747535) (lf 7449747535))) (node (node (lf 92919001391241) (lf 13134568226422340206660) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894275589) (lf 1711436586065690684) (lf 55528894275589) (lf 55528894275589)) (node (lf 8389107771) (lf 3473749) (lf 8389107771) (lf 8389107771)) (node (lf 51132995510293) (lf 116558702215196) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 83417800140907063963435012) (lf 1117024664621465828) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1044928033423917192) (lf 141304224751857) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8523341879) (lf 3457383) (lf 8523341879) (lf 8523341879)) (node (lf 53332287348821) (lf 139648580960286) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 87971199090824) (lf 974947) (lf 87971199090824) (lf 87971199090824)) (node (lf 7449485359) (lf 3178773) (lf 7449485359) (lf 7449485359)) (node (lf 1459221259950268420) (lf 3219847) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 53332555767837) (lf 123157516910646) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 4630683653) (lf 123710025162911) (lf 136354877866086) (lf 4630683653)) (node (lf 2214846493) (lf 8523800663) (lf 2214846493) (lf 2214846493)) (node (lf 1499302) (lf 3211591) (lf 1499302) (lf 1499302)) (node (lf 14966972615) (lf 1245208) (lf 14966972615) (lf 14966972615))) (node (node (lf 3422724115) (lf 108203214782563847118798918) (lf 3422724115) (lf 3422724115)) (node (lf 99517413499013) (lf 1153060608667254972) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 3318163) (lf 8389107765) (lf 8389107765)) (node (lf 12544200348022960848916) (lf 136349911810076) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 99516339658901) (lf 68726792429613) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433773) (lf 3162371) (lf 1433773) (lf 1433773)) (node (lf 140200551866551) (lf 3457393) (lf 140200551866551) (lf 140200551866551)) (node (lf 66526963769429) (lf 138549740404776) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 17044376608787) (lf 1007667) (lf 17044376608787) (lf 17044376608787)) (node (lf 11745419407) (lf 3277079) (lf 11745419407) (lf 11745419407)) (node (lf 1468220762757849094) (lf 3441021) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 139103322218701) (lf 1736788) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 2617434119) (lf 1843297) (lf 138555109113976) (lf 2617434119)) (node (lf 88521357631641) (lf 2039929) (lf 88521357631641) (lf 88521357631641)) (node (lf 434201) (lf 3195211) (lf 434201) (lf 434201)) (node (lf 62128917192721) (lf 126454038577176) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 46730922074131) (lf 127558852591782) (lf 46730922074131) (lf 46730922074131)) (node (lf 56628003266567) (lf 14093884496544902398014) (lf 56628003266567) (lf 56628003266567)) (node (lf 68723570810909) (lf 3490145) (lf 68723570810909) (lf 68723570810909)) (node (lf 103367511432038939215151174) (lf 1294366) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 47830433718291) (lf 62129856897103) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (node (lf 1144019321196232862) (lf 3252619) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709622509721) (lf 116560312827956) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 102815008792731) (lf 2040037) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719377) (lf 3211559) (lf 3288719377) (lf 3288719377)) (node (lf 181425459019852) (lf 3359103) (lf 181425459019852) (lf 181425459019852)) (node (lf 69825498701911) (lf 1884262) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 13355786375) (lf 9445746397716005191888) (lf 13355786375) (lf 13355786375)) (node (lf 123705863938201) (lf 8389615707) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341811) (lf 3178833) (lf 4228341811) (lf 4228341811)) (node (lf 5839167571) (lf 139648178307096) (lf 5839167571) (lf 5839167571))) (node (node (lf 46730922074117) (lf 66528037642343) (lf 46730922074117) (lf 46730922074117)) (node (lf 127005875314855) (lf 140754602934462) (lf 127005875314855) (lf 127005875314855)) (node (lf 139100905971885) (lf 3457381) (lf 139100905971885) (lf 139100905971885)) (node (lf 122060287959238) (lf 126454441230366) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 47832447049751) (lf 13577312605488510992464) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 3416479) (lf 12685025453) (lf 12685025453)) (node (lf 1441185969645944864) (lf 3449251) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 6376104027) (lf 138550545711156) (lf 6376104027) (lf 6376104027))) (node (node (lf 85837127663781805736230924) (lf 2072789) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11289668611578937106450) (lf 3309875) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 6241787981) (lf 3473791) (lf 6241787981) (lf 6241787981)) (node (lf 69825364451415) (lf 2080894) (lf 69825364451415) (lf 69825364451415))))))
set_option maxRecDepth 65536 in
private def p2714885 : Prog := (q (q (q (q (q (q (q (q (w 0x41a20ec1cf07dd 0x2be02980af027a 0x107e02980ad020d 0x6e2210c29d056d) (w 0xdb419d4423833e 0x109e10981be884b 0xdaa214c3790655 0x10b6199842b86da)) (q (w 0xdda15ac2550569 0x10c61b4842f86f2 0x10ac1a64433856e 0x8ba12fc25f054a) (w 0x76c1f9434d8442 0xd6221ac38f07f6 0xcc221bc37706f2 0x10ee1bb843986f2))) (q (q (w 0xd4e171835304e5 0xc8a0aac1550219 0x10fe199843d86da 0x6dc21cc4390655) (w 0xcde19c83368883 0x702221c35f0649 0x2ac0694445841e 0x51e0a382b6888f)) (q (w 0x182181c3790605 0x25c04342eb85d6 0x9d413f8400810f 0xa0413f83d68893) (w 0xbf4197831a87af 0x43a225c0cd02ee 0x9ec1ea444d817a 0x41a228c3fb089f)))) (q (q (q (w 0xd5c17644538156 0xbc616e82f085db 0xc9a128c251055d 0x42a157c33f06a2) (w 0x53c06940bb8176 0xc0e1818376829f 0xeea193c3390651 0xd6a194c09f012e)) (q (w 0xde41a14339887a 0xdde0f7821e8687 0x43a17ec2fd0199 0xce414c4379817e) (w 0x11560f4807e8777 0x51a22bc35f06dd 0x51e14e82910862 0x116613d811507a9))) (q (q (w 0xf8a22dc0490015 0xf2c05f845d8222 0x116622c827b07aa 0xbec22fc35705a9) (w 0x4fc0694461800a 0x117c18c413b8276 0xaa209fc177000a 0xd5c18c442d885a)) (q (w 0xa3c0fb81b688bf 0x119621d82b688c7 0xc5216dc2dd05b5 0xb760bb82e506ca) (w 0xcec0d48271044d 0xda2138c2df0646 0x56c21042e58852 0xda41be82190552))))) (q (q (q (q (w 0xcb417182e10662 0x67c14781b70656 0xa920adc1e5053a 0x110410c42e3853a) (w 0xcb621682188657 0xdba198c4390431 0xb54002433b8886 0xc940d542d585ae)) (q (w 0x7dc0ad42d785c2 0xfd412483f882b7 0xc960c182a485c3 0x3321bec16307e9) (w 0xbec066442d88c2 0xbee1358226819b 0x34a18cc31902ed 0xaa209cc13d0272))) (q (q (w 0xc8c1b581a904da 0xd441a742df85be 0x87413183350647 0xd3e0518106866b) (w 0x121b5c26f056d 0x118a167c2d1059e 0x55a168c1f70662 0xfb203cc07500f2)) (q (w 0x52c15b43318222 0x118612482a48883 0x9e41f7446386e6 0x1106103844088cf) (w 0x6aa234c2550565 0x3440ab446b83da 0x115c19e40cf819e 0x86010810e88db)))) (q (q (q (w 0x89a19ec35f0679 0x1cc03e42af855e 0xd1e1a8834686bf 0xcfa153c249054d) (w 0x44034433f86a2 0x115c1ae401180da 0xd4614e82990552 0xa621aec42906b1)) (q (w 0xd740dc4437886e 0xd760e4819f0532 0x10de14384370841 0xce614c83390355) (w 0xd7222bc01f046d 0xb6c002435d8516 0x55e090815685b7 0x43a0a7c153029d))) (q (q (w 0xaea076c10d01da 0xc0e12a815f0606 0x11aa237c2210461 0xeee0cf81c90776) (w 0xfea238c20d0381 0xd3a239c27b0236 0xa2c1dd434f824a 0xc1618383048777)) (q (w 0x54408580ef0115 0x3be0a7810c8117 0xaa2085c2210465 0x10c2354475853a) (w 0x45423983d48087 0x110614e844088d7 0x11ce1fe81330749 0x59c0bb845f0615)))))) (q (q (q (q (q (w 0x4c07080b08617 0x2c614682b48027 0x1102070c287056d 0xa1c1a842b7851e) (w 0x56e0e3815a86a3 0x12181c28d0605 0xb6400242d385a6 0x3fe17f80fe800b)) (q (w 0x5da16cc31502ed 0xc6c0bb42ff862e 0x5de18e8176862b 0x9ce1b6835504e5) (w 0xb62179c30705e5 0xd9c16942d986ca 0xbfe1b382fe85a7 0x12183c3570621))) (q (q (w 0xcbc18940058692 0xc4e19783148623 0xbe217ac30105e9 0xc0417442f98602) (w 0x44c08c83d285d3 0x81410083128603 0xa2c0e48422862b 0x66e0cd821e862f)) (q (w 0x2120b2c30902c9 0xa92009c1070026 0x1094215822904d6 0x88412a822e810b) (w 0xc7614e82a68637 0x4ac150c2a10551 0x66416c831e8257 0xcbe1108272863f)))) (q (q (q (w 0x9c6126816104e1 0xa92093c1270541 0xa86126817d05f6 0x11ba17dc0190465) (w 0xbea072c0e701ca 0xa8c0704017802e 0x88400b40e1828a 0x42a073c289002f)) (q (w 0x8841a9410b8512 0x4c6098842c8547 0xae217dc14f057d 0x89a15cc2bb04ca) (w 0x96415e42bb88da 0xd2614e832c84b3 0xfaa1aac1e90431 0x10fc0d5435783ca))) (q (q (w 0x3cc12d43658432 0xaca079c2bf057a 0xaca12dc2190876 0x6c0b742bd853a) (w 0x61c0c2822e8037 0x2a606d80a882df 0xd8206dc4590469 0x4741c44185866e)) (q (w 0x7240cf8338830f 0x6bc13682aa857f 0xd0419f832706e2 0x7422b41af844e) (w 0x92415d82ac803b 0x10e40dc426d825e 0xb0414d41b98432 0x98e0cb82628557))))) (q (q (q (q (w 0xcd2014c2dd0051 0x5d20cbc0fd032e 0xaee0e181c1031e 0x59a02fc05f062d) (w 0x98216ec2cf0612 0x86207ac25301ea 0xa34234430988ca 0x88411d8228862f)) (q (w 0x7040c781c2866b 0x7460e881c0831f 0x74219cc1d50889 0x24410c41d18426) (w 0xcfe02580328427 0xd0616582450535 0xdcc1b3c12f0559 0x7e00f81c286db))) (q (q (w 0x8bc11980e90171 0x79414e825a8173 0xec02282da81d3 0xb7e0f282de84b7) (w 0x8621c4c12101a5 0x77403441cd839a 0x8d40c8817283bb 0x646011806682e7)) (q (w 0x39a085c23d0215 0x8ec18d40e7847a 0xaee00482ba8637 0xf2a15fc28b057d) (w 0xa3418d43d38236 0x9c60f582708637 0xf120bfc17f0541 0xa861f5841b02aa)))) (q (q (q (w 0x61614c81850439 0x26004800700a9 0x6a202ac16b027d 0x10ac21e81eb064a) (w 0xaa40078130827f 0x10ac21e81ab0352 0xb3c17380468263 0xb9e0258068859f)) (q (w 0xc960fe81f90811 0xc941dc81f7078d 0x3c40718388864b 0x22404380810106) (w 0x21e134836a8103 0x112c19080fb0331 0x9d41fe408985fe 0x7f421083fb01c7))) (q (q (w 0xf2a078c1190296 0x90406d40fb822a 0xfa41bc80fa81b7 0x36c1fb4199881e) (w 0xa3414382910332 0x7f415c825301e2 0xe4206dc0fb0296 0x11d407140f184f2)) (q (w 0x7f60f283ee8333 0xdec215819901c6 0x5da06dc0db04f2 0x36c1fd419984b6) (w 0x24c1aa40db8232 0x9a616982ea84a7 0x84a143c02d059d 0xc1c0b8429183ca))))))) (q (q (q (q (q (q (w 0x9240d742b98632 0xad20d7c13703da 0x11ac1e542b5853a 0xc8602781dc85d7) (w 0xa9c13081590161 0xd1c215834b06fe 0x95412483450686 0x19415f40b1853a)) (q (w 0x16c16d406586ba 0xa7418b405780ae 0x5240a282fc80b7 0x4fe0cf813e828b) (w 0x7020acc1d70381 0x6414341d383a6 0x47e08f80fe850f 0x80c14e813f02ed))) (q (q (w 0xa8c0b8434583fe 0xc6416d83070062 0xaf414e818b02ee 0xeda151c019085e) (w 0xd1e1f1830782aa 0xe72009c13d0025 0x5541e0434b8502 0x47c0c5831286ab)) (q (w 0x21e13780870566 0x47e0f581e30631 0x6a40db800f050d 0xd6c1ac843d0852) (w 0x67c145829906ba 0x24413441eb8392 0xa1e04d83a084df 0x6ea019c0790065)))) (q (q (q (w 0xbbc0c4820500c2 0x67c12d800502ee 0x872002c03b008a 0xb6c049817702fa) (w 0xf4a03cc00f059e 0xb4134417d8182 0xace007830a843b 0x216042834f0559)) (q (w 0x61a167c34b0715 0x5b416a418782fa 0xc640dd80410072 0x10f413884290356) (w 0xa2c0cf835b06b2 0x10ac04242718392 0x6660cc81aa810b 0x92414c808506b5))) (q (q (w 0xbbe08e8386810b 0xc1c18cc11307c5 0x44c1c6434b83f2 0x44c1f6434f823a) (w 0x39c03c436b8696 0x10441d9803904e2 0x10340ee8379012e 0xf441cf83250506)) (q (w 0x68408082a10696 0x85c0be82970362 0xd0c15f803503f2 0x6a41b0833706b2) (w 0xa641ad843d033e 0x7cc08e81c90516 0xe61b5810903ea 0xe41a5811907c1))))) (q (q (q (q (w 0x1e608e839c8073 0x3ba0eec11d071d 0x2bc17d41f58156 0xac04f81910016) (w 0x40401a8047074a 0x9641fb419180c6 0xfe4162819104e2 0x6d40bb82e907e6)) (q (w 0x3c01c81f10312 0x67c0ee83d30352 0x21414c835b087a 0xa2c0e482bf006a) (w 0x42c1fb40398632 0xe41bc810f016a 0xa641e983590686 0xffc14581c90632))) (q (q (w 0xef410282b28073 0xa0c01c840d02aa 0xa641ad843d0352 0xafc0e4819f0516) (w 0xa0c1fa40398632 0x6a401c8161010b 0xa2c14c835b087a 0xffa01cc1c9033e)) (q (w 0x42401c8201068e 0x4741c540398632 0x46401c83d4816b 0x884115403987fa) (w 0xe614080388217 0x62619482870751 0xe608c803907a9 0xe4a0c8c11d0709)))) (q (q (q (w 0xa0c0094201823a 0x7d60fa81068027 0x4f409c814f0175 0x1134005413d83ea) (w 0x114a0fac04d00a6 0x53e0a9814f0272 0xf4c0c881f50279 0x54e01c831903da)) (q (w 0xe940c8c04f0279 0x7b41e9815303eb 0xb3a01cc3190072 0xa041fe4153823a) (w 0x4641ea8039040b 0x5440a680d28073 0x2e611080b8829b 0x9ba01cc03907fd))) (q (q (w 0x734007801900ca 0x10a419b81a9036e 0xd641b0802d087a 0xa641ae82bf06b6) (w 0x1960e4828b033e 0xe403281e502a5 0x546022821c80cb 0x7aa032c11900c9)) (q (w 0x67c0d581cd0126 0x44c03241538392 0xb7417b80b880cb 0x4640a941cd85a6) (w 0xd8419b835b087a 0x54e14581c90532 0xfac1d8819107bd 0xa041ea4191879e)))))) (q (q (q (q (q (w 0x5f4089819104b3 0x18c0a981e703ca 0x19608c803900ca 0xe82040c0750101) (w 0x7ac02c83b5027a 0x54e15f803506ba 0x57a03cc28100f1 0xe541cb808f01ca)) (q (w 0x33401e8133043a 0xde406a81530286 0x3bc1418155021a 0xc140c38127069e) (w 0xb541a1842b06c6 0xd6421481b70032 0x67c0d4800f005a 0xa641ad843d057e))) (q (q (w 0xe41ae81c90516 0x1641ce403d80f2 0x1641d040cd878a 0x554086814f070a) (w 0x3561ae8187069e 0x13602680530015 0x1341d04053870a 0x43c05e805300b2)) (q (w 0x61c06a83e302aa 0x332026c1ed06ba 0x1341a781550502 0x2d401c803d06ba) (w 0xde41fb403d8226 0x44c1f183d3009b 0x60c14f817702d6 0x4cc16d82ad0552)))) (q (q (q (w 0x6a401681eb0082 0x10ac21e80630356 0x10a40db801906b6 0xa2c0e4829906b2) (w 0xf9a020c35d033e 0xc84194805f027a 0x6841e683a9009e 0xf8a02cc2970362)) (q (w 0x27c009405f83ea 0xf241d180ef009e 0x7b40f0817d00be 0x10a40be80590226) (w 0xa2c0e4829906b2 0x8141ea804103da 0xf5401e803900ca 0x8941a940138232))) (q (q (w 0x4e00983fe8073 0xf60e480570689 0x2bc09c814d0175 0x7dc1004041883e) (w 0xfc16d40598026 0xbc07f4037806e 0x49c171822306a6 0xa7400781a70616)) (q (w 0x1041c2400f8626 0x1041d2405f8016 0x3c0d481ed0016 0x7fc0e4828b033e) (w 0x3405440418406 0xe5c110822b044e 0x22c09c4065872a 0xeb403a80990106))))) (q (q (q (q (w 0xdc00a816d0082 0x6a40f081ed00ca 0xd640be819f001e 0x7c42158425087a) (w 0x4fc02c820303fe 0xd6c1a282f5053a 0x72414580130532 0x561e983790506)) (q (w 0xb6c015844d00bd 0xe541cb816302da 0xeec08e83790506 0xf4c21e8015035a) (w 0xd6421481bb068a 0x4c14c835b033e 0xbbc1a781c90516 0x5603c8013040e))) (q (q (w 0xd1400782f500c9 0x10941ac817d033e 0x4fc10181ff0856 0xa2c0e4829906b6) (w 0xf2015c013053a 0xa641ad802b007e 0xa0c009828b0392 0xf4c1a7801506f2)) (q (w 0xe5c07380b88057 0x1dc2234037872a 0x22c09c8083020e 0xa0c1d583bd0132) (w 0xbe401b803d02c6 0x6b41dd81e1068a 0x5f40cf802b057e 0xd641a1835b087a)))) (q (q (q (w 0x7c414581c90532 0x6d402c8013040e 0xd3c00a83790506 0x56089807907a6) (w 0x4741c6844d00a5 0x44c03c80350776 0x3a00ac3d3002a 0x4fc215828b033e)) (q (w 0x5c2007c29d0392 0xe001802f065e 0x4006810b02e1 0xa0c1fa8003008e) (w 0x10a40dd8063084a 0x80c17f830f053a 0x4023400383fe 0x7b4001802d00c2))) (q (q (w 0xd640cf800f0352 0x80c0ff8207087a 0xbc4174829d027e 0xd6c00a8063068a) (w 0x72414580130532 0xedc040800a8003 0x19c0128023074a 0xafc1dd81e10312)) (q (w 0x81c0fb81f10002 0x81400a83d30026 0x8141dd83a48003 0x540008035009e) (w 0x47c09840018226 0x10dc030814905da 0x3841ad82b7053a 0x67c0db8019085e)))))))) (q (q (q (q (q (q (q (w 0x72414c83590852 0xe009835d0516 0xa0402683fd02d6 0x10a40cf81b707c6) (w 0xa2c0e4829906b2 0xf4c1ae802d00c6 0x78c151400d8002 0x6dc0428163040a)) (q (w 0x10a40cf828b0392 0x3415f81ad0302 0xd640cf835b087a 0xd7414581c90532) (w 0x15a006c0130002 0xc0f18177007e 0xb40d4829d027e 0xd6c21e819f035a))) (q (q (w 0xd740e4828b0532 0xde41cb40038026 0xaf40c58002801f 0x10a40cf81b7085e) (w 0x724009829906b2 0x3403c40038516 0xe0008003001b 0x5601681a70261)) (q (w 0x8b41398031010d 0x5415f81e30572 0xaf409f81490316 0x3841ad829d086e) (w 0x67c0db8019085e 0x72414c83590852 0x34009835d0516 0xf5408980010006)))) (q (q (q (w 0x5cc11b40018232 0x41fd40038482 0x4e1ea827b001b 0x560fc80910371) (w 0x41a015c2cb0535 0x2ca016c04f0272 0x32406e8003000e 0xabc0d44007818e)) (q (w 0xc9c1358462805f 0xc612481a9005e 0xc9c13583730549 0x9340b081a9005e) (w 0xde0ed8340805f 0xfa201ec1170735 0xc9c1b6403f8222 0xbf2020c04303da))) (q (q (w 0xc540e68233016e 0x3d411a40438366 0x68c0d2826c808f 0x124011800a80a7) (w 0x1b40088069074a 0x10410b82b70312 0x76c1ff819f0026 0xa9c1b4842f0492)) (q (w 0x1261fc8013025e 0x126024829d07fd 0xb2c02bc1170731 0xcd400740598026) (w 0xa9c1b7833d0492 0x6b2007c39f053a 0x3c08281030072 0xa9c1b4836f0886))))) (q (q (q (q (w 0x4441cf838d053a 0x164097819f022e 0x4c16582c30092 0x28c02380c4801f) (w 0xdc419e83230452 0xa9c12080bf06de 0x105420883ed0492 0x99c1478293052a)) (q (w 0xb2c161800f04ca 0x341fe8013025e 0xe608b8012801f 0xc5a007c00f07e9) (w 0xa3c12a834d0366 0xda41a1842f009a 0x11e14e83f9054e 0x4bc16582c307fe))) (q (q (w 0x3c1fa83fd08ba 0x43a007c013001a 0x2fc00140498186 0x16608b84348007) (w 0x3a02fc117073d 0xcb2007c00d04ee 0x18600a809104ca 0x19623a82e50845)) (q (w 0x19203ac11107cd 0xfb2032c1e503ee 0xfda03bc28f052a 0x7e403040798482) (w 0x20622e801280c3 0x4bc1f9806507fd 0xa4c1bc84108107 0x54416b4085851e)))) (q (q (q (w 0x36c23a801906de 0x794097819f02b6 0x20c1f983ff010f 0x18c0098109010a) (w 0x11d40a380868107 0x4bc19881f700ca 0x1dc0f280630026 0x3c009808300ea)) (q (w 0x20e04b806c80ef 0x7cc002816d07ed 0x110c0dd84230356 0xd9c1b4836f0852) (w 0x541bc83550492 0x42416080630026 0x67c1f981e5005e 0x2160fc8212800b))) (q (q (w 0x9a400b8155077d 0xcdc0d5803b010a 0xdbc1b983430886 0xc41b3816306d2) (w 0x141bc83f90492 0xb040318013033e 0xfd41f981e50212 0x14149804c800b)) (q (w 0x5e04a8196800b 0x3c03b80050101 0x45c1c94005801a 0x4bc04380648063) (w 0x18e08b838e809b 0x9dc1fe80050026 0x4441da4005801a 0x1de0e383f280cb)))))) (q (q (q (q (q (w 0x59a002c00f000a 0x96c1258249061a 0xb7c0d58367008a 0xccc02e843d0856) (w 0x67c0fc829100c2 0x10d2007c1e5025e 0x85c1a080390002 0x1240364061801a)) (q (w 0x1041d28049813e 0x67c0ed829b05c2 0x34009838f04ee 0xff40408061000a) (w 0xc00e80068083 0x45c0204003817e 0x90400140078026 0x10f40cc400384ee))) (q (q (w 0xcb4199816b053e 0x54042805d0656 0x5541db81f90122 0xa4c02683ff002b) (w 0x67c0d8800307ee 0x79409781090202 0x76147804c8007 0x10d40f2802f0005)) (q (w 0xa6c0098001033e 0xfd4002800d048a 0xffa001c00d04ee 0x3c00e83b702aa) (w 0x42400983f907e6 0x20401c80070006 0x90c14d400387fa 0x1172003c43507ea)))) (q (q (q (w 0x152007c12f008e 0x1740de401d82da 0x1bc021801d039a 0x8a406c807300e2) (w 0xd0c19e807f00fa 0xda41b782f30852 0xab40b0837d06ea 0xe940f6808f035e)) (q (w 0x4240aa83b70092 0x4bc1c780c1033e 0x884029824305c2 0xa4c00783ff07f2) (w 0x1c14d824500f2 0xfcc00980010396 0x7140e3800d000a 0xff4009845d0006))) (q (q (w 0x1607e82628007 0xa003c0fd0605 0x502001c00d04ea 0x8ec058400d8242) (w 0x4e14682b4801f 0xfea00ec19f06c9 0x71c1c9402f84ea 0xf4c01740398396)) (q (w 0xf6c11e83dc8083 0xde418040438232 0x4021802f0082 0x106140827d005e) (w 0x10e1fa823d07ed 0x11e1fc823f07ed 0xd32024c11907ad 0xa6a026c25702d6))))) (q (q (q (q (w 0x754238405383aa 0x1760eb847080ab 0x86a030c1370659 0x8540ba406f83f6) (w 0xf62038c1c10386 0x70402082810232 0x70413a840480f3 0xbaa03cc0790082)) (q (w 0x124224407f806e 0x10a024c20900f2 0xc7a03cc3790506 0x36a040c0f701f2) (w 0x6c1174085825e 0x7dc1a4401b8462 0x22e007831a810f 0x109a00ec1e50039))) (q (q (w 0x7a40304095831a 0xa4c0264061853a 0x760e3801c809b 0xf52040c0810111) (w 0x46408983e300f2 0xaa203cc00105d6 0x1182044c29f03be 0x9dc1704097853a)) (q (w 0x14e16180528133 0x3ca051c2d902c9 0x79c20140a982f2 0x2c61648376815f) (w 0x6aa054c2110151 0x7dc00e40b383ca 0x3ac00c842c803b 0x11418481350252)))) (q (q (q (w 0x21c07481b90076 0x7414782d1053a 0x660f2819f03ee 0x760f281e9074d) (w 0x113a01dc0fb07a9 0x9ec01d4045822e 0x21e097844e8077 0x44401d837907c5)) (q (w 0x67c0e380b28077 0x113a059c04107fa 0xa141ea403b8076 0x2de215831c816b) (w 0x85c14b80590681 0xa02cc27b07aa 0x14c1fa83f10476 0xfbc01d83f704ee))) (q (q (w 0x14e02c83f904f2 0x9e41f8800307dd 0x14e029823900aa 0xe5a02ac27707e9) (w 0x10c418e4059822e 0xdec05b83f48173 0xfdc1ff805b04ee 0xff40f880530076)) (q (w 0x9d41fe808707f2 0x21e08b845080b7 0xa5c02d8037071e 0xa5c043843480b7) (w 0x35c0a24087842e 0x4c19a82610622 0x10bc19e83230036 0xda41b7837102de))))))) (q (q (q (q (q (q (w 0x884146809704be 0x8ec1248255001e 0x5a4045400f853a 0xec1fb83f1037e) (w 0x8ec001827507fa 0x1141c7803707f2 0xffc01d83f700b6 0x1541f7808700a6)) (q (w 0x8ec136400384f2 0x7940d4401b8442 0x2c201bc19f038e 0x13c1ea4045833a) (w 0x14e05583d4809f 0xf5202dc10707a9 0x1441ea404b8096 0x21e14183d480a3))) (q (q (w 0xf52045c0ad07a9 0x4ec1ea40978272 0x2b619f83d48157 0x22058c2e707a9) (w 0xb41ea40098202 0x36080800c805b 0xff205bc1190169 0x2e400940bb8082)) (q (w 0xe00182ea8027 0x19a05cc275080d 0x7bc1284067806a 0x30e104817a8183) (w 0xf92062c119010d 0x2bc1d840c786ae 0x32c1e5401d803a 0x3261a883fe815f)))) (q (q (q (w 0xf2a01bc0370175 0xec15d40238046 0x7a415640cb83b2 0xb2406040cd826e) (w 0x13611d804c8183 0x2ea06ac03b01e5 0x9141e540198032 0x14e02983ca81af)) (q (w 0xf2a013c0270795 0x22c1e54025804a 0x2fe05f83ca8117 0xaa05ec0bd0795) (w 0xa6a06cc0d703b6 0x7941b340db81ae 0x1be0c9806e81bb 0x43a061c20b0185))) (q (q (w 0x9c03640bf817e 0x1a400f845a81c3 0x5d2008c01100da 0xec0e1801f8042) (w 0xaaa034c18f0043 0x2f408740e581ae 0x36e16380da817b 0x146028808b00b5)) (q (w 0x22e12780a50451 0x2a052c20b0335 0xfca011c023004a 0x46412c40e7883a) (w 0x2ba074c297059a 0x2c012805101be 0xb4123807b015a 0x2f40688053010e))))) (q (q (q (q (w 0xf8c0aa80ef01da 0x46407482970152 0xfbc00083f0804b 0x44c0ee8047004a) (w 0x5fc0fd80808003 0x4ac129808902be 0x1094215833707ea 0x21c1d28473060a)) (q (w 0xd8c1ad83610286 0x6140868053005a 0xa2407780ed0532 0x7941fb83e3068e) (w 0x97408c825907fa 0xd1a000c00101ce 0x10a000c0010122 0x7740898001018a))) (q (q (w 0x772000c3f307de 0x403c83f100ba 0x73c1f9400187de 0xb6011806c804b) (w 0x44c00080bf07c5 0x28a000c0b70236 0x2fc207404786be 0x2060ec806880f7)) (q (w 0x31a044c0cb0059 0x9e40fe40918222 0x1a404840a387f6 0x45c1ce827903b2) (w 0x24601783fb0146 0x83410f809501a9 0x24401840958586 0xc404080748063)))) (q (q (q (w 0x35c01540318122 0x52c009408183aa 0x9dc08b8387072a 0xce402c812f00ae) (w 0x252009c0810076 0x204009805f03aa 0x4c04f80888027 0xff401881d5022a)) (q (w 0x38a009c1e104ea 0x119c00183a903da 0xf4009c0910026 0x75c04f80108063) (w 0x244009840b0062 0x36067800c8023 0x11402480a502f5 0x43401f403d8592))) (q (q (w 0x83c06180c1001a 0x3615881d7007a 0x1ea01ec0a101c1 0x11ac01e8383000e) (w 0x75c096811107d2 0x52c04781f10826 0x340ac820f0786 0xc400883af03c2)) (q (w 0x1e04880130816 0x70c23580bf003d 0x82c08883e903ae 0x4c01880910816) (w 0x7b4200803103a6 0x441d78007082e 0x17420c40078026 0x4c2058031000e)))))) (q (q (q (q (q (w 0x1cc01440078122 0xff40078054801b 0xec1fb81b104ea 0x82007c3ff07f2) (w 0x4622e81d903a2 0x1bc22a800d00f9 0x27401a83b7074a 0x1b40358155011a)) (q (w 0xfbc0b0811107c6 0x1405383810022 0xc8c19b808b066a 0xdcc1f982f3067a) (w 0xc1ba836f06e2 0xb84097801b06ce 0x884007827507fa 0xfdc1fc83f50476))) (q (q (w 0xec00382770046 0x18c1fd80cb03b2 0x240354005822a 0x192003c08300e2) (w 0x1c1fe8331010a 0x36c011827900d2 0x45406581d90076 0x3640348074800f)) (q (w 0x1e08a800703b2 0x764003811501c9 0x161fd800500c6 0xff41d2806107fd) (w 0xffc00283f103ee 0x2603b8466800f 0x1042334007800e 0x1c1fd800507e2)))) (q (q (q (w 0xfc41f983a50126 0xfea003c3fb000a 0x7e4183400d84f2 0x10ac04c80cc801f) (w 0x24c0f482190666 0x654023401187f6 0xcd410d8105014e 0xd0c19e8337009a)) (q (w 0xda41b7837305e6 0xb8400d80cd06ea 0x55413b83b707ea 0x7a409b803b07ee) (w 0xfc4007809307f2 0x4403b83fb000a 0xe9408883e3001e 0x1c00283f107fa))) (q (q (w 0xfea003c3f3005e 0x1e00380038006 0xfba007c27f07f9 0xfec00280b90176) (w 0xec1fb400f801e 0x1541fd401187f6 0x27403380b28027 0xdbc1c08443004e)) (q (w 0x71c0f280dd002e 0x92411d83ef071e 0x3400380110026 0x45c1f883f3001e) (w 0xfba003c115000a 0x1c1fc400d801a 0xcec06e40038006 0x2ec0b0824d006e))))) (q (q (q (q (w 0x11d40ae8432800f 0x79414e81f70032 0xfc400680bb025e 0xfc414983f3000a) (w 0x3e00883ff000a 0xa4c088801507c5 0x7940cf803b07ee 0xfcc00380bb025e)) (q (w 0x141f8800d0026 0x18c03f83fb001e 0x3c2003c00307f6 0xfc41fd80070072) (w 0x7140158005022e 0xfec00180d7000e 0x3406c8008801b 0x141f8800307f6))) (q (q (w 0xe08c8115000e 0x2d2000c00107fd 0xc22740058006 0x260018086800f) (w 0x12a006c00300b5 0xc04b400f8006 0x4e00180aa8023 0x2c200ac0030159)) (q (w 0xc02740178006 0x6e00180528033 0xfea001c00300a1 0xc005401f800e) (w 0x8e00283ee8043 0x82013c31907f5 0x3b400c80330022 0x2f415881dd021a)))) (q (q (q (w 0x48c00d80d28023 0x2c0078015001a 0x7406440038006 0xc092801307fa) (w 0x43407680bf0086 0xac405e801103ba 0x9408d80090342 0xfec1f980270046)) (q (w 0x5c0164009800e 0x7a005c1d70136 0x55c001400d8632 0xe3c05e810d01da) (w 0xe23582b1001a 0xe001811d07f5 0x24235800b03b9 0x1c1f8800307f6))) (w 0xc03c83ee8007 0xfec0008005003e 0xe 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2714885 : (runProg 5 (evenMask 217) (s2714885,get4 s2714885 0) p2714885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h64 h75 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2395,Z4121,(R u1 Z3 1)⟩,⟨Z719,(R u122 (R u121 Z2979 121) 122),Z719,Z719⟩,⟨Z1288,Z3613,Z1288,Z1288⟩,⟨(R u37 Z1910 37),(R (R Z3906 u36 36) u100 100),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z2490 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z821,(R u57 Z3112 57),Z821,Z821⟩,⟨(R u85 Z1475 85),Z3690,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2117,Z3940,Z2117,Z2117⟩⟩,⟨⟨Z477,Z2682,Z477,Z477⟩,⟨Z989,Z3295,Z989,Z989⟩,⟨(R Z1547 u96 96),Z3782,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R (R Z2219 u75 75) u105 105) u123 123),Z3977,(R (R (R Z2219 u75 75) u105 105) u123 123),(R (R (R Z2219 u75 75) u105 105) u123 123)⟩⟩,⟨⟨Z533,(R Z2881 u64 64),Z533,Z533⟩,⟨(R u85 Z1108 85),Z3333,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1729,Z3863,Z1729,Z1729⟩,⟨Z2329,Z4049,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2409,Z4132,(R u65 Z25 65)⟩,⟨(R Z773 u75 75),(R u57 Z3001 57),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1341,Z3632,Z1341,Z1341⟩,⟨(R u37 Z1969 37),Z3922,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R Z270 u5 5),(R Z2563 u58 58),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z904 u17 17),(R (R Z3181 u58 58) u64 64),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1507,Z3713,Z1507,Z1507⟩,⟨(R Z2138 u58 58),Z3952,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨Z486,Z2764,Z486,Z486⟩,⟨(R Z1040 u92 92),Z3304,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u32 Z1562 32),Z3823,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2226,Z4018,Z2226,Z2226⟩⟩,⟨⟨(R (R Z614 u75 75) u92 92),(R u57 Z2922 57),(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,⟨(R u21 Z1142 21),Z3420,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1765,Z3873,Z1765,Z1765⟩,⟨Z2345,Z4062,Z2345,Z2345⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2420,Z4153,(R u65 Z63 65)⟩,⟨(R u32 Z787 32),(R u57 Z3012 57),(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3645,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u101 Z1996 101),Z3929,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u1 Z420 1),Z2616,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z932 u81 81),Z3211,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1515 32),Z3758,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2170,Z3959,Z2170,Z2170⟩⟩,⟨⟨Z499,Z2793,Z499,Z499⟩,⟨(R u85 Z1062 85),Z3318,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1596,Z3830,Z1596,Z1596⟩,⟨Z2252,Z4033,Z2252,Z2252⟩⟩,⟨⟨Z621,(R u57 Z2926 57),Z621,Z621⟩,⟨(R u85 Z1169 85),Z3430,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3877,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2382,(R (R Z4104 u36 36) u100 100),Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2458 u64 64),Z4166,(R u1 Z103 1)⟩,⟨Z807,(R (R Z3073 u58 58) u64 64),Z807,Z807⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3665,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2034 u36 36),Z3936,(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩,⟨⟨Z466,Z2647,Z466,Z466⟩,⟨(R Z957 u17 17),(R Z3235 u64 64),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1532,Z3763,Z1532,Z1532⟩,⟨Z2193,Z3971,Z2193,Z2193⟩⟩,⟨⟨Z519,Z2837,Z519,Z519⟩,⟨(R u21 Z1082 21),Z3323,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u32 Z1608 32),Z3858,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2259,Z4040,Z2259,Z2259⟩⟩,⟨⟨Z650,(R u122 (R u121 Z2975 121) 122),Z650,Z650⟩,⟨(R u32 Z1191 32),Z3506,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u101 Z1895 101),Z3881,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2389,(R (R Z4110 u36 36) u100 100),Z2389,Z2389⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2399,Z4122,(R u1 Z9 1)⟩,⟨Z720,(R u122 (R u121 Z2981 121) 122),Z720,Z720⟩,⟨(R u28 Z1290 28),Z3614,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u37 Z1911 37),Z3915,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z175,Z2547,Z175,Z175⟩,⟨Z883,(R u57 Z3118 57),Z883,Z883⟩,⟨(R u85 Z1487 85),Z3708,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2130,Z3943,Z2130,Z2130⟩⟩,⟨⟨Z478,Z2688,Z478,Z478⟩,⟨Z1025,Z3296,Z1025,Z1025⟩,⟨Z1553,Z3784,Z1553,Z1553⟩,⟨(R (R (R Z2220 u75 75) u105 105) u123 123),Z3978,(R (R (R Z2220 u75 75) u105 105) u123 123),(R (R (R Z2220 u75 75) u105 105) u123 123)⟩⟩,⟨⟨Z565,(R Z2885 u64 64),Z565,Z565⟩,⟨(R u85 Z1110 85),Z3341,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1732,Z3864,Z1732,Z1732⟩,⟨Z2335,(R (R Z4053 u36 36) u100 100),Z2335,Z2335⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2413,Z4138,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z775 u75 75),(R u57 Z3002 57),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),Z3635,(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R u37 Z1970 37),Z3923,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z406,(R Z2565 u58 58),Z406,Z406⟩,⟨Z920,(R Z3183 u58 58),Z920,Z920⟩,⟨Z1510,Z3716,Z1510,Z1510⟩,⟨(R Z2140 u58 58),Z3953,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩,⟨⟨Z488,Z2767,Z488,Z488⟩,⟨(R Z1041 u92 92),Z3307,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u32 Z1563 32),Z3826,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2227,(R (R Z4022 u36 36) u100 100),Z2227,Z2227⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),(R u57 Z2923 57),(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨(R u21 Z1144 21),Z3424,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1782,Z3874,Z1782,Z1782⟩,⟨Z2346,Z4063,Z2346,Z2346⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2425,Z4162,(R u65 Z67 65)⟩,⟨(R u32 Z793 32),(R u57 Z3013 57),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3649,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2019,Z3931,Z2019,Z2019⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z2618,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨(R Z934 u81 81),(R Z3232 u64 64),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1516 32),Z3759,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2175,Z3960,Z2175,Z2175⟩⟩,⟨⟨Z502,Z2806,Z502,Z502⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3319,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1597,Z3833,Z1597,Z1597⟩,⟨Z2253,Z4034,Z2253,Z2253⟩⟩,⟨⟨Z622,(R (R u57 Z2929 57) u58 58),Z622,Z622⟩,⟨(R u85 Z1170 85),Z3458,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3878,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2383,(R (R Z4105 u36 36) u100 100),Z2383,Z2383⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2459 u64 64),Z4167,(R u1 Z104 1)⟩,⟨Z810,(R (R Z3103 u92 92) u123 123),Z810,Z810⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3668,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2045,Z3937,Z2045,Z2045⟩⟩,⟨⟨Z469,Z2648,Z469,Z469⟩,⟨Z967,(R Z3236 u64 64),Z967,Z967⟩,⟨Z1533,Z3776,Z1533,Z1533⟩,⟨Z2194,Z3972,Z2194,Z2194⟩⟩,⟨⟨Z521,(R Z2855 u117 117),Z521,Z521⟩,⟨(R u21 Z1083 21),Z3327,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u32 Z1609 32),Z3859,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2268,Z4042,Z2268,Z2268⟩⟩,⟨⟨(R Z668 u69 69),(R u122 (R u121 Z2976 121) 122),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1196 32),Z3521,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3882,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2391,(R (R Z4111 u36 36) u100 100),Z2391,Z2391⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2400,Z4130,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z723,(R u122 (R u121 Z2982 121) 122),Z723,Z723⟩,⟨(R u28 Z1302 28),Z3619,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u37 Z1959 37),Z3918,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z181,Z2551,Z181,Z181⟩,⟨Z901,(R (R Z3179 u58 58) u64 64),Z901,Z901⟩,⟨Z1500,Z3710,Z1500,Z1500⟩,⟨Z2132,(R (R Z3949 u36 36) u100 100),Z2132,Z2132⟩⟩,⟨⟨Z479,Z2691,Z479,Z479⟩,⟨(R Z1037 u92 92),Z3298,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u32 Z1557 32),Z3786,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2223,Z3979,Z2223,Z2223⟩⟩,⟨⟨Z566,(R u57 Z2919 57),Z566,Z566⟩,⟨(R u21 Z1130 21),Z3372,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3866,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨Z2341,Z4054,Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2414,Z4147,(R u1 Z43 1)⟩,⟨Z777,(R u57 Z3010 57),Z777,Z777⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),Z3641,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1985 101),Z3924,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u1 Z408 1),Z2606,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z923,(R (R Z3184 u58 58) u64 64),Z923,Z923⟩,⟨(R u32 Z1512 32),Z3719,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2141 u58 58),Z3954,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩,⟨⟨Z491,Z2770,Z491,Z491⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z3316 u96 96),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1591,Z3827,Z1591,Z1591⟩,⟨Z2229,Z4025,Z2229,Z2229⟩⟩,⟨⟨(R (R Z616 u75 75) u92 92),(R u57 Z2924 57),(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,⟨(R u85 Z1166 85),Z3425,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1785,Z3875,Z1785,Z1785⟩,⟨Z2348,Z4064,Z2348,Z2348⟩⟩⟩,⟨⟨⟨Z88,Z2426,Z4164,Z88⟩,⟨(R u32 Z797 32),(R u57 Z3015 57),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z3661,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2025,Z3932,Z2025,Z2025⟩⟩,⟨⟨Z459,(R (R Z2642 u113 113) u123 123),Z459,Z459⟩,⟨Z936,(R Z3233 u64 64),Z936,Z936⟩,⟨Z1518,Z3761,Z1518,Z1518⟩,⟨Z2188,Z3965,Z2188,Z2188⟩⟩,⟨⟨Z510,Z2811,Z510,Z510⟩,⟨Z1076,Z3321,Z1076,Z1076⟩,⟨Z1598,Z3835,Z1598,Z1598⟩,⟨Z2255,(R (R Z4038 u36 36) u100 100),Z2255,Z2255⟩⟩,⟨⟨Z645,(R u122 (R u121 Z2973 121) 122),Z645,Z645⟩,⟨Z1182,Z3496,Z1182,Z1182⟩,⟨(R (R Z1814 u97 97) u100 100),Z3879,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2387,(R (R Z4106 u36 36) u100 100),Z2387,Z2387⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2461 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z814,(R u57 Z3106 57),Z814,Z814⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3670,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2051,Z3938,Z2051,Z2051⟩⟩,⟨⟨Z472,Z2649,Z472,Z472⟩,⟨Z970,(R (R Z3258 u123 123) u125 125),Z970,Z970⟩,⟨Z1543,Z3778,Z1543,Z1543⟩,⟨Z2196,Z3973,Z2196,Z2196⟩⟩,⟨⟨Z530,Z2859,Z530,Z530⟩,⟨(R u85 Z1103 85),Z3328,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3860,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2270 u100 100),Z4043,(R Z2270 u100 100),(R Z2270 u100 100)⟩⟩,⟨⟨Z694,(R u122 (R u121 Z2977 121) 122),Z694,Z694⟩,⟨(R u32 Z1202 32),Z3524,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u37 Z1906 37),Z3883,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2392,(R (R Z4112 u36 36) u100 100),Z2392,Z2392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2401,Z4131,(R u65 Z19 65)⟩,⟨(R Z772 u75 75),(R u57 Z3000 57),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R Z1335 u89 89) u92 92),Z3620,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R u37 Z1961 37),Z3919,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z184,(R Z2562 u58 58),Z184,Z184⟩,⟨Z903,(R (R Z3180 u58 58) u64 64),Z903,Z903⟩,⟨(R u32 Z1504 32),Z3712,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2135,Z3950,Z2135,Z2135⟩⟩,⟨⟨Z480,(R Z2694 u100 100),Z480,Z480⟩,⟨(R Z1039 u92 92),Z3301,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u32 Z1560 32),Z3789,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2224,Z3980,Z2224,Z2224⟩⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R u57 Z2920 57),(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,⟨(R u21 Z1133 21),Z3412,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3868,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2342,Z4056,Z2342,Z2342⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2415,Z4151,(R u1 Z44 1)⟩,⟨(R u32 Z780 32),(R u57 Z3011 57),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),Z3644,(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1995 101),(R (R Z3928 u36 36) u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u1 Z414 1),Z2615,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z926,(R Z3208 u125 125),Z926,Z926⟩,⟨(R u32 Z1513 32),Z3756,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2142 u58 58),Z3958,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩,⟨⟨Z497,Z2771,Z497,Z497⟩,⟨(R u85 Z1060 85),Z3317,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1592,Z3829,Z1592,Z1592⟩,⟨Z2235,Z4032,Z2235,Z2235⟩⟩,⟨⟨Z619,(R u57 Z2925 57),Z619,Z619⟩,⟨(R u85 Z1167 85),Z3427,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z1787 u33 33) u36 36),Z3876,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2369,(R (R Z4103 u36 36) u100 100),Z2369,Z2369⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2435,Z4165,(R u1 Z102 1)⟩,⟨Z804,Z3052,Z804,Z804⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3663,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2031,Z3933,Z2031,Z2031⟩⟩,⟨⟨Z463,(R (R Z2644 u113 113) u123 123),Z463,Z463⟩,⟨Z955,(R Z3234 u64 64),Z955,Z955⟩,⟨Z1519,Z3762,Z1519,Z1519⟩,⟨Z2191,(R (R Z3969 u36 36) u100 100),Z2191,Z2191⟩⟩,⟨⟨Z516,Z2812,Z516,Z516⟩,⟨(R u21 Z1077 21),Z3322,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1603 u96 96),Z3854,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2256,Z4039,Z2256,Z2256⟩⟩,⟨⟨Z647,(R u122 (R u121 Z2974 121) 122),Z647,Z647⟩,⟨(R u32 Z1190 32),Z3500,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3880,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2388,(R (R Z4107 u36 36) u100 100),Z2388,Z2388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2482,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z816,(R u57 Z3111 57),Z816,Z816⟩,⟨(R u21 Z1458 21),Z3689,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u57 Z2067 57),Z3939,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z474,Z2652,Z474,Z474⟩,⟨Z971,(R (R Z3260 u123 123) u125 125),Z971,Z971⟩,⟨Z1544,Z3780,Z1544,Z1544⟩,⟨(R (R Z2217 u105 105) u123 123),Z3974,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨Z531,(R Z2880 u64 64),Z531,Z531⟩,⟨(R u85 Z1104 85),Z3331,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3861,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u37 Z2278 37),Z4048,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z697,(R u122 (R u121 Z2978 121) 122),Z697,Z697⟩,⟨(R Z1256 u17 17),Z3560,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u37 Z1907 37),Z3884,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2394,(R (R Z4113 u36 36) u100 100),Z2394,Z2394⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2714885 ok2714885)
