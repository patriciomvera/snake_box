import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 811075) (lf 136904835915945)) (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 1794243) (lf 1728691)) (node (node (lf 86321931657349) (lf 1335408) (lf 86321931657349) (lf 86321931657349)) (lf 93091568025198314593337380) (lf 12618104422856248672326) (lf 3326211)) (node (node (lf 981886983952621714) (lf 136352864600136) (lf 981886983952621714) (lf 981886983952621714)) (lf 833265998702641304) (lf 1826977) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 125907840344261) (lf 68727060930661)) (node (node (lf 9961593105864873598982) (lf 13087506460) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906349229) (lf 15906480269) (lf 7986798647)) (node (node (lf 30238247673863) (lf 11275206696) (lf 30238247673863) (lf 30238247673863)) (lf 34638307581975) (lf 1646745) (lf 3391763)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094124061) (lf 130307766132901) (lf 3506497))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 127008023060679) (lf 16040911055)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 16040714383) (lf 2072701)) (node (node (lf 100615985488007) (lf 13087719478) (lf 100615985488007) (lf 100615985488007)) (lf 855784546461073558) (lf 1810525) (lf 3522845)) (node (node (lf 8191210140627843072142) (lf 16913358972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1135011022429847708) (lf 128108608413863) (lf 3490121))) (node (node (node (lf 40133852209159) (lf 98965710602256) (lf 40133852209159) (lf 40133852209159)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 958515)) (node (node (lf 46731190509587) (lf 1597475) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 14295916691) (lf 16040845503)) (node (node (lf 88520954929289) (lf 15301640259) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119913) (lf 139103053717661) (lf 3375401)) (node (lf 10805813401) (lf 12819226783) (lf 66527500754985) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 1859779) (lf 136904835670185)) (node (node (lf 7379454317793297612932) (lf 10201423896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094009381) (lf 6241787981) (lf 8121131093)) (node (node (lf 117110136348821) (lf 16912769148) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593222676) (lf 12618104422856248573974) (lf 3522821)) (node (node (lf 51131384569883) (lf 126458065109076) (lf 51131384569883) (lf 51131384569883)) (lf 8254890043) (lf 1859683) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 30239321546759) (lf 125908377182341) (lf 110016824868412175078228012)) (node (node (lf 96217938911367) (lf 125354795368476) (lf 96217938911367) (lf 96217938911367)) (lf 7449485359) (lf 6376005711) (lf 13872496543863466164280)) (node (node (lf 47832446984211) (lf 12080144436) (lf 47832446984211) (lf 47832446984211)) (lf 93696104703966975552176150) (lf 1794139) (lf 3211543)) (node (node (lf 52229017165847) (lf 15301738596) (lf 52229017165847) (lf 52229017165847)) (lf 8389107765) (lf 1044961022799544484) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 8486466157489772093634) (lf 1076488969238724782)) (node (node (lf 82814444134824463330082835) (lf 125354929586206) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 14027448521) (lf 68726792364093)) (node (node (lf 18143619768341) (lf 125356540198966) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813337) (lf 51132995575837) (lf 3522847)) (node (lf 2214846493) (lf 4228309039) (lf 1044962122311188646) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 876621) (lf 974899)) (node (node (lf 46731190542357) (lf 14227767331) (lf 46731190542357) (lf 46731190542357)) (lf 92484965266054652776169490) (lf 1744981) (lf 15973728446)) (node (node (lf 6789122479188201341064) (lf 917571) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639513) (lf 52232641437727) (lf 3506473)) (node (lf 303139) (lf 516153) (lf 62129454227497) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 55531042054213) (lf 909419)) (node (node (lf 9887797121271134814221) (lf 138548666662936) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 90673421238059478307602444) (lf 5167947789) (lf 8389566517)) (node (node (lf 7822230218758660702340) (lf 13087604776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163571364) (lf 14430150809) (lf 3211529)) (node (node (lf 51131384569877) (lf 136353669906516) (lf 51131384569877) (lf 51131384569877)) (lf 8254873627) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 56628540137479) (lf 56630151028807) (lf 139104127393965)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 91277957943850287122137102) (lf 5302181903) (lf 8255135803)) (node (node (lf 84022336846697872777953286) (lf 117659824472116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107957927) (lf 6376087635) (lf 3424537)) (node (node (lf 34636696838159) (lf 15435956326) (lf 34636696838159) (lf 34636696838159)) (lf 103916399665309) (lf 57731273252903) (lf 3162439))) (node (node (node (lf 11208351879) (lf 3309947) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 40136939708425) (lf 7584210993)) (node (node (lf 12013723795) (lf 136350046027806) (lf 12013723795) (lf 12013723795)) (lf 7583703085) (lf 14027399313) (lf 139104127525053)) (node (node (lf 18143619751945) (lf 136351656640566) (lf 18143619751945) (lf 18143619751945)) (lf 8120639543) (lf 16980353243) (lf 3309861)) (node (lf 18143888220177) (lf 34638307647519) (lf 62129454243941) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 10200834072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483375) (lf 745539) (lf 811059)) (node (node (lf 46731190509573) (lf 15301640227) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 12544308438262509879316) (lf 991345)) (node (node (lf 50029859676187) (lf 16912449603) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 1827023) (lf 3260715)) (node (lf 1351843) (lf 499761) (lf 66528037642313) (lf 3178845)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 55531042021381) (lf 1958123)) (node (node (lf 112710479093893) (lf 92369446043676) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 14832738501) (lf 8121147495)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 1745097) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 14362173526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 107598678076773038304280644) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 56630687948871) (lf 62129856897071)) (node (node (lf 7674566190327676371080) (lf 92369580261406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 16040730831) (lf 16980598971)) (node (node (lf 100615985504407) (lf 12080513076) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 14967087323) (lf 3244315)) (node (node (lf 86441664369572614550765582) (lf 1925232) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971885) (lf 108203214755541699262988326) (lf 3342663))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (lf 89464347826477860678582308) (lf 12101424440460528091144) (lf 111225344864161882050265136)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 97318524493969) (lf 6107603027) (lf 1139548160517701820)) (node (node (lf 10330428900450345598984) (lf 14227767363) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825639465) (lf 16980353229) (lf 3227943)) (node (lf 10805829789) (lf 12819325087) (lf 66528037642343) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 100065759117336) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 1679555) (lf 2056403)) (node (node (lf 86321931657363) (lf 1925155) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 117112149942421) (lf 3227907)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 14967038111) (lf 3522863)) (node (lf 1351717) (lf 11806195463340117327904) (lf 136904835916005) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 1614019) (lf 136904835899593)) (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 1053962173398220994) (lf 137454121795762)) (node (node (lf 99516339658901) (lf 16643981347) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337364) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 1810593) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (lf 1368103) (lf 125907571875973) (lf 62129722662957)) (node (node (lf 87420906365063) (lf 109961632350236) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 8707854109071898083468) (lf 7986667575)) (node (node (lf 47830433718279) (lf 136350717116456) (lf 47830433718279) (lf 47830433718279)) (lf 93694038668630720082395158) (lf 2039961) (lf 3490067)) (node (node (lf 8117414155484147122316) (lf 126459138850916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 130307497435301) (lf 3522881))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 127007083520135) (lf 16040911023)) (node (node (lf 3422724115) (lf 109961766567966) (lf 3422724115) (lf 3422724115)) (lf 16040452239) (lf 1712209) (lf 68727732019293)) (node (node (lf 118209782145159) (lf 109963377180726) (lf 118209782145159) (lf 118209782145159)) (lf 1515577) (lf 68725718605909) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 16643981424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1564735) (lf 131407143297191) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 117657408552976) (lf 40134925950983) (lf 40134925950983)) (lf 8560118009301034123428) (lf 647245) (lf 1007735)) (node (node (lf 46732801122323) (lf 1597603) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14698602707) (lf 16779165918)) (node (node (lf 10268893321) (lf 15302418532) (lf 10268893321) (lf 10268893321)) (lf 66524279119897) (lf 139103053652125) (lf 3408169)) (node (lf 10805813393) (lf 860289795624386718) (lf 57731273269289) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 1613893) (lf 1049465172316979368)) (node (node (lf 24740957921293) (lf 15771828248) (lf 24740957921293) (lf 24740957921293)) (lf 3020201997) (lf 7315529805) (lf 8121131061)) (node (node (lf 117110136283269) (lf 98967321215016) (lf 117110136283269) (lf 117110136283269)) (lf 101716973740197) (lf 14967038151) (lf 3547567)) (node (node (lf 51129505521685) (lf 14227955796) (lf 51129505521685) (lf 51129505521685)) (lf 4228341787) (lf 6913040483) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3244399) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540153895) (lf 7822338331541218279556) (lf 139104127590605)) (node (node (lf 113810124955783) (lf 126454307012636) (lf 113810124955783) (lf 113810124955783)) (lf 3154436111) (lf 7449747535) (lf 16712007864)) (node (node (lf 47830836371463) (lf 13087703092) (lf 47830836371463) (lf 47830836371463)) (lf 93696104730989123407757334) (lf 6376104027) (lf 3277079)) (node (node (lf 52231030448159) (lf 136354743648356) (lf 52231030448159) (lf 52231030448159)) (lf 4094009373) (lf 1062975421309026468) (lf 3260741))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 7896134315035445444742) (lf 7584211053)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 14027448465) (lf 114852565098911132447113276)) (node (node (lf 13745439023113) (lf 126456051843126) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136309) (lf 68725718556701) (lf 3178789)) (node (lf 18144022437905) (lf 4228309023) (lf 1071984270166769830) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 647235) (lf 1007715)) (node (node (lf 29138736029701) (lf 14228414548) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 51132995510293) (lf 137454927200446)) (node (node (lf 1269787) (lf 1597552) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 1576312102422429726) (lf 3522857)) (node (lf 319523) (lf 4228259873) (lf 66527500738633) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 46734143692805) (lf 876643)) (node (node (lf 9887797121271134789636) (lf 86871887822876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 7315628109) (lf 7852564565)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 1761481) (lf 3227913)) (node (node (lf 85835946946058649289785356) (lf 138552693194836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94905178124558541550665754) (lf 1876069) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 56630687899719) (lf 1067481769849749676)) (node (node (lf 82209907429028706310520840) (lf 138548935098396) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702695) (lf 7449862223) (lf 13946297033705294348346)) (node (node (lf 87421443301523) (lf 125356405981236) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091751) (lf 8255168603) (lf 3473689)) (node (node (lf 52231030431767) (lf 136354877866086) (lf 52231030431767) (lf 52231030431767)) (lf 139100906021045) (lf 56631493189671) (lf 3211591))) (node (node (node (lf 13355835527) (lf 3342715) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 57729259986953) (lf 7584194641)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 3288670225) (lf 941365585509941392) (lf 139105000063196)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 31339772715033) (lf 139103053766813) (lf 3326245)) (node (lf 2214830105) (lf 11732412989545260630046) (lf 66527500755045) (lf 3260753))) (node (node (node (lf 79791760533807327459983364) (lf 10939990040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876603) (lf 876635) (lf 679987)) (node (node (lf 46732801187861) (lf 15302156388) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 12544308434414017740820) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 16913031292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107875993) (lf 1826975) (lf 3309867)) (node (lf 1368227) (lf 499745) (lf 66528037642281) (lf 3244381)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 97926090784102505085681668) (lf 1925347)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 15906480325) (lf 8121147479)) (node (node (lf 17044108140551) (lf 126455112319016) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 2040021) (lf 3244303)) (node (node (lf 86322065875085) (lf 15772336214) (lf 86322065875085) (lf 86322065875085)) (lf 9224227824150620029082) (lf 107598678076773038304280612) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 56630687883271) (lf 13503521126143666995278)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 14966972615) (lf 2056411)) (node (node (lf 100615582834823) (lf 136351522422836) (lf 100615582834823) (lf 100615582834823)) (lf 855785096552530070) (lf 14832853203) (lf 3326235)) (node (node (lf 87421577519247) (lf 16643981419) (lf 87421577519247) (lf 87421577519247)) (lf 139100905971869) (lf 108203214782563847118569510) (lf 3375433))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 89464347826474012186542088) (lf 12101532526851584983048) (lf 974965)) (node (node (lf 29138736029715) (lf 12080930868) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 5704933395) (lf 139104060407996)) (node (node (lf 10330428900450345582600) (lf 14228676692) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825639449) (lf 14832738461) (lf 3260711)) (node (lf 88521357598865) (lf 105015642808479) (lf 62129454243913) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 1794253) (lf 2056371)) (node (node (lf 99516071190675) (lf 1335403) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 990909030104334484) (lf 3252619)) (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 14966972575) (lf 3277107)) (node (lf 29140078370853) (lf 565315) (lf 128108608659657) (lf 3162463))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 1630403) (lf 136904835899561)) (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 1679437) (lf 8389599349)) (node (node (lf 99516071190661) (lf 16644333688) (lf 99516071190661) (lf 99516071190661)) (lf 93091568007182266614972436) (lf 12618104422856248672278) (lf 3416479)) (node (node (lf 33537051025429) (lf 117661971955796) (lf 33537051025429) (lf 33537051025429)) (lf 1531963) (lf 1712289) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 125908377247941) (lf 68726792429645)) (node (node (lf 96217938927759) (lf 116558702215196) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 1695823) (lf 2039929)) (node (node (lf 47832447000599) (lf 138549740404776) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855654) (lf 16711753881) (lf 3178773)) (node (node (lf 8117414157133615890572) (lf 15301697636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094074925) (lf 1062977070778040516) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 127008023109831) (lf 131407143362735)) (node (node (lf 3422740499) (lf 116558836432926) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715618958) (lf 62127843385361) (lf 8389501021)) (node (node (lf 7895918115861830975622) (lf 116560447045686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825655861) (lf 51133398294557) (lf 3440927)) (node (node (lf 1318945) (lf 16912449648) (lf 1318945) (lf 1318945)) (lf 4228341815) (lf 1071984270166999238) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 9664552976) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 630851) (lf 974947)) (node (node (lf 15944596496389) (lf 13422362659) (lf 15944596496389) (lf 15944596496389)) (lf 3959873587) (lf 14430134419) (lf 16779165886)) (node (node (lf 10805780629) (lf 15435874371) (lf 10805780629) (lf 10805780629)) (lf 3825541145) (lf 1826911) (lf 3424553)) (node (lf 10805780625) (lf 4228358177) (lf 66528037642341) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (lf 88255274414894044026257412) (lf 46734412161093) (lf 1117020816129196200)) (node (node (lf 42333143965709) (lf 10201464856) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 6241755205) (lf 8389566565)) (node (node (lf 6641530511650192507012) (lf 100066832859176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447589) (lf 1761493) (lf 3383707)) (node (node (lf 51131384602653) (lf 15772319828) (lf 51131384602653) (lf 51131384602653)) (lf 8254906427) (lf 106993846205060452603936802) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3260783) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 1630279) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 10469859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 6375989319) (lf 2056315)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730988573316399126) (lf 8255152219) (lf 3375385)) (node (node (lf 34636696870935) (lf 138553766936676) (lf 34636696870935) (lf 34636696870935)) (lf 33538661785629) (lf 1062977070777794724) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 1646665) (lf 62129856946257)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 3288719377) (lf 14027432137) (lf 139105067180253)) (node (node (lf 31337759301653) (lf 12214689846) (lf 31337759301653) (lf 31337759301653)) (lf 3825655849) (lf 12839492372788972978204) (lf 3195173)) (node (lf 2214846489) (lf 4228243487) (lf 1071983720075411622) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 85772107743256) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 745551) (lf 1007667)) (node (node (lf 46730922074117) (lf 14362001443) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 12544308438262509879364) (lf 1024121)) (node (node (lf 17044376608787) (lf 16643981379) (lf 17044376608787) (lf 17044376608787)) (lf 101717107974313) (lf 1827035) (lf 3162411)) (node (lf 417827) (lf 516129) (lf 66527500738601) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 55530236715013) (lf 1007723)) (node (node (lf 86321394720901) (lf 10469269532) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 14027432133) (lf 7852564533)) (node (node (lf 17044108140563) (lf 116559507521576) (lf 17044108140563) (lf 17044108140563)) (lf 828761849185206420) (lf 2040023) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 125358687682646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819341499) (lf 55531981545509) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 47833655336967) (lf 1135037413930401964)) (node (node (lf 82209907429036952849072140) (lf 10603487262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819243183) (lf 6375989263) (lf 2072827)) (node (node (lf 100615582834835) (lf 126455917625396) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 8255135771) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 138553901154406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3227975))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 57729259970569) (lf 7584194609)) (node (node (lf 14161240211) (lf 11274616867) (lf 14161240211) (lf 14161240211)) (lf 7583703081) (lf 1728595) (lf 139105000063164)) (node (node (lf 10330428900450345598996) (lf 13422362691) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136297) (lf 14832804045) (lf 3162407)) (node (lf 2214797329) (lf 105015911309471) (lf 57731273498697) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 92369177608216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 111830139851395718072385586)) (node (node (lf 46732801122309) (lf 15435874339) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 102762974726246480931749908) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 116561655005256) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614297257) (lf 14967070879) (lf 3326251)) (node (lf 1466531) (lf 466977) (lf 62129453998121) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 97926681079912863791333380) (lf 2056427)) (node (node (lf 918828892453707908) (lf 100066027552796) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 13758931085) (lf 8121147447)) (node (node (lf 30238650343447) (lf 11275165736) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680279) (lf 1745049) (lf 3522833)) (node (node (lf 8117288054694580748428) (lf 14362214486) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 107598678058756990325784612) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 13503521126143666798638)) (node (node (lf 7674638256168252850312) (lf 100066161770526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 16040714439) (lf 2056379)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 14698569883) (lf 3440925)) (node (node (lf 8191075032088930599054) (lf 16644923512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 131407277777095) (lf 3408201))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582280) (lf 12101532530700077023240) (lf 958563)) (node (node (lf 46730922074131) (lf 12214255651) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 5839151123) (lf 16846282975)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 8120639541) (lf 16980353181) (lf 3309863)) (node (lf 10805829785) (lf 12819292335) (lf 62129454243881) (lf 3473749))) (node (node (node (lf 110510650499205) (lf 13087473688) (lf 110510650499205) (lf 110510650499205)) (lf 1532067) (lf 1695939) (lf 1859795)) (node (node (lf 99516339626131) (lf 1925283) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 1761367) (lf 3260675)) (node (node (lf 120409073901723) (lf 13422649416) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 1827037) (lf 3309875)) (node (lf 55528357437477) (lf 581699) (lf 128108608659625) (lf 3211615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 1728707) (lf 128108474212521)) (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 5436448837) (lf 8121131109)) (node (node (lf 99516339626117) (lf 16912449571) (lf 99516339626117) (lf 99516339626117)) (lf 93091568025196665124454420) (lf 12618104419007622332438) (lf 3514795)) (node (node (lf 51129237069845) (lf 125358553464916) (lf 51129237069845) (lf 51129237069845)) (lf 4094124083) (lf 122060556337312) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 125907840311429) (lf 110016824881924623630434348)) (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 5436465223) (lf 8121032761)) (node (node (lf 47830836371475) (lf 100067638165556) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407855638) (lf 1117010369560772760) (lf 3195157)) (node (node (lf 1302559) (lf 15772450916) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 1062977070778040484) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 127008023044231) (lf 16040714415)) (node (node (lf 5570224147) (lf 117658348077086) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 12396716465226540220432) (lf 8389369917)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 68725718556749) (lf 3490079)) (node (node (lf 18144022470681) (lf 138555109113976) (lf 18144022470681) (lf 18144022470681)) (lf 4228341791) (lf 1071984270166999206) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 9664593936) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 745549) (lf 974931)) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 8043744303020015894674) (lf 16779034814)) (node (node (lf 10268876937) (lf 15436636262) (lf 10268876937) (lf 10268876937)) (lf 8120639529) (lf 52232909938719) (lf 3457321)) (node (lf 1335331) (lf 516157) (lf 62129454227529) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 55530505183301) (lf 893035)) (node (node (lf 9887797121270329483268) (lf 136349643374616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 7315497029) (lf 8389566549)) (node (node (lf 7822122132367603810436) (lf 11274838056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 16711868629) (lf 3178761)) (node (node (lf 51129237020685) (lf 14227996756) (lf 51129237020685) (lf 51129237020685)) (lf 3959840795) (lf 15504023779) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 47834058006599) (lf 130307497500845)) (node (node (lf 927837191354310790) (lf 10469900316) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243471) (lf 7449731143) (lf 8389615707)) (node (node (lf 47832446984199) (lf 116560312827956) (lf 47832446984199) (lf 47832446984199)) (lf 105015777091763) (lf 6241869851) (lf 3408153)) (node (node (lf 52228882915351) (lf 15435915366) (lf 52228882915351) (lf 52228882915351)) (lf 68723570810909) (lf 1892455) (lf 3342661))) (node (node (node (lf 13355786375) (lf 3277179) (lf 13355786375) (lf 13355786375)) (lf 8486285992611741450374) (lf 44535120453701) (lf 7584211025)) (node (node (lf 14161191059) (lf 10604118046) (lf 14161191059) (lf 14161191059)) (lf 3288703017) (lf 14027432081) (lf 139105067180221)) (node (node (lf 31337759301641) (lf 12214730806) (lf 31337759301641) (lf 31337759301641)) (lf 3825655833) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 2214846481) (lf 34638576148511) (lf 1908841) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 86871619387416) (lf 40134926082057) (lf 40134926082057)) (lf 876589) (lf 876623) (lf 811091)) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 12544200348022960848916) (lf 1024113)) (node (node (lf 32437673631771) (lf 16644595832) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 1827031) (lf 3244331)) (node (lf 811043) (lf 4094042145) (lf 57731139051561) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 55531042086981) (lf 1941739)) (node (node (lf 112710479126669) (lf 10940022812) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 15906513101) (lf 7852433461)) (node (node (lf 30238247673875) (lf 117659019165736) (lf 30238247673875) (lf 30238247673875)) (lf 846776247694688404) (lf 1761433) (lf 3195149)) (node (node (lf 85837127663781805736280076) (lf 126458199326806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685107355) (lf 57731139018789) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 88859811120682653817520134) (lf 56629748359175) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 14966989007) (lf 16980599003)) (node (node (lf 87421443301511) (lf 12080472116) (lf 87421443301511) (lf 87421443301511)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 3522841)) (node (node (lf 86441664369572614550798350) (lf 917611) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 103915996946589) (lf 108203214782563847118798886) (lf 3260743))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (lf 89462576903014139050622984) (lf 12101532530700077023300) (lf 7584161841)) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (lf 7583703057) (lf 5839167571) (lf 139104999932092)) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136281) (lf 16980353237) (lf 3211559)) (node (lf 88521357631641) (lf 12819325111) (lf 57731273498665) (lf 3375445))) (node (node (node (lf 110510650499207) (lf 98966247473176) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 1695949) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 15436374118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 12544308438262509764628) (lf 3195139)) (node (node (lf 87421711769747) (lf 117661166649416) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 14967038159) (lf 3391789)) (node (lf 1859747) (lf 401441) (lf 66527500509225) (lf 3293533)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 97926681115943859833552900) (lf 1941613)) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 15906611405) (lf 7986798679)) (node (node (lf 47830836387863) (lf 15771959336) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 2040009) (lf 3358995)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124085) (lf 107598678076773038304034852) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 127007486189767) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 10603749406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 16040845519) (lf 16846119099)) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 9224371956933029675162) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 16912449643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 851282596235411612) (lf 131407277777063) (lf 3457353))) (node (node (node (lf 22541666164743) (lf 92368640737296) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826477860678565896) (lf 12101532530700077006856) (lf 958547)) (node (node (lf 29139004465171) (lf 12215148598) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 14698586323) (lf 16846282943)) (node (node (lf 10268893333) (lf 14362894422) (lf 10268893333) (lf 10268893333)) (lf 31339638497305) (lf 139103053717709) (lf 3326247)) (node (lf 10805829777) (lf 12819292319) (lf 66527500755017) (lf 3490133))) (node (node (node (lf 92919001325701) (lf 109961363914776) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430754) (lf 1794255) (lf 1859763)) (node (node (lf 117110136283283) (lf 917539) (lf 117110136283283) (lf 117110136283283)) (lf 93089501971846011145191444) (lf 52232641372183) (lf 3293443)) (node (node (lf 981886983818403986) (lf 13422690376) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614182553) (lf 1827025) (lf 3375413)) (node (lf 29139809902597) (lf 680003) (lf 136904835915977) (lf 3244383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2432359c6150d65 0x14024e4c36706a2 0x17644a749cb8866 0xbac19d49cd9296) (w 0x41c1098318939f 0x274e26b850493a3 0x140a4eac8551025 0x1f8c281c5090cce)) (q (w 0x564284c72d0e1a 0x1a5c077830293af 0x216c3f149d985be 0x1e2a4eec7bb13b7) (w 0xc9c39689df90b6 0x278607782df02aa 0x5524f1c2c30159 0x19e437149e5824a))) (q (q (w 0x6941cb818093cf 0x276c39649e9833a 0x5644f6c50513d7 0x19cc28249ef80d6) (w 0xb7c19349f18cd2 0x1ad436949f3825a 0x27de26b84f093eb 0x135c351812d0a0d)) (q (w 0xe9c073830293f3 0x27ee339865f06b6 0x24f23adc82f0eb5 0x162c2da49fd93ea) (w 0x148c290898093ff 0x223c28f887e9403 0x216c3eb4a039402 0x21543ce4a058fc6)))) (q (q (q (w 0x282635a86d6940f 0x19d2505ca0509e5 0x248a41bc70d106e 0x1b5a506c37906fa) (w 0x1e0a507c6b50772 0x20d43f447839086 0x277c3bf4a11903e 0x28561ef833e9427)) (q (w 0x1f6250bc3df0675 0xd2c1824a1990aa 0x281e50387809437 0x5d250ec2ff07f2) (w 0x1f6a0bac5350722 0x14d639e83919086 0x24ea39ec19909ea 0x1f6e506890b06fe))) (q (q (w 0x4c250fc6b50da9 0x277c3cd47298e52 0x1e7c3c183089443 0x1e0e50e83f90cc2) (w 0xabe15782ab0649 0x228a50ec1d70379 0xb7c50d4a238a42 0xc2433082fe9437)) (q (w 0xc26383873e85ff 0x11d43b988050f95 0xbbc189470784ea 0x289610783188e7f) (w 0x13be277865f09ed 0x13de2a0839d0dad 0x1dd613a87030ee9 0x289e3c088551081))))) (q (q (q (q (w 0x16a514c241067d 0x19c42ce4a2b8482 0x28be1dd86d6945b 0x28c64858373124d) (w 0x28c41bc836f1219 0x28ce42a87809463 0x25be482896f0035 0x28d61b9837f12a1)) (q (w 0x1f7c51bc8090f0d 0x13cc51dc3051473 0x205441a87dc947b 0x29062ce84f3147f) (w 0x290e44685e51109 0xc4a522c6b5145d 0xf5c13f4a478776 0x1f7e40487de9493))) (q (q (w 0x1aaa525c6971479 0x7cc1324a4d86f6 0x187c36d4a4f83e2 0x13cc50c884094a3) (w 0x206e42d881a94a7 0x1a0419e4a559022 0x295e33984f28d03 0x28ba3b9c77304e9)) (q (w 0x1bc44464a598aba 0x22dc460801a94b7 0x291e1758a469183 0x297643b837110f1) (w 0x29741bb837d124d 0x1e0442a876294bb 0xb542f4830104b2 0x19cc1814a5f8402)))) (q (q (q (w 0x298e35a86e294c3 0x1dbc532c83d0df1 0xa7431a4a67800e 0x9fa534c5a50b52) (w 0x210c3b24a6b8772 0x29ae1d98a6a8ecb 0x11d40038a650f8d 0x29b641e87c694cb)) (q (w 0x1692537c2eb0629 0x18ac2d34a718c56 0x29d616f832494e7 0xef413f4a77868a) (w 0x1c0c3804a79876a 0x1c0e33785988e03 0x1c143ec881309da 0xf5414c827e8e0b))) (q (q (w 0xbac4e783150626 0x29ee17886829027 0x1e4453ec8090fd5 0x1cfe07e873e94ff) (w 0x2a062f4820104b1 0x2762541c2f104fd 0x2a163c383490752 0x253a543c6a30a01)) (q (w 0x2a1a544c9490c42 0x142c3744a8789ae 0x2a2e53f85028a17 0x9fa4f9c6a313e5) (w 0xb5412e4a8d8d7a 0x2a4653f8328951f 0x1cda3e0c8090f81 0xd3c49347378e16)))))) (q (q (q (q (q (w 0x10442764a9386b6 0x2a5e074889a952b 0x1a1c8c39110ad 0x116a37cc6fb0df2) (w 0x24ca37dc06f0bde 0x250a42bc92d0822 0xc4254cc9490822 0x1c2c3b54a9b85d6)) (q (w 0x1e4e38587928ed7 0xc1254ec23f04fd 0x2a7e077834905be 0x9d2385c70b0f11) (w 0x3a40ad478994ce 0x2a8610c8a9a94cf 0x16a2551c37114dd 0x2a9e0fc8aa58816))) (q (q (w 0xc923b7c76f04e9 0x1bc22d4aa98ce2 0x2ab62f789a89557 0x9fa3e3c7c708e9) (w 0x20ca1d8c3b70762 0x179c22b4833906a 0x5ec29f4aaf8822 0x2ac635d857502f7)) (q (w 0x1e063c088550e5d 0x27543de4ab382b6 0x2a0616a8a80956b 0x1d8a55bc0e91145) (w 0xdc1894ab993aa 0x2af614c83129577 0x2afe34b80ef0609 0x1efa560c3bb115d)))) (q (q (q (w 0x2b0e39987bf906a 0x2a6a54bc0ef152d 0xdc44e74ac586e2 0x2b2631685a6958f) (w 0x2b2e2d4840b09e5 0x13cc566ca190e5d 0x1bd43798006959f 0x1bd61b886aa8de7)) (q (w 0x1d9a568c9db0efd 0x2b4e3998767906a 0x4944f289eb0a0d 0x141a56ac4d70d46) (w 0x49416f8ad79522 0x1c2c55f4ad98d46 0x2a3630e8a8c95b7 0x2b762788acd02a9))) (q (q (w 0x2afa56fcacd09e1 0x562570c1e903da 0xd944864ae38242 0x210c3984ae5869e) (w 0xf2c19547318f3e 0x1ad43724ae78d46 0xcac334832295d3 0x22f2195c3c30647)) (q (w 0x19c0ad4aeb823e 0x2bbe21485a895db 0x2bc610085ef04b5 0x1c36386878b0651) (w 0x28de39a8a370605 0x2b0c0ac4af38cb6 0x2bc60378af09587 0x2bd627082f30d05))))) (q (q (q (q (w 0x1e2e3c5885b0ec1 0x6f256bc6a315ad 0xf2c53b4af7819a 0x2be6292844a94ef) (w 0x141a056c2bb0159 0xcb6351832d14fe 0x2be257dc2990781 0x101428586e90976)) (q (w 0xddc1bf824c95f3 0x7cc57c82b90d56 0x147c2254af980b2 0x142c3748afd8976) (w 0x7cc12682b90a17 0x263a57fc059080a 0x267428d8ad909ae 0x2c064468939129e))) (q (q (w 0x146c56c84d71325 0x224449e89531342 0x88c35a8b010dde 0x1bbc4a74ad9885a) (w 0x2c0e377899c9603 0x1b8a582ca130605 0x2bfc5268ad915fa 0x10142e185c10686)) (q (w 0x142a56cc51500b2 0x1642028ad90666 0x142e2e086ab0b86 0x2b6616a85f504b9) (w 0x170c2e08af90a15 0x170624d85a68a17 0x216c4084af98b52 0x2bfe338859a95fb)))) (q (q (q (w 0xaec0574b07860a 0x974569815a815f 0x972584c06f0bea 0x2c362fa8b0b80de) (w 0x2c3e00b80130289 0x2c46283866f0b69 0xc42589c0e91139 0xa5c36a867b0526)) (q (w 0x2c562a584f0852f 0x5c60b781710e0d 0x172258bcacd02a5 0x2c6e2fc8b198b1e) (w 0x2c7600580090289 0x13ca58fc64304fd 0x2c5e0e380e9162e 0x2aee1758abb1589))) (q (q (w 0x13c209fc13f12dd 0x1b9a590c9d3140a 0x2b7c0a94b238ae6 0x2b7e34984f282a7) (w 0x2c962dd8a110a0d 0x9e4176821f0621 0x2ca642a881c964f 0x2cae02b80590679)) (q (w 0x116a55acab508b5 0x163c2e34b2d93ba 0x27dc5028506965f 0x2cc626b869f0866) (w 0x19c440488210b71 0x1a7c283832d0fd6 0x13d41c886ca865b 0x13d640488168723))))))) (q (q (q (q (q (q (w 0x1b523f5ca3f0b31 0x20d440f4b338c3e 0x1f6659487d8903f 0x113426b885709e5) (w 0x205641a88149653 0xc54189839515f5 0x2bee0818318906b 0xc4a162c0a50589)) (q (w 0x35c36b8b358cf6 0x2cde27684f30a82 0x7e433d8b330b3d 0xce2599c3190626) (w 0x276c41f4b39848e 0x2674219897e9677 0x167457e87e2967b 0x162c21984110a0e))) (q (q (w 0x2cfe33f831095fb 0xc525a0c4c508bd 0x1c040034b438cfe 0x17cc2f689a88e03) (w 0x2d1e125833c968b 0x233a5a4c4330659 0x7025a5c94f025a 0xf745244b4d814a)) (q (w 0x2d3e13d83c09493 0x270a5a8c21b0629 0x61c0da4b538dde 0x1f5c3a284f309da) (w 0x1f8c3f3885b1086 0x1a4c26b84110a0a 0x1f8e15e83388e8b 0x1f9e35a83dd0dca)))) (q (q (q (w 0xbac4e782b90679 0xecc3f3827e8573 0xae413f48438772 0x162c2db4b558d72) (w 0x2af655e831496af 0x2d661b3834d12a1 0x273a3d1c7a50f45 0x57c14e8b5b9492)) (q (w 0x29ac1898311143e 0x16e25aec2eb0fce 0x2d862198b5f8b16 0x271a5b1c1c90e89) (w 0x2d4c29189bd16ba 0xd9c291834316b2 0x2d8634f8b6096b3 0x1cd2421c2eb1085))) (q (q (w 0x2408744f589ea 0x15419c4b658022 0x2da6377889096cf 0x21e4445888d1086) (w 0x2d641b28343069a 0x168424f863296d7 0x222c50f8a09053a 0x22345b48a9b0dea)) (q (w 0xd3443c834316d6 0x2d641b38365111e 0x1a1426b8b1496b3 0x2414291887296d3) (w 0x2d665ac836706ca 0x2dae34b80f31629 0x24ea590c4d71641 0x2db61b38b5906b2))))) (q (q (q (q (w 0x2db25b7c6ef1271 0x1e943a44b6d8a46 0x21dc1b5893a8e93 0xd841af888e96e3) (w 0xd9443b4b7196e2 0x2d661ac8b5916da 0x1ab419383c30dcd 0x29b43d44b6d8cda)) (q (w 0x27123d4c41d08ea 0x2dce3768a6d8de2 0x17de2fb85f312fd 0x2dd61758139142d) (w 0x2dde469812d12a5 0x2de636986770b55 0x2a3413f83d90dcd 0x232c096894a96f7))) (q (q (w 0x260c20889ac96fb 0xcc14d821e96ff 0x278e26089e29703 0x2b2057c051015d) (w 0x7c45c040ad80a2 0x192630c86489703 0x1642224c4050891 0x101422545918812)) (q (w 0x139e20384e68897 0x932215c4030855 0x7cc127424d83e6 0x18ce30b8632849f) (w 0x87a31ac6170c69 0x7c410e421f83e2 0x8860f88220843b 0x18a25bac36f16e9)))) (q (q (q (w 0x183c31346298c1e 0x8de0f582368c4f 0x8e2119c1eb0465 0x7ac11a423983d6) (w 0xba60f682e8846b 0x107220fc3fb083d 0xff421e441d87f6 0x8260f48208887b)) (q (w 0x106a31ec6110c79 0x184431f441b87f6 0x18ee308863a8c7f 0x82a2c6c6130b19) (w 0x7a4106420b83d2 0x27661a489d8841b 0x2a7a50dc68b1435 0xdc455d4a9f8d2e))) (q (q (w 0x2d862ea8b609577 0x2a024e5c69f1395 0x4b45734a8186b2 0x2c563478b1495cf) (w 0x2c9a14bc3b9052d 0xd244f0427d84fa 0x297e1ac8a5e93c3 0x2db2592c69f1649)) (q (w 0xae440946638cc6 0x2bf634f8afc9027 0x1a37fc6ff000d 0x1bf400346f78dee) (w 0xae384802a800f 0x32237ec71f0191 0x1c8c06447098e42 0x1c7e3b682748193)))))) (q (q (q (q (q (w 0xa4213ac77104e9 0x1de415842918eee 0x1c863bd82e88563 0xe4a174c77d05d1) (w 0x1f0c23a43938f2a 0x1db63e284748e47 0x11d23b8c7c908e9 0x1f3423a47778f96)) (q (w 0x14de3f7853688eb 0x16323bcc80f0b19 0x202c2c6477b901a 0x1df641c86748b1b) (w 0x1aca33ac83b0ce9 0x214c3594795909e 0x1ace42886b28f87 0x1bf23a1c85b0e85))) (q (q (w 0x216c1c946fd90b6 0x1c2642a87088727 0x14da148c8550521 0x21543be453790aa) (w 0x1cd640487348efb 0x3223a3c8090e8d 0x1e943a040c99012 0x1c763d2871c8e83)) (q (w 0xac2015c7a50055 0x212c3aa42b18f4a 0x1e9642587b08eab 0x1c7a3d8c84b0ff5) (w 0x212c391471f9096 0x1636425858c8e47 0x1c9a38bc84d0e2d 0x21343a64727909a)))) (q (q (q (w 0x1bde42686f68e9b 0x1c4a3b6c84d0ed9 0x20f43a74713907a 0x1d6641e87588e9f) (w 0x20b23dac83d0f69 0x20bc3d547c5905e 0x1ede41787b68f57 0x1a3e4c82f0fa5)) (q (w 0x20bc13a4007905e 0x1dc6417877084eb 0x1fda3d6c8050f59 0x201440147cb900a) (w 0x1bfe40286fe8f9b 0x1d4a3bbc8050eed 0x1e6439d47538f32 0x1d7e3cc875e8e77))) (q (q (w 0x6a38ac7990e29 0x101c00d447d88fa 0x100e201801a880f 0x6a3ccc8e10035) (w 0x102400d4405880a 0x11e623c801a8813 0x6a240c4810035 0x258c00d47d39222)) (q (w 0x1fde4ab801a8fdf 0x6a3fdc95b0035 0x25ac00d480392e6 0x20264af801a900b) (w 0x6a405c9410035 0x21f400d480d92ce 0x20b6495801a901f 0x120a00dc8a10035))))) (q (q (q (q (w 0x238c24140198032 0x3e0078482905f 0x20ba00ac0150905 0x7dc2c8448391fa) (w 0x1e660f387988b23 0x1de2204c1f70811 0x7bc3bd477983de 0x16360f7858c8ef7)) (q (w 0x1fba3e9c8d70fa5 0x239c3fb47ef91e6 0x1fee47587fa8fef 0x2012401c9091005) (w 0x23bc40448059202 0x202e46f880a9013 0x203a406c8f71019 0x236c416480f90e6))) (q (q (w 0x6e44b801a905b 0x2bf2417c69514bd 0x80458348398baa 0x27cc51083f89077) (w 0x8042cf483d8796 0x80451683009097 0xb8c1708788909b 0x213e17f830303fe)) (q (w 0x1a5451989d51099 0x5400c896e909b 0x25ba428c9bd001e 0xc9a429c13b026a) (w 0x172242ac3cb025a 0x1e4c193485b8486 0x15b42b8801490fb 0x238615086d69143)))) (q (q (q (w 0xf0418948e38c66 0xf0633d86bd157a 0xcea35eca270605 0x294c35448fd9492) (w 0x249a488c35d01e6 0x24d2495c35106ba 0xf8a4a0c92d0866 0x1ad453186e70582)) (q (w 0x137421a86f892af 0x1dda4adc5050a06 0xc524afc5690ace 0x259e17589638426) (w 0x25ae49c85e51265 0x25ce4a485e5129d 0x26f62f285f112f1 0x26c2510c69b13a5))) (q (q (w 0x1b4a513c5d30bca 0xf2c4a148e391c6 0x1a2c4994a2d9186 0x5b437e4a538d0e) (w 0xd1441e46fd85c6 0x2c144f9483d874e 0x297e1e5834505be 0xbb457ec0370621)) (q (w 0x1364532427d84fa 0x3a42774b0789b6 0x56c56684ee964f 0x2e0e14e863296db) (w 0x28cc50c8a570605 0x89c1168788970b 0x2e2635a86e6970f 0xc4c01b829d043d)))))))) (q (q (q (q (q (q (q (w 0x1b6c36b867b0622 0xbb413e83129717 0x2e36072815a84fb 0x9625c7c22b16ad) (w 0x13c25c8c1eb03d2 0xb9c1934b9381d2 0x26aa5cbc117172b 0x29425ccc5f30bd2)) (q (w 0x4540aa4b9b8a82 0x127c319411581ba 0x2e7e3398326973b 0x11825d0c6b90dad) (w 0x8ac2dc44618b7e 0x2e8e24f86d68b7f 0x166a5d2c0d90dfd 0x104422f4ba783fa))) (q (q (w 0x8a41944ba980de 0x2eb62cd88f09757 0x6825d7c1e903de 0x18842cc4bb18302) (w 0xfec200896112e2 0x4fe0a1813e9767 0x2ed61ff83fb09d9 0x183c39188250c4d)) (q (w 0x1f3e39187ce904b 0x1eba143c2870c4d 0xfec013841b0e02 0xb161ed82c48837) (w 0x166a5dbc3df1711 0x105c3824bb98c26 0x11c2dc4bbb8c4a 0xaa41538b56977b)))) (q (q (q (w 0x194076815a8553 0x166c40a8844977f 0x1a1c34c858b0d52 0x2ef60228bbc9783) (w 0xc9a5e1c7371091 0xf0c1924bc58ce2 0x2f262c58598978f 0x2f2e24684930b3d)) (q (w 0x1fd406e80d90a9d 0x153e3e387710df2 0x2f3618b867b0dad 0x64a249c4930b31) (w 0x1a645af4bcf8742 0x2f4630f86d296bf 0x2ee25e9c06f08b9 0xec2014bb98c1e))) (q (q (w 0x2f5e037815a97ab 0x13c2571c05f15c5 0x1fba063c0dd018e 0x1fbe0078019002a) (w 0x2f66101806504bd 0x2b4e0ad8ad304bd 0x65a5eac1f117a9 0x7e42cf4bdb811e)) (q (w 0x121c245870497bb 0x183c30985988e0b 0x2f86111834097bf 0xb2616482cf0ee5) (w 0x6400780151011 0x136427648099336 0x2f8e39b81589337 0x117a5c7c6a1171d))))) (q (q (q (q (w 0x56a5f2c7330f7e 0x2aec10f44f589ea 0x208a5f3c3711536 0x286427948238f26) (w 0x2fae4ea8bde97d3 0x1b8a556c5f51559 0x7c41884bed8c3a 0x18645f64bef83ea)) (q (w 0x2fb64ea85988c33 0x26e400c80151009 0x2fce176831697e3 0x17242e282bd0499) (w 0x164630d859097eb 0x192230dcafd0625 0x2e8c50f4afd8582 0xdc44218be69747))) (q (q (w 0x2ce61ed8b3897cf 0x2fde08483b10625 0x2f9c36a829d1589 0x2f9e1b886b51086) (w 0x231a5fcc53b0d05 0x3a458a4bfb823a 0x103c312859897fb 0x2ed44ac440f8d1a)) (q (w 0x4741e58326976b 0x4741e581b897ff 0xf2411783248373 0x129c2da4c018d42) (w 0x7e418a44ab8956 0x301611d83389807 0xc8a603c28d0411 0x2c82604c11d0796)))) (q (q (q (w 0x142c2e34c0b8d12 0x139a606c5c50a17 0x1cac0984c0f81a6 0xb404e4c11800e) (w 0x2482016c0bb017a 0x1bb4492409d8dde 0x305637689229827 0x1a0a60bc29d143d)) (q (w 0x247c5ae4c1989ce 0x248a5aec34311ae 0x2d74485852306ba 0x2724291892296bb) (w 0x148c60a49c996ba 0xe424e4c9c9124a 0x24821c8c66b0cde 0x93a5aec9190bca))) (q (q (w 0x170e02c82bd0b86 0x288260ac66709e1 0x1e9c20e4c1b825a 0x278c3754c1d8de6) (w 0xc5455e821e93c7 0x278e33d89e2983f 0x1672610c5f11241 0x28644ea84f305f6)) (q (w 0x1a4c54a42fb8d26 0x308e1f086e6952b 0x30962fc858f0b49 0x1f4a3f1c2c10fc5) (w 0x1a7c4e94c2781fa 0xbac5b38ac69853 0x1ad442186d696cf 0x2c9e2088b269857)))))) (q (q (q (q (q (w 0x1aaa02ac055049d 0x48c3804c2d8bf2 0x1f1c23a895b0232 0x140c50885b492b7) (w 0x284650885b8985f 0x1ba437387e31519 0x10445204c319492 0x22645fe89249867)) (q (w 0x30de0358b40986b 0x2c464ed881b1621 0x117261cc2b70dd1 0x6240da4c3b8f76) (w 0x30fe3f584f2987b 0x1efc22d814f0a0d 0x13cc3eb87dd13b6 0x19ec373414f89ae))) (q (q (w 0x44c2b2833b1883 0x1a7c4ed85070a02 0x226261dc4331876 0x13cc59b80e90776) (w 0x117c49287bd1432 0x131434984110dde 0x173c2fc89211232 0x145448b84d70dea)) (q (w 0x244c035851b122a 0x242c1a18ae50a3e 0x21d41b4892306b6 0xf7c45c4c439392) (w 0x1eec4ed8507023e 0x173c2628c3b08ba 0x146c48a84d70dea 0x246c219869f00d6)))) (q (q (q (w 0x2b9428f89131886 0xd6c4858515122e 0x272443a83691246 0x20e261dc9210686) (w 0x35c0a68aa303f2 0x135c3498411029e 0x298a0a6c4330d3e 0x249431b8c2b0afa)) (q (w 0x247c32e868f0b6a 0x244c219869f11ae 0x245c28d89150a3e 0x1bd42e783430a2a) (w 0x248c1ad890b15ca 0x310e4e4887506d2 0x30c4622c0d71579 0xbac2a0857d1662))) (q (q (w 0x2a861db8aa0988f 0x2c7415980890179 0x15c42bf824f015e 0x2d6c5b383390ae6) (w 0x78c5508a491862 0x217c17588d7123e 0x53448c85af1876 0x146c48a851f1226)) (q (w 0x173c1a18515122e 0x242c1b489230dea 0x272443a8ae506b6 0x2246158c348113) (w 0x286446b891f188e 0x1fa440f8c430fca 0x147c48984330a0e 0x2b9428d891509ae))))) (q (q (q (q (w 0x242c28a89170d3e 0x21d41b4892306b6 0x43a044c3431392 0x44004827f1542) (w 0x22e412783d51026 0x47c56382b9067a 0x53448c80890226 0xbac46b891f0b5e)) (q (w 0x145448b86f50b9e 0x147c489851b122a 0xd6c485834315ca 0x272443a83691246) (w 0x1bbc5f389248113 0x17e449088d7123e 0x242c37a80891236 0xda44918ae506b6))) (q (q (w 0x2d42044c9c910ea 0x41c61340af820e 0x14ac29884f0829b 0x7ac0f683248a63) (w 0x247e09285068aff 0x1a0a4e4c9df107d 0x39c0aa4c278b1e 0x564037890e986b)) (q (w 0x116261dc34306f6 0x71403785870986 0xff41bd8c3b121e 0x130c2c34c4387f6) (w 0x31262e786aa988f 0x1a8c1ff83fd123d 0x313651c83029897 0x313e37482c30381)))) (q (q (q (w 0x25a2628c91f12b9 0x31564b68c538de2 0x171262bc21b062d 0xc6221fc641087e) (w 0x27a262cc379042a 0x3cc18140998132 0x317614e821c98b7 0x16fe20083fd0b7d)) (q (w 0x29622d1c5a309f5 0x21f43f64c5f8d6a 0x31861ce8a0890fb 0x318e35a83e11645) (w 0x2062632c55d1411 0x27ac0aa4c678e16 0x31ae0748ad498d3 0x5a2636c349064d))) (q (q (w 0x243a041c1db0106 0x145462841db9556 0x310a555c3ff07fa 0x25744aa8541024a) (w 0x145428d851f176a 0x312c0778a0a976b 0x145428d895d12b2 0x116a621c3fb07fe)) (q (w 0x15cc45f4c518f82 0x1efc0ac8bb5039a 0x1a3c03787371432 0x25543f687e50fd2) (w 0x2aac487834312b2 0x2934355851b0a3e 0x247a555c1250d46 0x25942df882114fa))))))) (q (q (q (q (q (q (w 0x173c30285f9121e 0xffc1fe86a31556 0x2aae24d86328b7f 0xf2c0da87470f21) (w 0x1d1e1a7811d17fe 0x247a5dac42b0b51 0x17d4037845b13ba 0xdec1be890f10f6)) (q (w 0x1a8c1fd83ff07fa 0x754263845893bb 0x2cdc61d89dd02a2 0x227c3fa83bb0f92) (w 0x13cc27680e90a9a 0x11ac1fe8c431252 0x11c423283fb07fe 0x1fb439b812512e2))) (q (q (w 0x1fa43df87e51432 0x546291887b1896 0xffc34b80ef09e5 0x27744b4445987f6) (w 0x76a232c51f12aa 0x119435585cf0c02 0x1efc1fd851f12aa 0xff41ff891f0fd2)) (q (w 0x16fc5d944658d46 0x275428f89550bb6 0x1f9450c84591252 0x1b04291887b1896) (w 0x25a428d89590d1e 0x11c630286aa88d7 0x1b9a2dfc06b02b1 0xc0a3e4c6e315fa)))) (q (q (q (w 0x2b3c0aa489f85be 0x1aa2567c3fb07fe 0x2bf634e83550bda 0x16a25d9c6890d51) (w 0x74c0aa4c3b8b1e 0x31be24c86d29887 0x14fa626cc4d09e5 0xc0a29fc56d0d76)) (q (w 0x12e43744c719466 0x11944b244b7896e 0x1164494897108d6 0xffc48f87e51432) (w 0x14544ae86a307fa 0x2564291887b127e 0x1196629896d0a36 0x1aac2e7860503b5))) (q (q (w 0x1a4c4b0896913ba 0x24a423286c102a2 0x1fa450c87bf08b2 0x2554351891f0fca) (w 0x147c4ae895910f6 0x25b428a851b0a46 0xfec1ff83fd18a6 0x2b340ab4151927e)) (q (w 0x11965f687e483b7 0x1692235c1f90b59 0x19f633e85a918ba 0x141a494c24304c9) (w 0xffc1fe86a91676 0xddc616493f8d36 0xf7c6208a1693bb 0x16642a08bd09883))))) (q (q (q (q (w 0x314e17c877c97a3 0x27d262ac52318a9 0x90c19e4c5d8aae 0x31d616e830298e7) (w 0xc5263bc9db0a01 0x87263cc21501f6 0xf7c1a04c7b8536 0x31fe1b6831298fb)) (q (w 0x32061b6821514dd 0x320e4ca869f1345 0x271a642c6ef1325 0x2792643c9c30dde) (w 0x27c41944c8981de 0x3c00c87fa9917 0x1e223fdc98d002a 0x300419483c50182))) (q (q (w 0xbb41884789864a 0x95422d498d842a 0x872646cb610866 0xab4119403b8076) (w 0x216a647c5b50b72 0x1684562485b8b1e 0x1bd435a88430daa 0x198432d83269923)) (q (w 0x38c07a87009927 0x5400c880e992b 0x2bda407c88b001e 0xe640bf488b8196) (w 0xe6633c8b2282ff 0x177e2ef85f11361 0x1aa257bca4915d1 0xc9a64bc3630d16)))) (q (q (q (w 0x4943518c9993e2 0x9fa64dc9db13be 0x1b4c1508c9d872a 0x3c5f84c9f8dae) (w 0x71c61a4bf19372 0xdc0178260838f 0x26e44808af6986b 0x5fe0bf81bc9943)) (q (w 0x3042651c1051579 0xbfc16f82e30052 0x216a608c4eb0606 0x2eac105485b8bfa) (w 0x1dbc37f874f025e 0x1304324474f8ee6 0x1242834bab8586 0x20fc3c989db0652))) (q (q (w 0x10f2652c12f1092 0x15e43744ca7894e 0xf0c092863711da 0x15fc1948b57116a) (w 0x1d844ef881b1812 0x23fc47a82d51722 0x7b40f585cf0bfe 0x1e4453e89d28af3)) (q (w 0x1a8c4f9812d1953 0x5545e186a89957 0x20e626b8838995b 0x2aec18980cb0f31) (w 0x2d9c19c823b14d6 0xbac47c81e7158e 0x83c5f34caf86e2 0xf7453583111492)))))) (q (q (q (q (q (w 0xdc417581e711f2 0x32c410c8a489963 0x79c1ee8a6b0622 0x32c61b882eb11f2) (w 0xdc447c81e71921 0x32bc47c81e717ce 0xa541304c919962 0x32c637788fe995f)) (q (w 0x13c2648cc91120e 0x10cc2dc4c45988a 0x32ce0f781eb0d3e 0x18845c88ab9175d) (w 0x23c416a8b590d1a 0x173c30085f911aa 0x2e460e48cac9573 0x167265ac6ed1205))) (q (q (w 0x7bc0f48cb78822 0x32ee37888fe9973 0x259e1b6810512cd 0x32f64ea861f175d) (w 0x9925e1cbc302b5 0x98a65fc213005e 0x15942824cc1856a 0x2cbe1238b2e9987)) (q (w 0x33162b2863714c5 0x3244663c6f11205 0xb5447f4c9191fe 0x332e034815a9993) (w 0x228400c800f0f31 0x333665d89028f33 0x16da667c56f1711 0xca2668c78f103e)))) (q (q (q (w 0x7b40f586a91392 0x334e2f288fe9393 0x1ab466ac3c31645 0x22d43c9877d0afe) (w 0x2ecc09688491082 0x1a740f781ed1392 0x27261a8868909ae 0x23744e485f111fd)) (q (w 0x239429189031922 0x23b428e88e90a42 0x17d447f45f18a2e 0x1aac1bd88d511ca) (w 0x147c65d89030b9e 0x299a4e4ccbb1206 0x146c44a88e903a6 0x1da439a86b514b2))) (q (q (w 0x27240f481eb04b6 0xd3c355837b11aa 0x324446e85f110e2 0x2392533ccbb1206) (w 0x299c0378cd78a3e 0x21c4355837b11aa 0x299e65d89030be2 0x23d447886a10af1)) (q (w 0x32ec48185ff0c06 0x17c4438835314ce 0x2eb22bccc9111ba 0x15fc30f862d0cb6) (w 0x29ac5bd83c3143e 0x22d42b98c631712 0x7bc47c81e71812 0x1d844ef876313aa))))) (q (q (q (q (w 0x15e4472806f04b6 0xd4c0f481eb1392 0x324446e85f110e2 0x15e628d88e883df) (w 0x208453e891f09ae 0x23b43508b610866 0x145447288f111ea 0x235430486050c02)) (q (w 0x32ec4818a6703de 0x23740f585f110e2 0x86456441ef9922 0x17c655c88fe8aff) (w 0x1a8c2ffc51511d9 0x10aa45acc9111ba 0xd3c19449c98936 0x148c4388a67824a))) (q (q (w 0x324446e81ed03d6 0x2ae628a88ed116a 0x17c447a8cb319ad 0x1e3c40f86ab0b9e) (w 0x23b40f789071572 0x332412b45f18a2a 0x7a428f88e500de 0x1e3c3b3837b11aa)) (q (w 0xdf443881250652 0x17c41a1851511da 0x7ac64888dd116a 0x7ac53345f183da) (w 0xde404148b583da 0x241c2f88cb491db 0x12f422541ef83de 0x5a2533c5c70be3)))) (q (q (q (w 0x32e255cc13b00f2 0xd2c3544a5594aa 0x2a7c50988b4975b 0x30260f788d903d2) (w 0x18ca648c3750d55 0x32ca65ac4a10546 0x23d447888e514aa 0x173c30086050c12)) (q (w 0x1aac0f788d90d2e 0x157436b4a5586ea 0x21c42918ccc9967 0xfdc12b4c099812) (w 0x147c472806f02b6 0x1e143c387670e6a 0x2d6443880ef15c2 0x237452a88d50a46))) (q (q (w 0x7a40f58ccd1812 0x225212bc1ef11b2 0xe741d386d70ac2 0x15e612b8578912b) (w 0x22560f7889511b1 0x21c412b851d11d1 0x15b447c879891cb 0x23c46698bae8f33)) (q (w 0x2e2425f87990c56 0x187c1508a4915ee 0x23e40f38a0913ea 0x155c0f788d90d16) (w 0x1e661ed81c083cf 0x205445a81e711b9 0xc043bf878513be 0x7b42ab8a09073a))))))))) (q (q (q (q (q (q (q (q (w 0x241c12b88e903d2 0x15e4481868b1962 0xd7447281ef11b2 0x7bc46c85791206) (w 0x1d8c65e8a1e83cf 0x1bbc540839d120e 0x180447888d5105e 0x7b40f585cf0bf2)) (q (w 0x23fc32d81ef11b2 0x1a7c47a869b1206 0x1a6c48186ab03ce 0x2c3466b425783ce) (w 0x7ac18087850ece 0x7bc46c81e903da 0xddc43883430cb6 0x95c1ba88d505aa))) (q (q (w 0x1a6c48186a311ba 0x28e427841e983ce 0x15040778ae103d7 0xe7444a86d711d2) (w 0x1bbc48386b503d2 0x199c32d81ef11b2 0x95c1bb88710686 0x1a8c46e869b1206)) (q (w 0x331c2ff88ff03ce 0x7a61ce8b9a83cf 0x1dfa0f3c1e711fd 0x315443d41ed8e1a) (w 0x95e200877a83df 0x16321bbc4010ef1 0xdc45b345798802 0x17fe62581ee8b1b)))) (q (q (q (w 0x2d7a22cc45903dd 0x1a6c5d947798ba6 0x20be3438afc8ef7 0x2ae2438c37918f1) (w 0x37c37e487b86e6 0x1bf6351885481bf 0x20f2425c6951095 0x1ad41e0483d8392)) (q (w 0x174e2e98bc08783 0x2ffa42ac35315c5 0x7340dc4895869e 0x22d635a8ba28373) (w 0x322246ac6a3123d 0x1a5c5c248d98692 0x23962f78ba891bb 0x1c12474c68f1775))) (q (q (w 0x19741c847058d26 0x23c634d8c0a8723 0x7ba47ac3711855 0x1a7c58848f9959e) (w 0x1d1e0e6874691ff 0x20ea481c6a31949 0x1a8c645483b8d2a 0x24463448910920f)) (q (w 0x21c21b3c3670111 0x175c5c7487185de 0x20e63498838923f 0x1c12474c54711d1) (w 0x21443447058912 0x1dc42f40859246 0x1ec4b74077829a 0x1a542ce407b9246))))) (q (q (q (q (w 0x2e9252ac58b0402 0x168a55cc1e701ca 0x1b5c36d8bcd0cf2 0x168e08483bb0ac2) (w 0x19e414e8aab09f5 0xeec5178bcd0db6 0x13ca084c5610212 0x32d40d24aab98a6)) (q (w 0xd8c35e4acf8db6 0x18f235ec68b192e 0x20ac308876f0c46 0x81c182462383ce) (w 0x2b860f38c1c9057 0x13c4571ca3905fd 0x1b4c36a8541073a 0x2c460ec818095fb))) (q (q (w 0x87c0d181a50016 0x154c517421f9702 0x1f645b04b5f8d6e 0x2054646859c8fb3) (w 0x1f5c3ee881b0f7e 0x1a4c2c584d7152a 0x2e0624d86da96cf 0x241e4ef89db120d)) (q (w 0x10cc0ab89eb11a9 0x141a5c2c12500de 0x1a7c21984dd0232 0xc14633859c89bb) (w 0x27ac4e94b8f8d2a 0x2aa42db4ba382aa 0x1a6c34f89b29553 0x2ea621985b4974b)))) (q (q (q (w 0x4940ab4baf8b16 0x1fba5e0c3571777 0x1ad434147ef934e 0x15442ac87ee934f) (w 0x254c5ba88d28fdf 0xc125bac93d1122 0x2ffe32e867106ba 0x140408c843914c9)) (q (w 0x15aa532c1e71852 0x141a604c76d0ffa 0xca2605c69f0866 0x3da60ec12905ce) (w 0x1c960f386f30e4a 0x10bc54384a908b9 0xa0e141820c9853 0x4944178907107d))) (q (q (w 0x2cec3bd482f86aa 0x25fa510ca21120f 0x17ae4de89a90bd6 0x251a2e5c6430b95) (w 0x1baa4dec69b0d3a 0x1a8c4cf4b3b8c86 0x1c924dec9bd12a2 0x30ae0928129025e)) (q (w 0x210438589d51075 0xd840778c971092 0x314e1758c7e9897 0x67c15f829f1939) (w 0xafe0df8a1d033a 0x1b4a50ec7b90879 0x319e4718c558c5a 0x31e608f81cd02b1)))))) (q (q (q (q (q (w 0x213a0b8c1e702e1 0x79c5c3484f83ce 0x1bce0f386f2970f 0x1bda003c1e7000d) (w 0x79c58346f783ce 0x1c060f38700960f 0x1bfa37cc1e70df1 0x79c3b946ff83ce)) (q (w 0x1dd60f387748ee7 0x1c7a3b7c1e70edd 0x79c13a471f83ce 0x1c1e0f3870684eb) (w 0x153a164c1e70591 0x79c20d454f83ce 0x256e0f3895a8837 0x30423c4c1e70f11))) (q (q (w 0x79c64a4c1183ce 0x79e0f3874e98ff 0x14464478511133d 0x1d3e30086051345) (w 0x322637f875d0469 0x322e448837312a5 0x8ca646c3590111 0x3045de86ff0eba)) (q (w 0x90c2fe85c68467 0x21c1344c958b1e 0x166c2478626993b 0x80434a858b14aa) (w 0x1c3e379870e994b 0x32c610586ff0ea1 0x207265cca6312a5 0x162c5d7841105f6)))) (q (q (q (w 0x162c61942fb8d3e 0x1a8c0928ba29867 0x11d265ec0e91977 0x19c42db4cc78e02) (w 0x33263c9881b0652 0xc125c0c4991701 0x1a745d64ccd8402 0x2eb633d86d28d3b)) (q (w 0x6925b8cb710111 0x2a72669c2a30542 0x2ad42cc4a9d83e6 0x335e1b782b8956b) (w 0xc0418180251961 0x10d463f837699b3 0x1bdc3944cdb8866 0x73408f8ba28e53))) (q (q (w 0x9dc13d83be99bb 0x33861b68a9a99bf 0x2a0a671c0c10e49 0x2a0e19f833b0476) (w 0xdbc5a84ce586ea 0xe9c62d4ce7820a 0x10346634c5b8d2e 0x13b407880e119d3)) (q (w 0x10bc26b868516d2 0x4941934685886a 0x33ae16f86a30692 0x1ed63e387b50879) (w 0x29d2676c12d0659 0x4741914cef8456 0x3bc0ab4cf18456 0x33d639b815699e7))))) (q (q (q (q (w 0x20ba67bc6711751 0x15419d482f8456 0x1cd40e340558672 0x28763808a1c99f3) (w 0x235267dc0390855 0x169267ec3290ce6 0x22201dc5a70076 0x13543414cff96b2)) (q (w 0x4945cf88d49a03 0x20fc4ed88490f26 0x145428f844a973f 0x1de427f83229a07) (w 0xb841718b869a0b 0x342638087b89a0f 0x1ca685c41114a9 0xf7c591470f8e1e))) (q (q (w 0x8ac682882e9a1b 0x20fc40d88490f26 0x2abc3268bae905f 0x343e5c382589a0b) (w 0x2c2a5b3c5e316cd 0xb443834b0b86ca 0x344e4ed8c0a9a23 0x345664786ff0eb9)) (q (w 0x345e1ad80ef11b9 0x270430c857d0da5 0x26e430b861d0dde 0x186650983008c2f) (w 0x187610086950601 0x26e63c387df164d 0x186610086950c31 0x8724e0c41109e5)))) (q (q (q (w 0x301c2cc4a13806e 0x104446e4c078b3a 0x150c4cd4d1981de 0x2e1c2dc4d1b8822) (w 0x7f4167825e9a3b 0x1f3e3e784c69a3f 0x348608c80dd02ad 0x348e10184190b39)) (q (w 0x3496116843b0ef1 0x349e3b782290df1 0x34a608c81230e01 0x33f2695c36d139d) (w 0x33f60928041007e 0x34b62c384d10a4d 0x5ca697c0490e01 0x7ec42741738716))) (q (q (w 0xf143b7438b85fe 0x96416e8be09a63 0x2f86385876b0602 0x55a018c0310855) (w 0x972699c05f0246 0x34d621e80410092 0x2884280804719c5 0x20fc4ed84d70d36)) (q (w 0xe6a69bc1ef0ef6 0x640bb86bf07aa 0x29c3e983b104fe 0x235c17580a3014a) (w 0x15cc5db40a58c2e 0x73408f8cac814f 0x342465346bf8d36 0x34e657084ec9a13))))))) (q (q (q (q (q (q (w 0x34a4380843b0a0d 0x1074295899a9a77 0x93a4cdc7af08ea 0xf7c0e080510576) (w 0x26d215dc1d918fa 0x13b269ec8ab18be 0x224a249c4170926 0x20da69fc89d18fa)) (q (w 0x9ce30a82730e42 0x1c864578c5f16e5 0x2d5c3bc84af0c79 0x20c414385d304a6) (w 0x16da129c2a91052 0x15cc46942878c7a 0x12be29688368553 0x2ee42dbc25516ad))) (q (q (w 0x15cc15d463d8c22 0x1de60ea80748577 0x2d5e3b887f50a99 0x34a429887f90a99) (w 0x20fc4ed85070a02 0x13c4279848d07f6 0x35064208a1909ae 0x34d4236c46d0a99)) (q (w 0x1c8637887209a87 0x350e3dc87f91a85 0x2dcc4a780a7119d 0x1a2435f8d458de2) (w 0x1ec42b54d4786ce 0x1bb42a647b1895a 0x123435f87b10fe2 0x14c426b84f309e2)))) (q (q (q (w 0x1a243bd88411432 0x11d438a80748f63 0x352e07487209a93 0x184c1394d479a8e) (w 0x2f7c295854e9a9b 0x104454a84350e0a 0x275450c84d711ca 0x3b442387c11082)) (q (w 0x346c21e454f895a 0x353e38087b908ea 0x331a609cc5f1825 0x8ac48f8c1d0c22) (w 0x9545dc876c9aa3 0x287421e8c1d0f66 0x104420c8cfd1aa2 0x13cc5e08531091a))) (q (q (w 0x1cdc3c9868909e2 0x21044ea8a191092 0x235425685ff1036 0x276c09289d309ae) (w 0x354e34d877b107e 0x188c3b781fd0ba5 0x1be41e283c90c22 0x206c692882f123e)) (q (w 0x2f7c6a74623907e 0x2394208854f0e0a 0x21044ea8a19143a 0x3b425688470f82) (w 0xfac12e454f81ba 0x2154114805f0646 0x3b406e86230a9e 0x1cdc3c986891aa6))))) (q (q (q (q (w 0x12b42ff88490ed6 0x4944e984d711aa 0x1a6c3bd883f13b6 0x75467e8d4887d7) (w 0x14c424684110832 0x13c427989e51782 0x235425685ff0d12 0x1a6c09289d309ae)) (q (w 0x3a460988988a9f 0x20fc4ed891d0a9e 0x1e4c39b88411432 0x351c1f5877b1092) (w 0xa9c11c43eb86ce 0x1c8a153c25b04be 0x15346a087f1095a 0x13c4279848d0a62))) (q (q (w 0x153e4208a1909ae 0x3222ffc04904b5 0xb9c0e881cb02e6 0x1c543808075172e) (w 0x106467e84750e76 0x2f04298848d0822 0x1a2427884f313ca 0x274c26b88d5095a)) (q (w 0xba2311c69b024a 0x20dc417c20d04da 0x1d5c3a8852d054e 0xddc037842f12b6) (w 0x34a457086f70dfe 0xff40918119024a 0x256e24689db0a02 0x2efc5cbc3f704bd)))) (q (q (q (w 0x2b845e0c0210052 0x256a609c3fd0866 0x46409280071a9a 0x276c28083fd0246) (w 0x234c1758c7c92b7 0x12346094d4792a6 0x304c5e0895a9827 0xbd434484f109e6)) (q (w 0x2864424876b0e6e 0x135c34d85011082 0x4643bd883f13b6 0x256e1b58a210246) (w 0x83412e826b0471 0xfe25e0c2a70506 0x9b4135828907a6 0x34fa136c283041a))) (q (q (w 0xf4e4a782eb18be 0x88c1e986ed1a8d 0x1d44378826d04b6 0x52c37b86ff0f2e) (w 0x256c07480ed0292 0x1dac3d183eb05ea 0x46409281131092 0xff4510811f0246)) (q (w 0x276c26b869b0a02 0x5261b5877b107e 0x35345e984a908e9 0xfec694800715c2) (w 0x52e27f8119024a 0x843b58029172d 0x34cc246814b177e 0x211c3e084f30a62)))))) (q (q (q (q (q (w 0x1a6c17a83eb107e 0x1a2427888490e6e 0x1dec4208a1909ae 0x2efa136c14906d6) (w 0x13442c343d387ee 0x7143d4897d10ca 0x12b4037806500d2 0x9b42838157195a)) (q (w 0x14c42a083fb091a 0x1a6c34484f109e6 0x212439b83eb09ae 0x20fc4ed88411432) (w 0x5242b2836b0ef6 0x1d5c3a88bc080d3 0x1a20a4c6f70dfe 0xa0c12e40699a96))) (q (q (w 0x66c05c426d84b6 0x53403b80a3037a 0x2943cc407790be 0x8640bc809704fe) (w 0x25e18b819f034a 0x5341d88c570fa5 0x6fc125824702ee 0xf7c63e85730576)) (q (w 0x246446b889903b2 0x1a2435f88b907d6 0x49448682eb0226 0x185c03480891442) (w 0x842288ae08147 0x56c0e980a2814b 0x140408c8123014a 0x243c1f5869b1442)))) (q (q (q (w 0x20fc4ed88490e6e 0x1a2427884f3091a 0x1dec4208a1909ae 0x149a051c0690112) (w 0x1a9405ccae1089a 0xfac0a384fd09d2 0x13c4279848d121e 0x1dec4208a1909ae)) (q (w 0x48c08c86890112 0x235c04b414d80d2 0x2d3204bc61705d6 0x1dc04b83b107b6) (w 0x56c0ea885f09a2 0x7420980211226 0x44c092890d029a 0x1cdc1f5891911ae))) (q (q (w 0x13c42a084f31092 0x1dec4208a1909ae 0x22e40ec80a30aca 0x1a434480890d7e) (w 0x11443d4401d8c2e 0x141c0ab84ad0042 0x2c54053892480ef 0x494486801d1132)) (q (w 0x22e4051853100ee 0x243c1f5869b0d7e 0x276c4248737123a 0x13c4279848d107e) (w 0x210450c84d70d12 0x7603480890ef6 0x12344e9853100ed 0x1a626b84f109e6))))) (q (q (q (q (w 0x25e23184670ad5 0x249200ecd4b0039 0x12dc26940a3948a 0x5e650b88ba829b) (w 0x312c10086c905fd 0x67e08f8d448337 0x11d20deca21024a 0x21044ea8a1d0c7a)) (q (w 0x6fe1fe883f1036 0xfae45d80a71279 0xe9c17f463d924e 0x1e66376863c8f2f) (w 0x51c00e8b710379 0x11cc2a641bd8d4a 0x21966a9863c90bf 0xbfc30783a70a9d))) (q (q (w 0x1c2c34d8c4b0402 0x1a2427983fb1092 0x1dec4208a1909ae 0x256c35f886492b7) (w 0x52c03b48658d12 0xfec69989db126e 0x1bc0e9815a80ef 0x46427f8ae11a82)) (q (w 0xfec42487371a66 0x135c27884f3091a 0x20da0a5c8411432 0x29430a861305c6) (w 0x256e283815700d2 0x1a6c43280770296 0x211c3e0883f13b6 0x14c442487371a66)))) (q (q (q (w 0x13c4279848d07f6 0x210450c84d70d12 0x1f4230414b8ef6 0x170c416824f09a2) (w 0x70415e8051015a 0x285433d82f30dd6 0x11d4252817907be 0x24dc2b281131a52)) (q (w 0x1ec428340519176 0x1afc45d81d900a2 0x354c42b889b124e 0x1c2c34d85930336) (w 0x14c441f89db1092 0x13cc24683fb0816 0x2da426b868909e2 0x28640de83830296))) (q (q (w 0x745b8877b1082 0x2e2028c6a5028e 0x34cc0a384fd0232 0x13a403b895b07f6) (w 0xfec2988d3313b6 0x135c27884f3091a 0x1cdc34d868900a2 0x20fc4208a191092)) (q (w 0x2dc43bd88470f82 0x6f43528147003a 0x1de08f863c80a3 0x3bc03ec6f11271) (w 0xf4a028c051003a 0x13cc014825f0e6e 0x210450c84d701da 0x1dec424876b0d12)))))))) (q (q (q (q (q (q (q (w 0x1a940a3801d16e2 0x11d2028c05100ca 0x81417f40ad885e 0xea435e40b9874a) (w 0x29c50b892505ba 0x32b402087788297 0x1c54694850702ae 0x44c0a541798d36)) (q (w 0x5e423a84ad0a0e 0x10643118411121a 0x1cdc3c988470d36 0x243c41f89db1092) (w 0x13c4279848d123a 0x28640de853109ae 0x22e41c1877b1082 0x1a940a38b710d7e))) (q (q (w 0x1a2400e890b01de 0x52c486417980a2 0x5e40348113024a 0x1a6c1c186bf1172) (w 0x20fc4ed88490e6e 0x242c077891d121e 0x1dec4208a1900a2 0x1a940a3801d16e2)) (q (w 0x317c448401d8d12 0x215a0a5c87710da 0x52c39081798a42 0x164c00e85450a86) (w 0x21e4053886e8337 0xf4e0948127037b 0xf8443c8c1b10dd 0x221c3218ae915ee)))) (q (q (q (w 0xf4c38084750872 0x7bc5078a0914d6 0x135c34d8501008e 0x2242230c61710e6) (w 0x7443b84610dda 0x276c24685411442 0x13cc0cd8419107e 0x1dec4208a1909e2)) (q (w 0x230a0cdc4d70d12 0x3512268c943014e 0x14844bf45c3824e 0x104435ec6f10c7b) (w 0x2864279819b0dd7 0x135c3bd86891082 0x9cc6a88a1c8337 0x184c41b80c5000e))) (q (q (w 0x66c30a846f08e6 0x740f784190822 0x123440d88490f26 0x210450c84f109e6) (w 0x276c28080470d12 0x135c34d877b107e 0x1d645e0419b9442 0x9ce39187c70e96)) (q (w 0x223401482d504bd 0xf4c2a280a508c2 0x1dac0f788910296 0x11c24685411092) (w 0x1dec41f89db0a02 0x21dc51084d70d36 0x11be2b6880e87a7 0x13c427986ed07a5))))) (q (q (q (q (w 0x1a243bd88411432 0xdbc52343d389ae 0xc7c13647158206 0x1d7c5e04759906e) (w 0x15e62bc83770e96 0x2dd43afc52109a1 0x11c5708129024e 0x9ca3bcc48d03de)) (q (w 0x3142bc88370a5a 0x14b43ac41498292 0x1bfc23a83770ea2 0x10cc0a481290e02) (w 0x135c3bc842f08a2 0x526023848d03de 0x18f2139c36f0679 0x84014825f05aa))) (q (q (w 0x288434481490826 0x276c28088490ed6 0x135c34d877b107e 0x104c2178cc68293) (w 0x13cc37681488af3 0x1a244208a1909e2 0x66c1e984d70ef6 0x17ec58c4149803a)) (q (w 0xf4e37889b68337 0x66c4d841498292 0x1dca0cdc9a912fe 0x185c5aa4759974e) (w 0x1ec612585c88ef3 0x2f720a4c3670291 0x219636d8bcd0c3e 0x3c42a28549198d)))) (q (q (q (w 0x7c012825e921f 0x22441b7895292b7 0x1ad452c889c948f 0x2c661758272962b) (w 0x2d56360814b162a 0x1bb45b4cb1912a5 0x10bc3e7845e96e3 0x2d545b8888c972f)) (q (w 0x256c12d82d50446 0x44c69b801f004a 0x1dec424876b1442 0x97405a807296ab) (w 0xf341e382390592 0x12c42178439036e 0x1d5c6a6890f094e 0x1bdc37f80070e22))) (q (q (w 0x62c0c781870e52 0x7bc3448b5501e2 0x1c743a4876b0182 0x276c28080471092) (w 0x135c34d877b107e 0x291445740739442 0x18543098836830f 0x63c5cb863c831f)) (q (w 0x22344e285470a86 0xb4c16a831f030e 0x7c012895b04b6 0x15040f786891a6e) (w 0x21243b58a2109d6 0x1a6c28088470f82 0x20fc4ed807309ae 0x222423044b18ef6)))))) (q (q (q (q (q (w 0x7740f2885c88c3 0x15cc1f08b4c8c2b 0x24044338b4b14d6 0x44c16982d50c2a) (w 0x185630b85411412 0x1dbc0fe843906ed 0x63c12c8837121e 0xf2418e83210d66)) (q (w 0x62c26b83f9078a 0x1c042a585450322 0x30407886ff0df2 0x1854230418b808e) (w 0x151460d831b0a82 0x14040c580f10a92 0x1e8c3b584d713b6 0x28843bd883f1092))) (q (q (w 0x2714344869b03de 0x12c42a5818b05aa 0x740f7868900e6 0x1dac3d18a210292) (w 0x20fc4ed85011092 0x1ce26b869b0ef6 0xbfa0c5c5211305 0x189a0c8c1fb074a)) (q (w 0x20ec17f828f851e 0x7a4426431d8402 0xa9a0f4c4ed1096 0x2822230c4510866) (w 0x12c648088af14f2 0xab432c46158c2e 0x2dca156c2cb04ba 0x1dcc15282ad0c2a)))) (q (q (q (w 0x150c41b862905c2 0x113c12b852d0a8a 0x29457084330af2 0x1a6c344820103f6) (w 0x21243b5883f09ae 0xd843bd88451066 0x20a437f848d0a82 0x1bc418e40a58e02)) (q (w 0xbfc23086c715c2 0x1bdc4148757014a 0x1c2c3b581ef0e02 0x13cc24689d51092) (w 0x1a244208a1909e2 0x20fc4ed8501008e 0x288426b869b0ef6 0x29c46440a586c2))) (q (q (w 0xfc412f42ad9292 0x2940ff802105fe 0x210450c84f30b86 0x21243b5870b09ae) (w 0x1a241b08a210ef6 0x10bc20e40a587a6 0x1fc43fa87230f56 0x522165c48d0a9a)) (q (w 0xfe2052c01d014a 0x9741e6870f039e 0x1bfc37c82c90ede 0xf1c1c9431d83de) (w 0x336c12b85b3063a 0x135c296852f106e 0x3d40f780e30dfe 0xbf417c81fb0402))))) (q (q (q (q (w 0x328458f89b085fb 0x1bc4633894f1202 0x1f0c1c28b730c2e 0x10cc66d88370d5a) (w 0x1bb426b869b0d12 0x7bc5c3831c870b 0xe4e290888c863b 0x12141c285c392fe)) (q (w 0x80417c82fd0a9a 0x20fc079869b0d12 0x1dec424876b0f46 0x38c07a872906c2) (w 0x7bc0238c7f0ff2 0xbf637886ed0a82 0x2dcc30b86f10961 0xb2412c8239054a))) (q (q (w 0x1f0a1c2c36105c2 0xc0441b839f0a5a 0x1a242198cdb070a 0x20fc07984d70d36) (w 0x1dec424870b0ed6 0x1d5c37f8c7f06c2 0x150407180f50dee 0x2f844a743858dda)) (q (w 0xfe41e186f106c2 0xb2412f870f039e 0x1e8c1b082e105ee 0x12c60f786ff0ed6) (w 0x2e1c50e84631a85 0xfc41d2839f04b2 0x1a241c284b10602 0x1dac07180f501e6)))) (q (q (q (w 0xd843bd88490e16 0xe1637681ef18fe 0x2f2c2cf828f1099 0x44c34482fd070a) (w 0xd843bd884113aa 0x20a407180f50e52 0x13ac0f7804718fe 0x217a147c6f10dda)) (q (w 0x3cc376828f08d2 0x7bc0238c7f0ff2 0x151c2a187c6851f 0xe162ae88a885fb) (w 0x24044578a791965 0xa945b986170de2 0x20dc35686b10ede 0x10bc66d840d0f8e))) (q (q (w 0x3cc26b869b0d12 0x7ec1b0877b107e 0x1574451446985f2 0x167e2ae88ae8963) (w 0x38c37c84690b85 0x13b40f7804701ea 0x1dec4208a19051e 0x1bc434484d706c2)) (q (w 0xb24148831c88d3 0x7bc37f82e105ee 0xe941cf8d0e8523 0x2874148830107e2) (w 0x2b84231848f0922 0x1dac3d1846908c2 0x1d5c39488490e16 0x38c07a80470dee))))))) (q (q (q (q (q (q (w 0x286414784ed03de 0x135c1b0877b1082 0xa4637889b70d12 0xfe40df81ad0a6d) (w 0x1c3c11c81cf0872 0x189c12f825904d6 0xb8417b859b0592 0x1dac3d1866d0ce2)) (q (w 0x20a437f87291092 0x7bc02386f70eae 0x21044ea82011772 0x329c15580b4837f) (w 0x3294049876f0e1e 0xe941cf825f04b2 0x6fc18083f107e6 0x80420884171772))) (q (q (w 0x3cc37686f10522 0x212438e870b0ed6 0x31fc41487b913aa 0x38c02386f90e32) (w 0xa3c27681ef01ea 0x1a6c41f89db0a02 0x1dec4208a191442 0x24e34484d706c2)) (q (w 0x24a0dfc70f054d 0x24e2049c0a5003a 0x6b40cb407380e6 0xeac14581ad87f2) (w 0x73e0e4820d0506 0xfe41d583a1170d 0x96438780b50362 0x2d60e481ef04be)))) (q (q (q (w 0xfc4164816f032d 0x121c2488a1d016a 0x73c2308ae108c6 0x7243ab87511a9a) (w 0x1ca437b86ff000e 0x1cc276802719c6 0x24c00e81ef0d12 0x1e8c05280c10de2)) (q (w 0x212438e87410ed6 0x140402388411432 0x1a6c3bd883f13b6 0x2d61b38a2109ae) (w 0x6c61e383cd0edd 0x27c155870f04b9 0xe840c2876f036e 0x1be40d881c907f2))) (q (q (w 0x5bc5ed409f83de 0x27c1f882c905a6 0x1cc2768a95082e 0x1c0e487191a9a) (w 0x338c39486f90dfe 0x7bc344802503fa 0x3043788093003a 0x1d243b587a3014a)) (q (w 0x210450c88490e82 0x20fc4ed8501008e 0x288426b869b0ef6 0x1ca0dbc0b506ce) (w 0x73e1b386f10126 0x1c3c1d5808b0359 0x3040f7825f013e 0x94c0df408b8392))))) (q (q (q (q (w 0x1bdc3ab808b05a6 0x105c67187290e02 0x73c2768a95004e 0x11c05a81b71772) (w 0x27544ed881b0a02 0x1dac3a487411432 0x210441f80c10f46 0x1bc43bd8a211092)) (q (w 0x1a6c34483670dda 0x29400e81ef09ae 0x210c189408b8126 0x27e231846c8127) (w 0x12342bc8257095d 0x286c27884f30402 0x1a6c26b82df031e 0x117a052c4330d12))) (q (q (w 0xf142448a7504aa 0x20dc29687c30a9a 0xb7c26b820119b6 0x1dba05ac4eb0ff2) (w 0xe7c0d6c259044a 0xb7c18083f1074a 0x89415782b0836f 0x1ac40f382c90792)) (q (w 0x13b441b840d0af2 0x18ec05280b519b6 0x28643c9842f0866 0x63c42387c11082) (w 0x1a2434d84d7107e 0x316c38088310dfe 0xd543bd88490e16 0x2d60fd820105be)))) (q (q (q (w 0x13c4279848d15c1 0x73e1158788837f 0x8e6231809f1a71 0x2d40df81cf143a) (w 0x316c0db820103f6 0x1dac3c986ed0de2 0x210450c88490e16 0x1dec41f82df031e)) (q (w 0x1a2434d84d706aa 0x2d638087f90df2 0x6de29683890f85 0x224a129c6d10b55) (w 0x2d2147c8d30aba 0x4bc094801d03de 0x3d40ff8a1a816b 0xe7c16481ac8523))) (q (q (w 0x6b616f8301074a 0x8e212ac25514e9 0x2d211cc7010ff2 0x1dec424870b0522) (w 0x132c5f840b586aa 0x27145bc88670c56 0x26a446785730b0e 0x2dec3238a628557)) (q (w 0x2d2c2ac857317e2 0xabe30b89c51202 0xaaa17bc58f04a5 0x14a41fc81c5055e) (w 0x97432c84750642 0x1144227840d0166 0x18fc48784ed0816 0xa24146828b0142)))))) (q (q (q (q (w 0xa0c140826b04de 0x135c34481f9041a 0x1dac3d1812d0636 0x210450c88490e3a) (w 0xd543bd88451066 0x1be438d87011062 0x4a437f842f0ea2 0x243a050c433025e)) (q (w 0x114418f84ed031e 0x20da059c25f04b2 0x23c18f819702ea 0x13b4228840d04b6) (w 0xfc416983f700e6 0x1c643a0812d0de2 0x1bfc12b86f90e72 0x10bc05080b30866))) (q (q (w 0x140405a81491a6e 0x1dac4208a1913b6 0x20fc094812f1092 0x22c1aa8a210ef6) (w 0x1a6c26b801d03de 0x28405982cf0d12 0x2864424876b0d12 0x2d40a48d371082)) (q (w 0x4a400e81ef025e 0x276c280842f1442 0x22c1aa877b107e 0x1a12047c4d70d36) (w 0xc7c0c788370d5e 0x152c276845104da 0x1dac3448257011e 0x34dc4208a191092)))) (q (q (q (w 0x1bfc3a880b50292 0x4bc00e81ef0252 0x276c28084331442 0x22c1aa877b107e) (w 0x243a047c4d70d36 0x23c2088a9517be 0x4a40f78689085e 0x21044ea8a19025e)) (q (w 0x2d40a4801d1a6e 0x1dec41f89db0a02 0xd5451084d70d36 0x6141fc408f8116) (w 0x1bc404785c28143 0x1bc42e1408f803a 0xc941c688368167 0x256c16a807282eb))) (q (q (w 0x9c27688490ed6 0x140405a8149011e 0x288434d883f13b6 0xd543bd88411432) (w 0x1ce34484d70116 0x1fd40ff87970a99 0x4ac23a87710e02 0x26941568569024e)) (w 0x117 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(14,6198651001501764984857),(21,130868728892618215167950853),(22,515044718053547161499015979150),(24,954875284611965065),(29,71335183677961894102401192),(40,50779349004302458756079641),(42,69520245219352135872135336),(52,255945842735248666623579901933974877940053347114598420),(57,50779349004306307181355049),(59,54406237067031450715627543),(61,74960817064825511073480744),(62,12080586804),(65,55616823417926319323906193),(66,9150490359409638965264),(68,11274756136),(69,126716557165374018108884779197061483176002535707095590379540635668),(73,626468388828075952280349982868),(75,192420910833694),(76,4462669916623847844076646281920645),(78,11275313192),(79,1567320846287626268),(80,792300365559098929319363436565),(81,8117382636334270611496),(82,20742020900957972802504272124466314922152062111475870476681222),(83,16980041887),(86,1010191111911895880212456988738),(87,8449437547608159789189),(89,8120762392),(92,11363649243757330931732),(99,102762974726246477106176019),(100,129660319644891343849947155),(111,124824616379946375282081811),(132,1139536064345972893),(138,84627943571735746252578835),(159,9150553435095270719608),(165,684615316571127832),(166,941364485729796240),(167,160632553102207862073846506903507935895572),(168,1491011),(169,2352987320683521356116354364768264),(184,2150128559605231334346751075393563),(185,10404369016175280226331),(186,562197980131838572073289304580090375847974),(188,8412526029662826569780),(189,75566055071195379098968221),(191,4503234731599910820776388678795406),(195,1139531664151412764),(197,138548733771848),(199,15237542093418975084594),(200,11363446580124294914068),(205,7305658312306623021128),(207,544983387291721751),(214,4505289588553670359312412563298211752801804324),(216,1783483730783207455),(219,1837536825943236669),(220,10551960978765486694414),(222,1139494272232570904),(223,462803294846866626547828058846120799944708),(227,84626873647068122326442006),(231,28317910111549796070663083291575642686887773126660),(237,12580931673594418855944),(243,1900382778440186671201445867715959339278727740152667586564),(244,38094356418408053957462773665469095983150990270505),(245,11400610305692517679124),(246,93393873249063318258499606),(247,548888),(260,10773132750418941878276),(261,10773348923201055662084),(270,810742502202318980),(271,37887460549781589250162963966414004372),(272,1026919682631049348),(281,32702415020820246538968495897277609186466591842308),(282,10847144907794660253702),(283,10847144912192706764806),(284,31058292597391631235933698760947387991805860560900),(294,819750800968704134),(295,1035923583082487942),(297,76473007717346079250292900),(298,6287839149721705668258651084988425),(299,222108194734179),(310,49187358565167906968323662714765377540),(313,6752323580377926148246),(314,1806001728584532012),(318,8412562077158187901096),(321,10773348927599706152964),(323,60819442201985711515046592591381774374),(327,995382387389218844),(328,93091752605228492617228293),(331,1139511872942645421),(339,49187399129987718734583325122975825926),(340,138553431392286),(342,1139536056761630750),(344,130870278536229392593764366),(348,828762948898250902),(349,69519986937905258561773718),(351,318541185977412686956187226029941211709588),(354,71937838568131166416920721),(356,1819512527466668073),(357,168797668292200872429664898447055129903108),(372,14905230450026009223186),(379,76473081517833172970610852),(381,18278994567687549706001363487534030901),(382,119688268305299409180672066),(383,11363464596172608667668),(388,3514653),(401,11437260579666835849238),(405,11437841544018766643222),(406,2109625640725028670359478737354774),(435,11275280441),(443,224307217989731),(450,1139536064882180124),(453,419247152002633912475250924964772682301446),(456,309517654471344368206515503124),(457,13489799192),(460,14161526943),(472,8633927506343123763357),(480,1130504673687732372),(489,991339),(501,824257696177225758),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(519,107599010100150317097787465),(525,25390246441303524251942918),(526,11953940561512800755716),(527,11953940565911115702276),(533,954875284611965060),(542,12027736546106405347334),(543,1044962122311262409),(548,1035945575865450695),(549,963883583378350214),(556,186922681524277),(562,103669669163025493486485572),(565,1062977070777794597),(567,1004415980292735000),(568,136904567095465),(570,15053020595190753755202),(572,923326993851793540),(574,932334193106534532),(576,986377388634980484),(577,119860593524899),(585,7221379653189394876021174654615629),(597,108203214755541699263078479),(600,1139532215181967388),(603,14027448510),(616,1139520661719793694),(622,12618036865012607426579),(627,981902380739747986),(631,1531274456545656852),(634,13171227487801616531464),(635,139104998891581),(641,1540282755446259734),(644,1265563178176659478),(645,9187550532977523704007),(648,1117009813630009368),(664,12544308439912179998740),(666,2793757),(671,120960977617050),(679,34438015136444262051601588012094350313549832814596),(700,144294679154210597108698960016868626284550),(703,9335097462319832539309),(710,1121500773102297223),(712,15436906723),(719,139103052890140),(721,1139536614101786781),(731,7261394825205866787613915752996873),(735,84627500849877976820662289),(736,8560320698774472663204),(741,1044962120431952038),(745,4464598511229094789156),(751,126451958227017),(757,125357748330601),(760,1076477972109123718),(763,109959283810345),(767,732891937947944985687117332487),(779,235),(780,93997708987587075187818537),(781,846777897163571333),(782,93091014622876103306788905),(785,21545109864193517660498571838316161814590811080188342594379796),(787,13429788193594314162220),(793,130307430383788),(794,138554371571884),(798,10268573768),(804,131407076245678),(817,11437981192440921907222),(826,129359564235807841105625138),(830,70126147096801536703266948),(832,950360688727212182),(846,13872496542763148828725),(857,1819522427433730106),(862,10268647496),(863,299616552193145462059228667924),(885,689117270219857989),(889,1751936540138848260),(890,136904768413877),(891,1769950938648330244),(892,1787965337157812228),(893,99135643779503741924089881),(894,11437373169657520209951),(895,1823994134176776196),(896,1842008532686258180),(897,107598678076773038304157764),(898,15385052987366054699085),(899,262470492037476332793191841836),(900,126033542186047456325828627),(901,3547445),(902,124825944559043676800860182),(905,3252489),(906,1139511323186667673),(907,3219725),(911,1751958533056086060),(912,12147695644),(913,14352044320389790793794),(914,163423802254450952530827460612),(915,3219733),(916,163424406791147737239764647940),(920,2629913),(922,3514649),(923,3547417),(925,3350811),(926,19275672131039408277628379748389519372),(927,846777897163399315),(928,3547421),(929,3383583),(930,160630060596891669320068071977207424327702),(931,35666779914242887426195481),(932,3547423),(934,3219749),(935,1121524411662123108),(937,3350821),(938,3186983),(940,549955457943075926825608593813626308378665),(941,3285287),(943,1139494823196540958),(946,3449129),(947,3481897),(949,3547433),(950,14499618272979467206722),(952,14794766178158820032578),(953,1819512527466643500),(954,1842030525603495980),(955,14942340130748496445506),(956,626473526762809314453939830934),(957,13872496536164938457144),(958,126035018231867610875183154),(960,2531609),(961,153522700824955426951527661588),(965,2548009),(969,3547447),(970,1801508028924248122),(972,810714457004474398),(977,3547457),(978,3187015),(980,2150183033198643116711202311913476),(982,3318085),(984,8560329705973257527431),(986,2150187984958800258232302042628102),(987,3285319),(991,3481929),(992,3514697),(993,1837536825943212090),(994,3285359),(995,14610298737421724516418),(996,137454390329550),(997,3318109),(998,3318111),(999,277330608654923736974124138512),(1001,756685010740740136),(1004,12581143384562709635110),(1005,833250051756556328),(1007,3514709),(1009,1076461478293684399),(1011,1139511873076871343),(1013,103065206253218178899132484),(1015,1139536064883048548),(1019,900800198816596040),(1021,981901280825409620),(1025,1134987379439861884),(1026,80273342496880),(1028,981902380337037398),(1029,819735405523927094),(1030,1035908187637710950),(1031,981897982155882520),(1033,579411555725583813176189960340),(1034,3481957),(1037,3383655),(1039,3481959),(1041,2941239),(1042,307042983687519092713074475052),(1045,762606126775057607192802918405),(1046,810728206269186100),(1047,8194816467083355486296141260275716),(1049,3481969),(1050,76169374120719644240347284),(1051,124826092412252981700476978),(1052,31133566489239492302766102),(1053,7221300422609028972431230869250068),(1054,3209981195945246973981),(1057,76473192018133288295506082),(1063,3434472669205577010997255577311419464090288134),(1064,1117012568181407864),(1065,9150409303414520447096),(1066,10330424401798990340103),(1067,8412616116498780954676),(1069,1040457421293019305),(1074,59155777806808923694313832570239623236),(1080,1031423831812808851),(1085,6752269527285920596103),(1086,103669742742809814099181590),(1093,8191075032088595030158),(1098,11437512780695877181465),(1103,93091568025198314727579668),(1104,128657827397767),(1114,16980222140),(1120,711649014467035166),(1130,12617964804669589348377),(1132,84628017489329076144701465),(1134,126033652947595385855451156),(1136,1139548160584810669),(1137,1139548159980830924),(1138,99135643833552435346219033),(1140,15385147564608570695757),(1142,54710129053215347442876561),(1144,36573474445607390108893204),(1146,76473745623137274023026850),(1148,35061985017088740197318676),(1150,70728949673531531723030678),(1151,124825649627337670324174870),(1153,113944468601473584639393799),(1155,12655011427300108050488),(1159,2150165700526935801809428260470790),(1160,299617156656046276470695698461),(1167,13208364209366676987945),(1172,70126220762173494038659208),(1173,100067638714425),(1183,36574286156389827649929238),(1184,8486403092793753395252),(1195,1139532763999158430),(1199,122407650373614628820762655),(1201,6789217068525546537093),(1203,824258248953766021),(1205,1026919679208005684),(1207,1116972980930379896),(1209,1026920778719633462),(1222,8449455565305607004329),(1229,4549814823795215719099586932846231245245923332),(1235,139103389237426),(1244,93393246221910892936929305),(1246,136353804632183),(1248,102762974766778877578125332),(1252,1067469673342738564),(1253,12618036868861838114889),(1254,1035927977974374454),(1255,855785096552554646),(1256,6936804533563372576901),(1257,12618104422856248696854),(1258,3416421),(1259,232759024105024499357919133704),(1260,11363577188362450542617),(1261,3383639),(1262,1121523316177690777),(1263,3383607),(1264,292179541232660548004851425302),(1265,8191210151072196845702),(1266,84628017358724685541613588),(1267,15973728467),(1268,544759509646406076895413289100),(1269,2810137),(1270,10367601645863683375126),(1271,19608019699756604890786126845876289553),(1272,1540282755446104086),(1273,93694961032856553415680031),(1274,16980476124),(1275,12544308438262644121620),(1276,12617964806318856790047),(1277,1387154318519672857),(1278,1062970470419103796),(1279,108203214782563847118823494),(1280,10268639304),(1281,8053653528),(1282,2810197),(1283,2629941),(1284,16980345020),(1285,12654988898856275050516),(1286,833265447134494760),(1287,139102986346669),(1288,103669742931986839857840166),(1289,810742502202318997),(1290,828762947891486870),(1291,828762948696793238),(1292,3416405),(1293,11363739315200122454036),(1294,252563344724350999821138575364),(1295,16980476092),(1296,36573843389496063554945046),(1297,85772175212572),(1298,6936804533563641110676),(1299,126451958227045),(1300,7010591510957722353799),(1301,59848580340445931772117127),(1302,900819991636017215),(1303,1139548159443640477),(1304,833250047327371304),(1305,3416373),(1306,833258850064728118),(1307,84931318742799567664070676),(1308,2793781),(1309,103065206019002957306298388),(1310,2352969988615760595349256127414292),(1311,2924885),(1312,2353017036080758018233946767392788),(1313,1026904286045216792),(1314,139102986346653),(1315,9297992278594801811480),(1316,1053947328447479970),(1317,210474592166826171374978236436),(1318,136904768397481),(1319,1044936279962443912),(1320,139102986403949),(1321,125356406153333),(1322,107598235332395619655786537),(1323,12544308434413078077460),(1324,139104999612573),(1325,10201538584),(1326,1121498015665127448),(1327,35062058772539289297477652),(1328,93091568128783305247465492),(1329,16980492510),(1330,255925562459845447475708817036282975138932281755877380),(1331,574474002033391393989526339718),(1332,76170960756909156876255428),(1333,9335106447525834768546),(1334,16912449657),(1335,828762948898160788),(1336,9335097462319832735940),(1337,9335097462319832735908),(1338,93696104730989123407880230),(1339,11437512780696078565407),(1340,9335106447525364908189),(1341,1126024165750956215),(1342,3514711),(1343,2810167),(1344,10920981453922841731110),(1345,579413369151215735964855189654),(1346,15790975923781733097497),(1347,12617996332616766767159),(1348,1026920778988101686),(1349,1400671166997774358),(1350,138000387637410),(1351,89464680084048367610806280),(1352,103669742715787666243502102),(1353,100067638190105),(1354,12544240884268099321929),(1355,810733700538114069),(1356,8412616117598292582454),(1357,846777897297813668),(1358,8634116660276118233255),(1359,11363577185613537116185),(1360,8449437548707872874653),(1361,1121496924677243028),(1362,1044961022799282245),(1363,1044961022798503973),(1364,59489240650539215899052608955766726694),(1365,567647482688692376538747111976438147227685),(1366,125351372595241),(1367,99136086627470547662479430),(1368,990912328638914717),(1369,11400340056725499576328),(1370,2353026940507877404993407586697224),(1371,7379400237759766667285),(1372,14942159953224739758086),(1373,1121499673590669445),(1374,828761849185280148),(1375,93090424309049696622772249),(1376,1139514621721182236),(1377,12138209819673881657352),(1378,1121499673590669476),(1379,1121500773102297238),(1380,9335097462319832473764),(1381,6896593738639138200502571868241940),(1382,2793753),(1383,76472970796818189708927124),(1384,2810165),(1385,2109509262572796317218077564633096),(1386,215427259092119380839597547540),(1387,215426352397754669868924583958),(1388,89464679944436779162320904),(1389,130869356172006858332340249),(1390,2352987320683521464206593913700372),(1391,12544240880419607183380),(1392,247610980104290664207699984388),(1393,12580949705037439074324),(1394,100066832883737),(1395,11437373169657520111647),(1396,16980492478),(1397,6715326459403781218327),(1398,84627500849877976820645893),(1399,8560320698775009263749),(1400,732891031327367257607480066073),(1401,84931429423264009921380372),(1402,1126024165952250003),(1403,9335124486663490076834),(1404,1044961022799618212),(1405,6936804533563037032601),(1406,42041906553441637925973017582591311892),(1407,107598678076773038303895588),(1408,12214837302),(1409,14362320982),(1410,93998262389909286474366996),(1411,262468981064678267941168398340),(1412,2292093041385106970130536821104660),(1413,89464347903039054343880729),(1414,732894658104826098746225115161),(1415,963859941059395735),(1416,8043618174189278814354),(1417,6715317451105014849557),(1418,1139510773430009884),(1419,2352969988615760482746069625782280),(1420,824258248752439446),(1421,1121523316177813670),(1422,963857191877664901),(1424,292188911588520833979833827348),(1425,16778772639),(1426,272378244514514778272773226518),(1427,102762421323924269040902169),(1428,6896583820305423996690734640431124),(1429,896317493198864519),(1430,12654934849062871531528),(1431,8781695141208258961583),(1432,287233222348656069942127542292),(1433,59155777727579552254229880347520966724),(1434,1130506872912519316),(1435,6896645719727749085483170653683780),(1436,8523224525002509770911),(1437,1126026915335356591),(1438,963880278937100359),(1439,1022420481855627428),(1440,99136086640974748669059080),(1441,1022418282630906004),(1442,125352446599209),(1443,8523224525002509566087),(1444,2109625640725028683870277619466262),(1445,819742001116930071),(1447,1135011021691650204),(1448,8449437547608159715461),(1449,16644022392),(1451,307041169708493860410606764060),(1452,466985),(1453,70728949673533180990472342),(1454,1026913082138239016),(1455,139102919237789),(1456,13208332683068834390054),(1457,19608161693956502602547372067463077910),(1458,954848893111279751),(1459,255046176864326375480163336233),(1460,76169005104757981714546742),(1461,12544348966810663952413),(1462,227806659411186194648897060872),(1463,12080619572),(1464,76169005104757981714522166),(1465,2064505),(1466,9297717489193711812632),(1467,9297978755151536250903),(1468,9335115476717939490980),(1469,8634076121282402074783),(1470,8486322015906839584791),(1471,9298185943824139460677),(1472,139101979844796),(1473,130307430383781),(1474,2089303615528630488800877460267028),(1475,2150190453584585897409895756611588),(1476,16980361406),(1477,76472970796818191319736488),(1478,84626873552491430371459077),(1479,2109620692288900960889202582781972),(1480,20106967047813606726473275486045913108),(1481,102762974726246480931430425),(1482,93696104730989123407626259),(1484,1117018059497611305),(1485,139100838273117),(1486,130307430523052),(1487,933442456142904113722590421017),(1488,139102986404027),(1489,2393557092255555536847344857432084),(1490,136354877857879),(1492,886400735498763035597200875593),(1493,16040902799),(1494,139104060407987),(1495,886400735498763035597402202185),(1496,4462669911486872350414054800638092),(1497,13872496543862660702264),(1498,574473397570472581674774593668),(1499,139103120580767),(1500,13134604256868827963428),(1501,84628017358724685071810568),(1502,108203214755541699262603271),(1504,27041058897632974585024688894688022616954728660996),(1505,13909097250749998596104),(1506,93696104897625608222597142),(1507,93698798207825464135139366),(1508,107598678076773038438522948),(1509,107598678058756989990314020),(1510,9335043396581295685780),(1511,85835910052570501870682124),(1512,7221164292122016912313637610954820),(1513,99135754491495030974652441),(1514,108312969494662),(1515,84627500849882925092773908),(1516,732891939054749633958316810245),(1519,13134604256868827963460),(1521,15975132587005468393480),(1522,10367538587771379154952),(1523,626472924144776577593654968482),(1524,15385107021765288689684),(1525,15385107033861393260612),(1526,126034796825896133218549828),(1527,103366442524835),(1528,119860593524848),(1529,846779546430898324),(1530,70126220951332925597876358),(1531,579420320474669516182225436829),(1532,1126024166489415858),(1533,7895918079571503816727),(1534,12544348966810663755801),(1535,11363739339389378265108),(1536,11437445227251558137903),(1537,828761849185075237),(1538,7010591510958326538409),(1539,59156568563266547544185103954687098884),(1540,32040039506528530462162974),(1541,12618036865013211799574),(1542,1121527164670107874),(1543,981902380739747991),(1544,28135200088440560893257154114077716359591950999558),(1546,12544321962256001310740),(1547,139100838797477),(1548,75566202636138020875944082),(1550,93696104843579114092019731),(1551,68915560935102388437680260),(1552,756671264898752552),(1553,137453853073567),(1554,1121526065091354820),(1555,1126026915805282482),(1556,6937396204549923920748881704837128),(1557,215421516141055859897210675204),(1558,136904701681848),(1559,2393596711475411674350242536931350),(1560,70730351630587482458128546),(1561,2353017036685331608505703947599892),(1562,6789194545579406041221),(1563,99136086640974748669124625),(1564,122058542817455),(1565,1044962122512498852),(1566,5801001907481576369783034735730710),(1567,2353026940507877405000005461770260),(1568,999900284628230294),(1569,10330428898801078157332),(1570,6896474881886486121721952455008338),(1571,122060555944017),(1572,16711614569),(1574,2352969988615760613365304105779220),(1575,8191210148874247463062),(1576,15827774829740914409480),(1577,846777347407683732),(1578,1139548160047939757),(1580,8449455562006065258644),(1581,11363577186163293044765),(1582,16980476117),(1583,16980025501),(1584,16980344893),(1585,16979976351),(1586,16980082845),(1587,1139548159443828909),(1588,12654718653737749102612),(1589,215427259092119380839597580313),(1590,767558489956258394258014412822),(1591,1139548160517578949),(1592,126034796609696959604080660),(1593,8523224525002509721750),(1594,93093892567155380354195476),(1595,15237542081323005001798),(1596,10330568525233336295432),(1597,810740302977540228),(1599,15089819494550180372486),(1600,1031424932129874068),(1601,1035953272983052388),(1602,138552693104724),(1603,16913465464),(1604,252559716987521837668862312452),(1605,9297992271997732044824),(1606,11274756149),(1607,59488916131983744046680402108340305926),(1608,136904768413865),(1609,11437508280944943357974),(1610,1071983720276615337),(1611,13872496543862660440089),(1612,6937351642940008279125071646613526),(1613,124825059254943575884357657),(1614,70125113957525223174865049),(1615,76473782516625421978943650),(1617,6789217068525815013509),(1620,11474406290286256496662),(1621,232759024658453856363122958367),(1622,2454463750953809414853244248834068),(1623,57128534157826009028919432),(1624,247607956756593339174915981316),(1625,139104999669917),(1626,15906668685),(1627,881448370657337264749968695332),(1628,1071978769319690294),(1629,232759024658426834214059188244),(1630,232759024658426834214059221017),(1631,70124486754712069675851909),(1632,70124745022643199228035236),(1633,12618577314011262107670),(1634,16979451999),(1636,71952842199211978329579463414175285270),(1637,84626873593025476285333521),(1638,762606126775057607192803090452),(1639,16980304062),(1640,93998336402091954316001318),(1641,8744747577974843482260),(1642,16778518591),(1643,824258249356419222),(1644,3434472668208656014158568672651578567322386438),(1646,292182262238226994243993542676),(1647,103915929854108),(1648,846777347407683748),(1650,616564868735153834017265303702),(1651,8449433044008532385925),(1652,17614096571487847391846150224063021060),(1653,11437373172956055117849),(1654,2109625640725028670359478737354783),(1655,767558491468922935149192454185),(1656,767553956484439344097144332313),(1657,84627943571747290721992712),(1658,15975132583156976353288),(1659,886400735498763035596462563379),(1660,129659360427713059084247062),(1661,954875284611965077),(1662,6937351642939749885092600892956679),(1663,1376313),(1664,137454121533523),(1665,136903023714438),(1666,3992279860610786933614043718385138235538481222),(1667,2150190453584401461496005454520324),(1668,252564251418715710793019604996),(1669,881444743842984925567394422825),(1670,16778715295),(1672,2292174755704676234238832587186222),(1673,15237474523479968129046),(1674,3991994021096221501340137090413146846458331140),(1675,15384967400829514850329),(1676,1032472521277227706945060118553),(1677,102763306875734995457712201),(1678,32702415023542671729326757736682564768141433520132),(1679,89464348029144242225225736),(1680,84628017489329624021360648),(1681,881448370657337264749968433157),(1682,108203325431501441642864647),(1683,17613609726801645310645872814238875652),(1684,15089828501747556081668),(1685,855784546662424726),(1686,614085362986068507580593012881),(1687,15089756444154457636868),(1688,14610298722576773791788),(1690,54172044679000361373051270024059551785),(1693,67963718160773255194799747774682382340),(1694,1035927428419862556),(1698,8120614942),(1701,815218058711998485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c3168a491711 0x185c35a86d31202 0x15042b2808b011f 0x22e1b081ef138a) (w 0x7241fc82e10591 0x15341e183a718b6 0x1ddc3b887f51712 0x150404789a5055a)) (q (w 0x22c28384ad138a 0x1e8c2b281ef0d36 0x20fc4ed88490e16 0x13cc278848d0a62) (w 0x1dec4208a1909ae 0x15e2045c68906c2 0x23a05ac40d086a 0x3cc2b289a90b3e))) (q (q (w 0x141c0958c7e8293 0x135c20680b508ea 0x6162b4856701c6 0x1cc04581491389) (w 0x1f2c04f408b803a 0x189c41283a7104e 0x14c40c882ff1796 0x80426b84f11076)) (q (w 0x65e0ee88928293 0x141c106c0410bfd 0x159c23a8c7f0256 0x7a2135c4d70ad2) (w 0x233a0f4c9d51432 0x105c135894f176e 0x15940f784d703d2 0x1a244ea82011772)))) (q (q (q (w 0x21243b588410d36 0xd843bd883f13b6 0x9ae01e825a83d3 0x27540a481e91389) (w 0x212438588411432 0x7bc03983610ef6 0x9aa0a4c689003a 0x7a61068507008a)) (q (w 0x31ea045c1490115 0x1bc404540338066 0x7d40f983388117 0x836031845c8293) (w 0x9ae0fd83ad05fd 0x1bca137c2e30e01 0xb2c3f885070252 0x322145c48d0a9a))) (q (q (w 0x16ec12b428d8252 0x11d411288370966 0x1c040f38795014a 0xa3400386ff037e) (w 0x1e4c42383a30312 0x20fc0c782911036 0xc0c29889030d36 0x13c4279848d05be)) (q (w 0x210450c84d70d12 0x21243858a1b03f6 0x14c414583610ef6 0x210450c84f109e6) (w 0x2124385829113b6 0x1a2434d883f031e 0x135c3bd82df1206 0x95422e40a586c2))))) (q (q (q (q (w 0x12b42548239078a 0x14cc403856b0f86 0x7ec0e78377106e 0x1dac3c986fd035a) (w 0x211c3e088411432 0x1a2434d883f031e 0x1be437f8c7f01e6 0xb7c48180a501c6)) (q (w 0x1c2c14881ef09ae 0x1cc1b0877b1092 0x22aa052c01d0116 0x15320e7c6d70aba) (w 0x1be40d642398a56 0x80450d80e30dfe 0xa440c78903014a 0x1a6c344808b05be))) (q (q (w 0x20fc00e81ef09ae 0x1dec424870b0ed6 0x141a045c6ed06c2 0x1cac25685690262) (w 0x135c63f800708ea 0x1e07180f503de 0x29621a806308b5 0x2f020d6c22b0b75)) (q (w 0x3142838c0b08a2 0x64a12ac41d0e02 0x1dc43fa854d07ee 0xe3c1c381ef04be) (w 0xa4010802305d2 0x1d743d382550006 0x1ddc39184750ea2 0x1dac4ed81ef0d36)))) (q (q (q (w 0x123429888490e82 0x210450c84f109e6 0xe26b86890ef6 0xa4010875b054d) (w 0x31409887290e56 0x12cc2b485070b6a 0x7bc34d8003095a 0x1dac40d89db0ce2)) (q (w 0x210450c84f31092 0xe34484d70ef6 0x832062c751105d 0x1ddc20e84ad0952) (w 0x40f480c50f5a 0x14c42468003000a 0x28643e084f109e6 0x212442088470ed6))) (q (q (w 0x135c34d86890ef6 0x741b389db03de 0x1dea001c08b00e6 0xf4c001883f06ce) (w 0x5b409380c88007 0xb240b88bce818b 0x96c12f8227059e 0xa40108023054e)) (q (w 0x15ac0e480c50e02 0x11d45ab875d0ffa 0x8e24687770eda 0xab4064c6f1011d) (w 0x7bc011856916ea 0x22c00e85410aca 0x21243a0876b108e 0x1a6c001883f031e)))))) (q (q (q (q (q (w 0x13c427980730a62 0x1a243bd88411432 0x1eb43a8402389ae 0x11422e826d083a) (w 0x12b42548507007a 0x114283403d8002 0x1d4421a806304da 0x401e87770f52)) (q (w 0x13cc298848d0046 0x276c0c787c109e2 0x20fc423876b1432 0x1a243bd88491082) (w 0x740f784d70d36 0xd9c001808b00e6 0x141c21d8d348007 0x7a4052812b0506))) (q (q (w 0x1ecc07080f1121e 0x1ddc3b68b570ea2 0x200a011c4eb09ae 0x7c45ad81350276) (w 0xbac5378b51157a 0x22444d68953148e 0x24a01ec617127a 0xbac446890106de)) (q (w 0x35c01e894f0c2e 0x1692022c07d0de2 0x38448740938cee 0x22c00e80448263) (w 0x15e43da40038006 0x1bf4283822b05ce 0x135c096856915ce 0x2b9c11483d3008b)))) (q (q (q (w 0x276c42487930d36 0x13cc2468531107e 0x286426b868909e2 0x5b61aa877b1082) (w 0x29ac0b8c64314c5 0x1ad436b89011362 0x7a637881938c2e 0x12b4106c4b3035a)) (q (w 0xf4c60442558aca 0x4a45ca428384aa 0x206c34d82828517 0x8412d4283907e) (w 0xa4660e87010052 0x1504298828300f9 0x1a2427884f3091a 0x1dec4208a1909ae))) (q (q (w 0x2dcc0f7816d06aa 0x9c05a8a1c82db 0x66c00f845e8507 0x8c09884890e4a) (w 0x1bc44db828309da 0xa2c11182290456 0x7bc34483cb15ce 0x2864424876b0f26)) (q (w 0x10b442387c11082 0x20fc4ed812d0a0e 0x135c34d83550ef6 0x8e2b3856902da) (w 0x8a40cdc04104d9 0x8a40cd850684db 0x66e3a686f7025e 0x1f2141c62d0439))))) (q (q (q (q (w 0x302c0f442a78116 0x1e94115843c8557 0x1d4c3d3826d0522 0x119c239899b083a) (w 0xc5c17b89b084db 0x1bc412f89a903f2 0x20dc16e82e50592 0x1a6c38086ff06ee)) (q (w 0x102c06b835503de 0x33544494291804e 0xaac14880e10516 0x1a6c34486b514b2) (w 0x10d4424876b0f26 0x1dec41f89db1816 0x9b422884d706aa 0x7bc34d868909fe))) (q (q (w 0x21243b587930aca 0xd543bd88411432 0x3862998473004e 0x18dc3388bc70dd1) (w 0x6b611581ad0b72 0x16ac2d6858f0c19 0x7e418b86d11352 0xc7c16486f104b2)) (q (w 0x7a441b82dd05ca 0xd5435281ad06ee 0x1c0420580d71036 0x9c0f780c10dfe) (w 0x1e4c03985650d12 0x141c09788490ed6 0xd543bd883f13b6 0x113400e84d70d36)))) (q (q (q (w 0x141c060812f15c2 0x11cc233853301c2 0x740f784d70d36 0x20fc4ed808b00e6) (w 0x38601383550ef6 0x8ac604840d0879 0x30c60e8507031e 0x66c3db80050252)) (q (w 0x3842b587fd1002 0x7bc26b869b0d12 0x1e4c0458073003a 0x20fc4ed88490ed6) (w 0x38601383550ef6 0x15440d6c6f117e1 0x38425282550ab2 0x1dec41f881b0d36))) (q (q (w 0xc011816d06aa 0xa9c00e80730116 0x19c41e4828681c3 0x64c11583290646) (w 0x15ac40087c50de2 0x159434d84ad09fe 0x20fc40d88490f26 0x14ac2a083550ef6)) (q (w 0x66c07881868327 0x1dac2b586f10ffa 0x30429585411092 0x286427681930a0e) (w 0x7bc01186891082 0xd543bd883f13b6 0x8340b684d70d36 0x38427685410326))))))) (q (q (q (q (q (q (w 0x159426b869b0d12 0x20fc40d88411432 0xc01183550ef6 0xa9c00e80730116) (w 0x19045f8400394da 0x185c13f402394c6 0x38630b88128183 0xec20b6c61714f1)) (q (w 0x185c53441878c2e 0x66e30b8a488327 0x2dea0f4c61714d5 0x185c421420d8c2e) (w 0x96630b8b5a84ab 0x3a136c61711f9 0x185c00a400f8c2e 0x6630b8018802b))) (q (q (w 0x2fda13fc6171141 0x185c5f342878c2e 0xa9e30b88f48523 0x327a155c6171861) (w 0x185c57b42af8c2e 0xafe30b82be8593 0x2a72167c61719c9 0x185c54142e78c2e)) (q (w 0x5d6172817485d3 0x1dca17bc00f1059 0x1bb4001431d8792 0x4c4279400384a2) (w 0xc8616a89c4863f 0xc9600780191015 0x286454a85211285 0x135c1b3877b1082)))) (q (q (q (w 0xaaa1b0c2510006 0xdbc55e831503e2 0x1cc2b2836105d6 0x135c34484f101ae) (w 0xd9c3bd88411432 0x9440288a5b04a2 0xd86128808b00fa 0x1ad4507819b0dcd)) (q (w 0x21cc43b889110f2 0xe26378894e870f 0x9ca1c6c5491811 0x7c40f9831502be) (w 0xdbc1758a0f0556 0xe1c5b98389071f 0x159437683610a82 0x944028808b00e6))) (q (q (w 0xd86128808b00fa 0x20021d8c0191005 0x15ac1e483c504ea 0x19c461586fd064e) (w 0x124c10181fd09e6 0x135c5ab8bcb082e 0x7bc045869b0d12 0x1e4c376800300a2)) (q (w 0x21044ea8a191092 0x14ac1b083670ef6 0x296a13ac25100e6 0x298a1e3c25100a2) (w 0x1bc445743f18c82 0x286437584ec87ef 0xc34484d71082 0xf1c12883670ef6))))) (q (q (q (q (w 0x6400a880c878f 0x15442ac8023001e 0x243c02284f2881b 0x9d414582290a92) (w 0x135c2b483cb15ce 0x1440f7869b0d12 0x210450c88490f26 0xd9c3bd883f13b6)) (q (w 0x1cc1e3852b06c2 0xf84106404584a2 0x21dc4378a0f1712 0x125c471427590e6) (w 0x1b4c0ee8587087b 0x28241d989570d6a 0x1142c982750636 0xd845b983c70a82))) (q (q (w 0x22c03985650006 0x22c03e825100a2 0x21d2001c3d304a2 0x230200ec003003a) (w 0xd2c48140458026 0x1ce63f805185be 0xbda045ca051815 0xba213ac019002a)) (q (w 0x31021b0c13907be 0x278c0e043c78272 0x4e41ef8a170106 0x643e9408390f6) (w 0x162c2cd444f801e 0x11861f080c088a3 0x255a231c25518a5 0x83c5ce446785da)))) (q (q (q (w 0x316418c8a1f0dae 0x5fc0e044698d6a 0x21e2055c1370156 0x22ea0bfc92701de) (w 0x1ca236c86f01de 0x2ef4647407389ae 0x1c04020850688e7 0xdbc1b6801c891f)) (q (w 0x47c2478c78895f 0x1a6c26b836901ba 0xdde3ba8376891f 0x2b9c1458d2f0a0d) (w 0x302423a83cb025a 0x17461489828997 0x44c0ee81690a42 0x12b42b4850711a6))) (q (q (w 0x30ea275c69b09ae 0x541d845378bfa 0x16cc11a43b1801e 0xc9c19483c90b3f) (w 0x123c23a45b389fe 0x61c4e8448f9812 0x4f42e1c23b1006 0x285c0a483390282)) (q (w 0x203a2ffc2eb07be 0x190c32082af0ab2 0x1ad44398a631712 0x1241958b228c1b) (w 0x352c2784615943a 0xda43bd88411432 0x185e34484d714b6 0x16cc1e286b30ef9)))))) (q (q (q (q (q (w 0x14061828b0a0e 0x160f780f71856 0x132a061c4350a0d 0xc5207bc5690ace) (w 0x185a2d9c1f503e2 0xd444a746278dd6 0x286437888410ef6 0x1a2426b862709da)) (q (w 0x18a61f08b888c4f 0x316418a81e908ce 0x99231dc2150b66 0x2eac0e0463f847a) (w 0xf84627466d8dd2 0x1a1631686d48cef 0x77433b81e9041a 0xde431d46af8d6a))) (q (q (w 0x1b1e60589a28d63 0x1bc449086b11351 0x210450c84f101ae 0x189c1c483510ef6) (w 0x1594001868909ae 0x3112313c61716e6 0x1dec42082ab1432 0x1a2426b808911ae)) (q (w 0x1bae25782eb0006 0x28aa387c5b308c5 0x1e409d8b2b1756 0x139c01189a70812) (w 0x298c1c785510ab2 0x13a438780fb0de2 0x259c25782eb09fa 0x185c31386eb8dd6)))) (q (q (q (w 0x24e230bcb730aca 0x21da313c88d01de 0x1c6654b886d01e6 0x1c6e49980ef1109) (w 0x286427886f10c4d 0x185c495877b1082 0x2cea38ec4d70d12 0x27fc11a472387c2)) (q (w 0x9c40ba84ad0966 0x20dc29986b31812 0x28220bac75d1036 0xc041ce85210962) (w 0x1a6c54a81750b2a 0x1c2c5b986c10006 0x201c04b8183107e 0x9c02886ff00e6))) (q (q (w 0x13c4071815109da 0x135c34488411432 0x1e4c1c482df0dfa 0x185c495877b1092) (w 0x44c36341758e3a 0x28240b686770e46 0x23cc1c288c9083a 0x1bf404b81e102ea)) (q (w 0x1cc16f87af100e 0x5442b2818302f2 0x20fc4ed88490f26 0x286427884ed004e) (w 0x185c495877b1082 0x1ad438e84d70d12 0xfda013c38916e6 0x13b4013817901e6))))) (q (q (q (q (w 0x1dec4208a1909e2 0x135c34486171256 0x18dc37440278e3a 0x5d633b820c812f) (w 0x1f20bcc12f0185 0x7840cb42718c2e 0x10763788920832f 0x2ac45f845338006)) (q (w 0x3041f08399096e 0xed41de89010c56 0x28242c386d3119e 0x1bc445786b50aba) (w 0xb7c07986fd032e 0x15941c4802704e2 0x13c4424879316e6 0x24ac3bd88411432))) (q (q (w 0x1c7426b86890c2e 0x286431384f0804f 0x24e41ae877b1082 0x9c6378868909ae) (w 0x13b446781850c79 0x20fc50c89db09e2 0x24e41ae877b1082 0x1a6c34484d7176e)) (q (w 0x9c138814703de 0x9e2b28b730c2e 0x5b400b800d1181 0x224c147887b1412) (w 0x29c36081971172 0x1fda0c2cb8907ba 0x9a138c017001a 0xd4443c40278de2)))) (q (q (q (w 0x17fc459428f86d2 0xd5c48344b791a6 0x123a30bc4d711aa 0x20fc076873713b6) (w 0xa3c3bd86bf1092 0x544013852b0d12 0x33f4380448f8ad2 0x27940ac811501da)) (q (w 0x4561ab812d0d36 0x1be4076862300d1 0x6ac14583230092 0x1cdc50c89db022a) (w 0x210441f88470f26 0x185c1ab877b1092 0x4b4001869b0d12 0x9c2a08a2e822b))) (q (q (w 0x5e430a41ab8d6a 0x3b406e86f91a76 0x1e4c50c89db09e6 0x20fc24688070ffe) (w 0x2d5c2b588491082 0x4941ab84ad0ef6 0x135c0a588930c2e 0x9c295869b0d12)) (q (w 0x296a30ac6b50d82 0x152460484ad0c2e 0x14ac6a281ab0c2a 0x6ae5b98151004e) (w 0x21e458a8549091d 0x13ca247c02716e6 0x45452d46158832 0x1c842a487c708ea)))))))) (q (q (q (q (q (q (q (w 0x14ac0d58569091e 0x288a08ac151004e 0x7c22f818b148a 0x276c3e084f3000a) (w 0x20fc42387931432 0xd443bd88491082 0x20043e687270eb6 0x151c244848d0ffa)) (q (w 0x1a2426b8c090ad6 0x14ac2a080030d36 0x35140a38151004e 0x29142754005822a) (w 0xc08180a306f2 0x288c20984568147 0x4bc09486f30146 0x211c4ed87c10a0e))) (q (q (w 0xd443f8877b107e 0x12b425486ed013e 0x150434d84d7000a 0x351408a8151004e) (w 0x77437888ce800b 0x22e450781748147 0x230a0d5c8d7124a 0x16cc61481e90cee)) (q (w 0x13ac0b4805d1412 0x44c0d583790a42 0x135c34d84ad0a0e 0x2402247c0030aca) (w 0x7cc13082c70cb2 0x19dc4ab44eb8c3e 0xc3c0b384eb03d2 0x1ad436986d70766)))) (q (q (q (w 0x6ac1bc848f14da 0x1f0441985070226 0x20fc423884513b6 0x12cc05183510ef6) (w 0x152460484ad0952 0x135c6a280050a96 0x15042b280030d36 0x4540a880270a56)) (q (w 0x59e10a8536800b 0x117c4c186b112f1 0x35c00f84930a42 0x141c02486710e4a) (w 0x2b9c37e828b09e6 0x28644ea89db0f82 0x210441f88470f26 0xd441e5877b1092))) (q (q (w 0x135c5ab8489091a 0x51c0a8869b0d12 0x2d4059401f825a 0xa2c28380f109e6) (w 0x1e4c50c89db01ee 0x1dec4248841107e 0x7c2a483510796 0x1bb41c4812d0a66)) (q (w 0x4540a380050ad2 0x1a6c34484d702a2 0x16013852b0aca 0xedc0c3819b1809) (w 0x1261758c53003f 0x2ce0f98b0f0679 0x289207bc3690d7d 0x4561ee819b030e))))) (q (q (q (q (w 0x83c0d5ccaf0631 0x9cc19c81610336 0x904139416185d6 0x83c03f81aa876f) (w 0x123e09d83b68357 0xc492838f0039 0x12606b804889d7 0x17fc25b80b301ee)) (q (w 0xbac27e8183148a 0x17fe12a8a08896f 0x285a30bc8b3112e 0xda44698cad0226) (w 0xaaa358c69b01ee 0xbac50780a70166 0xaac0e986b08557 0xe1c25b861701d2))) (q (q (w 0xbac18d868909fa 0x1b9a155c4eb095e 0x3c41044387866e 0x28644ea84f30b3a) (w 0x260c5bf8b61103a 0xe1c12c82810a42 0x88c12189b50b16 0xc34484d702c2)) (q (w 0x78425783c11902 0x24240a3831b007a 0x5741db880281e3 0x1d4407880fb020a) (w 0x78430b854912be 0x7bc27584af05d6 0xaac0a3838f16ea 0x159401385410dda)))) (q (q (q (w 0x170a078c0050636 0x21ec6958339026a 0x24241758103022a 0x66c0d5880282bb) (w 0xbac1398339026a 0x17462841619212 0x2d8421981691042 0x88c12189b5070e)) (q (w 0xf040c5841102c2 0x51c18d803d10f6 0x200a0aec4af02ba 0x57407d8105091e) (w 0x13ac155838f01e2 0x159400282eb0dda 0x1603e80270a82 0x6ec0b682d9016d))) (q (q (w 0x25604a819d034a 0xaba078c16d1411 0x1ad40aec6e707ba 0x1064020807482c3) (w 0x141c0ab81cb0822 0x1c4c08f815500d2 0x151c29582fd1812 0x28a2020c4d709e6)) (q (w 0x5cc14640758276 0x13cc01486f90516 0x14416f8073060a 0x1a6c34484d70696) (w 0x21243858793108e 0x5ce39d88411432 0x1a24311812500d1 0x47c0e341ab8d36)))))) (q (q (q (q (q (w 0x249404188d28377 0x8260a389251916 0x1d417981011005 0x75c1ef8a170412) (w 0x24944698c8b0272 0x31fc2794075828e 0x30242b5848d100e 0x5cc3f942098a56)) (q (w 0x1a24104809f0ff2 0x286426b80510a56 0x6f444841739082 0x1c7c11b82b0837b) (w 0xfbc1f283a50eaa 0x12cc3f882e10b6a 0x2ffc17f84ad096a 0x2d5c2a6815b060a))) (q (q (w 0x123401080290002 0x206c22c84f30a9e 0x20fc39b870b1432 0x325c1b188491082) (w 0x135c37681bd01de 0x14ac001869b0d12 0x153a000c005004e 0x276c03480410c2a)) (q (w 0x20fc49f87371432 0xd8c08f88491082 0x1a2426b80ef192e 0x1401380030d36) (w 0x60008a5b0ad2 0x1a6c1b1811f1721 0x40798d4514b6 0x22ca000c0050d12)))) (q (q (q (w 0x227444b86ed02c2 0x15042b281e10083 0x30e09580c2837b 0x13cc181841304dd) (w 0x1a2426b80c3000e 0x7bc2b484750d36 0x8de377897e800f 0x3e4080804502c1)) (q (w 0x11603a80a7030a 0x24945c483dd01e1 0x9c40b0418591ae 0x12e4269426f9306) (w 0x2c45b98a630b0e 0x117c37b871100e2 0x21ec290826f0186 0x35c07a80e3030a))) (q (q (w 0x1214244848d09e6 0x1bb4022856916ae 0x1a6c34484d70712 0x14ac2a085650006) (w 0x210450c814703de 0x211c3e0883f13b6 0x40de835d0ef6 0x31d2022c027000a)) (q (w 0x4e40418a1701ae 0x1594022804080e3 0x219a020c0270a82 0xf341fc8045859a) (w 0x1bc43d480b90e0e 0xa40518569000e 0x276c62d82ff05c2 0x20fc3d1870b1432))))) (q (q (q (q (w 0x24443bd88491082 0x7140f2835d074e 0x7bc295869b09ae 0x140798001028e) (w 0x20e01380410a92 0x249448680a71171 0x44c63988ca8147 0x12b425985070b6a)) (q (w 0x1c35e40b19812 0xe241b980710162 0x316c16e86710a66 0x1c2c50c89db1036) (w 0x1dec4248841107e 0x1524041835d074e 0x40a381ef0082 0x159434d868909ae))) (q (q (w 0x600280270a56 0x1f0c3ab859f106d 0x3d407180730dee 0xf441e7848d09e6) (w 0x27cc5ab83290a0e 0x1bb40b98569025a 0x9c29580030d36 0xb7c26b80510696)) (q (w 0x21243c9831b02a2 0x20fc4ed88411432 0x1434480010d3a 0x20dc2ca820a800f) (w 0x1c0437987c30e96 0xe8c0c483ad051a 0x286c18184f30052 0x286400380f30a96)))) (q (q (q (w 0x210441f88470e16 0x14416f81511092 0x418d869d0696 0x1a6c34484d7000a) (w 0x6013852b0006 0x302002c21519c1 0x2882003c3db07aa 0xba2013c12506ae)) (q (w 0x6dc41b40418336 0xc0c41587010b2a 0x34aa028c4f3060a 0x22cc49e8103022a) (w 0x28c4492890912a6 0x1ce1078ce080e3 0x16e11e80a900b5 0x3c00c80150035))) (q (q (w 0x2c658988788107 0x2242061c177057d 0xcf446f411588c6 0x4520b9c1f503e6) (w 0xda414780d710e6 0x45600e8a2111e2 0x5de469811f1121 0x253c1758a1708c6)) (q (w 0x22320c2c11302e6 0x2864420877b06d2 0x4540c280d709e2 0x1a2426b86ed0de2) (w 0x252a08ac001003a 0x7a4010817114ca 0x1b5c2b984f302b6 0x15242a280e903a6))))))) (q (q (q (q (q (q (w 0x47c35a8b15117a 0x1a2443c828f12a6 0x140402383fd0a82 0x5da010c4d70d36) (w 0xbac0208a17141e 0x17fc44841778042 0x6161b4828f10e6 0x28644ed817302ed)) (q (w 0x210441f81130e6e 0x6143bd8a211092 0x408a85410dda 0x47c3cc401d803a) (w 0x21dc1b48a21022b 0x2c5200ec001003a 0x135c4a980211726 0x1bb443c88df0d12))) (q (q (w 0x212439b8a21095e 0x20fc4ed88411432 0x21da010c3430ef6 0xd0c5108021022a) (w 0x296a00ec001003a 0x76000801d004e 0x2d2c40285730185 0x5a403c807f0226)) (q (w 0x15cc62340218226 0x30e511889308be 0x17406185b30041 0x2dca010c11302d2) (w 0x1bc406b894f0e1e 0x23c41a1836706a2 0x543e940c39442 0x15c42b6855901f6)))) (q (q (q (w 0x1bac5078abd1946 0x243449282eb04b2 0x16a208ac1730006 0x6165a181778bfa) (w 0x1bc44a7846316e5 0x44c0018a3102e6 0xcf412088048313 0x414378894f05d6)) (q (w 0x28c408a818901f6 0x45606181130006 0x244c54a86af1231 0x249445c85730a42) (w 0x2a54464418991ae 0x5dc4da41b79186 0x260c10a84331686 0x5d20bbc40b16fe))) (q (q (w 0x15cc0ee84690772 0x2df20dec3790b66 0x6dc2198215030a 0x5dc0de84d71186) (w 0x102c0c483790a42 0x13c4276850101ae 0x210441f8a1913b6 0xc6c1a8812d0ef6)) (q (w 0x135c0618113022a 0x1bb4001869b0d12 0x30e03e8001003a 0x44c15c82af139d) (w 0x24344928a210d6a 0x456001808911ae 0x4d409d89631005 0x22f20c2c95305d6))))) (q (q (q (q (w 0x118c4a741898ae6 0x4540c285b3036f 0x6160af80031462 0x1c401e87451305) (w 0x14840db814716ea 0x6140b9869b022a 0x1c60018a310a82 0x2dc4137c2411005)) (q (w 0x1044a7427192a6 0x3ec0828271141e 0x1bc40c2817300e2 0x45451083e907ea) (w 0x1c62a080031462 0x10cc4108a7d0a01 0x88c12189b516c2 0x254c01e8b691306))) (q (q (w 0x45201ec1470d36 0x148401e86f1036e 0x5cc2a0811509ae 0x1bb406180710226) (w 0xc00e8a310002 0x254c1378b68807b 0x282412a8388830b 0xf407d8105030a)) (q (w 0x454038811302e6 0x30c2a080031462 0xf6000801d0dda 0x283c2b981dd02e9) (w 0x1c646b89251172 0x10bc5a081310041 0x62c43584f300ba 0x1484476817702d2)))) (q (q (q (w 0x51c0f7868909ae 0x1504089807106f2 0x865bb81dd0006 0x12342a285790315) (w 0x35c08184f31166 0x7bc34484d70042 0x15e418f4021828e 0x230c2a48545085e)) (q (w 0x135c29081bd1126 0x29640a381ef0d12 0x1e402d41038d6a 0x24044028b4b03d2) (w 0x151405a41158226 0x41437881148263 0x84504810301f6 0x1f04280842d00e2))) (q (q (w 0x4a40978a1913b6 0x20fc4238113025a 0xd443bd8a211082 0x1a6c26b803d0636) (w 0x400e86ed0006 0x7603e80c30a82 0xc140288029037d 0xc02010c4f309e2)) (q (w 0x98201ec3a5040a 0x318418140718096 0xd740cf8a208187 0x2dfc42d89b48207) (w 0x740818a5a822b 0x19dc07841038002 0x1bb444881778aba 0x7642b988730226)))))) (q (q (q (q (q (w 0x1c2c16f8c5b10da 0x4b4437877b1092 0x9c00e835d1442 0x3c2013c0010206) (w 0x7841fb410382e2 0x172411f816c830b 0x15742fe858f1412 0x157466989f4833f)) (q (w 0xbcc63988aa836f 0x6dc451801b0866 0x1040b4807f16e6 0xe241b9887b02e6) (w 0xc20e81850a42 0x6e07980d70226 0x2264137c57302ed 0x9c646b89251172))) (q (q (w 0x15cc33b88e701e1 0x40a139c55d1186 0x5b456741038aba 0x1dcc1e28a74851b) (w 0xa941464235846a 0x67c464803d046a 0x157416f826f1196 0x4c3788804807b)) (q (w 0x10cc01e8017001a 0x1e4c3448b7304e6 0x1bfc21688490e16 0x11c07a86f70eae) (w 0x1484071814703de 0x44c00186ed04e2 0x6c096819701ae 0x1dec41f89db0a02)))) (q (q (q (w 0xd7451084d70d36 0x9c00e80f30002 0x6e00e80f307ee 0x6c41fc86f10089) (w 0x1be40df80b90ee6 0x304405a80290dfe 0x151417182e105fe 0x7940c28c5b074e)) (q (w 0x1e8c0a381ef038a 0x13c402388490e16 0x210450c84d709e6 0xf6344835d0ef6) (w 0x1d2022c015089d 0x1d63af89530552 0x2ec205cc0150649 0xef4151856d01f2))) (q (q (w 0xf5c4fa8161036e 0x49c01082dd0676 0x51c0f78075034e 0x250c1b981730082) (w 0x13c42a0818b0a42 0x1484451811309ae 0x1d608a89528043 0x15040f78c611821)) (q (w 0x2a640cf894a81f3 0x1f9c157411591be 0x1ad41b9833b02e6 0x61408a889c830b) (w 0x1bfc12b883705ba 0x14b403a80f9024e 0x10bc208841316ae 0x7bc010844d0866))))) (q (q (q (q (w 0x11c2168113028e 0x13cc278848d0a82 0x31cc4bd402189ae 0x1f1c4a1843906e6) (w 0x2d401486f90a42 0x151416e82e305fe 0x14cc0108c5b074e 0x51c0f78003007a)) (q (w 0x11c424870b0226 0x20fc4ed85010dda 0x9c0008a210d36 0x6c27984f1091a) (w 0x1dec4208a1909ae 0x86344801d06ba 0xf601483a51961 0x4a450d830300a2))) (q (q (w 0x13c4279802105be 0x140402386ed0036 0x20fc3858a1913b6 0x1dec51088491082) (w 0x9c0a381ef06ba 0x1a6c34484d7003a 0x31ca000c0010006 0x187c2cd400385d6)) (q (w 0x761ab81aa8037 0x5a2010c39b0181 0x33a2013c079026e 0x3b438040518826) (w 0x1044034407581ba 0xad413040b589e6 0x17f413240f983d2 0x162c2494115848a)))) (q (q (q (w 0x3020c2c9d51432 0xa24105418b853a 0x20cbc3050606 0x15740b0400187a6) (w 0x6ae0db8040833f 0x7c446d8aa31209 0x6de53385c88363 0x1ef422d41bf8c02)) (q (w 0x22c4074888e8417 0x98414a819a846b 0x214c12c42458672 0x224c074886e84af) (w 0x9ce2468b5684e3 0xf6c003818700e5 0x3e618780f880e7 0x152420b808d0e79))) (q (q (w 0x83c1098256811b 0xedc4b74289920a 0xa3608280fb10a6 0x1cc15a80710289) (w 0xbac0c3823b0672 0x2a32038c0fd061e 0x101c19c86830476 0x1ce0a080070812)) (q (w 0x1cc0a2819b0b19 0x13f40388ac5041e 0x1c608380fd05d6 0x1c458783df0291) (w 0x83c12c407189fa 0x4ec0874073958a 0x20d207ec0cb0012 0xa32083c31303d2))))))))) (q (q (q (q (q (q (q (q (w 0x32c19f414985d6 0x98c13282b500f6 0x32041288607197e 0x1aaa131c23b042a) (w 0x3f40a2428d8c02 0x118c053855d0196 0x26b447982a70a46 0xa3e30286f481fb)) (q (w 0x23cc07e825500e5 0x7a2039c28f135a 0x26ac4c0800504c6 0x2b2207ec905138e) (w 0x4dc4b742638422 0x35c52041338266 0x4de188831303f2 0x2792147c1db09e5))) (q (q (w 0xa8e26b84f3159a 0x161a154ca1111a9 0x15cc47186d3092e 0x2ac4b742ab8d6a) (w 0x2b72055c0fb020a 0x223c458823503a6 0xafe2ba88508563 0x26cc0b28c031071)) (q (w 0x5c423385871402 0x5964a888d1025a 0xb3626b808b1529 0x286439a8a7d00d1) (w 0x25ba174c78d0f22 0x9e013816900fe 0x21442ac862b1759 0xc5431d85710ada)))) (q (q (q (w 0x3e461c4169842a 0x18ac11e827f04c2 0x85450486d303d2 0xeec57d42f38d6a) (w 0xc3e31680c08603 0x3e422484bb0381 0x7a411e80a900b6 0x2a6055885080b7)) (q (w 0x1b5c2a885590afa 0x45402d83110cf6 0x9c082896f00f2 0x21c4482852103ba) (w 0x302013c2150602 0x4cc013405b9592 0x263459f805a804f 0x99413482b303d2))) (q (q (w 0x854043860700b7 0xc6431481e88157 0x70e16181c28383 0x100c060807b0c7d) (w 0x16a456482ef0072 0x263418c8b3f0622 0x181c10a890504a2 0x18043218c0c847b)) (q (w 0x302c0128c2a84cb 0x27544ed84f30b3a 0x115c3de87bb1432 0x9626b858b0866) (w 0x16642b28c771021 0x1b4c23b861f0f92 0xace2a0826991c6 0xecc2d981c112ad))))) (q (q (q (q (w 0x193422b41c18632 0x2ccc51f8b368587 0x18cc50f42ef8d26 0x293c02d4301916a) (w 0x1a4c61f405b842a 0xc963c68326863f 0xbba1b1ccf50fd9 0xbbe06b80b10776)) (q (w 0x1f7440d87bf1a09 0xbbc18f84f30fae 0x1a7c2c58433129e 0x1a4c26b828d1296) (w 0x74c15142ef8822 0x34f41b3c0e9069e 0x29641dd8b34870f 0x35c07488a3071f))) (q (q (w 0x277c4ed84ca8747 0x2b7439684390a8a 0x74c4f28cbb15aa 0x49435184d7069e) (w 0x3a41c788a8875b 0xe44e443b781ae 0xcb21e6c5a90b4e 0x3021e7c43b0462)) (q (w 0xc4c18c82ed041e 0xf463f584ec8633 0xf4e3498bd109d9 0xf5639689df1925) (w 0x1a8c0bc84351659 0xf6e59688d487af 0x64a1f4cbe502b1 0xb040b643ef8856)))) (q (q (q (w 0xfde35a8b2287eb 0xc52203c7bf08b9 0xbac00081490512 0x44a8888f06da) (w 0xa26377888c8293 0xa9c44844098a46 0x1024291887910e6 0xae40f444498a82)) (q (w 0xb3420881370226 0x21fc44286930b16 0x1bd4175851f0c0a 0x21e443988871122) (w 0xa3422484090a46 0x5260a484d706f6 0x1cb2204c00116a5 0x24142ff44499a26))) (q (q (w 0x113e00089c706da 0x1b5440a858b0035 0xc3bc87dd1366 0x43c34980cb09e2) (w 0x186c4d581f9041e 0x13a40028c5319c2 0x8d41b682eb120a 0x113c2a0855d04aa)) (q (w 0x24141b68409138e 0x51c00084d712a2 0x22bc024831e8007 0x6e26b854b0d8a) (w 0x44c08f8a17119d 0x162c208801b059a 0x1bbc4d889a912fe 0x182430282eb051a)))))) (q (q (q (q (q (w 0x4da00dc37b0dea 0xa024c58b0822 0x1bbc480401b8036 0x12200dcb010036) (w 0x27144d8897f04aa 0x7a024c69305d6 0xc045bf401f85d6 0x7c5628137041e)) (q (w 0xa340c18d3d0b16 0x182430282eb06f6 0x27fa00fc6930dea 0x13cc32587d71036) (w 0x1a7c2c580e9063e 0x26d45bf88b30866 0x4de34984d71306 0xc0640d864b175d))) (q (q (w 0x269c2a880cf09cd 0x4dc1538463089f 0xbac26b8049003e 0x182414686050b22) (w 0x13f41bd80730dea 0x1c419e401f89d2 0x340f985b3021e 0x51c274801f002e)) (q (w 0x293200fc2eb06f6 0xbbc4a480498c0a 0x7c4a9851f1286 0x51c001837b0036) (w 0x1b145f640038292 0x7e0008c868037 0x15142a484190995 0x135c34982b106ce)))) (q (q (q (w 0x49418d81510d46 0x277c65e8c6b095a 0x8d44f2872d13b6 0x223c45881d3069e) (w 0x21441f889b280e3 0x15442ac82cd00e7 0x15cc15581378a82 0x5920a4c9ab03ba)) (q (w 0x1b4c47181e9092e 0x26ac35a89051412 0x1d142b2813702cb 0x52446883cb0392) (w 0x296445886a30636 0x2a209bc9ab0d6a 0x6f415585510ab2 0x4b446881dd0ae6))) (q (q (w 0x1ad452c81370226 0x18dc07c86e88153 0x119c40f8ba90622 0x9fc3f482230cba) (w 0x10cc605832d1662 0xbcc4d985410ab2 0x1e408a812d0796 0x414013896f11a2)) (q (w 0x854438816901ae 0xc6c26b84fd0152 0x280400089050d46 0xf32013c001138e) (w 0x10cc4d9858f0bfa 0x70c46840799302 0xfe41e183cb0dd2 0x1ec16b80cb019a))))) (q (q (q (q (w 0xe740f480850102 0x1e4303823d00b6 0x1c44d582150382 0x27942b287350f42) (w 0xd3c0e98cbd15aa 0x13a4013888f046a 0x22c4482831b04a2 0x271c4e186b514b2)) (q (w 0x9e00184090002 0x1c62b6857110a1 0x324c03cc3c31711 0xb94688407b8562) (w 0xf2c44a82a507f2 0x2824604839d03d2 0x1ec2a085450a92 0x1cd44ef87a11386))) (q (q (w 0x27942b284ad0e5a 0x8d40e98cbb15aa 0x271c35a8a591162 0x1f6c44781250812) (w 0x94426b80270686 0xc18d81510d46 0xafa013c001120a 0x104459b407b8af6)) (q (w 0x1b142cc40818d26 0x6e00d87e4810b 0x49420882cd0b16 0x2cf444689a911aa) (w 0x1a3c37789b112fe 0x1192054c4d709fa 0xd9c0128c0b0ca6 0x260c09286930b16)))) (q (q (q (w 0x26d44e289ad16fe 0x181430480a91122 0x54426b8523149a 0x2a61bd828d0636) (w 0x104404083671581 0xc043eb408189ae 0x9a42a08a9507a2 0x3e61c38886819b)) (q (w 0x135c44686b50199 0x10cc20886930b26 0x194c2cc40cd8b16 0x1f9450c89d50102) (w 0x3341b388d5004a 0x104407c84330b16 0x54435184d70d26 0x268a012c6c10636))) (q (q (w 0x2964454408188e2 0xd3c56a86b503a6 0x2042198885076e 0x2a4291828d004a) (w 0xeb2012c37b0092 0x228c1b38419082e 0xe8c35a869314b2 0x9443f897b12f2)) (q (w 0x148c146831b02a2 0x147c02480030152 0x24f2001c02706f6 0x9e001802596de) (w 0x162c166801b1815 0x207c67b83268037 0x302c3f687e90f26 0x49403b40a98d46))))))) (q (q (q (q (q (q (w 0x162c1348541059a 0x24d44a088770d3e 0x1b0426b828d0a46 0x24cc34980011276) (w 0x33649688570d6a 0xb6405f805d18f1 0x326c430872d03c6 0x7341e5856513de)) (q (w 0x125c25088bb12ae 0x5b447186d318c6 0x226c2ae8cb3076a 0x21dc351812506ce) (w 0xd0c1ba87db124e 0x135c4968857019a 0x24cc34988db04a2 0x147c35a80011276))) (q (q (w 0x2a2066c0011276 0x2e2453183c30c6e 0x2a432883f881f3 0x28240e683cb073a) (w 0x3e42b9857d1176 0x24b460587ed0f46 0x9d2054c1250a3e 0x32f2082c5510ab2)) (q (w 0x2e2444d856503a6 0x41450482af02da 0x163c60682650c82 0x1f6c43b80a9126a) (w 0x135c35a84710686 0x324449388db04a2 0x334000893b0c0a 0xe00180271272)))) (q (q (q (w 0x20e43f28a191555 0x104434b84d71816 0xbe42ce40278b16 0x28644ea877d09e6) (w 0x297c4a840a98d2e 0x4560308156819b 0x4de17a85230e35 0x1a20b4c63d0c4d)) (q (w 0x1e1c4ed87350fbe 0x4944ec80698efe 0x90c5b089b2837b 0x18244bd41c18446) (w 0xfc56b41c38c02 0x316a0f1c43507ae 0x139c613423d9472 0x9d61e58caa84d3))) (q (q (w 0x33aa15fc5fd1251 0x188418f42d78f26 0xb34361859885b3 0x1a5c2c58411004e) (w 0x135c60587e513aa 0xbbe2b983c6859b 0x313211ec23d16d5 0x15b442842f38d2e)) (q (w 0xc0640e8ba885f3 0x2764179841100d1 0x1a8c077869709ae 0x552196c12505be) (w 0x1cbc4658387839a 0xea40778d19059a 0x31a460543a386b6 0xe8c4648081039a))))) (q (q (q (q (w 0x2061ad80ef09ae 0x88c68c881d16c1 0x47c19e88c91196 0x104417943a38226) (w 0xe8c04086691906 0xdd407784d709fa 0x34ea040c35b0752 0x11d4181841905c6)) (q (w 0x15a451988dd13b6 0x1cbc39685470a86 0x1a7c0aa8add1746 0x25e44bd811f039a) (w 0xd6c04089551186 0x3bc34b84d70752 0xf0c1fc40818006 0xeb62b289f08747))) (q (q (w 0xb621dbc6051921 0x70c3a789b10822 0x1a8c4a542d98c02 0x148c00f43c78d3e) (w 0x29fc37e43d78512 0x148c448440993f2 0xf5e00f83d7082f 0x26c450b81130599)) (q (w 0xbcc16e83750102 0x3bc1ad89a90822 0xa3426b80030752 0x7c1ba851f076e) (w 0x147c11b83d70dde 0xb646484081803e 0x135c04086650d3e 0x7c00183d701de)))) (q (q (q (w 0x1bbc28f897e8103 0x5441968b00846f 0x6f2166c0030752 0x8da0dec0ef0d2e) (w 0x204549801f059a 0x20600183d705ea 0xc7a11bc3750519 0x162c2198baf0586)) (q (w 0x1efc11b89b50d3e 0x13cc3eb87dd1036 0x147c4d68b7f1306 0xb5a161c4d7076e) (w 0x13cc15187e107ca 0x1a5c26b8411065a 0x2782166c35b01de 0x8e216bc1cd0796))) (q (q (w 0xa8c65d87f9091a 0xf241f2877515ba 0xe941cf82e919d6 0x260c19682cd074e) (w 0x254c35181250a3e 0x25c44e2835b0586 0x135c1eb80ef0102 0x7e00f80030d2e)) (q (w 0x25e2040c37f0d55 0x117211cc8850a4a 0x31fc18142c3807e 0x1e541e2839f079e) (w 0x6143be84750ee2 0x1b0434b84d71466 0xc1a282df003e 0x32a437e41858b16)))))) (q (q (q (q (q (w 0xb7c0c28324859b 0x21420c2c003068a 0x1efc16142d98c56 0x5e421a87e915ae) (w 0x141c01482ca8587 0x316c18284f309e2 0x1e445198a1914fa 0x1a5c26b83270f1a)) (q (w 0x21f44e9402985be 0xc0c01e8abe864b 0xf61ad80ef0d2e 0x15742b2890502c1) (w 0x8241e58184879f 0x135c54a852b013e 0x7c36080030d2e 0x135c08189b30116))) (q (q (w 0x1594482896d003e 0xaba045c0011162 0x1ad4278809f8a82 0x6164828b8907ba) (w 0x1a5c5208671060d 0x1e4c03c83268413 0x280c20884f30fc2 0x1e616f869709ae)) (q (w 0xbcc183c4111405 0x31fc3fc808a87af 0x280c16f83450586 0x161c4a889bd0986) (w 0x22c42ae81e1079e 0xc26b84fd01e6 0x1594447896d003e 0x1564428408b8002)))) (q (q (q (w 0x19040b082c38aa2 0x241426b82fb1366 0xbee53186370002 0xfe43388655063d) (w 0x280c20882fb0606 0x23440e4869709ae 0xe9c5c483c3014e 0x4482819f1162)) (q (w 0x1f843d1870b08bf 0x1a5c26b89c3030a 0x42b2801f0006 0xe9c1eb41858116) (w 0xd1403c43d79162 0x22c0c28951137a 0x159400f800309fa 0x9bc468408b8002))) (q (q (w 0x7841e78951025a 0x448280f31162 0x28e410441858226 0x1c0420c820709e6) (w 0x15a4095812708ea 0x23441d3808d0ace 0x7940ee88b110d2 0x1a5c26b81c503c2)) (q (w 0x270a046c00112da 0x1e8c385812788be 0x260420884f30fc2 0x159434b84d70a42) (w 0x796000888f030a 0x161c50184c308ad 0xe9c3df88b10aba 0x1a5c27982f30fba))))) (q (q (q (q (w 0xb7c1a283070413 0x61404681e512a2 0xc26b808b09fe 0x1594000888f003e) (w 0x2361f383268117 0xc9437c82051a61 0xb7c1a281e31072 0x25444de82a51366)) (q (w 0x10440cf80f10206 0x25b426b84fd1406 0x3d4071808b120a 0x3cc458801f0aba) (w 0x214a071c0010006 0xdcc0d581350132 0x2660f0855d120a 0x26f416f83450599))) (q (q (w 0x2344428809912a2 0x38c2b985710ada 0x13f406b80f31162 0x22c447801f0006) (w 0xbec17940998002 0x280c20887450cd2 0xc1d383c309ae 0x23440cf88b10392)) (q (w 0x26400f8b89014e 0x38e00089050116 0x31cc122807f10a5 0x7e430f86db175a) (w 0x19945d28a41063e 0x276c40d89d30382 0x135c20884f30fae 0x280c1b98001120a)))) (q (q (q (w 0x15c42b688510ab2 0x7c001869701c6 0x4447808b0132 0x23442b9807881c7) (w 0xb7c1a283250796 0x2640718951137a 0x22c00f800309fa 0x28d40d5408b8002)) (q (w 0x9bc468812d12a2 0x22c40f08113120a 0x7c00180d701e6 0x2660458001111e) (w 0x15c42b6863110a1 0x1042ae816113ea 0x49a071c90506e6 0x15442ac88510ae2))) (q (q (w 0x206c0e0833f055e 0x1f843eb87a30e16 0x14844c0841109e6 0x1ad404c869709ae) (w 0x24141b9804104ee 0x223c04581130006 0x3c2093c001003e 0x19dc48281358aba)) (q (w 0xf5c0ee81130ae6 0xb7c096834511a2 0xc26b812712a2 0x22c000888f003e) (w 0xf1418e408b8132 0xf8404a814c8133 0x10cc20488d10266 0x40c36989b30c56)))))))) (q (q (q (q (w 0x24140b186b501e2 0x15942ae85210b0e 0x25441a282df03c2 0x10cc2044127879e) (w 0x40c13789b311a2 0x280c16f8345024e 0x22c40f083cf12a2 0x7c00180d701e6)) (q (w 0x22c4d5888f120a 0x287a093c5650002 0xcd419b862d048a 0x1fc10b8b890336) (w 0x24144a88a3510a6 0xf840a641618aca 0x3c404a85210c56 0x157408085870da6))) (q (q (w 0xe3204ac07f0d6a 0x141c29884f1095a 0x1dfc3c389db0fbe 0x254078c8b118b6) (w 0x1a5c26b81a70266 0x1a8c2b2890512da 0x4060b0834505be 0x1a8c2b383cb0051)) (q (w 0x7740804029868a 0x1b040b0802911a2 0x26ca080c9ab12da 0x156459888510c82) (w 0x9dc15785410aa2 0x1ad40208a631712 0x159448285211302 0x1a5c0008a3512a2)))) (q (q (q (w 0x7c000888f0006 0x19dc09a80f0829b 0xd1401488d103ba 0x4040a686a305be) (w 0xc34b84d7024e 0x223c482896d0d82 0x1594000801f0116 0x3cc1e788b081e3)) (q (w 0x65429a84f08203 0xe9c0e481af0a82 0x9dc45888d1055e 0x1040cf82ef1712) (w 0x159448286970d6a 0x254451a81010226 0x3152080c00109ae 0x13c42a081750d6a))) (q (q (w 0x1d440cb87870fbe 0x82450184130dfe 0x4a446881dd024e 0xb7c0968345025e) (w 0x3c408984ff0202 0x1a5c12884d70aca 0x223c482896d0006 0x400f808b1356)) (w 0x15c42b682d881e3 0x157435a819f0da6 0x254448280f31162 0x1018002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,6235476935654773530676),(2,1031427681043259561),(3,860288145685758111),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,170160459376033757968297982934666850107414),(14,321047155025504792638101754159215139189909801022988308),(15,9297920179767735935061),(16,619027450555899340452879679642),(17,9335092954871377789040),(18,16912908340),(19,2474746156628341630705933153116182),(20,1382790498649750104334777268266536276183924756),(21,130868728892618215167950853),(22,515044718053547161499015979150),(24,954875284611965065),(25,98967322140813),(29,71335183677961894102401192),(30,419244493120719170420333786172812253347846),(32,6789226072426266509462),(34,981897982156013608),(36,136904567070889),(40,2150158272886700121074969509773318),(42,69520245219352135872135336),(45,76473118411300978417803400),(52,3445625765726124080235595550005454488379506708),(56,136354408792184),(57,76473708675604832972636262),(58,15089819494548301324294),(59,54406237067031450715627543),(60,23112470186367083576991564080993950798572907839508),(61,1117015316825890936),(62,12080586804),(64,136904768299161),(65,981897982155915292),(66,881451091183166767883663155268),(68,11274756136),(69,614069340512605507951444795416),(70,93696104726485523780485142),(71,9335083947672256512054),(73,1130533264413204676),(74,344403808978482472953145635501986960040069),(75,14899724399),(76,1819512527802261548),(78,11275313192),(79,9335178506218914463837),(80,792300365559098929319363436565),(81,756672910743371806),(82,99135754523020228232028167),(83,16980041887),(84,69288484026445670448246092204064931893),(85,626466878297995236099029745817),(86,1010191111911895880212456988738),(87,8449437547608159789189),(88,6715317487940734992405),(89,64684320575458385245487256),(90,2096708343687157076980366292966844686019994746247885013012),(92,981897982156128310),(96,102266259734690),(97,762647536874974715412021133332),(98,1062178850868924119162109984787),(99,102762974726246477106176019),(100,9335083947672256585782),(102,5030488228151968768469113944399892),(111,124824616379946375282081811),(112,55617340025844523399823508),(113,626472620031488051744441811064),(120,614069340512605504652909912088),(123,36574286156389825233756180),(124,42041338319152636372733992582257238038),(126,5030493198955106014980563597557832),(128,5132063717198198653439756829368341),(129,1139537714217238685),(130,1139532215585505332),(131,472948712273240629038416101524),(132,1139536064345972893),(138,84627500849874128328622087),(152,17614157423670534124192277618212708370),(153,9150301217023463555192),(154,139099899183261),(155,9187505424403683254293),(159,9150553435095270719608),(164,42041865968828388455555290408247959574),(165,684615316571127832),(167,160632553102207862073846506903507935895572),(168,1491011),(169,2352987320683521356116354364768264),(174,9335178523264431874210),(178,23112760243073929362729956691090494951561848610901),(179,1040457421158785193),(180,810709511282688021),(182,1139514621251829917),(184,139103724880047),(185,101166009729078),(186,8191129076934129213590),(187,76472749174665133576921238),(188,103367511400510442348929031),(189,75566055071195379098968221),(191,6715425574331791884309),(195,851279847053607069),(196,122607760752670),(197,1067455377946484898),(199,15237542093418975084594),(200,11363446580124294914068),(201,9298203974172413624516),(205,105015642783906),(214,119860593524857),(216,824248351939559476),(219,70126220951341722898841734),(220,10551960978765486694414),(221,84628017358723585962909721),(222,160630891486083492514140395989268169138201),(223,616563963369094323334083297414),(225,1121524411662123080),(227,84626873647068122326442006),(231,9335178527660330237980),(237,12580931673594418855944),(243,1900382778440186671201445867715959339278727740152667586564),(244,1139514621721690274),(245,11400610305692517679124),(246,93393873249063318258499606),(247,548888),(261,15348159483824466067464),(262,999894786331918495),(270,810742502202318980),(271,37887460549781589250162963966414004372),(272,1026919682631049348),(281,32702415020820246538968495897277609186466591842308),(282,9150287705672744869909),(283,136904701305001),(284,1121521658252296216),(286,37782068178775651660480541),(294,819750800968704134),(295,1035923583082487942),(297,76473007717346079250292900),(298,9334903782793958301858),(299,5030493198955106028512255415451768),(300,6789226077374270161046),(305,9335097462319832473769),(306,1121523315976298665),(308,619039843558363570424115511442),(309,93089354384378223936118804),(310,6789226075725002719382),(311,9334782172408268955798),(312,5829873772402676318229),(313,307041169708493860410137002012),(314,28412966877249369411067935),(318,8412562077158187901096),(319,14966947975),(321,76473302878739515617616004),(323,64382089111547529435299997),(324,10201571352),(325,93696104843582412694151187),(326,136904701313193),(327,2352969988615760595333861085446152),(328,76473745596095335159365794),(331,1139511872942645421),(337,2352974941282612101582425908518932),(339,9335174018562809831586),(340,19608222563471558884526942178773352473),(341,1139536064815562911),(342,1139536056761630750),(343,9335178522162974015650),(344,41209232301600605718007200085547876374),(345,189339914621275190728648963085123711538291980269830212),(348,828762948898250902),(349,69519986937905258561773718),(351,69823915520293541906776200),(353,1139547059999326328),(354,71937838568131166416920721),(356,1139541559890772130),(357,168797668292200872429664898447055129903108),(359,75262642858011976906588310),(363,35666447872851209921699862),(371,1040433780048076967),(372,3467926510924654703377131268278102849885487124),(377,210474592166844187422956601364),(379,65894058146388948185825332),(380,1117015316960477304),(382,119688268305299409180672066),(383,11363464596172608667668),(384,1030001780055867147485499285577),(388,3514653),(391,9335119980315284979874),(396,56826302738953897734586516),(399,267426484283635822124312592404),(400,138546787000361),(401,11437260579666835849238),(402,2393557092255555563882138774683670),(405,11437841544018766643222),(406,17614035724257525021265405172185997337),(432,55617339985315975245586585),(433,12654718649889257062408),(435,35062058885136426941521945),(443,32040297805993102333558828),(450,1139536064882180124),(451,10330428899900589785108),(452,12214804534),(453,419247152002633912475250924964772682301446),(455,1139511872942481556),(456,309517654471344368206515503124),(457,13489799192),(460,14161526943),(465,11806776427692048121888),(470,1540353673946095638),(472,1135026966690889852),(475,136904567087273),(480,1130504673687732372),(483,126456051982423),(486,70126147164364328548991125),(488,2353026940507877405003853953908804),(489,59157542458167219491669574446014414916),(490,10367597124669789364246),(493,2109586025132282222282367259844616),(500,2109568691251464602314677927723016),(501,824257696177225758),(503,623991905946996022877976330372),(504,139103724880079),(506,9335128966624020021405),(507,16980099231),(513,887298196832829572),(514,896305396087570564),(515,15680200880999730036744),(516,26297272838393479106543647),(518,9335052421924169580646),(519,107599010100150317097787465),(523,138555176222744),(525,25390246441303524251942918),(526,11275280424),(527,11953940565911115702276),(533,954875284611965060),(542,9335178531511306256593),(543,1044962122311262409),(548,10367534088020646502422),(549,963883583378350214),(551,76472897014359791639085205),(552,107598678076773038438522916),(556,186922681524277),(560,860289794953199775),(561,76471347316702669369000084),(563,9335052400482015666334),(565,1062977070777794597),(566,6641539518845151330325),(567,1004415980292735000),(568,136904567095465),(569,59488916131983744046680402108340305943),(572,923326993851793540),(574,932334193106534532),(576,986377388634980484),(577,119860593524899),(597,108203214755541699263078479),(600,1139532215181967388),(616,1139520661719793694),(622,12618036865012607426579),(627,981902380739747986),(631,1531274456545656852),(634,13171227487801616531464),(635,139104998891581),(641,1540282755446259734),(644,1265563178176659478),(645,9187550532977523704007),(648,1117009813630009368),(664,12544308439912179998740),(667,1040457421158686884),(671,120960977617050),(703,9335097462319832539309),(710,1121500773102297223),(712,15436906723),(721,1139536614101786781),(729,101167217795220),(731,7261394825205866787613915752996873),(735,84627500849877976820662289),(736,8560320698774472663204),(741,1044962120431952038),(745,4464598511229094789156),(751,126451958227017),(757,125357748330601),(760,1076477972109123718),(763,109959283810345),(774,9335092954871377362968),(780,93997708987587075187818537),(782,93091014622876103306788905),(787,810731503327289365),(794,138554371571884),(804,131407076245678),(817,11437981192440921907222),(822,8486502177488013353110),(826,129359564235807841105625138),(830,70126147096801536703266948),(832,950360688727212182),(834,1139548160047677613),(855,626466879072744965949917175958),(890,136904768413877),(891,1769950938648330244),(892,1787965337157812228),(893,99135643779503741924089881),(894,11437373169657520209951),(895,1823994134176776196),(897,107598678076773038304157764),(898,15385052987366054699085),(900,126033542186047456325828627),(901,3547445),(902,124825944559043676800860182),(906,1139511323186667673),(907,3219725),(908,810733705034899477),(909,8412526029114077519893),(912,12147695644),(913,1126026915335233695),(920,2629913),(922,3514649),(923,3547417),(927,846777897163399315),(929,3383583),(930,160630060596891669320068071977207424327702),(931,35666779914242887426195481),(932,3547423),(940,549955457943075926825608593813626308378665),(946,3449129),(947,3481897),(949,3547433),(953,1819512527466643500),(960,2531609),(961,153522700824955426951527661588),(965,2548009),(969,3547447),(977,3547457),(984,8560329705973257527431),(986,2150187984958800258232302042628102),(991,3481929),(992,3514697),(995,14610298737421724516418),(996,137454390329550),(999,277330608654923736974124138512),(1004,12581143384562709635110),(1007,3514709),(1009,1076461478293684399),(1011,1139511873076871343),(1015,1139536064883048548),(1019,900800198816596040),(1021,981901280825409620),(1025,1134987379439861884),(1026,80273342496880),(1028,981902380337037398),(1031,981897982155882520),(1034,3481957),(1037,3383655),(1039,3481959),(1041,2941239),(1049,3481969),(1052,31133566489239492302766102),(1053,7221300422609028972431230869250068),(1054,3209981195945246973981),(1063,3434472669205577010997255577311419464090288134),(1064,1117012568181407864),(1065,9150409303414520447096),(1066,10330424401798990340103),(1069,1040457421293019305),(1074,59155777806808923694313832570239623236),(1093,8191075032088595030158),(1103,93091568025198314727579668),(1114,16980222140),(1130,12617964804669589348377),(1132,84628017489329076144701465),(1134,126033652947595385855451156),(1136,1139548160584810669),(1137,1139548159980830924),(1138,99135643833552435346219033),(1140,15385147564608570695757),(1148,35061985017088740197318676),(1151,124825649627337670324174870),(1167,13208364209366676987945),(1173,100067638714425),(1195,1139532763999158430),(1205,1026919679208005684),(1207,1116972980930379896),(1209,1026920778719633462),(1222,8449455565305607004329),(1235,139103389237426),(1244,93393246221910892936929305),(1246,136353804632183),(1248,102762974766778877578125332),(1253,12618036868861838114889),(1254,1035927977974374454),(1255,855785096552554646),(1257,12618104422856248696854),(1258,3416421),(1259,232759024105024499357919133704),(1260,11363577188362450542617),(1261,3383639),(1262,1121523316177690777),(1263,3383607),(1264,292179541232660548004851425302),(1266,84628017358724685541613588),(1267,15973728467),(1268,544759509646406076895413289100),(1269,2810137),(1270,10367601645863683375126),(1272,1540282755446104086),(1273,93694961032856553415680031),(1274,16980476124),(1275,12544308438262644121620),(1277,1387154318519672857),(1278,1062970470419103796),(1279,108203214782563847118823494),(1280,10268639304),(1281,8053653528),(1282,2810197),(1283,2629941),(1284,16980345020),(1285,12654988898856275050516),(1286,833265447134494760),(1287,139102986346669),(1289,810742502202318997),(1290,828762947891486870),(1291,828762948696793238),(1292,3416405),(1295,16980476092),(1299,126451958227045),(1302,900819991636017215),(1305,3416373),(1306,833258850064728118),(1307,84931318742799567664070676),(1309,103065206019002957306298388),(1310,2352969988615760595349256127414292),(1311,2924885),(1312,2353017036080758018233946767392788),(1313,1026904286045216792),(1317,210474592166826171374978236436),(1318,136904768397481),(1320,139102986403949),(1321,125356406153333),(1322,107598235332395619655786537),(1323,12544308434413078077460),(1324,139104999612573),(1325,10201538584),(1326,1121498015665127448),(1327,35062058772539289297477652),(1328,93091568128783305247465492),(1329,16980492510),(1335,828762948898160788),(1336,9335097462319832735940),(1337,9335097462319832735908),(1339,11437512780696078565407),(1341,1126024165750956215),(1342,3514711),(1344,10920981453922841731110),(1346,15790975923781733097497),(1347,12617996332616766767159),(1348,1026920778988101686),(1349,1400671166997774358),(1350,138000387637410),(1351,89464680084048367610806280),(1352,103669742715787666243502102),(1354,12544240884268099321929),(1356,8412616117598292582454),(1357,846777897297813668),(1359,11363577185613537116185),(1360,8449437548707872874653),(1361,1121496924677243028),(1362,1044961022799282245),(1363,1044961022798503973),(1364,59489240650539215899052608955766726694),(1366,125351372595241),(1367,99136086627470547662479430),(1369,11400340056725499576328),(1370,2353026940507877404993407586697224),(1371,7379400237759766667285),(1372,14942159953224739758086),(1373,1121499673590669445),(1374,828761849185280148),(1377,12138209819673881657352),(1378,1121499673590669476),(1379,1121500773102297238),(1380,9335097462319832473764),(1381,6896593738639138200502571868241940),(1382,2793753),(1384,2810165),(1385,2109509262572796317218077564633096),(1386,215427259092119380839597547540),(1387,215426352397754669868924583958),(1388,89464679944436779162320904),(1389,130869356172006858332340249),(1390,2352987320683521464206593913700372),(1391,12544240880419607183380),(1392,247610980104290664207699984388),(1393,12580949705037439074324),(1394,100066832883737),(1395,11437373169657520111647),(1396,16980492478),(1397,6715326459403781218327),(1398,84627500849877976820645893),(1399,8560320698775009263749),(1400,732891031327367257607480066073),(1401,84931429423264009921380372),(1402,1126024165952250003),(1404,1044961022799618212),(1406,42041906553441637925973017582591311892),(1407,107598678076773038303895588),(1408,12214837302),(1409,14362320982),(1410,93998262389909286474366996),(1411,262468981064678267941168398340),(1412,2292093041385106970130536821104660),(1413,89464347903039054343880729),(1414,732894658104826098746225115161),(1416,8043618174189278814354),(1419,2352969988615760482746069625782280),(1420,824258248752439446),(1421,1121523316177813670),(1422,963857191877664901),(1424,292188911588520833979833827348),(1425,16778772639),(1426,272378244514514778272773226518),(1427,102762421323924269040902169),(1428,6896583820305423996690734640431124),(1429,896317493198864519),(1431,8781695141208258961583),(1432,287233222348656069942127542292),(1436,8523224525002509770911),(1438,963880278937100359),(1440,99136086640974748669059080),(1442,125352446599209),(1443,8523224525002509566087),(1444,2109625640725028683870277619466262),(1447,1135011021691650204),(1451,307041169708493860410606764060),(1452,466985),(1454,1026913082138239016),(1455,139102919237789),(1456,13208332683068834390054),(1457,19608161693956502602547372067463077910),(1458,954848893111279751),(1459,255046176864326375480163336233),(1462,227806659411186194648897060872),(1465,2064505),(1468,9335115476717939490980),(1471,9298185943824139460677),(1472,139101979844796),(1473,130307430383781),(1474,2089303615528630488800877460267028),(1475,2150190453584585897409895756611588),(1476,16980361406),(1477,76472970796818191319736488),(1478,84626873552491430371459077),(1479,2109620692288900960889202582781972),(1484,1117018059497611305),(1485,139100838273117),(1487,933442456142904113722590421017),(1488,139102986404027),(1490,136354877857879),(1492,886400735498763035597200875593),(1493,16040902799),(1495,886400735498763035597402202185),(1497,13872496543862660702264),(1498,574473397570472581674774593668),(1501,84628017358724685071810568),(1505,13909097250749998596104),(1506,93696104897625608222597142),(1508,107598678076773038438522948),(1510,9335043396581295685780),(1513,99135754491495030974652441),(1514,108312969494662),(1515,84627500849882925092773908),(1516,732891939054749633958316810245),(1519,13134604256868827963460),(1521,15975132587005468393480),(1524,15385107021765288689684),(1525,15385107033861393260612),(1527,103366442524835),(1528,119860593524848),(1529,846779546430898324),(1530,70126220951332925597876358),(1532,1126024166489415858),(1533,7895918079571503816727),(1534,12544348966810663755801),(1536,11437445227251558137903),(1539,59156568563266547544185103954687098884),(1540,32040039506528530462162974),(1541,12618036865013211799574),(1542,1121527164670107874),(1543,981902380739747991),(1546,12544321962256001310740),(1547,139100838797477),(1548,75566202636138020875944082),(1550,93696104843579114092019731),(1551,68915560935102388437680260),(1552,756671264898752552),(1553,137453853073567),(1554,1121526065091354820),(1555,1126026915805282482),(1558,136904701681848),(1559,2393596711475411674350242536931350),(1561,2353017036685331608505703947599892),(1562,6789194545579406041221),(1563,99136086640974748669124625),(1566,5801001907481576369783034735730710),(1569,10330428898801078157332),(1572,16711614569),(1581,11363577186163293044765),(1582,16980476117),(1583,16980025501),(1585,16979976351),(1586,16980082845),(1587,1139548159443828909),(1589,215427259092119380839597580313),(1590,767558489956258394258014412822),(1591,1139548160517578949),(1592,126034796609696959604080660),(1596,10330568525233336295432),(1601,1035953272983052388),(1602,138552693104724),(1603,16913465464),(1604,252559716987521837668862312452),(1606,11274756149),(1608,136904768413865),(1609,11437508280944943357974),(1610,1071983720276615337),(1612,6937351642940008279125071646613526),(1613,124825059254943575884357657),(1614,70125113957525223174865049),(1617,6789217068525815013509),(1621,232759024658453856363122958367),(1622,2454463750953809414853244248834068),(1625,139104999669917),(1626,15906668685),(1627,881448370657337264749968695332),(1628,1071978769319690294),(1629,232759024658426834214059188244),(1630,232759024658426834214059221017),(1632,70124745022643199228035236),(1633,12618577314011262107670),(1634,16979451999),(1636,71952842199211978329579463414175285270),(1637,84626873593025476285333521),(1638,762606126775057607192803090452),(1639,16980304062),(1640,93998336402091954316001318),(1643,824258249356419222),(1644,3434472668208656014158568672651578567322386438),(1646,292182262238226994243993542676),(1647,103915929854108),(1651,8449433044008532385925),(1653,11437373172956055117849),(1654,2109625640725028670359478737354783),(1655,767558491468922935149192454185),(1656,767553956484439344097144332313),(1657,84627943571747290721992712),(1660,129659360427713059084247062),(1661,954875284611965077),(1662,6937351642939749885092600892956679),(1663,1376313),(1664,137454121533523),(1665,136903023714438),(1667,2150190453584401461496005454520324),(1668,252564251418715710793019604996),(1669,881444743842984925567394422825),(1670,16778715295),(1674,3991994021096221501340137090413146846458331140),(1675,15384967400829514850329),(1676,1032472521277227706945060118553),(1677,102763306875734995457712201),(1678,32702415023542671729326757736682564768141433520132),(1679,89464348029144242225225736),(1680,84628017489329624021360648),(1681,881448370657337264749968433157),(1682,108203325431501441642864647),(1683,17613609726801645310645872814238875652),(1684,15089828501747556081668),(1686,614085362986068507580593012881),(1694,1035927428419862556),(1698,8120614942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b40cd80711711 0x15042058b790c56 0x241426b8b2109e6 0x4044e987e51432) (w 0x1fc10b82bf174a 0x28d44a8869710a6 0x325203fc001111e 0x2c844288ba50c82)) (q (w 0x3cc2a085510ab2 0x38c31688b10da6 0x1a5c03f86b50082 0x223c51a8951120a) (w 0x10cc501407f8002 0x19045d289b30a02 0x1f5c2b889db14c6 0x15442ac84f110a2))) (q (q (w 0x22c436980f30a82 0x1ad402080e30c5a 0x254451a807f0226 0x223c482869709ae) (w 0x254458407f8002 0x316c0ee85730266 0x1fb41e5870b11a2 0x241408989d3064a)) (q (w 0x2561a282df0d46 0x7742b981771161 0xf2c38588d118b6 0x24144e983250fda) (w 0x38e1a282df0d46 0xbca080c39d0349 0x7ac62d41278816 0x15042ae88b101e6)))) (q (q (q (w 0xa840ba41298d2e 0x1ad42b98a090da6 0x4b446881dd0252 0xb7c1a2809501c6) (w 0xc26b80f100fe 0x22c4d5888f120a 0x30f203fc001003e 0x308c0b6408b831a)) (q (w 0x25635a89050dae 0x1ea071c62d143d 0x1ad404a86d30c56 0x256053801e80f7) (w 0x3c62b3856904e5 0x13cc07889f10185 0x1cb45198a1913b6 0x7340aa8add0e5e))) (q (q (w 0x157404a88d1023e 0x1b0434b84d70306 0xd6c077896d003e 0x30e000800300fe) (w 0x316c4f8856502b9 0x150435a8a3313b6 0x71c158872f0e5a 0x22c404a88d1023e)) (q (w 0x7c34b84d70186 0xd6c0a38001120a 0x44a8800300fe 0x108404986d2812b) (w 0x12b413940938c56 0x2b5456e85290187 0x13240ea88510546 0x161c2938869099a))))) (q (q (q (q (w 0x13f427485651a5a 0x51c4b686c109ae 0x4be0ec8183024a 0xf943f6870b13b1) (w 0x3bc65d89d3064a 0x49416f86a306b6 0x316c3c088d88267 0x53616f835b03a6)) (q (w 0x1a5c26b8129025d 0x234416f835b01de 0x4cc09286a305ae 0x254097c14d1162) (w 0xc03f8001003e 0x1cbc1398be880ff 0x223204ac15515ba 0x8dc44341618a46))) (q (q (w 0x13cc0e9827282c7 0x1cdc50c815508b2 0x302c59887ed0fca 0x5de1ad869709ae) (w 0x25fa0c2c3b71351 0x25ea0c6c88d0a4a 0x21e20cac8870a4a 0x250a0b1c52302c6)) (q (w 0x70c64881978a3e 0x28644ea83d2833f 0x9c3f286ad0357 0x104434f84d71816) (w 0x1ab41e940278b16 0x2a650c89d50152 0x2d844ff86390465 0x162c01380a9103a)))) (q (q (q (w 0x10cc34f84d70822 0xedc09b40f581ea 0x4dc291817e826f 0x58c0f7825101ea) (w 0x27fa07ac16105ea 0x1ef440e8aaf0c9a 0x10442c5831f0152 0x6be2918884826f)) (q (w 0x148c43c41c1876e 0x3d409b81c10387 0x58c34f843302c2 0x71c04a40f589ae) (w 0x232c08f81cd0ace 0x135c11b8965014e 0xd6c07786c10d2e 0x15442ac80b882c7))) (q (q (w 0x2e243208171055e 0x237c65c894b0d6a 0x1cdc0b141c18d82 0x1f2427984a50fc2) (w 0x8dc4d184110d6a 0x1a5c26b81c1076e 0x11ca0b1c56501de 0x48c37f881d0eba)) (q (w 0x9c10380a90232 0x135c61984110b16 0x10cc34f80ef0d2e 0x9c0c2894e804f) (w 0x61607a825112d2 0x47c2b3856902ed 0x2374180417781de 0x169c1d3840b0b12)))))) (q (q (q (q (q (w 0x18b4108889d0b5a 0x18dc631820d026a 0xedc46f8cb9117a 0x4dc0bb82ad0c0a) (w 0x58c34f8433030a 0x3bc36084d70aca 0x7c03f80f506b6 0x47c1c341378006)) (q (w 0x71e05388ca830b 0x6240e041e1846e 0x14bc384418983c2 0x104421a82cb007a) (w 0x316c27985030826 0x1cb45198a1913b6 0x23e456e86690e5e 0x47c0e68cdd030a))) (q (q (w 0xd6c077869709ae 0x318c1578b22807b 0xedc46f88bd0d6a 0x13c40138541055a) (w 0x14043f28a1908b2 0xf40c4869f0866 0x135c07a80ef026e 0x1b04001869704a2)) (q (w 0x280a013c01f00fe 0x57209bc0270002 0x337456e85650a82 0x134435a811f039a) (w 0x135c648860911ce 0x5760cf869f032e 0x1fc01380ef06b6 0x4dc0018697003e)))) (q (q (q (w 0x298c32387c8804f 0x1c644398134826f 0x21bc2b28274833f 0xbd40cf8c6302e2) (w 0x154415741e1868a 0x1ad45c4860d02e2 0xe7452f41e390e6 0x15f42b986d710de)) (q (w 0x148c44381e103c6 0x2eba0f2c6970d6a 0x1f9440e8a87198a 0x135c2c584110152) (w 0x11b20f5c4330d46 0x1024291819f18c6 0xd1416f82f50866 0x16b41d38126840b))) (q (q (w 0x1814316821110da 0x318c2b9820d026a 0x148c4378873110a 0x10cc0f582050812) (w 0x426b81e51406 0xc0a093c34505be 0x49c00f420589ee 0x49e001802700fe)) (q (w 0x13c429880c311a9 0x1e4450c8a7d09e6 0x2e241e18ceb0f1a 0x3bc099814d0aca) (w 0x9c18d8151024e 0x1b04001869709ae 0x1044054401f803e 0x2421540278b16))))) (q (q (q (q (w 0x88c29b8a73037e 0x2a654f832903f2 0x2cc2061ca910a09 0x21d2093c697040a) (w 0x104451e41bf8a46 0x13c2102c6970402 0x1b45a042079476 0x1b9425f8b8880db)) (q (w 0x17c45fa42098d6a 0x8ce1af8088842f 0x81610286711481 0x2c6a122c36313a5) (w 0x812139c42d0446 0x81634b82010822 0x11215fc3631815 0xfec02840458aa2))) (q (q (w 0x1bc0ed8b2880a3 0x164c493892d024a 0x2e1449641db8d26 0x30a165c935124e) (w 0x4941158b210cc2 0x205441d40c389ae 0xb363f087dd0e16 0x1b4a135c26b109d)) (q (w 0x1c2c17f42d98c56 0x7a4071820c85df 0xc7a179cb8907c2 0x2ea217dc9a50822) (w 0x1a405443018d3e 0x163c27e84e905d2 0x1a8c16f80ef0d2e 0x87614c821c8153)))) (q (q (q (w 0xa0e2d282830b51 0xc1e211821b0b51 0x244a18ecb4516b9 0x190c2e3431f8bee) (w 0x246c2f989b0866b 0x13c45cd883a86c7 0x1a5c5198a1913aa 0x19746688328871b)) (q (w 0x33243eb43cf8cc2 0xf3e1e784f10fc2 0x1fda1e9c5f31201 0xf5e00c800f002a) (w 0x24ca1f2c53b09cd 0xc6c0a889a5037a 0x11663c082fe8847 0x63c39a87df0039))) (q (q (w 0x1dfc3c389df13b6 0x1a6c26b82df13b2 0x17644d1401d8d12 0x17bc102418f9352) (w 0x2a542a08864840b 0x10443498a1913aa 0xc6c0a8801c88bf 0x165c17f401d81de)) (q (w 0xd2e1a5889e88cb 0xb9e06082e70669 0x282219ac42114e1 0xe9c57144218afa) (w 0x11a62a084b109e2 0x25ea228c5d708a1 0x205422844738a3e 0xbfc57e87850c3e))))))) (q (q (q (q (q (q (w 0x1ad423ac6970402 0x6141c6872e8913 0xe361ac84d701de 0x300460e83c503cd) (w 0x7ec0ff879319de 0x135c27882070fc2 0x8ac16f83590d2e 0xec14985a683cf)) (q (w 0xb8c1708d1c83f7 0x150450442938ce2 0xb8e1ec846085c3 0x280a1acc523110d) (w 0x17a44d8446181de 0x287c30f859b08a2 0x205410082070ce2 0x81e34b84f10fba))) (q (q (w 0x1146164864302d9 0xb7c100894911e6 0xe741de830305fe 0x1f841ce82ee891f) (w 0x80434b84f1040e 0x7d40fb8c18840f 0x190c16442ef802e 0x11461de84508927)) (q (w 0x17a450f861f0599 0xbfc1ce83a7115e 0xb363f0870b0402 0x230c4a189df13e5) (w 0x190c164877f145a 0x4d41de848f18c6 0x157428f88e71412 0x28241ce8474895f)))) (q (q (q (w 0x11ca258c9b10d6a 0x1ad4504839d08ea 0x3234257855d09ae 0x147c4bc44af8d2e) (w 0x3422257c4af0967 0x19942808659018a 0x18dc461803f0ce2 0x2a0412f859b0aca)) (q (w 0x20cc5c48ae91646 0xabc4ed8767102a 0x187c3bf87850f0e 0x1b4c17f841919be) (w 0xe9c23484f30dae 0x17a410082cd0d6a 0x25fc4bc88a305aa 0x16bc28f88e712aa))) (q (q (w 0x2ba201fc69709ae 0xf0c23b80c58c92 0x28243c188e319be 0x22ac1d381d30d6a) (w 0xb841ce8488859b 0x12c416a8201059a 0x135c01f82070a82 0xe742448358859b)) (q (w 0x81c2a082cd1412 0x81e646803f09ae 0x1cdc29181851109 0x13c40f387e1055a) (w 0x25844d2869709ae 0x11dc15780c4859b 0x150450488e319be 0x268c64186b5059a))))) (q (q (q (q (w 0x13f401f820711e6 0xfe23084af191a 0xfc103c51f1225 0x12642358afc807f) (w 0x24e34b80930c56 0x1aaa166c6b9061d 0xf8409a42e18c06 0x239c46188a31712)) (q (w 0xe042b282d705c2 0x1a8c099814d024a 0x2e22170c1470636 0xc3e0cd8303075a) (w 0xc3a1d6c5651711 0x1b5c369839d0c5a 0x2b7451989db0a82 0x47c0e6872f0e5a))) (q (q (w 0x250c26886b5030a 0x135c170851f11ce 0xfc5018c8d0d2e 0x18ac2b186d2807f) (w 0xfe230803e85c3 0xc3e091805f0489 0x24b220cc42d17e9 0x85a01fc03f0a3e)) (q (w 0x19a463844698012 0x33741d3846b8e5e 0x4d446788af030a 0x22341c08643014e) (w 0x163c29186ab181a 0x135c10289a90bf2 0x12264808c8d0d2e 0xaba257c5230c4d)))) (q (q (q (w 0x2e240b88641081a 0x12bc244856514c6 0x12262d789010d6a 0x1cbc0fc8aa51a2d) (w 0xe9c0e9815b15a6 0x12be03782d50bea 0x23241648a5f1291 0x9dc6318643073a)) (q (w 0x23cc35a81351966 0x275c06f81308963 0x47c3968add162e 0x22140e4806f030a) (w 0x1a5c18d8523055a 0x135c10289a512c2 0x4c663182ae81bf 0x2c8c3ef89f70a82))) (q (q (w 0x297c62d88c90f0e 0xe9c06f894905be 0x1a5c47984b11152 0x37e26b82050d6a) (w 0x34613842b0cf9 0xb8409a85f903ea 0x163c60686430d6a 0x2a9c56942ad8bf2)) (q (w 0x1bc08f81cd051e 0x17d426b889310da 0xb6440744b185aa 0x12bc0f1856d0afa) (w 0x148c1c080a70962 0x1aac6068641055a 0x13a406f85f90b1e 0x1ad46468697089a)))))) (q (q (q (q (q (w 0x21cc249819e81bf 0x7840bf42d98a46 0x32cc1de82d90a46 0x1c620f0c0ef0d6a) (w 0x37c0f082d98a46 0x1fbc15740df8912 0x156404144b591e6 0x78444b82af0aa2)) (q (w 0x135c25a820501e6 0x12bc25840838d6a 0x148c1c081e3014e 0xab42c78c8d0d2e) (w 0x17e435584e9089a 0x190c04182ad05b2 0x15945318b890c82 0x1134274848901be))) (q (q (w 0xb3436d4083991a 0x2e1a06fc16d0dae 0x2c34690884f073e 0x1cdc16a806f061e) (w 0x1fb438581910ed6 0x1f9450c84f30826 0x1a5c219869f0a02 0x28cc13541e189ae)) (q (w 0x56c09182270e5e 0x1bc0e982bf1612 0x2232166c3a705aa 0x23c291856519ba) (w 0x318c1ce88cf14be 0x4d42ae8cb30d3e 0x1a5c48089b11352 0x8b412e430f8d6a)))) (q (q (q (w 0xa941ce884f00c6 0x27dc2a080df0dae 0x1dac3858a190322 0x18e34b87ed0fca) (w 0x2214464856519b9 0x11dc2918c630f92 0x320c47988e3026a 0x9762ae86b509fa)) (q (w 0x237c66e80a7116d 0x21cc47b81330d3e 0x337423581848703 0x784465446b8d2e) (w 0x78623588bf119a 0x1a7c21980630a01 0x7840f78889110e 0xe0409a82a518c6))) (q (q (w 0xe7416a85f509ae 0x4d20f0c6b51966 0x1f24160847f05de 0x7842b28a631712) (w 0x13a4187825d0a46 0x323410286b509fa 0x104c14941e189ae 0x237440f819118b6)) (q (w 0x1fb43f287e90e16 0x61444641ef874e 0x29c2918737119e 0x79c4fb894f0fc2) (w 0x2e2416082af0a82 0x7bc280856514c6 0x22bc34f85e30866 0x24044db89691362))))) (q (q (q (q (w 0x135c10286b50d2e 0x252c23581c683cf 0x221c4558133074e 0x31610480c48267) (w 0x15042808a0513ed 0x4cc157869f0866 0x1ad434b84d70702 0x4ca0e3c0c50a46)) (q (w 0x1f5c4ed89cb0a46 0x337c504854113ee 0x4ce34b84d7038e 0x74c0ad873107f1) (w 0x22ac44383a700de 0x7fc08c8b86838f 0xc0c182886d073e 0x19c4309840118b6))) (q (q (w 0x206c0c88ba90b76 0x2cc43f087d70e16 0x10cc34f869713ee 0x9761ca83be8323) (w 0xa4e35a8a0918ce 0x15042918191038d 0x18dc1e184770526 0x15945318b890f92)) (q (w 0x79c2fa82d50266 0x4ce35a8c8d03c2 0x6465c4820908dd 0xf0c0cd8cab02fd) (w 0x9c38d82e10322 0xef426b89cb0fca 0x3bc43986b51966 0x159409b40278d3e)))) (q (q (q (w 0x17d4631846d004e 0x1ad4313819f110e 0x4cc646852301de 0x9e041813305b2) (w 0x22e41648a5f1219 0x9dc6318643073a 0x1ad446b81351966 0x2e240b8809e8107)) (q (w 0x47c04fc56515ba 0x5340e980a3007a 0x247464686c109ae 0x20c44c86b511ae) (w 0xf2041c1bf0d2e 0x21d445c813382ee 0x1b0409a852318c6 0x28a09bc8d7123a))) (q (q (w 0x2474360814d0266 0x246c09b8899037e 0x1b4a041c0270106 0x3bc0df40a3887a) (w 0x16aa013c0270106 0xb7c62d40838532 0x164c3498b288267 0x76c0c283ea826f)) (q (w 0xc6c03b41778d82 0x113403782cb057e 0x148c43b4077926a 0x1de36080770323) (w 0x1f8439b81770321 0x112a09bc44d026e 0x18ac5c48b1b04fe 0x2c244fe82af0446)))))))) (q (q (q (q (q (q (q (w 0x190432181d3020a 0x226c2918c0d10ee 0x24cc15685f90b1e 0x13a467f8077026e) (w 0x113436084d709fa 0x242c49c82d511b6 0x1de01f80270d6a 0xf0c4938c9b0e59)) (q (w 0x159457482c918f2 0x318c0b886431176 0x1c64037813504ee 0x6aa09bc8db10ee) (w 0x274c19287e50ce2 0x5de351841109ae 0x31e209bc523026d 0x318c45d811f0892))) (q (q (w 0x21dc38c806f026a 0x24d429188db09ae 0x242c03b8cff026e 0x37a013c03f004e) (w 0x190c597403f8aba 0x37c1ce80cd00ef 0x33635a89050dae 0x280c053812f12a1)) (q (w 0x28cc24741379376 0x1a5c0c2838d0e5e 0x4dc4688a030b26 0x1cd40c28a028323) (w 0x22c41d382ff0f0e 0x234410085e90322 0x3341494191826e 0x21442b685511712)))) (q (q (q (w 0x163c2fd8093087e 0x248c26b81911356 0x260464686971386 0x24ec09b88d10d6a) (w 0x3c456e40cd804e 0x1b0426b811f19ba 0x25b44dd81831406 0x22c41d3847481e3)) (q (w 0x4dc46886b501e2 0x1a5c2c58a41174a 0x270c4d985dd09ae 0x73450141838402) (w 0x4ac31b8b248323 0xe2c164822d0876 0x1f8452f870b12a2 0x319c27982a5073a))) (q (q (w 0xb8407880df0dae 0x25b44dd84d70aba 0x177435a8697120a 0x4dc46881911386) (w 0x8243d183a281e3 0x156427888510fc2 0x3120cfc5410aa2 0x67c36b8cdf055e)) (q (w 0x26ac07888b1074e 0x26cc5d281910306 0x135c09b88d1019a 0x24ec6468697120a) (w 0x1ad449189c305aa 0x9c49d8461004e 0xe9c63288b0819b 0x9c49d80f1873a))))) (q (q (q (q (w 0xb2452f80b88307 0x190c46885710ada 0xb8403d827702e2 0x1ad4482855d026a) (w 0x1b9c10482f88357 0x1b4c66f862b055e 0x71e35a89051412 0x1a0c2b8864113cd)) (q (w 0x15442ac82dd10a2 0x60c0d581c70252 0x8144d586970b1e 0x33449d8c8d1246) (w 0x60e01386b509ae 0x6a41fc8a070715 0x272c46881b30256 0x18c03d82a51816))) (q (q (w 0x25b44dd855d026a 0x8144d58697120a 0x67a031c6b509ae 0x29c46881c70392) (w 0x4ae458893b0d2e 0x1b4c0ee862d02e9 0xb7c41e812911a2 0x44c2b2812b12a2)) (q (w 0x7bc4478c0b1396 0x3c403188b1059a 0x60c4d98ba50866 0x24144b689bb0d6a) (w 0x270c2fa82d50d2e 0x323449182051356 0x9c26b80cd1276 0x35429e84e680c7)))) (q (q (q (w 0xbc453d839b01ab 0x24142288c6481e3 0x2342095c0f31162 0x40c2b9856504ea) (w 0x3234482812b12a2 0x24ec03180f31162 0x18ac4d54103804e 0x1f944ea89f51a16)) (q (w 0x15942b689cb10a2 0x15740cd8b890412 0x241426b8c65077a 0x3cc45889c30bea) (w 0x75c137412b9366 0x102456b88d10226 0x4ac4a882df0456 0x135c08189b30866))) (q (q (w 0x3346468923120a 0x3cc45880ef111e 0x336013893b00c6 0x2952081c2eb19cd) (w 0x1a8c60e412b8bae 0x60e351828a82eb 0x2c1a0cfc68b0695 0x1a7c5d741a987fe)) (q (w 0x6ce1fd8ae08357 0x33ba0ebc35319e1 0x1a4c69141db8d42 0x79e3498d1a83c3) (w 0xd82059c1f50165 0x1a8c0bc41ef86e6 0x2ae1bc80aa82f3 0xc62036c5f500d9)))))) (q (q (q (q (q (w 0x16cc070420597de 0x8b63518b9e81c3 0x119a137c3fd0f69 0xdb407e427585d6) (w 0xa2e1b6846281fb 0xb5a149c6a51405 0x1a7c61742ad823a 0xb363498a408597)) (q (w 0x41a16bc6a319f9 0x1a4c1e841078b66 0xbbe351832485b3 0x42217cc5730d5d) (w 0x17540d541098b46 0x76e1a381da8357 0xa42187c41116cd 0x30b41b883bb17de))) (q (q (w 0x57c087431986e2 0x5c00681b102e6 0xc6c17a84e90522 0x1bd218cc31906e2) (w 0x9c18c83258bf2 0x7a42b281708633 0x2e240b882ae868f 0x74c04f8cbc8697)) (q (w 0x27e35a84d7024a 0x1a4c04f852310fd 0x250c47389791146 0x1ad45ac851f14b2) (w 0xbb45fc8bf086c3 0x7a406088b50dae 0x2e21c0c6b51202 0x22d436b82ed17f2)))) (q (q (q (w 0x1ad446f81e90182 0x22d42a883d68173 0x147c47381e91412 0x163c60686410c86) (w 0xd8610383610bf2 0x27a1c5c06f1775 0xf0c48088af1926 0x1cb42b289df1712)) (q (w 0x1bc092838b048a 0x253c44686a316b2 0xe3629186b514b2 0x1bc2b98aeb051d) (w 0x2a6443c81c10d26 0x2d6422684d71292 0x12d464989c08383 0x2e240b886410786))) (q (q (w 0x159450c89df14c6 0xe2c122872f0e5a 0x1ad426b806f024a 0x5da1cfc6a316b2) (w 0x15cc43783cb025a 0xe7c0f188850aca 0x1ad42d78b590382 0x2b7a0bbc38d0bea)) (q (w 0x148c0bb41c18822 0x23541398b0c82ef 0x1cb439989db0ece 0x7a4210438d8716) (w 0xb541c6887303c6 0x190432183810172 0x15fc606834306fa 0x5dc2fc858f0d56))))) (q (q (q (q (w 0x226205cc36109ae 0x6fc1b3817794b2 0xdf635a84110d26 0x7a450488b50089) (w 0x163c60686410c86 0x235c1be89190bf2 0xc641b080b9121a 0x57c0594045804e)) (q (w 0x2e618d81b102e6 0xa4412a80e30335 0x1f9c02a83df0172 0x156175837105ea) (w 0x2e6022802709fa 0xcaa071c5651975 0x15943968b8913be 0x30c66283ce82bf))) (q (q (w 0x30e115812509ae 0x74c4f2815f1975 0x11cc115851f1146 0xd0c35a812514b2) (w 0x7a20afca03032e 0x28245318b890582 0x74c65e85410aca 0x11cc47388a30186)) (q (w 0x1ad41e3851f14b2 0x280c1a686ab0b9e 0x2e4103815f032e 0xc3a061c027008a) (w 0xbcc15789490a82 0x22f42b98c631646 0xd9403782bf023e 0x70c46f86b509ae)))) (q (q (q (w 0x15040a9415f9296 0xf0c16082af1926 0x34f45318b8903a6 0x1cb447b856513be) (w 0x4941c58b85048a 0xf1c26b86c100de 0x54e0af834d0d6a 0x5ce26b87d90381)) (q (w 0x33b20d8c57305e5 0x6c443741c38796 0x6bc0e1852310e6 0x8ac21985e302e6) (w 0x135c0af815306b2 0x2b540e9817682a7 0x10cc0df80890d6a 0x30c0a9891b121a))) (q (q (w 0x11601380450172 0x2261dd855d1715 0x9ba05cc52b16ad 0x178c4d840c3891a) (w 0x25f400f41538bea 0x14940ca85d102bf 0x11c40a3818d0472 0x57434b892682e7)) (q (w 0x7a0aec34306ea 0x147c355897d0b9e 0x114501815d02ef 0x173c304815e82bb) (w 0x636631813482bf 0x53415688a31186 0x1a8c28f892d11ce 0x5760ae8293032b))))))) (q (q (q (q (q (q (w 0x29320dfc47b181d 0x1140ae820782be 0x6240b1803c82bb 0x253400f894f0bb6) (w 0xf612886c1124e 0x7c307861305f5 0x1aac1db85cf02c7 0xf626b803d06ea)) (q (w 0x114c0c4cbdf003d 0x1f744ed881511aa 0x1a4c0e0828f0fae 0xd3c09284d70822) (w 0xe741c28a088473 0x1a8c4998423029a 0x49c0e74245869e 0x5340548069073a))) (q (q (w 0x113416f8697065a 0x5441a781250d46 0x1a630282390636 0xabc0e980e31711) (w 0x190409a81051136 0x24d42c78c0d04ca 0x1a446d89390bb6 0x1ad4302834f003e)) (q (w 0x1a601e8239048a 0x534466818d1159 0x1a447d8937055a 0x21e201ec03d0d46) (w 0x7a034c37f06ea 0x173c0c440a98bce 0x1f7440a86ab01c7 0x135c20886930382)))) (q (q (q (w 0x49e4d2801e820b 0x41435584710b9e 0x17540f2406980d2 0x20443b8889003e) (w 0x1140ae803d00d2 0x7043ee881501c6 0x11426b84110d26 0x176c44640e382ba)) (q (w 0x1aac1bf887703ca 0xf4034801f020b 0x2222034c04502ba 0x57401e80690102) (w 0x1814093403d808a 0x114071803d0b9e 0x754035815a807b 0x173c302816280d3))) (q (q (w 0x57401e8a4d09ae 0x1e6c1fc403d808a 0x11ac0cd83ac808b 0x2824369839d0542) (w 0x64408f8add0a82 0x4dc09788d112a2 0x24144dd84d70d6a 0x223c226835b0d2e)) (q (w 0x4ba040c03d1276 0x71a071c03d1376 0x26ac4d98077026a 0x276c2a081c11816) (w 0x1cbc3968add1432 0x234408f8185039a 0x1a5c48284d7014e 0x18c03f85cf06b6))))) (q (q (q (q (w 0x254404089811376 0xf449d888f01c6 0x26ac2e889c28103 0x19fc12182631366) (w 0x24140f78a17142a 0xf44dd807f0b9e 0x20409c806306e6 0x4dc2f389c281c7)) (q (w 0x26ec031807f1276 0x1ec0e34127807a 0xd1409481271356 0x135c071895105be) (w 0xbba071c03d1276 0xb7c1e5812d068a 0x112c02b8040824f 0x325442d82630c82))) (q (q (w 0x179c4d989ab0b1e 0x270c29089810bb6 0x173c4828951146a 0x159403c80288083) (w 0x4b43518345024e 0x1fc0a388d10082 0x24ec031808101c6 0x25b44dd86c109fa)) (q (w 0x29cc0184029807a 0x163c10a816700b6 0x10641185b88063 0x270a031c1251405) (w 0x29c4a84079807a 0xf944d34081807a 0xa7412586d90b22 0x3ec188896f0432)))) (q (q (q (w 0xcec08381e91946 0x1c5458c8cd704b2 0x234408f888f06de 0x13f44a882eb0102) (w 0xa401e890509d2 0xe6a071c1130d6a 0x21441ec82ed02fa 0x15fc19a81e90182)) (q (w 0x17ec2c78723087e 0x38a07dc6b5120a 0x124c0f440e380c6 0x15045d28a09141e) (w 0x135c44782b119ba 0x1ad452c803d120a 0x9f40c541078052 0x1f9c12a8311143e))) (q (q (w 0x1a4c083812786de 0xbac01e89050b26 0x196c66e41298052 0x41e01e888f020e) (w 0x214c188821904b1 0x41c1b7810304aa 0xf448281291356 0xac2083c02905d6)) (q (w 0x26ac54d869306de 0x150450f862d053a 0xf740cd82af03d2 0x296408385650dce) (w 0x135c4a8808111a2 0xf435a8029120a 0x3ec4d9408181c6 0x2c82094c22b01f7)))))) (q (q (q (q (q (w 0x22e1fc8c930116 0x1fb439b8c431405 0x38c097c4d70a0a 0x296445880810d46) (w 0x4de01e80290d6a 0xac4298848d1811 0x25b44dd84d70546 0x74c63584ad028e)) (q (w 0x22c4621872f1432 0xca409489aa8273 0x277c09c86610d26 0x69c5018c430e5a) (w 0x1a8c07189231302 0x1ad452c88b10102 0x4dc2b2803d0052 0xa8c06182b08253))) (q (q (w 0x2b9c64981d70452 0x614635872d13be 0x22c44dd84d7111e 0x15a40c88a010796) (w 0x4dc09488d10ace 0x248c071808114b2 0x20601e86b50052 0x66c0f4820f1535)) (q (w 0x26cc121833907ba 0xbac1b680fd0ba2 0x2542061c9050d82 0x26ec03f80c300c6) (w 0x1cb2031c03d0052 0x26f409740e38e1a 0x13f44dd807f0186 0x22c403c808100c6)))) (q (q (q (w 0xf401486b514b2 0x26ac2d880fa81fb 0x198434989df0652 0x310c09c8ad50e5a) (w 0x26040d38a0303a6 0x1fc06189bd12a2 0x20403184fd1376 0x1ad452c88b100f2)) (q (w 0x3f42b2803d0052 0xe7432b83f881f7 0x150439a8a090f42 0x135c44782b1030a) (w 0xf2c35a8a5900c6 0x26ec03f80c312a2 0x64401480790102 0x4a601e80fb11a2))) (q (q (w 0x17442a8855900e5 0x283405589ab02ca 0x612097c251120a 0x4bc447812907aa) (w 0x159407d88d10796 0x30c4a8806301fa 0x26ec4c0808100fe 0x18e03c8029007a)) (q (w 0x96412a8c171535 0x234408f888f06de 0xa401e8905014e 0xc3c03940818226) (w 0x1ce2a085510ab2 0x77417c82ab1356 0x494468888f0ae6 0x44c0408951025a))))) (q (q (q (q (w 0x18c014803d120a 0x26ac18789b28103 0x287c428862d0c82 0x7a42a085510ab2) (w 0x1b9c1ee819b055e 0x2344083856514c6 0xa44828951014e 0x248c04080630d6a)) (q (w 0x72404540fb807a 0x26ac0d888d10796 0x1e4c3a48a190382 0x14143f687e50f46) (w 0xb54031890509ae 0x1a8c491808100f2 0x1ad452c88b101f6 0x324a045c03d0052))) (q (q (w 0x277c04f86e70786 0xe2c5c2872d1366 0x204031890509ae 0x296445880fb1246) (w 0x159401e80290d6a 0x6c40a440fd8116 0x1442794107920a 0x28640c18c9302f2)) (q (w 0x1e6c3ce89df13b6 0x8ac0e1412989ae 0x21441f889b30866 0xe7450485510ab2) (w 0x159c2b4812907f2 0x41c46883cb0392 0x22c2b280fd111e 0x20407d8a591162)))) (q (q (q (w 0x135c49185f505aa 0x1ad4014803d1376 0x2fca040c06300f2 0x2b241e682e70766) (w 0x26ac4d982150b1e 0x1fc2e785e70bb6 0x1e4031844d0102 0xf448289bb09d2)) (q (w 0x1e667f80638052 0x30c4a8834f1405 0x1fc03180291386 0x20601e89bb00f2) (w 0x176c4d580311365 0xc622685cf0bce 0x1e403f80811386 0x13a401480630686))) (q (q (w 0x49a014c03d1376 0x19c456b403d85d6 0x18e09286a30552 0x1e643980e9112d) (w 0xbac0818abd04ad 0x2d8a040c90506de 0xc9402a408b825a 0x17e43208c0c80ab)) (q (w 0xa7410f40c38b1e 0x2d7c36d8bcd0d72 0x3ee2ae8a590776 0xb6207ecab710fd) (w 0x150430f878d178a 0x104436b86d508be 0x21d407488988207 0x8ac2f18b48824f))))))))) (q (q (q (q (q (q (q (q (w 0x247c66285048253 0x1e3c3c8881f14fa 0x2c8c138412f8d46 0x4bc1918ae70786) (w 0x49445488ab0456 0x4be35a84d701d2 0x318c1e181e90205 0xfe209bc6b51646)) (q (w 0x1cd41ce81398f42 0xf2c0e68c790206 0x22bc16a813704e2 0x49403788a90bde) (w 0x1e406b84d701d2 0x4de35186b514b2 0x15cc13883cb0115 0x6bc0a581e30aca))) (q (q (w 0x296417a86c1026e 0xaca045c6a30d6a 0xc3c208858b0866 0x6bc44386930bde) (w 0x147c07e808b025e 0x49c14880b10d46 0x33fc26b852300f2 0x139a045c6b514b2)) (q (w 0xbb42a886830032 0x7a40608a09116a 0x30c606857f0c86 0x4be35a858f0bf2) (w 0x4bc69e80e9110d 0x9c41e5812d0252 0x49c05880fd0362 0x13a436084fd00f2)))) (q (q (q (w 0x147c35a8a5909ae 0x22c02a85230116 0x9e01484fd004e 0x33401480d701f5) (w 0x77403982aa80ab 0x8d44d589230ae6 0x1ce013802900aa 0x26ca03cc17103d1)) (q (w 0x4a43a28103068e 0x23440e4812d0796 0x33fc06b84d700e6 0x254435a88b11356) (w 0x2414066803d137a 0x13f40148055046a 0x9c49189c31732 0x9c02a82351402))) (q (q (w 0x2840da403d8052 0x3bc62f893a80ab 0x9c014888f046a 0xbe4089810680e7) (w 0x33401e8027120a 0x22e03981471406 0x1fb43d1874900a9 0xaba02ac1c913a6)) (q (w 0x5c41f886e70586 0x4a44d980550aca 0x22c409683cb1402 0x20452c8951137a) (w 0x35c26b84fd0d6a 0xf44828cff0052 0x33404588d100e6 0x9c49189c305aa))))) (q (q (q (q (w 0xc2f38626804f 0xf60138029126e 0x32440bf844d0329 0x3bc49b80030b9e) (w 0x1c6a02ac0270052 0x3bc02a892d007a 0x6417b403d8052 0x18ac2b8856d04fe)) (q (w 0x1b044fe8c6312ae 0x324401e803f04f6 0x24dc46d80030b9e 0x1c642ae802701de) (w 0x41443f403d8052 0x173c648817f0a3e 0xa40138889003e 0x173c07a403d807a))) (q (q (w 0x51c14686ab02e6 0x7ac4d2405586fe 0x11c42e7801f135e 0x5dc02a828d0d56) (w 0x156013803d06fe 0x15449b8c490005 0xf6013803d06fe 0xf202ac027040e)) (q (w 0x2072039c027149a 0x6ac349841117d6 0x7c30889af134a 0xa3402a80730b9e) (w 0x9c01e837b0092 0x1560f48204807b 0xb9a039c4610051 0x37c2c78c6704f6)))) (q (q (q (w 0x176c4d589b305c2 0x1cc35a89c30bce 0x9c03f85cf120a 0x3cc458855d1376) (w 0xf449d803d0052 0x283462f823480e7 0xf401382510052 0x35c1c7408180e6)) (q (w 0x22e04080730052 0x3a44e180311405 0x1cc040808b1162 0x9c01484e900fe) (w 0x2482013c03d1376 0xc7a014c5d90bc2 0x235a018c5f71842 0x1544047403d87a6))) (q (q (w 0xd2a039cbf10ada 0x1bc45f8856d0aa2 0xcd401e86b5087e 0xc401483630b1e) (w 0x9c000831d0b9e 0xf9c1f989e0807b 0x1194279401d803a 0x2545198a19074e)) (q (w 0x47c0c281cd0e5e 0xba4046407f89ae 0x7a45d080c08103 0x1cdc0c28d448117) (w 0x63a046c3690fc2 0x159c03f4095944e 0x26dc4678cdd0ad2 0x1a24000869b0bca)))))) (q (q (q (q (q (w 0x1bc44d4407f86d2 0xfec36080a700fe 0x290c18d808d09e6 0x9c34484d70002) (w 0x1f9c05982ae80ff 0xbac19c86b5014e 0x150403f896b06da 0xc6c121808d09e2)) (q (w 0xf434484d709fa 0x9c00080951486 0x1a6c00e896a80ff 0x27a00ec1250002) (w 0x1a2437887211202 0x25cc00e802706d2 0x290c01e825100fe 0x760138001012a))) (q (q (w 0x3bc074872112d5 0x9c0008a43003a 0x7429085ea803b 0xd0200ec0270002) (w 0xbc453d8073037e 0x98c17384bd0336 0x163c42d8c950486 0x1fe48086b50636)) (q (w 0x23444683731939 0x150450f84f1052a 0xf74157862d0422 0x24c03982090336) (w 0x1ad418d868909ae 0x1fc2ef897f1202 0x13a42e7803d003a 0x5a4013800109fa)))) (q (q (q (w 0x1a9c49c807f0bbe 0x173c27484fd0de2 0x7401e80270002 0x233c1ec8b228127) (w 0x22bc07983a714be 0x98c173827b007e 0x42e786890b1e 0x240435a801d007a)) (q (w 0x9c378894f1272 0x49404040958126 0x1a6c1c982df037a 0x54400e85930d12) (w 0x253c49c89b71256 0x2542ef897f0126 0x20601386f10002 0x25fc04085210c4d))) (q (q (w 0x437880950bbe 0x330419c4081804e 0x7dc368808b0476 0xbac10a85a90b5a) (w 0x24e00283b906da 0x256446808712fd 0x17644bd8087110d 0x102c279808d012a)) (q (w 0xc6c1b6805b0126 0xf42e7868909ae 0x42ef8081003a 0x17644bd405b804e) (w 0xde4446408792fe 0xb9c1b383b3131a 0x1fc131840b129e 0x13a427e858f02ce))))) (q (q (q (q (w 0xf400085cf0d12 0x24040408721003a 0x302203fc0270de2 0x10e4246852b15ce) (w 0x2b541748add0b62 0x273409283671976 0x223407481d300b6 0x177c4d8897f0156)) (q (w 0x25a44db890100fe 0x20437887210d4e 0x1a2401e801d0b26 0x135c013869b0002) (w 0x61408f89ec8003 0x9e2848154803b 0xf635a88e113e9 0x16e2a885590ff5))) (q (q (w 0x1fe31584250b55 0x1cca040c2b50181 0x1a403584c5080e 0x155c2ae88a480d3) (w 0x4d401e8492811b 0xeac3b940938aae 0x15cc1a540958742 0xbc41a0409f8d6a)) (q (w 0x27c46840a18336 0x27c46240ab920a 0x234055851b11d6 0x2c600081851886) (w 0x2ae2ab851b0155 0xf0c05583f71189 0x1cb44ef8ceb0dfa 0xb7c00081250162)))) (q (q (q (w 0x1a5466640ab8692 0x5400c84028163 0x33621484250906 0x158435b84df02f5) (w 0x25fc2f4897881bf 0x241404940f5955a 0x3f60928aea8127 0x1872081c557013d)) (q (w 0x27ca082c20115fe 0x28cc4fd41078c32 0x39c0dd801d0e5e 0x27c432f8302803b) (w 0x1cb451989db0a0a 0x1e42093c1550e5e 0x4b4675834919f2 0x4b454586fc8253))) (q (q (w 0x3262096c2df068a 0x212441f879313b6 0xd542f6869b0d52 0x1ac4c0412f8d0e) (w 0x137c341413790d2 0x5260fa81f70906 0x52e13b827907c5 0x49c0aa866915e5)) (q (w 0x4c635a8130824f 0x39c0a6c45902b5 0x2b0c22e415d874e 0xca4337804082c7) (w 0x106031867315ae 0x18dc1918823123d 0x8ac5c48a630786 0x16ac50984fa80c7))))))) (q (q (q (q (q (q (w 0x59e0378c7882cb 0x16fa0b4c22b16c1 0x3224194417383a2 0x102c2cc86710b16) (w 0x39406c82d709f6 0x494656815901ae 0x275442487370f26 0x1aa441f89db1082)) (q (w 0x3661ab86870d36 0x102072c4330595 0x4144d44041824a 0x1c2c4ea86f11242) (w 0x1a2c35488491082 0x5d420d4105863a 0x4941158169195a 0x206c69288490f26))) (q (q (w 0x1a6c34386a9107e 0x31e431b85b682d3 0x5a44a78d450592 0x42c585d30b32) (w 0x275442487371202 0x1aa441f881b1082 0x4ba0b4c69b0d0e 0x159408f894f0786)) (q (w 0x5c446782c90dca 0x5a44d881030c86 0x1c8428e888d03a6 0x248448089a90116) (w 0x121418e803d1272 0xe7408286b511c6 0x317430f85571412 0x40e378869b19fe)))) (q (q (q (w 0x102082c22b0081 0x26c4097c22b0866 0x22344bf80c102e2 0x33fc490890100e6) (w 0x6b42b6869b0de2 0x147428c83970062 0x18ac0d684df0a7e 0x3174504803d0206)) (q (w 0x146459e40318aae 0x26c4014822b0082 0x13f4490888d011e 0x15c41f88cff0d36) (w 0xc437885570a3a 0x177c04340298206 0x13546618b888063 0xf0c043c0d709f6))) (q (q (w 0x49434d8ceb033e 0x276c424870b0f26 0x294c354807d107e 0x126c504839d0d36) (w 0x317435a855711c6 0x23e28e8a5b06ae 0x2cf42b281711361 0x276c46a85050a32)) (q (w 0x1aa406c883f09aa 0x26a4457868703a6 0x187c34d855709fa 0x5441ab812518ba) (w 0x24040f482a50636 0x94404781090de2 0x147452d85571412 0x21c07b408f8052))))) (q (q (q (q (w 0x253c6a2819b023e 0x155c471849b007a 0x276c0478c5d0d6a 0xda452986a9107e) (w 0x240428e8a5b0d36 0xdb412a40878de2 0xe241b680a70166 0x13f428e808f010e)) (q (w 0x21e2ab8a090052 0xe5c2b680df12ad 0x155c50484df0a7e 0x25e1e18096811f) (w 0x49441f822d11fe 0x324c04b83008167 0x1fb43f48793103e 0x1aa432e865f11aa))) (q (q (w 0x25fc4d88b3d0166 0xd5c092869b09fa 0x1bc44808079012f 0x15b418d808f077e) (w 0x296c504853f072e 0x6b428e84df0a32 0xf462e80870c56 0x1bc403940798aae)) (q (w 0x3174043862b00f2 0xfc4378809680e7 0x15c428c851d14b6 0x1cc2b880c900e6) (w 0x17aa039c557010e 0x15b40d640798a32 0x146401840878ae2 0xe5c173408f87e2)))) (q (q (q (w 0x1464018858f0292 0x23c0d684df0a7e 0x173c03c862b010e 0x3174504803d00e6) (w 0xa62ab80290d6a 0x5ac45885810339 0x297c3a380d701ce 0xe742b2857311a2)) (q (w 0x155c47184a11412 0x1a543518c5d0d6a 0x255a039c2df1356 0x155c50481d9076a) (w 0x1e412e86e680f3 0x147444780730b0e 0x28c504803d1276 0xc6c35a85570052))) (q (q (w 0x19c437f875880e7 0x60c5ec804302de 0x6d4649832715ce 0x277c4ea87650372) (w 0x1e6c3ce879f0e86 0x74c35182d507f2 0x10e1e58125069e 0x21a402e8581017d)) (q (w 0xfe40b98159058e 0x260464d879b0e5a 0x15cc46883cb0a32 0x1284051839d0aca) (w 0x282462e86b511c6 0x42445881d30aae 0x14744478125069e 0x21e1d9895680f3)))))) (q (q (q (q (q (w 0x21a427d80d700d1 0x21c09881df0732 0x14644d989810866 0xd3c03c858702e2) (w 0x1cc28e81e9111e 0x28244e189050636 0x238c24d80a30052 0x1a662e86b50aae)) (q (w 0xe7445880e7024d 0x24140cd86e70aca 0x73408f86b5007a 0x24ec447835b11a2) (w 0x1464072898080e7 0x24c03cc9b30b16 0x1b9c2b282c90c6e 0x155c01e89050336))) (q (q (w 0x29c468811f0d6a 0x29c0398a08810f 0x1e2039c5570a3a 0x21c03981e90c86) (w 0x159428e888f023e 0x66c46886370dce 0x1a44a880a70592 0x1ad401489051356)) (q (w 0x1a62ab803d1412 0x71a039c63711fd 0x17f417340798aae 0xc044d9858f010f) (w 0x36c0308cd90cba 0x14644c0818502b2 0x194416882d51246 0x207c39a879b07f2)))) (q (q (q (w 0x1e3c3c889df1466 0xf2c0e686fd0f1a 0x1e403d83b511a2 0x24144b6893b05be) (w 0x28241ce803d1386 0x4941a785930aae 0xa4034851d111e 0xecc0d8895680f3)) (q (w 0x2824482831b00f2 0x1a4315855700e2 0x2e2203cc02918ba 0x1c403c89510336) (w 0xa448280690c56 0xf62ab803d18ba 0x26ac2f385191301 0xd2c4d940699386))) (q (q (w 0x1c428c89810bb6 0x317401e80690c56 0x270c48285570d6a 0x2c1467540298052) (w 0x326c3968c78807b 0x1a7c1a9810480d3 0x277c1ce804480e3 0x25fc2ee897a808b)) (q (w 0x146c014407982a6 0x1ee2b883f08053 0x2644047c6f1131d 0x25e01480010127) (w 0x1c4059c5231101 0x261c48a85ef0866 0xb7c08340bf92ea 0x159402180b28193))))) (q (q (q (q (w 0x7a44528957054a 0x3244978a590766 0x23141ce861f0796 0x16c04f86d70da6) (w 0x23ac4c5895900f6 0xa400086b50636 0x10c05f89888087 0x17bc67f8097131e)) (q (w 0xa44ba8987122a 0x1a8c09740438002 0x231439a8c78817f 0xb5412f80a70ed2) (w 0x17bc67f8201131e 0x148c440806f130e 0x25d404b8043128a 0x3260148001122a))) (q (q (w 0x25140648291125d 0x401488eb0086 0x191c1574043812e 0x1f245318b89011a) (w 0x4b41e585650252 0xa400086b511d6 0x33ac41181aa8193 0x2c8c53183c30c6e)) (q (w 0x1ad406488c50ae6 0xa400089890866 0x1cb40398a6281b3 0x1a7c00e81bb0aca) (w 0x1594165401d823e 0x11dc16487c90c6e 0x229450488e3077a 0x231408f801d011a)))) (q (q (q (w 0x162c06c8945014e 0x179c47589890866 0x44c786b5130e 0x10b4096401d8052) (w 0x8fc0b885cb0aca 0x39c46288a5026a 0x251402d80ab013e 0x74300823700f6)) (q (w 0xa447585231102 0xfe200ec6a50002 0x19443cd8ab9012a 0x74c1658c9b004e) (w 0x104118822f024a 0x340407c40278d3e 0xf2c013856504ea 0x10cc4c58959118a))) (q (q (w 0x49401480010d6a 0x160c445810e804f 0xabc5d58297186a 0x2c8c531820d00aa) (w 0x88c013857318c6 0x10cc34f88eb0082 0x148c440828d1312 0x1ad452c88a506f6)) (q (w 0x9e0148001131e 0xbac153844f0515 0x162c01389450083 0xa344c485910baa) (w 0x13f400e892f06f6 0x4014898711d6 0x2514020892e803b 0x148c440834f06b6)))))))) (q (q (q (q (w 0x741a1828d0b22 0x23ac27e80970086 0x76000802912ea 0x2ca013c5e3017d) (w 0x17d404b8cff017e 0x44c7891512ea 0x193c47f40418052 0x31e408f872d02c6)) (q (w 0x2204462806f039a 0x1044a28523014e 0x17d404b8cff0866 0x44c7891512ea) (w 0x15b43fd40418052 0x1b4c157862b1712 0x30c606805b0c86 0x1044c485f90b1e))) (q (q (w 0xa447580970d6a 0x23a020c01d0002 0x27ea021c0290002 0x18dc45288ff0efe) (w 0x318c53180f9007e 0x176c06488c50ae6 0x49447585af0866 0x251429188810692)) (q (w 0x104024892f076e 0x26444c78975003a 0x15601480010086 0x994073803f1149) (w 0x1544c4858f0156 0x2514291888111d6 0x2644024892f076e 0x400e80410086)))) (q (q (q (w 0x10c4c8851f0052 0xb200ec0010052 0x2e32014c0bb053e 0x20c0b2402d80ca) (w 0x10cc26e8d14807f 0x2ae457686fe8083 0xae101802a8087 0x1064ed881b0081)) (q (w 0x10445c786730599 0x2e0a02ac2010bde 0x2b1450f88b50b42 0x1aa202dc6f504aa) (w 0x298427840739786 0x2361128d268107 0x171c2e280590499 0x1f7c53e80b480b3))) (q (w 0x2672047c4d70e6a 0x744c240958de2 0x298c16082ae812f 0x24bc00089308157) (w 0x9842d082208167 0xb584ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,6235476935654773530676),(2,1031427681043259561),(3,860288145685758111),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,170160459376033757968297982934666850107414),(14,2072663),(15,761166618121920597),(16,619027450555899340452879679642),(17,9335092954871377789040),(18,16912908340),(19,31133049917339089525612569),(20,515044718533180521813973803150),(21,1072086601907026440054445768709),(22,84626873593025476553809925),(24,126457259958377),(25,98967322140813),(29,71335183677961894102401192),(30,19275570662039498677396522685427818516),(31,39216871107069651019518920144669016232),(32,37726326899145225320345661734525394021461258190852),(33,67297846542059583611342566561849425926),(34,11474726028265533079584),(36,136904567070889),(40,262470492295739760873408970758),(42,250093509754502660037707898900),(44,71939646596776408078729384),(45,9335173998771600531618),(49,626464759061875204554702004246),(52,232759023809876606823352705032),(54,12101573059248096878609),(56,31435871731111196889522201),(57,2454463750953809414853244248817672),(58,15089819494548301324294),(59,1044962122512392367),(60,126457259827241),(61,16980435151),(62,12080586804),(63,9335083949870810767524),(64,860289795288826018),(65,6896781871368011090964169355599892),(66,881451091183166767883663155268),(67,69823915709446375725146274),(68,9335079423179291426973),(69,9335043392732535292066),(70,2150098843603716459575852614696964),(71,4783670477637961436540692719312803947744509972),(73,16644735060),(74,14362288214),(75,139102583947348),(76,1819512527802261548),(78,11275313192),(79,1139537714083020959),(80,6899906536868322492566),(81,1139548159980830929),(82,99135754523020228232028167),(83,16980041887),(84,51081285320315832667643977),(85,9335178523264431939746),(86,1010191111911895880212456988738),(87,8449437547608159789189),(88,93091014604860055328464916),(89,1139528367697461300),(90,4807386692408058821700975837905028),(92,307041169782294347504327082012),(96,102266259734690),(97,136904701681871),(98,139103657509038),(99,102762974726246477106176019),(102,1031444175731146949),(106,117661972979867),(112,6789226077373397647508),(113,84931392511760914035556374),(120,619038331847659695132846284983),(122,125357748199465),(125,9335079421529151479956),(126,819741999438700567),(128,8117288054694178029629),(138,84627500849874128328622087),(149,13134545706772720951337),(153,11363577186163427287069),(155,9150485859658302169097),(156,15790692183261380476960),(159,9150553435095270719608),(165,105015575683230),(166,148569731631237256790002532360),(167,160632553102207862073846506903507935895572),(168,1491011),(174,16926916991623802376101896),(175,9187527980335105744968),(176,16711024664),(179,84628017435286429566754841),(182,1139514621251829917),(195,851279847053607069),(201,9298203974172413624516),(203,136901412061238),(205,105015642783906),(212,32039670540121858879045636),(216,1139536611954147487),(217,30225949719762040749342724),(219,70126220951341722898841734),(224,12544240880419607224340),(235,93695551328666361425813529),(237,11437445230550093045801),(240,107598235323386772274356229),(243,12544348975607361216585),(244,1139514621721690274),(246,93393873249063318258499606),(253,71335183677961894102442152),(260,16980238526),(261,15348159483824466067464),(267,4848070369274782622717381442863238),(270,851279296895164548),(281,92362802372633),(282,9150287705672744869909),(283,136904701305001),(286,37782068178775651660480541),(295,1035923583082487942),(297,76473007717346079250292900),(298,9334903782793958301858),(302,860291444757594268),(305,9335097462319832473769),(308,619039843558363570424115511442),(309,3434472669205577010997255577311417814017540102),(310,6789226075725002719382),(313,1121523316176773159),(314,1139532763663589534),(321,626467786025566774630070681732),(323,64382089111547529435299997),(324,10201571352),(326,136904701313193),(328,76473745596095335159365794),(342,4353814437603907461145),(343,9335178522162974015650),(348,828762948898250902),(349,69519986937905258561773718),(353,1139547059999326328),(354,71937838568131166416920721),(359,75262642858011976906588310),(368,1139548160047816861),(369,105014904504479),(382,119688268305299409180672066),(383,11363464596172608667668),(387,8560320698774204096645),(388,3514653),(400,138546787000361),(401,11437260579666835849238),(435,35062058885136426941521945),(443,32040297805993102333558828),(451,10330428899900589785108),(453,693272718829866438708108140564),(456,309517654471344368206515503124),(472,1135026966690889852),(475,136904567087273),(480,1130504673687732372),(486,70126147164364328548991125),(493,2109586025132282222282367259844616),(500,2109568691251464602314677927723016),(503,623991905946996022877976330372),(506,9335128966624020021405),(507,16980099231),(513,887298196832829572),(514,896305396087570564),(518,9335052421924169580646),(519,107599010100150317097787465),(523,138555176222744),(524,70126220951324128565051463),(526,11275280424),(527,11953940565911115702276),(533,954875284611965060),(543,1044962122311262409),(549,963883583378350214),(564,4848070369274782622717381442863237),(568,136904567095465),(572,923326993851793540),(574,932334193106534532),(576,986377388634980484),(597,108203214755541699263078479),(601,136904499298376),(627,981902380739747986),(631,1531274456545656852),(634,13171227487801616531464),(645,9187550532977523704007),(648,1117009813630009368),(664,12544308439912179998740),(667,1040457421158686884),(703,9335097462319832539309),(710,1121500773102297223),(712,15436906723),(729,101167217795220),(736,8560320698774472663204),(757,125357748330601),(787,810731503327289365),(794,138554371571884),(817,11437981192440921907222),(822,8486502177488013353110),(826,129359564235807841105625138),(830,70126147096801536703266948),(832,950360688727212182),(834,1139548160047677613),(890,136904768413877),(891,1769950938648330244),(892,1787965337157812228),(893,99135643779503741924089881),(895,1823994134176776196),(897,107598678076773038304157764),(898,15385052987366054699085),(901,3547445),(907,3219725),(908,810733705034899477),(922,3514649),(923,3547417),(927,846777897163399315),(947,3481897),(949,3547433),(960,2531609),(965,2548009),(969,3547447),(984,8560329705973257527431),(991,3481929),(992,3514697),(995,14610298737421724516418),(996,137454390329550),(999,277330608654923736974124138512),(1007,3514709),(1009,1076461478293684399),(1021,981901280825409620),(1025,1134987379439861884),(1026,80273342496880),(1028,981902380337037398),(1034,3481957),(1037,3383655),(1052,31133566489239492302766102),(1066,10330424401798990340103),(1069,1040457421293019305),(1103,93091568025198314727579668),(1114,16980222140),(1130,12617964804669589348377),(1138,99135643833552435346219033),(1140,15385147564608570695757),(1207,1116972980930379896),(1235,139103389237426),(1244,93393246221910892936929305),(1253,12618036868861838114889),(1255,855785096552554646),(1257,12618104422856248696854),(1258,3416421),(1260,11363577188362450542617),(1261,3383639),(1262,1121523316177690777),(1263,3383607),(1268,544759509646406076895413289100),(1269,2810137),(1274,16980476124),(1277,1387154318519672857),(1285,12654988898856275050516),(1290,828762947891486870),(1291,828762948696793238),(1292,3416405),(1295,16980476092),(1305,3416373),(1307,84931318742799567664070676),(1311,2924885),(1317,210474592166826171374978236436),(1318,136904768397481),(1320,139102986403949),(1323,12544308434413078077460),(1325,10201538584),(1326,1121498015665127448),(1329,16980492510),(1335,828762948898160788),(1337,9335097462319832735908),(1339,11437512780696078565407),(1342,3514711),(1346,15790975923781733097497),(1348,1026920778988101686),(1350,138000387637410),(1351,89464680084048367610806280),(1354,12544240884268099321929),(1356,8412616117598292582454),(1357,846777897297813668),(1360,8449437548707872874653),(1361,1121496924677243028),(1364,59489240650539215899052608955766726694),(1369,11400340056725499576328),(1370,2353026940507877404993407586697224),(1373,1121499673590669445),(1374,828761849185280148),(1378,1121499673590669476),(1379,1121500773102297238),(1381,6896593738639138200502571868241940),(1382,2793753),(1384,2810165),(1385,2109509262572796317218077564633096),(1388,89464679944436779162320904),(1389,130869356172006858332340249),(1390,2352987320683521464206593913700372),(1393,12580949705037439074324),(1394,100066832883737),(1396,16980492478),(1399,8560320698775009263749),(1400,732891031327367257607480066073),(1402,1126024165952250003),(1404,1044961022799618212),(1408,12214837302),(1409,14362320982),(1413,89464347903039054343880729),(1414,732894658104826098746225115161),(1416,8043618174189278814354),(1421,1121523316177813670),(1422,963857191877664901),(1425,16778772639),(1427,102762421323924269040902169),(1429,896317493198864519),(1431,8781695141208258961583),(1436,8523224525002509770911),(1438,963880278937100359),(1443,8523224525002509566087),(1447,1135011021691650204),(1452,466985),(1458,954848893111279751),(1462,227806659411186194648897060872),(1465,2064505),(1471,9298185943824139460677),(1472,139101979844796),(1476,16980361406),(1493,16040902799),(1497,13872496543862660702264),(1498,574473397570472581674774593668),(1508,107598678076773038438522948),(1513,99135754491495030974652441),(1514,108312969494662),(1515,84627500849882925092773908),(1521,15975132587005468393480),(1528,119860593524848),(1533,7895918079571503816727),(1534,12544348966810663755801),(1539,59156568563266547544185103954687098884),(1541,12618036865013211799574),(1542,1121527164670107874),(1546,12544321962256001310740),(1551,68915560935102388437680260),(1554,1121526065091354820),(1555,1126026915805282482),(1558,136904701681848),(1563,99136086640974748669124625),(1569,10330428898801078157332),(1581,11363577186163293044765),(1582,16980476117),(1583,16980025501),(1585,16979976351),(1586,16980082845),(1590,767558489956258394258014412822),(1591,1139548160517578949),(1596,10330568525233336295432),(1602,138552693104724),(1603,16913465464),(1606,11274756149),(1608,136904768413865),(1609,11437508280944943357974),(1622,2454463750953809414853244248834068),(1625,139104999669917),(1626,15906668685),(1627,881448370657337264749968695332),(1637,84626873593025476285333521),(1639,16980304062),(1653,11437373172956055117849),(1657,84627943571747290721992712),(1661,954875284611965077),(1663,1376313),(1665,136903023714438),(1667,2150190453584401461496005454520324),(1670,16778715295),(1675,15384967400829514850329),(1676,1032472521277227706945060118553),(1679,89464348029144242225225736),(1684,15089828501747556081668),(1698,8120614942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea05fc4111791 0x1fea064c5a70536 0x171206cc8090002 0x251206dc58f0bf2) (w 0x263a06fc9470002 0x16a2072c9930dde 0x7407240f78bf2 0xf616f803c81f3)) (q (w 0x28cc4ed89fb1815 0x39c621872f0e5a 0x19bc0e0410386b6 0x7dc2e4410580aa) (w 0x74498410783e6 0x43e00e89088213 0x7dc0f98013036d 0x4a62b78a62824f))) (q (q (w 0x4b6255843108ad 0x1a8411884370b75 0x7dc0f88af8825f 0x41607781048263) (w 0x43a09acad111a9 0x43e28a88ef0dde 0x43c0a4c6f112dd 0x4e00680170026)) (q (w 0x1662087c1d51995 0x1bbc401415394a2 0x52628a814882c7 0x31b20b2c06f19e5) (w 0x740b1416985be 0x11e423e81491012 0x7020b1c0130902 0x5ae26b838b159a)))) (q (q (q (w 0x321a0b2c35f02c9 0x3cc52b416f803a 0x3ce50c8a3318b6 0x5c65f8800f02c5) (w 0x4d626b813513b1 0x19c030869f0081 0x5760e9815c8083 0x107a039c06f00e5)) (q (w 0x19bc0a94173890e 0x275468b84f3073a 0x3da0a9c6971432 0x12440d940f78b1e) (w 0x13bc063805f00de 0x554016815b0332 0x3a439a83090fbe 0x163c28580da805b))) (q (q (w 0x24f4287810880bf 0x31c28a80b2818f 0x2408640b3927a 0x24e437780b2818f) (w 0x13140e583e881b7 0x43621b845a8213 0x2154090822901c5 0x1be2071c6670ce6)) (q (w 0x31a030c06700c2 0x2ac37340c78022 0x17f413140ab8d6a 0x127421541758b1e) (w 0x1c0c0e04035806a 0x24941bf889082ef 0xe5414a808082f3 0x220c07388a68103))))) (q (q (q (q (w 0x5f622187b082f7 0xd020bfc19b01e1 0x60e1238b2f0582 0x163c1a0839502fd) (w 0x19e413c801705d6 0x5fe06984e509c2 0xbac1ca83330625 0x169c24d8634830b)) (q (w 0x273c1d9830d0b52 0x19e413c858f01e2 0x34e06984e509c2 0x33c069818502fd) (w 0x34c546868281a7 0x9ec00b858f05d6 0x1aec00c40d384f2 0x33c1e68683087e))) (q (q (w 0x126c150831701fe 0x30410c85a90b4e 0x5c175858f048e 0x1b7c34140f181a6) (w 0x32c067817f8682 0x163c07885c705d6 0x169c15083168197 0x1dc06040cf8432)) (q (w 0x5c06980cb019e 0x240200bc2eb0b1e 0xecc06040138026 0x109c06783170c6a) (w 0xc1c2d485a7079a 0x7cc12584050436 0x163c2e385c5165e 0x82065c01705d6)))) (q (q (q (w 0x190c0cd80d503d2 0x163c2bf89a70d6a 0x10aa010c0cb05d6 0x169c10d8bd502fa) (w 0x139c23d86350326 0xbac2c78a8d0d06 0x100a010c021002e 0x16a401c83cd02fa)) (q (w 0xbac2c78219019e 0x8601080d3802e 0x15c20283070895 0x91c32281830b92) (w 0x5c175858f0042 0x100a010c0130196 0x86c065c5a915de 0x171c2e2824b080a))) (q (q (w 0x8400980170b1e 0x3c60b1880481ab 0x16a2065c0cb0436 0x1a0c10c80cf09f2) (w 0x15c1a086df0336 0x163c065824b0b92 0x84009801705d6 0x5c065402181aa)) (q (w 0x1ec2065c0130b1e 0xecc31a40cf888e 0x2f5421383170b4e 0xe62c784030072) (w 0x16a410d81491009 0x91c06980c10072 0x5c17585c9020e 0x163c01080cf0196)))))) (q (q (q (q (q (w 0x1a0c36786348073 0x109c18b800f09c6 0x86c2d485a7079a 0x5c17580d3080a) (w 0x11042c780cf0196 0x5e0108039088a 0x340f881311769 0x32c01c8441002e)) (q (w 0x362c78021019e 0x1b6200bc16f133d 0x59c4bf40218abe 0x267201cc99d1242) (w 0x267a065c917151e 0x190c15740cf812a 0x35620680aa81a7 0x16bc378807b0ade))) (q (q (w 0x1ad406941078026 0x1ec09482c3199e 0x7400980cf020e 0x321a069c00d0bf2) (w 0x17e4069810796e6 0x2af4136400d801a 0x444140d385d6 0x448b41319102)) (q (w 0x8741294149922a 0x1b8405586d50932 0x820b1c62b0d6a 0x111c273807f043a) (w 0x66c0ba81630b9a 0x342c789a70682 0x8631586b50496 0x8742d58499055d)))) (q (q (q (w 0xf740cd81750daa 0x18ac35a800d0b1e 0x169c2de8ae880ff 0x21a0b1c62b0b1e) (w 0x58c50f821d0532 0x18ac006858f00fe 0x87463785aa80ff 0xbc403f885b143e)) (q (w 0x1ad4006858f0042 0x149a010c0150c56 0x172458d85fb18ba 0x8402b813b0286) (w 0x54125858f0c56 0x92c58d81068043 0x1fe07880130042 0x1dc10880a10181))) (q (q (w 0x128a043c5fd0a6e 0xfc04d81a10b0a 0x13ec0c0862f018e 0x1a0450a82f10336) (w 0x21c1c18b2b067e 0x163c29380cd0aaa 0x111c2218057001a 0x8f201fc24b002a)) (q (w 0x2714457899d09ae 0x1b44314087931e 0x135c3df891712ee 0x1c641828a4b0f0a) (w 0x940438c850d2e 0x2dc4f4840b03f2 0x16942d380c903f6 0x1b9c31785810afa))))) (q (q (q (q (w 0xbc41978b230182 0x1dc0bf82dd0cf6 0x139c0888c2d19fe 0x146c11b85f9181a) (w 0x92c006858f007e 0x111c0098021002a 0x14c02b804f0886 0x41a012c0f100fe)) (q (w 0x94009802113ba 0x44cf402181e2 0x17e402f40259322 0x13e2ae80aa807f) (w 0x9a029cae309e5 0xd6c0ae402786a6 0x17e34980be80af 0x32da036c35f0209))) (q (q (w 0xd94087407f8d26 0x26e1a980e2810f 0x5aa01ec3490079 0x16cc06940a186a6) (w 0x14e34b8052816f 0x102035c06b0211 0x3bc0a9404180de 0x2244077893c817f)) (q (w 0x1a9400081068183 0x326009819a818f 0x2aa066c277169d 0x44c340d38ade) (w 0x1a4418140e3932a 0x116a082c2df0692 0x432084c45d02e6 0x4b43e381a900c2)))) (q (q (q (w 0x18633384d909b6 0x43626b8a0b1815 0x254a087c4d70381 0x148c44881251922) (w 0x7a088c9a1124a 0x264a096c925137e 0x173c096813b8a36 0x2dfa088c9a10222)) (q (w 0x1a5c07784f308e2 0x176c3f280031432 0x260c26b89bf1816 0xc14689b48007) (w 0x148c28f8891124a 0xe4d081111326 0xd24086845502ad 0x12449e80c10d2e))) (q (q (w 0x1cdc44885d5135a 0x264c26b8c0b0fda 0xc4e240499306 0xdda001c5150a36) (w 0xf141e48675074a 0x1e1c675866313b2 0x12404785e70f22 0x234c2b9851f1306)) (q (w 0x30434b801f055a 0x25c44df84e909ae 0x24f416f837f0686 0x1a8c0bc812506f6) (w 0xdd44a985151342 0x271409d89250006 0xf2c03780688007 0x2d642b988d3082e))))))) (q (q (q (q (q (q (w 0x26b2024c5650006 0x22cc61280e90142 0x156c24c849f1326 0xc01389b50aaa) (w 0x7545bf83e880d3 0x21ac61289930bea 0x125c24a851b138a 0x2d642c384c3099e)) (q (w 0x1bc0928049089a 0x1a40018027136a 0x2a541b380b880d3 0x26fc4d68b7f0d26) (w 0x2e626b844d12e2 0x2c6c4e2822315b1 0x2354216842f0172 0x49435184d713a6))) (q (q (w 0x286401389b500de 0x1d9c39689db0e5e 0x564242813b0e66 0x1bc0928069038a) (w 0x1a60018b591122 0x7542c384cf10d5 0x148c03440c1838a 0xf6c004841880d3)) (q (w 0x4360c9840b0856 0x7f43b189d500fd 0x19c4172808d1a3e 0x1fe2f783270646) (w 0x274c21787050171 0x49403783db11ca 0x17bc2c984d70d46 0x1efc3c68a190822)))) (q (q (q (w 0x105c3c88a7d0f1e 0x190c546408d8006 0x1b9c37482810173 0x10d437f83c30132) (w 0x3b406e89b500fe 0x9c03780a107b6 0x2342918891024a 0x25c44df85ef0822)) (q (w 0x1a8c0018b591212 0x432024c4d70092 0x17e44e280690bea 0x9c03789b50b1e) (w 0x113418d800304a2 0x1244d684d709d2 0x19c45254049882e 0x14544d0406980aa))) (q (q (w 0x2c343c5832280ff 0x260c024807e811b 0x12628d89930a3e 0x51441c8b391369) (w 0x240c380b70226 0xc4c45981f90016 0x35c0748aa3183e 0xdc44d088911212)) (q (w 0x1fe4d680b305d6 0xcf411183211615 0x1cdc3b581570226 0x17bc03f810f0fc2) (w 0x1bc5ac8251135a 0x148c44880031306 0x146c4c985151342 0x254c05982eb06e2))))) (q (q (q (q (w 0x2a845b2407f8092 0x234c12780e1000e 0x47c4e782b9067a 0xbac44889090226) (w 0xb144694099801a 0xb4c1118c7910d6 0x97c12d87e3058e 0xc4c45981f9030e)) (q (w 0x55c06b80e91546 0x302c4ed872d0ec2 0x344da85e30132 0x2cc1b882eb00fe) (w 0x254c5ac82511212 0xc4c1806f0092 0x268426b85231122 0x1fe28d89930a2a))) (q (q (w 0x135c60589eb02c9 0x14c425480508133 0x1efc27989cb17a6 0x1cb43998a1913b6) (w 0x10cc2f184d70e5e 0x343433d8a168167 0x343433d82ba816f 0x2cc0ad81d31166)) (q (w 0x464091811f11a6 0x26fc4da80990226 0x1244a98b5904a2 0x14544d0800300de) (w 0x1a5c291889101de 0x302059c51b1326 0x343435d83b10ab6 0x22440e688d30ae6)))) (q (q (q (w 0x12602489530a46 0x1cbc0fc8a191595 0x22ca060c15b15a6 0xb5406081d30092) (w 0x2d6406189c50bea 0x148c448800300de 0x1a5c059858f0bf2 0x148c448807f01de)) (q (w 0x264c28a89a109ae 0x1a2024c9830a36 0x1244d68b7f0402 0x264c26b807f01de) (w 0x2d6428a851b1342 0x260c29188910006 0x1f843388ada8007 0x3bc100806d00aa))) (q (q (w 0xe28f80028093 0x15600180c7138d 0x142034c003020d 0x13bc27884d909b6) (w 0x1b60e98b6c80a3 0x164c58180891341 0x94467f80491262 0x275430f817680ff)) (q (w 0x1cbc2a086d31432 0x74c0ad8b6d0d6a 0x1a4c2f7807f114e 0x94467f806f0822) (w 0x129c0f081a88113 0x239437d866f0136 0x28644ea87bf0382 0x2db439787330a92)))))) (q (q (q (q (q (w 0x10442f781d302b6 0x317c453409b80de 0x2241b889470136 0x12449889991342) (w 0x51c293825119fe 0x1f3a044c44d09d2 0x79c253809b8a8e 0x21c47286fb09de)) (q (w 0x205c39b87c10fbe 0x212059c4111032 0x17bc27781c10cde 0x1bbc05984110d26) (w 0x26a042c95d1332 0xfcc1c8409b8a86 0x306208840f0916 0x1c5c37b80910055))) (q (q (w 0x26c06084c70fa2 0x1fc1b88947022e 0x74c02384a7114e 0x21c68f88e50df6) (w 0x1dac3df815b02ae 0x17bc3f087dd0e6e 0x24c4293806f0822 0x33fc37780b30092)) (q (w 0x11340a3808904a2 0x2144ae899909d2 0x3ec453402b8112 0x268401580d701d2) (w 0x12449882511606 0x122015c59306ca 0x452023c2510466 0x1f449d40498242)))) (q (q (q (w 0x3a4446407d81b6 0x15c4404407f915e 0x15442ac8808810b 0x2162b68084810f) (w 0x1b9a015c02b1309 0xf0403e40898d76 0x268402a89928123 0x3063a88c068167)) (q (w 0x136026804b067d 0x36e28d851501bd 0x10ac2d3821b0075 0x112c23b81930c6a) (w 0x171c2e282770492 0x254a01dc58f00b2 0x340a02cc0db1602 0x11ec01040db897a))) (q (q (w 0x36c008800907de 0x17e42c78c0d0186 0x222010c51f0a36 0x3c1f740898ada) (w 0xea426b8052801f 0x1bbc03e898f0c4e 0x169c205805383f2 0x1b9c546862f0b4a)) (q (w 0x146c03e8c8d0026 0x126c02985a681b7 0x139c005867d0816 0x3c06d86dd0d06) (w 0x172419883330112 0x146c28f86ab0042 0x163c0618c0d00ee 0x323400185150bf2))))) (q (q (q (q (w 0x3e02c800d00fa 0x1ef4065827308b5 0x17d40378d170ec6 0x2c0a010c99d122e) (w 0x27740018515001e 0x1ae4588400f80b2 0x2c0d181a50d6e 0x33ec215855d1966)) (q (w 0xe741d38b81114e 0x261420580350042 0x40417f400b92ee 0x7144538a330aba) (w 0x97c56980570ec6 0xa0c0fc8033006e 0x1bc2fa800b01ee 0x147c4c2897701de))) (q (q (w 0x245c44182d50a36 0x148c646801d133a 0x17e42c78515001e 0x8dc02c800d00fa) (w 0x2a44a3400b80b2 0x146c28a8197128a 0x253c0058949129a 0x157436d400f846e)) (q (w 0x437780548043 0x229400088a68067 0x26140238976806b 0xde0a489950262) (w 0xa4403e801d0a2a 0x148c00780130016 0x1bbc001851f00b2 0x11c0b040538a36)))) (q (q (q (w 0x24844d4807d12fe 0x15e28d898f0a3e 0x1b62a580e900d9 0x1cfc0788141168d) (w 0x4c59c81871576 0x2b203bc2eb06e2 0x13cc05286fb00ea 0x286447487bf03ce)) (q (w 0x233c01c872f0e66 0xc03688af00ee 0x14544ce800109ae 0x3d44db896919fe) (w 0x1bc4d484110d26 0x15c28f897f1242 0x14c0b0851b131e 0x2e02c800f0016))) (q (q (w 0x2682007cab30161 0x1bbc00140398dde 0x15e37a807c80a7 0x261a02cc0f91309) (w 0x1b2a03bc68f0d1a 0x103c312866b07e6 0x1d404d87d5098e 0x1bec47280a5085e)) (q (w 0x1f7c3df881510b2 0x7542f786930fba 0x260c00e897680eb 0x26e1bd828c8113) (w 0x23e077808f1509 0x4c2052c2891121 0x148c052851b0a2a 0x2a62e080f6814b)))))))) (q (q (q (q (q (q (q (w 0x5c2056c12517f5 0x1d45f14015802a 0x1be417e8a950fc2 0x3741ed842f086a) (w 0x26a4050841101da 0xae015899480eb 0xfba00ac0190029 0x662c7803b08d2)) (q (w 0x3d449085e71231 0x17e42c780a88077 0xc2c05c8c268143 0x11ec27380a10432) (w 0x85c00881270032 0xc6c2fc858f06f6 0xc3436d40198016 0x286539862b0ab2))) (q (q (w 0x1b5c32286b701b1 0x1b34134408b8116 0xc2c186808b0aa2 0x28421580f7184a) (w 0x4400480190afe 0x163c005831b042e 0x461bd85f9024e 0x298a00cc51500b1)) (q (w 0xfa045c6410aee 0xac008cc2d0022 0x147c28a8977122e 0xfe03e809b014a) (w 0xc6c0a8803b00e9 0x1bc4db84d7024a 0xc6c57286ef12fe 0x294005851f0022)))) (q (q (q (w 0x4001809d09fa 0x1f404d8019007e 0x14e400a40118a36 0xee35a88b50dae) (w 0x1454360851f0111 0x2fc2f3899c807f 0x3bc20884ef0a82 0x265401f851b130a)) (q (w 0x28640528011003a 0x231c0568386807f 0xfc043872f013e 0x146c4c280ef00f6) (w 0x74477800b0692 0x21201fc0a50022 0x23bc4fa80ab0c56 0xfe01f801d00eb))) (q (q (w 0x7401f807b010d 0x154c2b18014807f 0xfe28a803e80f7 0x2682007c06f001d) (w 0x22628a803f1606 0xd240aa87810209 0x27e01f80528137 0x263a01fc03f138a)) (q (w 0x5444db851b011e 0x49435183490636 0x27c00580a50112 0x25fc008803f0d22) (w 0x26a005c51f013e 0x4941d4803d07da 0x402a869701de 0x25dc2e8801e8023))))) (q (q (q (q (w 0x25f41db851512f2 0x146c4ba800b12f6 0x444bb401f92fe 0x250c28d89750a2a) (w 0x1f4291887f003e 0x25d2008c51f149a 0x145428d897702be 0x1f2008c0110c12)) (q (w 0x1a4444f401f86f6 0x7404e8924807b 0x248a01fc515122e 0x1f201fc03f083a) (w 0x2aec03e4089958e 0x26e107807c811f 0x1f204ec31500f9 0xc5c03e409f86e2))) (q (q (w 0x2a607f807c8143 0x1f2058c10b00f9 0xdb403e40b98426 0x30e175807c817f) (w 0x1f2065c2f5077d 0xeec03e40d9842a 0x37654d807c81b7 0x1f206fcac500f9)) (q (w 0x61c03e40e181c2 0x3de0f4807c81db 0x1f207cc25500f9 0xa1c03e40fb8572) (w 0x4062c6807c81ff 0x1f2082caa100f9 0x29bc03e40af815e 0x43613a807c8217)))) (q (q (q (w 0x1f2088c73f00f9 0x6c403e4005800a 0x46617a825c822b 0x2d202dc05b00f9) (w 0x3403e40b585ea 0x26440058988801b 0x17c51f8b2680fb 0x1b5436b861f0a82)) (q (w 0x15c4022803a824f 0x265c16a806303ae 0x1161e5800b133a 0x18e03e8001132d) (w 0x271c28c85130049 0x1b04083407d8a3e 0x1f603e851f025b 0x260209dc4d717f9))) (q (q (w 0x402a414397ae 0x5163ef84ee80ab 0x20a0a4ca3702a9 0x20e34b8a331432) (w 0xea445380211341 0x231a010c39d074e 0x76c53b83c307ee 0xb7c62d877f13be)) (q (w 0x2c4cb822b0d42 0x556291899e82a7 0x5520abc1331309 0x740aa4159812a) (w 0x57e00e809482bb 0x2b607e80ad128d 0x9aa07ec01d133d 0x27c02d4163844e)))))) (q (q (q (q (q (w 0x28606b80a082cb 0x4a466783f50db5 0x1b2427740d78aba 0x144252801482d7) (w 0x5c62a085590aa2 0x1ad463281270069 0x744c280358baa 0x2c352851b00c6)) (q (w 0x5cc291813082e7 0x33a0b9c51b01c6 0x27d20b9c173003a 0x17c30f8b270a82) (w 0x5d600589970baa 0x45c03380430181 0x1cdc621804902b6 0xc6c0a881750fc2))) (q (q (w 0x162c2ea81d3069e 0x1a4c208800b132e 0x1524030404381d2 0x56c59381c100ce) (w 0x1cdc40d87c10fbe 0x175440c8811102e 0x10c07484110b16 0x2c28d8997130a)) (q (w 0x2664128831b02a2 0x220c06781d3069e 0x36c00e8995114e 0x10e00e815902e6) (w 0x12600e851b133d 0x27642a089b9114d 0x318c1ce80ab02da 0xab446380350ae6)))) (q (q (q (w 0x1a840aa89851106 0x4c012800b00c6 0x10c02480e3003a 0x18a01ac01d012a) (w 0x4c4015800b004e 0xd401f8049004a 0x10e0af802b82ba 0x17a002c005007d)) (q (w 0x296c44740498baa 0x2514063894680bf 0x18e477816480c3 0x19e330867315b9) (w 0x19607580650299 0xda060c51f12ed 0x18c35281550a3e 0xf0c09c40378a36))) (q (q (w 0x82434b83a7005a 0x15740438985114e 0x164c03a85410aae 0xd944ce82d5006e) (w 0xfc35281551106 0x29c463402d80c6 0x554441802d039a 0x734022402d8d4a)) (q (w 0x15cc4ca88c7015a 0xd9447780ab00ea 0xfc35281551106 0x30201bc02d128e) (w 0x267416a80ad011a 0x265c11582090786 0x251c01b80870016 0x5544418365005a))))) (q (q (q (q (w 0x25da022c03f0d4a 0x11408a802b00fa 0x15744c288a702a6 0xd9447780370aae) (w 0xfc35281551106 0x42016c02d128e 0x2d2008c02d089a 0x2c7406880f1009a)) (q (w 0x27d416783750fc6 0x32c1e5807b128e 0xaf401d83f7118e 0x2e2413b827b056e) (w 0xf0c06282090dca 0x1a940aa800b11de 0x1aa01bc6b5005a 0xb3c43184110226))) (q (q (w 0x146c4a380bb130a 0x28c65a802b0b02 0x220c4778471132a 0x176c01686a502aa) (w 0x26744cb801112ee 0x2eac13b8b89118e 0x31435a86e5056e 0xaa022c9f50016)) (q (w 0xdd44a3804d80ea 0xec065807b008a 0x8245c4827704f6 0x25dc016800b018a) (w 0x554441835b0022 0x1ec02640458d4a 0x444bb803b0232 0x251c022814b0d4a)))) (q (q (q (w 0x55c453403b8ae2 0xec055855d0aae 0x1a840b4878d1466 0x265c4778947015a) (w 0x220c1ad80370016 0x218a01bc6a502aa 0xa543de8c370052 0xe9c0938d190822)) (q (w 0x146c2c188a7130a 0x444bb85db0aba 0x220c1ad899d132e 0x26540cd86a502aa) (w 0xf74157802d076e 0x2eac02288ef006e 0x1f2423b86e30972 0xabc2be86b50016))) (q (q (w 0x23bc022803707ba 0x5143c340298d6a 0x842d689d90816 0x18b4108817b130a) (w 0xac2ae85570c0a 0xb435281551106 0x251c171801112ee 0xf84157854107be)) (q (w 0x1ad401483f711de 0x251c23880348043 0x84477801f00b6 0x460088977005a) (w 0x223a010c0d9007d 0x372014c8b103a6 0x32407c8a1f053a 0x36c632402b999e))))))) (q (q (q (q (q (q (w 0xd600e8010805b 0x15201bc56f0109 0xd14099403b8276 0x1361af8af0808b) (w 0x3a02dc69701e5 0xdac039400f86be 0x175426b801a80c7 0x6e20880550d1e)) (q (w 0xfa035c2db007d 0x181401f40738136 0x1ee304803e80eb 0xfa03ec375007d) (w 0x2fc01f40858172 0x23611d803e810f 0xfa04dc241007d 0x98401f401f803e))) (q (q (w 0x28e128824e807f 0x49a053c2510c15 0x5ac68c40ad8baa 0x286407784110092) (w 0x10410540b593aa 0x49400d40b98fae 0x324c60a83268037 0x2fe01a80028177)) (q (w 0x30606680a30671 0x42a03ac0750d55 0x66c08040c58042 0x32e042807301e2) (w 0xd441ae802b129d 0x282015c0130686 0x3dc08a8051021a 0x1504022812f0042)))) (q (q (q (w 0x5c2050c0130156 0x296c03f8cad0236 0x2846a285170392 0x20fc3858a191036) (w 0xc45d988491082 0x18dc34489b712fe 0x22bc0158ccf0582 0x4a400a84a5009e)) (q (w 0x156401189b10d32 0x15bc00980ab0aa2 0x144c378801d012a 0x287a018c01d012a) (w 0x35c457805b01ee 0x21044ea80490c3e 0xb0400986991766 0x1bc40158ccf0252))) (q (q (w 0x126208801d012a 0x1244d8808b01a9 0x15bc009897f0bd6 0xc44d4801d012a) (w 0x1bc44c785130de2 0x2aa2018c01d012a 0x206c42487930456 0x1fc0314049907e)) (q (w 0x351428b81c914b6 0x22bc3448bb30092 0x1262f086990de2 0x26c4024851312fd) (w 0x2ac2ac85510046 0xf0c2b78013009e 0xac0948637199e 0xc400e80950de2))))) (q (q (q (q (w 0x52011c6f1131e 0x5605585590aa2 0xae2b780130116 0x7404a850d0045) (w 0xb8401b402396e6 0xfa018c6b5009e 0x5201bc3370102 0x1f403a40158ade)) (q (w 0x12600980d2807f 0x2aa027c6ef1361 0x15bc083805b8026 0x13d2031c5150a82) (w 0x2061af812b00de 0x1cb450c89df0175 0x4c076408b8e5e 0x28600980f6812b))) (q (q (w 0x1a055c01301fd 0x4c08a40078026 0x33600981648177 0x32a018c0130061) (w 0x4c01b40cb8026 0x4e0098014806f 0x1e1c09087df00a1 0x129434b80450292)) (q (w 0xb7c28680131322 0xa41ad89bb00c6 0x22c41d3888f01ce 0x160c03580bc802b) (w 0x16c26080c90972 0x15bc5318ccf0026 0x1cbc0ad805d026e 0x254428689910106)))) (q (q (q (w 0x26041ad8063002a 0xe9c44780e70052 0x2642009c1071162 0x13f401840158a1a) (w 0x4c2ae80488063 0x20c3974013820e 0xe9c28689910286 0x18c458802901ce)) (q (w 0xc4447801306b6 0x26ac02380148063 0x4c4c0888f0062 0x145428b8513020e) (w 0x341c3b3804c8027 0x3c20a82850e66 0x2040a68ad302b6 0x3e037835f0402))) (q (q (w 0x16e200ac013002d 0x19c440e870b02c6 0xec11e80830fc2 0x3bc34b83af0a96) (w 0x40a00bc05509ae 0xe2018c94f024a 0x7fc03240398022 0x4c05f403b86be)) (q (w 0x11e3778045802a 0x26c44ce803112fd 0x540058013008e 0x44c03e80b68063) (w 0x26c4081811f119e 0x1efc08440498016 0x56c69487330f5e 0x3c037803b002e)))))) (q (q (q (q (q (w 0x40c091804900f2 0x26744bf8b3d0d3e 0x11c4d88969136e 0x39c0e9835b0062) (w 0xe9c00a800b0026 0x22342918014801f 0x7b2007c00f008e 0xb7c115803d024a)) (q (w 0x5428f800e802f 0x3c02388ae801f 0x4600889a0801f 0x19b2018c51b0029) (w 0x43a01dc57307be 0x104405a85d50172 0x1f403a89a90b16 0x2cf44bf8135129e))) (q (q (w 0x3bc4b4800b1362 0xc44c7835b0752 0x11c0228013133a 0xf600a851f002a) (w 0x47c46781d90075 0x147c4bf80990226 0xd6c01e8017129e 0x11400780ef0752)) (q (w 0x26c434f8031131e 0x11c4ce80150016 0x5402381610026 0x23419c400f8046) (w 0x271c28680fc8027 0x5e00180158046 0xc6007801f00e9 0x143400a8035002d)))) (q (q (q (w 0x5e0ac8882802b 0xee28d812d0029 0x285c09e810101e1 0x3c04f80c307be) (w 0x11601189c2807b 0x42023c03b131d 0x3c04e404980aa 0x14600780a8809b)) (q (w 0x30a02ac00f0161 0x3c06e405d801e 0x19600780de80c7 0x382035c00f0111) (w 0x3c52e4075801e 0x1f6007809480f3 0x15a040c00f011d 0x3c0504057801e))) (q (q (w 0x22600780fa8107 0x2aa047c00f0121 0x3c0824091801e 0x26600780ae812b) (w 0x2ea04ec00f0221 0x3c06640a1801e 0x36007800c8153 0x7a04fc00f013d)) (q (w 0x3c010401f801e 0x21600780848043 0x1ca043c00f010d 0x3c0024073801e) (w 0x2ae00780c4800b 0xb2057c00f0195 0x148c4e1400f801e 0x270a016c023111a))))) (q (q (q (q (w 0x25fa058c0230a2a 0x26c4018851f004e 0x267406389c30016 0xec016898f0162) (w 0xc60118950805b 0x271a016c02d129d 0x12401240038006 0xd5c4cf40258166)) (q (w 0x8c0b740b1802e 0x2d628b888e8167 0xb205bc023133e 0x8c00780030dde) (w 0x19c0458c428173 0xf0c4688541023a 0x41c5c480a100b6 0x24c11a88b10052))) (q (q (w 0x2dc05c81470076 0x2cc011899f0ade 0xd4405a80b08053 0x2cc014834f0052) (w 0x12202dc5150053 0xd402940678dde 0xb4014805b006b 0xa428a80308053)) (q (w 0x254401a802c8063 0xa401d803100c2 0x8c01f89c28053 0x8c012402d8052) (w 0x4fc0178036804b 0x20c04680890672 0x8402e8023138e 0xa404380ab000a)))) (q (q (q (w 0xa401f802d0dde 0x8601d8092800b 0x321401d8005012d 0x92017c02d0076) (w 0x1601780050076 0x1600286ef0059 0xf7406480830d09 0x8c4e386b5199e)) (q (w 0xb602286ef0052 0x1c051809516c9 0x145401640078112 0x8406389c2805b) (w 0xbe0b0802d002e 0xd401680b3002d 0x9200bc02d005e 0xec02280930dde))) (q (q (w 0x27ac0b3402f805a 0x147c59e897f0a0e 0x47c00283650d3e 0xb44ce84d7002e) (w 0x344d8802f008e 0x2a464240178052 0xec00b802f0052 0xc403380168063)) (q (w 0x1d200bc02d005e 0xec035833d000e 0x27c002800d00ba 0xb44ce40078052) (w 0x20404c80c08063 0x233c01e83df0012 0x11404f80470002 0xa4006805d0062))))))))) (q (q (q (q (q (w 0xe2000c017000a 0x260178001005a 0x26405483df0181 0x50409e80f10102) (w 0xec29188c5000e 0x5c002800d00ba 0xcc014802f013e 0x3c2000c0010012)) (q (w 0x132002c05100aa 0x26aa003c055010a 0x1442004c0010046 0x36034801d0046) (w 0x24c02f85170049 0x14344cf400d801a 0x144c4cf40178046 0x20c05640258046))) (q (q (w 0x4a400782c11162 0x24c0128981199e 0x34004899f002e 0x7401189c70d6a) (w 0x260968023138e 0x36078808f15e9 0x21c02e83dd0025 0x16002800c801f)) (q (w 0x324039803700c5 0x26c19e83390096 0x1740038091000a 0x271a002c00f010e) (w 0x267c00489b30056 0x8c4e186ef0046 0x294003c02302de 0x1c28a80488013)))) (q (q (q (w 0x10a009c6ef001b 0x1aac03d89750a2a 0x7c00a89451326 0x39200ac001000e) (w 0x5600a86c10076 0x44d4400d801a 0x7c03d86aa802f 0x1c00ec6ef12fe)) (q (w 0x6c4ce4023801a 0x5c00589b10a2a 0x3401186ef129e 0x360038009002a) (w 0x1f4032809d015d 0x340078007003e 0x16440028018801f 0x400680070016))) (q (q (w 0x2a400e8002800b 0x5600386a5001a 0x1a7c0a7804100d9 0x2c9c4ce8b3d0fae) (w 0x1754446807f0a96 0x22bc20885150b16 0x5c4d889690a46 0x1a3c007831b0016)) (q (w 0x1a9400680a90006 0x542268005000e 0x3405480030dde 0x42001c0070d4a) (w 0x8402386ef0a2a 0x13f428d8058800b 0x1a002c021000a 0x2c0c024400d8a2a))))) (q (q (q (w 0x3e0028007001a 0x148c44280270965 0x3c003800b1346 0x12008c0030002) (w 0x147c59e40138026 0x175c00480710026 0x440078007001a 0x124005804f0006)) (q (w 0x260028007001a 0x2522008c51f000d 0x4e000800700ae 0x2a24219806f1569) (w 0x15c03c89431532 0x3d4009858b0d56 0x1dc0058011014e 0x3c003800d0092))) (q (w 0x1400080030012 0x147c05340058076 0x144a5809f0d56 0xc003800b0012) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h64 h108 h112 h120 h122 h123 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,(R u37 (R u1 Z1678 1) 37),Z2682⟩,⟨⟨Z183,Z3929,Z183,Z183⟩,Z1076,(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨Z496,(R Z4010 u120 120),Z496,Z496⟩,Z1310,(R Z2191 u44 44),Z3327⟩,⟨⟨(R Z670 u69 69),Z4111,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1441 u96 96),(R u112 (R u108 Z2468 108) 112),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,Z1750,Z2764⟩,⟨⟨(R Z326 u5 5),Z3948,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u57 Z3014 57)⟩,⟨⟨Z520,(R Z4030 u120 120),Z520,Z520⟩,Z1358,(R u112 (R u108 Z2267 108) 112),Z3403⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,(R u32 Z1503 32),Z2580,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,Z1799,(R u127 Z2849 127)⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u101 Z2000 101),Z3158⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,(R Z1393 u123 123),Z2329,Z3458⟩,⟨⟨Z775,Z4159,Z775,Z775⟩,(R Z1550 u96 96),Z2630,Z3658⟩⟩,⟨⟨⟨Z150,Z3901,Z150,Z150⟩,Z1036,Z1867,(R u57 Z2918 57)⟩,⟨⟨Z466,Z3990,Z466,Z466⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R u127 Z3257 127)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,Z1409,Z2374,Z3508⟩,⟨(R u112 Z816 112),(R u127 Z1599 127),Z2656,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,(R u101 (R u65 Z1704 65) 101),Z2693⟩,⟨⟨Z191,Z3934,Z191,Z191⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R u57 Z2949 57)⟩,⟨⟨Z504,Z4014,Z504,Z504⟩,Z1314,(R Z2195 u44 44),Z3338⟩,⟨⟨Z681,Z4117,Z681,Z681⟩,(R u21 Z1456 21),Z2488,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1758,Z2778⟩,⟨⟨Z343,Z3953,Z343,Z343⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R Z3076 u44 44)⟩,⟨⟨Z528,Z4036,Z528,Z528⟩,Z1365,Z2276,Z3424⟩,⟨⟨Z731,(R Z4144 u120 120),Z731,Z731⟩,(R u32 Z1513 32),(R Z2591 u122 122),Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,Z981,Z1812,(R Z2855 u120 120)⟩,⟨⟨Z429,Z3973,Z429,Z429⟩,(R u32 Z1187 32),(R u112 Z2042 112),Z3178⟩,⟨⟨Z566,Z4057,Z566,Z566⟩,Z1397,Z2347,Z3467⟩,⟨(R u32 Z780 32),(R u32 Z1558 32),(R Z2644 u123 123),Z3666⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,Z1041,(R u37 Z1876 37),(R u57 Z2922 57)⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,Z1256,Z2117,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z612,(R Z4095 u120 120),Z612,Z612⟩,(R u32 Z1413 32),Z2400,Z3514⟩,⟨(R u21 (R u1 Z836 1) 21),(R u64 (R u32 Z1613 32) 64),Z2660,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1726,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z271 u5 5),Z3938,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1102,(R u37 Z1912 37),(R u57 Z2953 57)⟩,⟨⟨Z509,Z4021,Z509,Z509⟩,(R Z1336 u122 122),(R u108 Z2253 108),Z3352⟩,⟨⟨Z690,Z4121,Z690,Z690⟩,(R u21 Z1467 21),Z2537,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,Z1771,Z2799⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,Z1154,(R u37 Z1971 37),(R u57 Z3124 57)⟩,⟨⟨Z533,Z4040,Z533,Z533⟩,Z1369,(R u37 Z2287 37),Z3434⟩,⟨⟨Z741,(R Z4150 u120 120),Z741,Z741⟩,Z1532,Z2604,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3871,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,Z1822,(R u64 Z2868 64)⟩,⟨⟨(R u65 Z446 65),Z3978,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1197 32),(R u112 Z2055 112),Z3204⟩,⟨⟨Z576,Z4062,Z576,Z576⟩,(R u32 Z1401 32),(R u112 Z2358 112),Z3495⟩,⟨Z788,Z1570,Z2648,Z3690⟩⟩,⟨⟨⟨Z162,Z3920,Z162,Z162⟩,(R u21 Z1050 21),(R u37 Z1882 37),(R u57 Z2927 57)⟩,⟨⟨Z477,Z4001,Z477,Z477⟩,(R u121 Z1274 121),(R Z2140 u44 44),(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,Z1424,(R u127 (R u112 Z2416 112) 127),Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),(R u64 (R u32 Z1621 32) 64),Z2664,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1732,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z3943,Z291,Z291⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u57 Z3001 57)⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,(R Z1340 u122 122),(R u112 (R u108 Z2260 108) 112),Z3375⟩,⟨⟨Z697,Z4127,Z697,Z697⟩,(R u85 Z1487 85),Z2562,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,Z962,Z1782,Z2813⟩,⟨⟨Z401,Z3963,Z401,Z401⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z544,(R Z4046 u120 120),Z544,Z544⟩,(R Z1389 u123 123),(R u101 Z2304 101),Z3445⟩,⟨⟨Z749,(R Z4155 u120 120),Z749,Z749⟩,Z1544,Z2618,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1011,(R Z1840 u44 44),Z2882⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,Z1214,(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨⟨(R Z590 u44 44),Z4081,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u32 Z1405 32),(R u112 Z2369 112),Z3501⟩,⟨(R u112 Z807 112),(R u127 Z1595 127),Z2652,Z3708⟩⟩,⟨⟨⟨Z175,Z3924,Z175,Z175⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,Z1296,Z2152,Z3321⟩,⟨⟨Z647,Z4106,Z647,Z647⟩,Z1434,(R u127 Z2427 127),Z3543⟩,⟨Z883,(R u32 Z1627 32),Z2675,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,(R u101 (R u65 Z1692 65) 101),Z2687⟩,⟨⟨Z184,Z3930,Z184,Z184⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z497,Z4011,Z497,Z497⟩,Z1311,(R Z2192 u44 44),Z3328⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,(R Z1446 u96 96),(R u112 (R u108 Z2474 108) 112),Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,Z936,Z1754,Z2766⟩,⟨⟨Z331,Z3949,Z331,Z331⟩,(R u85 Z1112 85),Z1957,(R u57 Z3015 57)⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,Z1362,(R u112 (R u108 Z2268 108) 112),Z3408⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,Z1506,Z2586,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,Z971,Z1801,(R u127 Z2850 127)⟩,⟨⟨(R u1 Z414 1),Z3969,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1171 85),Z2011,Z3166⟩,⟨⟨Z558,Z4053,Z558,Z558⟩,Z1394,Z2335,Z3460⟩,⟨⟨Z776,(R Z4162 u120 120),Z776,Z776⟩,Z1553,Z2639,Z3661⟩⟩,⟨⟨⟨Z151,Z3908,Z151,Z151⟩,Z1037,(R u37 Z1873 37),(R u57 Z2919 57)⟩,⟨⟨Z469,Z3992,Z469,Z469⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨(R u108 Z600 108),Z4088,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1410,Z2375,Z3509⟩,⟨(R u112 Z818 112),(R Z1600 u96 96),Z2657,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1712,(R Z2696 u120 120)⟩,⟨⟨Z261,Z3935,Z261,Z261⟩,(R u21 Z1082 21),(R u37 Z1908 37),(R u57 Z2950 57)⟩,⟨⟨Z505,Z4017,Z505,Z505⟩,Z1316,(R u108 Z2201 108),Z3339⟩,⟨⟨Z684,Z4118,Z684,Z684⟩,(R u21 Z1461 21),(R u57 Z2490 57),Z3572⟩⟩,⟨⟨⟨Z61,Z3821,Z61,Z61⟩,Z945,Z1760,Z2796⟩,⟨⟨Z344,Z3954,Z344,Z344⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z530,Z4037,Z530,Z530⟩,Z1366,(R u37 Z2278 37),Z3427⟩,⟨⟨Z734,Z4145,Z734,Z734⟩,(R u32 Z1514 32),(R Z2592 u122 122),Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,Z1813,(R u64 Z2861 64)⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,(R u112 Z2046 112),Z3183⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,Z1398,Z2348,Z3488⟩,⟨Z782,(R u32 Z1559 32),(R Z2645 u123 123),Z3668⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,(R u21 Z1044 21),(R u37 Z1878 37),(R u57 Z2923 57)⟩,⟨⟨Z473,Z3996,Z473,Z473⟩,(R u121 Z1265 121),Z2135,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z618,(R Z4096 u120 120),Z618,Z618⟩,Z1414,(R (R Z2406 u48 48) u63 63),Z3515⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1614 32),Z2661,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,Z1727,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z272 u5 5),Z3940,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u57 Z2954 57)⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,(R Z1337 u122 122),(R u112 (R u108 Z2254 108) 112),Z3353⟩,⟨⟨Z692,Z4122,Z692,Z692⟩,Z1470,Z2541,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z957,Z1773,(R Z2802 u120 120)⟩,⟨⟨Z376,Z3959,Z376,Z376⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R Z3129 u63 63)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,Z1372,(R u37 Z2290 37),Z3436⟩,⟨⟨Z743,Z4151,Z743,Z743⟩,Z1533,Z2610,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3872,(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,Z1828,(R u64 Z2873 64)⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1199 32),(R Z2060 u120 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z587 u44 44),Z4063,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1402,Z2365,Z3496⟩,⟨(R u32 Z789 32),(R Z1579 u63 63),Z2649,Z3692⟩⟩,⟨⟨⟨Z163,Z3921,Z163,Z163⟩,(R u21 Z1057 21),(R u37 Z1885 37),(R u57 Z2928 57)⟩,⟨⟨Z478,Z4002,Z478,Z478⟩,(R u121 Z1277 121),(R Z2141 u44 44),Z3317⟩,⟨⟨(R Z642 u5 5),Z4100,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1428,(R u127 (R u112 Z2418 112) 127),Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),(R u64 (R u32 Z1622 32) 64),Z2665,Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,Z1734,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z293,Z3944,Z293,Z293⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u57 Z3002 57)⟩,⟨⟨Z517,Z4027,Z517,Z517⟩,Z1341,(R u112 (R u108 Z2261 108) 112),Z3385⟩,⟨⟨Z702,Z4128,Z702,Z702⟩,Z1496,Z2563,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,Z1785,(R Z2827 u63 63)⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,(R Z1390 u123 123),(R u101 Z2307 101),Z3449⟩,⟨⟨Z761,Z4156,Z761,Z761⟩,Z1545,Z2619,Z3652⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,Z1013,(R Z1842 u44 44),(R u57 Z2914 57)⟩,⟨⟨Z462,Z3984,Z462,Z462⟩,Z1220,(R u57 Z2074 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z591 u44 44),Z4082,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u32 Z1406 32),(R u112 Z2370 112),Z3503⟩,⟨Z808,Z1596,Z2653,Z3710⟩⟩,⟨⟨⟨Z177,Z3926,Z177,Z177⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨Z488,Z4007,Z488,Z488⟩,Z1302,(R Z2168 u122 122),Z3322⟩,⟨⟨Z648,Z4107,Z648,Z648⟩,Z1435,(R u127 Z2428 127),Z3559⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),Z2676,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨Z186,Z3932,Z186,Z186⟩,(R u21 Z1078 21),Z1905,(R u57 Z2947 57)⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,Z1312,(R Z2193 u44 44),Z3331⟩,⟨⟨Z677,Z4114,Z677,Z677⟩,Z1447,(R u112 (R u108 Z2479 108) 112),Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,Z1755,Z2770⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,Z1129,Z1958,Z3052⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,Z1363,(R u108 Z2269 108),Z3412⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,(R u32 Z1511 32),(R Z2588 u122 122),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,Z1808,Z2851⟩,⟨⟨(R u1 Z420 1),Z3970,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1180,Z2030,(R u64 Z3172 64)⟩,⟨⟨Z560,Z4054,Z560,Z560⟩,(R u32 Z1395 32),Z2336,Z3463⟩,⟨⟨Z777,(R Z4163 u120 120),Z777,Z777⟩,(R u32 Z1554 32),(R Z2641 u123 123),Z3663⟩⟩,⟨⟨⟨Z155,Z3912,Z155,Z155⟩,Z1039,(R u37 Z1874 37),(R u57 Z2920 57)⟩,⟨⟨Z470,Z3993,Z470,Z470⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R u108 Z604 108),Z4089,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u32 Z1411 32),Z2382,Z3510⟩,⟨(R u112 Z821 112),(R u32 Z1609 32),Z2658,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1723,(R Z2698 u120 120)⟩,⟨⟨Z262,(R Z3936 u120 120),Z262,Z262⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u57 Z2951 57)⟩,⟨⟨Z506,Z4018,Z506,Z506⟩,Z1325,(R u112 (R u108 Z2250 108) 112),Z3341⟩,⟨⟨Z687,Z4119,Z687,Z687⟩,(R u21 Z1462 21),Z2511,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,Z1765,Z2797⟩,⟨⟨(R Z349 u69 69),Z3955,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1969 37),Z3105⟩,⟨⟨Z531,Z4038,Z531,Z531⟩,Z1367,(R u37 Z2284 37),Z3432⟩,⟨⟨Z736,Z4146,Z736,Z736⟩,Z1517,(R Z2593 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,Z983,Z1818,Z2862⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1190 32),(R u112 Z2048 112),Z3192⟩,⟨⟨Z568,Z4059,Z568,Z568⟩,(R u32 Z1399 32),(R Z2353 u48 48),Z3489⟩,⟨(R u32 Z783 32),(R u32 Z1561 32),(R Z2646 u123 123),Z3670⟩⟩,⟨⟨⟨Z160,Z3918,Z160,Z160⟩,(R u21 Z1046 21),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R u121 Z1268 121),(R Z2138 u44 44),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,Z1422,(R u127 (R u112 Z2411 112) 127),Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),(R u64 (R u32 Z1616 32) 64),Z2662,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1728,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z3941,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u57 Z2955 57)⟩,⟨⟨Z513,Z4023,Z513,Z513⟩,(R Z1338 u122 122),(R u112 (R u108 Z2255 108) 112),Z3359⟩,⟨⟨Z694,Z4125,Z694,Z694⟩,(R u85 Z1475 85),Z2551,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,Z1774,(R Z2803 u120 120)⟩,⟨⟨Z377,Z3961,Z377,Z377⟩,(R u85 Z1157 85),(R u37 Z1973 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,Z1379,(R u37 Z2296 37),Z3437⟩,⟨⟨Z747,Z4152,Z747,Z747⟩,Z1536,Z2615,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,Z1834,(R u64 Z2874 64)⟩,⟨⟨(R u65 Z450 65),Z3981,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1200 32),Z2064,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z588 u44 44),Z4079,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1403,(R u112 Z2366 112),Z3498⟩,⟨(R u32 Z794 32),Z1591,Z2650,Z3696⟩⟩,⟨⟨⟨Z164,Z3922,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2929 57)⟩,⟨⟨Z479,Z4003,Z479,Z479⟩,Z1288,Z2142,Z3318⟩,⟨⟨(R Z644 u5 5),Z4103,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1429,(R u127 Z2424 127),Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),(R u64 (R u32 Z1625 32) 64),Z2666,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,Z930,Z1735,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3945,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u57 Z3003 57)⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,Z1353,(R u112 (R u108 Z2262 108) 112),Z3399⟩,⟨⟨Z719,(R Z4129 u120 120),Z719,Z719⟩,Z1500,Z2565,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,Z1788,(R Z2830 u63 63)⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z550,Z4048,Z550,Z550⟩,(R Z1391 u123 123),(R u101 Z2320 101),Z3454⟩,⟨⟨Z772,Z4157,Z772,Z772⟩,Z1546,Z2626,Z3653⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z1014,(R Z1843 u44 44),(R u57 Z2916 57)⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,Z1235,(R u57 Z2080 57),(R u127 Z3251 127)⟩,⟨⟨Z592,Z4083,Z592,Z592⟩,(R u32 Z1407 32),(R u112 Z2371 112),Z3505⟩,⟨(R u112 Z810 112),(R u127 Z1597 127),Z2654,Z3712⟩⟩,⟨⟨⟨Z180,Z3927,Z180,Z180⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4008,Z491,Z491⟩,Z1305,Z2170,Z3323⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,Z1436,(R u112 (R u108 Z2462 108) 112),Z3560⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),Z2677,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u101 (R u65 Z1703 65) 101),Z2689⟩,⟨⟨Z187,Z3933,Z187,Z187⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u57 Z2948 57)⟩,⟨⟨Z502,Z4013,Z502,Z502⟩,Z1313,(R Z2194 u44 44),Z3337⟩,⟨⟨Z678,Z4116,Z678,Z678⟩,(R u21 Z1452 21),(R (R u112 Z2485 112) u128 128),Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,Z1757,Z2777⟩,⟨⟨Z335,Z3951,Z335,Z335⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u64 Z3070 64)⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,Z1364,(R u108 Z2273 108),Z3413⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,(R u32 Z1512 32),(R Z2589 u122 122),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,Z1811,(R u127 Z2852 127)⟩,⟨⟨(R u1 Z421 1),Z3971,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,(R Z2035 u48 48),(R u64 Z3174 64)⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,Z1396,Z2346,Z3465⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,(R u32 Z1556 32),(R Z2642 u123 123),Z3665⟩⟩,⟨⟨⟨Z156,(R Z3914 u120 120),Z156,Z156⟩,Z1040,(R u37 Z1875 37),(R u57 Z2921 57)⟩,⟨⟨Z471,Z3994,Z471,Z471⟩,(R u57 Z1251 57),Z2112,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨(R u108 Z606 108),Z4090,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u32 Z1412 32),Z2395,Z3512⟩,⟨Z830,(R u64 (R u32 Z1610 32) 64),Z2659,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,Z1724,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z270 u5 5),Z3937,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u57 Z2952 57)⟩,⟨⟨Z507,Z4020,Z507,Z507⟩,Z1331,(R u108 Z2252 108),Z3351⟩,⟨⟨Z689,(R Z4120 u120 120),Z689,Z689⟩,(R u21 Z1464 21),(R u121 Z2516 121),Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,Z1770,Z2798⟩,⟨⟨(R Z352 u69 69),(R Z3957 u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u57 Z3111 57)⟩,⟨⟨Z532,Z4039,Z532,Z532⟩,Z1368,(R u37 Z2285 37),Z3433⟩,⟨⟨Z737,Z4148,Z737,Z737⟩,Z1519,Z2594,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3870,(R u65 Z118 65),(R u65 Z118 65)⟩,Z985,Z1819,(R u64 Z2867 64)⟩,⟨⟨(R u65 Z441 65),(R Z3977 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1193 32),(R u112 Z2052 112),Z3193⟩,⟨⟨Z573,(R Z4061 u120 120),Z573,Z573⟩,(R u32 Z1400 32),Z2354,Z3491⟩,⟨(R u32 Z785 32),Z1565,Z2647,Z3689⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,(R u21 Z1048 21),(R u37 Z1880 37),(R u57 Z2926 57)⟩,⟨⟨Z475,Z3998,Z475,Z475⟩,(R u121 Z1271 121),(R Z2139 u44 44),(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,Z1423,(R u127 (R u112 Z2414 112) 127),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 Z1620 32),Z2663,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,Z1729,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z288,Z3942,Z288,Z288⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u57 Z2956 57)⟩,⟨⟨Z515,Z4024,Z515,Z515⟩,(R Z1339 u122 122),(R u112 (R u108 Z2256 108) 112),Z3373⟩,⟨⟨Z695,Z4126,Z695,Z695⟩,(R u85 Z1481 85),Z2557,Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z960,Z1775,Z2806⟩,⟨⟨Z400,Z3962,Z400,Z400⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨Z543,Z4044,Z543,Z543⟩,Z1384,Z2299,Z3439⟩,⟨⟨Z748,(R Z4154 u120 120),Z748,Z748⟩,Z1543,Z2616,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1010,(R Z1839 u44 44),(R u64 Z2877 64)⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R u32 Z1202 32),(R u57 Z2067 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z589 u44 44),Z4080,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1404,(R u112 Z2367 112),Z3500⟩,⟨Z804,(R u127 Z1592 127),Z2651,Z3707⟩⟩,⟨⟨⟨Z174,Z3923,Z174,Z174⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,Z1294,(R Z2143 u44 44),Z3319⟩,⟨⟨Z645,Z4104,Z645,Z645⟩,Z1430,(R u127 Z2425 127),Z3528⟩,⟨(R u85 (R u65 Z875 65) 85),(R u64 (R u32 Z1626 32) 64),Z2667,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,Z1737,Z2753⟩,⟨⟨Z308,Z3947,Z308,Z308⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,Z1355,(R u112 (R u108 Z2266 108) 112),Z3401⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,(R u32 Z1501 32),Z2567,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,Z1797,(R Z2832 u63 63)⟩,⟨⟨Z405,Z3967,Z405,Z405⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨⟨Z554,Z4051,Z554,Z554⟩,(R Z1392 u123 123),Z2325,Z3456⟩,⟨⟨Z773,Z4158,Z773,Z773⟩,(R Z1547 u96 96),Z2627,Z3656⟩⟩,⟨⟨⟨Z149,Z3900,Z149,Z149⟩,Z1015,(R Z1844 u44 44),(R u57 Z2917 57)⟩,⟨⟨Z465,Z3986,Z465,Z465⟩,(R u57 Z1239 57),(R u121 Z2096 121),(R u127 Z3252 127)⟩,⟨⟨(R u108 Z595 108),Z4084,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1408,Z2372,Z3506⟩,⟨(R u112 Z812 112),(R u127 Z1598 127),Z2655,Z3713⟩⟩,⟨⟨⟨Z181,Z3928,Z181,Z181⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨⟨Z495,(R Z4009 u120 120),Z495,Z495⟩,Z1309,Z2188,Z3325⟩,⟨⟨(R Z669 u69 69),(R Z4110 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1440,(R u112 (R u108 Z2466 108) 112),Z3563⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),Z2681,Z3753⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
