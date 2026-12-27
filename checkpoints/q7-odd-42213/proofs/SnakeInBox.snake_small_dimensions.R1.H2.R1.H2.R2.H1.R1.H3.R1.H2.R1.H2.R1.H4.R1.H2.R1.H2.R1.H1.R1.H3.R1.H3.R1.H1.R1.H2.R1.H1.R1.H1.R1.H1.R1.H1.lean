import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2379550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 15435874371) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118210990497927) (lf 57731273269289)) (node (node (lf 13490069641) (lf 3424613) (lf 13490069641) (lf 13490069641)) (node (lf 12684992677) (lf 917611) (lf 12684992677) (lf 12684992677)) (lf 14966989007) (lf 958515)) (node (node (lf 10537312389) (lf 138548129792016) (lf 10537312389) (lf 10537312389)) (lf 103366241173652) (lf 1108003719927611542) (lf 16980599003)) (node (node (lf 121508719730837) (lf 1925283) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705591) (lf 52232641437727) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 125357748158536) (lf 31338833174537) (lf 31338833174537)) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (lf 11879702695) (lf 101553901350691461298487312) (lf 2056403)) (node (node (lf 47832446984199) (lf 10469859356) (lf 47832446984199) (lf 47832446984199)) (lf 135802505322647) (lf 8255135771) (lf 8523833407)) (node (node (lf 999903581552459918) (lf 123156577386536) (lf 999903581552459918) (lf 999903581552459918)) (lf 12752224432) (lf 123709958095056) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 138552693194836) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1925325) (lf 62129722662989)) (node (node (lf 82209907356971112272592904) (lf 3539321) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702697) (lf 14295916691) (lf 2023543)) (node (node (lf 10067542152) (lf 123155906297886) (lf 10067542152) (lf 10067542152)) (lf 8254906427) (lf 68725987057749) (lf 8121098337)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 130307766132901) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (node (lf 1925307) (lf 136354475212896) (lf 1925307) (lf 1925307)) (lf 15906513101) (lf 69826438291535)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 117112082825364) (lf 16577650871)) (node (node (lf 981886983818403986) (lf 1335363) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570745373) (lf 123709890863261) (lf 3547567)) (node (node (lf 125905692565637) (lf 12214689846) (lf 125905692565637) (lf 125905692565637)) (lf 7822338331541218279556) (lf 108203214782563297027211302) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 1925315) (lf 100616656707719) (lf 100616656707719)) (lf 8486430125394151096454) (lf 66527500738633)) (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906349229) (lf 16912449643) (lf 15906349229) (lf 15906349229)) (lf 16040845519) (lf 1007715)) (node (node (lf 14295408773) (lf 10940022812) (lf 14295408773) (lf 14295408773)) (lf 1499191) (lf 66526426882133) (lf 8389615677)) (node (node (lf 1302559) (lf 16644333688) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 123710025195679) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 89462576903014139050622984) (lf 13422690376) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1044945627757707400) (lf 1117020816129425576)) (node (node (lf 96216999387271) (lf 3539313) (lf 96216999387271) (lf 96216999387271)) (lf 12819226791) (lf 123709085556881) (lf 1728691)) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (lf 1107986125593821334) (lf 14967070931) (lf 69827243532351)) (node (node (lf 53328528793617) (lf 15771959336) (lf 53328528793617) (lf 53328528793617)) (lf 1556656) (lf 1859683) (lf 3244321))) (node (node (node (lf 4764852231) (lf 3424597) (lf 4764852231) (lf 4764852231)) (node (lf 385069) (lf 126458199326806) (lf 385069) (lf 385069)) (lf 1794243) (lf 110016382146554406048989228)) (node (node (lf 792713258540826760) (lf 3309947) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879653521) (lf 64327403610133) (lf 8121147447)) (node (node (lf 1228936) (lf 15771877406) (lf 1228936) (lf 1228936)) (lf 12685107355) (lf 51132995575837) (lf 3195139)) (node (node (lf 55528894308389) (lf 12080513076) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 1062977070778040484) (lf 3424553))) (node (node (node (lf 22541129293829) (lf 3277151) (lf 22541129293829) (lf 22541129293829)) (node (lf 4094042157) (lf 15301697636) (lf 4094042157) (lf 4094042157)) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 29139004465171) (lf 9663963152) (lf 29139004465171) (lf 29139004465171)) (lf 33538930286629) (lf 48934106488855) (lf 16712122600)) (node (node (lf 51131384569883) (lf 14227767331) (lf 51131384569883) (lf 51131384569883)) (lf 16980091067) (lf 139103053652125) (lf 3178765)) (node (node (lf 8412526037914533249156) (lf 138550679928886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 47834058006599) (lf 9076843046387410583718) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3326271) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 16644595832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 40136939708425) (lf 62129453998121)) (node (node (lf 9887797121270329483268) (lf 3506535) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259887) (lf 16643981424) (lf 4228259887) (lf 4228259887)) (lf 53331750412361) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93694038668630720082395158) (lf 66526963769429) (lf 8389369917)) (node (node (lf 86441664234464075638292494) (lf 1335422) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12819325111) (lf 122610245099679) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 117661971955796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 876621) (lf 909419)) (node (node (lf 96217938911367) (lf 3506547) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 5839167571) (lf 8121131093)) (node (node (lf 12282159239) (lf 92369580261406) (lf 12282159239) (lf 12282159239)) (lf 66524279136309) (lf 16846119067) (lf 8523849841)) (node (node (lf 1335331) (lf 11275321384) (lf 1335331) (lf 1335331)) (lf 581699) (lf 1876069) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318609442) (lf 136353804124246) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 5436448837) (lf 139104127590573)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 102762974726248130400632852) (lf 7986798679)) (node (node (lf 50029859676187) (lf 10604232734) (lf 50029859676187) (lf 50029859676187)) (lf 9224227824150620029082) (lf 139103322218715) (lf 3293443)) (node (node (lf 88255274378863047984037892) (lf 12214362166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111747322053) (lf 1892455) (lf 3162411))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094009357) (lf 138553766936676) (lf 4094009357) (lf 4094009357)) (lf 1695823) (lf 62129856946257)) (node (node (lf 46731190509573) (lf 100065222246416) (lf 46731190509573) (lf 46731190509573)) (lf 93091568025198314593337380) (lf 103367511432038939215151126) (lf 2056315)) (node (node (lf 85835946946058649289785356) (lf 15033172003) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 16980091061) (lf 53332690034775) (lf 3440913)) (node (node (lf 56628003282983) (lf 14227767363) (lf 56628003282983) (lf 56628003282983)) (lf 56630687948871) (lf 66527500755045) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1597566) (lf 26940786663461) (lf 26940786663461)) (lf 99135754527527676485877768) (lf 128108608659625)) (node (node (lf 918828891648401540) (lf 3342701) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449468967) (lf 16644030584) (lf 7449468967) (lf 7449468967)) (lf 53331750363153) (lf 2023651)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407757334) (lf 6376104027) (lf 139105000063164)) (node (node (lf 122606218043535) (lf 13087604776) (lf 122606218043535) (lf 122606218043535)) (lf 12819226783) (lf 1843297) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 14227955796) (lf 128104984289445) (lf 128104984289445)) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941055115281) (lf 5839151123) (lf 8389566517)) (node (node (lf 118208171532423) (lf 13087522846) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 68725718605909) (lf 8523751521)) (node (node (lf 811043) (lf 109963242962996) (lf 811043) (lf 811043)) (lf 1630403) (lf 107598678058756990325784612) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 1433763) (lf 126458870415456) (lf 1433763) (lf 1433763)) (lf 5167947789) (lf 62129856897103)) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 92484965266054652776169490) (lf 121510330785941) (lf 16712130775)) (node (node (lf 102815008792731) (lf 12080930868) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 123709890928845) (lf 3375365)) (node (node (lf 99517145063557) (lf 117659958689846) (lf 99517145063557) (lf 99517145063557)) (lf 117111478853765) (lf 108203214782563847118798918) (lf 3326251))) (node (node (node (lf 9731907717) (lf 3309923) (lf 9731907717) (lf 9731907717)) (node (lf 11879686309) (lf 15435956326) (lf 11879686309) (lf 11879686309)) (lf 7449731143) (lf 111225344864161882050265136)) (node (node (lf 10537312403) (lf 117657408552976) (lf 10537312403) (lf 10537312403)) (lf 93091568025198314593222676) (lf 122609976533143) (lf 8523833435)) (node (node (lf 85837127663781805736230924) (lf 15435874339) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 69825498701855) (lf 3490067)) (node (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (lf 118211393167559) (lf 62129454243913) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 15436636262) (lf 100617059377319) (lf 100617059377319)) (lf 118211393151111) (lf 66528037642341)) (node (node (lf 13490266249) (lf 3457381) (lf 13490266249) (lf 13490266249)) (node (lf 11611185293) (lf 1925232) (lf 11611185293) (lf 11611185293)) (lf 16040730831) (lf 1007735)) (node (node (lf 12147990677) (lf 9664708624) (lf 12147990677) (lf 12147990677)) (lf 99517749035156) (lf 1108007568553853078) (lf 16980598971)) (node (node (lf 990878240020267148) (lf 917539) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216705567) (lf 69825364418591) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 128107132035209) (lf 128108474212521)) (node (node (lf 9961593105863934074886) (lf 3441009) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 123709085573321) (lf 2056371)) (node (node (lf 10256632915856606773254) (lf 15771861020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 8523735103)) (node (node (lf 999903581552427150) (lf 125355600674856) (lf 999903581552427150) (lf 999903581552427150)) (lf 12752224432) (lf 15101313244) (lf 3522847))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 14228111444) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695939) (lf 62129722662957)) (node (node (lf 82209907429028706310520840) (lf 3187075) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702673) (lf 14698602707) (lf 8523817079)) (node (node (lf 10067542152) (lf 125354929586206) (lf 10067542152) (lf 10067542152)) (lf 8254873627) (lf 53332555767837) (lf 1729451534465237088)) (node (node (lf 29140078370853) (lf 126455917625396) (lf 29140078370853) (lf 29140078370853)) (lf 55531042054213) (lf 128108474179749) (lf 3326247))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064430754) (lf 138553498501216) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14832738501) (lf 69826438291503)) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 990909030104334484) (lf 2039929)) (node (node (lf 981886983952621714) (lf 1597603) (lf 981886983952621714) (lf 981886983952621714)) (lf 11658900734477227884572) (lf 139103322218653) (lf 3383707)) (node (node (lf 125906229436549) (lf 15772074038) (lf 125906229436549) (lf 125906229436549)) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 917571) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 66527500738601)) (node (node (lf 42333143965709) (lf 3408231) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218125) (lf 16913358972) (lf 15906218125) (lf 15906218125)) (lf 14966972559) (lf 1007699)) (node (node (lf 14295670933) (lf 92369446043676) (lf 14295670933) (lf 14295670933)) (lf 31339772698647) (lf 53332287348809) (lf 68727732019293)) (node (node (lf 52231030448159) (lf 16912449571) (lf 52231030448159) (lf 52231030448159)) (lf 69823216607263) (lf 123710025162959) (lf 3277083))) (node (node (node (lf 78582687194285503361908741) (lf 3342663) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 89464347826477860678582308) (lf 136352864600136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1044949476249731208) (lf 1049465172316979368)) (node (node (lf 113809185431687) (lf 3359091) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 123709085524113) (lf 1126035161941164210)) (node (node (lf 10671546503) (lf 10470015004) (lf 10671546503) (lf 10671546503)) (lf 1107989974220062870) (lf 16846151899) (lf 69826438225983)) (node (node (lf 53328528777233) (lf 11275206696) (lf 53328528777233) (lf 53328528777233)) (lf 1540272) (lf 6913040483) (lf 3326241))) (node (node (node (lf 2617434119) (lf 3473749) (lf 2617434119) (lf 2617434119)) (node (lf 483373) (lf 14362173526) (lf 483373) (lf 483373)) (lf 1925339) (lf 110016824881924623630434348)) (node (node (lf 936828446616682632) (lf 3342715) (lf 936828446616682632) (lf 936828446616682632)) (lf 797232803100295312) (lf 51132995510293) (lf 8523800679)) (node (node (lf 1212552) (lf 10604118046) (lf 1212552) (lf 1212552)) (lf 12819325083) (lf 68725718556701) (lf 3227907)) (node (node (lf 55528088969221) (lf 136351522422836) (lf 55528088969221) (lf 55528088969221)) (lf 55531042021381) (lf 1044961022799544484) (lf 3457321))) (node (node (node (lf 40133315338245) (lf 3318163) (lf 40133315338245) (lf 40133315338245)) (node (lf 7315267629) (lf 15772450916) (lf 7315267629) (lf 7315267629)) (lf 14832738445) (lf 131407344877742)) (node (node (lf 46731190509587) (lf 10939924496) (lf 46731190509587) (lf 46731190509587)) (lf 31339638464533) (lf 52232641372183) (lf 2040054)) (node (node (lf 33537319477269) (lf 14228414548) (lf 33537319477269) (lf 33537319477269)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 12214845494) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630687899719) (lf 9076870067985174806694) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 16912449603) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 99135754527527676485877828) (lf 66527500509225)) (node (node (lf 86321394720901) (lf 3539303) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449485359) (lf 16912449648) (lf 7449485359) (lf 7449485359)) (lf 53331750395977) (lf 679987)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 93696104730989123407855654) (lf 66526426865737) (lf 114852565098911132447113276)) (node (node (lf 86441664369572614550798358) (lf 98967321215016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325087) (lf 1008928926708973726) (lf 3473693))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 123159530176596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 745551) (lf 876643)) (node (node (lf 113810124955783) (lf 3539315) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 6107603027) (lf 8121131061)) (node (node (lf 14429642887) (lf 98966650126366) (lf 14429642887) (lf 14429642887)) (lf 66524279136297) (lf 9224371956933029675162) (lf 8523849825)) (node (node (lf 303139) (lf 100067638165556) (lf 303139) (lf 303139)) (lf 680003) (lf 55531981545509) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 1433773) (lf 138552827412566) (lf 1433773) (lf 1433773)) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 102762974708232082422267924) (lf 7986798647)) (node (node (lf 10404368998033204142098) (lf 11274616867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 123709890977949) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907840344261) (lf 61029808365639) (lf 3244331))) (node (node (node (lf 9731907719) (lf 3162467) (lf 9731907719) (lf 9731907719)) (node (lf 7315365933) (lf 15301853284) (lf 7315365933) (lf 7315365933)) (lf 5436465223) (lf 62129856946225)) (node (node (lf 46732801187861) (lf 9664225296) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593337364) (lf 103367511405016791359471638) (lf 8523849851)) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12684992669) (lf 53332690001999) (lf 3522833)) (node (node (lf 30239321546759) (lf 14228676692) (lf 30239321546759) (lf 30239321546759)) (lf 47834057990151) (lf 57731273498697) (lf 3522869)))) (node (node (node (node (lf 873787397950718084) (lf 3260741) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 116561655005256) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527527676485861384) (lf 136904835915977)) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243471) (lf 16912466044) (lf 4228243471) (lf 4228243471)) (lf 62127843385361) (lf 2023635)) (node (node (lf 30238650327047) (lf 123155772080156) (lf 30238650327047) (lf 30238650327047)) (lf 93696104730988573316399126) (lf 8255152219) (lf 139104999932092)) (node (node (lf 855771350710796430) (lf 109962437656616) (lf 855771350710796430) (lf 855771350710796430)) (lf 105015911309471) (lf 6510338141) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 15772319828) (lf 128104447385737) (lf 128104447385737)) (lf 1695949) (lf 2056427)) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695672361) (lf 6107586579) (lf 7852564565)) (node (node (lf 118209782145159) (lf 109961766567966) (lf 118209782145159) (lf 118209782145159)) (lf 4094124083) (lf 51133398294557) (lf 8389599345)) (node (node (lf 1351843) (lf 116560312827956) (lf 1351843) (lf 1351843)) (lf 1728707) (lf 107598678076773038304034852) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 1532079) (lf 15033262176) (lf 1532079) (lf 1532079)) (lf 7315628109) (lf 62129856897071)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 121510330671253) (lf 16712130743)) (node (node (lf 102815008776339) (lf 12214255651) (lf 102815008776339) (lf 102815008776339)) (lf 33538661785629) (lf 139103322218709) (lf 3391749)) (node (node (lf 125906229469349) (lf 123157516910646) (lf 125906229469349) (lf 125906229469349)) (lf 125907571875973) (lf 108203214782563847118798886) (lf 3440941))) (node (node (node (lf 11342520453) (lf 3342691) (lf 11342520453) (lf 11342520453)) (node (lf 12685025453) (lf 136354877866086) (lf 12685025453) (lf 12685025453)) (lf 5302181903) (lf 1007733)) (node (node (lf 12147925139) (lf 123154966773776) (lf 12147925139) (lf 12147925139)) (lf 103915996995733) (lf 1108007568553951430) (lf 8523833403)) (node (node (lf 103914386186389) (lf 15436374118) (lf 103914386186389) (lf 103914386186389)) (lf 139100905971869) (lf 69825364451415) (lf 3522835)) (node (node (lf 56628540137479) (lf 15033983072) (lf 56628540137479) (lf 56628540137479)) (lf 127007486189767) (lf 62129454243881) (lf 3473719))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 1925187) (lf 96218610196615) (lf 96218610196615)) (lf 127008023044231) (lf 62129454227529)) (node (node (lf 7379454313395251101828) (lf 3506533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 16643981419) (lf 15906218149) (lf 15906218149)) (lf 14966972615) (lf 974931)) (node (node (lf 14295474325) (lf 86871887822876) (lf 14295474325) (lf 14295474325)) (lf 846776247694688404) (lf 53332287348821) (lf 2072701)) (node (node (lf 990895282651873428) (lf 1335408) (lf 990895282651873428) (lf 990895282651873428)) (lf 34638307647519) (lf 105785658228184424664121374) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 13422649416) (lf 31338833158153) (lf 31338833158153)) (lf 1044949476249747652) (lf 136904835670185)) (node (node (lf 9961593105864873598982) (lf 3457393) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702671) (lf 123709085573265) (lf 1859795)) (node (node (lf 10671546515) (lf 10469900316) (lf 10671546515) (lf 10671546515)) (lf 1107989974220161190) (lf 14967087323) (lf 8523604031)) (node (node (lf 18144022470673) (lf 126455112319016) (lf 18144022470673) (lf 18144022470673)) (lf 1556668) (lf 15101313232) (lf 3178785))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 1044931881915957384) (lf 123159664394326) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1794255) (lf 68726792429645)) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686313) (lf 14430134419) (lf 8121147495)) (node (node (lf 1228948) (lf 126454441230366) (lf 1228948) (lf 1228948)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 3162371)) (node (node (lf 55528357437477) (lf 12080472116) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692805) (lf 130307497435301) (lf 3375401))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 15033417824) (lf 1417261) (lf 1417261)) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 120960574849172) (lf 113643491687329514818043960)) (node (node (lf 1286173) (lf 13422362659) (lf 1286173) (lf 1286173)) (lf 12685107381) (lf 139103053717709) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 12214730806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 3277107)))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 1597552) (lf 127004935774343) (lf 127004935774343)) (lf 1646665) (lf 66528037642313)) (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 1032299) (lf 1433647) (lf 1433647)) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (lf 30239992635415) (lf 66526963769431) (lf 68727732019261)) (node (node (lf 17044242358287) (lf 16912769148) (lf 17044242358287) (lf 17044242358287)) (lf 11732412989545260630046) (lf 123710025162911) (lf 3375389))) (node (node (node (lf 9463472261) (lf 3375433) (lf 9463472261) (lf 9463472261)) (node (lf 89464347790445215167578120) (lf 138551887888456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 647245) (lf 1117020816129196200)) (node (node (lf 96217938927759) (lf 3391859) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 941365585509941392) (lf 8389599349)) (node (node (lf 12282224791) (lf 10603487262) (lf 12282224791) (lf 12282224791)) (lf 9076653868811560468630) (lf 14967070875) (lf 115457101795695841518534718)) (node (node (lf 1297089471455674396) (lf 136350717116456) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 1597507) (lf 106993846205060452603936802) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (node (lf 483375) (lf 15772336214) (lf 483375) (lf 483375)) (lf 1053962173398220994) (lf 110016824868412175078228012)) (node (node (lf 936845489248256140) (lf 3375485) (lf 936845489248256140) (lf 936845489248256140)) (lf 1466419) (lf 102762974726248130400632900) (lf 8523800663)) (node (node (lf 17044376608787) (lf 136350046027806) (lf 17044376608787) (lf 17044376608787)) (lf 16845889723) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3506473))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094009381) (lf 15301738596) (lf 4094009381) (lf 4094009381)) (lf 15906480269) (lf 131407344681134)) (node (node (lf 46732801122323) (lf 92368640737296) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 103367511432038939215151174) (lf 16712122600)) (node (node (lf 51131384602653) (lf 14362001443) (lf 51131384602653) (lf 51131384602653)) (lf 12685058221) (lf 9298154428528259072156) (lf 3244303)) (node (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (lf 47833655336967) (lf 1908841) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754491495030974873608) (lf 136904835916005)) (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1032304) (lf 4228243495) (lf 4228243495)) (lf 62127843418129) (lf 111830139851395718072385586)) (node (node (lf 30238650327059) (lf 109961632350236) (lf 30238650327059) (lf 30238650327059)) (lf 93696104730989123407855638) (lf 66526963769417) (lf 139104127525053)) (node (node (lf 86441664369572614550798350) (lf 100066832859176) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819292335) (lf 1008928926440472734) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 125358553464916) (lf 92919941079177) (lf 92919941079177)) (lf 876623) (lf 1007723)) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (lf 26941189333009) (lf 5704933395) (lf 8389566565)) (node (node (lf 14429905047) (lf 100066161770526) (lf 14429905047) (lf 14429905047)) (lf 66524279119913) (lf 1810525) (lf 8523817073)) (node (node (lf 319523) (lf 12080144436) (lf 319523) (lf 319523)) (lf 811075) (lf 107598678076773038304280644) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 1532077) (lf 14362329174) (lf 1532077) (lf 1532077)) (lf 6241755205) (lf 1135037413930401964)) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 102762974726246480931749908) (lf 7986667575)) (node (node (lf 10404369013426501148690) (lf 11275624488) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064504349) (lf 139103053766869) (lf 3326211)) (node (node (lf 99517413531813) (lf 109963377180726) (lf 99517413531813) (lf 99517413531813)) (lf 112713432342661) (lf 61029808365607) (lf 3260715))) (node (node (node (lf 11342520455) (lf 3195235) (lf 11342520455) (lf 11342520455)) (node (lf 7315234829) (lf 15435915366) (lf 7315234829) (lf 7315234829)) (lf 6376005711) (lf 7584210993)) (node (node (lf 46732801122309) (lf 13087408144) (lf 46732801122309) (lf 46732801122309)) (lf 93091568007182266614972436) (lf 103367511432038939215052822) (lf 8389615707)) (node (node (lf 85837127663781805736280076) (lf 15301640227) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16980091053) (lf 69825498701911) (lf 3358995)) (node (node (lf 56628540153895) (lf 14362001475) (lf 56628540153895) (lf 56628540153895)) (lf 56630687883271) (lf 57731273498665) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 117661166649416) (lf 31339370061863) (lf 31339370061863)) (lf 128107132035271) (lf 136904835915945)) (node (node (lf 17043571204103) (lf 3342703) (lf 17043571204103) (lf 17043571204103)) (lf 7449600047) (lf 62128917192721) (lf 2023603)) (node (node (lf 47830836371463) (lf 125354795368476) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 6376087635) (lf 139104060407996)) (node (node (lf 999886538786652302) (lf 116559507521576) (lf 999886538786652302) (lf 999886538786652302)) (lf 860289795624386718) (lf 106389051217826615441096736) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 14227996756) (lf 128104984289417) (lf 128104984289417)) (lf 1679555) (lf 1941613)) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 14430150867) (lf 7852564533)) (node (node (lf 7896026205551422750854) (lf 116558836432926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8254890043) (lf 68725718605853) (lf 8389599329)) (node (node (lf 1368227) (lf 117659824472116) (lf 1368227) (lf 1368227)) (lf 1613893) (lf 130307497681061) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 1925295) (lf 15772418144) (lf 1925295) (lf 1925295)) (lf 14027432133) (lf 69826572574799)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 120960574963908) (lf 16577781975)) (node (node (lf 837756402579759250) (lf 12215148598) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 123709890928797) (lf 3482023)) (node (node (lf 125905424130181) (lf 125356540198966) (lf 125905424130181) (lf 125905424130181)) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3522861))) (node (node (node (lf 13490004101) (lf 3375461) (lf 13490004101) (lf 13490004101)) (node (lf 11879686285) (lf 138553901154406) (lf 11879686285) (lf 11879686285)) (lf 7449862223) (lf 958563)) (node (node (lf 14295408787) (lf 9664593936) (lf 14295408787) (lf 14295408787)) (lf 103915996881045) (lf 999917328870719638) (lf 8255135803)) (node (node (lf 121506572230805) (lf 1925155) (lf 121506572230805) (lf 121506572230805)) (lf 9298010295745849426076) (lf 52232909938719) (lf 3178773)) (node (node (lf 88858040197222780681601030) (lf 15301640259) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 113812943986823) (lf 66527500755017) (lf 3506487))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178813) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 1597547) (lf 127005338443943) (lf 127005338443943)) (lf 7896134315035445444742) (lf 62129454227497)) (node (node (lf 15944059559941) (lf 3539301) (lf 15944059559941) (lf 15944059559941)) (node (lf 12684992653) (lf 16644923512) (lf 12684992653) (lf 12684992653)) (lf 16040714439) (lf 974899)) (node (node (lf 12147925125) (lf 10469269532) (lf 12147925125) (lf 12147925125)) (lf 103366241058964) (lf 48934106603593) (lf 8389615709)) (node (node (lf 990895282651824268) (lf 16643981347) (lf 990895282651824268) (lf 990895282651824268)) (lf 69823216672815) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 15772221512) (lf 57728186064937) (lf 57728186064937)) (lf 936859236700815496) (lf 1117020816129425608)) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 123709085556937) (lf 1859763)) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (lf 1107989974220161174) (lf 14832853147) (lf 69827243663455)) (node (node (lf 53328528793629) (lf 11275165736) (lf 53328528793629) (lf 53328528793629)) (lf 12752224432) (lf 15101296848) (lf 3211553))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 1044931881915941000) (lf 125358687682646) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1925327) (lf 68726792429613)) (node (node (lf 82209907429036952849055752) (lf 3277179) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686289) (lf 1744981) (lf 8121147479)) (node (node (lf 10067542152) (lf 10604077086) (lf 10067542152) (lf 10067542152)) (lf 12819341499) (lf 68725718556749) (lf 3187075)) (node (node (lf 29139809902597) (lf 15772057652) (lf 29139809902597) (lf 29139809902597)) (lf 55530236715013) (lf 1062977070778040516) (lf 3408169))) (node (node (node (lf 40134925950983) (lf 3211615) (lf 40134925950983) (lf 40134925950983)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 1220629) (lf 3342721) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 1761367) (lf 16712122600)) (node (node (lf 33537051025421) (lf 13423108168) (lf 33537051025421) (lf 33537051025421)) (lf 12685107357) (lf 139103053717661) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 136351656640566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630279) (lf 8781695141208057757862) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 16643981379) (lf 127005875364007) (lf 127005875364007)) (lf 44535120453701) (lf 66528037642281)) (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1925246) (lf 3288719399) (lf 3288719399)) (lf 1712209) (lf 811091)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 66526426882121) (lf 8389501021)) (node (node (lf 52231030431771) (lf 1032227) (lf 52231030431771) (lf 52231030431771)) (lf 11732696719070832476190) (lf 123710025097375) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 13422805064) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 745549) (lf 893035)) (node (node (lf 113811198713999) (lf 3473779) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 1728595) (lf 8121131109)) (node (node (lf 14429708439) (lf 10940039198) (lf 14429708439) (lf 14429708439)) (lf 31339772813353) (lf 14698569883) (lf 8523849849)) (node (node (lf 1297089471455674384) (lf 138549740404776) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 565315) (lf 15504023779) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 876603) (lf 14362214486) (lf 876603) (lf 876603)) (lf 1679437) (lf 139104127590605)) (node (node (lf 936845489248256136) (lf 3391869) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691421747) (lf 102762089264516544363790356) (lf 8523800631)) (node (node (lf 32437673631771) (lf 138549069316126) (lf 32437673631771) (lf 32437673631771)) (lf 12550824091) (lf 123709890978005) (lf 3260675)) (node (node (lf 55528894275589) (lf 12080627764) (lf 55528894275589) (lf 55528894275589)) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3522857))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (lf 8707854109071898083468) (lf 7584211053)) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (lf 93089501971846011145191444) (lf 103366625961301253300994070) (lf 2040040)) (node (node (lf 51131384569869) (lf 14362632278) (lf 51131384569869) (lf 51131384569869)) (lf 12685058205) (lf 1826911) (lf 3326223)) (node (node (lf 30239724216359) (lf 13423370312) (lf 30239724216359) (lf 30239724216359)) (lf 56629748359175) (lf 62129454243941) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1032259) (lf 1384489) (lf 1384489)) (lf 99135754527523827993837576) (lf 128108608659657)) (node (node (lf 112710479093893) (lf 3244397) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154436111) (lf 138555109113976) (lf 3154436111) (lf 3154436111)) (lf 62128917192777) (lf 2056439)) (node (node (lf 47830836371475) (lf 116558702215196) (lf 47830836371475) (lf 47830836371475)) (lf 93696104703966975552176150) (lf 1794139) (lf 139105000063196)) (node (node (lf 86441664369572614550765582) (lf 11274838056) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819292319) (lf 1004422578034032798) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 126458065109076) (lf 97318121808009) (lf 97318121808009)) (lf 876635) (lf 1941739)) (node (node (lf 927828394321764486) (lf 3375481) (lf 927828394321764486) (lf 927828394321764486)) (lf 62125695688745) (lf 6107619411) (lf 8389566549)) (node (node (lf 118209782145171) (lf 10603749406) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 53332555817045) (lf 8523817057)) (node (node (lf 417827) (lf 13087703092) (lf 417827) (lf 417827)) (lf 1614019) (lf 107598678076773038304280612) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 1925293) (lf 125359358771296) (lf 1925293) (lf 1925293)) (lf 7315497029) (lf 69826572574823)) (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 102762974726248130400518164) (lf 16712130791)) (node (node (lf 87421711769747) (lf 12080021539) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860085) (lf 139103053766813) (lf 3350935)) (node (node (lf 125905692598437) (lf 116560447045686) (lf 125905692598437) (lf 125905692598437)) (lf 125908377215173) (lf 56631493189671) (lf 3309867))) (node (node (node (lf 13490004103) (lf 3228003) (lf 13490004103) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 15772467302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6375989319) (lf 7584194609)) (node (node (lf 10182836931262867980292) (lf 116557896908816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 93091568025196665124454420) (lf 103367511432038389123694614) (lf 8389615675)) (node (node (lf 85837127663780156267462668) (lf 15302156388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16980091037) (lf 53332690001951) (lf 3424531)) (node (node (lf 56627600613383) (lf 14362894422) (lf 56627600613383) (lf 56627600613383)) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3408183)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 123158724870216) (lf 26940786663433) (lf 26940786663433)) (lf 128106595147913) (lf 136904835899593)) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (lf 91277957943850287122137102) (lf 101553901350691461298487368) (lf 2056419)) (node (node (lf 47832447049751) (lf 126454307012636) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 8255168603) (lf 8523833439)) (node (node (lf 999903581552459926) (lf 117659019165736) (lf 999903581552459926) (lf 999903581552459926)) (lf 12819341489) (lf 123710025212113) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 136353669906516) (lf 792726454291169416) (lf 792726454291169416)) (lf 1794253) (lf 68727060930661)) (node (node (lf 26940249612297) (lf 3506553) (lf 26940249612297) (lf 26940249612297)) (lf 11216124826914795126800) (lf 14698586323) (lf 7852433461)) (node (node (lf 10134659209) (lf 117658348077086) (lf 10134659209) (lf 10134659209)) (lf 4228341787) (lf 53332555767885) (lf 8389533793)) (node (node (lf 1466531) (lf 123157382692916) (lf 1466531) (lf 1466531)) (lf 46734412161093) (lf 130307766132933) (lf 3260711))) (node (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (node (lf 1532067) (lf 15033303136) (lf 1532067) (lf 1532067)) (lf 14832771277) (lf 69826572574767)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 120960574963860) (lf 16577781943)) (node (node (lf 981871590655615122) (lf 1597475) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 139103322218701) (lf 3514795)) (node (node (lf 125906229502117) (lf 126456051843126) (lf 125906229502117) (lf 125906229502117)) (lf 125908377182341) (lf 108203214782563847118569510) (lf 3440943))) (node (node (node (lf 11342585993) (lf 3391845) (lf 11342585993) (lf 11342585993)) (node (lf 15906250925) (lf 15436071014) (lf 15906250925) (lf 15906250925)) (lf 14027448519) (lf 958547)) (node (node (lf 117110136283283) (lf 136349106503696) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173668) (lf 1108007568553951382) (lf 114248139091603012690067514)) (node (node (lf 121506572181645) (lf 1335403) (lf 121506572181645) (lf 121506572181645)) (lf 1564735) (lf 69825364418639) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 15302418532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023060679) (lf 66527500754985) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b237fc6350dfd 0x6a54ec3eb0a16 0xcaa54fc07300f2 0xc9a191c3230d3a) (w 0x12c4278432b85b6 0x1dc03e801a9543 0x2a96468887e9547 0x13be27a868509dd)) (q (w 0x214227ac36f0601 0x2aa64168aa791b6 0x1ff42ee8691062d 0x21643ae875f111e) (w 0x18040fa84ef10ae 0x1fd23aec6d507d6 0x23444674aab91b6 0xe1c0f78312919f))) (q (q (w 0x1eb43e981d104a2 0x1d143a587470e9a 0x58a556c6cf000e 0x60e0c181870692) (w 0x2abe2c785890899 0x2ac6343869309e1 0x2ace38b86a109bd 0x2ad608f82cf0629)) (q (w 0x2ade258850709a1 0x2ae607d81070035 0x6a55dc8db11b1 0x13ca55ec1250256) (w 0x1b542838abf823e 0x1a6c2814ac18962 0x162c1fc84fd89fa 0x43c1ec84e09587)))) (q (q (q (w 0x1efe44d87be958b 0x1c62563c7171399 0x2a5a564ca4106e2 0x1a5c38b4acb8e2e) (w 0x98a567c6eb159b 0x1cb2568c3930732 0x16ac2ec4ad38de2 0x1e3e468878e95ab)) (q (w 0x1bba56bc10b09bd 0x26e44c98ad98c4a 0x236c4224adb9396 0x1c6454d4add90a2) (w 0x21ba56fc6eb0d2e 0x2b742694ae191b6 0x12c4358850909da 0x1d8c455869495c7))) (q (q (w 0x1fb645d87ec95cb 0x2b9e44788a710ad 0x2752574caab0fd1 0x2b644984aeb95b2) (w 0x211a576c94d1276 0x188c2e34aef91a2 0x1674570885095e3 0x2bce19882f495c3)) (q (w 0x55257ac7630fd1 0x14020aac5210686 0x22ec424434387fe 0x5e426a87910a43) (w 0xf461e884dc95ef 0x48a571c6c715c5 0x1a7418047858f0a 0x2bee162826295f3))))) (q (q (q (q (w 0x2bf614d82970625 0x2bca57fc7f50625 0x1a041774af3859e 0x236c44f42ef85f2) (w 0x42c51f42f99112 0x1d4c3c44b019396 0x1d7e3af87948ea7 0x1e261ad835504a1)) (q (w 0x1e56520810b1399 0x2c0e4e7810b1485 0x2c164e4810b1479 0x2c1e3eb886b107d) (w 0x1baa584c2510872 0x28ac50e8b0b8db2 0x2c3e36d86ea961b 0x135a588c3710e35))) (q (q (w 0x1c6a267c4cf0cfe 0x1f6226bc53506a6 0x137a3ecc2510eae 0x8241914b13897a) (w 0x2c5e34885b8962b 0x2a621bdc37b0e35 0x1c0c1314b198d9a 0x2c7613c82629637)) (q (w 0x6a58fc8d10fd5 0x1fc2590c9891422 0xbd4591c84d10e2 0x212a593c4d3164b) (w 0x134c594c883114e 0x21c44264b2b8b72 0x6ec0de8242909b 0x2cbe31e871c965b)))) (q (q (q (w 0x1132598caef1171 0x98a599c5590a9e 0xe641c98b3584fe 0x2ce62c684fc966f) (w 0x21f459dc8db1111 0x2cfe1668328967b 0x168a5a0c7d704a1 0x158c1bd4b438a4e)) (q (w 0x24bc49c801a86f7 0x4bc09981291273 0x25ac55e893c968b 0x1b841944b4793e6) (w 0x2d260de81bf12ba 0x2d2e09881270035 0xeaa5a6ca1913d6 0x22ec4694b4f86ee))) (q (q (w 0x1fac46887c696a3 0x52a5a9c22b0fd7 0x1d8442d4b558202 0x172a5abc7ff09ee) (w 0x22ec42a4b5987ae 0x2d7645d87f896b7 0x2d7e1c1838b04a1 0x1f4c5b0c8b50e95)) (q (w 0xa1432a4b63800e 0x98a5b2c5c70b96 0x20ea1b5c36b06f2 0x2d8621c800716c2) (w 0x20ea5b3c2cf05e1 0xb6c1814b69916a 0x2db62ba84ec96d7 0x23444174b6f8d9a)))))) (q (q (q (q (q (w 0xd4c1804b71908e 0x2dd6167831296e7 0x1d525bbc1c90b71 0xa0413147558eae) (w 0xcac18183010736 0x21c442c439b85b6 0x8aa5bcc7fd0eaf 0x2df63038b7b8392)) (q (w 0x1342170c2e104c5 0x2dfe35f854301e6 0x27925c0c6d509d9 0x2e025c1c9dd0c7e) (w 0x1b5455a4b818962 0x2e165bc8316956b 0x1f34419c8711065 0x2b425c3c2310832))) (q (q (w 0x2e261d583a906e6 0x234a5c5c3c30999 0x1d2c0034b8d8a42 0x1d8c57f474d8e9a) (w 0x134456e8b6c8ec7 0xe8a57fc4b10d9a 0x13425b6c2a90542 0x27025c7c2f50d26)) (q (w 0xc9a5c8c9b90786 0xb860de820f05c2 0x1f3a5c9c2db05fd 0x2e5611887cf8ec2) (w 0x98a3ffc7610ffd 0x1d843f94b97840e 0x1fce5b182508ec3 0x10e23e9c7d304a1)))) (q (q (q (w 0xd941314b639076 0x2e6e45388a49733 0x2e761e186050825 0x1f1a5cfcaa5105d) (w 0xa041804ba1954a 0x20c645388309747 0x17225d2cb7109a5 0x1d140034ba78ca2)) (q (w 0x2a9c3f447458e8e 0x2ea645387ca8e8f 0xc425d5cb8509e5 0x6a188c3190d0e) (w 0xfc00d43198066 0x2ebe16380cc975b 0x2bfa5d8c6d70dd1 0x2ece07986bf0a86))) (q (q (w 0x1fd45dac8db0f89 0x2ede2b384de8feb 0x5125d5c6d51755 0x1ffc18d4bb981ce) (w 0x2ef615580b89777 0x13ca5dfc0830295 0x2de636a831b16f2 0x68c0d0812502c1)) (q (w 0x2e661b68b988343 0x2f06399873f1529 0x8aa574cae905e5 0x12f42704bc38f9e) (w 0x2f1e46d887c978b 0x2f2617a86910b6d 0x2f2e1c4811f16f1 0x79a5e6c2ab0175))))) (q (q (q (q (w 0xbfc1d5810d04f2 0x19e2086c36f0602 0xdc424789e91706 0xfc0188301084e) (w 0x27944ae81e70076 0x2f3e39889e89707 0xeaa5e8c9e506e2 0xbfc5c18bd384f2)) (q (w 0x228e4f588a317a2 0xc0401d8bd303cd 0x2f46344872c9707 0x1a3c2ec4bd58bb2) (w 0xb0c5cc4bd789e6 0x2ada5ecc3a9074a 0x1a6c26e4bdb8a96 0xbfa5eec55b0dd6))) (q (q (w 0x1a742e0c7190b82 0x2f7e37786eb0d2e 0x1c64351827905fd 0x77c5684be184fe) (w 0x2f8e17f83a51706 0x2c225f2c54b09a1 0x10a25f3c14f02a2 0x2c1c5af4be98c52)) (q (w 0x2c1e04580890872 0x17a25f5c4a3084d 0x2fb636b86150b5e 0x22025b8cb710835) (w 0x2c2c4de4b5196a2 0x4dc262850097df 0x160c54c41378dc2 0x2fce5da885097e3)))) (q (q (q (w 0x2fd65508add09a1 0x2fde1b88a8b1731 0xdce1b3837304c5 0x13ca5fcc6bb09a5) (w 0xbfa5fdc5df15ce 0x2ff612a82dd03ce 0x222a5ffcb8305fd 0x1841944c0191a2)) (q (w 0x121c336406180be 0x19843318b08890f 0x300e34785dc8cc7 0x1bb2602c5af0bc9) (w 0x1540a44c078c36 0xc9c15482131813 0x2b742794c0b8652 0x1b441f58507156e))) (q (q (w 0xc41814c0d8962 0x2af4607c1070296 0xc6c34984f69823 0xc6a609c7fb10ae) (w 0x237c3fd872d0d1a 0x223444788bb114e 0x1460288ab8982b 0x1a4443888910bb9)) (q (w 0x44c606485990b2 0x30663378712982f 0x1b44279885916f1 0x2b441b68be290b3) (w 0x47c2c18c1296f3 0x160c60a4c138712 0x30444a783891837 0x176c03b81490226))))))) (q (q (q (q (q (q (w 0x29c418185ab1572 0x28b450a861f03ce 0x1a7460786c10bda 0x66c2c48160983b) (w 0xea407d82a50346 0x30863988c1c983f 0x1cc44c64c238cae 0xdc41b68c23184b)) (q (w 0x309e25385a69847 0x2abc0d04c298abe 0x98c56883a9054a 0xe2408f8c1a8343) (w 0x2b1c2a881a11266 0xddc1b48c290ca6 0x1cc42ed89cd06ea 0x26e430f89c10b56))) (q (q (w 0x308c4ac89b7138e 0x195c36086970bda 0x30a413f86529837 0x187c39889cd0e32) (w 0x308e34b89c71372 0x2e0c13c8bdf1841 0xeac61182ff0376 0x2e0e34e86571836)) (q (w 0x148a60dcc150bb5 0x2e34389452382a2 0xf2432284d5171b 0x22ec4404c218d6a) (w 0x1c4c5a885b69847 0x2d4635a8647038a 0x135401181a50121 0x1e34422817702e6)))) (q (q (q (w 0x230c46d87690123 0x54429187d110ba 0x200a0bbc66304a2 0xc6c1a287f91176) (w 0x2d440bb82d5029e 0x252c1c485831836 0x52461081131822 0x2c1455184b10a96)) (q (w 0xa3418180e701f6 0xd4c1b68b9903ce 0x4345ff86f3124a 0x260c54985ab0d6a) (w 0x29b44c28a0d1502 0x17b410b8a290c3e 0x1a7460781f50d82 0xbfc0dd8bfe82ef))) (q (q (w 0x5dc3fcc37117be 0x2724541869d042e 0x85c1f58b8302ef 0x2ffa401c1f50762) (w 0x294c615c37117be 0x25bc4de8a4f0e62 0x1b6434e82171006 0xb5c1e587f29007)) (q (w 0x212434a84d505aa 0x234c46d88bb1156 0x1ad45a88713119a 0xf240e28b089157) (w 0x212444084d50b6e 0x5e4044825091a7 0x240c43581a50fae 0x109c21c84ab107e))))) (q (q (q (q (w 0xf9c1d883bd0792 0x16d25a8c98f151a 0x2d4426a8b299652 0x1bdc46988bb0f22) (w 0x30444a888ab0dea 0x2a8c258854b0292 0xc0c07380fb1606 0x79c14686b50c7e)) (q (w 0xdb45cc892b1536 0x4342d5835306e2 0x2a5430f8a7317fe 0xfac1fa8c0f145e) (w 0x2a344c78a8f07e2 0x29544e78a191322 0x17b410b832f1006 0x1b64360869d0dde))) (q (q (w 0x5440b9410d8762 0x1f5c41d87890872 0x1d443a5886b116a 0x3444788007034a) (w 0xf2c2138aa30102 0x3cc26a83bd0792 0x24d44eb890f0962 0x2abc29a855b0ac6)) (q (w 0x7c424785a50b4e 0x212c2ed86791366 0x222c45087911146 0x220c46888bb114e) (w 0x274c10b887f1102 0x27844ad89e312ba 0x279432b89dd0b56 0x2ffa3a5cc2913d6)))) (q (q (q (w 0x1d2c2db478986e2 0x1e244d981c90b56 0x1d2e4ee821712ba 0x1cb417b8af511b1) (w 0x9445af86fb05a2 0x217446d80909007 0x10e437c81510a46 0x230c4358769107e)) (q (w 0x160c40187d10fae 0x68425880f3126a 0x14d42ad855113ae 0x243c1318acf051a) (w 0xdd41bb83690ca6 0x27644f586c106a6 0x278c4ae89d30db2 0x24636d89e112b6))) (q (q (w 0x2443b4c63d0e31 0x1a5c3a586410c86 0x195c36c89d90d82 0x72461489eb13ca) (w 0x1a744ae87891366 0x1af436d89dd042e 0x1cc44f487891366 0x275430f89dd13ca)) (q (w 0x25741f883eb07ea 0xf9c08689eb13b2 0x1bbc2f682170762 0x43636d86d90d3a) (w 0x1af44f487891365 0x1d2e2d8895d0d6a 0x27a43ebc73113c9 0x27ac10b89b30f12)))))) (q (q (q (q (q (w 0x1e323c4c5b112ba 0x148c0b9885d11b6 0x27aa401c4b702a2 0x11323ebc6db0fae) (w 0x2b3c048855108e2 0x18f432086430e32 0x222446d887d0b6e 0x18ac32b8c290bb2)) (q (w 0x7243eb89e913ca 0x16c42d5874b0f12 0x1a5c37785ed042e 0x27ac08686c10d3a) (w 0x1b6c4e889e313a6 0x123c2b785a48123 0x20bc429841909da 0x211c0a488d100ca))) (q (q (w 0x3cc6068ab70226 0x1d2e28384b10d7e 0x26cc3c4c37117bd 0x158c4eb890f0e96) (w 0x17b45e785350ab6 0x275436c89d90d82 0x1b6c4f589e50c3e 0x141c42b84ec8e97)) (q (w 0x22944eb88a70962 0x18f42df867917ba 0x123c39889e9159e 0x1d2c2d185a70ade) (w 0x187c4ea89e50cae 0x27ac4ec809113ba 0x1b6436086ef0bda 0x2e02048c10d0db6)))) (q (q (q (w 0x2b243a5cb830a0e 0x2b1c5678ad714a6 0x215c36c869b0d2e 0x195c2ef888f114e) (w 0x68a3ebc5ed0d82 0x2de40a4814500a2 0x2854609894f1822 0x294c4e6898d1516)) (q (w 0x2fbc3a589ba80a3 0x1442ad871906e2 0x1a7434b87d70b3e 0x223c45388570db2) (w 0x227c24786790c7a 0x195c2ef888911b6 0x24ca3a5c5ed0d82 0x271c5f781a11826))) (q (q (w 0xdd41b48959136e 0x158c2a8871906e2 0x15bc2d1805108be 0x123c33c863d0e96) (w 0x229c36c869d0d2e 0x222446d889f111e 0x17b436086570bbe 0x271c557893280a3)) (q (w 0x10343158789136e 0x223c4538b831826 0x17b436086570bbe 0x25bc61589bc8343) (w 0x1b6434e855f0342 0x118c17e85cc8343 0x2f8c557814508d2 0x10344a7862b1822))))) (q (q (q (q (w 0x2a2c50a8b831826 0x68452989cd131a 0x229c02885a50b4e 0x17b432b85df111e) (w 0x1b64360869d0d32 0x26446158a9a80a3 0x1a743fc41a1939e 0x223a3c4c9c90e97)) (q (w 0x1e2454947d7914e 0x14634e81a100a2 0x1a443478b570635 0xe24453888f0bba) (w 0x2a5408f85831826 0x1b6436085ed149e 0x307c5cc41a183ea 0x2de40a2836f06ca))) (q (q (w 0x252c3c4cc1117c6 0x211a3fcca83141a 0x6843fc483b9802 0x2a3a0d0c69d042e) (w 0x2b0452147f98e62 0x229c51784e110ae 0x79c3e5861f0b86 0x1940e08281045a)) (q (w 0x85c0a583030602 0x5ca3e5cc0f0bda 0xc6c27b818b031e 0x229c3c687fb10ae) (w 0x2224447868d11b6 0x18fc14685dd1156 0x29cc1a98b990b56 0x3034517861f17fe)))) (q (q (q (w 0x12c435b854b0086 0x40c5818ab91256 0x254408f87cb01ce 0x263c50b8a550f12) (w 0x1fe43988a19151a 0x1a6c2f682170342 0x7d436c86c10d3a 0x264439889848317)) (q (w 0x27220c5c18b031f 0x62c0d0c9cf0e62 0x2440fa832f00a2 0x1463778217021a) (w 0x2d22048c58d0b49 0x154c2d1410d826a 0x1e265da88888317 0x3a427b874705ed))) (q (q (w 0x102a3a3c4b905a6 0xf54004842709f2 0x15b4088843b087a 0x52c29280db0302) (w 0x2042d285a70292 0x1f45aa43d58956 0x27ac19789ce8adb 0x27404f87f28f97)) (q (w 0x64c0cb814f029a 0x144375409d834a 0x29e43988a7e80a3 0x270c19789de829f) (w 0x29f437586db0e96 0x14610b8051029e 0x1d2e5148731145d 0x253a42ec7311485)))))))) (q (q (q (q (q (q (q (w 0x21fe5298a9b0b06 0x2a0a440c731149d 0x1cc453648a18e62 0x22ae3988a289147) (w 0x1cb2469c7311479 0x1b5c37548d98cde 0x220e4538882955f 0x2b1e0a4802f0289)) (q (w 0x2b2636b86150dd9 0x5240a280fb153d 0x146557805095eb 0x2b445a4c2a10751) (w 0x2b425a8c36d1732 0x2d5e1d283ab058e 0x2b4416180ad0561 0x2d5c1b68b9916a2))) (q (q (w 0x1c6c3518300815b 0x2d4613f83aa8563 0x22da5afcc0309e5 0x3945d64b79954e) (w 0x98a5c1c4df09ca 0xef42134bad8722 0x37c030801a976b 0xc1a030c4ff0a06)) (q (w 0x134206fc02f0062 0x1cbc54745039662 0x2e645fb8a871663 0x2f8e1d283a90542) (w 0x13825ffcc0f1695 0xc6635482df0632 0x50416d80550421 0x302455c4c018602)))) (q (q (q (w 0x284410b8c01183f 0x30ae1548a871732 0xaa418f805d0421 0x30b639d89e4863f) (w 0x27ac617c73513c9 0x30ce38c8a8a9863 0x9e4131863b0c6e 0x30d65fb8b930756)) (q (w 0x9e41318a09183d 0x30066008b930756 0x30d46008b311731 0x28f432b8a369663) (w 0x293c1f58a289803 0x30c41c88b30983f 0xaa418f8c2b0666 0x2e4a18fc21717c6))) (q (q (w 0x2cc61318b9917a6 0xe441ca872f1869 0xe445438b3097a7 0x2a3c5984be3872a) (w 0x16e45e388509663 0x16ac1f583c309e6 0x30ae3988a90978f 0x30e654c8c37952e)) (q (w 0x30ee543833313c5 0xeac58ec2a31639 0x30f6180830705ba 0x68a61fc7311531) (w 0xdc44f44c418ade 0x31163988a969887 0xe541c887051869 0xe445e98b30986b))))) (q (q (q (q (w 0x42c2704b31872a 0xe941b88a1497a7 0xc8c5a68b4b0e5e 0xccc16d8c0f1662) (w 0xb2c25280ca9663 0x2ae4226809b00b2 0x1544151827f027e 0xeac1d28c3d0abe)) (q (w 0xdc41bd871b0e32 0xdec57a82ca86f7 0xa8c5f08263069a 0xe9461e83ab020e) (w 0x274c4f4837b86e2 0x28441bd8a96988f 0x30ec10b8c470666 0x1a9c17f437b80a2))) (q (q (w 0x31266158a98988f 0xa9c1d44c4b80a2 0x313e25e8bd2989b 0x1a628c4610b4d) (w 0x2245f347558eaa 0x314e0d2817302f2 0x28404f8be706c2 0x1e443ce81970326)) (q (w 0xdfc1d240a1834a 0xccc6164c5586a6 0xc921bdc37b1896 0x512625c3951692) (w 0xc8a5ffc2db17fe 0x2d2c0a4805517c6 0x2ffc50881071572 0x2ae61bd80511422)))) (q (q (q (w 0xdec028831f1661 0x182c536431f9572 0x1cec54a437b8c1e 0xdc461a83a49573) (w 0x2f8e39a8a9a9663 0x98c5ffcb0f150d 0xea41b2836d072a 0x2e6261ac2b30756)) (q (w 0x315e1d583a9072a 0x2a2a61acc35063d 0x315c1b88a8f0e5e 0xaf44814c578756) (w 0xaf447c4c59952a 0x316e4fb8a4f153e 0x317650c8a9f18b1 0x30d418f82b318ad))) (q (q (w 0x315e15e88fe986b 0x2c2c5908a9100f2 0x216262fc0530252 0x307c51484b10a0e) (w 0x234c39889e5149e 0x21661f5885891a7 0x295451784b10a0e 0x234c630c9eb1486)) (q (w 0xc0c0a781e70c3e 0x1bac34e86d7181e 0x44c1bf8c490dde 0xea41d5836d18be) (w 0xacc113821d186a 0x317e18f814b042e 0x26c22684a50199 0x23fc5c185590a9e)))))) (q (q (q (q (q (w 0xaf41568c0f0606 0x28445488b990632 0xdb41b783a9150e 0x52c02982b30756) (w 0xc0c2e181e68633 0x1a6c34e84e1181e 0x85c18c86ef0dd6 0x317c15983ab06da)) (q (w 0x30441ce4319863e 0x293a5c1c25d1412 0x5de50589e502ee 0xb94469840d0e62) (w 0x318425580ce91a7 0x53c15688d318b2 0x1bac5c186d71732 0xbec62486ef1616))) (q (q (w 0x44c18c810b027e 0xd9461a821d044e 0xacc1d4837f0756 0x2bd462b413f863e) (w 0x23d217dca111522 0x2a8c0408177057a 0x252a0bbcc5d081a 0x1cc418cc9e5023e)) (q (w 0x1732469c10b11a6 0x110431b8a0907c2 0x5dc31588d315a2 0x1a6436b8c5d029e) (w 0x1bbc58586eb18b6 0x3ec08582fd05f6 0x4fc0a28149158e 0x87411382e5042e)))) (q (q (q (w 0xdfc1d5836d186a 0x4fe18f82b30752 0x307460a83eb0bbd 0x29f408f8a930cae) (w 0x1b5c54d894f10fe 0x1bac5688a530d82 0x2a5c54586ef1616 0xdb41bf813f13d2)) (q (w 0x85c1d583a906e2 0xc7c10e82270566 0x30b4621413f986a 0x4fc19982b30756) (w 0xc0a09fc31f186a 0xaa4194417783c6 0x176a0f1c2db0656 0x1b7c19542fb8b56))) (q (q (w 0x234e5d18302863f 0x2bd600580090279 0x2f7c142855f0ca5 0xbfc34b87190e36) (w 0x105a5c1c6eb0d3a 0xa841914ba3974a 0x30462d585dc974b 0x2fea60ec6d107d6)) (q (w 0x2fee366865707d6 0xc0c27083d703cd 0x240415e8a92985b 0x23dc15e8a3c986b) (w 0x315e56883a89887 0x223262dc5071541 0x12c45f2488d9176 0x432356c6ad0a12))))) (q (q (q (q (w 0x1cbc4c6410d8612 0xdc40c7898c98bb 0x4fc0dd81bf05fe 0x63e2ad84de827f) (w 0x272462fc735139d 0x318e09f833518c3 0x6a632c56f0b45 0xda41314c6780aa)) (q (w 0x1cbc4e64c6986ea 0x140402b801a98d7 0x31b637086a905c6 0x319e0a48ac718cd) (w 0x21404a84a9175d 0x84c2268bcd07fe 0x161c2c58263026e 0xe441ca8c6700aa))) (q (q (w 0xc9c1948061072e 0x5140a48ac718da 0x29ea030c6e1026a 0x10641f383eb0bd6) (w 0x126c42888db105a 0x1f4515850718b6 0x1c8c33c409580ca 0x1c5c2d3863d091e)) (q (w 0x13440e18535013a 0x211444f879d05ee 0x215446d88bb0fd2 0x12c435f8aa110a2) (w 0x4de07985830d9a 0x2fa4226847f0855 0x2b2c2e685510c52 0xffe54b8a11150e)))) (q (q (q (w 0x70c0638b070139 0x13dc17b83f1044a 0x215c3cf87ef0ee6 0x22a428b88a7102a) (w 0x120433c8597114a 0x1c542d185a7091e 0x29ec32b83ff0c7a 0x12c435f84e7042e)) (q (w 0x69407985830d9a 0x4dc2838a2b1852 0xd4c1bb89271522 0x261c09f89cb129a) (w 0x89654b8a85141e 0x169c2d285510b2d 0x17ac2f2841d07f6 0x4dc2838a2b044a))) (q (q (w 0x2a140a5803b007a 0x742738987141e 0x2a5c1bb892706a6 0x2a4404a813f1396) (w 0x23fc366894d0b06 0xc7415982a70586 0xea416686a30d4e 0x2a5c63483951896)) (q (w 0x28445a58113150e 0x2f9204acc63025a 0xdf209bc6bf01e6 0x4da12dc25304b6) (w 0xdf62588aa115ba 0x2566318c2b0129 0x2a442f285fb14f5 0xea4353831d054e))))))) (q (q (q (q (q (q (w 0xc762f683951896 0x10ac14484610ca9 0x29bc01d803d0b9e 0x2a4455186070296) (w 0x2a5c1be85071456 0xc741b98c69124e 0x272c54380950bda 0x2d2c0938113027e)) (q (w 0x25342c186cd1422 0x2faa04acc63025a 0x28ac1de83e71546 0x215455b84d509ee) (w 0x1e7446d88bb108a 0x1134079809d0f32 0x158c2af8551124e 0x2a1c542871d0a6a))) (q (q (w 0x1afc4c38a0f1422 0x9fc47f8c450962 0x2a441318265058e 0xe941bf8391072a) (w 0x1b342c180950756 0x44c09f89cb150e 0x74096894d024e 0x2a646318a111696)) (q (w 0x156c61c409598c6 0x4240a5803309ca 0x28445a58095147e 0x2e941d4409598c6) (w 0x31a461b431d872a 0x2a1c04a831d06fb 0x12c45fa462998c6 0x5e4043809c90a3)))) (q (q (q (w 0x21560d287910f3a 0xef453786170849 0x212411684d50392 0x2f9a3e4c6bf0f92) (w 0x59c04f80c7092a 0x1e7442a8193032e 0x10920b3c1a50ee2 0x1f2426a85ed077a)) (q (w 0xa7a24ac6bf1092 0x6340458be70cbe 0x5ce0d2817302f2 0x2d820c6c6f90a45) (w 0x185c53783cb0792 0x283c54283bd084a 0x16bc5374523930e 0x8b42f686070bc6))) (q (q (w 0x135442388d10f8e 0x5cc174818d0a46 0x1f7c42f8167023a 0x122424a88bb0f22) (w 0xfec25181ed0b4a 0x11c404283291816 0x12c400880d105c6 0x444493844d0d7e)) (q (w 0x158c2af8551147e 0x85c38e85350ab6 0x261c5078a11150a 0x160c548837f0566) (w 0x9fc1328397129a 0xe4413182c711fe 0xeac543831d074a 0x5140738ac70c52))))) (q (q (q (q (w 0x4fc4e5814900ca 0x318c61b809518c6 0x31a04acc631532 0x176c1f88b070442) (w 0x1dcc44484f70e5a 0x205446d885711c2 0x22a444f8517114e 0x120433c844d114a)) (q (w 0x1c542d185a7091e 0xffc34686910c7a 0x52c01d803d044a 0x2a1410b8aa31852) (w 0x261c5078a11150e 0x2a5c2588583003a 0x29ec54886570bf6 0x1062063c94d034a))) (q (q (w 0x126c03681679552 0x28ac28383eb18b6 0x2a4447f85fb018e 0x2a1c54b8c690586) (w 0xacc4a6858314f6 0xb2c1ea8a2a818f 0x1c142a5825b181a 0x85c49380f3018e)) (q (w 0x2a6436086990d2e 0x4b408986df14f6 0x9ec5088b4b024e 0x25419083a50752) (w 0x318c4e586bf098e 0xddc61b40c7827e 0x318c1d28a99018e 0x1382063c0950642)))) (q (q (q (w 0x4240a581738066 0x31c51f418d8d36 0x2545088b4b031a 0x1c6462240c798c6) (w 0xe44548826304fe 0xdf454383ab074a 0x2a6434b8a87063a 0x25663180c7012a)) (q (w 0xc8a063c3eb09d9 0x1845284221872e 0x85c5438a11012a 0x20543d1406198c6) (w 0x1865878060812b 0x5140a480fd153d 0x8b64408a54844b 0x9964e583331365))) (q (q (w 0x99419a832f13cd 0x33c1568c6884cb 0x186c04084ab07aa 0xb8e37783ab0752) (w 0x273c4e1811f17f5 0x1bac62b86d71266 0x1f2a174c9c706ea 0x141c17489cd0e62)) (q (w 0x131c25882e31372 0x23bc15983ab138e 0x89c10e89c9057a 0x18413289b300a2) (w 0x122c59942e9827e 0x12ac2d385a5019e 0x2af4112437d8102 0x223c4538c131266)))))) (q (q (q (q (q (w 0xdf44dc83eb0bbe 0x6344e789c30cae 0xba44dd86eb0dae 0x1b544e482bd11de) (w 0x89c15989c7136e 0x9944d98051043a 0x9945f7813f00c2 0x3192112c13f00c2)) (q (w 0x2adc27682e98a6a 0x229c073884510ae 0x2224447814511b6 0xfac5fd85df0226) (w 0x1b5c4f589df0cae 0x275428386eb0d82 0x131c25886bf05c6 0xacc10e822713c6))) (q (q (w 0x1444f282bd11e2 0xcbc030813f04ca 0x16fc38b421d844a 0x18ac5e7855b17ba) (w 0x1bac34b86d713d6 0x85c10e89d706fa 0xacc37789e313a6 0x1444f282bd11e2)) (q (w 0xcbc030813f04ca 0x2c2c4ec4051844a 0x994112832f00a2 0x2572028c13f00c2) (w 0xcd41978989161e 0x14609f805112b2 0x2062030c6c71631 0x4fe1e7843916d2)))) (q (q (q (w 0xc0c46985c50ca5 0x139455986a908ca 0x876085855b15ae 0x156c10e86371565) (w 0x183c514421d8216 0x47c4f442258c26 0x1a7c2e64227929e 0x18dc38c42658e2e)) (q (w 0xe941808c3d0d46 0x1cec5f142e386e2 0x251408f89de86fb 0x2f8458d871a87ab) (w 0x28b41e18a7087f7 0xb6c16f813c87ff 0xdc14181e68913 0x145e02d8bbc892b))) (q (q (w 0x102a24ac1bb0929 0x18e4335440b8772 0x10261dc84088a47 0xf92203c3b9080d) (w 0xedc1f043e5876e 0xf8e1db83e287c3 0x852108c1bd0421 0x6f41094215837a)) (q (w 0x171631c866c8427 0x19522f1c6370ca5 0x6ec0f346298c6e 0x7960dd81e483cf) (w 0x7aa0f4c1bb03d1 0x1b6c37441eb8376 0x19560dd8b1c8ca7 0x13d2243c639090d))))) (q (q (q (q (w 0x18bc32644f58206 0x192e317864a8c73 0x7f2324c62f0c91 0x6d410041fd836a) (w 0x7fe0da81fe8403 0xf3a16cc1b705b1 0xec41fb43cf875e 0x1936318866687ef)) (q (w 0x19a21e6c3af0799 0x18c4332465f8c62 0x16b631985ac8ccb 0x74a0e8c1b303a1) (w 0x1acc57941d38366 0x19a64c88b4c8ccf 0x3072335c6d7180d 0x1b4454e466d8be6))) (q (q (w 0x1e7635b8be48ee3 0x304a1bcc37917c1 0x141457f47a38d9e 0xb8636f82e08f93) (w 0x305212fc25f17f9 0x151c61048478d9e 0x21563658bd49093 0x2fea401c57d1005)) (q (w 0x18c4331485f8bf2 0x78e0f1839a8cc7 0x2f1a1cdc6d31835 0x6cc55648898da2) (w 0x1d463a88006911f 0x1a3a4c749000d 0x1d6c01540078e9e 0xae3ac802a8e9f)))) (q (q (q (w 0x3623acc77501b1 0x1de406c475b8eee 0x3663bd80d88eeb 0x9423bbc7d104a1) (w 0x1f6c13b42518faa 0x9de3ee82768ef3 0xb6214fc7df053d 0x1f9c16c477b8fca)) (q (w 0x1f46400834485b3 0x10e21a2c8050689 0x20e421c47d5906e 0x1f7641e84388fb7) (w 0x10e23efc83f0871 0x21dc2d644399082 0x1f9e43d85ac8fcb 0x16b2400c8750b59))) (q (q (w 0x21cc2d6480590f2 0x20de45686948b5b 0x1a5241cc8b30d29 0x22bc34a483d9162) (w 0x20fe46386fe8d2b 0x1bfa420c8cb0dfd 0x236c3cc46ff9192 0x1d6646d87588f33)) (q (w 0x1d3a3e8c8db0fa1 0x234441b474f91a2 0x1d6e45d875a906f 0x1dd23d0c8710f41) (w 0x20543cb477590e2 0x1dce40a87728f2f 0x9da06cc81501b1 0x230c4064277902a))))))))) (q (q (q (q (q (q (q (q (w 0x1ee646187b8901b 0x1dda40ac8c31041 0x230c3ea47779186 0x16b646185ac8fab) (w 0x1d223d7c8c50f5d 0x23143ed4749918a 0x200646288008fb7 0x1dfa3b3c8b50ecd)) (q (w 0x22d43d8477f916a 0x1ef645a87bc8f63 0x209240cc8b51031 0x22d43f24821916a) (w 0x1ece44d87b28fcb 0x209a40dc89b1035 0x226c00348259136 0x94644d8250800f))) (q (q (w 0x1e0a3eec89b0fb9 0x21ac40e478390d6 0x209e4358828903b 0x1f7a3a8c86b0ea1) (w 0x204c40847df90d6 0x1dbe409876e9023 0x1f0a3dbc8130f6d 0x204c3d547c39026)) (q (w 0x204e504801a8f57 0x6a221c4430035 0xedc00d43bb8776 0x20a64af801a876f) (w 0x6a435ca070035 0xee400d43ad875a 0x10f621e801a8773 0x6a224c4490035)))) (q (q (q (w 0x27fc00d48719332 0x21d64f7801a90e7 0x6a43bc9f30035 0x286400d4879942a) (w 0x226e506801a90f7 0x6a452c9f70035 0x280c00d48a793a6 0x22be4fd801a915b)) (q (w 0x6a458c9b70035 0x244c00d48b391ea 0x6600c844c8037 0x113245ac9630899) (w 0x54226400f801e 0x11364c088b4802b 0x20a2409c9811025 0x25fc43548298362))) (q (q (w 0xeb64b083ac90d7 0x20123f3c1b90fcd 0x6e42d648058372 0x20060dc88008b5b) (w 0x21c23f2c1b90fc9 0x25dc439487192aa 0x21d64b3887490e7 0x21e243bc96b10ed)) (q (w 0x264443d4879931a 0x226e4c2889a90f7 0x229a452c96f1149 0x25ec45648a792ba) (w 0x22be4b988ae915b 0x22ca458c9591161 0x242400d48b391d6 0xb8617083228037))))) (q (q (q (q (w 0x222245ac5051765 0x7245e448898be6 0x230e0e485ba9177 0x23160e48b1705e1) (w 0x231e16982d10fe5 0x232617782f3038e 0xc0c469803103cd 0x2c7c55288c49197)) (q (w 0x6459048c58d7a 0x2346543800f002a 0x236e0988127076d 0x23ae09881271641) (w 0x23be10586df0bd1 0x1c6a47ac7ff0629 0x1a84144c5e30512 0x2acc26f84e508ca))) (q (q (w 0x115c58449138ab6 0x16dc2dc862f04d6 0x26e41f589c292bf 0x16042be87de92c7) (w 0x272432b89c29303 0x29cc1e18a2e9333 0x274e0ec8302936f 0x180c54a49ef85b6)) (q (w 0x183451049f394e6 0x142455049f78c06 0x180c53c49fb8d8e 0xa2438b49ff8be2) (w 0x280e26083b68513 0x2bda503c4e515ae 0x282635d83cb010e 0x1d66169814d0eb1)))) (q (q (q (w 0x28361678ae91569 0x284609881271161 0xe9416182c71759 0xe541d44a158756) (w 0x285463482c31433 0xa8c15680c8942b 0xb7401d82fe953b 0xa8c131825f84be)) (q (w 0xb8c1d583a506f2 0x2a8e40b83cc953f 0x12561838495030d 0x2aa625a84b316c1) (w 0x178a556c7331531 0x1c6c17f8469050a 0x2af634b869d0e32 0x1c7438d827f1635))) (q (q (w 0x7c40fb87f29597 0x2a7e1b88a9e95e7 0xc0401d828503cd 0x1c7438d86a305fe) (w 0xb7412f830095ff 0xb1c161826284bf 0x195c0fa85da858f 0x7d417d4b078b56)) (q (w 0x6d40d9822a962f 0x2c6e29b84389633 0x262454382c711fd 0x2cce16b8314963b) (w 0x2d2e307860714dd 0x2542597c535165d 0x8ca5a6c9eb072e 0x2da60e08b6180ca)))))) (q (q (q (q (q (w 0x1772233c4670135 0xff42134ba583ea 0x2c1e3678b06975b 0x21ea5d7c1f3062d) (w 0x2ece547800f002a 0x2ef62d586570bb1 0x284c5e3c63f0b69 0x2f261d783b513fa)) (q (w 0xce41c78251101d 0xecc1d784cc979b 0x1f5444a864a979f 0x1ddc3f04bd58c5e) (w 0xe0418947e1857e 0x2f8e135864a97c3 0x207a5f0c2d517c1 0xebc01383cd0eaa))) (q (q (w 0x2fa616d830097cb 0x17725f5c6330b6d 0xa3c1884bf58d22 0xa441894bfb8522) (w 0x6d40d9822e97fb 0x302e02685dc980f 0x304e149828f05f5 0x22f260ac3710609)) (q (w 0x16ac37285b71106 0x24a260dc6af0d8a 0xe8c60ec37106de 0x30ae1b88be89843) (w 0x1b92605c04b1815 0xd041c746858d0a 0x318e2d585b4987b 0x16ea633c3711725)))) (q (q (q (w 0x30422ddc45508b6 0x18f438b4c118d8a 0x2fae3178bea98db 0x8ba637c03f076d) (w 0x544394c71804a 0x2fda639c00f0032 0x31ba5fbc371131a 0x118c2b54c6f8376)) (q (w 0x544524c7589c2 0x31de5268019001e 0xb7c07f88d31859 0x4ec2804ac5958a) (w 0x1332616c6e10802 0x1b4c58b4c798966 0x31f63c4823098f7 0x7d42dc8ba1045d))) (q (q (w 0x1c044684ba18b56 0x2c5c23c85dc98ff 0x7d436985ab0bea 0x138423183e2962f) (w 0x2c07f8c8189be 0x32163ff88929907 0x2eca3b1c7630f89 0x21125d9ca8f0032)) (q (w 0xabc5cc4c8795ca 0x2b65ab80ad17b2 0x32260df81bb05fd 0x2e92645c90906de) (w 0x5444d4c8d8da6 0x1382647ca830032 0xd4c3b440ff81fe 0x324664283108ed3))))) (q (q (q (q (w 0x16d2649c4c50775 0x191635a83c10c8a 0x27b264ac46507c5 0x325e1d883af0826) (w 0x26a101c2030649 0xb606680cf005a 0x163c64cc4a30b49 0x26bc39889b09937)) (q (w 0x16242d18551193b 0x102c21384a7001e 0xf4377861b1936 0x4bc438807d0296) (w 0x26ac4d481250256 0x67415680b8993f 0x2e62228589033e 0x26ba0cecc9b0031))) (q (q (w 0x26c44d58c290e62 0x21c406e80b9033a 0x5140a480770102 0x2e64d48c9f158e) (w 0x274629808f02f1 0x23e0d280950f2e 0x1d543c8814d0eb5 0x1be41e4843918a6)) (q (w 0x23c427883909aa 0x12c41cd8a0903f6 0x11c4167838901e6 0x265408f899d0cae) (w 0x156c2a889b10b2e 0x1b0436d899f0a6a 0x178c3758b0b159e 0x242c12d81a51852)))) (q (q (q (w 0x26ac4d3899712a6 0x17b41a982e51262 0x1af430d89a50b56 0x15bc377861f1346) (w 0xddc64e408f851a 0x26ac47682cb011e 0x6761d283a904f6 0x6741618c691939)) (q (w 0xe944d589551352 0x3c088419d8752 0x36c12d855b0aa2 0xb2c0a581490302) (w 0x12ac25184a70846 0x9ec0ce85a50b46 0x26a41d286ef0752 0xea20c0c0b905ca))) (q (q (w 0x2a7c4d7419d8566 0x1bbc30f89b10e62 0x264c4d589551352 0x16405d41818302) (w 0x67e24582ad0177 0x26a05dc48b0175 0x9f401a846b02fe 0x67c01ac0cb019e)) (q (w 0x16942d3814b0292 0x102a0bfc4ab0102 0xb2c1d5419f890a 0xe7212dc255068e) (w 0x96e0bf825b161e 0x52413dcaf50221 0x108c25180190296 0x23c2ad85510b4a))))))) (q (q (q (q (q (q (w 0x178c5858993159e 0x26bc6148a9f169e 0xe544d883ab0e62 0x23b412d82530546) (w 0x604377861f02fe 0x25544d489ab0172 0x2e639a89aa811f 0x6064d6817f9362)) (q (w 0xde4165408f811e 0x96e1b883ab0546 0x1f41a3c1070295 0x122e2ad84e488d7) (w 0x1d6e08880110109 0x23b656381450292 0xe5c18e8c690749 0x2c3c0c04a09825a))) (q (q (w 0x2ac25280348303 0x21c412d801500e6 0xdc407d8107074a 0x15444aa89a905c6) (w 0x195c4d5425b8abe 0x21141858b3b0bbe 0x269455b83eb181a 0x1b044d885ed133e)) (q (w 0x1bac3778b0b0dae 0xcc435f80f3135a 0x158c485825b1326 0x2654047899b0a6a) (w 0xdfc42a425b8302 0xb1c3eb88e30752 0xda432b88570eae 0xfac4d58b81095a)))) (q (q (q (w 0x15bc240871b0a0e 0x17b44cf8461134a 0x169c2d186971362 0x1bbc5858acf0dae) (w 0x266c4aa89a90dd6 0xeac15183fa8617 0xcc44c98371074a 0x26a412d830b135a)) (q (w 0x6044ca808f12aa 0x96e2df8288811f 0x2b3c5ee869708c2 0xcc44d686eb0dde) (w 0x156c2d3821d1326 0x6044ca808f133a 0x606465814a811f 0x235426a868b0e25))) (q (q (w 0x16d44428883109a 0x26ac0478c9c8617 0x162c02b8408811f 0x26aa46ac4ff0a02) (w 0x1ce44d54acf8c1a 0x1baa64fc9b1193b 0x6343754ca18d36 0x268c30189aa9947)) (q (w 0x329e03c814a994b 0xddc1d28b370e31 0x1dc1dd4b379712 0x32ae30f86ec9953) (w 0x1022656c41f0a01 0x131428084ff090a 0x4ac0a44caf8db2 0x27ea659c0731963))))) (q (q (q (q (w 0x327c4d04cb5823e 0x79a65cc08f196f 0x52a65dc03f0b86 0xf3a029c14500a6) (w 0x79a65ec745102e 0x33061818cbf91a6 0xaae15586df0425 0xe92661c3771215)) (q (w 0x300c3b84cc586ee 0x134c17585b8998f 0xbae35d8aef154a 0x14025c5c6bb1715) (w 0x1b445504cc9897a 0xd9c1638b889997 0x16ac35a8bc686cf 0x333625e84dc978f))) (q (q (w 0x2d5a667c6cd10a1 0x234c65d436786ce 0x33461e18b2a9977 0x2f5a669c3d709b9) (w 0x21425ebcaa71676 0xe4432a4cd58b06 0x20b420c4b939726 0x33662ad871c99af)) (q (w 0xeaa66dc1690325 0x2ca42694cdd9596 0x4ee09d8cc899bf 0x33262d585ef0b6d) (w 0x147628c851d09a1 0x33860da81b70625 0xeac1d2834b0ca9 0x339655588b699c7)))) (q (q (q (w 0x137a355c5af0d55 0x168a673c4dd007a 0x33ae2938ce98a5a 0x27e25aac07b16a9) (w 0x1adc5e74ced8b46 0xb7c6374cef8a82 0xeb2637c3070602 0x125c5054cf181ba)) (q (w 0x339c6784cf38826 0x14be293852f09be 0x2f3e35b854b179d 0xddc4da88b51221) (w 0x33bc509871b1622 0x14145b7885315de 0x14bc4f885a313f2 0xec458589f5142e))) (q (q (w 0x149c29685310766 0x33be59182f28a5f 0x33c267ac7411415 0x33d46764cf18212) (w 0x14b4293852f141e 0xecc1d88abe8a5f 0x33b60ed8306957f 0x57c00780970305)) (q (w 0x3a04bca05075a 0x163456185a1094e 0x128c2d04183825e 0x40404b45a18b16) (w 0x28141d6818302be 0x184c4cb41838b42 0xec4032807b082e 0x3c1d64cf7875e)))))) (q (q (q (q (q (w 0xd2c1d24cf98032 0x33f60b0834919f7 0xc1a67fc0dd02fa 0x162c64c4ce399c6) (w 0x284c39d8a0a9933 0x340e67e85631a03 0x340c682c0e10289 0x33d44fc4cff99fe)) (q (w 0x58267fccff1a07 0x2f4a683c34906de 0x34261808c6f0d52 0x33c46828cf11a0e) (w 0x33fe2978cfe9a0b 0x1c72142c28503c9 0x44c0a24d0786ee 0x3436032814a9a17))) (q (q (w 0x52a687c083028d 0x33da688c3ad00fa 0xeb468889ed0a26 0x33de0a2814b01c2) (w 0x2e921a1c6dd0685 0x1c6a5d2c3b50762 0x309c00c4d1186ee 0x27e44f681830b42)) (q (w 0x14bc50285110a26 0x38404b418399fe 0x168c0a2858b0b1a 0x134c0738cf513f2) (w 0x14bc1d783b30306 0x33c4589409799fe 0x4bc0af418399fe 0x3741d68101158e)))) (q (q (q (w 0x25c425883119ee 0x25e297818313e2 0x139422e848119f1 0x340c50285a70b46) (w 0x20c467b418399e2 0x168c2b784ed10ae 0xeb628483b30762 0xeb42b780e715c5)) (q (w 0x340c1d783b10b46 0x25c4fa818313e2 0x33fc4e886c90a5e 0x27c468289b4812f) (w 0x14bc04b86b10d66 0x60e1eb84e0812f 0x216a1d6c37f0629 0x186c500451191ea))) (q (q (w 0xed41d78b7691eb 0x2f0e5e1888696ef 0x1bc457286cf142d 0x1baa678c3b50766) (w 0x58c59b8cf78d2e 0x28144b083a50696 0x25c507852f06ee 0x2cde25285a4812f)) (q (w 0x138267fc761110d 0x25c67e4d058d36 0xa8c59a40978a5e 0x28144b083a50756) (w 0x1fa4179452f99f6 0x3740a24b3595ca 0x138204bc09701c2 0x137a06ec4df08c6))))) (q (q (q (q (w 0x1ec0a540e198ea 0x1b4c3008ba498eb 0x33f6073814699f7 0x2f22689c5f91415) (w 0xea268ac9fd0d6a 0x282a68bc2b306fe 0x284c50b8d198e62 0x20f204bc0971a37)) (q (w 0xed41d982cf0d72 0x2e9268ec6f30d9e 0x52259ecbc9167a 0x100c27e405780ae) (w 0x157c0af80150272 0x2e0a09cc0110ac6 0x27e45028b8386e2 0xf8c23287169a3f))) (q (q (w 0x156c3758bdd0d2e 0x3362690c40d17bb 0x540b0864f0692 0x168c082858f0a5a) (w 0x1ffc18b811f126e 0x7d45d280511126 0x28146908621132e 0xb3c36a80090022)) (q (w 0x27e42ad8d1f136a 0x33665008a0b0bf2 0xd240bd8ce902c1 0x336437386970e36) (w 0x33664fc855b0022 0x122c34d85bf0dcd 0x33640c789131566 0x1c6a245c9f90ab6)))) (q (q (q (w 0x134c0bd884519e2 0xebc1d980e70222 0x26d44f886bf059e 0xec46328b8082f7) (w 0x1d40a545bf8a0e 0x215c3eb8cfb132e 0x24008817b0b7e 0x347c4f8850713f2)) (q (w 0x303408981a282f7 0x2cc1a580f30b1e 0x57c0b08911002a 0x14d429385630abe) (w 0x122c4f886bf02f6 0x445028d1f136a 0x68a0bdc9f91402 0x2cc1a5848b8256))) (q (q (w 0x14b424085968167 0x346a2dfc5a30b4e 0x27e20bdc9f502f6 0xc044da45bf8b7e) (w 0x13dc50b87571a3a 0x5425185a50ade 0x158c0be85611426 0x58c0af834f0692)) (q (w 0x28141d885bf0a4e 0x27e436a80110766 0x24dc08f817b13da 0x17b4377417d93ea) (w 0x30a46758014869f 0x281468c8a131936 0x27e40bd89ed02fa 0x274404b8b0b155e)))))))) (q (q (q (q (q (q (q (w 0x265c35a8b3c82f7 0x187c31289fd1416 0x285a0beca130bda 0x1dc658417b82f6) (w 0x2e92559c0970b7f 0x13dc42b87d7069e 0x47c1d883b30aee 0x2b644cb4b3d8daa)) (q (w 0x27d45598937167a 0x2abc50089d11616 0x2dbc50b4ab382f6 0x142c1d983b1167b) (w 0xebc1d88cf299b3 0x336442b88311a26 0x27d455989ed0a16 0x5ec5578a011616))) (q (q (w 0x2ace03a824482f7 0x14c6381853102c1 0xe825dbc105176d 0xd7c1794cd995a2) (w 0x33ae03b814899d3 0x283a678c6a10e35 0x1b92679c17b19ea 0x14b42454cf58c26)) (q (w 0x5840ae83990162 0x156c38d834918d2 0x33cc4fc8a0512c2 0x57604b80110a62) (w 0x157c0b080b30029 0x2afc49b85a30a4e 0x2b8c422856f154e 0xecc50283b109a6)))) (q (q (q (w 0x142400886c9075e 0xdc467140b38d62 0x2cc07380f3136a 0x5744f88911140a) (w 0x27440bd8a0f012e 0x285a059ccf313f2 0x14bc38e415d8e6a 0x27e4059856306ee)) (q (w 0x16340af40b399e6 0x314438e415f8a5a 0x542b183490733 0x16342c5815f02c6) (w 0x57e0088a050a5a 0x2d0c50281390b45 0x25c05989f502be 0x20da04bccf313f2))) (q (q (w 0xb3c17940b3859e 0x283c04b8d008273 0xf5c272409782f6 0x182c372415f8216) (w 0x5467c41638666 0xd2615483a882f7 0x1b240b1448b8482 0x5ee502817a82c7)) (q (w 0x1b920aec15d1415 0x60a293c6b10a12 0x16bc2e5452f8982 0x182e03281488a63) (w 0x5ea4b0ccef09a5 0x1c5a502c5870b16 0x117423084dd0d42 0x1b6403b840a957f))))) (q (q (q (q (w 0x5f4374842b084a 0x10963358a010da6 0x23e0288ad9011d 0x141c2768add179d) (w 0x1bac4f689f50d82 0x284c48884251616 0x157c2b0846313e2 0x10ec1d983b10ab2)) (q (w 0x27442d385a50ade 0x2e92212c15d141e 0x1bac5074ae38da6 0x1bcc5724b4382ba) (w 0x5743778a0e974b 0x47c2c7893699e7 0x15bc29284f702f6 0x2c2c4fa85a50b4e))) (q (q (w 0x195c2ec88910eae 0xecc1d886d3142e 0x57450789d1076a 0x109667985ed084a) (w 0x1094679caaf1401 0x1096505815d141e 0x34520bec17d11e9 0x33ec0f68a0117da)) (q (w 0x1f3c5528b3b0462 0x105441a882f105a 0x23cc30882bd00da 0x129423f8a0b13da) (w 0xebc1d8817b0946 0x23d63828051091e 0x2f3a5f6c17d0ddd 0x33ec283888b15de)))) (q (q (q (w 0x27c44888bed13da 0x27d4500854f0aa6 0x1b0436c86d70a66 0x25c4e886970d36) (w 0x2d0c382815d141e 0x57450789d111ea 0xbe433c4553884a 0x184415e865719f6)) (q (w 0x129450589ed11e6 0x14cc31e817b0946 0x123c04b89d10e2e 0x33ec0368c7c812f) (w 0x27b44798611057a 0x5ec25184a51416 0x28040fa80970aa2 0x1a5c34d86d7142e))) (q (q (w 0x27442a98a131686 0x144212815d141e 0x16d43378a0a812f 0x1aac37389fd0bda) (w 0x1a34500872d0dae 0xc540fa82cd0d02 0x1ffc55288e30622 0x13dc42d88530eae)) (q (w 0x285c49b811f0712 0x1b54294852b0b12 0x281424089f502f6 0xec402880970ade) (w 0x27441da83af0766 0x25e212815d141e 0x27f44da86bd1791 0x634310810b17ba)))))) (q (q (q (q (q (w 0x1944f886ef0296 0x20cc64b84150a0e 0x17644458891154a 0xebc1d8840d0bf2) (w 0x1b644fa86c1076a 0x1b5c5008a170cae 0x5ec56c89ec82f7 0x25c4cb8425091e)) (q (w 0x282c0ae8a0f1686 0x283c0bd86ea812f 0x129c4f6848f02ba 0x5ee21280971416) (w 0x20b459d8cfb19e5 0x265c308806d082a 0x27441d783b102f6 0x27b4247815d141e))) (q (q (w 0x12a44798a0b094e 0x2e9a04bc425012e 0x2c2c4fa417b84f2 0x103424b8c970a16) (w 0x20c42f6809713f2 0x265c5718a0085f3 0xbe44f686250c36 0xbe62f689d10fae)) (q (w 0x2af21d7c6bd16ed 0x14a6375842586e2 0x222c55283af136a 0x27f43698ae302fa) (w 0x186c30f89971402 0x5f62f689d10c4a 0x2c2c4fa850b1679 0xbe442b817d13da)))) (q (q (q (w 0x25c4fc83b30762 0x40c0a2417d8dde 0x5f60be8a0a85f3 0x13f403b8481084d) (w 0x25c68143af8266 0x61204bc17d141e 0x42c589417d8206 0x14ce1eb8ccc8a57)) (q (w 0x171a261c4c309fd 0xa1635285cb050a 0x14ba2a9c20b0485 0x4c4675452f81fa) (w 0x5760ae8a0e8d57 0x31b2373c8b90dc9 0x20da479c5b50a6a 0x2c3c04b48f585ce))) (q (q (w 0x156c26e415d82ba 0x24de08583029223 0x265e019803d0295 0x26d60ed80fb0605) (w 0x1b9a4e8c0830291 0x792373c335154a 0x56c1a849fd8506 0x294c2838a4082b7)) (q (w 0x6443b4351945a 0x280651d8015001e 0x13f427f84051925 0xa9c2e244ff8dba) (w 0x171616e82fe854f 0xb0457d4a0583b6 0xf426d83e49427 0x179c36e840687cb))))) (q (q (q (q (w 0x86c20b44078bca 0x10e22f3c66d07d6 0x23ba571c45b0a32 0x3d43aa48ef8b5e) (w 0x129c00a4afb81da 0x183453c4b138946 0x3c6474b3d8bfa 0x4b405b4b439506)) (q (w 0x16628b832300b2 0x2de01d802f047d 0x138228bc8c705e5 0x23ba463c69b01fa) (w 0xddc38c48ef8c32 0x15641e84b778d3e 0x4845d781d087a3 0x2d043e987510f62))) (q (q (w 0xc5c02784f29793 0x230445b87ff154e 0x11cc1fb4bcf8242 0x1ff43ab8c5a88e7) (w 0x2f7636a8ab5023e 0x194160822912a5 0xe940a082b306e6 0x25f40d881b51712)) (q (w 0x3cc48380e70366 0x6dc0da83170226 0x8a636a8ce106fe 0x13ba444c4b11111) (w 0x2b9e1f5866d15ce 0x5da5f6c53510a1 0xe541014177820e 0x316e39f89828407)))) (q (q (q (w 0x6d436883eb0bb9 0x18fc2db4c6d8372 0x323e09a850098fb 0x274a649c6570bb5) (w 0xf0c2dc410f821e 0x263a4e9c1b90366 0xaf458c4c978e6e 0x263c39a8982999b)) (q (w 0x33e65878cf3930e 0x20a24f7c10713dd 0x301267dc0fb020e 0x183c4c1420f841e) (w 0x325c4b84c0592a6 0x325e64b89869a03 0x52403a80730595 0x33ec1bc82a30266))) (q (q (w 0xdc417183ab074a 0x156c2954d038362 0x1fec3eb85da8a57 0x176c32b89829a27) (w 0x34562f681b9036a 0x182a5c1c97d1705 0xc5c6038d198226 0x149c46087ff0f9e)) (q (w 0x254c10e833312d2 0x25b436a81b7036a 0x261c67c895b1a06 0x1714509421d9706) (w 0x6c41b883ab0472 0x17162f6821d12fa 0x301e2af85e30e31 0x284c1fd834d140a))))))) (q (q (q (q (q (w 0xeac1d283790582 0x25f40d8821d06e2 0xdac67d8c6e843b 0x261c301898287f7) (w 0xfea637c21d1706 0x90c2e58207041a 0x25944bc80830b5e 0x76c4c1860d0bee)) (q (w 0x25f40d88c6f12ea 0x8742e28b83130e 0x2e0c4c3821d180a 0x5400c8828840f) (w 0x345c58c421d801e 0x1ffc3e783fb99c2 0x20a60ef8ba68b8b 0xeac1d2837915a1))) (q (q (w 0x2e0e1b8897d0362 0x2e0c4968389131d 0x1baa602ccf912b6 0x25e2637c61f157a) (w 0x31bc4b28c6d155e 0x301418d87fb0fae 0xdc45c1892d023e 0x256c0db81b50daa)) (q (w 0x2e0e37785ed19f2 0x2e0c602cb0b12d9 0x31be25e81829707 0x81c4b88b83192d) (w 0x256c36a8c04840f 0x11941f04b8399f2 0x263c68a897899f7 0x2cec37586d70dde)))) (q (q (q (w 0x17b45d889789a07 0x340c43e85b71992 0x6e40d986b50c7e 0x23a4056892c9a07) (w 0x1f3c18b8ccd023e 0x14463688930ffe 0x187c4a9897912ca 0x6dc0da86210c2a)) (q (w 0x17b45c1897d0362 0x256c585896d0dde 0x340c4ba48e999f2 0x2e0c103898b11d2) (w 0x316c4c548e99306 0x23a64748971040e 0x25b60dc81b51925 0x261c103873b1315))) (q (q (w 0x42c5df420791d2 0x2b162608ac491d3 0x260a5c1c3651409 0xacc1d54207840e) (w 0x263c398898298b7 0x263c4b689789927 0xcc43724ccd8dae 0xbda68bc5091a07)) (q (w 0xa2c2f14d1b86a6 0xd4c1d1446d88da 0x25944e989749a3b 0x25b44bc861b0c2a) (w 0x2b944c7888b10fa 0x6e40db86f1106e 0x17b410389570d7e 0x24b411482f492db))))) (q (q (q (q (w 0x47c3ff87cf0ec2 0x31b41978bab1126 0x18844bc895307d6 0x6cc0db81b50c2a) (w 0x81c4ab86bf0962 0x241a114c5ed19e6 0x14d4079871b06ee 0x22144268b8b09a6)) (q (w 0x255c35f89d30786 0x8a44ba4907840e 0x260c4b685ed120e 0x324c4c584b119e6) (w 0xdfc1598d1c8453 0x1d846708b1905e2 0x6cc0db87ff0f9e 0x81c4ab832f120f))) (q (q (w 0x224c68a898e92db 0x186c4a9897912da 0x17b411489650c4a 0x33cc10389570d7e) (w 0x33e44ad8cf30dde 0x33344b688928453 0x2b642f6898312a6 0x1c6a4b6c6eb0dde)) (q (w 0x25b44ad49d38ac6 0x1afc2838965161e 0x8a4679820712ae 0x1c640738d1a8453) (w 0x16dc1de863d09c2 0x222c3b08aa50b72 0x1a6c66686bd1126 0x1bac4ba89830d2e)))) (q (q (q (w 0x6dc19789530c42 0x81c4ab81b90366 0x3414375496d8bda 0x16e407383bd1633) (w 0x222c3b08aa505ea 0x25e435e866d1126 0x188430e896512ea 0x6cc0db81b50c4a)) (q (w 0x17b410389570372 0x1bbc587895b12da 0x324c4c5822912d2 0x44c0328cfc999b) (w 0x81c483895699c3 0x2c3c4ad896d0bda 0x254c649898b0dde 0x241e1148969199a))) (q (w 0x1fbc5558ba907f5 0x138407382f50fd2 0x221c2dc83bd1942 0x6e40d981b7120e) (w 0x254c114896912da 0x262c587895b199a 0x1af437785ed1926 0xdcc20712ae))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,124521868339641412000743429),(22,62871669684270893469147278),(26,8154397711225463095432),(40,15099961385),(41,1212551),(43,13355892871),(44,927845989125062799),(48,16643973207),(71,136904298799161),(72,123709488234655),(74,3547423),(75,1491011),(78,3189150858733221330172583010611119795462086660),(80,314292731255246468189317730161955249549109068986220561),(86,1053941829479948433),(89,1032478869355459468289500438581),(91,792726454291046533),(92,92367500550184),(93,1004398385019674767),(99,846786653983331405525146026057),(108,130869245464505973024653331),(110,117112082899092),(111,103366240837765),(112,76170591758968490734878868),(127,959382182505652371),(134,14429905059),(135,959366238378991749),(155,102763306749625409194074141),(156,93091568025198314727579668),(157,9076766475296261464199),(159,2150183033198643116711202311913476),(167,15436062822),(170,1270082716897075218),(173,75564874335441879278280851),(174,67),(175,1031445275242733749),(177,113643491678314068152082473),(179,103669226351082535891025928),(185,959382179284066437),(187,125906229543045),(189,9335097462319832506541),(190,990895284262510746),(191,11275280424),(192,1026920232789541012),(193,1031441426750709908),(197,123709958086813),(198,16577634437),(199,1139534415078768788),(206,1556529),(207,1035950524204638342),(208,12080619572),(220,1121461185180000291),(232,10773348923201055662084),(233,10773348927599370608644),(241,609137228241178122638452768916),(242,810742502202318980),(243,1026915284316102788),(244,1026919682362613892),(245,1026919682631049348),(254,10846928735012546469894),(255,10847144907794660253702),(256,10847144912193109417990),(257,1107986125593895081),(259,1482787),(263,74357719601440902503391407),(264,819750800968704134),(265,1035923583082487942),(266,1035927981531652230),(270,1053962173398220835),(272,100616455315606),(274,109959283810345),(275,9297978755151536250903),(276,64877025206307),(278,14362320982),(296,14794766160564486242338),(301,76473782530143369633038533),(303,1026924081684324520),(306,9335115476717939490980),(315,130870204740245898366582796),(317,4340960596770880803947945057755282),(322,70126147096801536703266948),(324,1139548159980830924),(335,126941269622481847775969294),(339,16040706225),(341,9113515823514512384134),(344,1139531664621740180),(355,1053944579265675409),(364,14905230450026009223186),(368,8634116662475879710870),(369,139100368945300),(372,15100272733),(373,69288118900981029514072215501398286389),(375,11363464596172608667668),(380,12147990678),(381,108203214782563847118823462),(389,170160459457165872263389095287473587060756),(392,11437260579666835849238),(396,819742001116930071),(398,12282355862),(399,1040435979809628310),(401,104465886920854),(405,1107989974220185750),(417,1040449725517078678),(418,128150638163960843855085594),(419,12147818629),(420,11812593831),(423,2039913),(424,9298122900031526633561),(435,1053931383918141585),(437,9335106447525834768546),(441,1053946228331790493),(444,139100369068205),(445,125352446599209),(446,16912425073),(460,1139534415548489916),(461,21103725755664602793293956060455157782),(470,93698798207825464135139350),(471,7933032307332180639879),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(486,11953868503918762827780),(487,11953940561512800755716),(488,1013427028241260745),(490,8486322015906839584791),(496,954875284611965060),(497,1026932878649892996),(498,1026942224767164565),(507,12027736546106405347334),(511,9298185943824139460677),(515,589329584920792348176835461254),(516,1035941177416278150),(517,1035945575865442438),(530,139104798671029),(540,15053020595190753755202),(542,923326993851793540),(545,932334193106534532),(548,986377388634980484),(550,119860593524899),(563,887303695062114436),(565,13490364549),(566,15906668685),(569,12027736547755672788998),(579,16040648878),(580,7896021713497137275014),(581,1044931882318635172),(586,68916889132202542184505492),(609,1108007568822427798),(615,12544200349672429617172),(619,139104998891581),(631,12617996333166656798742),(634,12148162717),(638,122060220711062),(639,8523395679379461947524),(641,113945538557683450266664980),(648,103669742742809814099181590),(651,28135200106132086874089517689335148245979349696516),(654,102762974739760578751537172),(656,3449173),(657,16040902830),(659,113643491687322916607402040),(660,139104932888757),(661,1139534415213011125),(663,125908377215123),(664,1044962122512498852),(665,1031445275377049801),(681,8560329682331811217544),(694,13490167941),(720,1013430876867518665),(726,1751956336851836994),(733,107598678058756989990314020),(735,13490184327),(736,76473782512126769952628914),(738,130870573873290154879557667),(753,130307430383788),(755,487338849888236706186831970438570788069413),(773,1228809),(788,138554371571884),(796,13429788191944442740780),(802,107599010100150317097787465),(804,13429734148748914294828),(805,13429788193594314162220),(806,13503584177088541343790),(809,16712007863),(810,1053947328648847525),(815,13503584176538181550126),(817,2576140873485644109582156943425570),(818,13503521126143398363182),(819,11363739315200122454036),(820,83021987299382),(821,16711999689),(822,13208332683068834390054),(834,113643491678315717419753528),(842,128150638416193211930918962),(853,13490380935),(854,102763306898245296610058260),(883,883925762409758934943249375273),(895,14905536733288342437946),(930,14351864145614343290884),(931,160632552899383761503378287184471839129619),(932,14499438098204019703812),(933,13422796872),(934,14647012050793696116740),(935,126033025614159698469126149),(936,14942159955973048942596),(937,3318039),(938,15089733908562725355524),(939,3514711),(940,1022563257384520706310814203923),(941,4300366066397728973297321344311428),(942,2089320948503085798942478038278166),(943,3514653),(944,3547445),(945,89767095817241578590060582),(947,3252489),(948,139104999022653),(951,3350799),(952,103366958043230825345597513),(953,3547409),(954,129660319644891343849947155),(955,14352044302795457003554),(956,126941195826498353548787724),(957,14757656497436332810258),(959,3252501),(961,3318037),(962,14462490564662384541702),(964,2941225),(967,3416349),(970,1134989028035821620),(971,3547421),(972,3383583),(974,102763306749625409193877524),(976,3514655),(977,128150822743997068924469279),(981,3350817),(983,3219749),(984,3252517),(985,3285285),(987,3350821),(988,3186983),(990,3252519),(991,3285287),(993,3350823),(996,314471832406338143370275766292),(997,819754096684113961),(999,3547433),(1000,124826092160020613624643610),(1001,14610298719827390726178),(1002,14352044320389790793794),(1003,3481959),(1004,15089914065743839068194),(1005,14499618272979467206722),(1006,14794766178158820032578),(1007,14942340130748496445506),(1008,277330607474187983474303189008),(1010,1787985133870800962),(1011,1837524729771876418),(1013,2531625),(1014,3449141),(1017,2150098843603384418178676142686212),(1018,2548009),(1020,15771607153),(1023,3547447),(1024,1769970735361318978),(1025,2474681780119004701627357191184404),(1026,1819510331262394434),(1030,3187007),(1032,3350847),(1033,129202415255684),(1034,3187015),(1036,3252549),(1037,3285317),(1038,3318085),(1040,3252551),(1042,3285319),(1043,3318087),(1044,9335097462319832539309),(1048,3481929),(1049,3514697),(1051,126035018231867610875183154),(1052,130568490055422470280331314),(1053,2941269),(1054,129359564235807841105625138),(1055,14757962780698666025018),(1056,15053110685878018850874),(1059,888879335660382870523494055958),(1060,309521885785468468857410125844),(1062,3514709),(1064,2393611563733162676467502080507924),(1066,7748766872050519959116362566647870),(1068,17282053251296826546201529867038933014),(1070,116556622078036),(1071,2576145825245727513675354702397462),(1077,80273342496875),(1080,756685010740740136),(1081,1026900988382969956),(1082,900800198816596040),(1083,954843394345042004),(1084,1134987379439861884),(1085,80273342496894),(1087,1135024764445753439),(1088,117656268021846),(1089,3481957),(1092,2353014560200310521600771635838998),(1094,3449191),(1095,231981141728482844655400983932343267865469223761395716),(1101,80273342496880),(1104,15771623549),(1105,125352849416292),(1106,963850593599782998),(1107,819735405523927094),(1109,109959686627400),(1110,1035908187637710950),(1111,1008886589873487968),(1112,810728206269186100),(1113,657604719426961424),(1114,38386973832974677473402909),(1117,59156893081821415007425470384019152916),(1121,881448370804924729786653646889),(1122,1032473428561865710277509947433),(1123,135803981824147),(1124,28135200106132086874089517689335148249828580032518),(1125,8412530547011919970441),(1127,3416445),(1128,1117012568181407864),(1129,99517749108884),(1130,609136020865038158979241525385),(1132,945824577910340335370110746686),(1133,887309742778802308),(1140,117111478722729),(1141,1116993323036344440),(1142,64080447947945132453707920),(1143,1040457421293019305),(1145,7221164292122016912313637610954820),(1146,8458066897759923964227587458506773),(1160,1139534415078768836),(1161,1139536065151541396),(1179,117110136520868),(1180,711649014467035166),(1199,32519705015408352836630375904680141983094006906914),(1200,19275591001400993670946697155134767124),(1201,8486403092793753395252),(1206,626472924107815499709374980131),(1216,122407650373614628820762655),(1227,1613957),(1228,1035926878865449012),(1242,1031423832416919699),(1243,1026930674659663941),(1256,13490266262),(1257,1139548159779242141),(1271,100617462030469),(1273,125352782274665),(1275,1026930674324349033),(1277,12618117933655130808342),(1278,810740302977540228),(1279,126451958227045),(1280,981901280825409620),(1281,7859263343234412232836),(1282,1031427681311695017),(1283,66498779207020607806947460),(1284,1139539360867434655),(1286,2352974934330993490893130210467860),(1288,824257697989820468),(1289,1053944579265732770),(1290,1139539360867434641),(1292,12282364079),(1358,860283745827127432),(1359,9335106468966311461026),(1360,103367511432038939215175702),(1361,14315051745353585434628),(1362,3416421),(1363,3383639),(1364,2150145892881844370974053398265860),(1365,3383607),(1366,136347831435361),(1367,2040039),(1368,12617996333166656643094),(1369,1044931881915957383),(1370,93694961032856553415680031),(1371,102762974726247580644745236),(1372,8456740985),(1373,3383679),(1374,1139546510713127093),(1375,1139531666299691213),(1376,103366367693365725098336287),(1377,1013428127551529110),(1378,7859218298442448388243),(1379,1228933),(1380,16711999717),(1381,76473192157747075364536482),(1382,139104798736604),(1383,756671264898752552),(1384,1053947327709200543),(1385,115461676610744119624187966),(1386,108203214782563847118823494),(1387,120960574963893),(1388,16711753897),(1389,810713908456620072),(1390,2810197),(1391,1121526062204829820),(1392,103668968123693699798007840),(1393,123314455468334038047637570),(1394,124826092412252981700476978),(1395,255046176938117856474140295190),(1396,93998262389909286474366996),(1397,1121496374115369014),(1398,711634716654370846),(1399,3416405),(1400,8707894651363880632489),(1401,17614360195764927671581866039235985412),(1402,963870386419851397),(1403,19275672131039408277628379748389519372),(1404,135802303979668),(1405,123615801299355078483943430),(1406,93696104703966975552249871),(1407,9335079442970970595496),(1408,1116974629257904180),(1409,81922072674356),(1410,81921133150260),(1411,886403455692537632955302338601),(1412,2150158270771006118241827568320546),(1413,2040023),(1414,109959216545864),(1415,2039991),(1416,139104999932085),(1417,8634089656273023344775),(1418,855784545856962695),(1419,13208332683068297371689),(1420,136903493451924),(1421,1010191112170177323790292844610),(1422,1116994974048518160),(1423,3416373),(1424,1116972980930379896),(1425,2793781),(1426,103065206019002957306298388),(1427,19275591001400993670928681107156402196),(1428,103065206253218178899132484),(1429,19275915559573569796066474858350149652),(1430,127554691555464),(1431,139100838273117),(1432,139100503318690),(1433,93696104730989123407626259),(1434,20273120547284908781218140492195577876),(1435,123709957988497),(1436,1013428126947205270),(1437,3383655),(1438,126451958227017),(1439,1107986124788383795),(1440,14905446625006743552034),(1441,119860593524848),(1442,118207634505758),(1443,954846142989500446),(1444,12752117927),(1445,1117018059497611305),(1446,105011816611870),(1447,16979984541),(1448,15906341037),(1449,93393356740225405496377380),(1450,11342684293),(1451,1053945677770645649),(1452,8560320698775009566884),(1453,3449175),(1454,3449143),(1455,59489889687644719326815724927050891286),(1456,89465565527763906139070500),(1457,14610298737421724516418),(1458,76170960756909156876255428),(1459,93091568025198314727579684),(1460,89466598694077210393182249),(1461,100617461989524),(1462,12617900199),(1463,103367843486943064869191750),(1464,103064763441275221303656456),(1465,99517748903997),(1466,93696104730989123407880230),(1467,139104060465309),(1468,3088727),(1469,732891939054749636707565772838),(1470,732894659137843769623208861734),(1471,102762273731957281459183645),(1472,103366625961301253502320695),(1473,125906632220841),(1474,103669742715787666243502102),(1475,17281748995341499459412008397556727816),(1476,1053939080700879005),(1477,102762421323925919114084425),(1478,103065538357668497993728060),(1479,56498437090246746967971529794016018452),(1480,8412616116498780954676),(1481,8633936517391273337009),(1482,130870057148278909912268808),(1483,70730683680981960566825122),(1484,1053946228801650850),(1485,3481969),(1486,812122821652252239999162458182),(1487,2924873),(1488,19275915564526235909572324747032952840),(1489,19275915527383199544317861489042161672),(1490,1022576860456714378504642904114),(1491,9335097462319832473764),(1492,3481897),(1493,1785067471473744751977227037753366),(1494,7674777890300112208007),(1495,767558489734897463723628347399),(1496,16712007911),(1497,119860593524862),(1498,936859236700323909),(1499,139102516822173),(1500,1228821),(1501,130870573684138420438614038),(1502,886403455877045606638934597702),(1503,13490266260),(1504,1024097),(1505,107900466575600955592851492),(1506,118211795779732),(1507,107599010140684363347304516),(1508,15567935720982009210482244548329138907371337647330653942988804),(1509,2576083923407838528698169916964895),(1510,311992928758700115104102629406),(1511,7646760601025529233889616695017479),(1512,115457101777677044224344126),(1513,117112082825397),(1514,307042983687519092713074475052),(1515,8376927353406708660923870835425302),(1516,1053946778557366417),(1517,841837009925958029095454613524),(1518,1906761930002459846718472539512863),(1519,1139547610291863733),(1520,93696437024585678647124006),(1521,13429788193594314162225),(1522,207996898847158477818943389702),(1523,17613853160286055090968586459025743899),(1524,103366375415956),(1525,13134604256868827963428),(1526,4482704711318607666511923858554900),(1527,136901277958196),(1528,1116958684661604383),(1529,2810153),(1530,108203214755541697383784486),(1531,103915996954748),(1532,102762421305909871135719444),(1533,11437233557518913232918),(1534,767558489734897463724165423142),(1535,15772082296),(1536,1035944471051493460),(1537,108203214755541698256355366),(1538,16710811683),(1539,76473782489606575007170732),(1540,11208409223),(1541,108203214755541699262603271),(1542,287233222348656069942127542292),(1543,12148162693),(1544,108203325436006141721624614),(1545,108203214755541699464142895),(1546,1139510223473770644),(1547,373892954513397325449948373012),(1548,940872213290279999756806357052),(1549,299614134341578315137754267684),(1550,103915996545052),(1551,963880278937100359),(1552,855783446814883868),(1553,3449189),(1554,138549404885105),(1555,123709823754441),(1556,139103322087625),(1557,139100503318676),(1558,968389382095954055),(1559,100064081944630),(1560,12214804534),(1561,1126029664986824828),(1562,1134986279256465449),(1563,138555109138552),(1564,16913465464),(1565,1117021912418426921),(1566,11732696752056516853790),(1567,136347831435377),(1568,855771350442295391),(1569,954842291477291049),(1570,1135043454063018097),(1571,124807187701924),(1572,16644022392),(1573,135252212596911),(1574,16040575151),(1575,118211795779765),(1576,130307229188301),(1577,25942836127355921462632720756362311845709443399697),(1578,516157),(1579,1053939081371992223),(1580,79173293318185),(1581,1540145),(1582,138549404885113),(1583,98964167598132),(1584,12080586804),(1585,107598678076773038438522948),(1586,15101296735),(1587,139100503318692),(1588,1139539361270186146),(1589,1135006070667681844),(1590,13208337187767973388323),(1591,1031442526463664276),(1592,732891937394475107831146151941),(1593,8634103167071704154212),(1594,11342610565),(1595,981902380337037398),(1596,102762974726249779869425732),(1597,108202919607636520111366185),(1598,881451091183207301929778298916),(1599,9335183041156771053688),(1600,8412674679794329354372),(1601,8412674679794329624723),(1602,2941239),(1603,103065427659189656555765810),(1604,12617949347),(1605,12148039708),(1606,108202698242201285109932073),(1607,1108003719927611575),(1608,13245041498890371907606),(1609,1024035),(1610,1067478469435760772),(1611,16643792931),(1612,123709488226505),(1613,123708951306399),(1614,92367500353576),(1615,11275083816),(1616,2040019),(1617,16711852165),(1618,1026913082138239016),(1619,9933299845),(1620,7785431311700773118084),(1621,136905708314825),(1622,74357535057427424991166601),(1623,75264118741668453634171014),(1624,10671423623),(1625,10671497351),(1626,103367622112502831582208031),(1627,15033761832),(1628,11274756136),(1629,70427197824966591354544276),(1630,2028429149014349121198275170451460),(1631,68915450241121649538793604),(1632,8412530547011919970436),(1633,1139514620848177180),(1634,16980099229),(1635,487341176321185540725606491530273262977062),(1636,107598678099293235598630948),(1637,103366958029716727928627222),(1638,1121489223867359267),(1639,2576153250166027710283027342082068),(1640,19275915559573569796066474858685693972),(1641,1031445275242807497),(1642,21103888044648668034536139977004335124),(1643,124523196739434889154707464),(1644,8633922999994583105695),(1645,5801001907481576369783034735730710),(1646,9335106464568734761122),(1647,19275996696640531701773557191911440404),(1648,1543675913),(1649,1053945679045681300),(1650,3088695),(1651,120960574963845),(1652,762608847411554062319732629524),(1653,13490110599),(1654,1031427680908943508),(1655,103065206037019005284663316),(1656,139102986592444),(1658,930967483902603376592316465193),(1659,2056441),(1661,1067469673342738564),(1662,10067443733),(1663,2924853),(1664,15033376803),(1665,930967483902603385389416112181),(1667,139104060407965),(1668,959370086870843526),(1669,1212439),(1670,1212425),(1671,110512261218452),(1672,139104999932061),(1673,93998336402091954316001318),(1675,7626485628130126933109549048455221),(1676,188425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2379550,get4 s2379550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2379550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259463685c51125 0x25d430a861f12f2 0x25b466689530372 0x1bbc2f68b0f12b6) (w 0x8a44b48c931316 0x163c2c4821c8373 0x156c2d385a3157e 0x47c4968d0112fa)) (q (w 0x25a40db81b5062e 0x261c649898b0452 0x33c40c741b58372 0x39c1a98d010ab6) (w 0x1fdc58f866705e2 0x25a40d981b7036a 0x1acc649898b0452 0x81c4ab81b9130e))) (q (q (w 0x6d60dc8c968367 0x6de2d184810b4d 0x12fc3808cd30511 0x2afc24084ad0b2e) (w 0x28542d18a090b4e 0x6c62ad897d0362 0x262c27381b512e2 0x256c11489691926)) (q (w 0x1be441b41b38366 0x83e36f820e836b 0xcc44ad81b11a01 0x25a40dc89870366) (w 0x255c649898b0452 0x263a0d8c4e7040e 0x6c660281b10d9a 0x2cba0d9c35318b5)))) (q (q (q (w 0x1cd44c741b986a6 0x6c64c181b1130e 0xbc2103c55f0731 0xd4c1d5421d86a6) (w 0xe661da88048453 0x1f9a1fdc3b50fc9 0xed42d64481876a 0xed61da88008b5b)) (q (w 0xf9205dc1990175 0x17c4608419988c6 0x118e363852687cb 0x2afa0b1c6af02c5) (w 0x1b8409d452788be 0x5f61b7817c8277 0x1d622e2c62f15c5 0x17ec583461581d2))) (q (q (w 0x1f962f78bbc8eb3 0x306a3f3c6bd1185 0x5c56248018be2 0x230e0088cae900b) (w 0x281a444c5071111 0xb0424549078216 0x24b63688bd68917 0x22ea4a9c6d5179d)) (q (w 0x17d45d048bb8d7a 0x164c222859492af 0x165616f89b48b27 0x1f924adc5f518f5) (w 0x130464147e58d96 0x222635d888892cb 0x13320eac1d518cd 0x19c5548afb1636))))) (q (q (q (q (w 0x104c20b84930922 0x10e24b4c1b101ea 0x16e24b6c5370a7e 0x25c62d581c90d7a) (w 0x1b9e36285f10dce 0x1f9a47ac8f509a5 0x2a944628b8b0372 0xcd437288b915de)) (q (w 0x11b40c349758c12 0x302c3f9446d8e3a 0xbc4148833901a6 0x2dd418b822b05ea) (w 0xb3c3ff87cf0ec2 0x1fce0d881f50da6 0x1fcc115826905e1 0x7d416787cf0ec2))) (q (q (w 0xa743b1822a8fe7 0x7d436985f51826 0x34c3a8476392b6 0x16e418b80271816) (w 0x2c7c5528aab05ea 0xb3c35e87c70f8a 0x1b4c2d58309012e 0x6c40fa85f50392)) (q (w 0x1fcc00f82f492f3 0xc2404b82cf0ec2 0x1bd425a88388fe7 0x19cc5f18751079a) (w 0x257c010841108ae 0x1fcc44385b90b6e 0x25e4117822b008e 0x2d043bb881d112a)))) (q (q (q (w 0x2c5c18480970d7a 0x1b4c0fa85f50bba 0x72416787630b56 0x1d8e0d8895b0c62) (w 0x12ee37e84bb1071 0x1bdc1e68aa91071 0x115c5b18bd51032 0x12cc55143cd8362)) (q (w 0x1bf425d88390e8a 0x19cc1358763079a 0x16e42db841108ae 0x25c35e87f3110e) (w 0x256c3188b170612 0x177411780470456 0x16ac36981f50bea 0x13d44e743cd8362))) (q (q (w 0x2b92259c69d1256 0x2dc426644bb8902 0x12c428383c30ce7 0x20660d88cbc8fe7) (w 0xd4c2688b2305dd 0x225638b87190a6a 0x20c444185e70b71 0x2e2c422884b1676)) (q (w 0x1aec2d585070962 0x2f4c65d89368bcf 0x42c375869b0d3a 0x134c57d896c92f3) (w 0x25f60d886bf1716 0x1af417a8cff0b71 0xce419d83129307 0xfc2e183e28677)))))) (q (q (q (q (q (w 0x1d41dd45c381ba 0x6ec35480311196 0x262e1f585d8930f 0x1cbc54a498f8b56) (w 0x31ca1bec37d1526 0x158c23649b594d6 0x1d0454a4a0786ee 0x4cc094887a9547)) (q (w 0x2b166728314957f 0x4600880090221 0x2b8e3ed88670b09 0x13ca583ca17151a) (w 0x16d258bc6d107d6 0x1a3c33f83c10c82 0x10e429c84cc8cff 0x6c43aa88191637))) (q (q (w 0x46416b83169647 0x1d143be80f6965f 0x11d420c4b718362 0x74a5d0c3e91702) (w 0xae42504bbd84ce 0x41c65344a18576 0x4a407d8144979f 0x27ec5bc846297ab)) (q (w 0x42c65f893693f7 0x2f5e1a4823e96f3 0x138a602c10b18e9 0x10f422483b70ad6) (w 0x15e42bb8a5489c7 0x24fc2ba89508af3 0x1d0454945798af2 0x304e3a08a829823)))) (q (q (q (w 0x306e36186c913d5 0x28a2636c73f152d 0x18264fb8a6d0c12 0x138a4fbc73d1821) (w 0x261e0dd810b130e 0x2992608c205047d 0x16544b24c738e5e 0x320e39a8a5e98f7)) (q (w 0xf8a649c72f14c5 0x1aa406e84e1177e 0x325e0858ced0602 0x42c11dc23b0295) (w 0x9145598986994f 0x76c1b78371180a 0x32be11b814a930f 0x9144c3808312c9))) (q (q (w 0x25960858caf03b6 0x329c4b282350295 0x8d66028c970216 0x1d45098c1104c5) (w 0xb7c07084e30896 0x8d418181bf0d52 0xdb41b8836506de 0x386602810b192e)) (q (w 0x8d624e84991451 0x126608c812116e1 0x16dc22b86431611 0xc4224ec1b10b72) (w 0xfda271c389023e 0x274465c49659056 0x15fc584498780a2 0x3a602c1b10af6))))) (q (q (q (q (w 0x1c5a608c4a9094a 0x27264bc2890ca2 0x6c45f3409d8362 0x2860d880a097cf) (w 0x198a629c1b118a5 0x6c446446638362 0x2bce0d88af29193 0x1d124afc1b112bd)) (q (w 0x6c400347458362 0x1d260d88748800f 0x1d52554c1b11551 0x6c43a647558362) (w 0x1d460d887508e9b 0x1f625a0c1b11681 0x6c43e947d98362 0x1dde0d887768fa7))) (q (q (w 0x2c22128c1b104a1 0x6c43f04b098362 0x2f960d88be48fc3 0x145a5e6c1b11799) (w 0x6c457d45178362 0x6c60d88bc895f7 0x3e607c81011641 0x7f25e4c7511681)) (q (w 0x34c60587510f82 0x302e1f785dc83fb 0x16bc10586190bc9 0x329e03f823e8417) (w 0x1ed2657c7450ec9 0x222a0e8c1d10ea2 0x16ac4c783c305d6 0x16ac66842eb8da2)))) (q (q (q (w 0x32f636b8a7e9977 0x640078015115d 0x1d5421c4cbf94ba 0x334619a8cf4999b) (w 0x2cec18b86910bb5 0x230445b8ce58ffe 0x33ce0e482f499e3 0x902364c6c91a05)) (q (w 0x13b267ac2450062 0x1b1453f4cf98a1e 0x6f45cb46c58d86 0x13fc20484fc972f) (w 0x15fc1f48cf89a03 0x2bec24046c38d86 0x1e1267cc3eb07da 0x10142f447858e92))) (q (q (w 0x2d8a106c6dd041a 0x33322f4c5730ae2 0x265c1f04d03877e 0x2a0c39d8c3287c3) (w 0x265e1cf86370c76 0x34565578d05950e 0x22e43b08aef171d 0x140c3724b8f9182)) (q (w 0x18dc31d87188a07 0x42c0298d089a37 0x2d8c41083f69a13 0x37e06f83469a3b) (w 0x51418080e31025 0x32cc16540e380a6 0xbfc1ce88130472 0x38c34e86db01f6))))))) (q (q (q (q (q (q (w 0x97412b86ef0dd6 0x34141cf80df04c2 0x38e39a8a8e81bf 0x36e0a480db0295) (w 0x2dd412bc7f50461 0x8f44d4832f03ea 0x1b4c2f682b300ca 0x7d412b8314868f)) (q (w 0x1fd636982cf065e 0xe72682c5351819 0x52406d88130256 0x98412e8309068e) (w 0x271c68a8a7706fe 0x265c54386ef01be 0x49c098881284c3 0x347e58789e2873b))) (q (q (w 0x9864cb8a8704c2 0x2a0c39a86eb150d 0x9845638321151e 0x152c31f830a8643) (w 0x30cc185c6bf06be 0x289c4da83c30b56 0x110431d8ad90c42 0x17b431b844b088e)) (q (w 0x26d60718a86932f 0x4241218a3b132e 0x248c0a580e70076 0xe7c5aa807b1506) (w 0x984004825d042a 0x29dc19080df138e 0x33a454549979a2a 0x248c51d8d1b0d7e)))) (q (q (q (w 0x52c07381010212 0xc543fb8b1f068e 0x44c36982cf065e 0xf42e74347958e) (w 0x7040e4814b14d6 0x17fc3fa822b00ca 0x2ea41a386ef150e 0xcbc0fa83150ff6)) (q (w 0xb3c36989971352 0x2b1c089832113c6 0xdfc31b82b304c2 0x271c68a8a77073e) (w 0x2d4c17a40df81be 0x986167832f03ea 0x2a0a190c1f516e9 0xc944f143478e6a))) (q (q (w 0x204a192c1ed03ea 0xe7e06d81490266 0x1bba3fac9b51505 0x1a444c548138c3e) (w 0x1d8459d82f31317 0x3cc268884f108a 0x289c35f84b10a0e 0xd4c2ad88131476)) (q (w 0x18dc38b85351a36 0x1ce465f49978c76 0x112c2238441136b 0x2d4c028899696a7) (w 0x248c32b86cb0bf6 0x32fe5858c769867 0xddc1b889c71866 0x11044508a8b1a36))))) (q (q (q (q (w 0x2a0c4d4844b088e 0x1fd65478a6b0fea 0x30ec0fa83890621 0x4bc09a894913c6) (w 0x7d41184c338226 0xb6c1924c3b8666 0x30ec4f143258dc2 0x8c40e489c7064a)) (q (w 0x982192c5f50466 0x41c4f189c70392 0x52c1cf813501ce 0x17d415980650292) (w 0x9863fa86af1352 0x39c4e381c905dd 0xe940a2835317ee 0x1cbc028825d1866))) (q (q (w 0x1f1c3e28b1f1556 0x29740288261064a 0x26a406f82b31826 0x111c2258c77151e) (w 0x9863fa86e30882 0xbc41c082730ec5 0x2c7c36582cf0642 0x16dc3e28b3b1556)) (q (w 0x16ac0e487c7154a 0x2f0c2db43258bea 0x111c2258cbe873f 0x9861308a870882) (w 0x37c1d288a117ed 0x346a5e1ca8f04ba 0x304e12e8a8b17ee 0xfac17a84b917c9)))) (q (q (q (w 0x27ec2778ab109e2 0x44c09689490b06 0x8ac0f681f70646 0x22dc3e78761154e) (w 0x1b9440084571182 0x17d406f82b30dce 0x1af41308a8f0d96 0x26a419a87f50392)) (q (w 0x52a25ccbc3138e 0xc8c1ce807d0212 0x289c51d86ab0426 0x97425c850f0a12) (w 0x2ffc13085d101be 0x976192822a81bf 0x37c4f181f5065e 0x2f0c4e386bd0392))) (q (q (w 0x26a43fa85f50566 0x38c54140df951e 0x28ec2ad8b5281c7 0x305c51342618d7e) (w 0x1bbc11e86250292 0x1c5c29a8a3b01e6 0x304c4e3863b0c6e 0x293468d83771246)) (q (w 0x2a2c0718a871616 0x156c4da40df81be 0x111c220826101be 0x1c5c5418a8f0896) (w 0x304c4e3863b0c6e 0x2a3c54187311516 0x9863f582f081bf 0x1af40e482cf0466)))))) (q (q (q (q (q (w 0x11063aa8964873b 0x29dc0718aaf150d 0xd1c54340df81be 0xd1e0288cb881c7) (w 0x842223c0fd0289 0x174604444b80ba 0x12e616d8b7880bb 0x2dc429d854916c5)) (q (w 0x12f4488450f8e9a 0x1fd602f840a8dcf 0x252613682730b6d 0x7d40e486bd04b9) (w 0xfac663425d8bea 0x26d6657806e92cb 0x2a1e1fa812116bd 0x2cec558cbf50625))) (q (q (w 0x1a7417f4b5f8ffe 0x2a9c59d896496f3 0x2f0e32d8b0892cb 0x2f965bd878905f5) (w 0x289a5fac7391505 0xc8455b89a915b2 0x1fa43f88aab109a 0x28ec1bf80f305e6)) (q (w 0x2fd452e855b0752 0x248c29a80df0d7a 0xddc1a98aaf14ee 0x1b0431d86370e2e) (w 0xb3c36c8a4d151e 0x271c37586db13c6 0x2d4a06fcd1b06e2 0x17b45418657132e)))) (q (q (q (w 0x37c53549978dde 0x1b645478a4d132e 0x2abc53b86eb0d82 0xddc1b88923138e) (w 0x228454740df9a36 0x37e06f8a8b1143 0x304c4e3832f1a3d 0x2fd454749239352)) (q (w 0x12c428382ea932f 0x2a3c5268a3b0cae 0x1c5c4e38b0b0ab6 0x18dc31d8a8b1826) (w 0x2abc53b80df0bda 0x289c3108a6b1506 0x265c52e86ef0c4a 0x37c4918a830ff2))) (q (q (w 0x2e7c20940df9142 0x4140a242eb8b6a 0x18ee0e082328c6f 0x190632186411611) (w 0x5223fccb3b0eb1 0x1af417848a180e6 0x72463e49238392 0xbca4cbc6b90b56)) (q (w 0xf2c2dc49a986a6 0xfd41f241cb8396 0x15fc21c41f783ee 0xf061e0841287cb) (w 0x38a4e3c5631a0d 0x176a06fca8f01be 0x4843a640e38d12 0x11c027823093c7))))) (q (q (q (q (w 0x11dc2794a2787ee 0x293640c84cc9477 0x10e41e7851918f1 0xf3c58d4a5d903e) (w 0x146c5724a6b903e 0x1f74431854c94ef 0x2a2e219854c9507 0x27aa547c3c90999)) (q (w 0xc7e5a68a7f063e 0x253c36f83970655 0x80258dca7d13d2 0x2d4e1178233051e) (w 0x16042798113063d 0x8ba5cfc4770afe 0xdc457f404f809e 0x74c12582d895ff))) (q (q (w 0x8c4124820097eb 0x8065a98bbd03a6 0x253a5ffc3710755 0x2b92110c9e90442) (w 0x1ed410046ff8dfe 0x30263a487510f76 0x7d461d8bbd045d 0x304e3a884410f6a)) (q (w 0x30ce1178bbd0461 0x31e601084111031 0x202a63ec2990461 0xb62128c36304a2) (w 0x2db419642d98ea2 0x1c6c1d386971596 0xbe4495432d81be 0x3ec03b887885f3)))) (q (q (q (w 0xffc23581450292 0x27ec08983a795fe 0x1252405cc610b62 0x24ac24ac10306de) (w 0x1ab43978b6d939e 0x16c426885351016 0x118c45c8aef09a6 0x202e35885090962)) (q (w 0x2d8c3d687bd0401 0xc346194c618faa 0x1f0c1004caf95ca 0x1f0e2d684810f5a) (w 0x2b942eb860b1865 0x12c41f8813f0a36 0x11541e7881f0f6e 0x2b9428d8c60997f))) (q (q (w 0x318660480d70f86 0x12043da851b195d 0x2b944138398995f 0x331e219851b07ee) (w 0x7d440c8029045d 0x3332674cc7907d6 0x30ca683c3c507d2 0x207c57287b70bae)) (q (w 0x4fc1e780d70a36 0x345602684551032 0x1cd41bf8c211391 0x1b1c28d853b0e5a) (w 0x2fdc18e89e89843 0x346e4e483ab06e2 0xa411982b30e6a 0x44c3588d151a3f)))))))) (q (q (q (q (q (q (q (w 0xfac4fd88c10f9e 0x22dc55384ed07e2 0x12c4363850908c6 0x92c124838c9a2b) (w 0x1cb4159822b03a6 0x1edc2eb85d31842 0x205c40f8ae5101a 0xf3c06b81170a36)) (q (w 0x34540108c79027e 0x1f3c35883eb07e2 0x13422a8abb1182 0x118c45b8aa709da) (w 0x27ec25886c70a12 0x1ee43db8200871b 0x347c1e78817103e 0xf141f48c608ba7))) (q (q (w 0x12c436386b10ba6 0x23043e78113116e 0x182c026845508c6 0x2a9c2768113071a) (w 0x1b1c2848463116e 0xdf21c6c9fb0962 0x11e439686f11622 0xc3c1868cc71a3a)) (q (w 0x1b1c40c8029045e 0x33a463c85351576 0x174e22a804d0232 0x341c3aa8751195d) (w 0x33a463c84b1078a 0x175e22a804d0232 0x174c3dcc7351391 0x1f3c358838d0bae)))) (q (q (q (w 0x22dc55384ed1182 0x12c4363850908c6 0x1a5c588438d93f6 0x27ac16d83291536) (w 0xfac18f45d3939e 0x207408b83cf139e 0x2ef43d687b50e8a 0x574118822f0052)) (q (w 0xc7a406c04d0226 0x35c08b89cf197e 0x2034010841118f2 0x44c0ae85d303da) (w 0xc7e02684550a6a 0xacc4e78bff1535 0x31e440c80290466 0xe3418f81190bae))) (q (q (w 0x23043e7815d0d62 0x2a9c276804d08aa 0x1b1c2848463116e 0x338a18fc9fb0962) (w 0x24ac081817d06de 0x1cbc1c6c9cf01be 0xc7c356831f0a6a 0x22e457784d109a6)) (q (w 0x12c428484630d62 0x1c0c32a431f9016 0x2c445ff82ff074a 0x1e7454485d786e2) (w 0x2b9416684f51242 0xc7c31a8633138a 0x22e457784d10a6a 0x142423188b70d62))))) (q (q (q (q (w 0xc7e06f84b10d8e 0x1e761f881f11611 0x8ca405c33d15c9 0x2992406c02918b6) (w 0x322454f4c219906 0x31861b88c5b81be 0xe441ca81bd04c5 0xc9e06f83270652)) (q (w 0x3084657c7371545 0xc7e18f8051197f 0x3c429d85491999 0x31c600f8c70998f) (w 0x338e00f80250465 0x2b92037c0c500dd 0x27ea68ac6350c66 0xc7c68fc0e71a16))) (q (q (w 0x1992691c2e51a43 0x10cc37c872d0e6a 0x349e1df84389a4b 0x34a61b88c8905c5) (w 0x50215ac2b50fa5 0x1cbc5444d2b80ca 0x1446948c929a5b 0xb9418f80e71a46)) (q (w 0x70c13482ee9927 0x34be13582329a47 0x341c12683811a49 0x227440c8ce9111e) (w 0x199c3aa81c90386 0x1f3c3ff82cf0232 0x13455d88c10ec2 0x1b1c45b8aa709da)))) (q (q (q (w 0x1344269845513f6 0x2bbc25885090d62 0x2b92692c4631172 0xefc6838cf90df2) (w 0x34c607684b10786 0x302601383c31811 0x1992699c0e71a15 0xc4c39681f508f2)) (q (w 0x9341c082d50df6 0x34de64987b89a6b 0x22ec17782730c95 0x71c69242738392) (w 0x31f2692c6670c97 0x1f4c1c5872d0526 0x146c0e18ae505a2 0xfac6838b530902))) (q (q (w 0x1cd4139881918f2 0x2a9446087610f9e 0x134426984551576 0x1d3445c8aef0d62) (w 0x1d243dd87551132 0x22dc55384ed009a 0x12c4363850908c6 0x1cd4540429393f6)) (q (w 0x574149878498fb 0x22dc55384ed009a 0x12c4363850908c6 0x1a8c193429393f6) (w 0x194438d89e50d2e 0xe9269cc71d14da 0x1cd469c4d3b872e 0xbcc0e48d3d86a6)))))) (q (q (q (q (q (w 0x44c14982d305ea 0x1c14460876113f6 0x142435884d10a6a 0x31f445c8aef0962) (w 0x34f41774c7d88c6 0x44c63e81c70796 0x134c4fd88c10ec2 0x142435884d10a6a)) (q (w 0x118c45c8aef0962 0x199c68a864a98fb 0x1b1c3588c7d059e 0x1d8445b815d0962) (w 0x2f8a325c4631182 0x2d4c11988010e6a 0x14241e4814100ca 0x226423188c10f9e))) (q (q (w 0x1f9c0dc88c497c7 0x1ac40e48be3099a 0x2a9457785090962 0x6e638284631172) (w 0x24941bb85631a71 0x1eec0dc80f30e6a 0x2bec07680f50e92 0x2a9c276804d01ce)) (q (w 0x1b1c2848463116e 0x6e64fd81130962 0x1f9e20883eb16a5 0x6e60ae81b90c95) (w 0x8cc062c0c51369 0x5741348271118b 0xe0437d872c84e3 0x11e423d827106c6)))) (q (q (q (w 0x1d3440484730882 0xf0c4ba4be382ba 0x7241e682f117c6 0x31f616787050d62) (w 0x2940e1827105e1 0xc841c383810fa6 0xf3c21684510882 0x1db457d881f1a62)) (q (w 0x57407680f50e9a 0x207e25882cf1a2a 0x223a69ac7351a69 0x1c6a69cc2cf0386) (w 0x7d42408ae50de2 0xd4c1b182690456 0x14d469a8d3905e2 0x345463e881f099a))) (q (q (w 0x6e465a82cf035a 0x20ac44e87a91012 0x3d40768afb0e9a 0x574358864b01e6) (w 0x1dcc3b087cf0ffe 0x2cec45c8aef1182 0x2a9c276804d1576 0x1b1c2848463116e)) (q (w 0x34dc38289fb0962 0x192e0e48d388373 0x31aa0dcc1b91905 0xa4a635c1b91926) (w 0x34ec4a742938e5e 0x8c263ec72f13d2 0xc8c15981ed0c16 0x27a44a783970742))))) (q (q (q (q (w 0xbcc1a98c7c8743 0xd8a305c2d3022e 0x1e743978c7d8a76 0x1ddc3de880716a6) (w 0xb441478d230fa6 0xbd4177822f0466 0x1d843e781c70042 0x2a9c276804d1182)) (q (w 0x11544fd86c7116e 0x142435884d109a6 0x118c45c8aef0962 0x34dc30582929a6f) (w 0x1d844fd815d0d62 0x34cc2318d2d1182 0x1d84692429393f6 0x18a305c4631182))) (q (q (w 0x55c0498879014e 0x240429a8185030e 0x2f8c208806d099a 0x8ac03281ed03ea) (w 0x6b41b182690466 0xd4c397894f1252 0x202469a864b05e2 0x1d34415889d0f52)) (q (w 0x39c07980f515f6 0x32d416781190c16 0x6e46358d2d0526 0x2aec27683e7009a) (w 0x1d843b98aef154e 0x22dc08987ff0f9e 0x118c4fd88c11172 0x142425886c70d62)))) (q (q (q (w 0xcd44df409382ba 0x24e649809300a2 0x1f4c3ce87bd16a5 0x1cdc04940a7845e) (w 0x8c414c86788127 0x2d043a18157856e 0x14e4572863905a2 0x341c20783990a36)) (q (w 0x70c63c881907d6 0x12c436386b10392 0x2e6c46087cf116e 0x115419a8463117a) (w 0x1d5447388990ea2 0x5b40b481948373 0x2d041b18297052a 0x9cc4a4867716fa))) (q (q (w 0xb4438888191176 0xbd417787e70d22 0x226440487bb0372 0x1d543a687490ea2) (w 0x2543e7815d0f0a 0x115455288c10ec2 0x22e457784d109a6 0x2a9c276804d0d62)) (q (w 0x1b1c2848463116e 0x65619a89fb0962 0x26444f58b4d0659 0x1c441d0871b0d46) (w 0xb4c08b82f306a6 0x6e629a8113066a 0x1ddc053880718f9 0xb443888d23051e))))))) (q (q (q (q (q (q (w 0xbd4177822f0466 0x5740ca81c70042 0x13b40dc804d08aa 0x134c36388b7154e) (w 0x142445c8aef09a2 0x23043e787610962 0x1ac419a89fb08c6 0xfa41e7404d951a)) (q (w 0x218443187d51036 0xe62053c4550a9a 0x6561f483eb0fbe 0xfa40ca87df0dfd) (w 0x24c026831e8373 0x297c25585a6809b 0x19e2139c8fd1452 0x93420d865f0446))) (q (q (w 0x1534420845b08a6 0x2b94383851b0e86 0x12c41f483eb19f2 0x239c44e886501e6) (w 0xe62111c2e70996 0x1c1c5358ae507e2 0x243a149c4b10a8e 0xadc3e9429586ee)) (q (w 0x14e45b142978576 0xae415a42b78a8e 0x287c2b18914856b 0x18e40ab87d28577) (w 0x2b9437a86fd0e86 0x103c67c83bf16c6 0x70c25883e90822 0x196c33c415785ce)))) (q (q (q (w 0x347a18fc2970fa6 0x8ba196c04d066a 0x1f4c15a828f136a 0x3022147c15d0e9a) (w 0x1c4a1d0c3eb0822 0x174a1acc6f706b2 0x347c026440f83da 0x30ac6398a6288b7)) (q (w 0x116c02889db137e 0x13602680e7065a 0x8c2196c42d1515 0xa3c11540c5818a) (w 0x31222dc15d15e6 0xe6453b40c582ba 0x134c0e484551a0e 0x3454284866709a2))) (q (q (w 0x1ac436384b1059e 0x86c20d453987d6 0x7bc3e9460b96ea 0x115440c46398456) (w 0x293237fc4d109a6 0x1104388c42d065a 0x88e0e482228eef 0x146c3f3c33d1081)) (q (w 0x33e44ba8a9a9037 0x88c178881b15ca 0x57428484cb056e 0x22fc41988c10ec2) (w 0xb3c68a88bd1736 0x12c41998463116e 0x88e1f486b10d8e 0x7bc134833d0fa5))))) (q (q (q (q (w 0x8bc11982f115ca 0x2e2c20881570732 0xfac29c8223099a 0x23043b087cf0a12) (w 0x22f45cd88b915de 0x118c45b82cf1a2a 0x1ac436384b10666 0x239c44c87510e9a)) (q (w 0x1bfa0abc15d0eaa 0x88e35886670392 0xdfc0ce8d2b1875 0xa4c19684410642) (w 0xb3c68a87cf0ffe 0x1d4435886c7116e 0x3cc073875510ca 0x22e457781570446))) (q (q (w 0xccc23188c10ec2 0x724258850902ba 0x218e38a85cc8527 0x934052819d0189) (w 0x1b1c68a8743063e 0x6b43b6875511ce 0xdfc0ae874d0f52 0x176c14e81b0833b)) (q (w 0x67438986890dee 0x116422081f50642 0x2064216845108ae 0x70c1768293099a) (w 0x1ffc08f81130392 0x2cec46787730f9e 0xb3c68a88bd1736 0x3cc35886c7116e)))) (q (q (q (w 0x22e457781570446 0xccc23188c10ec2 0x14240ae81190242 0xa5c115419d8962) (w 0x7d43bb42938676 0x21943a687430526 0xe62149c75511ce 0xd5c1ae8ae508b6)) (q (w 0xb3c68a82930e12 0x24aa149c15d0ea2 0x24aa18fca9b08da 0xc7c5328a9b0ac6) (w 0x18e218fc5b106a6 0x9c418f8357051e 0xf34220847308f6 0x6b40ce82f10526))) (q (q (w 0x55c11180e701e6 0x1d543a6882b0f52 0x47c08c815d0a12 0x1d843e787ff0242) (w 0x22e457788c10ee6 0x22dc1678d151676 0x1b1c258833308c6 0x71c33341578d62)) (q (w 0xd04305419d81ea 0x146c2a6884108a6 0x88e07988650996 0x7bc5ba82910461) (w 0xefc21c86fd0362 0x70c11184cd0822 0x88e1f482cf0962 0x133413484110465)))))) (q (q (q (q (q (w 0xbc419e881b06c6 0x3cc16784b10446 0x1bd469384cc8447 0x33e45728223056e) (w 0x202425882cf1a2a 0x2194388422387d2 0xa6c05242918eaa 0xa6e0ae88c48527)) (q (w 0x23043b0819d02ad 0x2b920abc33308c6 0x11ee18983578682 0x2a9c27681571a41) (w 0x1b1c2848463116e 0x13419989fb0962 0x6bc0ba404d8126 0xc4c19f817482af))) (q (q (w 0x2fc15a82d50676 0x110460981f5136a 0x132c40c842d08b2 0x2fe0ae874d0666) (w 0xb4c0dc880b05e5 0xcfe25881951a0e 0x1360498aa30099 0x24e4e78c2b13d5)) (q (w 0x273c4c882e31535 0x2a6a305c0e70a37 0xfb419f40938126 0xefc1f68d06867f) (w 0x13cc08e8afa8c73 0x12c41df86390872 0x1bf62c0857d01da 0x13cc027c047009d)))) (q (q (q (w 0x15f421c8afb023a 0x8ba388c4b10b02 0x13c279804b008a 0x2794504894a809f) (w 0x68a3a1c0df130a 0x1d0c549405980b2 0x1d0e0268a950b06 0x1db62e6803713f9)) (q (w 0x1d5419f811d09e5 0xbcc0e382d3027e 0x10e455384b105de 0x37c4c88cdc823b) (w 0xd6c584828d1536 0x2a0c08e835306aa 0x115429a815d0b02 0x11c450a8058823b))) (q (q (w 0x27ac4a88b07025a 0x37c2b78b4d1322 0x147422a811d1536 0x2a3425884d109a6) (w 0x24ac2b185a280b3 0x476079856f14ca 0x2a6a3bbc5a314c9 0x1ac43a08059023a)) (q (w 0x22dc02685090d8e 0x22e457788c10ec2 0x1663a1833508c6 0xbba08ec0670831) (w 0x1623d4c1c306b6 0x1d5202cc7430e6a 0xbd41e585c505a6 0x72426884d31176))))) (q (q (q (q (w 0x16043c284f28b8b 0x17141e582d308ee 0x57425884d305ea 0xb4422d45c58392) (w 0x200428f8ae50c86 0x11dc22084390b56 0xf24388878509e6 0x3b407a8beb0786)) (q (w 0x2bbc55285c515f6 0x57435887611172 0x22dc55381c9009e 0xcd423188c10f9e) (w 0x116e36384b10a12 0x16ec28c85e90a99 0x1d34432845b099a 0x3cc07a80ed15f6))) (q (q (w 0x7245f5804f0b8a 0x1b1c358874300b2 0x1340ae85090962 0x2bbc46087610f9e) (w 0x22dc55388b9154a 0x1d1202cc33508c6 0x29c43084f30232 0x1dd2053c4550a9a)) (q (w 0x177c1cc445b8232 0x10e40f78ae508fa 0x192c0d8883f0a72 0x1c3a886ff0eaa) (w 0x22fc1aa816908b6 0x34540ce8b3b0ffe 0x14744a986c7116e 0x134c22a82cf05e6)))) (q (q (q (w 0x12c428486b109a2 0x199c0e188b915de 0xcd423188c10ec2 0xcfc08c84f282d3) (w 0x15d42f4813f0e9a 0x11540b480a70ae6 0x2bbc26884d30a3a 0x1d840ce8aa71172)) (q (w 0x1b1c45b8d151182 0x118c16789530d62 0x29e19a84b10a12 0xc5c0b4c1f50881) (w 0x160437e84f30363 0x3b416784b1023e 0x177c14e864c867f 0x33e41cc81f50642))) (q (q (w 0x10bc28f8a5d15ca 0xb3c68a8b3b0866 0x210222dc89d0962 0x177c2408ae50682) (w 0x14e61678b3b16ea 0x120417887e715c9 0x106429c81f50436 0x11dc23a847d0522)) (q (w 0xa4643682cf0b0a 0xbc40e085cb14e5 0x177c32d838f0676 0x17440fa83210c5a) (w 0x103467c85a90732 0x147c22d8a5d15ca 0x2cec1488433085e 0x203c3a88afb01e6))))))))) (q (q (q (q (q (q (q (q (w 0xcfc1de80ed000e 0x2a9c25882cf1a2a 0xe0437d87d08677 0xb3c0e182ed111e) (w 0xc8439585de85db 0x294138443383ea 0x2b9419e83630492 0xbc4124c4330902)) (q (w 0x10e41df845105da 0x207c2bd857f02a6 0x2a9c19f81ad0676 0x12c41678d151676) (w 0x201c3d28afb01e6 0x1dac003878b0e8a 0x9c60ae80ed0e92 0x13cc18b822302d1))) (q (q (w 0x2a9c2588291023e 0x1d3457d80f3059e 0x1ca425d416981da 0x88e18b831503ea) (w 0x88c27584130491 0x6b40a982ed05e2 0xcb422981690b06 0x9c426685190a9a)) (q (w 0x1dcc3e787ff0dc6 0x20cc59d88b915de 0x1b1c45b8d15117e 0x2bec43280f30d62) (w 0x1e2c3a288070f4a 0x3b43a4876b000e 0x1d840ce804d014e 0x118c16789531182)))) (q (q (q (w 0x16419a84b10a12 0x13ac0d8415382ba 0x86433c8a9482d3 0xd0432f82f116ea) (w 0x2b94420824d067a 0x6c644e82cf0902 0x177c14e87410c99 0x5a40d881f50642)) (q (w 0x13341df845108ae 0x15d42b885e912da 0x1d3444e81530ae6 0x57405380ed15f6) (w 0x22e457787ff009a 0x67445e8b9b1676 0x22dc68a88c10ec2 0xb3c4a986b10d8e))) (q (q (w 0xcd4258850908c6 0x39c18f40a780b2 0x14642a6415381e6 0x15ec1f241b18b76) (w 0x6c426683c902a6 0x72425882cf1a2a 0x57457d886501e6 0x17a44b68a8e82a7)) (q (w 0x2bec3a681530ae6 0x72433382f101da 0x67468a8953014e 0x1b1c3588059059e) (w 0x1340ae85090962 0x2bbc4608761116e 0xcd423188b9154a 0x29e3978ab880b3))))) (q (q (q (q (w 0x48c279405980b2 0xfb4033841682a7 0x6c60fa85de833b 0x13cc58b84110401) (w 0xf3c3aa80d70403 0x88e33485d28433 0x4c40938bff10f1 0x2ffc4d942499422)) (q (w 0x1cd468d824913d2 0x14d411182330566 0xa4010822f03da 0x1f0440b8219003a) (w 0x1f7c3ea84390f6a 0x1f3c553815d0d8e 0x134c22a851d1182 0x118c45c8aef09a2))) (q (q (w 0x86625885090d62 0xa401087bf16a5 0x35c09187850f0e 0x11f42c084f30bb2) (w 0x574363821908ee 0x1f3c59d8aa70d22 0x22e457784d31182 0x1ac428484b108c6)) (q (w 0x48e3da8bf481af 0xf3c23b84750239 0x13c091881d0fbe 0x115406b80050002) (w 0x20cc26884d30a3a 0x22e445f87cf15de 0x1b1c35884631182 0x2a9c0ae85090962)))) (q (q (q (w 0x4762cd804c81af 0x2a8a10cc131115d 0x1440268c210aea 0x9360288c208493) (w 0x164026824901ad 0x2a0439a8a8c81af 0x118c08e824c8493 0x35c42288b709a2)) (q (w 0x142425886b10492 0x53408b877481af 0xf3c40e87b4822f 0x11402584191866) (w 0x423b847509e6 0x30cc02584f2823b 0x4fc3da83ed00ce 0x9c6000811d0fbe))) (q (q (w 0x8411781ed0445 0x45c3aa801d0052 0xeaa111c15d0b0a 0x37c1b883a51726) (w 0x88c39a89c913ca 0x10e454187db10ce 0x3454419845504e2 0x1b1c0ae88b7154e)) (q (w 0x134c28e84d10a6a 0x1ac428488b915de 0x118c45f88c10f9e 0x16c15542918962) (w 0x4b40d182210656 0x16e4f4894f072e 0x88c2c18291139a 0x1f6c21c8a8310ce)))))) (q (q (q (q (q (w 0x115413885350ade 0x2bbc269851d09a2 0x345445f88331172 0x22dc55386b101ae) (w 0x16423188c10f9e 0x12c4284815d009a 0x103c2ef40d78d8e 0x13cc4e78113173e)) (q (w 0x35c23b847d0afe 0x2a9c59d84d10a6a 0x118c45c88b715de 0x142425886c70d62) (w 0x35e1268059009a 0x2bbc110c59b09a1 0xe92111c4631172 0x2d344e4824d86e2))) (q (q (w 0x15dc2ba8a9b0e82 0x35e02c804d01ae 0x15f42c082711999 0x1ed43e082008523) (w 0x9c409f820181a6 0x160401382911302 0xe8427942ab8afa 0x9c0ae84b10f0a)) (q (w 0x2dac5b4814085db 0xc7e4f58951025a 0xbb2195cd29139d 0xefc13887df0402) (w 0x4fc0ae84b1004e 0x13a100c02702ba 0x35416c8b6b0382 0x39c0ae824f1a2a)))) (q (q (q (w 0x1a7c2e3424f954e 0xcb60758cc685b3 0x24cc19dc12d0289 0x34a4073833f9366) (w 0xd06305858301ce 0xd044f4833b129d 0x134073860b0b06 0x273a06bc0d700b2)) (q (w 0x2d34126433b8aea 0x2a6c2ba85770676 0xb5c08b424d8aea 0x2b9208bc8330522) (w 0x168c4df42918e52 0x134429a856f0677 0x2bbc25885090d62 0xd0619984631172))) (q (q (w 0xc1e28ce907ed 0x2a0c3ed81171046 0x16042798a8d04e2 0x1f3c363811f0b06) (w 0x20cc45b8aa71182 0x134c22a851d117e 0x12c428486b109a2 0xccc23188b915de)) (q (w 0xe8608c8b32822f 0xe821f2c56f0eed 0x13ca148c2d70522 0x8411783f7061a) (w 0x2b943aa8029078a 0x2a9c25883990522 0x8411742d78afe 0x103e59787550052))))) (q (q (q (q (w 0x7d416b86f11621 0x1f6c21c8823081e 0x57425882710fbe 0x175a22dc57f154e) (w 0xf9422d8d15059a 0x1f3c3ff86c70682 0x22fc41988b71182 0x134c22a85350a3a)) (q (w 0x12c428486b109a2 0xccc23188b915de 0x6bc0b8434181be 0x8c11982690572) (w 0x1d5460280290042 0xb5c14886fb02aa 0x103c0f781f50732 0x10e43d388230f16))) (q (q (w 0x2a0c3ef87db0fba 0x2a241388a9b0afe 0x147422a81170682 0x1b1c35884d109a6) (w 0x1ffc0ae85090962 0x2bbc46087970f9e 0x20cc45b8aa71172 0x8e1998463117e)) (q (w 0x45e01386390881 0xcaa0b8c01f0835 0x21fc01180e70b06 0x30ca15cc4e70312) (w 0xb5e0f98047808e 0x4840f9804709e5 0x792023c7af0e92 0x7d41fb43418ca2)))) (q (q (q (w 0x205c16b840f102a 0x10dc52e83cf0f6e 0xefc1fb43e5885e 0xc346958c328883) (w 0x11f6073832a88b7 0x98a25dcd2b1741 0x37c568426381be 0xb8606f82e08a3b)) (q (w 0x2e220f1c0df03c5 0x37c5b2453981be 0x16ee06f8b988b53 0x19521b9c0df06e5) (w 0x37c5ab45c581be 0x175e06f8c568ba7 0xdaa32ac0df18d1 0x37c5ec436b81be))) (q (q (w 0x3e06f800e8cbf 0x2b2a37ec0df153d 0x37c163471181be 0x5606f8014858f) (w 0x2b200cc0df0031 0x37c1b340ad81be 0x1d0e06f8a1486cf 0x284a3bac0df1725)) (q (w 0x37c589478781be 0x1efe06f8c108f4b 0x2e5a3e8c0df19b1 0x25fc17140df81be) (w 0xad413387e08fbb 0x289c16a87b117f6 0x18e44a9804f05ae 0x12c40238823022e))))))) (q (q (q (q (q (q (w 0x2a9c46087cf0ffe 0x1f7a3f3c027116e 0xa441cc88270882 0x27243ee87e7000a) (w 0x1ffc45b815d0962 0x15fc2bd80e71182 0x1ec414b439989d6 0x254c16b8a2705aa)) (q (w 0x11c08b86391046 0x2a9c46087cf0962 0xe6214bc027116e 0x118c011847d0e6a) (w 0x1ac436385090666 0x35c23e802285af 0x85c02680590e0a 0x5c622981708733))) (q (q (w 0xac2220c5350675 0x39c2b7844106e2 0x14d402680590046 0x118c45c8aef099a) (w 0x85c38280d70666 0xac628486b10962 0x2dc2220c2d515c9 0x6741968a8302e2)) (q (w 0x2f8415a417182ba 0x5743a689b5043e 0xad41348156833b 0x2b9437d8155051e) (w 0x2ef40ce8c33061a 0x1eb4003878b0e9a 0x9da0abc15d0e8a 0x2945a0829b02d6)))) (q (q (q (w 0x1ca418981ef0436 0x1f3c3ff8ae50df6 0x5ae0ae87510ee6 0xc3411581c11829) (w 0x30c0d7421b859a 0x7bc13680a502ea 0x5541198231111e 0x86c572816b0df6)) (q (w 0xefc22b845902ae 0x1ac43ee843908a2 0x1e5c3e787ff0666 0x1d5426580e70ee6) (w 0x9c06980070f16 0x1e9c24087b902ba 0x126402387550ed6 0xb5c27980d30242))) (q (q (w 0x1b1c25882b1004e 0x23043e7815d0a12 0xccc23188b7154e 0x16406b82b90046) (w 0xe642bf857b0e0a 0x6c2061c217009a 0xb340b483130e56 0x8ac0e08371060a)) (q (w 0x1f7421c83bf033a 0xe642bf857b01ce 0x1d143d68c33081e 0x22dc5538b3b150e) (w 0x1ffc597815d0a12 0x9c06181f50d8e 0x1f3c02680590046 0x35c19984631182))))) (q (q (q (q (w 0x1643dc82170e0a 0x27120abc2170732 0x31c45b8832d0fba 0x2cbc5438157099a) (w 0xe642bf80c303ea 0x1ac4258802301ce 0x16402685090d8e 0x23043e787ff02ba)) (q (w 0x2cec55388b915de 0x35c1998463116e 0x11ea061c2170e0a 0x86c572415785aa) (w 0x26d40ab8841056a 0x1d343aa87051866 0x55e0ae87450f5a 0x6ac4da82bf0465))) (q (q (w 0x92c19e81d302ea 0xc34572884102aa 0x1d54382815703de 0x1d143d680070f16) (w 0xefc22c874102ba 0x45c240843909e6 0x1ffc3588b710eaa 0x15d42b985770f2e)) (q (w 0x39c02680c30ae2 0x9c02387e30996 0x23043e788b7154e 0x1c1406b833308c6) (w 0x142410b815d00b2 0x1f9a003c6c70962 0x1c09084f3052e 0x16428486c70962)))) (q (q (q (w 0x118c45b8aa702ba 0x15cc38280d70666 0x85c02680c30ae2 0x1340618575151a) (w 0x30f45724007842e 0x20ac1da8811022f 0xd5c0dc41559046 0x5541fb83bf032a)) (q (w 0xe842798d1503de 0x1408c80d5165e 0x1ac425889cf000e 0x57402c85090d8e) (w 0x22dc55388c10ffe 0x1c1406b833308c6 0x15c42ba85730aee 0x1e10b804d0186))) (q (q (w 0x1934348829d0625 0x5560fa81b10bba 0x2fc18882930189 0x6ac3a0815509d6) (w 0x11441df8459136a 0x15dc3b987970872 0x30c2b885750ae6 0x103c44e8b71009a)) (q (w 0x30cc25880470ed6 0x2cec54387450f5a 0x2cbc28488b7154e 0x1640ae86c70ffe) (w 0x23043e7802703ea 0x1c1406b833308c6 0x33a40d84047842e 0x2a1c02384310c62)))))) (q (q (q (q (q (w 0x1b1c00381f5165e 0x1f3c3ff815d0a12 0x22dc59d8aa71182 0x1c1406b833308c6) (w 0x31c407b4007842e 0x166c2664047965e 0x1ac42588007017f 0x118c45c8aef0a12)) (q (w 0x30c38280d70666 0x12c41108217009a 0x22e457785090d62 0x1c1406b833308c6) (w 0x1e10b804d0186 0x16a2061c2d51015 0x113c1df8a2d0c2e 0xe82062c5af077a))) (q (q (w 0x1d540f780d5022e 0x45e4088027081e 0x10e42f483fb04e2 0x15c42ba85730aee) (w 0x31453e4155954e 0x316003873d14e2 0x5520abc73d1511 0x142436384b1018a)) (q (w 0x85c0ae8059009a 0x23043e787ff116e 0x118c0ab88bf1066 0x35a062c6b1000e) (w 0x85c06281558e7a 0x3141998154818b 0x2bbc05f40c5842e 0x35c19984631172)))) (q (q (q (w 0x1ac425880c50e7a 0x2fe10b804d0a12 0x234c19381270431 0x296416d86df02ee) (w 0x1444ed8a57137e 0x19241ac877a818b 0x1e0c44c8ae501ee 0x1edc3d982670b5a)) (q (w 0x30cc11887ad0f6a 0xfb403384f30096 0x19e553804f000a 0x20742d6812315c9) (w 0x9c03383cf102e 0x19e553804f000a 0x19c31a851f0401 0x1ac4258811d0e76))) (q (q (w 0x16402685090d8e 0x23043e7821701ae 0x22dc55388b9119e 0x132c23188bf1066) (w 0x2b9420887c280cf 0xbb406980d509e6 0x142436386b10962 0x23043e7821700b2)) (q (w 0x9c23188b7154e 0x205c2d68ae48247 0x48c59183cf01aa 0x1ac425882010a3e) (w 0x16402685090d8e 0x1f3c10b80d702ba 0x2a9c45c8aef1182 0x118c45f8833116e))))) (q (q (q (q (w 0x1e12091c067004e 0x27820aac15d01a6 0x28ea0abc9c5049e 0x134033812302aa) (w 0x1f3c0138157154e 0x16423188b71182 0x1ac43638509042e 0x11461940678962)) (q (w 0x289c022c4f30096 0x13ca025c04f177a 0x2094025815507ee 0x161443388690f5e) (w 0x10b421783bf0e5e 0x142436384b100ce 0x85c06b8059009a 0x22dc55388c10f9e))) (q (q (w 0x2ae2033c02708c6 0x35c02680670b06 0x16407380bf018a 0x11dc0224067842e) (w 0x1df43c087d50f66 0x1400080f702ae 0x2b8a000caa702ba 0x11dc68e8195174a)) (q (w 0x5545b884f301aa 0x54a022caa702ba 0x1f043ed875308ee 0x7c0128b530f76) (w 0x2a9c0ae80450006 0x1b7c0f140458002 0x27844a38a75025a 0x314022897f138a)))) (q (q (q (w 0x1c1c572404581ce 0x48e0ae8b7101aa 0x48c00f802516a5 0x2a3415b87bd07f6) (w 0x402285830b02 0x13342a585190a8e 0x22dc3e78aef00ce 0x31423188c11172)) (q (w 0x1b1c35884b101ae 0x1340ae80590a12 0x605f80e7042e 0x9c427983ed07c9) (w 0x1b1c35884b10242 0x57402c804d0a12 0x23043e787ff042e 0x22dc55388b915de))) (q (q (w 0xccc23188bf1066 0x164089845a804b 0xccc23188c10f9e 0x9bc6974045842e) (w 0x7bc5a083610e26 0x1142798c791866 0x1eb428f8ae505aa 0x1d143a884810872)) (q (w 0x13435880250eaa 0x22dc55388b9119e 0xccc23188c10f9e 0x142410b815d00b2) (w 0x12ea022c6c70962 0x47427988190226 0x12c4075804508ee 0x57402c85090d8e)))))))) (q (q (q (q (q (w 0x1f3c0738217009a 0x20cc45b8aa71182 0x41998463117e 0x1922022c0270996) (w 0x92c19c87130e76 0xfec4088897071e 0x2b8c28f8ae50902 0x2cbc1d081ef0e5e)) (q (w 0x11dc0128b7101aa 0x12c4022849909e6 0x13428486c70d62 0x2fc10b815d00b2) (w 0x22e446788c10ffe 0xccc23188b7154e 0x9601384cb0002 0x10d421b8d2d160d))) (q (q (w 0x1c10b804d004a 0xfec1484025817e 0x9c421c8b630eaa 0x2a2454d857b0afe) (w 0x1b1c35884b1004a 0x1340ae80590a12 0x1f3c3ff8007042e 0x20cc45b8aa71182)) (q (w 0x41998463117e 0x12c08b4025804e 0x21b43d783b5104a 0x2a9c2c2886710d2) (w 0x49443c4027804e 0x11ac0298145008b 0x1cbc43f89cd145a 0x10b421783bf004e)))) (q (q (q (w 0x1ac425884e7004a 0x16402685090d8e 0x39c003821702ba 0x1f3c3ff88b7017e) (w 0x419984631182 0x24ac1b783a4804b 0x1c4c1668b72804f 0x18bc31a89c51a2a)) (q (w 0x19e45c88cf116e 0x9e1d0837f004d 0x1ffc0ae87e701d6 0x15f42c085831182) (w 0x132c02682b900ce 0x47c27986b101ce 0x22dc5538509004a 0x1b1c000833308c6))) (q (q (w 0x85c02c80bf0962 0x9439d82b8818b 0x164000804d017e 0x3144e44025842e) (w 0x9610b8059004a 0x57457185471535 0x5c402540c58a32 0x208407580f1065a)) (q (w 0x10e45b18a830f6e 0x1f3c0ae80590d8e 0x20cc45b8aa71182 0x2bbc2668519117e) (w 0x1ac425884631172 0x12e10b804d0a12 0xa0c04c82c70fa1 0x61c1838159006e))))) (q (q (q (q (w 0x273460e8c8b02fa 0x12c22785491252 0x134062872f129e 0x39c003821700b2) (w 0x942668535017e 0xccc23188b915de 0x142435884b10002 0x1cec17c89c8806f)) (q (w 0x2bbc26680590a96 0x942bf86b11172 0xdc23b84f30226 0x2a9c2848217009a) (w 0x41998463116e 0x15fc54d84b10d8e 0x85c0268007006e 0x12e37b8440806f))) (q (q (w 0x7c67184a10835 0x1cec01389c88133 0x12c5a0809901ee 0x11c0f981ef1a3a) (w 0x1f543bf83fb1086 0x152c2a382b71302 0x160c2c082b909e6 0x1643638037023e)) (q (w 0x1f3c3ff80bf02ba 0x20cc45b8aa71182 0x942668519117e 0xccc23188b915de) (w 0x142435884b10002 0x2482013c217009a 0xde166854b09ea 0x9c4e28d151512)))) (w 0x22dc5778025099a 0x419984631172 0x142436386b10962 0x6003821700b2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,299612925341958205718076399637),(3,76469022671120475678744617),(7,119860593524869),(8,954862087519248519),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1382810916256480792869005062131247155337568276),(21,124521868339641412000743429),(22,62871669684270893469147278),(26,8154397711225463095432),(27,6678284363466392903731),(34,9297875168512487489660),(38,50779349004306307181355049),(39,465555461777269711263840507267469782843399),(40,15099961385),(41,1212551),(43,13355892871),(44,50779349004302458756177961),(45,76170517805334264900141086),(46,1368199),(48,16643973207),(51,7646834888611594039424427861098548),(55,370271081356612996638038617247378606964740),(71,136904298799161),(72,123709488234655),(73,666602022405324852),(74,3547423),(75,1491011),(78,389300641935207681905832873525591345864708),(80,38365811920806453636391324482660539411576364630033),(83,1024121),(86,99516675252369),(89,1032478869355459468289500438581),(91,792726454291046533),(92,92367500550184),(93,122607224676495),(97,1022574140041488761575499587639),(99,846786653983331405525146026057),(107,3407751859117066822048974518009897),(108,130869245464505973024653331),(109,1204360),(110,117112082899092),(111,1040433780048076967),(112,123159597981865),(113,108203399286036679835312166),(124,1116979029250982008),(127,959382182505652371),(134,14429905059),(135,959366238378991749),(155,102763306749625409194074141),(156,93091568025198314727579668),(157,968391031162069127),(159,2150183033198643116711202311913476),(167,15436062822),(173,75564874335441879278280851),(174,67),(175,1031445275242733749),(177,13872496534515737878569),(179,103669226351082535891025928),(185,959382179284066437),(189,9335097462319832506541),(191,11275280424),(192,1026920232789541012),(193,1031441426750709908),(197,123709958086813),(198,16577634437),(199,1139534415078768788),(204,125359158239381),(206,28318010481237241652865143413875305220979046793220),(207,1035950524204638342),(208,12080619572),(216,886400735498763035595321565225),(217,499761),(218,1032480380512733986576573022258),(219,15101296847),(229,881448370657337264749968433157),(232,247607956756593339174915981316),(234,1139511323186798761),(242,810742502202318980),(243,1026915284316102788),(244,1026919682362613892),(245,1026919682631049348),(251,108203325431501441642864647),(254,32702415020820246538968495897277609186466591842308),(255,10847144907794660253702),(257,1107986125593895081),(259,139103322087612),(261,9076870067985376010409),(262,8560329705974398263431),(263,8781695141208258961583),(264,819750800968704134),(265,1035923583082487942),(266,1035927981531652230),(270,93094261502034655320621092),(273,164715941505283885459060737727512552341524),(274,109959283810345),(275,9297978755151536250903),(276,1441853),(278,14362320982),(282,109957673000977),(285,128104447385748),(292,991339),(294,4575229431676464971828),(296,37480611392548597035008028),(299,93997819650032720083730440),(301,76473782530143369633038533),(302,314467903544836201234215338025),(303,1026924081684324520),(304,89767022021258084362895396),(305,102266259734690),(306,9335115476717939490980),(313,990853497115705360),(317,4340960596770880803947945057755282),(322,70126147096801536703266948),(324,1139548159980830924),(330,1139514621787815964),(335,126941269622481847775969294),(339,16040706225),(341,77354553196512116024162058363604414379798104202458974439901788734716092080149),(347,119688268305299409180672066),(349,9335047906772287815708),(355,102266460979345),(364,1130533264413204676),(368,1040435979809554582),(369,139100368945300),(372,15100272733),(373,19275996696640531701773554442528407620),(375,11363464596172608667668),(381,108203214782563847118823462),(389,20771479603946580317128939724305834004),(392,11437260579666835849238),(396,819742001116930071),(398,12282355862),(399,49185107326648484878753016472754528286),(400,767558491468922935149192454185),(401,104465886920854),(402,6024190124117173855499940625031209),(405,139098154057780),(406,262471398990104467994314973190),(413,999920075635687476),(415,810729300411449374),(416,76473302878739515617616004),(417,1040449725517078678),(418,128150638163960843855085594),(419,15100870713),(420,11812593831),(423,2039913),(424,9298122900031526633561),(435,89071113445521),(437,1139514621721690274),(441,103915527094429),(444,139100369068205),(445,125352446599209),(446,2064505),(454,120954735198236),(461,21103725755664602793293956060455157782),(462,2109620680803662948188856632287240),(463,19275996696640531701629421660118761508),(464,93696104843582412694151187),(467,564567155512690251850559692869),(470,93698798207825464135139350),(471,7933032307332180639879),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(480,812120101569158104334538973254),(486,487333532955966191557898434356806246760452),(488,1013427028241260745),(490,8486322015906839584791),(496,116561924391109),(497,1026932878649892996),(511,9298185943824139460677),(515,589329584920792348176835461254),(516,1035941177416278150),(517,1035945575865442438),(530,139104798671029),(537,3992255361775851520971020051186065608769183785),(540,15053020595190753755202),(542,923326993851793540),(545,932334193106534532),(547,14295416979),(548,986377388634980484),(549,819750800968704151),(550,119860593524899),(561,13872496536164938457144),(563,887303695062114436),(565,13490364549),(566,9335079442970970398868),(569,12027736547755672788998),(576,224307217989731),(579,16040648878),(580,7896021713497137275014),(581,127555094257828),(586,1026941673467609245),(590,32519705027659348935003224510071125509804759826468),(601,135798142173212),(604,8412674664949647474820),(609,1108007568822427798),(615,12544200349672429617172),(619,139104998891581),(625,93696436884972440863948831),(631,12617996333166656798742),(634,12148162717),(638,122060220711062),(639,8523395679379461947524),(641,20106967047813608054895584762044809236),(647,17614157418716658088526419101206233092),(648,103669742742809814099181590),(651,3434472669205577010997255577311419462680887300),(653,81372317188148),(654,105014904504479),(656,3449173),(657,16040902830),(659,139102516814029),(660,139104932888757),(661,1139534415213011125),(663,125908377215123),(664,1044962122512498852),(665,1031445275377049801),(668,96767896182941),(681,8560329682331811217544),(694,13490167941),(700,117658348167263),(713,123160269340830),(714,125906229469331),(720,1013430876867518665),(724,9298203974172413624516),(733,103915996954786),(735,13490184327),(736,76473782512126769952628914),(737,70427788251393435828002964),(738,105015844151461),(745,103364965949585),(747,96768567296159),(753,130307430383788),(755,2109625644956638050465994297081897),(772,125357748330601),(773,69277554475029),(778,124824616379946375282081811),(788,138554371571884),(795,14295474326),(796,2150158273491421285300415744196626),(797,89466598545432033873960968),(800,2292182188181463838263381710028846),(802,107599010100150317097787465),(805,28318010464897041616727438137292993056726893772804),(809,16712007863),(810,139100905914530),(815,104465752670353),(817,314470321470415540720478142508),(818,13503521126143398363182),(819,11363739315200122454036),(820,83021987299382),(821,16711999689),(822,13208332683068834390054),(825,19275915537287626663686616996913905672),(831,107598567378292547061915721),(834,113643491678315717419753528),(842,128150638416193211930918962),(853,13490380935),(854,102763306898245296610058260),(865,103367843595028905834700873),(866,15436030071),(868,113643491678315717419524149),(883,1139534415213011140),(894,1139536062198382754),(895,3791284591385592259339281184908107224923029508),(904,9335043396581027332258),(929,139100503163025),(930,1751936540138848260),(931,160632552899383761503378287184471839129619),(932,1769950938648330244),(933,13422796872),(934,1787965337157812228),(935,126033025614159698469126149),(936,1823994134176776196),(938,1842008532686258180),(939,3514711),(940,108203546837467422882455593),(941,4300366066397728973297321344311428),(942,2089320948503085798942478038278166),(943,3514653),(944,3547445),(945,7261357684282907819923501408944169),(947,3252489),(948,139104999022653),(950,71335072983970160288530573),(951,3350799),(952,103366958043230825345597513),(953,3547409),(954,860290895203180721),(955,122060555665504),(956,126941195826498353548787724),(963,102266461036706),(964,2941225),(967,3416349),(970,1134989028035821620),(971,3547421),(972,3383583),(974,144296839210555928168030771995941166981159),(976,3514655),(977,128150822743997068924469279),(978,1013429776953188487),(980,93089354384378223936118804),(981,3350817),(988,98964570316852),(991,1013429776952729733),(996,314471832406338143370275766292),(997,819754096684113961),(999,3547433),(1001,1783483730447679532),(1002,14352044320389790793794),(1003,3481959),(1004,1842030525603495980),(1008,33853833920188962826453008),(1010,13208440776058035019846),(1013,2531625),(1014,3449141),(1017,2353017036080536666313911580565512),(1018,1035945575865442455),(1020,124826276857168574034665513),(1023,3547447),(1024,36573991003988746660413476),(1025,2474681780119004701627357191184404),(1026,959377233696587923),(1030,732917326607700556806445137925),(1033,16711983305),(1036,247610980104290664207699984388),(1044,9335097462319832539309),(1048,3481929),(1049,3514697),(1051,126035018231867610875183154),(1052,130568490055422470280331314),(1053,2941269),(1054,129359564235807841105625138),(1059,888879335660382870523494055958),(1060,309521885785468468857410125844),(1062,3514709),(1064,2393611563733162676467502080507924),(1066,7748766872050519959116362566647870),(1068,17282053251296826546201529867038933014),(1070,116556622078036),(1071,2576145825245727513675354702397462),(1073,76473007717346079250292900),(1077,80273342496875),(1080,756685010740740136),(1081,1026900988382969956),(1082,900800198816596040),(1083,954843394345042004),(1084,1134987379439861884),(1085,80273342496894),(1087,1135024764445753439),(1088,117656268021846),(1089,3481957),(1092,31133566489239492302766102),(1094,3449191),(1095,231981141728482844655400983932343267865469223761395716),(1098,344407298485793898796376122307242885414932),(1101,80273342496880),(1104,10067517575),(1105,125352849416292),(1106,963850593599782998),(1107,819735405523927094),(1109,109959686627400),(1110,1035908187637710950),(1112,810728206269186100),(1113,657604719426961424),(1114,38386973832974677473402909),(1117,7221300422609028972431230869250068),(1121,9187514494832574906515),(1123,135803981824147),(1124,3434472669205577010997255577311419464090288134),(1125,8412530547011919970441),(1128,1117012568181407864),(1130,609136020865038158979241525385),(1132,945824577910340335370110746686),(1133,887309742778802308),(1140,117111478722729),(1141,1116993323036344440),(1142,64080447947945132453707920),(1143,1040457421293019305),(1145,7221164292122016912313637610954820),(1146,4650168178185767948605416452004964240816775205),(1155,8117526758669507674244),(1160,1139534415078768836),(1161,1139536065151541396),(1169,93091014622876103306788905),(1174,1022571721747150195846537592854),(1179,117110136520868),(1180,711649014467035166),(1188,107598678058756990325727277),(1193,933433389199311043900706537479),(1195,2353014560199572512209739983388680),(1197,13208364209366676987945),(1199,3969690553638714945877731433676775144420655140),(1200,19275591001400993670946697155134767124),(1201,8486403092793753395252),(1202,8376927351593283010995480424947750),(1204,2084439384913644601597975004565513860915542125198881136661),(1206,123314344747336099095494722),(1208,107598235332395619655786537),(1212,1121524414615560360),(1214,31058091870267404045425355146334599523536998932486),(1217,2109620692288900960889202582781972),(1219,123708548235321),(1221,886400735498763035596462563379),(1223,886400735498763035597402202185),(1227,881451091072486304541118472233),(1228,1035926878865449012),(1236,93094261502034655320621076),(1243,1026930674659663941),(1251,139104060448925),(1256,13490266262),(1257,1139548159779242141),(1265,119989097627488584571437060),(1271,100617462030469),(1273,125352782274665),(1275,16912425057),(1277,36573843389496063554945046),(1279,126451958227045),(1280,981901280825409620),(1281,7859263343234412232836),(1282,1031427681311695017),(1283,1139536065151082644),(1286,2352974934330993490893130210467860),(1292,12282364079),(1345,2515281263158786803703400460992540),(1347,59489889687644719326815724926044258311),(1358,860283745827127432),(1360,103367511432038939215175702),(1361,8456708193),(1362,3416421),(1363,3383639),(1364,262468981064678267941168398340),(1365,3383607),(1366,136347831435361),(1367,2040039),(1368,59489240650537402473281080076882337830),(1369,1044931881915957383),(1370,93694961032856553415680031),(1371,102762974726247580644745236),(1372,8456740985),(1373,3383679),(1374,1139546510713127093),(1375,118207634505854),(1376,103366367693365725098336287),(1377,1013428127551529110),(1378,113945612209534162084184086),(1379,1228933),(1380,16711999717),(1382,139104798736604),(1383,756671264898752552),(1385,115461676610744119624187966),(1386,108203214782563847118823494),(1387,120960574963893),(1388,16711753897),(1389,810713908456620072),(1390,2810197),(1391,1121526062204829820),(1392,103668968123693699798007840),(1394,124826092412252981700476978),(1395,255046176938117856474140295190),(1396,93998262389909286474366996),(1397,1121496374115369014),(1398,711634716654370846),(1399,3416405),(1400,8707894651363880632489),(1401,2150190453584585897409895756611588),(1402,963870386419851397),(1403,19275672131039408277628379748389519372),(1404,135802303979668),(1405,15089819494550180372486),(1406,93696104703966975552249871),(1407,1139536064815734952),(1408,1116974629257904180),(1409,81922072674356),(1410,81921133150260),(1412,262470492037476332793191841836),(1413,2040023),(1414,109959216545864),(1415,2039991),(1416,139104999932085),(1418,855784545856962695),(1419,103366958002694580072947734),(1420,136903493451924),(1421,76169005032684441536217118),(1422,1116994974048518160),(1423,3416373),(1424,1116972980930379896),(1426,103065206019002957306298388),(1427,19275591001400993670928681107156402196),(1428,103065206253218178899132484),(1429,19275915559573569796066474858350149652),(1430,127554691555464),(1431,93696104843579114092019731),(1432,139100503318690),(1434,20273120547284908781218140492195577876),(1435,123709957988497),(1436,1013428126947205270),(1437,3383655),(1438,126451958227017),(1439,1107986124788383795),(1440,1819512527466643500),(1441,119860593524848),(1442,118207634505758),(1443,954846142989500446),(1444,12752117927),(1445,1117018059497611305),(1446,105011816611870),(1447,16979984541),(1448,15906341037),(1450,11342684293),(1452,8560320698775009566884),(1453,3449175),(1454,3449143),(1455,71952842199210164903807937833893027878),(1456,89465565527763906139070500),(1457,14610298737421724516418),(1459,93091568025198314727579684),(1462,8412706181897009922076),(1463,103367843486943064869191750),(1466,93696104730989123407880230),(1467,139104060465309),(1468,135802303979684),(1469,732891939054749636707565772838),(1471,102762273731957281459183645),(1472,103366625961301253502320695),(1473,125906632220841),(1474,103669742715787666243502102),(1475,17281748995341499459412008397556727816),(1477,102762421323925919114084425),(1478,103065538357668497993728060),(1479,7646755650474334818982092440109076),(1480,8412616116498780954676),(1482,130870057148278909912268808),(1485,3481969),(1486,812122821652252239999162458182),(1488,56831149707673279064043743775665086472),(1489,19275915527383199544317861489042161672),(1491,9335097462319832473764),(1492,3481897),(1493,1785067471473744751977227037753366),(1494,7674777890300112208007),(1495,767558489734897463723628347399),(1496,16712007911),(1497,119860593524862),(1498,936859236700323909),(1499,139102516822173),(1500,1228821),(1501,130870573684138420438614038),(1503,13490266260),(1504,1024097),(1505,18777597050402363529304283675741339692),(1506,118211795779732),(1507,107599010140684363347304516),(1508,262463237744553761983627837444),(1509,2576083923407838528698169916964895),(1510,38085074311364760144543774),(1511,12147892357),(1512,115457101777677044224344126),(1513,117112082825397),(1514,14429888659),(1515,792729753027379336),(1517,841837009925958029095454613524),(1518,1906761930002459846718472539512863),(1519,1139547610291863733),(1522,19608344260406572546786495825784938534),(1523,2150128559605231334346751075393563),(1524,103366375415956),(1526,4482704711318607666511923858554900),(1527,136901277958196),(1528,1116958684661604383),(1529,2810153),(1531,103915996954748),(1532,102762421305909871135719444),(1534,767558489734897463724165423142),(1535,16980025520),(1536,1035944471051493460),(1537,108203214755541698256355366),(1538,2576128491667288936085707345477676),(1539,76473782489606575007170732),(1541,886400735277397600362601693191),(1542,287233222348656069942127542292),(1543,12148162693),(1547,373892954513397325449948373012),(1548,940872213290279999756806357052),(1549,12214804599),(1550,103915996545052),(1551,963880278937100359),(1552,15033376864),(1553,3449189),(1554,138549404885105),(1555,123709823754441),(1556,139103322087625),(1557,139100503318676),(1558,968389382095954055),(1559,100064081944630),(1560,12214804534),(1561,49187358565167906968323662714765377540),(1562,1134986279256465449),(1563,138555109138552),(1564,16913465464),(1567,136347831435377),(1568,855771350442295391),(1569,954842291477291049),(1570,1135043454063018097),(1571,124807187701924),(1572,16644022392),(1573,135252212596911),(1574,16040575151),(1575,118211795779765),(1576,130307229188301),(1577,3166850113202627131669033295454382120826470417),(1578,516157),(1580,79173293318185),(1581,1139536062668251304),(1582,138549404885113),(1583,98964167598132),(1584,139103523217576),(1585,107598678076773038438522948),(1586,15101296735),(1587,139100503318692),(1590,1135043453593198689),(1591,1031442526463664276),(1592,89464347826474012186419205),(1593,123153691910240),(1594,11342610565),(1595,981902380337037398),(1597,959376683940782227),(1599,9335183041156771053688),(1600,8412674679794329354372),(1601,123153826127968),(1602,2941239),(1603,103065427659189656555765810),(1604,12617949347),(1606,108202698242201285109932073),(1607,1108003719927611575),(1608,13245041498890371907606),(1610,1067478469435760772),(1611,1139548159443828909),(1612,123709488226505),(1613,123708951306399),(1614,92367500353576),(1615,11275083816),(1616,2040019),(1617,16711852165),(1618,1026913082138239016),(1619,792726454291169425),(1620,7785431311700773118084),(1621,136905708314825),(1622,74357535057427424991166601),(1623,991329),(1624,10671423623),(1625,10671497351),(1627,15033761832),(1628,11274756136),(1629,19275915564526236647572706930163220500),(1630,136905774579814),(1631,1835129),(1632,8412530547011919970436),(1633,1139514620848177180),(1634,16980099229),(1636,107598678099293235598630948),(1637,103366958029716727928627222),(1638,262470492037476332790507159556),(1639,2576153250166027710283027342082068),(1640,930967483902603376592316440617),(1641,1031445275242807497),(1642,21103888044648668034536139977004335124),(1643,124523196739434889154707464),(1645,5801001907481576369783034735730710),(1647,19275996696640531701773557191911440404),(1648,1543675913),(1650,71952842199211978329579463414175285270),(1651,120960574963845),(1652,221502997050040155056564727992885249834809685857943558),(1653,13490110599),(1654,1031427680908943508),(1655,103065206037019005284663316),(1656,7646760607675248525644175455338518),(1657,762606126775057607192803090452),(1658,1044931881915957381),(1659,2056441),(1661,1067469673342738564),(1662,10067443733),(1663,2924853),(1664,549710364806472495737670254724),(1665,17614096571487847391846150224063021060),(1666,547204560013328044837371559956),(1668,14295728309),(1669,1212439),(1670,1212425),(1671,110512261218452),(1672,139104999932061),(1673,93998336402091954316001318),(1674,15237542093418975084594),(1675,7626485628130126933109549048455221),(1676,188425),(1678,2150187984958800258232302042628102),(1684,16980025492),(1685,10067542025),(1688,2531777676972782361470447016266904513563188129192325849094),(1693,12617965727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2379550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1342ba873d1535 0x31ca003c007042e 0xc7a003c00700a2 0x23043e783a90566) (w 0x1c0738b4d08c6 0x9610b8059139e 0x514517846b0cd1 0xaac1df873b1392)) (q (w 0x57402c86c7004a 0x1f3c0738217009a 0x20cc45b8aa71182 0x2bbc2a584cd117e) (w 0x12c400384631172 0x9639785090d62 0x27ac495836f17d1 0x164012872f139e))) (q (q (w 0x30ca012c0e7042e 0x31c43a287ad1a1a 0x7d4013cb2f150e 0x16428486c7004a) (w 0x4073821702ba 0x2a9c46087cf0ffe 0x1c23188b71676 0x345401b8066804b)) (q (w 0x118c45b8025138a 0x1b1c35884b1000e 0x1e073821700b2 0x1f3c5538b3b004d) (w 0x118c46088b70ffe 0x1c06b833303ea 0x142436380e70002 0x610b815d00b2)))) (q (q (q (w 0xe32003c73d18e5 0x2bbc26886ad0a6a 0x1c1a384631172 0x16428486b10962) (w 0x22c2012c001042e 0x88c0114027801e 0x12c401280d70666 0x16402685090d62)) (q (w 0x1cbc012c001042e 0xdc01180d6806f 0x13400080250aea 0x9ca000c21700b2) (w 0x1bf44df40238182 0x1441268a6312e6 0x16c410b8059009a 0x24a012c0a70002))) (q (q (w 0x1bc11940378aea 0x12744af8275093e 0x1e7405281c51002 0x1c9c37d82fb03e2) (w 0x210c2d581ad106e 0x34743b3876f0f56 0x15ec5b184390faa 0x11dc01b851b0b06)) (q (w 0x3ac06a80d309e6 0x2a9c59d84d101ce 0x1f3c3b98aef154a 0x118c46088b9116e) (w 0x1ac42588005004a 0x57402c85090d8e 0xf2c0538217009a 0xde00083c90786))))) (q (q (q (q (w 0x27a443f812d1635 0x1d340fb833f1a52 0x160c2bd857f16c6 0xf2c1e480370a36) (w 0x57402c804d09ce 0x2cec0538001042e 0x2bbc26880e7116e 0x1ac401284631172)) (q (w 0x2bbc26684b10a12 0x12c401284631172 0xe92012c5090d62 0x34742bd89cf183a) (w 0x13cc0fa837f08ee 0x46459783a101d6 0x142436384b1000a 0x2a6a002c33302ba))) (q (q (w 0x16c410b89cf18c2 0x85c02c80a70002 0x7141c38c04806f 0x7cc02782d50622) (w 0x1d34023c12112a6 0xdc2bd857f16c6 0x13341e583c9000a 0x2bbc55384d11716)) (q (w 0x22e445b87ff0f9e 0x9419981631182 0x142436386b10962 0x85c0ae8059009a) (w 0x2db2002c0a70002 0x14d4012c5750a86 0x12e2358878806f 0x2bfc098812707fe)))) (q (q (q (w 0x134a027c9eb074e 0x2bbc4e7804f0c16 0x29941a384631172 0x14d428486b10962) (w 0x16c40538005006e 0x85c02680590002 0x13e57f805a806f 0xe9419181bd0ca9)) (q (w 0x24cc0968397063a 0x160c02789cd1366 0x1342b78059006e 0x29c00085b1042e) (w 0x9201bc0050a6a 0x1429a85b100b2 0x960008217009a 0x132027c32d09a5))) (q (q (w 0x14d40128a6518ca 0x12a02dc217000a 0xe9c1ff81250256 0x134c023832c80cf) (w 0x1254494854900ce 0x1ac425884e710fe 0x29c2d8815d0d8e 0x1ffc19980050a6a)) (q (w 0x22e457788c10f9e 0xdc0b188b7154e 0x16c2bf80010a12 0x16c457f8217009a) (w 0x85c00285350002 0x14d42b780590676 0x85c0268025000a 0x3c00c88a6800b)))))) (q (q (q (q (q (w 0x21e201bc7a5004b 0x1e9400780478032 0x22b2026c4a70946 0x16e0078019002a) (w 0x42d8897f0df9 0x2a2410b8059138a 0x362000c0a7000a 0xcc44a94005829a)) (q (w 0x11d42094059859e 0x16457d406788ee 0x24e56e8b1680df 0x9e00c8015004d) (w 0x2660df81bb0605 0x34009873b10f1 0x6443840a5802e 0xd2c3c340a7801e))) (q (q (w 0x158c5a783a5030a 0xcac079892b06ee 0x2fe532899101ce 0x1c445c18703180d) (w 0x2ffc16083790f0e 0xe443c340c186e2 0x2862062c3ab074a 0x34e1b486550f0e)) (q (w 0x345c4f580d5818a 0x2bbc45c80c1139e 0x2a8c53280bf09a2 0x1ac425889b11322) (w 0xdf400085090d8e 0x3662d585b681af 0x1be28484b100dd 0x11a075c6190a61)))) (q (q (q (w 0x16e2023c00f002a 0x166c06b40f18b56 0x45e0988b1481ef 0x30208ec9d1145d) (w 0x1dda091ca651322 0x15bc06b853501ee 0x6440a8843881af 0x1342024c04907e6)) (q (w 0x5400d40f79772 0x13a0a9c00f0032 0x1ac425883e90c72 0x12027c53b0a12) (w 0x734178400585a6 0x29e00a80a682ab 0x5401241579852 0x5661c88262804b))) (q (q (w 0xdf20b1caa314c9 0x273c0b185990246 0x2a6a091c0011362 0x27ac0628ab901a6) (w 0x44d889fb0662 0xc7432a41699322 0xf0c0e8416b818a 0xbcc269802904da)) (q (w 0x22e43b08aef0cce 0x1b2402c81191182 0x5ac4f58331059e 0x47455c8a9b017e) (w 0x58c2cc81690226 0x142435884b10246 0x285c00089b101ae 0x405c40bf9322))))) (q (q (q (q (w 0x319c4c640d7817e 0x1cbc05f411d8376 0x5a6060837c8247 0x2e0c3118787048d) (w 0xb1428e417183b6 0x5de1d283ab02eb 0xdd41b487870bad 0xe540ac417782ee)) (q (w 0x45e0ea811702b3 0x298a0bec737017d 0xc1c0dd816905c6 0x5a41b8837c82d3) (w 0x5a606b817d0246 0x5f60be8c83017d 0xdf40c2cc890181 0x1d411f417d82fa))) (q (q (w 0x263443c8787040a 0xdc41b28bf705fa 0x3ec083812302fa 0x2fc3dc80d702d2) (w 0x48e14c81fe81af 0xf14269801f082d 0x5f61e28d0282d3 0x5a20c3cbbf13a9)) (q (w 0x22fc41988b915de 0x64624081b482d3 0x1b7c47784870415 0x16242c78026832b) (w 0x6b639a8a288357 0xdf20d7cc2f017d 0x1cd44c280c501a6 0x405c81af017e)))) (q (q (q (w 0x1d540c840b9817e 0x34e1e283c302fa 0x104c3aa84530871 0x22fc419817d02d2) (w 0xa42d9881882d3 0x64626982f508aa 0x25c02c81691772 0x15ec57787610612)) (q (w 0x12c438f88370afe 0x13ac08983a11172 0xcc405f8725062a 0x23043ff86c7059e) (w 0x1ac428480b90d92 0xc5408980f701ae 0xb3c19886c70e4a 0x1ffc45c8aef0962))) (q (q (w 0x1ac428486c91182 0x5a605f80b901ae 0x48e5ba81230e59 0xe943e9835302a9) (w 0x12041bf83870702 0x2a0c37c88370246 0x33f4032841b08a6 0x132c3a687490f76)) (q (w 0x436380f500de 0x20cc55d8761059e 0x1b0c089872f117e 0x22e4577804f07d6) (w 0x16445b8aa71702 0x5a44fd81190962 0x1cdc18480970662 0x142436488c10ffe))))))) (q (q (q (q (q (q (w 0x2e406b80bf0d62 0x1b0c1f580d309a6 0x12c402c82cf0d8e 0x22e45778309012e) (w 0x22dc5538b81017e 0x46428486b10d92 0x35c198816913f6 0x5bc011404f8172)) (q (w 0x11cc2a6807102da 0x1d945ba81f915fa 0x1c843e9882b10ca 0x1d543a687450df2) (w 0xa413688370186 0xbd4179819108aa 0xb3c2588bb909a6 0x14d45778309012e))) (q (q (w 0x16400086c7009e 0x1dcc3b088b90962 0x1cd439788c10ffe 0x2a9c5c080bf0e6e) (w 0x142435886c9116e 0x5a44fd81190226 0x3dc05c80d70662 0x2bbc0b489fb0226)) (q (w 0x2e419886c91172 0x142435884b101ae 0x8e16083728003 0x4dc2a5835f1719) (w 0x61248000809f 0x2bda02cc2030b75 0x1be2a483c90116 0x2ec202cc2db00b1)))) (q (q (q (w 0x75c5d340718c3a 0x7040738b2a8173 0x234205fc2ff0602 0x105a06bc4a50952) (w 0x2a9c55040f780ca 0x12c40498b8a8247 0x5565d382628127 0x5520b4c0c1152d)) (q (w 0xa841b58a05188e 0x20c3118243048e 0x494453415583b6 0x64603a8cb082df) (w 0x6be03d807510f1 0x6d61448c510e2d 0xfac58b8d19082d 0x143a0dcc4b10786))) (q (q (w 0x105c5c58067003e 0x2a9c419884d1702 0x464090887d110a 0xfac65d88890b72) (w 0xf0c35d84b10b56 0x1bbc310842480cf 0x1ffc1d641c58dd6 0x74e35d8cde83a3)) (q (w 0x75624b863f05d5 0x172c2e4803d19f5 0x1a6434e8303007b 0x196c0fc85da83c7) (w 0x7fe14083aa83ef 0x1332100c6210ddd 0x20ec26642039652 0x2e443f285350d76))))) (q (q (q (q (w 0x18844e481b51382 0x1bac3778697139e 0x1c44b189c30962 0x23cc266420595b2) (w 0x84269420b8d76 0x1f5c47188548433 0x198427688570eae 0x312210dc3f10afe)) (q (w 0x262453081690002 0x2c3c4f241698002 0x88658789ea843f 0x27a2111c21f0e62) (w 0x2c3c4ae89db0182 0x333a121c1690446 0xf0c05f42498b06 0x29b451480590b56))) (q (q (w 0x29b205fc2db14f2 0x1ba205fc0bf0d76 0x78e31081db03c6 0x30ac08b80fb1641) (w 0x26245568a9713de 0x2fa08bc00113ce 0x31205fc73f130a 0x189405f811d00b2)) (q (w 0x12c432986db0c42 0x16608b80710a0a 0x27ac05fc73913c9 0x92202cc24300b2) (w 0x1ce454841178a6a 0x5a4121ca99023b 0x1cc453c41698002 0x6e2125ca7d0493)))) (q (q (q (w 0x21144258aa71062 0x70418180e709a6 0x25c25883c300ce 0x28b2033c6bb0612) (w 0x228c53841b99156 0x1bac34e81b900ce 0x1642638ad903c6 0x1660b480710496)) (q (w 0x19e531873114bd 0x2b6402c85070371 0x152c101405982d2 0x1adc31f85ab0966) (w 0x29fc53989b70dd6 0xf0c101424d9536 0x1884038824c849f 0x28ba126c6ef0c4a))) (q (q (w 0x2a54312824d0a0e 0x5a425880590dde 0x1bac0f1842480b3 0x5a402c84c715b2) (w 0x1640d089cc80b3 0x1f5c4c5831482d3 0x2c5c42d88570ffe 0x8144e541e38daa)) (q (w 0x26e428389bf0002 0x44e5859915b2 0x93639c89ce840b 0x8164e48205137e) (w 0x9a62a8855f004d 0x1c641d286510a39 0x164102816884df 0x214c57788f480b3)))))) (q (q (q (q (q (w 0x1afc2588b171112 0x5a62d583c30a0e 0x20dc26982e70b71 0x81635f8aef154a) (w 0x102a022c12b0089 0x9c6214842b08fe 0x21ca139c3eb0fc9 0x2d540a28053024e)) (q (w 0x9d607380f3123a 0x9c213bcc4109d9 0x4c40ee83db0aa6 0x4c6041862311d6) (w 0x5ba138c6990b95 0x49443d416f8256 0x189451142838256 0x25b4266428f8c3a))) (q (q (w 0xfac4968cd68523 0x188437642938cae 0x24c38585b4852f 0x1afc2d583c302d2) (w 0x12c458b8853154a 0xa6e35f89608533 0x194a14ec0011871 0x1c453f42a18c42)) (q (w 0x277a155c6cd0da2 0x263a158c6d10daa 0x29fa15ac6cd0cae 0x1bba125c0710496) (w 0x1945d1428f851e 0xae60a2814901ce 0xfac1e186bf0962 0x92c36882990226)))) (q (q (q (w 0x15bc0898cca8497 0x21f42d18145154e 0x74c2da853501ce 0x80e2d584b10406) (w 0xa7456c81b9145d 0xa7402c824b0533 0xafe56c8a208497 0x92c37786211145)) (q (w 0x80415f42d5853a 0x1bbc3108a72857f 0x92e125829d05aa 0x22440898757162d) (w 0xffc1f582b50572 0x18743108a7d14e2 0x28b425886ef1526 0xa7402c86bf15b2))) (q (q (w 0x92e1258a9b0496 0xa761fa83f11999 0x1d43a880d110e9 0x7ec11f8b4100f6) (w 0xa6215ac1ed03f2 0x134a125c24b0a0e 0x2bbc17a86ff0052 0x18e214cc6bf163e)) (q (w 0x144455042d58a6e 0x15442af88d085af 0x5dc5f8894c85b7 0x154446842e79312) (w 0x28ac61485a31936 0x4173824a85d7 0x7ec1fa8baa85db 0x29846148a2a85f3))))) (q (q (q (q (w 0x3cc503892685f7 0x1c040da42fd81ce 0xf0c17d81b711a2 0xbf442884d30a6a) (w 0x184550885315de 0x92c02c86bf0962 0x453082ed0b62 0x326c2c488d085db)) (q (w 0x253408f89e6860b 0xbb4089817702d6 0x5ae00089890496 0x5ae0b580010485) (w 0x249a175c2eb14c1 0xbec18242ed81e6 0xbae5308a2b05d6 0x2d3c1bb82c10e21))) (q (q (w 0x5b60b68cda860b 0x29ec32b829d10a9 0xbdc0e0802901d6 0x14ec1de8a9102da) (w 0x1466784d308aa 0x12c4182892701e6 0x5ac5378a0f0d7e 0x2a641c48059059e)) (q (w 0x2bbc42d8761012a 0x238c42b87d710a6 0x279c08f8aa10eae 0x1840bb894d01aa) (w 0x412582e71312 0x158c1768cce8053 0x279c08f80290a6a 0x5dc4a68a9901aa)))) (q (q (q (w 0x16435f8a6105ce 0xa600089890496 0xa20b5c98901a9 0x1c5a014c0010486) (w 0x92e32783d305b2 0x5f2128c26d04a1 0x2c3c4ef42d98df2 0x6d2186c07105db)) (q (w 0x287c15d85b10d2e 0xaee56c82bf0dd6 0xf0c18fc7550901 0x1afc14d8b35078a) (w 0xc9e5878aea8647 0x1bc45778aa50415 0x12c458b816910a6 0x5a62d583c30da2))) (q (q (w 0x2a9410286f10415 0x196c0fe420595de 0x814445866d15aa 0x12c41e185ab02d2) (w 0x7f607a83eb0da2 0x27ac105c2a104e9 0xc340ae821703fa 0x19c456a4275843e)) (q (w 0x814417888b173a 0x74e1e185ab03a6 0x74c4f582a114e5 0x1b441f5821f04ea) (w 0x24aa13ac4b1061a 0x74c2b182a181e6 0x18841f58a73036a 0x2a5434b86ef145e)))))))) (q (q (q (q (q (q (q (w 0x12c453286eb15b2 0x20bc07b81408657 0xf0c0b482050226 0x3de1f584b10b56) (w 0x2772196c4d705e5 0x7f410583398402 0x1b6c19c41fd842e 0x12c40fe81d30dd6)) (q (w 0x9d4366821f02ba 0x74e193830d07d6 0x7f62d583c30409 0x13320e9c1d300b1) (w 0x17544b6883705b2 0x7ec42a821b15f6 0x1b5435f8bcb0712 0x214c5778575059e))) (q (q (w 0x1d5c47188570fae 0x3b41f584b116de 0x214429a8304840b 0x5dc4a5811f040a) (w 0x26142ba815d0d7e 0x74c02c86d50e72 0x16445a8739124a 0x6a42ce420587d6)) (q (w 0xb2429a84971206 0x24ac5a78305152a 0x2a9c577886f16fe 0x25442bc8ac110a6) (w 0x12c4273899102ee 0x74c02c83eb040a 0x29fc39c8a788353 0x28ba0d4c0710352)))) (q (q (q (w 0x2b64102ca290e72 0x9d628e83a48417 0x33520d4c1a90415 0x3cc29a893b023e) (w 0x28bc15d81b502ee 0x16c434b8a1f12ce 0x1afc15f86eb15b2 0x1c0c3c342d98daa)) (q (w 0xc161bb89d30756 0x5a41e181130571 0x5a61f586bf0962 0x3cc08f8d050369) (w 0x1bac48e89430d2e 0xae635f816914ae 0x344bb811101ed 0x131c15c8177002e))) (q (q (w 0x16410086d505ca 0x1640e981a905b2 0x18f45cd867881ef 0x126c32b871910ae) (w 0x23ec52f87031582 0x5dc18287871282 0xb24159837707d6 0x1a5c4e942b9969e)) (q (w 0xddc15c89730dd6 0x74c0d482d901ee 0x3cc5f640f780b2 0x251448f81b50b06) (w 0xc14310869707aa 0x25ec37786eb02ee 0x16435f80f714b2 0x74c36a830900e2))))) (q (q (q (q (w 0x1b5419540f78352 0x74c0d480f714fe 0xe9207bc05900e2 0xf320bac53902ea) (w 0x1fa41e581a99676 0x16ac19282f51306 0xcbc16786bf0392 0x213429f84d083a7)) (q (w 0xbcc14d87f119d2 0xcbc16786bf0962 0xb660e3864a8573 0xe8c186c2b30456) (w 0xdfc1c082b906a6 0x1f1c429832116de 0x46409082990fee 0x7d416786cd0962))) (q (q (w 0x13c215cc1d3065e 0x32140ce432b970a 0x974192822f079a 0xcbc0fa82cf0392) (w 0x44c5dc82b88673 0x32740fa832f0656 0x1b340ae84b10aea 0xf2410142b9859e)) (q (w 0x25241f88b090c82 0x1f940fb86f90df6 0x2cec572888305e6 0x213c422884b0ec2) (w 0x16ac48580f309a2 0x6d44d185350ac6 0x32e44d088131356 0x1afc0ae84b11336)))) (q (q (q (w 0x1bac34b82cf0d9a 0x71c44742038572 0x8c4117838104ce 0x1fdc3e380650642) (w 0x46409082990292 0xb3c36684b10226 0x99e0e9832f03ea 0x134c0018455027d)) (q (w 0x15ec577829909a2 0x2eac19587f707e2 0x74c13382f9062e 0x1b3435f815d0962) (w 0xe19781f5059e 0x175a09fc12105f1 0xeac484890506ea 0x2ea411882b3169e))) (q (q (w 0xc5c19587fb0b06 0x5140a5811300ca 0xcbc00180e701e6 0x3dc258820303ea) (w 0x1d6a001c2cf0d9a 0xda41bb85d7058e 0x24c4137820386ea 0x47c0a48145158e)) (q (w 0x1bac34b89550226 0x1afc1968c0c84cf 0xe940798cc28573 0x78c3f4837f0572) (w 0x26ac32b8267125a 0x1bac34b81691346 0xb9425884c71972 0x5a61f5840d059e)))))) (q (q (q (q (q (w 0x2a9c59d843309d9 0x99e19786cd1556 0xd4c29a8cf70e35 0xae635f82f309a2) (w 0xae217cc2a30e21 0x99c3f488451772 0x7d41978bab0226 0x12c400183eb02d2)) (q (w 0x2692001c2cf01ee 0x174c3ad4169955e 0x25ec1ea820313a6 0x1a5c36b8149158e) (w 0xcb608986eb028a 0x1afc0e483c3164d 0x29645648a568677 0xba617484d0867b))) (q (q (w 0x1fc4553884d09e2 0xe9219fc4b10fd2 0xae41a9884f03a2 0x131c196833f05e6) (w 0xc2435f82e50962 0xcf40b4832f059e 0x103416784b10676 0x274a0e8c169065e)) (q (w 0x1b5c48f832d86ee 0x8ca1a5c6eb0d2e 0x1ffc3e7831519c2 0x14d41bf84cd109e) (w 0x2d3c23683a50566 0x16c40e483c306ee 0x12c41a5833d1236 0x39c19782cf0d7e)))) (q (q (q (w 0x7460b481d101e6 0x1be4553863916dd 0xbcc14d83230fd2 0xc8e36686bf0962) (w 0x2dbc26882d509a5 0x1fa43f88aa7109a 0x30c16c42d58962 0xcbc42788450ffe)) (q (w 0x20f43ab84ec8187 0xd8c29b86fb0c72 0x30c5bf84d109a6 0x1d543a28481100e) (w 0xb5417a826d038e 0x1afc08c81210646 0xcbc19d85750d9a 0xbd2136c4b1059e))) (q (q (w 0x216c3b082f304a2 0x2a842a18381070e 0x1afc136885105ae 0xcbc2ba82cf0d9a) (w 0x2e84698829084a3 0x2a9c418884d16de 0x12c43f487ef0fe2 0x2bec16786cd0d7e)) (q (w 0x10e4249841a84db 0x2dbc5d086f91a62 0x212c5538ae51062 0x1b3435f84b1108a) (w 0x2472148cafb059e 0x199216ac91f1592 0xc4c396873903de 0x5f43fb88dd0df2))))) (q (q (q (q (w 0x22744b684cd01a6 0x12440b384ec81a7 0xe941bf80d307d2 0x12c40a080650522) (w 0x15d416786cd0d7e 0x44c07680e7065e 0xb541bb812115f6 0x48457d80f30902)) (q (w 0x2e844be40d382ba 0x1f345778aa71066 0xacc11987c70f8a 0x9b417883530756) (w 0x1afc258814100ca 0x724073832f059e 0x44c09080d30786 0xb6410e40d382ba))) (q (q (w 0x7cc3ff8761074a 0xcac1bf838110b6 0x3b406982d71542 0x15d464e832f04a2) (w 0x3dc38284b103a2 0xb3c36686bf02ba 0x2c9426840d38006 0x3cc53385350392)) (q (w 0x30a41a588130512 0x1a5c36b8a591446 0x1afc0b486eb065e 0x19ac4cd4141859e) (w 0x21345bf4167934a 0xddc17982d50fe2 0x30a0b4c6bf06a6 0xbcc17a81c7063e)))) (q (q (q (w 0xcbc167884f0ec2 0x134c010880c8187 0x1f1c0b480c30dfe 0xcbc16786bf0532) (w 0x2454335891e8187 0x1c6c1bf8ad282d3 0x11e40b48377074a 0x14d429b853f1a3a)) (q (w 0x21345b78b7f09a2 0x1fa43f88aa71576 0x12c406181c905ea 0x15d416786cd0d7e) (w 0x30e0908119065e 0x150c1bf8cc502d1 0x1afc061885105ae 0xcbc2ba82cf0d9a))) (q (q (w 0x5f639c8a288187 0xe941bf8d0b05ad 0x39c079816906ee 0x15d40b3832f0186) (w 0x12c400180d30282 0xb3c366815d01ee 0x7cc1f68baa8007 0x67442682188187)) (q (w 0xbd4115822f0fe2 0x1f1c190838105b2 0x1afc0ae82990fee 0x34e0e981f5059e) (w 0x50635f81c91975 0x59e4ef866b13a9 0x17340b4c3bd0ce5 0xc55782ec833b))))))) (q (q (q (q (q (q (w 0x164c246801883a3 0x2d42ab85690a46 0x107c2118081114e 0x14c23682a302de) (w 0xe940a2856d0296 0x243c14a89d5169e 0x214a05acb0f0dde 0x16c405a877103fa)) (q (w 0x39c2e884b109ce 0x5f20b7c59901e6 0x139c37780b50c3e 0x173205ac5990ba2) (w 0x5642e2865116ee 0xddc5a783a50722 0x27945368925130a 0x2bbc4188969077a))) (q (q (w 0x1dc44d5885310ae 0x5bc05a83eb0e72 0x1afc0ae84b10aea 0x74407b80030d9a) (w 0x274a05ac0f301ce 0x1b6c4ed890f052a 0x2d4375816f8d2e 0x2fa05ac00301e6)) (q (w 0x187c4ee40bf961e 0xc05f417d93aa 0x178c38a8b50817f 0x187c6148895036a) (w 0x27540be81c900a2 0x1a5c36d899513b6 0x1afc25886ef0dd6 0xae434885d883fb)))) (q (q (q (w 0x215c3b08aef0fae 0x174a10cc85b10a6 0x24d400880850406 0x160c0a28ac70292) (w 0x86458b84ed0226 0x27940b7865702ca 0x276c4ae80510dd6 0xb9425884c7132a)) (q (w 0x7f41f5840d0d9a 0x74405a80bf161e 0x6a2001c00301ee 0x16dc443887d0f9e) (w 0x2d616785ab0392 0x9fc30f85690bc5 0x2d3c56f86ef0e36 0x1a5c517892b06ee))) (q (q (w 0x254205fc7050dd6 0xe945d5851d023e 0xb3c0fa871904fe 0x1f2c1f58377169e) (w 0x26c44c8892b13d6 0x1bac34b86db197a 0x3dc25880f3017e 0x18f405a416585ca)) (q (w 0x72459588950796 0x1bbc30f8a730b56 0x26c451789eb0f96 0x1bac34b86db197a) (w 0x6a635f82e50962 0xea455382a504ed 0x1954179851d0fd2 0x2544137835306ea))))) (q (q (q (q (w 0x29cc5d58113023e 0xfac0a082cf03ea 0x26c44c889eb0f96 0x1a5c36086db197a) (w 0x12c40b281a90dd6 0xc35f82e501ee 0x5065a885e28007 0x26e423486ef0c3e)) (q (w 0x596180871b0e32 0x9a42718c9b1265 0x1ce44df8051036a 0x7d43ac88930ffe) (w 0x264c4e789c11392 0x270c4dc86ef0c3e 0x1b6c0b283711366 0x1bac34b869d0dae))) (q (q (w 0x59600180f701ce 0x134442287f91391 0x264c4d989c30d76 0x1b6c36b8abd1382) (w 0x6a634b871b0a6a 0x6a44098bdf1371 0x2f7c55e41a98962 0x1bac0d489cf03a3)) (q (w 0x150c0da89be8353 0x222c57784d10a6a 0x1aec2d589990bb6 0x273c0fa88131382) (w 0x264c4d989c31372 0x6a41bb8371121a 0x1a5c36086d70db6 0x3dc25881650dd6)))) (q (q (q (w 0x342c42f41658006 0x270c4d981f51392 0x2be40d4c993139e 0x1bac36d86d70962) (w 0x7f41b881a883fb 0x12c437586d70db6 0x7f629a87108353 0x98c38182dd0b81)) (q (w 0x270a10ccc8906f2 0x27045c889930bce 0x24ca10ec40d157a 0x7d442f826f023e) (w 0x25644e189b31392 0x8745ef8993139e 0x1a5c258871b0a6a 0x87637586db0dae))) (q (q (w 0x2b1c0a482031265 0x272442f8113023e 0x25644e189b303ea 0x8741b88993139e) (w 0x6a437586d70db6 0x12c42638165081a 0x2caa001c00301ee 0x7241e1833b0d22)) (q (w 0x154401b40f78d7e 0xde2d185a51936 0xdc45ff82c30431 0x6a62c4802482cb) (w 0x6ac64d82690b45 0xe2416b41ab9852 0x1ea446442038b06 0x2a9431e88ba8433)))))) (q (q (q (q (q (w 0x216c429871d0ec2 0x12c466784f10a6a 0xbba128c6cd0d7e 0x2a841a9885b0ec2) (w 0x9460e486cd04a2 0x13c42ed830f0e59 0x9b6429888b11ba 0x2892059c6bf0165)) (q (w 0x29a440981db043a 0x2de407384d10d76 0xdc4577869d0602 0x2cc4e28b110a6a) (w 0x18cc36086db13c2 0x9b434b84b10c6a 0x18c431a84b10aea 0x29d454686c10c66))) (q (q (w 0x87636d89e10dae 0x3454136884505d1 0x1afc16780b301e6 0x18cc31886350962) (w 0x9de5ef8c5a84db 0x2714148c3710182 0x296c196892104da 0x2a3453a89e1043a)) (q (w 0x1a5c36086d70db6 0xd3c001897f0dd6 0x80e08f82028007 0x87618a87251541) (w 0x2a64136c0030239 0x2a6214ac0030002 0xa6636a82cf0406 0x44c3e78b610291)))) (q (q (q (w 0x3cc2688251109e 0x271c38e89270a6a 0xe941d5815904fe 0x72402886bb0962) (w 0x1d0c47f82bd1532 0xa9600089891522 0xc74079811304a1 0xa941bb8655124e)) (q (w 0xa644f38bf11532 0x1444c482eb129a 0x3da128c00114c2 0x1bf44e5825105fa) (w 0x16c414a8a6100a2 0xa44d689890962 0x56207bc0030002 0xb3c101417b82f6))) (q (q (w 0xe940bd83aa84a3 0x564626820e82f7 0x16bc0bd83750caa 0xa8c0fe885082f7) (w 0x2ffc17183a501ce 0x94434089cb06e2 0x5ec4f3811f0406 0xbac30b894d0b06)) (q (w 0x18454c89891456 0x126c29a816883fb 0x23fc38885cd00da 0x174c151865104f2) (w 0x26241d283ab04ea 0x87408c863882d3 0x213420c8ab70a76 0x1fc45558aa71062))))) (q (q (q (q (w 0xbcc14d87e90fde 0x249c036849b01e6 0xda41bb85d7163a 0x25340b4835306ea) (w 0x26242588251059e 0xa44d6805114de 0x6720b4c6bf0002 0x1c4432882790a6a)) (q (w 0xe941d582a302b2 0x1fa42c18122833b 0x4b416682f3129a 0xc7462580f30226) (w 0xd4c1bb8655124e 0x23fc036849b033a 0x5a44f387430dbe 0x262425886bf1522))) (q (q (w 0x29bc0308a990b5e 0x401489ad00a2 0x80c3408cce8247 0x253429a8583023e) (w 0xa8c13a89e70e22 0xe941bc80e70eea 0x272c1b88bff05c6 0x298402881fd0246)) (q (w 0x29bc54c8061052a 0x29ec4c4815d01ee 0xc0008029135a 0x171c1a085ca81ef) (w 0x5a606a89e68247 0x26b41a381fd1695 0xc14088419d94c2 0x3540fec0db15ea)))) (q (q (q (w 0x6740418bbf13a2 0x9b453082eb1522 0x262407b84e7098e 0xc51582e514f6) (w 0x3aa107c0031532 0x5b41de82f70382 0x249c079885109a6 0x2543b08aef060a)) (q (w 0xb3c550885b10a6 0x25344f3811f0712 0x29bc0bb80d505ce 0x2a443088605135a) (w 0x2624258811d14c2 0x2a6436686bf0006 0xc53d80f7041e 0x2984060819c823b))) (q (q (w 0x2a644c48a910e72 0x4744e58a7b01ee 0x76c01e419d8006 0x26b453785af19da) (w 0x10342f686110c0a 0x272c1b8819d1522 0xc2638a7b023a 0xcc4128403d81ee)) (q (w 0xb041d1411d8d8e 0x32e20cac19502b2 0xdec652419d866a 0x1c042a8871a841f) (w 0x252c6148c9b1686 0x8764f28a5f04a2 0x872136c2251335 0x1cdc39a898502f6))))))))) (q (q (q (q (q (q (q (q (w 0x83c0ce86c70bda 0x87607b803d04da 0xa56485860f1249 0x464091801d0dfd) (w 0xcfc1de884d0242 0xb3c179829b0fe2 0xb942588a5f13ca 0x16bc4c2817b0b62)) (q (w 0xa5407987370e6a 0x83c10e835306ee 0x3dc2f6815d033a 0x48e01e86b10d8e) (w 0x6760a481fd177d 0x20c59681771282 0x7f44e8421d8bda 0x87408e89db030e))) (q (q (w 0xb9427384c7018a 0x17b40418b2d02ee 0x31408e89d4830f 0x61c4b381771276) (w 0x3dc01e81230e6e 0x2cb43c3824483fb 0x4740bd89d4843b 0x18244b381771276)) (q (w 0xda406f821d0106 0x17b409181fd06ea 0x2962091c03d01ee 0x183c53c41fd8e6e) (w 0x277a14cc9a5052b 0x5dc4a2811d01aa 0x3dc091897b0532 0x183c54a4123807a)))) (q (q (q (w 0x180c52b42999362 0x31413d429b94be 0x2efc4e8830501b6 0x28bc041817714ca) (w 0xb9427384c71546 0x259c0418b2c818b 0x9140418a2e8573 0xdd41b4878701be)) (q (w 0x17b414c82b9018a 0xf407b812314fe 0x27243078992818b 0xc6408b87108247) (w 0x5ec151894b01ce 0x2ffc13a82e3074a 0x1ac439a85af1052 0x48c644820f0bda))) (q (q (w 0x45e062803d01ee 0x3dc08b83710245 0x9ea08bc0c5007a 0x37c120412381b6) (w 0x2e0c0ed80b90f0e 0x1cdc14d417b8b5e 0x17b43dc817b0182 0x45c15c80c5007a)) (q (w 0x7f208bc0f70bda 0x270c14a89a50182 0xf407b811712f6 0x5ec4f94117818a) (w 0x299a0fec5ed139e 0x288c4e1815513fe 0x45c14c82b903fa 0xf407b85ed018a))))) (q (q (q (q (w 0x4740ca89e4818b 0x16bc0bb80b91296 0x2e62f68609130a 0x2724304898502f5) (w 0x2cf454a85ed0172 0x1034309860d1356 0x56409382e08173 0x279408e8a94822f)) (q (w 0x252c559889b022e 0x27240bb878719ea 0xda41ba80df130a 0x26ac05c8b3d06e2) (w 0x17b406286130c1a 0x87201ec03d01ee 0x183c54040b981be 0x271439b8186818b))) (q (q (w 0x180c534817b151a 0x25fc06289a71502 0x2a1400085ed14ea 0x37e01e8a250006) (w 0x269a05cc0830171 0xdd41b480b9018a 0x17b453a8a2501be 0xc01e8a850002)) (q (w 0x2e43068a808173 0xc01e8a850002 0x1f5c0e583cc807b 0x1fdc3fd8aa51752) (w 0xb3c0e485ab0d76 0x253439c82ea8173 0x1b441978a9904a2 0x2a445428029135a)))) (q (q (q (w 0x1ce41528a60818b 0x2a445428029135a 0x279c69d894d17e2 0xf6c46d40df818a) (w 0x1a7c35185cd0652 0x194410987190d2e 0xe440ac83950b8a 0x29bc35583a50756)) (q (w 0x28ac4c485d101be 0x3144f38a850052 0x1a441cd40c59532 0x80c08f85830712) (w 0x29841758347129a 0x26b436881f50e72 0x2a4432b8a850052 0x77c0ac83a481bf))) (q (q (w 0x3de4c48c6718b6 0x3dc4f380df1531 0x2a1401480c51396 0x37e2fd8a90818b) (w 0x2efc1828123130d 0x131c128824314c2 0x272c515808309ce 0x26240bb894d0612)) (q (w 0x29bc0aa81691532 0x37c4d68a910bde 0x262401e86d1018a 0x2792062c0031456) (w 0x5544e4811d01aa 0x5dc5148a6d1296 0x17b44d582b9152a 0x17fc2fb85f10002)))))) (q (q (q (q (q (w 0xf406280f78002 0x1fa45558b2e818b 0xb3c09f82f301a6 0x1b4425881f5065e) (w 0x4b418e40d38d7e 0x2bcc14e85e0822f 0x143eb869105a2 0x152429d87a905e6)) (q (w 0xcfc00e885b10ae 0x44c4758aa1199e 0x1ce45308347063a 0x279c08b894d0b06) (w 0x12c4548865701a6 0x1afc07986d102ba 0x2a645428029135a 0x262432a8353007a))) (q (q (w 0xdc44e58377124e 0x872069c003018a 0x26b43c380830692 0x17b4515898901be) (w 0x19541b4803d01a6 0x31600180c51312 0x22e0bc808b18a5 0x31601e80f70189)) (q (w 0x25344f3858317b9 0xdfc4c4851d02b2 0xef42e78a6e81a7 0x126c29a86730fe6) (w 0x9fc58e871d00da 0xd1c069825504f2 0x2a44316873914c2 0x174425883a50756)))) (q (q (q (w 0x180410b86bf081a 0x17e454840df9532 0xa64d6802901ef 0x2a14062803d01be) (w 0x47c0f140df8006 0xdfc28e89e7129a 0xd1c1d283790eea 0x195c39c8a6117fe)) (q (w 0x85c4c484b11522 0x16208eca990c02 0x272c08e89ad01ee 0x2a14062803d01be) (w 0x99c4f340df8006 0x1064089882d063a 0x2a44036849b0526 0xd1c06983a9163a))) (q (q (w 0xfac25888b514c2 0x272c54c8601042e 0xdc432a89270052 0x37c1ba836906ee) (w 0x262454280c5007a 0x17f400040038006 0xf406280030053 0x19f468983168007)) (q (w 0x5443a403d8d02 0x2712062c019001e 0xcc409c40d38166 0x3de05c832081bf) (w 0x28a206cc5f501b1 0x19ac50f411d8cd6 0x49e2fa81d28247 0x30a44ed80371269))))) (q (q (q (q (w 0x213455b403793b6 0x1b44063412d8fe2 0x4fe32c8bc2818f 0x31fa0aac1c305e1) (w 0x158c17d871b036e 0x484061416994c2 0xe601c84668187 0x19fa0bdc5f512e1)) (q (w 0x1b5459741878c0a 0x72e35986c8832b 0x2aa206fc6b301bd 0x1b444c741df8766) (w 0x7f63598cd083c7 0x972107c6d30641 0x1b4c0d84213865e 0x8762f789968363))) (q (q (w 0x24a002c0e90009 0x1b4c0fb40938a0e 0x7de35d87f281d3 0x2e3a122c32f0ec5) (w 0x1b444b242518d7e 0x976197832484ab 0x1902027c6b9009d 0xec414e42678c5e)) (q (w 0x86e365821a84eb 0x2e2101c6d50405 0x1b4c01e40b9865e 0x4fe318813e807b) (w 0x2f9213dc0f30615 0x17d405a427f8bea 0xa4e0e483cc816b 0xad214ac32f05b1)))) (q (q (q (w 0x96c3774299944a 0x1c5c34d84dd08ca 0x96e37586970ab6 0x83a0f1c5f303c5) (w 0xdc40c2420f865e 0x97635e825c830b 0x2d205cc5f50171 0xcbc14940b58d7a)) (q (w 0xa664f682988527 0x29e214dc3c317f1 0x29ca14ec6110c02 0x55a152ca2f0c3e) (w 0x6a401b41579936 0x6d201bcc9b1852 0xda0d4c7010aa2 0x74c52b40378312))) (q (q (w 0x204c4ed8a650bda 0x19ac5878a590dde 0x74e4d08a1f137e 0xa4a15accbd0dd5) (w 0xf2c15ccb3b1752 0xbd44c187e90fde 0xb3c2d586bb0392 0x17b415a89b1139e)) (q (w 0xd1c58789eb0dde 0xc283850503a6 0xad415286ee856b 0x6c215ac0030a0e) (w 0x1fdc445831709d2 0x50438c42cd83ea 0x314c04088f08283 0x5ec1de83c9084e))))))) (q (q (q (q (q (q (w 0x1fbc3f888830ebe 0xd4c32a82ef051a 0x128c2d284850282 0x6a429a802508e2) (w 0x30a434b816f0512 0xdc0e486eb126a 0x26544ae89e102ce 0xde2d88b0f068e)) (q (w 0x326c4a283891569 0x1fa45558c2900b6 0x1aec0e4812705ea 0xd4c5744167859e) (w 0x1a5c1c48141156a 0x55c3758aed1852 0xdc16781a902ce 0x16c415a834702ba))) (q (q (w 0x14140e9866b0d76 0xe6a01bc0030a0e 0x47c2c183891332 0x24cc2d585f503ea) (w 0x6ac4c989b31386 0x2c3c15a866b006e 0xc283850503a6 0x1bac36b8a22806f)) (q (w 0x266c4dc89d5024e 0x141c58782b5006e 0x5f437740378006 0x50458f89a882af) (w 0x195c6148697059a 0x29b437586bf059e 0x187c4d189c114ce 0xd1c33586ef0bda)))) (q (q (q (w 0x74c58781570d9a 0x2f420b3c5070a0a 0x160c3ff839b11ca 0xdfc49d820f023e) (w 0xbcc1a983a504de 0x7d432b82cd163e 0x17b434b8a231452 0x1bac35f82cf1592)) (q (w 0x259c4dc8a210dde 0xdc0ab81671336 0xd1c15a86cd161e 0xc282850703a6) (w 0xc4427485dc806f 0x55e36887f71116 0x59e377861f0a51 0x5be2828507143e))) (q (q (w 0x5bc0b389670521 0xde0018507006e 0xdc0b3cad9143d 0x5ee00185050a0e) (w 0x13dc0e783c904e9 0x2d6c17b84d50df2 0x1d840028aef0166 0x12c447288dd11be)) (q (w 0x47c2d582cf0d7e 0x73414c40b38b06 0xbda0bec1c1039e 0x99c0be8cc919fe) (w 0x2cc39686f90df6 0xe2414682c10736 0xd4c32a811f0b06 0x11c40bb81411276))))) (q (q (q (q (w 0x195c29a855f018a 0xb3c2d581a9036a 0x28944b38a2f1452 0xaec34b85ed0c42) (w 0xc9c14782ab057e 0x5ec37586ef15b2 0x14142838adb0d7e 0xdc10b800302ba)) (q (w 0x211201bc037038a 0x1772059c84f16be 0x12ac5da417b990a 0x5f647f84d50102) (w 0x6660a58199084d 0xbd445d868d11b1 0x2c7c5528abb03a7 0x72430387c70f8a))) (q (q (w 0x2243f6877884cf 0xaf43d4835b0c86 0x238c0e942758392 0x1e6c3d08b1f154a) (w 0x44c4938275013a 0x1a40a5814901f2 0x2a14133823300ca 0x72430382bd141e)) (q (w 0x13dc024875081f3 0x1bc3ec8b41003a 0x23ac3cc8aa70c2a 0x1fa40d282750226) (w 0x19541778927063a 0xe2c1d2835306ee 0x72407c837f0706 0x26b45078a850962)))) (q (q (q (w 0x25342c18061068e 0x2a4435f8a9905d6 0x23fc2838a2b0d56 0x141453089890e86) (w 0x522024c0370006 0x173421083db11b6 0x194438c869f174e 0xe941c881590b8a)) (q (w 0x1a9c625406f8756 0xfd427b40f98d32 0x227c3b08aa70432 0x123c32b86791152) (w 0x17b430b85a714f6 0x17342e588630c7a 0xf6c0a5803b01f2 0xc7408988eb00fa))) (q (q (w 0xddc32a8927051a 0x124537806f06a6 0x12c43a188ff057a 0x28ac4c48a0f150a) (w 0x160c0308347135a 0x141453082eb129a 0x1afc54c80030a0e 0x5f2024c0371522)) (q (w 0x5a4493816d013a 0x13dc0e181c707ce 0x2bbc3d0875705ea 0xd4c3fb87fd163e) (w 0xe2408f8a0d156a 0x1afc02489e7059e 0x28ac5078a850962 0x160c0308347135a)))))) (q (q (q (q (q (w 0x141453082eb129a 0xdc54c80030a0e 0x52405d85a48093 0x1c4403b84ab006a) (w 0x3ec1518b210596 0xb8c2358379074a 0x1244e58bff06e2 0x28ac2828a611312)) (q (w 0xd601b80030a0e 0x271c5a782c50bc5 0x36c4e88af50222 0x139c17d816b0296) (w 0xd40418a61098e 0x141417585b11456 0x12601b80030a0e 0x672030c13113a1))) (q (q (w 0x131c273806102ee 0x20c2828a611312 0xc2838a2b006a 0x30401b804914de) (w 0x2624001850514c2 0x1d6201ac037006a 0x295a01bc1f51922 0x204c52c82b30426)) (q (w 0x3cc48d8123169e 0x268453289db137e 0x2c3c001850502de 0x287a024c035081a) (w 0x12400185050a0e 0x298428280028093 0x1a740c040498092 0x180442c40618dd6)))) (q (q (q (w 0x48418b40bb83ea 0x39c50340f98672 0x26cc079890e8247 0x245407989b88263) (w 0x5ae15089ce82b3 0x5b64e180f3123d 0x5be4e080f31239 0xb3c05c892101f1)) (q (w 0x141c07980ed01ea 0x17d40fa86d50992 0x47c1c4884681db 0x6ac499895b0b06) (w 0x4c40fa80ed1332 0x564335816d161e 0x2b6a076c16f0a0e 0x5ac076890b01e6))) (q (q (w 0x1241a380350246 0x39c03080030a0e 0x1a5c1964061806a 0x204c0ac40ed8dd6) (w 0x18401a850701da 0xa42030c0030092 0xd407380610132 0x1f5c55840618092)) (q (w 0x26642d88570ffe 0xc283837702d1 0xd44e580f3124e 0xb8c03080490b32) (w 0x1844c4803501ce 0x1865cd87fa8093 0x141c56d80f30575 0x85c01a80030a0a))))) (q (q (q (q (w 0x3b602481c50092 0xc2838bbf1455 0xd4073804901da 0x894567826c806b) (w 0xd428480028093 0x29cc2f88a7e8007 0x28a42fb8a2281db 0x15442af8a0081f3)) (q (w 0xe9417c83aa8247 0xd541ad8b4082d3 0x60622e83e282fb 0xeda0cec6bd19e5) (w 0xf7422680150032 0xddc0b441ab87be 0xe1c0f78b74838b 0x2a605480c883a7))) (q (q (w 0xbba064c121175d 0x19407382330fd6 0x2a42090c149028a 0x142c2868739023a) (w 0x4742868a98823b 0xaa432a411d955e 0x55a10cc3a90756 0x248c58f82cd0e46)) (q (w 0x7d416785f50b56 0xb3433a8b7a82af 0x17ec3f78b1f1752 0x2d2112c1f5059e) (w 0x143412142678c7a 0x9d656c8c9e84db 0xd4c077826715bd 0xa941128923033a)))) (q (q (q (w 0x1bbc54a82cf065e 0x2fc15889eb197a 0x2fe3828b0f0dd6 0x224c1bf87ff041d) (w 0xacc1a982450746 0x84c0ab835b06aa 0x204c5db8a6d124a 0x29e419786eb0d36)) (q (w 0x2fc3668739043e 0x9b413a811d0a16 0x272205fc50b040a 0x1bbc4bc811d849a) (w 0x25e437741578416 0x2fc0ab826c840b 0x19bc1cf40bf8a16 0x16ac0e486bd04fe))) (q (q (w 0x82e25f84dc82af 0x32bc12142258aaa 0x93607e889a848b 0x1f5c0ce80ef0525) (w 0x1fdc3fd8b1f1752 0x582133c32f059e 0x2c40d1819b0a5a 0x339c26f80fd076e)) (q (w 0x1ac01540b189ba 0x73405180ef078e 0x2f9c3b78755011a 0xae0a8814d0872) (w 0xae01584930781 0x1b92046c59901c1 0x32e201ec03d19e2 0x325426e40a3865e)))))))) (q (q (q (q (q (w 0x672070c71719ce 0x221c3e7876118e2 0x17d40e480b501b2 0x2d60fa82cf0d7a) (w 0x1f4c3f080690e99 0x3240e9826b0702 0x2d45ba822f032a 0x97410985f504ce)) (q (w 0x25c16786d503ea 0x248a034c1c90612 0x36616780b50ed2 0x55a0a6c5671a21) (w 0x5460fa80b50cee 0x2eac18b868f02f5 0x2c426d886282af 0xda432a81e50a3a))) (q (q (w 0x9bc0a2818d06ea 0x55c089811f12a2 0x54453982a507d6 0x17b40a681f5059e) (w 0x1b0465e89eb0f96 0x1bbc34b86990d36 0x91405f86eb161e 0x2c64d88991152a)) (q (w 0x226c11a8cb311f9 0x5140c6841901fa 0xc64416814900ca 0x307c3ae82550226) (w 0x1a453688131452 0x53453c892503ea 0x1bbc34b86d70bda 0x2a042ba84e70dd6)))) (q (q (q (w 0x87c4d580a30612 0x91405f80b10e72 0x14d40d38ae080d3 0x47c070892b09de) (w 0x18840a6849707d6 0x1a5c34d8a2f13d6 0x15e44a88b0f0dde 0x139c0bb86eb15b2)) (q (w 0x2a540388a7f1322 0x4740348245017e 0x65c238802a8163 0x2d0c0fd81f90326) (w 0x2b9c04a8831034e 0x2a9c49285550aca 0xe24536885b10ae 0x1884277814d01c2))) (q (q (w 0x1a5c34d89e50bda 0x2c3c37783191296 0x282c2ba81770dd6 0x307c51489851502) (w 0x1c453c84e715b2 0x47403480b10e72 0x9da015c245017e 0x814122406986e2)) (q (w 0xae015808d0056 0x2982046c1f50cd9 0x2fe01580b19842 0x113400a83b709b9) (w 0x1a8408480fd0a4e 0x6d448985a70352 0x47605f80e18ab6 0x1124054c0730151))))) (q (q (w 0x195425680fd058e 0x339c26f803906d2 0x1c6c0a68c9719a6 0x58638084bf044a) (w 0x169c29389851686 0x5845d9417b8ab6 0x149c0bd87351322 0x2fc08e855b0b4e)) (w 0x23b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,130869245478019521155612691),(3,15033409657),(7,119860593524869),(8,954862087519248519),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,851277647694807197),(18,981897982156128310),(19,981897982156111924),(20,544992185599828041),(21,139102515896407),(22,62871669684270893469147278),(26,139096274690133),(27,2576145825246207016416985607381014),(28,108313439338637),(30,20106967032958327989299375140134764566),(34,1134994527406293116),(35,1135026966690889852),(36,109962438058089),(37,9298064336190316789884),(38,9298172442926567202940),(39,309521886043736398337828888605),(40,15099961385),(41,1212551),(43,13355892871),(44,6235476935654773530676),(45,1035947774888738918),(46,1368199),(48,3023159),(51,138553498525792),(52,139104932503720),(55,9335083936125237518498),(56,16711999657),(69,3166850113202627106908418604445470220431294481),(70,108202661339699891323461673),(71,136904298799161),(72,123709488234655),(73,31133566511758590756855830),(74,3547423),(75,1491011),(76,6957158679337665959704388629356582),(78,389300641935207681905832873525591345864708),(80,38365811920806453636391324482660539411576364630033),(81,92362802389045),(82,138549404835953),(83,981897982156013608),(84,792729751416569991),(86,99516675252369),(88,16644833376),(89,6916593860130362618856494126784550),(90,32644797613768524266119209),(91,792726454291046533),(92,93997782959226897801060393),(93,2089306092920198452038083394478102),(95,1139547060200710231),(96,1139534412930949282),(97,1785067471473855432441669295087623),(98,981897982156275784),(99,103366958029716727928602697),(100,767558490878600102642631122951),(105,8458210500013480715471594657038391),(106,139100503220386),(107,9150598490336890331256),(108,6247608631146257103082712321138729),(109,1204360),(110,117112082899092),(111,11363739317949035880468),(112,1139536065151541454),(113,108203399286036679835312166),(116,108203030288100962167349295),(117,1040457421158686884),(118,1035953267077488745),(120,107598678058758090038738980),(123,19608222563472465505014597166687494185),(124,1035937873579024456),(127,959382182505652371),(134,14429905059),(135,959366238378991749),(139,12282355871),(142,9335169511116434776151),(144,371413446070785582392838266916),(145,9335065932723455115348),(147,314467903544966805623409025044),(150,93393799624234204540772372),(152,6715425576530815139861),(155,102763306749625409194074141),(156,93091568025198314727579668),(157,968391031162069127),(159,279808000370424893023302664236),(160,1139548159980699836),(166,139104999874717),(167,15436062822),(168,2393604139115647400121797945237545),(169,981897982155915292),(170,762606125262424593148619890729),(171,160630559239934251580816217814850313961494),(172,7379508363184359145493),(173,75564874335441879278280851),(174,67),(175,1031445275242733749),(177,15033417849),(178,1139538814198784145),(179,1121519463859748936),(180,139102986404002),(181,810733703290069013),(182,8486313007608073199637),(183,8412526031313100775445),(184,8449514108801221148808),(185,959382179284066437),(186,846769649551138973),(187,139099563638943),(190,14905446626656480772125),(191,11275280424),(192,1026935627428962436),(193,1031441426750709908),(194,139103321890985),(195,13134590742770001485897),(197,123709958086813),(198,16577634437),(199,1139534415078768788),(200,11342700679),(202,11437373169657520111635),(204,8412710707491904209032),(206,93091014604860055328464916),(207,1035950524204638342),(208,12080619572),(213,1031444175731146949),(214,109959686594632),(215,1135000024628928636),(216,108202919607636518030991401),(217,499761),(218,1139548159980871900),(219,15101296847),(220,138551887913032),(226,139102986191005),(229,13872496536165005320245),(232,1139547611499823285),(234,170160459558577920281647469926857583411268),(239,32039670540121858879045636),(241,13208364209366677250121),(242,810742502202318980),(243,1026915284316102788),(244,1026919682362613892),(245,1026919682631049348),(251,257522056942897136030431387656),(254,113643491687314119574593577),(255,11812577445),(256,16711983273),(257,314463369556634417250026536991),(258,136903493329064),(259,139103322087612),(261,120960977641668),(262,8560329705974398263431),(263,11437445230550093045801),(264,819750800968704134),(265,38387195256937462955900969),(266,1035927981531652230),(268,139100033441954),(269,314468205850222213968555532350),(270,107599010140683813456879657),(271,16711024694),(272,16711139382),(273,16711131190),(274,139102919499972),(275,9297978755151536250903),(276,1441853),(278,14362320982),(285,128104447385748),(289,16643981409),(290,2031713),(292,126452361044070),(293,9335097462319430082761),(294,959348643239854192),(295,19275996696640531701791573239889805385),(296,933434598162037657476048125972),(299,93997819650032720083730440),(301,139104932864213),(302,89767428043307229095829545),(303,1026924081684324520),(304,89767022021258084362895396),(305,102266259734690),(306,9335115476717939490980),(307,93997782959210404992327709),(308,9335065932723052249140),(311,9335178527110574915743),(312,1112516666678870180),(313,108203546837467422882717769),(317,2535581006341135292618278774939677),(321,87421308928126),(322,70126147096801536703266948),(328,1139547610023370914),(330,421971238626495623837783361260723659489286),(331,136905708314793),(333,102762421305909871135760404),(334,126450884223017),(335,126941269622481847775969294),(338,1121524408776425544),(339,16040706225),(347,119688268305299409180672066),(348,8621046651157975999391358970568708),(355,102266460979345),(365,9335169517714511872120),(369,139100368945300),(375,11363464596172608667668),(390,1900515980339121061953635022913666413222415784795338588166),(392,11437260579666835849238),(396,819742001116930071),(398,12282355862),(414,1121519459363487840),(417,1040449725517078678),(418,128150638163960843855085594),(419,15100870713),(424,9298122900031526633561),(435,89071113445521),(444,139100369068205),(446,2064505),(462,2109620680803662948188856632287240),(463,19275996696640531701629421660118761508),(471,7933032307332180639879),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(488,1013427028241260745),(496,116561924391109),(497,1026932878649892996),(515,589329584920792348176835461254),(516,1035941177416278150),(517,1035945575865442438),(530,139104798671029),(542,923326993851793540),(545,932334193106534532),(547,14295416979),(548,986377388634980484),(549,819750800968704151),(550,119860593524899),(565,13490364549),(580,7896021713497137275014),(581,127555094257828),(604,8412674664949647474820),(609,1108007568822427798),(615,12544200349672429617172),(625,93696436884972440863948831),(634,12148162717),(638,122060220711062),(639,8523395679379461947524),(641,20106967047813608054895584762044809236),(651,3434472669205577010997255577311419462680887300),(654,105014904504479),(656,3449173),(659,139102516814029),(661,1139534415213011125),(663,125908377215123),(665,1031445275377049801),(668,96767896182941),(714,125906229469331),(720,1013430876867518665),(724,9298203974172413624516),(733,103915996954786),(735,13490184327),(737,70427788251393435828002964),(738,105015844151461),(745,103364965949585),(747,96768567296159),(772,125357748330601),(788,138554371571884),(795,14295474326),(797,89466598545432033873960968),(802,107599010100150317097787465),(810,139100905914530),(815,104465752670353),(817,314470321470415540720478142508),(819,11363739315200122454036),(821,16711999689),(822,13208332683068834390054),(834,113643491678315717419753528),(842,128150638416193211930918962),(853,13490380935),(866,15436030071),(883,1139534415213011140),(929,139100503163025),(931,160632552899383761503378287184471839129619),(933,13422796872),(935,126033025614159698469126149),(936,1823994134176776196),(939,3514711),(944,3547445),(950,71335072983970160288530573),(963,102266461036706),(964,2941225),(967,3416349),(970,1134989028035821620),(971,3547421),(977,128150822743997068924469279),(978,1013429776953188487),(988,98964570316852),(991,1013429776952729733),(996,314471832406338143370275766292),(999,3547433),(1003,3481959),(1014,3449141),(1018,1035945575865442455),(1023,3547447),(1025,2474681780119004701627357191184404),(1026,959377233696587923),(1033,16711983305),(1048,3481929),(1052,130568490055422470280331314),(1053,2941269),(1060,309521885785468468857410125844),(1064,2393611563733162676467502080507924),(1070,116556622078036),(1077,80273342496875),(1083,954843394345042004),(1084,1134987379439861884),(1085,80273342496894),(1087,1135024764445753439),(1088,117656268021846),(1089,3481957),(1094,3449191),(1095,231981141728482844655400983932343267865469223761395716),(1101,80273342496880),(1104,10067517575),(1106,963850593599782998),(1107,819735405523927094),(1112,810728206269186100),(1113,657604719426961424),(1121,9187514494832574906515),(1123,135803981824147),(1125,8412530547011919970441),(1128,1117012568181407864),(1130,609136020865038158979241525385),(1140,117111478722729),(1142,64080447947945132453707920),(1155,8117526758669507674244),(1160,1139534415078768836),(1169,93091014622876103306788905),(1179,117110136520868),(1180,711649014467035166),(1195,2353014560199572512209739983388680),(1217,2109620692288900960889202582781972),(1265,119989097627488584571437060),(1275,16912425057),(1280,981901280825409620),(1281,7859263343234412232836),(1358,860283745827127432),(1362,3416421),(1363,3383639),(1365,3383607),(1366,136347831435361),(1367,2040039),(1369,1044931881915957383),(1371,102762974726247580644745236),(1373,3383679),(1375,118207634505854),(1376,103366367693365725098336287),(1377,1013428127551529110),(1378,113945612209534162084184086),(1379,1228933),(1380,16711999717),(1382,139104798736604),(1386,108203214782563847118823494),(1387,120960574963893),(1388,16711753897),(1394,124826092412252981700476978),(1399,3416405),(1400,8707894651363880632489),(1401,2150190453584585897409895756611588),(1402,963870386419851397),(1408,1116974629257904180),(1409,81922072674356),(1410,81921133150260),(1412,262470492037476332793191841836),(1413,2040023),(1414,109959216545864),(1415,2039991),(1419,103366958002694580072947734),(1420,136903493451924),(1423,3416373),(1424,1116972980930379896),(1427,19275591001400993670928681107156402196),(1432,139100503318690),(1435,123709957988497),(1436,1013428126947205270),(1437,3383655),(1438,126451958227017),(1439,1107986124788383795),(1441,119860593524848),(1442,118207634505758),(1443,954846142989500446),(1444,12752117927),(1445,1117018059497611305),(1447,16979984541),(1452,8560320698775009566884),(1454,3449143),(1459,93091568025198314727579684),(1466,93696104730989123407880230),(1468,135802303979684),(1472,103366625961301253502320695),(1475,17281748995341499459412008397556727816),(1480,8412616116498780954676),(1482,130870057148278909912268808),(1492,3481897),(1494,7674777890300112208007),(1497,119860593524862),(1500,1228821),(1501,130870573684138420438614038),(1503,13490266260),(1504,1024097),(1506,118211795779732),(1507,107599010140684363347304516),(1508,262463237744553761983627837444),(1510,38085074311364760144543774),(1511,12147892357),(1513,117112082825397),(1514,14429888659),(1515,792729753027379336),(1517,841837009925958029095454613524),(1523,2150128559605231334346751075393563),(1527,136901277958196),(1529,2810153),(1531,103915996954748),(1534,767558489734897463724165423142),(1535,16980025520),(1536,1035944471051493460),(1537,108203214755541698256355366),(1541,886400735277397600362601693191),(1543,12148162693),(1547,373892954513397325449948373012),(1548,940872213290279999756806357052),(1549,12214804599),(1551,963880278937100359),(1553,3449189),(1554,138549404885105),(1555,123709823754441),(1556,139103322087625),(1558,968389382095954055),(1560,12214804534),(1562,1134986279256465449),(1563,138555109138552),(1564,16913465464),(1567,136347831435377),(1569,954842291477291049),(1570,1135043454063018097),(1572,16644022392),(1575,118211795779765),(1578,516157),(1580,79173293318185),(1582,138549404885113),(1583,98964167598132),(1584,139103523217576),(1585,107598678076773038438522948),(1590,1135043453593198689),(1591,1031442526463664276),(1594,11342610565),(1595,981902380337037398),(1597,959376683940782227),(1600,8412674679794329354372),(1603,103065427659189656555765810),(1604,12617949347),(1606,108202698242201285109932073),(1607,1108003719927611575),(1611,1139548159443828909),(1612,123709488226505),(1616,2040019),(1617,16711852165),(1619,792726454291169425),(1620,7785431311700773118084),(1621,136905708314825),(1622,74357535057427424991166601),(1625,10671497351),(1627,15033761832),(1631,1835129),(1632,8412530547011919970436),(1638,262470492037476332790507159556),(1641,1031445275242807497),(1650,71952842199211978329579463414175285270),(1651,120960574963845),(1653,13490110599),(1655,103065206037019005284663316),(1664,549710364806472495737670254724),(1668,14295728309),(1671,110512261218452),(1685,10067542025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2379550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47405f855b036d 0x58625b8ccc823b 0x264207ccb3d01f1 0x3820bdc9850e6a) (w 0x38605f855b036e 0x3f416180a9076d 0x137c67386550072 0x89438d8c97029a)) (q (w 0x12b44688701097e 0x156c0db85a70a4e 0x2a608e80bf1312 0x1c5c32781b711a1) (w 0x334c1eb82250d42 0x2fc2ad80e10152 0x1a2c27b40a9823a 0x47c1c480bf8e5a))) (q (q (w 0x1d5c470858301c3 0x5dc44887d71282 0x18ac32b827307d6 0x1bbc4ed8a6514b2) (w 0x1bac58786c10dae 0x297c52b8a1f12e6 0xea208ec02b0152 0x6541bf8381061a)) (q (w 0x1f3c064814d841e 0xb3c2ef88930ffe 0xfac0fa86570146 0x1b0419e89db14ca) (w 0x296c4fc86eb161e 0x287c05489bf1342 0xac52f811d0b62 0x2a410080a9040a)))) (q (q (q (w 0x54452f411d823a 0x26844ed89bf0146 0x295c56c8b0f040a 0x4743358a590da2) (w 0x474409802b0152 0x1bbc054402b8152 0x2a412d802b0bda 0x2a622683ba8057)) (q (w 0xa7451485fb1445 0x266c2fc89a4823b 0xda08ec11d1356 0x1d8406c40378712) (w 0x26ec04680a31126 0x1b5c21289d7146e 0x28fc51a86970db6 0x2360158003133a))) (q (q (w 0x28cc51e87391485 0x290a06cc0030056 0x65e51e81938e6a 0xac001819b947e) (w 0x1b8c04686ea8347 0xac00181a31436 0x69e58789d6811b 0x238458780e113ad)) (q (w 0x160c44887d70eae 0x290c49e82731802 0x1b4451a896b02ee 0x28f40388a3707d6) (w 0x68c046802b0006 0x236001802b1436 0xea414a82b30241 0xdfc1c083530226))))) (q (q (q (q (w 0x83c13783170192 0x1a5c0ca893d059e 0x1bac3ff87a31376 0x177c44987d70522) (w 0x27c41f581f50cae 0x18441a3896b1472 0x23406c81a3147a 0x290c366899d1436)) (q (w 0x28da064c02b0006 0x68c06480e1955e 0xc0d3802b0006 0x65a064c1a30056) (w 0x28fa090c02b0006 0x23406481210402 0x28fa046c02b0006 0x5444dd40c98326))) (q (q (w 0x68c3358a3700d2 0x3641a3808d0daa 0x267451e8a350c0e 0x322034c02b0006) (w 0x28f403489d7161e 0x28fa034c02b0006 0xc04681211026 0x28fa034c0690056)) (q (w 0xac001812115b2 0xb2015c069011a 0x2562016c0cd050e 0x7d401e40699912) (w 0xfc456a403d8cae 0xab432a408d8cb2 0x1fc06783ab0752 0x42412640c98592)))) (q (q (q (w 0x48607e887a81b3 0xf5c04186230855 0x6f465388b282a3 0x5c00680130376) (w 0x65608c89e28327 0xeea0d1c62316b1 0x17f451741a7801e 0x42414241a994fe)) (q (w 0x261406089c8837b 0x21c035874e8183 0x1ae0e783c701de 0x54007801910d5) (w 0x1372043c5510abe 0x30da077c4e5037a 0x33bc09b4035806a 0x2c9a09bc6b701e6))) (q (q (w 0x2d220dec1c7078a 0x1a642d441d38552 0x161c2a885a2844b 0x26ec00189bc846b) (w 0x293c39a8a54849b 0x2942135c23504ab 0xac11a826b161e 0x25bc001896a84d7)) (q (w 0x48c327871c84db 0xf0c63142759402 0x9fe5a58a9084ef 0x28ac12585a111a1) (w 0x26b413f8a910c22 0x1a14268424b8bda 0x1f1c5d48aef117a 0x4344b7427f8d62)))))) (q (q (q (q (q (w 0x32640158a30850b 0x156c614826b1402 0xa2612a8a50850f 0x1bc32a831d026a) (w 0xc1428003161e 0x64088406f850e 0x32640a28ac7050f 0xc144428f826a)) (q (w 0xa3c0cdcb0f0336 0x156c1358c290ac6 0x442037c06f18c2 0x3540c280db001a) (w 0x158c0378083177e 0x1b84647406f8ab6 0x2444500800318ee 0x3c1db83b90776))) (q (q (w 0x1bc0db844d0032 0x1be13586ab1852 0x45c18e81350b2d 0x169c25682070caa) (w 0x1bc13585a3036e 0x43413641178e86 0x45c0158284821b 0x156c0868b30822f)) (q (w 0x156c0cd426b822e 0x4d4476419b822e 0x3543a1826b0336 0x45c2ad8563021a) (w 0x2140a5406f80de 0x74c22540d58222 0x13ec35285ea821b 0x49c53741178dba)))) (q (q (q (w 0x2a644e58a7b13ce 0x1b142814135935a 0x1a942e581350d62 0xbcc5c8419b895e) (w 0x2bbc26884cf0d26 0x1b9446088b90ec2 0x50409a83530d62 0x13ec34b86c104e2)) (q (w 0x66e316811d0336 0x6b628981ad145d 0x172c13886a509f5 0x66c0d6813484d7) (w 0x275a09ac62d04d6 0x310c4dd8a370426 0x66e51a8a43133a 0x39c01d826b026a))) (q (q (w 0x7244ab42858c5a 0xa2635d80f31216 0x272c4e481ad0079 0x1b3c1e182891326) (w 0x5640b7816d02d6 0x9ac0cd81350262 0xa140a580650062 0x43408b811d0c5a)) (q (w 0x162c2d2847f0906 0x4cc09480d5001e 0x2c2c1f088ed0226 0x157c29a834700de) (w 0x102201ec5510ac6 0x2eea06ac47f002a 0x2d140fa88c10712 0x1b1428981fd059e))))) (q (q (q (q (w 0x2ecc053805b004a 0xb6c13480c5001e 0x43608985510abe 0x279a08ec1ad0395) (w 0x1acc13041319862 0x2c2c0e08a3f0466 0x18441ce8a3504ca 0xb3c1a98a3d1886)) (q (w 0x81c230845d00da 0x267447b89bb13ae 0xd1c0378a1b1402 0x168c2c381b70b4e) (w 0x1174132816e826b 0x242c0a9892308c2 0x37c17880f30382 0xd4c1bb82cf0d7e))) (q (q (w 0x56410384ac82b3 0xd1c08e88c10ec2 0x92a0acc049036e 0x168c2c385ed0dde) (w 0x9945d4863a82d7 0xe741798a6f0fde 0x2a4449382bd01e6 0x1174036835306ee)) (q (w 0x23fc515820708c2 0x5640b589ad11a2 0x169c5858347059e 0x1afc2d18587036e) (w 0x2c2c0378131026a 0x273c3dc89ca82b3 0x2c2c01e815902d7 0x169c01384a9007b)))) (q (q (q (w 0x9e2d18587036e 0x12a45a187351765 0x161c013815901ae 0x2c2c2d385a3036e) (w 0x1b740864027898e 0xee41dd8d0109f6 0x1efc00a8019089a 0x15442af84a50b3e)) (q (w 0x4541aa888e81af 0x2dd418a80df03e6 0x1d840e381c90386 0x72c46082510ffe) (w 0x184c16780f30712 0x2ecc60d85131272 0x3c053802502a6 0x21c06280150032))) (q (q (w 0x1694048858b05b6 0xd1c585806f012e 0x15442b1855f0a6a 0x1bc06b803c810f) (w 0x35e01384c71616 0x1694043858b04d1 0xf2013c02701ae 0x156c091858b166e)) (q (w 0xedc373403d804e 0x280400a8019089a 0x12b2043c4a90f7e 0x161c04381350a4e) (w 0xf42d385a3036e 0x100c0314027804e 0x4cc02e80730156 0x2cda01ec27510ee))))))) (q (q (q (q (q (q (w 0x7d402d40638b16 0x84413f84070456 0x29c01280490a26 0xb6c15380c5002a) (w 0x7042de803d00c6 0xb740b2871905fe 0x41c13182cb069a 0xa8c29a855101ce)) (q (w 0xe94103816905c6 0x2f5403482b306f2 0x14ac5ff8c6106e2 0x1bc1a3802705ca) (w 0x2dc04d40259616 0x32410c8a9d0952 0x2d3c0a583750caa 0x1fc1d583a90326))) (q (q (w 0xa1a013c0bd0592 0x12b42d3855b0aa2 0xb045a78027030a 0x1cd447e403d804a) (w 0x65a024c8ff1206 0x37c58f88b9023a 0x46c1a28bc880b7 0x73432e809d17ce)) (q (w 0x1ac55d82f70e5a 0x20b441880950ec2 0xf0c20a8835105e 0x2a4453786bf0d9e) (w 0x25345158a99124e 0xb3c02d8a3f150a 0x30202dc48f06fe 0x16c031c9cb18be)))) (q (q (q (w 0x17b430c80490262 0x25c34f86f10bca 0x74c146818500de 0xd4c5a7825902ee) (w 0xb041d482af0756 0x140446a83e70e2e 0x36c2628065159a 0x15bc08880d10252)) (q (w 0x169c2d1852708c2 0x39c01e844f0abe 0x2d3c01381851616 0x37a01ec0250582) (w 0x21dc3fb80f3163e 0xcc40c782cf062a 0xeec00d88b10d9e 0x4a455f88a71642))) (q (q (w 0xf40a280530226 0x9640c28b0b00de 0xdfc1d58353169e 0x6e01282c10752) (w 0x74c00d80b718e9 0x81a00dc0250582 0xf6006800f0caa 0x81c32a817b1311)) (q (w 0x1cd45a140499616 0x64468801510f6 0x2c2c00d803d0092 0x9ac304401b846a) (w 0x2b1408e403d8bda 0x30c4024c2cf0662 0x44c01e81971836 0x1202dc37f09fa))))) (q (q (q (q (w 0x22c0be8751096a 0x18f433c88a90f2e 0x195c0fc81fb0e32 0x44c0f6811714f6) (w 0x6945488a8509fa 0x18f432b8678800b 0x1ae075871914f6 0x1403580610635)) (q (w 0x2a644938a91059e 0x28fc4f388ff129a 0x13f4089809700b6 0x18c13585ed06fe) (w 0x9c0c28b0b00de 0xf842b1853508e2 0x120c24781b70ab6 0xacc1d284fd025e))) (q (q (w 0x10ec01281410756 0x6c2c585a508fe 0x279c3698a7a800b 0x50407580051836) (w 0xec3c380e7069a 0xeac1d2801d18ea 0x2c2c03786550886 0x10ec0db855b07c2)) (q (w 0x13f40948133004a 0x6c2c585a508fe 0xf41c48048800b 0x24bc4c8896b1836) (w 0x6ec4ae89591312 0x2f5a00ec4fd0226 0x1ec63a803b0582 0x4a400e8443000a)))) (q (q (q (w 0x11fc27e812f0266 0x162c2ad85a507c2 0x61400d843b036e 0x16585806f004a) (w 0x8d4614873511a1 0x2d0c58580051932 0x326411a8c291766 0xda40ad4005800a)) (q (w 0x156426e401b8e06 0x961ae8154803b 0x9e39f802b1481 0xf612d8b0b04d9) (w 0x1260dd81bf126d 0x177a02dc0dd07c5 0x18636981fb07de 0x3092031c7391309))) (q (q (w 0x261439c8973007a 0x1d044b9403d9322 0x309a035c0a5000a 0xac62e40878ab2) (w 0x25641b88068812b 0x18e031899080d3 0x254452800518b9 0x25cc01e8b211322)) (q (w 0x4c006801700c6 0x1a6172806880c7 0xb3c3f482b90fdd 0x25e2ae84e4812b) (w 0x168a053c45f0b45 0xac05240b78a9e 0x5c006803d1642 0x1ac59040a58026)))))) (q (q (q (q (q (w 0x3405288a5007a 0x2ce2006c013002e 0x1cd45904013825e 0xe942e283aa807b) (w 0x21ec585803c80d7 0x21e4398887a807b 0x110c01e8c770056 0x360068449087a)) (q (w 0x93a01ec02b152d 0x29634586890cf6 0x229205ec10909c1 0x2292060c0fb020e) (w 0x229203cc07900e6 0xa7a062c07500f6 0x32064c5db111a 0x260a068cb43001e))) (q (q (w 0x4da06bc9eb059e 0x23a41f140df86be 0x1bb434d8bd301ba 0x16e02d8bd281d7) (w 0x76407586251942 0x290c581820503b6 0x16ac1cf40eb939e 0x170c270410d83ea)) (q (w 0x3ae0758a988223 0x4240f2827903fd 0x1bbc409869b0222 0xb940f482e50dd6) (w 0x42401f8b18822b 0xfac0ab4115822a 0x2a6208bc6d503ea 0xa040f54115822a)))) (q (q (q (w 0x8e437583ab031a 0x45417286ef0c42 0xa0c0a441159532 0x8c0ba411b8212) (w 0x45407540238a72 0x8344d840eb9486 0x17b40d486130b5e 0x745d94115945e)) (q (w 0x12f42c585870356 0x26c40ee887a803b 0x4565178613022a 0x153c5d98abf1585) (w 0xec0b184bd07a2 0x290c0758c6f0a66 0x15e02b813a823b 0x16942a7855901a9))) (q (q (w 0x7427e84ff0b46 0x22e40e5851514ca 0x15c4f58667163e 0x2afc581811510f6) (w 0x2644073803b01fa 0x28bc07581c11486 0x2afc0a2401d823a 0x7425e84e1007e)) (q (w 0xfc5e2401d9486 0x255a02bcabf0076 0xd0c1998a7f1a56 0x12e464083bd13d6) (w 0x7a41728b03189e 0x29cc35784bd0382 0x3ac00e80571362 0xc40a140d59486))))) (q (q (q (q (w 0x290c02b80d50076 0x12f46878c808077 0x15e01f8abf007e 0x1b7428084050241) (w 0x2cfc4c140d5897a 0xf9c2ee81ed1606 0x39c25e86e10a02 0x1b14521803b00ae)) (q (w 0x16ac2dc887d1676 0x1abc1de81c114fe 0x456075801d14e6 0x7401d8b0300ad) (w 0x16ac06b411d9486 0x29cc0e08a7f022a 0xec02b80e7077a 0x3b408e8a43003a))) (q (q (w 0xec02b803f01aa 0x35e52180eb003a 0x30b410486271565 0x27ac13c80fd10f6) (w 0x354172833103d6 0xfc25e86e3023a 0x3ac00e803b00ae 0x260a00ec0d71486)) (q (w 0x2afc00e403b8b56 0x914532401d807e 0x74371837d0dce 0x3fa00eca4301d6) (w 0xac1be403f8982 0x3ac00e8a5500af 0xee0e4803a803b 0x25a05ec3d90179)))) (q (q (q (w 0x96c54d4097820a 0x13da06aca4314ca 0x1e8c04c87d71806 0xd1c4d781f50c02) (w 0xfac08f85830d9a 0x8c43c481b081af 0x2a4c61a865701d7 0x1b5c53e83eb03ea)) (q (w 0x28b437786eb0bda 0x1dc0398347135e 0x19407e8879035e 0x96c0a48145158e) (w 0x1ce2cc84c701aa 0x28b4133881314e1 0xd1c4d780d7062a 0x35e1c482cf0d9e))) (q (q (w 0x1f5c3ab88e1017d 0xfac13986571122 0x8045168a711526 0x21fc1c480d715b2) (w 0x29f4089812b129e 0x1bac52986d700e6 0x166406a86cf1616 0x3f443c84c70f2a)) (q (w 0x96c08289290212 0x137c0198a02817f 0x157404b80530296 0x253c06b89cc8067) (w 0x44409286210606 0x24a421083b71902 0xcc0a580530226 0x2fc03984e114fa)))))))) (q (q (q (q (q (q (q (w 0x63434d869d0dae 0x1bbc3758a5313d2 0x3544c68b0b161e 0x1ce2cc84c704b6) (w 0x25e21d84450ad5 0x273458580730499 0x273205fc9bf0342 0x1cfc06acbef0056)) (q (w 0x235c67288cc81af 0x35c05f89ca81db 0x130a05fc9cb1392 0x32a206bc6d9025e) (w 0x4240b940ff80fa 0x131465688c28223 0x1db423741158db2 0x486006889a823b))) (q (q (w 0x48e4ce8003133d 0x4be51f800314a1 0x4c607e81090885 0xa4206bc59101ad) (w 0xcbc05a406980d2 0x6e1c9801a816b 0x23209ac5630389 0x1aec13b408d8da2)) (q (w 0x9635c8024826f 0x2ca04cc6d30131 0x42c02d40b38da6 0x3b636980ec80b7) (w 0x3da01dc5f50075 0x17d408640f78da6 0x45e3008116821b 0x22a09dc0f50379)))) (q (q (q (w 0xc1be408b834a 0x18cc06989e08283 0x2ff411540d38c6a 0x54e0838c748287) (w 0x254010801f1305 0x7d412e8b67045e 0x7e0e485ab059e 0x80450d810f00b5)) (q (w 0x1b8c5868a2500b2 0x17b4375869d0d36 0x6e2010c9b90dde 0x841028a1b0006) (w 0x26e43718a2f161a 0x163405380908043 0x29e2c480b680b7 0x20ec25885070535))) (q (q (w 0x51454d80e704e6 0x290205bca71145a 0x29f454980b700e6 0x1bbc312861d0c42) (w 0x29c205bca53135e 0x215c10087d703c6 0xd4432b84b1162e 0x1cc5498a9b1482)) (q (w 0x28b405b811314a6 0x26bc0388a7d15b2 0x2abc53e40719616 0x141c25880bb016f) (w 0x24423f8046821f 0x4e00980d700b6 0x7d40638bf30461 0x2c3c4f480b700b7))))) (q (q (q (q (w 0x168c308806d0ade 0x117c5498c351202 0xd4403880510952 0x28b40398a410962) (w 0x3aa048c01314a6 0x27a40fa865707d6 0x29c45648b0f14fa 0x240429a806d03ee)) (q (w 0x12940db8a93186a 0x290404885ed008e 0x13451680730dde 0x294c54d807100a2) (w 0xbca026c48f0026 0x1afc16780f3025a 0x2b42e989cd06a6 0x1444c68a2d095a))) (q (q (w 0x11140098a5300e2 0x29040c58929087e 0x16242d18535014e 0x12c06a404d809a) (w 0x36c0a482130256 0x30d42118a7114fa 0x12ac37788130cd6 0x12e54d8071009a)) (q (w 0x12c026cb0f13d1 0x29c40938a7c8097 0x2a6c03888130cd6 0x214408988ec8123) (w 0x1afc079809106a2 0x1b340388217139a 0x15bc54d801314a6 0x24a42ac8a410a6a)))) (q (q (q (w 0x16242c780470ac2 0x27a402585a70b4a 0x3ec4654091961e 0x29e04288791026) (w 0x28b41a88c3500b5 0x85c03280a700ee 0x12c42b7807100a2 0x163c02385591482)) (q (w 0x12c2d385a50b12 0x1bbc2f6801314a6 0x1a746078b0f13d2 0x24437586d714fa) (w 0x524095887880b7 0x1a74607805b01b6 0x2da02dc0910dd6 0x2adc4228aa7018e))) (q (q (w 0x14d42b786bf01e6 0x290425885611252 0x4c1a88a2d14a6 0x16242c780470ab2) (w 0x11e02585a70b4a 0x263402380ad01a9 0x67c0cc404780b6 0x11c409866b0102)) (q (w 0x16942d3805b1966 0x1fd2009c0130096 0x5240cc84f9090a 0x12ac04085a50b4e) (w 0x132023c66b1026 0x1440a48113006e 0x204c5388013129e 0x19ac53e8a9b1526)))))) (q (q (q (q (q (w 0x454529404b80e2 0x29f401b8113023e 0x1f403b8879009a 0x19ac5388a930096) (w 0x2a6c03880511026 0xde3778013129e 0x27a41138389021d 0x2c2c5298b0f129e)) (q (w 0x29040098a9b00e2 0x4e01b8a2d00e6 0xde25f854f19a5 0x12e0098141152d) (w 0x252026c9f714c5 0x1ce454d405b8796 0x12c53180719526 0x31ec0d7814a8097))) (q (q (w 0x2904474804b1482 0x81454b40918096 0x129405780cc814f 0xe4026854f0356) (w 0x214483803f0586 0x12244658c0f10f2 0x514273898d0312 0xdb45fb80530122)) (q (w 0x52c0258a411a12 0x4443548c0e8073 0xe44a78045007f 0x5140258a410296) (w 0x11ac02988788073 0xe405340af900a 0x2440258a41015e 0x4cc09488788073)))) (q (q (q (w 0x12fc2a78ad68123 0x122427a8038814f 0xfc048804514a6 0x42c0a280530296) (w 0x1165858a968073 0x112048c13319d5 0x29040258a5306fa 0x1b8c05f40398072)) (q (w 0x196c0f885da808b 0x2de35a81d4815f 0x90412380550429 0x116022816a80ab) (w 0x2fe52a8739149d 0x7bc3ff87cf0285 0x3362dd8044818f 0x3562a8855f18ed))) (q (q (w 0x28f206bc3710089 0x8a400f40eb804e 0x43e10986bd0566 0x7e00f81b30425) (w 0x26ac051810f14f1 0x2b642f6861b14da 0x28a44f286ef1026 0x494090410f952a)) (q (w 0x330208ac5bf0223 0x3ec16f8bbf1026 0x21245ae80a0824f 0x23f40fa8a6d09c6) (w 0x2b6402389ab1026 0x152c2588a5f011e 0x39c58285830e66 0x4840488053149e))))) (q (q (q (q (w 0x29e4540815d024e 0x44c022846b0cd6 0x2de2048c6f30712 0xeac1d2825f0b8a) (w 0x28656c88130dd6 0xd4c1b780911249 0x1144f280a1008a 0x1bac1b881d08123)) (q (w 0x246048894a8143 0x2a5403b85bf0292 0x43c02280a11526 0x45404841279452) (w 0x49c09080fb028a 0x2845498a9508d6 0x246514810f008a 0x87a087c73314bd))) (q (q (w 0xea048c0910612 0xee167819d00b6 0x2f3438680c71071 0xc5c04a811f1246) (w 0x2e407b864701ea 0x16ac2fa80b50076 0x12c40e486bd03ea 0x16e05186d5059e)) (q (w 0x91204ac55d0b45 0x141be40b58122 0x15c52740b994be 0x24454880b50172) (w 0x20e041817080af 0x2d652a81411485 0x2e62a08545122d 0x2992063c02b04a9)))) (q (q (q (w 0x4c53140f58e7e 0x446088814481ef 0x18fc2a580a5009d 0xc04022404f8c0a) (w 0x32cc5e78110814b 0x128c3d281a68223 0x3c0544115894e 0x32c13e809a801f)) (q (w 0x54068409b819e 0x220c34a40198032 0x5400740a98b6a 0x15542b28018801f) (w 0x4c56c874a802b 0x286c0018a1c8197 0x2b64065825b1616 0x33e2a7820a8197))) (q (q (w 0x187c270869b0dd1 0x2f6c02540d187ae 0xdbc02241278006 0x1cc412d89ae8253) (w 0x48a095c9ab1362 0x1cc409589af000a 0x112091c9ab1362 0x17bc5e3412b840a)) (q (w 0x48e0918cb6825b 0x3ba0a1c3f9075d 0x48c4d640ef87ae 0x4e635c81388247) (w 0x112091c17f0245 0xc0c02241038206 0x55e1b2804482ab 0x1120acc36d0089))))))) (q (q (q (q (q (q (w 0xc1c022410b8216 0x3ee07d804482b7 0x112083c1070089 0x197c022416385ba) (w 0x5a6244804482cb 0x1120b5c8cb0089 0x57c02240ad815a 0x5b649b804482bf)) (q (w 0x1120b7c5950089 0x31ec0224171979e 0x46172801082e7 0x1120bacb790089) (w 0x1a4022417b89ea 0x126024804480d3 0x472069c2e501a5 0x29c022411d85ca))) (q (q (w 0x54e0a98044814f 0x11201cc0390089 0x304022403f807e 0x20e04180448183) (w 0x112050c0a10089 0xb9407740458222 0x3860708a3e81df 0xd652880351531)) (q (w 0xa52008c01100a5 0x8b452941118702 0x294a037ca4500de 0x25bc48c81350e62) (w 0x5fe1008a4682fb 0x61607080031491 0x38a0c5c257062d 0x31c07040e38d06)))) (q (q (q (w 0xc025418f800a 0x12e34e81548007 0x42c0b780c50295 0x9540958a50818b) (w 0x12c37540c5818a 0xb3c15e818a8097 0x44c0fa86d3149e 0x1bc0a289d90096)) (q (w 0xd1c50e88f90c02 0x1ec03e8079133e 0x2914032802f0062 0x2e0058aaf1492) (w 0xd4c1af826f14a5 0xc5c3fb8b1f05e6 0x1bac4cf869703ea 0x2924369896f0402))) (q (q (w 0x293a017c2cf155e 0xf0c03cca5304f6 0xec4cf80cb02ee 0x25bc0178a470b56) (w 0x1bc4ec8aaf1492 0x1afc2cc86ef0bda 0xf0c2d58078805f 0x28c50e817f02ee)) (q (w 0x2464518802f011e 0x39c08081090182 0x52c2f6811315ea 0x1bc3778ac713b2) (w 0x16645578a4912de 0x9c437640098012 0x2c004402f8c42 0x220452940098b32))))) (q (q (q (q (w 0xd1c00f400b80d2 0x77a00fc6bd133e 0x135417b8187039e 0x14843f68c2300c2) (w 0x22c3c687911676 0x6d429a80d508e2 0xeac1a98655051a 0x36c03f823d11f2)) (q (w 0x24fc1e188a501e6 0x28c4008817d0d2e 0x1cc375813502ee 0x293c398865714a6) (w 0x1af4167801f0196 0x27d44b78a4b0016 0x291c0048aaf1492 0x1bbc2f6806f13b2))) (q (q (w 0x2e52a8a510b32 0x6c1ba82c70bad 0x6cc118401b8ba6 0x1fec58f8ba905e6) (w 0x24fc1c4820f0fee 0x36c03280850036 0xb3c07986bf114a 0x4d4518817d0022)) (q (w 0x1cc4529807300d2 0x29540fa8a4f0d3a 0x276440986eb0bda 0x29244b7806f0dde) (w 0x2c0048599155e 0x8041a3899f14a2 0x1aa004ca510016 0x187c042400b82c6)))) (q (q (q (w 0x14c025816b0062 0x1bac34e86ef0296 0x2405f8a448023 0x26a00dc2550013) (w 0x60a00fc43b094a 0xa2c0204031820a 0x311201dc1e10b9a 0x18a42e6801d06fa)) (q (w 0xee352803b098e 0xec063802b14a1 0xee425e840d00ae 0x10ec21383fd0262) (w 0x14bc07f842b0c3e 0x25a01dc06307ae 0x42c0a340418056 0x12f401d840b00be))) (q (q (w 0xf5c213842b0c2e 0x186297806301fe 0x102c02f84d9028d 0x109c2158617097a) (w 0xec03180ff07ae 0x169c531405f8a5e 0x103402b89f70e76 0x1cfc0438a6080d7)) (q (w 0x193c02b806b152e 0x3c030805f023a 0x544215861f0076 0x12fc35283d7081a) (w 0x3e297806301fe 0x298201dc45f0ad5 0x187c02fca97155a 0x3c08a803b01de)))))) (q (q (q (q (q (w 0x186031852f097e 0x2bc40eb84610c51 0x3c35283d70346 0x4140688c3880d7) (w 0x132030c06b00c2 0x18c08a8007800e 0x184007852f097e 0x1a440578516809b)) (q (w 0xbbc17981c3038e 0x1ae015800880c3 0x13602684bd018e 0x314015817b0075) (w 0x3c08a804d02be 0x18c35484bf097a 0x2eb400c400f8a5e 0xf5c01b85590f4a))) (q (q (w 0x14bc090807719a6 0xea00cc00f017a 0x13f421380150a4a 0x1dc09984010286) (w 0x9540158006806f 0x14bc0908019006e 0x3c0188cd3017a 0x32ac02f400787ae)) (q (w 0x107423f8015044a 0x117c00383d70032 0x31b201dc00f19a6 0x565488a61002a) (w 0xec214861f0082 0xdc003800900ee 0x2f429781210032 0xf5c007803119a6)))) (q (q (q (w 0x187c1fe80148063 0x1c018842b084e 0x14bc09080770032 0x3c66980bd07ae) (w 0x3e39f803c800f 0x1aa00ac005018d 0x7a00cc015000a 0x2bcc605401f8156)) (q (w 0xb4416981c700c2 0xbcc17786870d22 0x1cbc51f40318c02 0xe201dca43006f) (w 0x2c2c058403d8e76 0x2c2c62440418036 0x141be80050072 0x912002c01b0082))) (q (q (w 0x16002801b1616 0x2a52007c00f14c1 0x1cc407a401b821e 0x139c39780b48083) (w 0x13401a8a3e809b 0x2c052404d89ce 0xac01c400b82b6 0x12c405d8a7e8057)) (q (w 0x27ac00e8951023e 0xe439d8c3e80bf 0x2c206805701ae 0x2efc0a580810022) (w 0x279405d8a7880c3 0x12c4283805f0e62 0x1cc400e405f955e 0x5941bf805f147a))))) (q (q (q (q (w 0x44c0258011015a 0x514010812b00c6 0x2c06b8039000a 0x290a008c12300c2) (w 0xb202fc01d02da 0x138406e81ab094a 0x5c4053816d03ce 0xe401b805e805b)) (q (w 0x50401a403781ae 0xab40168037006b 0x39406682c702ca 0x139c09e8169002e) (w 0x55c0ac8129000a 0x51402980110016 0x1cec51e4017808a 0x35c01d8038805b))) (q (q (w 0x21201bc0110016 0xfe0a5803f00a6 0x139c0088035006d 0x18400b803f000a) (w 0x1427380348023 0x1bbc11d804a802f 0x4f40b9803a806b 0x139c0dd82370bae)) (q (w 0x122c066403782b2 0x5cc026403b80c6 0xe400284e7027a 0x1245a3403f81ae) (w 0xea401f81890a3a 0x54c01b803b047a 0x14029814b028a 0x5c06b803902b2)))) (q (q (q (w 0x2c0308011006a 0x3e000800e8023 0xd606b873f0071 0x35c01a806714c9) (w 0xe201ac00b0022 0x4400580d70036 0x2a1402c4011806a 0x1cc401c401b8002)) (q (w 0x2a6454880d7006b 0xdf40088b0f0016 0xe2005c00b01ae 0x42c0a08019005a) (w 0x22a008c0050016 0x196c32c831118aa 0x235c07687ff0f2e 0x1164044813e805b))) (q (q (w 0x1f5c0bc84d501c6 0x1fdc3fd878f15de 0x1bd437b8709062e 0xde2a586b70d1a) (w 0x49c0368b95109d 0x1c4a01dc0030d6e 0x5d40168353006e 0x25440e08113034a)) (q (w 0x16fc31f810d0292 0xec01082a500ee 0x1b44073815d057a 0x3ec00686b70962) (w 0x24ac2a586eb020e 0x7d41a380030206 0x1bbc2f680590246 0x2c3c4f58a8d000a))))))))) (q (q (q (q (q (q (w 0x2c0088b031532 0x228460b8a2e8043 0x152c0108903008e 0x39c0068a991256) (w 0x1adc07d8103020e 0x2c0088b030006 0x2ca006ca95000a 0x7d45c081b10e56)) (q (w 0x48c1a38aa71676 0x141c0938059108a 0x28f454089250d6e 0x2442f683eb13ca) (w 0x1a458786ef0026 0x42c08180e7000a 0x44548800d0016 0x139c09780348043))) (q (q (w 0x34008810b000a 0x4a008c00b0042 0x8400880690e62 0x10401c400d801a) (w 0x12008c00d0142 0x442fd800d001e 0x3c39d8b00801f 0x14015800b0022)) (q (w 0x103402b400f8246 0x2007c00f0023 0x2b6400d40138bee 0x2b64537401b800a) (w 0x14009801b0bde 0x44031800f0106 0x4e0138a32801f 0x2c0858011001e)))) (q (q (q (w 0x28ca007c00d000a 0x2c085800501d6 0x3d40014011801a 0x1cc400680050022) (w 0x6e00280110006 0xc35b80b90f91 0x42c08180e714be 0xfac00680110016)) (q (w 0x86002801b0122 0x6e010801b1529 0x1451580f90001 0x6c008800f0ba2) (w 0x6c2fe8aac801f 0x140088003001e 0x840008aac8043 0x6c00280110006))) (q (q (w 0x40148a608003 0x34008801b001e 0x63c01e4001800a 0x4005810b01c2) (w 0x1400b8012801b 0x5c006800b0216 0x360058017160a 0x42c0c2814f0071)) (q (w 0x3455786e309ce 0x600280010016 0x45a002c0cb02cd 0x2e16781230146) (w 0x80454a804f14e5 0x37c04780a3145e 0x411182cf0962 0x48a006cbc114ca))))) (q (q (q (q (w 0x29fc06582a500b6 0x2e1a007ca8d155e 0x28c24d806d03ea 0x2a5415989030246) (w 0x4629c83670046 0x2a54539863f026d 0x2c4298201154a 0x444a8811f1582)) (q (w 0x141c1f5800d1256 0x29fc37785ed001e 0x2abc031800114ca 0x1cc4006cbc10446) (w 0xf0c38780a8801f 0x29b418c85ab0126 0xc2425886bf001e 0x88c36a8001059e))) (q (q (w 0x1bbc2f6800d0de6 0x49c2d58c86801f 0x1afc4928a6d01e6 0x3c01187310962) (w 0x1b5400082cf00c6 0x1884111800d0de6 0x3455782490dde 0x83a002cbc1000a)) (q (w 0x34c55582f50222 0x8c43e387c5163e 0x5140a480e700ca 0x7d400581130232) (w 0x1b5418486bf02ba 0x12c406186ef0bda 0x48c00082cf0146 0x14e41598249001f)))) (q (q (q (w 0x88c0068aaf00c6 0xadc55b4011800a 0x39c1bf821b0166 0x65415981450752) (w 0x2c1f5800f0226 0x247c490800f83ea 0x37c0068aaf02ba 0x48c09d86ef0bda)) (q (w 0x88c00280a3059e 0x4e00084b10d7e 0x444a28947001d 0x2abc0ae813b0026) (w 0x80c09184b10d7e 0x416780050146 0x1bbc2f68223001a 0x3e3988090800b))) (q (q (w 0x3a002c00d000a 0x1600680050a0e 0x14006cb0b0011 0xc00640058dc6) (w 0x3da001c0050dc6 0x2c2c035400580e2 0x28f2002c0050dc6 0x39c09c400f8006)) (q (w 0xc42e80048023 0x1cc4002400f801e 0x5e39980048027 0x6e557801314f1) (w 0x3232010c1050065 0x2643eb84f70d1e 0x7d42c183890f46 0x49409183471296)))))) (q (q (q (q (q (w 0x320409081130402 0x1a6c3658053028a 0x2c2c60f86e30012 0x634048840d0036) (w 0x279437785ed0dd6 0x3c00b8a5f161e 0x2ea40a640238026 0x4e43f487ef1556)) (q (w 0x6c0ae805103ea 0x1b8c58580091502 0x2c3c4f286ef0bda 0x297c010892506be) (w 0x40028063002e 0x8c06c804301ce 0x2b92013c013001e 0x1d1c3f483c702c2))) (q (q (w 0xa62d582f701e2 0x694331853d1005 0xb243c388fd066e 0xa40e081cd047e) (w 0x1f5c32281e30cc2 0x1bcc35c815d1106 0x103460f8a810d96 0x279416785ed0122)) (q (w 0x18c010892506be 0x10c0738001000a 0x2c3c18c807500ba 0x3640c8894b0b06) (w 0x3c58580090046 0x188453685ab0dc6 0x297c37780270246 0x6e00d8013002e)))) (q (q (q (w 0x8fc04e82c911f9 0xbdc0e081cf039a 0xe2400d879f0fde 0x252c18c8a6d0b06) (w 0x48c0c8862100ea 0x39c06c805d004e 0x84492835f0046 0x2c3c00489e5059e)) (q (w 0x2a0452f8b0b0dde 0x1b8c0ae8013002e 0x400286b900c6 0x4e54a8009801e) (w 0x24ac1af80110289 0x7d418b81130c6e 0x1400082cf0146 0x2abc0048a7f0da2))) (q (q (w 0x48c3f787fb001e 0x5e00482208023 0x18a412982c500a9 0xbc34c83dd0b92) (w 0xc240088621052e 0x143828aaf002e 0xc0078009003a 0xe1404f80c88037)) (q (w 0x240c045865b03f2 0x8fc238801f0566 0x64402e8bb312a2 0x1cfc53280cf0ab2) (w 0x24ac43d835f00ea 0x39c08281090a6a 0x57446384e109ba 0x2a34001801d0002))))) (q (q (q (q (w 0x142d587930da2 0x29fc00d8a730bde 0x4c0078aaf0012 0x136c2d3401f8d36) (w 0x3c0c68c810302 0x142c05b40218d36 0x7c1de802114ca 0x29cc2f785ab000a)) (q (w 0xfac20680130036 0x1bac557800914fe 0x7e56c8a2e8037 0x6e00b80090036) (w 0x2400d80110441 0x2f345dc80308023 0xc5c0128113023e 0x5743ff8761041e))) (q (q (w 0xb3c3688a8d0d72 0x6c432d81f50146 0xfac2fd87d7002e 0x8745398007145e) (w 0x444418001000a 0x2453f80130246 0x316200dc00f155e 0x3f4118887b1142)) (q (w 0x524563814500ca 0x4c2fd80111752 0x5c0fa80010146 0x3c557800914fe) (w 0x328c14140218246 0x8600780090042 0x14d4495835f1831 0x15bc53285a3012a)))) (q (q (q (w 0x47c00584f70a16 0x216c46b802112a2 0x6c4344868f0036 0x28bc1f58017191a) (w 0x17ec10e8a73000e 0x400286b90246 0x2abc0048a7f0da2 0x1f5c4418013001e)) (q (w 0x1bd440140078022 0x240c19b81a51612 0x1d411f82c90f0e 0x14d4495887b06be) (w 0x137407381050212 0x7b40e688c709c2 0x191407485b7077a 0x18fc096866d011a))) (q (q (w 0x80434d8a730b56 0x1ae4031815d0dd6 0xc00e8001000a 0x443eb8883151a) (w 0x29fc00985f9000e 0x25440078aaf0012 0x1c004801f0012 0x3c08d814a8003)) (q (w 0xa0c22340038012 0xc03a807b10f6 0x3c00380170002 0x6371800d0012) (w 0xe1be8015197d 0x90c53080191889 0xc0008a991522 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h64 h76 h80 h92 h96 h108 h120 h122 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2379550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,Z4089,Z962,Z962⟩,Z1800,Z2657⟩,⟨⟨(R u76 Z185 76),Z3778,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u85 Z1107 85),(R Z4154 u120 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1986 101),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z496 76),Z3916,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1337 u92 92) u122 122),(R Z2220 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z716,Z4008,Z716,Z716⟩,Z1566,Z2400,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z4106,Z997,Z997⟩,Z1860,Z2688⟩,⟨⟨Z309,Z3827,Z309,Z309⟩,(R u85 Z1156 85),Z2035,(R u121 Z2940 121)⟩,⟨⟨Z532,Z3955,Z532,Z532⟩,Z1386,(R u37 Z2296 37),(R u64 Z3215 64)⟩,⟨⟨(R Z774 u80 80),Z4025,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z2483 u80 80) u108 108),Z3465⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,⟨(R Z1037 u92 92),Z4122,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1892 101),Z2765⟩,⟨⟨Z375,Z3864,Z375,Z375⟩,(R u96 Z1213 96),(R u121 Z2100 121),Z2999⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3972,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u21 Z1462 21),Z2341,(R u64 Z3281 64)⟩,⟨⟨Z883,Z4042,Z883,Z883⟩,Z1724,Z2580,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1073 85),Z4138,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1934 101),Z2823⟩,⟨⟨(R u65 Z443 65),Z3884,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),(R (R Z2167 u108 108) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R Z669 u69 69),Z3991,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1520,Z2370,Z3339⟩,⟨⟨Z928,Z4059,Z928,Z928⟩,Z1760,Z2620,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z4094,Z970,Z970⟩,Z1814,Z2661⟩,⟨⟨Z261,Z3784,Z261,Z261⟩,⟨(R u85 Z1111 85),Z4158,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z500 76),Z3942,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1341,Z2226,(R u64 Z3162 64)⟩,⟨⟨Z724,Z4012,Z724,Z724⟩,Z1572,Z2412,Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1010,(R Z4110 u120 120),Z1010,Z1010⟩,(R Z1868 u108 108),(R Z2695 u120 120)⟩,⟨⟨Z332,Z3832,Z332,Z332⟩,(R u85 Z1166 85),Z2052,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z542 76),Z3959,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1391 u92 92),(R u101 Z2313 101),Z3227⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2488,Z3471⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1044 21),Z4126,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1898 101),Z2776⟩,⟨⟨(R Z400 u80 80),Z3871,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1225 96),Z2133,(R u57 Z3003 57)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z3976,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u85 Z1481 85),Z2347,Z3319⟩,⟨⟨Z898,(R Z4046 u120 120),Z898,Z898⟩,Z1729,(R Z2589 u122 122),Z3510⟩⟩,⟨⟨⟨Z153,Z3754,Z153,Z153⟩,⟨(R u21 Z1078 21),Z4142,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1939 101),Z2832⟩,⟨⟨Z465,Z3898,Z465,Z465⟩,Z1299,Z2179,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z681,Z3995,Z681,Z681⟩,(R u96 Z1530 96),Z2375,Z3372⟩,⟨⟨Z933,Z4063,Z933,Z933⟩,Z1770,Z2644,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z4098,Z983,Z983⟩,Z1822,Z2666⟩,⟨⟨(R Z270 u5 5),Z3791,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1131 21),(R Z4162 u120 120),(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z2016,(R u57 Z2927 57)⟩,⟨⟨Z510,Z3947,Z510,Z510⟩,Z1362,Z2235,(R u64 Z3174 64)⟩,⟨⟨Z746,(R Z4016 u127 127),Z746,Z746⟩,(R u96 Z1580 96),Z2421,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,Z4114,Z1014,Z1014⟩,(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z343,Z3840,Z343,Z343⟩,Z1180,(R u57 Z2067 57),(R u57 Z2949 57)⟩,⟨⟨(R u76 Z546 76),Z3963,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1398,(R u101 Z2322 101),(R u64 Z3266 64)⟩,⟨⟨Z830,(R Z4033 u127 127),Z830,Z830⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4130,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1906 37),Z2797⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,(R u57 Z1242 57),Z2140,(R u57 Z3013 57)⟩,⟨⟨Z622,(R Z3980 u127 127),Z622,Z622⟩,Z1496,Z2358,Z3325⟩,⟨⟨Z906,Z4051,Z906,Z906⟩,Z1749,Z2594,Z3517⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u21 Z1084 21),Z4146,(R u21 Z1084 21),(R u21 Z1084 21)⟩,Z1958,Z2862⟩,⟨⟨Z477,Z3902,Z477,Z477⟩,Z1310,Z2193,Z3105⟩,⟨⟨Z692,Z3999,Z692,Z692⟩,(R u96 Z1539 96),Z2383,Z3394⟩,⟨⟨Z943,Z4081,Z943,Z943⟩,Z1782,Z2649,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z4102 u127 127),Z990,Z990⟩,Z1843,Z2677⟩,⟨⟨(R Z296 u69 69),Z3817,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u21 Z1142 21),(R Z4166 u127 127),(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2029,(R u121 Z2936 121)⟩,⟨⟨Z528,Z3951,Z528,Z528⟩,Z1366,(R u37 Z2278 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z768,Z4021,Z768,Z768⟩,(R u96 Z1587 96),Z2435,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,Z4118,Z1028,Z1028⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3859,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1194,(R u57 Z2080 57),(R u57 Z2953 57)⟩,⟨⟨Z556,Z3968,Z556,Z556⟩,(R u21 Z1449 21),Z2335,(R u64 Z3272 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4038,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2565,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1065 85),Z4134,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1912 37),Z2812⟩,⟨⟨Z429,Z3880,Z429,Z429⟩,Z1256,Z2150,(R u121 Z3028 121)⟩,⟨⟨Z647,Z3984,Z647,Z647⟩,Z1510,Z2366,Z3329⟩,⟨⟨Z923,Z4055,Z923,Z923⟩,Z1753,Z2615,Z3525⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3773,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1103 85),(R Z4150 u120 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1970 37),Z2882⟩,⟨⟨(R u76 Z486 76),Z3908,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1314,Z2214,(R u57 Z3117 57)⟩,⟨⟨Z697,Z4003,Z697,Z697⟩,Z1544,Z2392,Z3408⟩,⟨⟨Z954,Z4085,Z954,Z954⟩,Z1796,Z2653,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,Z4090,Z967,Z967⟩,Z1809,Z2658⟩,⟨⟨(R u76 Z187 76),Z3780,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u85 Z1108 85),(R Z4155 u120 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1987 101),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z497 76),(R Z3917 u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1338 u92 92) u122 122),(R Z2221 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R Z719 u80 80),(R Z4009 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1569,Z2401,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1001,Z4107,Z1001,Z1001⟩,Z1863,Z2689⟩,⟨⟨(R Z323 u5 5),Z3828,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),Z2042,(R u121 Z2941 121)⟩,⟨⟨(R Z533 u12 12),Z3956,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1388 u92 92),Z2299,(R u64 Z3220 64)⟩,⟨⟨(R Z775 u80 80),Z4026,(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3467⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R Z1039 u92 92),(R Z4123 u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1894 101),Z2766⟩,⟨⟨Z376,Z3866,Z376,Z376⟩,(R u96 Z1216 96),(R u121 Z2102 121),(R u57 Z3000 57)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3973,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u21 Z1467 21),Z2342,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z894,Z4043,Z894,Z894⟩,Z1726,Z2583,Z3506⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4139,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1936 101),Z2824⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),(R Z2168 u122 122),Z3052⟩,⟨⟨(R Z670 u69 69),Z3992,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1524 u32 32),Z2371,Z3341⟩,⟨⟨Z929,Z4060,Z929,Z929⟩,Z1761,Z2641,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z4095 u120 120),Z971,Z971⟩,Z1817,Z2662⟩,⟨⟨Z262,Z3786,Z262,Z262⟩,⟨(R u85 Z1112 85),Z4159,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z501 76),Z3943,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1349,Z2228,Z3166⟩,⟨⟨Z734,Z4013,Z734,Z734⟩,Z1573,Z2413,Z3446⟩⟩,⟨⟨⟨Z61,Z3651,Z61,Z61⟩,⟨Z1011,Z4111,Z1011,Z1011⟩,(R Z1870 u108 108),(R Z2696 u120 120)⟩,⟨⟨Z333,Z3833,Z333,Z333⟩,(R u85 Z1167 85),Z2055,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z543 76),(R Z3960 u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1392 u92 92),(R u101 Z2316 101),Z3231⟩,⟨⟨Z792,(R Z4030 u120 120),Z792,Z792⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u57 Z2490 57),Z3475⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3712,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1046 21),Z4127,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1901 101),Z2777⟩,⟨⟨(R Z401 u80 80),Z3872,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1231 u120 120),Z2135,(R u57 Z3010 57)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R Z3977 u120 120),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u85 Z1487 85),Z2348,Z3321⟩,⟨⟨Z899,Z4047,Z899,Z899⟩,Z1732,(R Z2591 u122 122),Z3512⟩⟩,⟨⟨⟨Z154,Z3756,Z154,Z154⟩,⟨(R u21 Z1080 21),Z4143,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1940 101),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z466,Z3899,Z466,Z466⟩,Z1302,Z2188,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z683,Z3996,Z683,Z683⟩,Z1533,Z2379,Z3384⟩,⟨⟨Z934,(R Z4064 u127 127),Z934,Z934⟩,Z1773,Z2646,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z4099,Z985,Z985⟩,Z1839,Z2667⟩,⟨⟨Z284,Z3792,Z284,Z284⟩,⟨(R u21 Z1133 21),(R Z4163 u120 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z2022,(R u57 Z2928 57)⟩,⟨⟨Z512,Z3948,Z512,Z512⟩,Z1363,Z2237,Z3183⟩,⟨⟨Z747,Z4017,Z747,Z747⟩,(R u96 Z1582 96),(R Z2431 u127 127),Z3455⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,Z4115,Z1015,Z1015⟩,(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z344,Z3841,Z344,Z344⟩,Z1182,(R u57 Z2070 57),(R u57 Z2950 57)⟩,⟨⟨(R u76 Z547 76),Z3964,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1403,Z2325,(R u64 Z3267 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4034,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2551,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1060 85),Z4131,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1907 37),(R Z2802 u120 120)⟩,⟨⟨(R u1 Z408 1),Z3876,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),Z2141,(R u57 Z3014 57)⟩,⟨⟨(R Z640 u5 5),Z3981,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1500,Z2359,Z3326⟩,⟨⟨Z908,Z4052,Z908,Z908⟩,Z1750,Z2606,Z3521⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3765,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1085 21),(R Z4147 u127 127),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1959 37),Z2863⟩,⟨⟨Z478,Z3904,Z478,Z478⟩,Z1311,Z2194,(R u57 Z3106 57)⟩,⟨⟨Z694,Z4000,Z694,Z694⟩,(R u96 Z1540 96),Z2387,Z3399⟩,⟨⟨Z944,Z4082,Z944,Z944⟩,Z1783,Z2650,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3637,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z4103,Z992,Z992⟩,Z1844,Z2681⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1143 21),(R Z4167 u127 127),(R u21 Z1143 21),(R u21 Z1143 21)⟩,Z2030,(R u121 Z2937 121)⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,Z1367,(R u37 Z2284 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z771 u80 80),Z4022,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1591,(R u64 Z2438 64),Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,Z4119,Z1031,Z1031⟩,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1195,(R u57 Z2083 57),(R u57 Z2954 57)⟩,⟨⟨Z558,Z3969,Z558,Z558⟩,(R u21 Z1452 21),Z2336,(R u64 Z3275 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4039,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2567,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1066 85),Z4135,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1913 37),Z2813⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),Z2161,(R u121 Z3029 121)⟩,⟨⟨Z656,Z3985,Z656,Z656⟩,Z1517,Z2367,Z3330⟩,⟨⟨Z924,Z4056,Z924,Z924⟩,Z1754,Z2616,Z3530⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3774,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1104 85),Z4151,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1971 37),(R u57 Z2915 57)⟩,⟨⟨(R u76 Z488 76),Z3909,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1320,(R Z2217 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z703,Z4004,Z703,Z703⟩,Z1545,Z2394,Z3410⟩,⟨⟨Z956,Z4086,Z956,Z956⟩,Z1797,Z2654,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z968,Z4092,Z968,Z968⟩,Z1811,Z2659⟩,⟨⟨Z190,Z3782,Z190,Z190⟩,⟨(R u85 Z1109 85),Z4156,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1995 101),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z498 76),Z3940,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1339 u122 122),Z2224,Z3158⟩,⟨⟨(R Z720 u80 80),(R Z4010 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1570,Z2406,Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,(R Z1865 u108 108),Z2693⟩,⟨⟨(R Z326 u5 5),Z3829,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1158 85),Z2046,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z539 76),(R Z3957 u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1389 u92 92),(R u101 Z2304 101),(R u64 Z3221 64)⟩,⟨⟨Z779,Z4027,Z779,Z779⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3469⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1040 u92 92),Z4124,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1895 101),Z2770⟩,⟨⟨Z377,Z3868,Z377,Z377⟩,(R u96 Z1219 96),(R u121 Z2106 121),(R u57 Z3001 57)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z3974,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1470,Z2345,Z3317⟩,⟨⟨Z896,Z4044,Z896,Z896⟩,Z1727,Z2586,Z3508⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨Z1076,(R Z4140 u127 127),Z1076,Z1076⟩,(R u101 Z1937 101),Z2829⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R (R Z2169 u108 108) u122 122),Z3076⟩,⟨⟨Z671,Z3993,Z671,Z671⟩,(R u96 Z1527 96),Z2372,Z3351⟩,⟨⟨Z930,(R Z4061 u120 120),Z930,Z930⟩,Z1763,Z2642,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z4096 u120 120),Z972,Z972⟩,Z1818,Z2664⟩,⟨⟨Z264,Z3787,Z264,Z264⟩,⟨Z1129,(R Z4160 u127 127),Z1129,Z1129⟩,Z2009,(R u57 Z2925 57)⟩,⟨⟨Z502,Z3944,Z502,Z502⟩,Z1355,Z2229,Z3167⟩,⟨⟨Z735,Z4014,Z735,Z735⟩,(R Z1574 u32 32),Z2415,Z3451⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1012,Z4112,Z1012,Z1012⟩,(R u37 Z1873 37),(R Z2698 u120 120)⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,(R u85 Z1169 85),(R Z2060 u120 120),(R u57 Z2947 57)⟩,⟨⟨(R u76 Z544 76),Z3961,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1393,(R u101 Z2317 101),Z3237⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4031,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1659,Z2511,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1050 21),Z4128,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2778⟩,⟨⟨(R Z403 u80 80),Z3873,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1235,Z2138,(R u57 Z3011 57)⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,(R u85 Z1488 85),Z2353,Z3322⟩,⟨⟨Z901,Z4048,Z901,Z901⟩,Z1734,(R Z2592 u122 122),Z3514⟩⟩,⟨⟨⟨Z160,Z3757,Z160,Z160⟩,⟨(R u21 Z1081 21),(R Z4144 u120 120),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1941 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z469,Z3900,Z469,Z469⟩,Z1305,Z2191,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z687,Z3997,Z687,Z687⟩,(R u96 Z1537 96),Z2380,Z3385⟩,⟨⟨Z936,Z4079,Z936,Z936⟩,Z1774,Z2647,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4100,Z988,Z988⟩,Z1841,Z2675⟩,⟨⟨Z289,Z3810,Z289,Z289⟩,⟨(R u21 Z1140 21),(R (R Z4164 u120 120) u127 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z2027,(R u57 Z2929 57)⟩,⟨⟨Z524,Z3949,Z524,Z524⟩,Z1364,Z2240,Z3204⟩,⟨⟨Z748,Z4018,Z748,Z748⟩,(R u96 Z1584 96),(R Z2433 u127 127),Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z4116,Z1018,Z1018⟩,(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1188,(R u57 Z2074 57),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z548 76),Z3965,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1409,Z2329,(R u64 Z3269 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4036,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),Z2562,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1062 85),(R Z4132 u127 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1910 37),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1248 57),Z2142,(R u57 Z3015 57)⟩,⟨⟨(R Z644 u5 5),Z3982,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1506,Z2361,Z3327⟩,⟨⟨Z920,Z4053,Z920,Z920⟩,Z1751,Z2607,Z3522⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3767,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u21 Z1086 21),Z4148,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1960 37),(R u64 Z2868 64)⟩,⟨⟨Z479,Z3905,Z479,Z479⟩,Z1312,Z2195,(R u57 Z3111 57)⟩,⟨⟨Z695,Z4001,Z695,Z695⟩,(R u96 Z1541 96),Z2388,Z3401⟩,⟨⟨Z945,Z4083,Z945,Z945⟩,Z1785,Z2651,Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z994,Z4104,Z994,Z994⟩,Z1850,Z2682⟩,⟨⟨Z305,Z3825,Z305,Z305⟩,(R u21 Z1144 21),Z2031,(R u121 Z2938 121)⟩,⟨⟨Z530,Z3953,Z530,Z530⟩,Z1381,(R u37 Z2287 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z772 u80 80),Z4023,(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1605 u127 127),Z2457,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,(R Z4120 u120 120),Z1034,Z1034⟩,(R u101 Z1890 101),Z2753⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,Z1201,(R u121 Z2093 121),(R u57 Z2955 57)⟩,⟨⟨Z564,Z3970,Z564,Z564⟩,(R u21 Z1456 21),Z2339,(R u64 Z3276 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4040,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1712,Z2574,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1068 85),Z4136,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1932 101),Z2814⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R (R Z2164 u108 108) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R Z665 u69 69),Z3986,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1518,Z2368,Z3335⟩,⟨⟨Z925,Z4057,Z925,Z925⟩,Z1755,Z2618,Z3534⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3775,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1105 85),Z4152,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨⟨(R u76 Z489 76),(R Z3914 u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1331,(R Z2218 u108 108),(R u57 Z3124 57)⟩,⟨⟨Z704,Z4006,Z704,Z704⟩,Z1551,Z2395,Z3412⟩,⟨⟨Z957,Z4087,Z957,Z957⟩,Z1798,Z2655,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3598,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z969,Z4093,Z969,Z969⟩,Z1813,Z2660⟩,⟨⟨Z258,Z3783,Z258,Z258⟩,⟨(R u85 Z1110 85),Z4157,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1996 101),(R u57 Z2922 57)⟩,⟨⟨(R u76 Z499 76),Z3941,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1340 u92 92) u122 122),Z2225,(R u64 Z3161 64)⟩,⟨⟨(R Z723 u80 80),Z4011,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1571,Z2409,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1007,Z4109,Z1007,Z1007⟩,(R Z1866 u108 108),(R Z2694 u120 120)⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,(R u85 Z1159 85),Z2048,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z541 76),Z3958,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1390 u92 92),(R u101 Z2311 101),Z3225⟩,⟨⟨Z781,Z4028,Z781,Z781⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3470⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u92 92),Z4125,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1896 101),Z2771⟩,⟨⟨Z379,Z3870,Z379,Z379⟩,(R u96 Z1222 96),Z2117,(R u57 Z3002 57)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3975,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u85 Z1475 85),Z2346,Z3318⟩,⟨⟨Z897,Z4045,Z897,Z897⟩,Z1728,(R Z2588 u122 122),Z3509⟩⟩,⟨⟨⟨Z151,Z3752,Z151,Z151⟩,⟨(R u21 Z1077 21),Z4141,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1938 101),Z2830⟩,⟨⟨Z459,Z3892,Z459,Z459⟩,Z1296,Z2170,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z679,Z3994,Z679,Z679⟩,(R u96 Z1529 96),Z2374,Z3353⟩,⟨⟨Z932,Z4062,Z932,Z932⟩,Z1765,Z2643,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4097,Z980,Z980⟩,Z1819,Z2665⟩,⟨⟨Z267,Z3789,Z267,Z267⟩,⟨(R u21 Z1130 21),(R Z4161 u127 127),(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z2011,(R u57 Z2926 57)⟩,⟨⟨Z505,Z3945,Z505,Z505⟩,Z1358,Z2231,(R u64 Z3172 64)⟩,⟨⟨Z740,(R Z4015 u127 127),Z740,Z740⟩,(R Z1577 u32 32),Z2417,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1013,(R Z4113 u127 127),Z1013,Z1013⟩,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z336,Z3839,Z336,Z336⟩,(R u85 Z1170 85),Z2064,(R u57 Z2948 57)⟩,⟨⟨(R u76 Z545 76),Z3962,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1396,(R u101 Z2320 101),(R u64 Z3265 64)⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4032,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1057 21),(R Z4129 u120 120),(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1905,Z2796⟩,⟨⟨(R Z404 u80 80),Z3874,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1239 57),Z2139,(R u57 Z3012 57)⟩,⟨⟨Z621,Z3979,Z621,Z621⟩,(R u85 Z1490 85),Z2356,Z3323⟩,⟨⟨Z903,(R Z4049 u127 127),Z903,Z903⟩,Z1735,(R Z2593 u122 122),Z3515⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3758,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1083 21),Z4145,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1957,(R u64 Z2861 64)⟩,⟨⟨Z476,Z3901,Z476,Z476⟩,Z1309,Z2192,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z691,Z3998,Z691,Z691⟩,(R u96 Z1538 96),Z2382,Z3390⟩,⟨⟨Z941,Z4080,Z941,Z941⟩,Z1775,Z2648,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z4101 u127 127),Z989,Z989⟩,Z1842,Z2676⟩,⟨⟨Z291,Z3813,Z291,Z291⟩,⟨(R u21 Z1141 21),Z4165,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z2028,(R u121 Z2935 121)⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,Z1365,Z2276,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z749,Z4020,Z749,Z749⟩,(R u96 Z1585 96),(R Z2434 u127 127),Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z4117,Z1027,Z1027⟩,(R u37 Z1885 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z348 u69 69),Z3858,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1189,(R u57 Z2076 57),(R u57 Z2952 57)⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,Z1447,Z2330,(R u64 Z3270 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4037,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),Z2563,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1064 85),Z4133,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1911 37),Z2811⟩,⟨⟨(R u1 Z420 1),Z3879,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),Z2143,(R u121 Z3027 121)⟩,⟨⟨Z645,Z3983,Z645,Z645⟩,Z1507,Z2365,Z3328⟩,⟨⟨Z922,Z4054,Z922,Z922⟩,Z1752,Z2610,Z3524⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3769,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1102,Z4149,Z1102,Z1102⟩,(R u37 Z1969 37),(R u64 Z2874 64)⟩,⟨⟨(R Z480 u12 12),Z3907,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1313,Z2196,(R u57 Z3112 57)⟩,⟨⟨Z696,Z4002,Z696,Z696⟩,(R u96 Z1542 96),Z2389,Z3405⟩,⟨⟨Z946,Z4084,Z946,Z946⟩,Z1788,Z2652,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,Z4105,Z995,Z995⟩,Z1854,Z2687⟩,⟨⟨Z308,Z3826,Z308,Z308⟩,Z1154,Z2032,(R u121 Z2939 121)⟩,⟨⟨Z531,Z3954,Z531,Z531⟩,Z1384,(R u37 Z2290 37),(R u64 Z3214 64)⟩,⟨⟨(R Z773 u80 80),Z4024,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u96 Z1634 96),Z2463,Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),Z4121,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1891 101),Z2764⟩,⟨⟨Z370,Z3863,Z370,Z370⟩,(R Z1206 u32 32),(R u121 Z2096 121),(R u57 Z2956 57)⟩,⟨⟨(R u76 Z593 76),Z3971,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u21 Z1461 21),Z2340,(R u64 Z3278 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4041,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1723,Z2579,Z3503⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),(R Z4137 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1933 101),Z2815⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R (R Z2166 u108 108) u122 122),(R u121 Z3040 121)⟩,⟨⟨(R Z666 u69 69),Z3990,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1519,Z2369,Z3337⟩,⟨⟨Z927,Z4058,Z927,Z927⟩,Z1758,Z2619,Z3539⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3776,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1106 85),(R Z4153 u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1985 101),(R u57 Z2917 57)⟩,⟨⟨Z495,Z3915,Z495,Z495⟩,(R (R Z1336 u92 92) u122 122),(R Z2219 u108 108),Z3129⟩,⟨⟨Z715,Z4007,Z715,Z715⟩,Z1553,Z2399,Z3415⟩,⟨⟨Z959,Z4088,Z959,Z959⟩,Z1799,Z2656,Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
