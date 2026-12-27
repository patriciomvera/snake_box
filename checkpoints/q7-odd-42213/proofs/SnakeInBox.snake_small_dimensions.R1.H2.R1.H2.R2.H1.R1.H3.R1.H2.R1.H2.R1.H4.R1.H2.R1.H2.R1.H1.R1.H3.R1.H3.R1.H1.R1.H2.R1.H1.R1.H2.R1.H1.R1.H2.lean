import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449571) (lf 57349) (lf 57349)) (lf 62125695688745) (lf 121510330671253) (lf 114248139091603012690067514)) (node (node (lf 13691617421) (lf 13422649416) (lf 13691617421) (lf 13691617421)) (lf 8254890043) (lf 53332555767837) (lf 3277079)) (node (lf 32437673631771) (lf 117111478853765) (lf 66527500755017) (lf 3424585)) (node (lf 26940786647049) (lf 1679437) (lf 8855513644349823500462) (lf 3342715))) (node (node (node (lf 4630618117) (lf 100067638165556) (lf 4630618117) (lf 4630618117)) (lf 3557187603) (lf 122609976533143) (lf 1139548160517701820)) (node (node (lf 82814444134824463330082835) (lf 131955757547606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107381) (lf 69825364451415) (lf 3326245)) (node (lf 10551960982613777399822) (lf 118211393167559) (lf 16712081641) (lf 3539287)) (node (lf 483375) (lf 15906480269) (lf 958547) (lf 786448))) (node (node (node (lf 4764852231) (lf 116560447045686) (lf 4764852231) (lf 4764852231)) (lf 93091568025196665124454420) (lf 66526963769417) (lf 8523849841)) (node (node (lf 12147925125) (lf 16107044971) (lf 12147925125) (lf 12147925125)) (lf 11732696719070832541742) (lf 1859683) (lf 3391797)) (node (lf 11342749829) (lf 40136939708425) (lf 1958123) (lf 3162467)) (node (lf 15906250925) (lf 13893165199) (lf 1728691) (lf 876572))) (node (node (node (lf 40134925950983) (lf 1597536) (lf 40134925950983) (lf 40134925950983)) (lf 93696104730989123407757334) (lf 8255135771) (lf 3293443)) (node (lf 14429642899) (lf 581699) (lf 108203214782563847118798918) (lf 3326269)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 62129856897103) (lf 3482023)) (node (lf 4228243471) (lf 6107603027) (lf 7986798647) (lf 16107044894)))) (node (node (node (node (lf 286739) (lf 11274838056) (lf 286739) (lf 286739)) (lf 11216124826914795126800) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 25840603766799) (lf 139651399532616) (lf 25840603766799) (lf 25840603766799)) (lf 94905178124558541550665754) (lf 68725718556701) (lf 3326235)) (node (lf 10404369013426501148690) (lf 14295801989) (lf 66528037642281) (lf 3195211)) (node (lf 89464347826477860678582280) (lf 7315497029) (lf 111225344864161882050265136) (lf 3359103))) (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 999917878962077846) (lf 69827243532351)) (node (node (lf 1220629) (lf 15435874400) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 69825364418591) (lf 3408169)) (node (lf 417827) (lf 118210990497927) (lf 16712016041) (lf 3277149)) (node (lf 1532077) (lf 6376005711) (lf 1007715) (lf 16912449552))) (node (node (node (lf 9597689991) (lf 12214689846) (lf 9597689991) (lf 9597689991)) (lf 103366241173652) (lf 14564384969) (lf 8523751521)) (node (node (lf 954862087049461892) (lf 16912449643) (lf 954862087049461892) (lf 954862087049461892)) (lf 12819292335) (lf 15906709669) (lf 3522869)) (node (lf 12148056197) (lf 99135754527523827993837576) (lf 13429788191944845393964) (lf 3342691)) (node (lf 12684992653) (lf 1712209) (lf 8121131061) (lf 17046683676))) (node (node (node (lf 11342520455) (lf 16107044931) (lf 11342520455) (lf 11342520455)) (lf 104465887019174) (lf 16846135515) (lf 3514795)) (node (lf 118209782145171) (lf 1630403) (lf 108203214782563297027211302) (lf 3350935)) (node (lf 127005875314855) (lf 745551) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 11879702695) (lf 14698586323) (lf 113643491687329514818043960) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 11275075624) (lf 1597573) (lf 1597573)) (lf 11879686313) (lf 103367511432038939215151174) (lf 68727731888189)) (node (node (lf 13825597574) (lf 15772319828) (lf 13825597574) (lf 13825597574)) (lf 9224227824150620029082) (lf 121510666338508) (lf 3522845)) (node (lf 51131384569883) (lf 56630151028807) (lf 16712016103) (lf 3375445)) (node (lf 792726454291169416) (lf 14832771277) (lf 132507192074417) (lf 3342721))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 1482805) (lf 48934106603593) (lf 140204578693311)) (node (node (lf 29139004465157) (lf 16643981408) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 122610177982670) (lf 3195179)) (node (lf 29139809902597) (lf 127007486173319) (lf 132506789159081) (lf 3342687)) (node (lf 1417261) (lf 7449862223) (lf 811059) (lf 11274616860))) (node (node (node (lf 10134610055) (lf 139650191573046) (lf 10134610055) (lf 10134610055)) (lf 1499191) (lf 16711885001) (lf 8121098337)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 140200551833775) (lf 129757943185572) (lf 3506487)) (node (lf 56628003282983) (lf 110514274869385) (lf 139104396091597) (lf 3506535)) (node (lf 1433647) (lf 53331750363153) (lf 8523817079) (lf 12214255646))) (node (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (lf 855784546461073558) (lf 14967070875) (lf 3178765)) (node (lf 14563860629) (lf 46734412161093) (lf 1071984270166999206) (lf 3260741)) (node (lf 127005338427527) (lf 1794253) (lf 132507192058063) (lf 3449251)) (node (lf 11745419407) (lf 1744981) (lf 16712007896) (lf 13422362659)))) (node (node (node (node (lf 106662426886276) (lf 131952670539816) (lf 106662426886276) (lf 106662426886276)) (lf 1080961229026328744) (lf 103367511432038939215052822) (lf 139104127525053)) (node (node (lf 10035389090457605750796) (lf 139652204838996) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 33538661785629) (lf 53332690001999) (lf 3178789)) (node (lf 34636696870935) (lf 56630687948871) (lf 132506789404873) (lf 3359063)) (node (lf 1044931881915957384) (lf 15906480325) (lf 1085498367919390896) (lf 12080021520))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 93089501971846011145191444) (lf 66526426882121) (lf 140204511576254)) (node (node (lf 10182836931262867980292) (lf 131956831289446) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307647519) (lf 6510338141) (lf 3522861)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 909419) (lf 3473761)) (node (lf 4094009357) (lf 16040730831) (lf 2056403) (lf 14227767324))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (lf 93694038668630720082395158) (lf 8255152219) (lf 3195139)) (node (node (lf 47832446984199) (lf 139654620758136) (lf 47832446984199) (lf 47832446984199)) (lf 1548465) (lf 1892455) (lf 3522875)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 16980484269) (lf 3211631)) (node (lf 7449485359) (lf 132505178579145) (lf 8523800679) (lf 14362001438))) (node (node (node (lf 24740957921293) (lf 116561655005256) (lf 24740957921293) (lf 24740957921293)) (lf 66524279119913) (lf 68725718605909) (lf 3490067)) (node (lf 1777813) (lf 117111747322053) (lf 1908841) (lf 3293511)) (node (lf 1035927981531652230) (lf 1925327) (lf 132507191861423) (lf 3187075)) (node (lf 16040452239) (lf 102762974726248130400632852) (lf 8389615675) (lf 15435874339))))) (node (node (node (node (node (lf 155653) (lf 17046683683) (lf 155653) (lf 155653)) (lf 26941055115281) (lf 990910679573217476) (lf 17114833147)) (node (node (lf 112161729912964) (lf 131954818023496) (lf 112161729912964) (lf 112161729912964)) (lf 4228341787) (lf 68725987057693) (lf 3326231)) (node (lf 50029859676187) (lf 13490495621) (lf 66527500754985) (lf 3457353)) (node (lf 89464347826477860678582308) (lf 5436448837) (lf 9372026984762365821102) (lf 3391869))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 3959873587) (lf 999917878962176198) (lf 139104060407996)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 16980091067) (lf 52232909938719) (lf 3211559)) (node (lf 10551960982613777367054) (lf 127007486189767) (lf 16175145161) (lf 3359067)) (node (lf 483363) (lf 8707854109071898083468) (lf 958515) (lf 15435874320))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 93091568025198314593222676) (lf 119311441764553) (lf 8523849825)) (node (node (lf 14295408773) (lf 16108052592) (lf 14295408773) (lf 14295408773)) (lf 11732696719070832476190) (lf 13060772241828601151522) (lf 3424565)) (node (lf 99517413499013) (lf 44535120453641) (lf 2056427) (lf 3195235)) (node (lf 12684992677) (lf 16040845519) (lf 137454121795762) (lf 16107044892))) (node (node (node (lf 40134925950981) (lf 15435874371) (lf 40134925950981) (lf 40134925950981)) (lf 93696104730988573316399126) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 12282159239) (lf 680003) (lf 108203214782563847118798886) (lf 3244351)) (node (lf 96218610196615) (lf 647245) (lf 62129856897071) (lf 3359091)) (node (lf 7449600047) (lf 5704933395) (lf 7986667575) (lf 16643981342)))) (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702697) (lf 990910679573102740) (lf 17114816699)) (node (node (lf 43432789811215) (lf 117661971955796) (lf 43432789811215) (lf 43432789811215)) (lf 12819341499) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 12483518610) (lf 7822338331541218279556) (lf 62129453998121) (lf 3244363)) (node (lf 89464347826477860678565896) (lf 5167947789) (lf 132507192107241) (lf 3383707))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 999917328870719638) (lf 69826438225983)) (node (node (lf 29139004465171) (lf 876640) (lf 29139004465171) (lf 29139004465171)) (lf 16980091053) (lf 105785658228184424664121374) (lf 3457321)) (node (lf 811043) (lf 127007083520135) (lf 15638012073) (lf 3342685)) (node (lf 1925293) (lf 6375989319) (lf 1007699) (lf 17046683664))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 99517749035156) (lf 16711885015) (lf 8389599345)) (node (node (lf 1237015) (lf 16913358972) (lf 1237015) (lf 1237015)) (lf 17114325175) (lf 15637979301) (lf 3359031)) (node (lf 810742502202318980) (lf 99135754527527676485877768) (lf 16980517101) (lf 3359079)) (node (lf 15906349229) (lf 62127843418185) (lf 8389566549) (lf 286750))) (node (node (node (lf 13490004103) (lf 16107724912) (lf 13490004103) (lf 13490004103)) (lf 104465887019158) (lf 14832853147) (lf 3547567)) (node (lf 118209782145159) (lf 1728707) (lf 131407277777063) (lf 3547567)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 3375481)) (node (lf 12819243183) (lf 14295916691) (lf 16712007896) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 132503030833321) (lf 103366625961301253300994070) (lf 8389369917)) (node (node (lf 113261375774854) (lf 131955623329876) (lf 113261375774854) (lf 113261375774854)) (lf 1548349) (lf 138553297944780) (lf 3359007)) (node (lf 10478164998020038606868) (lf 56630687899719) (lf 15638257865) (lf 3391829)) (node (lf 1044931881915957412) (lf 15906513101) (lf 132507057856689) (lf 229392))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 33538661834773) (lf 66526426882133) (lf 140203773386943)) (node (node (lf 46731190509573) (lf 16912449632) (lf 46731190509573) (lf 46731190509573)) (lf 34638576148511) (lf 139652943790294) (lf 3244331)) (node (lf 10773096719422698307588) (lf 127008023044231) (lf 136904835670185) (lf 3375457)) (node (lf 3288703013) (lf 6375989263) (lf 679987) (lf 12080021532))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (lf 31339772698647) (lf 1117012018962530504) (lf 1729451534465237088)) (node (node (lf 30238650327047) (lf 138554572243056) (lf 30238650327047) (lf 30238650327047)) (lf 1144019321196298414) (lf 127558517031076) (lf 3522871)) (node (lf 30239321546759) (lf 119311039013061) (lf 139104396091565) (lf 3539303)) (node (lf 3288719399) (lf 62127843385361) (lf 8121147495) (lf 548894))) (node (node (node (lf 13490266249) (lf 16913031292) (lf 13490266249) (lf 13490266249)) (lf 31339772813353) (lf 9224371956933029675162) (lf 3211535)) (node (lf 1237129) (lf 46734143692805) (lf 1044962122311188646) (lf 3293509)) (node (lf 127005875298439) (lf 1925325) (lf 132507192058031) (lf 3473785)) (node (lf 16040452263) (lf 51132995510293) (lf 16712007896) (lf 14227767331)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 122610110882003) (lf 139105000063196)) (node (node (lf 10035389090457605750792) (lf 14362083414) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 68723570810925) (lf 69825498701911) (lf 3195173)) (node (lf 52231030431759) (lf 56630687883271) (lf 132506789404841) (lf 3408215)) (node (lf 1044931881915941000) (lf 13758931085) (lf 1085498367650955440) (lf 12214255632))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 93091568025198314593337380) (lf 53332287332425) (lf 140203706269886)) (node (node (lf 12147925139) (lf 136354877866086) (lf 12147925139) (lf 12147925139)) (lf 69823216672815) (lf 6510338137) (lf 3522863)) (node (lf 11611218085) (lf 8486466157489704943750) (lf 876643) (lf 3490145)) (node (lf 90673421238059478307602444) (lf 14027448463) (lf 2056371) (lf 14362001436))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 93696104730989123407855654) (lf 6241869851) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 139654889193596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12752224432) (lf 57731273252903) (lf 3178813)) (node (lf 56628540137479) (lf 8560226109437932765320) (lf 9298240007368015970476) (lf 3285391)) (node (lf 4228243495) (lf 114912791199944) (lf 8523800663) (lf 786462))) (node (node (node (lf 42333143965709) (lf 117661166649416) (lf 42333143965709) (lf 42333143965709)) (lf 1405154423445291048) (lf 51133398294557) (lf 3178773)) (node (lf 1777801) (lf 13758963909) (lf 66528037642343) (lf 3342663)) (node (lf 1384489) (lf 1794243) (lf 140203773452495) (lf 3219847)) (node (lf 8781505959783715618958) (lf 102762974708232082422267924) (lf 8523833435) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 98967321215016) (lf 155655) (lf 155655)) (lf 62125695672361) (lf 990910679573217428) (lf 16980599003)) (node (node (lf 1171471) (lf 136352864600136) (lf 1171471) (lf 1171471)) (lf 8254906427) (lf 68725718556749) (lf 3244315)) (node (lf 10404368998033204142098) (lf 14295867589) (lf 57731273269289) (lf 3490121)) (node (lf 89464347790445215167578120) (lf 6241787981) (lf 9372022478413690945710) (lf 3416479))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 3691405331) (lf 999917878962176150) (lf 2089087)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 139100906021045) (lf 69825364418639) (lf 3227943)) (node (lf 303139) (lf 113812943986823) (lf 16175145129) (lf 3490139)) (node (lf 10994736881380318609442) (lf 1695823) (lf 974931) (lf 16107044880))) (node (node (node (lf 4764917767) (lf 12214599734) (lf 4764917767) (lf 4764917767)) (lf 99517816152213) (lf 136903762043093) (lf 8523817073)) (node (node (lf 14295670933) (lf 16643981419) (lf 14295670933) (lf 14295670933)) (lf 12819325111) (lf 1892579) (lf 3473717)) (node (lf 12148121765) (lf 99135754527527676485877828) (lf 1941613) (lf 3228003)) (node (lf 11611185293) (lf 14966972559) (lf 8389599349) (lf 16643981340))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 105015642841255) (lf 14967087323) (lf 3350935)) (node (lf 14429642887) (lf 811075) (lf 108203214755541699262988326) (lf 3277119)) (node (lf 127005338443943) (lf 745549) (lf 69826438291535) (lf 3391859)) (node (lf 7449468943) (lf 5839151123) (lf 2039929) (lf 16912449566)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 132503030849705) (lf 1761367) (lf 2072701)) (node (node (lf 9961593105863934074886) (lf 14227865684) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107379) (lf 139103053766869) (lf 3440925)) (node (lf 14631002258) (lf 1630279) (lf 66527500509225) (lf 3293515)) (node (lf 128104447402149) (lf 7315628109) (lf 132507192107217) (lf 3506559))) (node (node (node (lf 13221568645) (lf 12080382004) (lf 13221568645) (lf 13221568645)) (lf 12550856883) (lf 1777753) (lf 115457101795695841518534718)) (node (node (lf 46731190509587) (lf 1925216) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971885) (lf 140202699612375) (lf 3522857)) (node (lf 1351717) (lf 127008023109831) (lf 136905372803273) (lf 3211615)) (node (lf 1532079) (lf 7449731143) (lf 1007667) (lf 245788))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 846776247694688404) (lf 14564368585) (lf 8389599329)) (node (node (lf 30238650327059) (lf 17046683755) (lf 30238650327059) (lf 30238650327059)) (lf 17114325167) (lf 15906414757) (lf 3408183)) (node (lf 1368103) (lf 99135754527527676485861384) (lf 16175177933) (lf 3408231)) (node (lf 15906218125) (lf 53331750395921) (lf 8389566517) (lf 11274616862))) (node (node (node (lf 110512261111943) (lf 16643981379) (lf 110512261111943) (lf 110512261111943)) (lf 100617260679318) (lf 14967070931) (lf 3383707)) (node (lf 963870385950048390) (lf 1859779) (lf 131407143297191) (lf 3178821)) (node (lf 100617059360903) (lf 1695949) (lf 110621361574202983892762670) (lf 3408249)) (node (lf 16040468655) (lf 14698602707) (lf 2040040) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 11275165736) (lf 1597575) (lf 1597575)) (lf 16174686381) (lf 103367511432038939215151126) (lf 114852565098911132447113276)) (node (node (lf 13825851535) (lf 136353669906516) (lf 13825851535) (lf 13825851535)) (lf 33539064504349) (lf 1826911) (lf 3490079)) (node (lf 10478164998020038606860) (lf 47833655336967) (lf 15638257833) (lf 3490133)) (node (lf 8560081976655523119240) (lf 14027432077) (lf 1085498367919587536) (lf 245776))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 29140480991253) (lf 53332287348809) (lf 140204511707358)) (node (node (lf 46732801187861) (lf 17046683744) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 139652943790286) (lf 3260715)) (node (lf 10773132750418740527108) (lf 8486466157489772093634) (lf 9150666052579047833768) (lf 3408225)) (node (lf 4094042157) (lf 14027448519) (lf 111830139851395718072385586) (lf 12214255644))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (lf 30239992635415) (lf 1794139) (lf 3162371)) (node (node (lf 47830836371463) (lf 139654083887216) (lf 47830836371463) (lf 47830836371463)) (lf 1564861) (lf 129757540286628) (lf 3211577)) (node (lf 56628540153895) (lf 128107668971721) (lf 132507057627309) (lf 3309933)) (node (lf 4228259887) (lf 62128917192721) (lf 8121147479) (lf 13422362654))) (node (node (node (lf 900812293645844612) (lf 17046683715) (lf 900812293645844612) (lf 900812293645844612)) (lf 66524279136309) (lf 1810525) (lf 3244303)) (node (lf 1777815) (lf 11953832472922519257092) (lf 1071984270166769830) (lf 3342661)) (node (lf 819750800968704134) (lf 1695939) (lf 140203907735759) (lf 3506553)) (node (lf 12819226767) (lf 102762974726248130400632900) (lf 2056315) (lf 14362001443)))) (node (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (lf 3691421747) (lf 122610110881991) (lf 139105000063164)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 68723570810909) (lf 53332690001951) (lf 3227941)) (node (lf 10551816850382935736334) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3473751)) (node (lf 385069) (lf 15906611405) (lf 1085497268139327664) (lf 13422362640))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (lf 93091568025198314593337364) (lf 66526963769429) (lf 1148555359906676926)) (node (node (lf 14295408787) (lf 138553901154406) (lf 14295408787) (lf 14295408787)) (lf 69823216672799) (lf 6510321753) (lf 3178801)) (node (lf 99517145063557) (lf 1646665) (lf 1007723) (lf 3514795)) (node (lf 11879686309) (lf 14966972615) (lf 1859795) (lf 786460))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 93696104730989123407855638) (lf 6376087635) (lf 3252619)) (node (lf 10256777031044682629126) (lf 1597507) (lf 61029808365639) (lf 3244349)) (node (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 1957999) (lf 3342703)) (node (lf 3154436111) (lf 1728595) (lf 8523800631) (lf 15435874334))) (node (node (node (lf 9887797121271134789636) (lf 13422559304) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228358203) (lf 53332555767885) (lf 3227925)) (node (lf 118757323341960) (lf 112713432342661) (lf 62129454243913) (lf 3375433)) (node (lf 26940786663461) (lf 1925339) (lf 140203773452463) (lf 3277179)) (node (lf 1450033) (lf 102762974726248130400518164) (lf 8523833403) (lf 16107044899))))) (node (node (node (node (node (lf 286727) (lf 100066832859176) (lf 286727) (lf 286727)) (lf 62125695639569) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 17043571204103) (lf 138551887888456) (lf 17043571204103) (lf 17043571204103)) (lf 8254873627) (lf 51132995575837) (lf 3277083)) (node (lf 10404369013426366930962) (lf 13758931077) (lf 66528037642313) (lf 3162443)) (node (lf 89464347826474012186542088) (lf 6241755205) (lf 1974385) (lf 3506557))) (node (node (node (lf 4630814725) (lf 109963242962996) (lf 4630814725) (lf 4630814725)) (lf 12282405043) (lf 972895731106496662) (lf 8523735103)) (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058221) (lf 52232641437727) (lf 3326247)) (node (lf 319523) (lf 127008023060679) (lf 16712016073) (lf 3178845)) (node (lf 1433773) (lf 5436465223) (lf 974899) (lf 16643981328))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 103366241173668) (lf 14564384981) (lf 8523817057)) (node (node (lf 117110136283269) (lf 16644923512) (lf 117110136283269) (lf 117110136283269)) (lf 17114325179) (lf 15906709701) (lf 3506485)) (node (lf 11611185285) (lf 99135164195684672269221896) (lf 13429734148749316948012) (lf 3309923)) (node (lf 15906218149) (lf 16040714383) (lf 8121131093) (lf 16912449564))) (node (node (node (lf 9740205138888510980100) (lf 1925187) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105015642742935) (lf 14832853203) (lf 3482023)) (node (lf 14429905047) (lf 1614019) (lf 108203214782563847118569510) (lf 3326271)) (node (lf 100616656707719) (lf 876621) (lf 69826438291503) (lf 3506547)) (node (lf 91277957943850287122137102) (lf 14430150867) (lf 8121032761) (lf 17046683678)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 16174686383) (lf 52232641372183) (lf 8389615709)) (node (node (lf 9961593105864873598982) (lf 126458065109076) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12685107355) (lf 139103053717709) (lf 3490077)) (node (lf 14631256219) (lf 47834058006599) (lf 16175145191) (lf 3342667)) (node (lf 128104447385737) (lf 14027432133) (lf 132507192107185) (lf 3539327))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 53332287348821) (lf 140204578824415)) (node (node (lf 46732801122323) (lf 16107044960) (lf 46732801122323) (lf 46732801122323)) (lf 1135011022429913260) (lf 140202699579599) (lf 3162411)) (node (lf 29140078370853) (lf 118211393151111) (lf 136905372803241) (lf 3318163)) (node (lf 128655344124076) (lf 5302181903) (lf 811091) (lf 286748))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 103366241058964) (lf 16711885013) (lf 8389533793)) (node (node (lf 47830836371475) (lf 17047576702) (lf 47830836371475) (lf 47830836371475)) (lf 140200551866551) (lf 129757943185604) (lf 3473719)) (node (lf 30239724216359) (lf 114912455614661) (lf 16175177901) (lf 3457383)) (node (lf 8707709976289488437388) (lf 62128917192777) (lf 7852433461) (lf 12080021534))) (node (node (node (lf 11342520453) (lf 16644595832) (lf 11342520453) (lf 11342520453)) (lf 104465886920854) (lf 16846151899) (lf 3178761)) (node (lf 1237141) (lf 1613893) (lf 1071984270166999238) (lf 3227973)) (node (lf 127005875364007) (lf 1679555) (lf 140203907735783) (lf 3424633)) (node (lf 12819226791) (lf 14430134419) (lf 2040024) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 16174686377) (lf 103367511405016791359471638) (lf 139105067049149)) (node (node (lf 44531361898505) (lf 138552693194836) (lf 44531361898505) (lf 44531361898505)) (lf 68723570860085) (lf 53332690034775) (lf 3522847)) (node (lf 10478164998020038557708) (lf 56629748359175) (lf 136905372803303) (lf 3539285)) (node (lf 1044928033423917192) (lf 14832738501) (lf 1085498367919587504) (lf 11274616848))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 33538661720085) (lf 66526963769431) (lf 140204511707326)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 69823216705567) (lf 139652943757518) (lf 3309867)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 893035) (lf 3440993)) (node (lf 4094009381) (lf 14966989007) (lf 2056419) (lf 13422362652))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (lf 34638307581975) (lf 6376104027) (lf 3187075)) (node (node (lf 47832447049751) (lf 138555109113976) (lf 47832447049751) (lf 47832447049751)) (lf 1564849) (lf 129757942939812) (lf 3359035)) (node (lf 56627600613383) (lf 8560262142083443769540) (lf 16980484301) (lf 3342701)) (node (lf 3288719375) (lf 132505178595529) (lf 8121147447) (lf 14227767326))) (node (node (node (lf 15944059559941) (lf 17047249022) (lf 15944059559941) (lf 15944059559941)) (lf 66524279136297) (lf 53332555817045) (lf 3522833)) (node (lf 1220745) (lf 11953868503918561476612) (lf 1071983720075411622) (lf 3211591)) (node (lf 1035923583082487942) (lf 1794255) (lf 140203907735727) (lf 3539321)) (node (lf 16040583343) (lf 102762089264516544363790356) (lf 8389615707) (lf 786467)))) (node (node (node (node (lf 4630585349) (lf 139649252048936) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 122609976631495) (lf 139104999932092)) (node (node (lf 3422724115) (lf 15772336214) (lf 3422724115) (lf 3422724115)) (lf 11658900734477227884572) (lf 69825498701855) (lf 3309861)) (node (lf 10551960982613777399830) (lf 98531217785703672605851654) (lf 128108608430249) (lf 3490135)) (node (lf 483373) (lf 14832738445) (lf 958563) (lf 14362001424))) (node (node (node (lf 4764803079) (lf 109963377180726) (lf 4764803079) (lf 4764803079)) (lf 93091568007182266614972436) (lf 66526426865737) (lf 8523849849)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 69823216607263) (lf 12986944728738600517712) (lf 3375413)) (node (lf 12148088997) (lf 44535120453701) (lf 1941739) (lf 3539297)) (node (lf 12685025453) (lf 16040714439) (lf 1859763) (lf 15435874332))) (node (node (node (lf 1122313) (lf 786499) (lf 1122313) (lf 1122313)) (lf 93696104703966975552176150) (lf 8255168603) (lf 3260675)) (node (lf 12282159251) (lf 565315) (lf 56631493189671) (lf 3277117)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 69826572574823) (lf 3457393)) (node (lf 7449468967) (lf 5839167571) (lf 7986798679) (lf 876574))) (node (node (node (lf 11543879812) (lf 126457259802696) (lf 11543879812) (lf 11543879812)) (lf 4094124083) (lf 68725987057749) (lf 3211543)) (node (lf 17044376608787) (lf 14295834821) (lf 62129454243881) (lf 3408201)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 140203773255855) (lf 3309947)) (node (lf 26941189333009) (lf 121510330785941) (lf 8255135803) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042300c53d0c01 0x104246ec313086a 0x212a46fc3190932 0x2232470c84709f6) (w 0x226a471c88b086e 0x238e471843d0866 0x1052472c22704d5 0xb340d748e787be)) (q (w 0x169420942c7858e 0x12bc21144138832 0x16963c587188833 0x16c412f48e98dfa) (w 0x1d3c36888eb89ca 0x1c7438f86670cd2 0xc4c28281550826 0x1e2c36546678bc6))) (q (q (w 0x1e0e3c2878291db 0x69415d814f04b5 0x197434c86b30266 0x2c32a865b0cae) (w 0x16fc27845dd8bba 0x23c62dc863491df 0x1814479c54b0c35 0x42e051810a91eb)) (q (w 0x23de2d385b30829 0x23e630d85b90809 0x35c47dc21d04b9 0x23fe301861a91fb) (w 0x24061ef843107f1 0x20da3c4c78b0f11 0x225a481c8330a96 0x21e2482c8930a96)))) (q (q (q (w 0x2252483c44f08a2 0x241e4838885089a 0x2426458845110f9 0x187a345c7850d15) (w 0x314202490b8c06 0x1c643c58710921b 0x1b0c3b8868c921f 0x1b0e154890a8d1b)) (q (w 0xfea488c78b0e65 0x171c2198411121e 0x1d8c2da491387be 0x113444647638cda) (w 0x112444d491590fa 0xca402e491790fa 0x1d3c3b0871c9233 0x247647686be9237))) (q (q (w 0x14cc2f9491f84b6 0x24863c287128a67 0x1ccc25f49238e6a 0x249e2a584ce924b) (w 0x1c62494c52b099d 0x244625f87199222 0x902495c275047d 0x1cea346c1170d1a)) (q (w 0xa1c084473b8e7a 0xc9c213410988c2 0x248e49184be88c3 0x187217cc2f90805) (w 0xca4214492d8c06 0x20fc2268840925f 0x244e2ea89129263 0x6ba33fc67f01b5))))) (q (q (q (q (w 0x114441a49338422 0x8744954935904e 0x90c2d182389257 0x203406288048473) (w 0x20d406288948487 0x24e62a58622926f 0x1a3a49dc5bb0c39 0x31444c46698cd2)) (q (w 0x1cbc386468f9072 0x24f60d2836b0d6e 0x150449fc577035d 0x18742cb82a30556) (w 0x250e0b3826c9283 0x251605f822b0491 0x624a3c21705b5 0x15dc2cb49498652))) (q (q (w 0x187a4a6c54b1297 0x16841fe494f8552 0x247c49543f787ee 0x1e143b643fd84ea) (w 0xf9c202491f8d82 0x1f1c36187c892a3 0xff24aac7b312a7 0x9ba1fec21d0bae)) (q (w 0xb1c16d495782ce 0x23624acc2a9026e 0x181c0d7495b8bb6 0xd741c7835e92bb) (w 0x36c332868292bf 0x25860de81ae8d07 0x62360c7850d81 0x1cf4363486f90de)))) (q (q (q (w 0x259611f89638e2a 0x259e22484511145 0x259c442844b10f5 0x25a60b0826e92cf) (w 0x1c524b5c2cf035d 0xba44a447158e7a 0x25b610b819a9293 0x1db23b7c7710edd)) (q (w 0x1e2c3a5496f9242 0x25c62e0826c8e97 0x161235bc6b70349 0x84c0cd4973877e) (w 0x154c109859c92eb 0x66c0e3859692ef 0x10dc20949798a62 0x14c410b819892f7))) (q (q (w 0x25fe17f84d292fb 0x1c024c0c5b30479 0x1dc639b87018ee2 0x180c31a49838696) (w 0x261e3b4865a930b 0x66a4c4c00b0d66 0x262e2ad81c1038e 0xa9615282ad035d)) (q (w 0xdac00589870e15 0x263610e823a930f 0x92a4c7c7690e15 0x126c2084991844e) (w 0x1bfa4cac5db1327 0x133a389c7130f0a 0xa4c12449978aae 0x266e10e825a9333)))))) (q (q (q (q (q (w 0x29a331c6650cc5 0x1cf438f46658456 0x6ba4cfc6d1133b 0x2d41fc49a1845a) (w 0xdfa4d1c5cf0902 0x166c2cb83b50aaa 0xf7c1fc49a585d2 0x23f62f188fc934f)) (q (w 0x97a4d4c60b035d 0x1cf438249ab933e 0x197432d800a8e0b 0xfdc38983468cb7) (w 0xfe44878992868f 0xb6a32ec3df0bb6 0x1652389c1ef03d2 0x16cc1fc499387b6))) (q (q (w 0xf242cd49ad847e 0x5bc4d0826a935f 0x26ce11382469363 0x1b4a356c66b0d59) (w 0x5940d746d38cd6 0xf3c285834a936b 0x19ae33586c8936f 0xd12364c9890349)) (q (w 0x1acc0d24989879e 0x26e62d8825a8d67 0x6ba385c70b06d5 0x1d843af49bb8542) (w 0x26f60e182488ebf 0x1e72381c7610e05 0x13424dfc3cf07aa 0x195400549c18ab2)))) (q (q (q (w 0x12041fc46558cae 0x1aaa4e1c7c70caf 0x26ac20b46ab8ec2 0x26a62a189a8938b) (w 0x9624e3c6030c6d 0x97a12cc2610b4e 0xc242694261843a 0x19b4365825e9393)) (q (w 0x1b2e184840a8cdb 0x272e407849b103d 0x2d42e784810cb9 0x273622785f08cbb) (w 0x27124e7c4510be5 0x268c3e349c58bc6 0x274e1f3842493a3 0x105a049c1f10125))) (q (q (w 0x7c62f18263133e 0x26ea4cfc6fd0689 0x247411e49bb854e 0x27561f38406923b) (w 0x275e15e80d703e1 0x27662cd83930b2d 0x276e27085a90c59 0x277620b85af09c1)) (q (w 0xd2a4efc4891201 0x12241fc43d387a6 0x404081893c93c3 0x3a41f7842693c7) (w 0x239c48783f893cb 0xaa446589ba93cf 0x16402d826c93d3 0x160e1df858293d7))))) (q (q (q (q (w 0x15962b285671279 0x5da2b3c5af09c9 0x25c413589ed83de 0x27ac4f649ef8b82) (w 0x39c213826d04d6 0x2404487841693db 0xf7c2ef83130862 0x1cf43a884e49203)) (q (w 0x105c0f8871f0b62 0x1d843a741f18bbe 0x1d3e04489e28e3f 0x1d860a680cb04d9) (w 0x17ca487c4750815 0x16ec12449f18a2e 0x159c20b49f38c3e 0x27de2d2876a93eb))) (q (q (w 0xb2c13449f98826 0xa4015824e93f7 0x1434281887e8053 0x99c02b817493fb) (w 0x152c30e426783de 0x2284189888293ff 0x25860f589609403 0x172c05489e10f89)) (q (w 0x281602784f29407 0x101a503c64111ad 0x16dc31b4a09818a 0x16fc1234a0b89ee) (w 0x283e177834c941b 0x2822508c5bf0495 0x7b431b4a1387ce 0x198e331800a942b)))) (q (q (q (w 0x44c08b807913c5 0x2866032834c942f 0x236a50dc17304d9 0xc4c0f84a1d8c8a) (w 0x212c06b87e083e3 0x288618984e6943f 0x9a42bb856f02ed 0xb444b54a238c6e)) (q (w 0x28960a4824a92d7 0x9a2513c55d0c6d 0x7bc1364a2983e6 0x6bc515c22711ca) (w 0x92a517c607145b 0x3407649bd937a 0x25ac4724a31801e 0x28d616588e49467))) (q (q (w 0x101a51bc9a90c6d 0x10c44734a3985fe 0x10cc1ef89e09477 0x18fc41c4a3d8b8a) (w 0xaac15181ae947f 0x173c05a89e09483 0x69c0d682ae9487 0x29162dd8636835b)) (q (w 0x279a523c4c509dd 0x23a41a549e787be 0x292e01684069493 0x1a5a526c3130821) (w 0x9dc41046978dd6 0x9cc4264a4f906a 0x293e5278a5184f2 0x26a24adc5d512b5))))))) (q (q (q (q (q (q (w 0x294e31d86390aee 0xbd41b5898f0ddd 0x143428488828ddf 0x1f9406b884e931f) (w 0x295e2db84d494ab 0x192c50e4a598c36 0x1f7406b8846943b 0x89c11580ec94b7)) (q (w 0x14e029809281db 0xcea049c5410b09 0x15042c0433b85d2 0xcd617483348b03) (w 0xcda19cc2e90671 0xb9c185433785d2 0x156e29f855a8617 0x284a2c2c54112e5))) (q (q (w 0x15042c14973888e 0x152629b85488b07 0x5722a3c5370a8d 0x49c0af415d824e) (w 0xbde16f82f682bf 0xc7217ac2df05e9 0xb8418f431d85c2 0x15ae29c856a863f)) (q (w 0x15a22b6c5390ad9 0x14ec26145698a72 0x4ce09281328987 0x24aa09ac1250269) (w 0x177c46e492b8b92 0x237e2ef88de91bb 0x27821fec5c907f9 0x84c4bc49e18b96)))) (q (q (q (w 0x6ae0d589a492f3 0x276a4c5c53f1315 0x14e42b245d98bb2 0x177609285dc8acb) (w 0x2a330c6610015 0x197c00546598cb2 0x28633c80a08017 0x69232fc6af0349)) (q (w 0x1ad40d246798d62 0x6ee35c81ba834b 0xa220f3c6bb03cd 0x1b6414446af8dae) (w 0x1ac6383836a8513 0xdaa35ac70906d5 0x1c3c1b546b98e1a 0x1aee391846286d7))) (q (q (w 0x130a231c72508c5 0x1d2426146d78e8a 0x1c1e3a184c28db3 0x130a384c7470985) (w 0x1d942da44c38e82 0x16d63b385b48e1b 0x1802387c77d0c01 0x1dfc30047238f02)) (q (w 0x1a4e3c586928c03 0x1aea357c78b0d5d 0x1e1438646bb8f16 0x1a5639e86948e1b) (w 0x118a050c73d0141 0x1bac34844638e7a 0x19de37586768d23 0x79a0ddc6eb0375))))) (q (q (q (q (w 0x1bac14441e78dd6 0x197e3bc865e8513 0x130a358c7790d61 0x1dec34d44c38ef2) (w 0x19663bd86588d37 0x1ad233cc77b0cf1 0x1dec38346b58ef6 0x19f63b4867c8dd7)) (q (w 0x1a9234ec7690d39 0x1da436b46a58ed2 0x1bc63ad86f08daf 0x692005c75b0015) (w 0x1cbc37941a58eb6 0x1be639786f88de7 0x1ae2330c72f0cc1 0x1ba437346b98e5e))) (q (q (w 0x1a8637486a08dcf 0x1a9a344c6e90d11 0x1ba437046a78dd2 0xdd61ba80188dc3) (w 0x62175c2eb0031 0x1fbc00c42e785ce 0xb7616e80188dd3 0x62174c2e90031)) (q (w 0xdbc00c42ed85da 0xdee1bd801886df 0x62383c8550031 0x21cc00c472590b2) (w 0x1cf643b80188e5f 0x623a0c86b0031 0x20f400c474390ba 0x1d1e43280188e8b)))) (q (q (q (w 0x623a4c8610031 0x5c1bf4019904a 0x46008837e802f 0x1b6200ac01506fd) (w 0x4ac384437f8256 0x130e09584c28db3 0x1b5a375c12b0dd5 0x26c413746d78256)) (q (w 0x1976217865c8e13 0x4c4110821f0d91 0x21ba3adc239047a 0x231c0088015002e) (w 0x38c06f82e68ecb 0x38c06f886e8ecf 0x1de60b484f28ed3 0x23f23bdc6d304b9))) (q (q (w 0x8f23bec2bd04ea 0x8ac125477f923e 0x25ac1354781827e 0x146c2b785968f0b) (w 0x1d9c174835c8f17 0x92a3f7c0df01c6 0x239a412c227027a 0x258241ec5d50866)) (q (w 0x6640cb8269059e 0x5a42b7851b11de 0x47c3a78122859f 0x23f23a7c1230116) (w 0x26a242ac21d123a 0x18dc278854f02ca 0x1494262856f0f16 0x2176177840890b3)))))) (q (q (q (q (q (w 0x261a430c033048d 0x2362432c3e307c2 0x7044ae486b8c86 0x17ba439c6230c3e) (w 0x55c3644445888a 0x180c31c415782a2 0x21de2dc84268d93 0x24762ae84950c69)) (q (w 0x1dca4aec22504b9 0x11dc1fa49878d56 0x1f4416587e6934b 0x276e25687649363) (w 0x284e4e386c90786 0x20a52ec6070c3d 0x55427240838736 0x297e1ce861e8737))) (q (q (w 0x284e301892d1426 0x1d92530c3210831 0x24b430f839d091a 0x123c17c4a638c06) (w 0x29960a9825e85f3 0x233c00880150e79 0x29a6054840494cf 0x29ae17182df07e9)) (q (w 0xb1c536c5531259 0x82432f86bc94df 0x1af611382488413 0x29c61f384430849) (w 0xb2c16d82a714a5 0x29d62d884e494e7 0x29de0ea81d304b1 0x139253cc1d504b5)))) (q (q (q (w 0xaa41264a7b808a 0x29f615486bc849b 0xb0a53dc04314f5 0x15bc2cd4a7f850a) (w 0x2a0e08381209503 0x18ea542c2a91365 0xc9c2774a878ade 0xb9a544c56f0a32)) (q (w 0x8c0c34a8b806e 0xf9c2218460951b 0x2a463828774951f 0x124a549c56f09e9) (w 0x29b254ac407072e 0x5341384a97855a 0x2a6600b82e884e3 0x151e35c87550a8d))) (q (q (w 0x1d562b9816f09e1 0xb2c539821514a5 0x4400a874294e7 0xb6a44fc89f002e) (w 0x16f42774a9b8592 0x1464193856f0856 0x99c2db863c953b 0x15bc5498a9d09de)) (q (w 0x2fc51c4a9d864e 0xca40758426817f 0x2a861f083f4953f 0x294a551c6950245) (w 0xb1c51b4aa5858e 0x2a7251bc215041e 0x15bc4ec4a9d8a32 0x15bc51b8aa78a32))))) (q (q (q (q (w 0x13bc0f981ae9553 0x154c2db860709e6 0x12fa555c6230c3e 0xf643b24aad8792) (w 0x181c30e4aaf87ae 0x2ace2a9861c9563 0x1d4a55ac0151515 0xf844d24ab78da6)) (q (w 0x233c00b8a66934b 0x2ae639c84be94cf 0x2aee10a820f035d 0x15042a18635119d) (w 0x2a5e54b82c6957b 0x12fa55fc5bb0495 0xca454c4ac18e6a 0x17841cd4a998642))) (q (q (w 0x5c00a87409587 0xb41ab4ac59186 0x21841244ac786be 0x2b260fb858090c3) (w 0x24b2565c6c9130a 0xfbc1754a5f94be 0x2b3e2bb8636959b 0x2b462a8848f11fd)) (q (w 0x15aa569c15b04bd 0xd144294ad58eb2 0x9a256bc2e105be 0x12b42114ad982c2) (w 0x15bc28c84ee95b7 0x2b7e2e389e695bb 0x2062570c44b0bdd 0x1dd2571c5210c9e)))) (q (q (q (w 0x32c1374ae58e76 0x12542084ae7829a 0x15bc51b4ae98b4a 0x28160268a0495d7) (w 0x902576c54d0b39 0x94c2724aef8cd6 0x1d2c20884130b5e 0x192440c42538b4a)) (q (w 0x3f2579c52d15e3 0x109257ac26d009a 0x163c4964af781ce 0x271c2bb8a4105b6) (w 0x206457dc2cb15f3 0x1934328881f103a 0x9ba40bc8170c8e 0x205c403416d82da))) (q (q (w 0x17bc40d8afd84ea 0x13b40bb4aff9022 0x206a580c05b03e6 0x25c42134b038c8e) (w 0x268c3d8497181ce 0x1ac1754b059242 0x17c629385f0960f 0x1094584c3bd0671)) (q (w 0x158418884e09617 0x2c3e2a5892c961b 0x207440c8b118552 0x191c3268651103e) (w 0x2c562f7881b1627 0x204a58bc0d71079 0x201258cc80b0a02 0x2bfe4088aff162a)))))))) (q (q (q (q (q (q (q (w 0x138258ac64d1035 0x247618988dd123a 0xbd258dca1109a5 0x204258ec6550dda) (w 0x114440d8b1f9626 0x2bf44024b2195fe 0x2044228881b1642 0x192440f4afd95fe)) (q (w 0xfa42044b218596 0x2c9640b881a9647 0x205c4084b27889e 0x29f407888e4902f) (w 0x125436489ca9653 0x268c4908735097e 0x203c1ef8b29100a 0x120440b881b0896))) (q (q (w 0x1ec45908b27101a 0x202c1e78aff085a 0x18e240bc81115fa 0x193c40e49cb892a) (w 0x205e40888171643 0x2c9e407849d0f99 0x2372594c5210bd9 0x2ca459245678ace)) (q (w 0x205e40888171032 0x206c13a8b131009 0x201c57f88110896 0x2c964088b27102e) (w 0x2c9e2a7814509a1 0x279a595c5071031 0x2d44f34b2d81ae 0x35c2e78481165f)))) (q (q (q (w 0x112c227880f101a 0x10b440882751036 0x2c9440b880715fe 0x28ea598c7cd0f62) (w 0x113c407880d01ae 0x2cce589881b0896 0x206c59ac44b101d 0x2cca59bc5d70bc6)) (q (w 0x120c25f87330b4a 0x2cc440282a9103a 0x1ec43cb87cd07a2 0x2bf4405842d1022) (w 0x205c4038b37164a 0x35c3e64b3395fe 0x206c57185ec9673 0x3e41274ae39626))) (q (q (w 0x2c4e301861d0992 0x207458f881b0bda 0x2ccc57f881115c6 0x1e5e1e8879695c7) (w 0x1ccc06b85a51475 0x203c40684bf0f9a 0x2c94216844b089e 0x2bfc40b8807166e)) (q (w 0x204457e880b0f2e 0x2b8c40f88111606 0x188426684088f2f 0x93c12485bb0b82) (w 0x90e118880d0486 0x11d412184810f61 0x207424187b08487 0x2ccc40887970486))))) (q (q (q (q (w 0x90c59888048487 0x2bfc40b8807166e 0x188626284d08487 0x1e5e28884c5099d) (w 0x109a407c1f71451 0x177c473481787ce 0x2b8e1e185809453 0x104a57ec3c90b31)) (q (w 0x29144fd4aff8626 0x2c0e0b7857d148b 0x9ba58fc05702ed 0x14442f64b25829a) (w 0x7060e082da9663 0x246e209891b09c1 0x100a599c3130695 0x176c4f34b3787ce))) (q (q (w 0x18e440789a89677 0x277259ec96b0c76 0x18ea4eec5a50e96 0x7a40bb4b3f83da) (w 0x2d0e37e834a9683 0xfe25a2c0eb102d 0x1daa22ec45708ba 0xd42024b4791da)) (q (w 0x172c5354b498806 0x8ac5454a6b88fe 0x17ba5a5c24f0492 0x258c11e4b4d88a2) (w 0x10f405a89a3169f 0x15dc31d4b518b92 0xc8e19184ee96a7 0x4fc1274b558af6)))) (q (q (q (w 0x2d662b7863496af 0x43a5adc0b50479 0x19344384b5d851e 0x71c0a54b5f90be) (w 0xb94170839a96c3 0x2d8e155861c8737 0x1c825b2c5590c06 0x20401c477b8ef6)) (q (w 0x10941de842696cf 0x1d8c35f823c96d3 0x109c1de84b496d7 0x2dbe570885a96db) (w 0x101a5b8c44f0bdd 0x10125b9c405072e 0xcb420c4a95952a 0x2dde5b8886c96eb))) (q (q (w 0xe6e2f085050735 0x2de621180590849 0xb7c170843b1311 0x2dee34a86d09313) (w 0x18e25bec057084d 0x14ca564c6351592 0x1a40cc453388a2 0xf9c22182f896ff)) (q (w 0x2e0e10b8b7e9703 0x18ea5c2c50d0bd1 0xcac1ae4b878aea 0x2e2e2dc8b789713) (w 0x2dee08f8b7b04b9 0x16725c6c21d0479 0xbfc2054b8f842e 0xfac1754b91818a)))))) (q (q (q (q (q (w 0x8ac1f780a69727 0x2ac25cac0e10176 0x7342ad4ab18a96 0x171c21985e8972f) (w 0x2e6e1f58a389733 0x186a5cec4c509a5 0xfea5cfc399072e 0xee431d4ba1969e)) (q (w 0x16e430d4ba3876e 0x2e961c783930806 0x2de25d3c07106b1 0x2f416e4ba987da) (w 0x10d4222885a9757 0x1c144c48ad710ae 0x1444431839b0ea2 0x214c1e784f91076))) (q (q (w 0x20221cdc85f169a 0xe6e2f6839b0a52 0x237427e88e915ad 0xb8c42983cf086a) (w 0x20ee1f78460888b 0x273a474c0c31755 0x2ca4434452d8a5a 0x17b21cdc39b15af)) (q (w 0xf5c2cd4bab8a5e 0x148c17f8356975b 0x165a5d7c32107ae 0xedc1ac4bb18af2) (w 0x2ece072842900d6 0x21a25dacba30b31 0x21d4301865113fe 0x217c32688710c8e)))) (q (q (q (w 0x2e425dbc39b10da 0x2d7c4364b91889a 0xb345674b5f8736 0x180c5db8a411773) (w 0x1944323886910ea 0xe6c436885f10ce 0x194442f439b96be 0xb1c3018ace96bf)) (q (w 0x25425dbca410556 0x2cda4a8c0c5088e 0xfb42124b3785fe 0x21d457d88709777) (w 0x1944323864d10d2 0x9b25dec39b10ce 0x2d842674bbf845e 0x2f062de8b6189a6))) (q (q (w 0x65a5decbbd10bd 0x2f45cd4bc382d2 0x2bd60718af49737 0x21b25afcb5f10d1) (w 0x2f1e2f78bc5977a 0x134a5e4c64d10bd 0x218c40484c50282 0x262422284f90a16)) (q (w 0x215c24e8b2910d2 0x1144227885f10a6 0x1c743818bbd10da 0x10b417182e1082e) (w 0x39c42d8bc70196 0x1f4c07180df05ba 0x2cc443142dd8736 0xb742ea85df10da))))) (q (q (q (q (w 0xb761cd80e710b6 0xe6c433896b0e11 0x20240e384d29013 0x2ef443685110f2e) (w 0x2d7a16ec4c505ba 0x21d431f88710a96 0x133c598886d05ba 0x19144344797898a)) (q (w 0x2cc443687970a1e 0x23ca16ec2dd10ea 0x12743e947978c06 0x216c5948869088a) (w 0x21b4225845110be 0x2f1c16e8863177a 0x1116039897c85bb 0x9b23e9c2cb04dd))) (q (q (w 0xd407e480982d2 0x13c4b84b5f805a 0x23a407e4971809a 0xf9c2138a9f06a2) (w 0x216c42b885301ce 0x217c21b843d0882 0x216e21682dd0736 0x17ba474c3710969)) (q (w 0x216c4368bbd885a 0x2dc45e4886c90b7 0x2f260628a7c978f 0x24b25e5c64710bd) (w 0x29040d781c18382 0x9ac137822d03e6 0x2f2c43a82cb138e 0x2f1c438839b10ce)))) (q (q (q (w 0xc243b3486796ee 0xb7616e839b10ce 0x217c433c98915ad 0x214c16e88570e0a) (w 0x218c2ef891c95af 0x21c430185ed0a22 0x262437f892114d6 0x265443a8b2910d2)) (q (w 0x216c17282e305c2 0x1d4442982dd10ae 0x215a37fc85f15ae 0x1c0c42f82dd10ce) (w 0x2dbc42986ff0e3a 0x13e42f642dd969a 0xb765e282dd0dff 0x214e09f80bb0495))) (q (q (w 0x52a42bc55d138d 0x4fc4c841c5838a 0x165c1078a4090b7 0x97a431c54b13fe) (w 0x5c392486791ee 0x1c9644880150022 0x10a421283331599 0x4fc114824690d3)) (q (w 0x247610589329123 0x5960b2820d0331 0x1de2499c0370295 0x13f45864989898a) (w 0x2bc05b866294d7 0x140428388b8959b 0x2c364b589c695af 0x186c0e5828b035d))))))) (q (q (q (q (q (q (w 0x445624b6f8c3e 0x1440484ac59186 0x2b6a028c05304de 0x14544c4405387da) (w 0x36453281328123 0x1adc35986610d3a 0x97c02384169313 0x1ddc3b586d30b4a)) (q (w 0x3045124adb81b2 0x38c06f86e916ef 0x3e42f74bc5844e 0xa941138249178f) (w 0x29f25e5c7fb0592 0x2f2c47285ef01e2 0x2b661648ad89797 0x200c5e6c0f51469))) (q (q (w 0x20042f787f70c86 0xc4c2724bcb9796 0x2f3e09581270bbe 0x250a5e8c0e7084d) (w 0x19343fb4bd381d6 0x2f5e5e587ff17ab 0x2f2e5e586470ffd 0x1ba407181451465)) (q (w 0x218412482470176 0x28ca430c2270ff6 0x200c43082ad178a 0x2f5c40087fb1796) (w 0x30441242ad8fee 0x218624a863a904b 0x138a5e2cbd51001 0x92a367c6cf0e3e)))) (q (q (q (w 0x5c3744bcb8b82 0x17b2374c011002a 0x11443f84bd78a52 0x2f6e0a289c097b3) (w 0xaf44018b130bdd 0x1fb43e582a90bda 0x2dc43f94b13855a 0x2d343f88a3b0fe7)) (q (w 0x2c4c13186d1133a 0x178c3e580d7093a 0xab43f68129024e 0x2b843fa42ad8fee) (w 0x271a156c2ad1477 0x2c444014b138ade 0x1fdc15687ff0c8e 0x2f7432887fc97bb))) (q (q (w 0xab63fb82ad0ffe 0xc2a430c55d10c1 0x193c3fe4bdd8732 0x1fdc15688010a42) (w 0x11fc4d34bdf8bda 0x2f864c38186934f 0x2fa5f1c0cb0855 0xa8444840bf87d6)) (q (w 0x1ffc1568bc497cb 0x15d45d642ad97be 0x2f1628887f8975b 0x14843fe864f0fed) (w 0x35c3e54bdf8bda 0x17a25f3c25f0f97 0x2fae2198be984ea 0x1ffa5f6c22d04d1))))) (q (q (q (q (w 0x1eba5eacbd517be 0x1eba5efc23f016a 0xab43f587f71346 0x8ea5f7c3df0866) (w 0x1c8a5f8c7770cd6 0x126c24e84970d06 0x1e0d18009000e 0x2f7a004cbef0ffd)) (q (w 0x1fac2e781250252 0xa4c16d41a3855a 0x1ff412082cb042e 0x191c32880b51006) (w 0x1fa43f687f70f5e 0x4a40d1827904ea 0xab43f585cf024a 0x1ffc00487170cd6))) (q (q (w 0x1d345e78bc48013 0xf7c09581290e1a 0x2415687eb0b9e 0x1c3fb412589f2) (w 0x1d444ce84170822 0x14443fc8313179e 0x2412883df17aa 0x17bc5ec812509f2)) (q (w 0x1e00485ed0012 0xc4c13987cb1389 0x144429487f90fd2 0x1fac1ef8129024e) (w 0x1fc2092c009055a 0x17b400481250a4e 0x1e00387ed0012 0x1e003842f0fed)))) (q (q (q (w 0x1fca004c66b0ea5 0x15dc5204007800e 0x180c43189ff024b 0x191c32888030ffa) (w 0x49c5f3412b8ff6 0x13e409541278252 0x1dac3fb84370bd2 0x2f54400812711da)) (q (w 0x1fac00387ff0b92 0x2bec3fe4127855a 0x1fec32386511006 0x1fb45ea88010253) (w 0x1fdc00387ff024e 0x4ae16589c6824f 0x9d43f681290fed 0x200400387ff024e))) (q (q (w 0x1e15687eb17aa 0x1fe42ea8b310ffd 0xfe2003c0070bbe 0x1c51d412792c6) (w 0x68e3fd86e88253 0x1ffa156c0e11075 0x1ff43fb81290ca2 0x16741dc80928a53)) (q (w 0x154449646838b2e 0x15d42568a410346 0x1fec4e386c90aee 0x200c53780070fea) (w 0x4a43ff87fb0c8e 0x68e01b830a800f 0x1182374c5530c45 0x1fec5db44618892)))))) (q (q (q (q (q (w 0x191c40180070a52 0x200429481290ffe 0x30c54a40078fee 0x1e5ea80068253) (w 0x1b62294c66d0d7d 0xb9436b466d85ca 0xdfe172837e8daf 0x1baa261c2e50985)) (q (w 0xe845cb42e585ca 0x1bae2218b368db3 0xab2386c44d1735 0x17545cc42ad8892) (w 0x1f2e1c88ba48f5f 0x273a0b2c51b02c9 0x110c5d7451d8a3a 0x1fae24688f48fd3))) (q (q (w 0x2b7a3f6c60314bd 0x177c4ee47f18baa 0x1fd62f18ada8fe7 0x219a129c5e104a5) (w 0xddc25b47f78bc6 0x8ac42944b38966 0x1fe61b98aa8896f 0x2c0a3f8c4330fe1)) (q (w 0x4dc54247fb85a2 0x11dc23e836a8ffb 0x200600b8ab48fff 0x1d8a401c9fd1631) (w 0x1c58e483b86fe 0x218e1cc862290a7 0x219e47685a50fed 0x96a0d1c3970345)))) (q (q (q (w 0x138a13ec27d04fe 0x9fe0ec81d51372 0x23d62ea85df1175 0x23524b1c31309c1) (w 0x26e650e88d30c7e 0x273e32888f311a9 0x27760348167032d 0x1cf24fec64d11b5)) (q (w 0x235250ec0e501c2 0x340644a3b8ca2 0x1cb42554a5f8026 0x177c189841694df) (w 0x2ad61f6842a9553 0x2b6e1b5847907e9 0x2b7e068822504bd 0x2e2581c1df0ad9))) (q (q (w 0x19ee00386550cf6 0x1eba09ac1b30269 0x1b6258cc83d13ee 0x272426a80390a4a) (w 0x93c50882a90612 0x2726062806f027a 0xdec17384930811 0x19344634b1d86de)) (q (w 0x127c24e88a6966f 0x1f6424d87e6972f 0x194446947d9972e 0x17442eb8850972f) (w 0x2e6e32788d69733 0x236a5d2c64d172d 0x2cdc4f44baf8c8e 0xb640c881631376))))) (q (q (q (q (w 0x92c2e08b1d00d2 0x272406284b7027e 0x2eba59bc2a9089e 0x21ac46b4bb78c9a) (w 0x15e419a805c978b 0x175c421433583f2 0x178c4514bcf8baa 0x104a5e7cbcf109a)) (q (w 0x2cdc5ab47198e32 0x3145ab4b37818a 0x2f660b1819097ab 0x3ec25b813f0e92) (w 0xa8448e89bb1392 0x2cde59b88ad17aa 0x9ba5efc63f1169 0xb240b08be781ea))) (q (q (w 0x2fce32588ae97df 0x19144574bf58aee 0x2fe631f88b297ef 0x6ba5fdc64f11a1) (w 0xdf4034891d17b2 0x17041158a95163a 0xaa4150813f0496 0x27240628bd5054e)) (q (w 0xf4444149c9966e 0x16c2144b1d87aa 0x13c2144b3780ae 0x1bec18f4bd58096) (w 0x278e00389e297b3 0x159250bc007142d 0x1c3ad4565800e 0x55e00381568eb7)))) (q (q (q (w 0x2a32ac0070ca9 0x1c32c400b800e 0x219600388648cb3 0x196a331c0070cc5) (w 0x1c330465b800e 0x1ade00386b68cc3 0x1aca3a7c0070e9d 0x1c32f46b3800e)) (q (w 0x19e600386788cbf 0x24f20d2c0070349 0x1c104493d800e 0x2b360038acc8413) (w 0x12c2003c0071311 0x111c451498988ca 0x59c0cc4bfd889e 0x112c4454bff80d2))) (q (q (w 0x300623284b49117 0x482601c6610d6d 0x2ff4445408d811a 0x1454278488b8bca) (w 0x1ea2602c4c502d2 0x2342603c88707a2 0x14ac2928885079e 0x1a140f28a829813)) (q (w 0x2a0e330865b0d6e 0x1a7a605c6550cdd 0x572099c1330cc2 0x1d220aec6b30d4a) (w 0x22b400b8011002a 0x303e331836a981b 0x138a5c2c2791709 0x1b4c3a5825f0b62))))))))) (q (q (q (q (q (q (q (q (w 0x1092608c7770ed6 0x1672609c3ef01d2 0xe5c4314c158a96 0x188c3028490872f) (w 0x175c5f448638c3a 0x49609289c697d3 0x305e0cc802b0325 0x13c260cc5bb0c35)) (q (w 0x13d260dc5bf0a3e 0x2f5448c4c1d936a 0x9aa48cc0e5166e 0x307e2e08b3781ce) (w 0x10a24e9c0e713a5 0xdfa610c8690672 0x308e1898315159a 0x13ca33fc6590cfd))) (q (q (w 0x1c2a612c16b0666 0x2682613c499092e 0x2686137878502c2 0x303a614c1cd0101) (w 0x11342054c2b85e2 0x26b2616c3010186 0x1ddc3b6866b1242 0x14fc2a1861c935b)) (q (w 0x30c60278336985f 0x9b2619c50f09e1 0x12c455e4c3581ce 0x62255ec37d06f2) (w 0x266a4c3c5e9130e 0x192455e4c3782aa 0xde41b9844b181a 0x19446064abd86fa)))) (q (q (q (w 0xdcc2a089929873 0x2af4461853f06f2 0x16c44b1437988a2 0x9dc0aa81889327) (w 0x9a458f826a957b 0x30ee073826e963f 0x133a5ecc66317b1 0x3f261ec4d11266)) (q (w 0xba261fc0e1017a 0x62a051c0350146 0xc4c2b34c418262 0x302e60580668acf) (w 0x27d618d80d913e9 0x2df2621c0d70ccd 0x1d2c2b34b7d80b6 0x16c19c45678b4a))) (q (q (w 0xde61bc85f2988b 0xdf41b98b710921 0xdf6096823886e7 0x150c29f83730c35) (w 0x148432788c286e7 0x22b41b988cb06f2 0xde6177890e86e7 0x8f229fc0550671)) (q (w 0x2a441a548c38526 0x1acc0a9865a921f 0x1fde0aa87f69523 0x18da623c059066d) (w 0x102a2a0c5410a86 0x1941a54543805a 0x60c10d82709893 0x9c633586ad0476))))) (q (q (q (q (w 0x8ea625c0c301f9 0x233a626c99b02fa 0xdcc46386470a82 0xb546174541915a) (w 0x22b432685411196 0x6221b9c373118e 0x150618f803f008e 0xfd2456c3ab082d)) (q (w 0x115c55048c790a6 0x232e37a836b05ea 0x233e37a82f515b5 0x122a550c4590ec5) (w 0x74c0af4adb86d2 0x61a617c1870316 0x1a9c6174c4f808e 0x180630087628d4f))) (q (q (w 0x55455e8135030d 0x31463308bd90d3e 0x4d60c381350311 0x314e00f834110a5) (w 0x1b7a62ac1df0311 0x1cba0d2c29f034a 0x28f43de46df80d6 0x137c353837e98af)) (q (w 0x1be433646a7830e 0xda422c831f0ec6 0x31662898a928df3 0x5544298027030d) (w 0x303a62dcc530626 0x24e262ec2f3061e 0x20b445988af0552 0x22d262fc4750c8a)))) (q (q (q (w 0x20b44598c618d86 0x317e23a8c5f18c7 0x13ce28984c509e5 0x24841fc8c5718bd) (w 0x10cc3d785c70eda 0x54449e4c5787be 0xa043b14c5f8632 0x220c27988b898cb)) (q (w 0x221c62c88bc89e7 0x31a6165826a98cf 0x120423f847512a5 0x315c24086470f66) (w 0x1ebc3b6892107f2 0x254e21983df0b8e 0x315e3228939115d 0x22cc15486c3116a))) (q (q (w 0x31ae3de84750912 0x2a1455881451459 0x191445988af0552 0x32c51a88b50c7e) (w 0x20b44228c6b0fe2 0x9dc3238a2d86e6 0x11fc240895512a6 0x254c13b8a2d08ea)) (q (w 0x236c51a884e98d7 0x293c57d883298db 0x31be41b883915f7 0x6ba517c373145d) (w 0xdcc13582c50592 0x235451789fe98e3 0xaa44d98a35028a 0x2144587884a98e7)))))) (q (q (q (q (q (w 0x31bc63682a918e6 0x193432386510196 0x9dc5168c6b0fe2 0x254e1b985e512a6) (w 0x1d8a00ec01d1519 0x15a2516c53d0a76 0xda42fd862d0c8a 0x31ae178836a951b)) (q (w 0x1aca637ca7d1089 0x2c5c3ed41ff83fe 0x8c44a980a918de 0x2fe43d7876b0b4a) (w 0x9dc6378bf898e7 0x8c44a980a918e6 0x4bc0da823898e7 0x68415a8a8c98eb))) (q (q (w 0x214c62d85dd18ba 0x24ac331812f0eba 0x1ab4369821d01a2 0x1143c487770cd6) (w 0x17543b585a50822 0xfe41fd83871632 0x24841ef84330b8e 0x1d8a546c7af0eda)) (q (w 0xbc462e8c230bf6 0x20b263bc0af07be 0x4c45464c7998e6 0x76462a4a8d9256) (w 0x87c35982bf0c5a 0xdfc22c812f0ec6 0x314c1898c5d185e 0x1e243bb86ad10a6)))) (q (q (q (w 0x171c1fc83fb070e 0x198c32d876d1242 0x104402286590d46 0x10cc3d7876b0b4a) (w 0x19fc58c83df0baa 0x1694208804505ba 0x175421987af0ed6 0x31c20eccb1907be)) (q (w 0xc4c61742bf8b76 0x2646054c558682 0x6d40dc818b18f7 0x4bc11d81b985ba) (w 0xaec15a86b3011e 0xd8c1c18bd9186e 0x2b3437a8c7705ea 0x2bc05b865b0cea))) (q (q (w 0xf7c10e8a2d05ba 0x87409785dc98ef 0x31fe1498c5698fb 0x4c40ec8221047a) (w 0xfe423a87770cd6 0x24841ef84330b8e 0x76645587af0eda 0x19ac0ec8c7f0471)) (q (w 0x171c1fc84750eee 0x1db449083df0866 0x19ac16e8a8d0f5e 0x76645587af0eee) (w 0x764546c0b50f79 0x11ec14f41d998f2 0x7660ec8bf888f7 0x31cc0ec82791059))))) (q (q (q (q (w 0x317c3528c2e83b3 0x1bba352c1870d66 0x76262fc8df11ba 0x77c2c441d98c8e) (w 0x291a0efc2010312 0x194a639c50f0ade 0x152410f86b703be 0x19b422c84790ec6)) (q (w 0x214c1898c5d067e 0x17542e3812f18a6 0x1ddc356876b07be 0x9e43d787730ebe) (w 0x1e443ab8661070e 0x31544294c798cc6 0xb7432c86a318f2 0xfec1c387770d5a))) (q (q (w 0x171c3b6892107f2 0x1dac2d28411008a 0xf7c2ea84330f5e 0x22d263cc2791632) (w 0x31fe459861f0c06 0x88411e82930c26 0x11ea640c47504f2 0x74c32f86a50db6)) (q (w 0x62c10f861318ea 0x7c11f8239030e 0xe1c16e8c790262 0x16942088c81008a) (w 0xfe41fd85d50ed6 0xf7c219876d1242 0x1ebc3bb86ad0cd6 0x11ee2e382791632)))) (q (q (q (w 0x2334516821b18d1 0x1dac2ea847b1092 0x9e43d78b190196 0xbd223dc3df0b8e) (w 0x1ca435886f1061e 0x184e1c3848b0e4e 0xc3c18986b90cd9 0x1bb418c84c28de3)) (q (w 0x1d8c37882f50dde 0x1ca61c386130c22 0xc3c37886b90c01 0x76423d89528c03) (w 0x2a4e2878a9288f7 0xd342b681810b11 0x1c8c1c683850342 0x183c22c86530916))) (q (q (w 0xc3c1898c230ec6 0x1d7439580b507be 0x31e611a83f30f22 0x233c3b183190cd9) (w 0x183e1ef84850c1e 0x180c31c8ae3138d 0x79c15888b515c7 0x6242c48c0b012e)) (q (w 0x1ab416e81d10402 0x7cc13740978b0e 0x69c3da8b0d1903 0x1aca641c37315c6) (w 0x320c04b82b10512 0x137c2c382dd0cb6 0x1be43b184d909ba 0x186c2a2845908b6))))))) (q (q (q (q (q (q (w 0x320a04bc4750c06 0x2f6426c82898596 0x1ed404b848b06c6 0x194c2c388b51166) (w 0x8d411b8c790c1e 0xf7c2ea85c7025e 0x1dac3bb80b50866 0x1dd4382876d1242)) (q (w 0x9e43d787730ebe 0x1cac05b80af0cc2 0x25e16e8acd0f22 0x80610282010d65) (w 0x1624102c38d0a91 0x60c0af8b03033a 0x1c2a1c6c6530402 0x8ea22dc48508f2))) (q (q (w 0xe3410f847998ca 0x308c617834308b6 0x196c1ef830f0626 0x2b343c8875d0eae) (w 0x2bc05b86590d46 0x53413687b48687 0xe3632982010306 0x7fa138c2cb04e1)) (q (w 0x2a4c42541ff8406 0x60c138814d108e 0xc646178c0b03fe 0xe34242864b119e) (w 0xf7c10d821f0466 0x1db449080b50866 0x2b343c8865b061a 0x2bc05b86590d46)))) (q (q (q (w 0x1d7c04b8343116a 0x1ddc356866b0ee6 0xb7413c87af0ed6 0x22ca138c5c70baa) (w 0x8ec30782931216 0x25c1a188b504e2 0x1dac21985d50b8e 0x24843bb866b0d5a)) (q (w 0x1ebc3b9875f0eda 0x2dc057866104f2 0x1f0423a82dd159a 0x25e02280cb016a) (w 0x152c26a84c50f7d 0x152c29184d684e3 0x15240ef86b28687 0x1d8c2fb85ff0ca6))) (q (q (w 0xcfc61182f10e16 0x4bc1ef830f0682 0x78c54141df846a 0x16a4359815709c6) (w 0x1a5c32986150bf2 0x19fc3a587830eee 0xe241b287c10cb6 0xfd4429836317b2)) (q (w 0x1142e3876d1242 0x169420882dd1632 0x175421987af0ed6 0x4ac3da438d87be) (w 0x22cc14487b489bb 0x13641c685870c96 0x214c45a836317b2 0x32c097823703be))))) (q (q (q (q (w 0x1dcc3af87770d5a 0x1d5c05b80af0cb6 0xb740228acd0f22 0x1694208809707ea) (w 0x248458c85d50ed6 0xf7c13c87af0eda 0x2d43e084330b8e 0xe3414b815683bf)) (q (w 0x214c1b18bd90f82 0x171c3b6892107ea 0x104416e8b19008a 0x9e43d7876b0b4a) (w 0x194c1ef85d50866 0xa2414d81ba8513 0x214c1c583890306 0x1ab432c86a318aa))) (q (q (w 0x169420880450eee 0xb7458c85d50ed6 0x1ebc3b6892107ea 0x10cc2e383df04f2) (w 0x7fc60541bb8ca6 0xe341448297030e 0x1a8c62a87c10cb6 0x24841fa82dd0cb2)) (q (w 0x2c6402285c70eda 0x10cc3b585a50822 0x1ddc35683df0baa 0x6ec32982790f5e) (w 0x41c160808c8513 0xa240cf819d0406 0x1b8c33f86970376 0xd8c32d86850cea)))) (q (q (q (w 0x1a8c62a885306ca 0x1143bb86ad0cb2 0x17543b585a50822 0x1db449083f51632) (w 0x171c1ef82790f5e 0x11e2046c2dd0866 0x804605821f0d4e 0x13742ae8589040e)) (q (w 0xe24046864b1166 0x315442988b50706 0x1ddc33586ad03be 0x1e4432d87730ebe) (w 0x11432c86a3159a 0xfd416e80af016e 0x1dac2d28411012e 0x1db44908b190baa))) (q (q (w 0x171c1ef82790f5e 0x23605a87c10866 0x61a04bc1dd0131 0x1acc0ff81d31816) (w 0x30ba04cc2dd0cb6 0x76404641bb9816 0x31bc416408d88f6 0x1d22144c8b303bf)) (q (w 0x89c07180df144a 0x22d4422882d146a 0x11ec05481d9011a 0xb061b18ada811b) (w 0x76e0ed81dd0241 0x60c0eb81d50241 0x75e34b86ad03b6 0x60a0edcc7b0311)))))) (q (q (q (q (q (w 0x77616e81570132 0x2a820edc2dd03b5 0xfec1c38c5d0cda 0x874516843307f2) (w 0xc4c2e385d507be 0x266c0bf834c871b 0xfec1c38852869b 0xb04463447987f2)) (q (w 0xa04391447b86c6 0x135226fc45909bb 0x35c3ed45498c32 0x2dc098892a8c1f) (w 0xe14142834c8ca7 0xfcc22c848b0e46 0x6221a6c0b50e56 0x1c0a7899b03aa))) (q (q (w 0xd04178836b0bfe 0xf7c097834d07ea 0x62a1a6c30f043a 0xa7c1fa81b50682) (w 0xd3411d828109be 0x62e05a821d07be 0x116c2fb8c6b07e9 0x28b461187630316)) (q (w 0xc3c36e83df043a 0x198c395847a8317 0x7860f0808e836b 0x23413b860f1631) (w 0xd361428762811b 0xa0c08a445984b6 0x7fc111827d04b6 0x2f6462881551816)))) (q (q (q (w 0xfcc42983630716 0x11ee16e865b04ee 0x8843008c650479 0x17de1ef86f118ba) (w 0x86c10e8c691091 0xfea2ffc8cd145a 0x11f43ff8acd0bee 0xc3e18783df08ee)) (q (w 0xfd419fc33f097d 0xb742e385ff061e 0x1cec3bb866b0196 0x1143b689210eea) (w 0x2c642ea84330822 0x9e43d7876b0b4a 0x3102187c64d07be 0x19b22ffc85318a6))) (q (q (w 0xa04516876318be 0x1bcc09786e1053e 0xbd411e823f0dea 0x19d62d280030442) (w 0x74c352826d1091 0x61c10d821f029a 0x4c43298c75047e 0x19d44298c530bfe)) (q (w 0x32c16e85c707e6 0x268c3bb866b0d5a 0x1044022876d1242 0x10cc3d7876b0b4a) (w 0x9e458c83df0baa 0x74e23e8477061e 0x41c0c181d702bd 0x57e356821f046a))))) (q (q (q (q (w 0x1c8c14382850241 0x1a5c0af81218ec6 0x1a8c32d86850cfe 0x57e16e809d0cb2) (w 0x75e27988f318cd 0x16240eb89cf11b5 0x67c4cd8205029a 0x1d8c2fa8723050a)) (q (w 0xebc336815f043a 0x9e446f83a7075a 0x198423a830d0da6 0x1044022809d0eae) (w 0x57e16e85d50b4a 0x87c11a81ff0375 0xb7432c86a30cb6 0x1984336867f0242))) (q (q (w 0x3132090c2dd013a 0x1d8c39184df050a 0x57c3368121043a 0x1f043ff88df075e) (w 0x27405b8acd0cc2 0x171c23b81d307f6 0x1a5c35686d305ba 0x1dcc3af87770cd6)) (q (w 0x1143b689211346 0x1ebc3b585a50822 0x2c641ef85d50866 0x1eda090c30f04f2) (w 0xe0c25f415f8686 0x27405b819f90a6 0x171c09083f907ea 0x24843ba873b05ba)))) (q (q (q (w 0x169420880450eda 0x175421987af0ed6 0xc3c13c8b1907be 0x23432681d9011a) (w 0x20dc3cb88328243 0x12044aa41bb9072 0x7640e9c47508fe 0x10420ebc121011a)) (q (w 0x17543b585a5067e 0xf7c3b6892107ea 0x1ebc3ba873b0b8e 0x816219808d03ae) (w 0x11410282dd033d 0x1cec1fa8411004a 0x1dd404e89210b4a 0x1ebc58c876d0ed6))) (q (q (w 0x10cc1ef85d50b8e 0x75c0908953011a 0x67e1b98afa808b 0x29f415489ff1095) (w 0x21420ebc603033e 0x75e0eb883914fa 0x38c06f81490e5d 0x20dc4278c6d1322)) (q (w 0x19440ebc1d7040b 0x2a402282770c9a 0x7642f2812112a6 0x27a41274045811a) (w 0x15644b586c8811b 0x180c479861b1096 0xc542fb412186e6 0xa4c1be8a5883b3)))))))) (q (q (q (q (q (q (q (w 0x317210fc54b1272 0x24fa143c2f1062a 0x70c52989850516 0xdcc30189ff0686) (w 0x15742708270861f 0xf2426a85990982 0x61c1a581fd025a 0x19fc021803d0312)) (q (w 0x9c62a582dd081e 0xc341438c73116d 0x1f5413884171552 0x125416e83df061e) (w 0x354566427185de 0xbc4143836b082e 0x129c25180af07be 0xd0e01f8c4e867f))) (q (q (w 0xdac56680d5082e 0xdf61ef84a70946 0x105c021803d030d 0x87c45943438686) (w 0x48446a43a785de 0x87c3f243ad91a6 0xbbc1d683a7093a 0xf7c1fc83fb08ea)) (q (w 0x1b243e443a7892a 0xc3c3e443ad9362 0xb741d6833f10fa 0xbbc05a87c1092a) (w 0x484459430f9166 0x1f0c18783f508ea 0x2d43e4849507be 0xfd413887e0861f)))) (q (q (q (w 0x12541ef812108ea 0xc3c24e84970f8e 0x2d405b80af0f92 0x4863a585a5074e) (w 0xbbc459821f0fc1 0x87e1fc83fb08ea 0x87c138c0b50f59 0xf7c090849b0952)) (q (w 0x87e24e87e48243 0x10cc2ea85c70241 0x1ddc33586ad008a 0x1c143b5876d1242) (w 0x48613c87af0eea 0xbe26a802f0389 0x105a0e2c2cb0d91 0x1bbc33181d901aa))) (q (q (w 0x8e411e81310442 0x8861b585a507be 0x129c110829318fd 0x1f6c1c3847505ba) (w 0xf7c1fc83fb08ba 0x7143da42219156 0x88405a87c7116a 0x17542e38651092a)) (q (w 0x19ac3b580450866 0x1ebc3b689210eee 0x8e2110c12104f2 0x882187c12f0532) (w 0x1952090c1210c8a 0x184c393841701a2 0x282110c3870916 0x139c33640a181a2))))) (q (q (q (q (w 0xdac0a787630762 0x31f4003870f071a 0x2c33084790cc6 0x1dd414a81110142) (w 0x28b4329874b0da6 0x11743fa85d50ed6 0xfec1c3821d047a 0xf7c21985c707f2)) (q (w 0x24ac097876d1242 0x9e43d787770cd6 0x7640688416871b 0x126c61386ef0cb6) (w 0xe1c1c682210932 0x24841fc83fb08ba 0x19ac32985a50eda 0x17543b58a2d0eee))) (q (q (w 0x1ebc10e87f50b8e 0x76613c83df0866 0x97c110c15517b1 0x129c19f8417071b) (w 0x2bc10e83df01ae 0x139c0f1856a874f 0x308c3368155186e 0xd9422f88cb0ec6)) (q (w 0x874516874b06d2 0x1c8a1d6c75d07be 0x139c1bf8763050a 0x137e10e874b1336) (w 0xdfc11d84dd0ec5 0xd2c26f815502fe 0xeac1d483b1036a 0x6d6398821d0956)))) (q (q (q (w 0x9f411d812d09a5 0x14d427385630586 0x19b426c8155186e 0x161c19e8c230982) (w 0x117c1d688cb0ec6 0x1d2c0da836906ca 0x1b943308acd016a 0xe9c17780af0016)) (q (w 0x16941ef821d145a 0xad42fe86ae84fb 0x87409782370bba 0x30dc31584e68587) (w 0x23c0dc436582aa 0x1d8c140829f033a 0x8ec047c36506fe 0xdac17883830586))) (q (q (w 0x31dc25084a5020a 0x1d2c2d283a704fa 0x2d41ef821d145a 0x1a1c32a86db159a) (w 0x2bc32c86730016 0x62c110419d85ba 0x6d406b841704be 0x2d410e85a507be)) (q (w 0x62e057865b159a 0x9740aa86291075 0xd1404741b584be 0xb0c11d81b5081e) (w 0xe140c584a9020a 0xfd422b848b0582 0x1ab436985e5033a 0x1d2c3b689210cee)))))) (q (q (q (q (q (w 0x1dac51687750e0a 0x1cac05a85c70baa 0x1a1c32a86db159a 0x2bc32c86730016) (w 0x19ac329804503b2 0x1ebc10e87f50eee 0x48413c83df0866 0x103c1c6408f85ba)) (q (w 0x57e0af8a1e820b 0x29520c5c56f0c6d 0x4b40be858902be 0xa142b6823b1336) (w 0x1d8c39181a10502 0x1d7410e825106fe 0x78c328856a82bf 0x57c0aa8c3709ce))) (q (q (w 0xe0c1c48105082e 0x1ffc1fa82ef05e2 0x126424d8497184e 0x2b3432d875d011e) (w 0xb740ec80b5015e 0x1db449086d3008a 0x1dcc3af874b0b4a 0x28b43bb866b0ca6)) (q (w 0x1fd42e385d50ed6 0xf7c21987af043a 0x139a047c12104f2 0x33c0a884ab0aca) (w 0x24f433186d70e5a 0x4161b5870b0d6a 0xbd4273817f0695 0x1dac3a586f506fe)))) (q (q (q (w 0x1ef2090c7750e0a 0xfe423f81519486 0x9e43d7876d1242 0x57e2e383df0866) (w 0x214c33f8c55082d 0x185429b838906fa 0x1a8c11985ad07e6 0xf7c11a83430cb2)) (q (w 0x5f616e80af016e 0xdf422d867f1159 0x2dc1ef83430cb6 0x67624282dd015e) (w 0x8d40be83f50f82 0x1ddc35685d50b8e 0x290c3b585a50f06 0x1ebc3b689210866))) (q (q (w 0x5f60af83df04f2 0xa1c611845f0ec5 0xb7419f867f082e 0x28b405780b70b4a) (w 0x15bc61941a187be 0xb2c31c41b5898a 0x1f240ecc8450373 0x125411b86150bea)) (q (w 0x60c04b80668443 0x1adc0ee8099185e 0x88411d82970536 0x1954337866104f2) (w 0x193416e86590d46 0xbd41c183890716 0x2b3437a863f0342 0x19dc33586ad05ba))))) (q (q (q (q (w 0x10cc52187830eee 0x2bc05b876d1242 0x1ebc3b5817d145a 0x171c2ea83df04f2) (w 0x1352033c15f07e6 0x1d8c30a84c10a8a 0xf7c2ea85c708be 0x1ad419f8a6e812f)) (q (w 0x18e204cc0b70dde 0x130c3b185f51362 0x139c17a88b50dda 0x105c01e80430696) (w 0xeac1d483b1094e 0x1d2c24a82dd0132 0xf7c2d28a2d016e 0x1f240dc87b48133))) (q (q (w 0x2641c486150bea 0x1c143c18495012e 0x1db44908a430eea 0x8dc31f812d05de) (w 0x1ddc35685a50686 0x5f41f980670866 0x17541ef87af0ed6 0x9e4047815f0b8e)) (q (w 0x19e047864d008a 0xeac25380db082d 0x2b34005836b0d02 0x2bc05b82dd07be) (w 0x41c0ea811c812f 0x1b5c3b185f9127a 0x11c18d80410312 0x169406a8417007e)))) (q (q (q (w 0x28b416e836b0d12 0x11c31f84aa808f 0x10cc22d86b50e5a 0x1ddc34b86ad05ba) (w 0xf7c3d7876b145a 0x115c23f85c70baa 0x15bc4544047890a 0x192c3e189b10c76)) (q (w 0x105c02188b509ce 0xeac1d884a5094e 0x6740978097008e 0xfd423f8457090a) (w 0x2bc0be8a2d00ce 0x12542ea85c702be 0x16943bb86ad008a 0x23c521876b0e96))) (q (q (w 0x1ebc3b689210866 0x482023c3df04f2 0x3441d483b10cc6 0x1ca43b18417020a) (w 0x121409782970c22 0x24ac22e823d08fe 0x1d2c2d283f907f6 0x194c3b689211486)) (q (w 0x1dac51687770cd6 0x8743fa85c70baa 0x9e41ef84330f5e 0x25e0aa84e680cf) (w 0x53c4cd81d503b5 0x874097807d000e 0x1f616e86550ce2 0x17e403e86110475))))))) (q (q (q (q (q (q (w 0xd1404b837f0ec6 0xeac1d483b30762 0x1b4c1f9848508b6 0x1c143a586770d5a) (w 0x1db44908a430eea 0x171c2ea876b145a 0x19c057865b159a 0xf7c219821d0fea)) (q (w 0x1ddc335865305ba 0xeb203ec2790f5e 0x198449086d30c96 0x1ddc3358653015e) (w 0x1fd40338acd0c7e 0xf7c3b5821d0866 0x1ebc3b685c70baa 0x1934255409984f2))) (q (q (w 0x18e43e440b78e62 0x5fc00381e70562 0x175411d812f0302 0x1b4c13c849505ba) (w 0xec41d9821d0cd6 0x266c0ea8182800f 0x8dc14d86b7029e 0x1d8c2fa85f9000e)) (q (w 0xbd41a5809706fe 0xd8c1d583a90762 0xfd41d38099016e 0x198437a863f00fa) (w 0xb7403380af159a 0x169435686d3008a 0x290c3ba87050e96 0x194c3b68921011e)))) (q (q (q (w 0x1dac51687770cd6 0x8743fa85c70baa 0x9e41ef84330f5e 0x2a144164007808e) (w 0x1d22023c8b3108a 0x27fc457406781c6 0x38c45a8a2f0c8a 0x51405d8749167a)) (q (w 0x11c53e8b770552 0xdcc4598845105a 0x1f625487da808f 0x1c0228495008d) (w 0x23e25487de808f 0x4d417a86f30d3d 0x105c01e80430696 0xf600083ab0752))) (q (q (w 0x18409a8043082d 0x1ae4377869f062a 0x20b2000c001007a 0x1c0238845044e) (w 0x10e25c83f8807b 0x11e3d7876d1242 0x18621983df0b8e 0x1f4204cc19f1071)) (q (w 0x26407787d9146a 0x1f94030865103ae 0x179401e849d0936 0x1860038045081a) (w 0x303a04cc0e30e5d 0x2be25184a70002 0x1f3a05bc5b7099d 0x29f43e840db893a))))) (q (q (q (q (w 0x1f9424e80a901b6 0x114030803d093a 0x18a43b1403d800e 0x41628784ce80c3) (w 0x184083c0d112b9 0x95420b4061844a 0xbcc00f8187063e 0x1843b18663004e)) (q (w 0x12942d283df0cda 0x9c00f818680c3 0x253a00fcadf0cc6 0x7c0aa80610bea) (w 0x1ae435a836b0dee 0x169416e83df0002 0x20b463088ab094a 0x1ddc35686d30baa))) (q (q (w 0x11743ba87050ed6 0xfe41fd838708ea 0x24841ef84330b8e 0x22cc13b87af0eda) (w 0x20bc0da88328003 0xa1c5ec40619072 0xb1c364411d804a 0x22d4090c37316ca)) (q (w 0x57e45984950952 0x54c01fc03f0269 0x54c01f841682fb 0xfe34d865901b2) (w 0x4120c0c5590295 0xdcc1634105898a 0x6761b981ae8313 0x1c220cfc37312b1)))) (q (q (q (w 0xdcc4dd41a186e6 0x7561b98960835f 0x29020ebc37312d5 0xdcc15241dd86e6) (w 0x8861b98a3283cf 0xb3a112c3730f09 0xdcc008423386e6 0x8d61b988728023)) (q (w 0x5a00ac3730029 0xdcc555401786e6 0x9f61b98a36846f 0x2be2142c3731549) (w 0xdcc55d429786e6 0xb061b98a96854b 0x2a62161c37315d5 0xdcc5b742c786e6))) (q (q (w 0xbd61b98b0c859f 0x200218ac3731239 0xdcc60e433f86e6 0xda61b989b486cb) (w 0x2682092c3730249 0x6cc104437386e6 0x88c34e8a7703fe 0x1fd41a1817d0a82)) (q (w 0xfc37b811d050e 0x1ddc35686d307be 0x826012876b0b4a 0x1504111869d0401) (w 0xa1c37b87f502fa 0x1ab41ef803f023a 0x943b585a50eee 0x1140af87da82fb)))))) (q (q (q (q (w 0xaa44f942018c1a 0x60c096824c8687 0x1162126c21b04aa 0x9343b1437d8446) (w 0x302c1be872303fe 0x196c331860d026a 0x93616e86550d32 0x1c8c08482810229)) (q (w 0x183412682550ec6 0xb7400586870cc6 0xdac20b82f10716 0x19ec331811d06fe) (w 0x127434886d30b8e 0x80424b849b0932 0x941f980a9008a 0x1ddc356876b0b4a))) (q (q (w 0x183401e82770f5e 0x10cc0bd82dd000e 0x822084c5d507be 0x42406c841702fa) (w 0x1c21985d507be 0x1ebc3b585a505ba 0x1264306803d04ee 0x5ec0228201092e)) (q (w 0x114100849d0fbe 0x1b9c53f87628213 0x45637b86fb05ca 0xbc4378834d0c01) (w 0x28b40a78115063e 0x27c56f8107082e 0x1f3c084800501a2 0x10cc2ea85c707be)))) (q (q (q (w 0x1ddc36982dd000e 0x9dc3d7876b0b4a 0x126424e860d007a 0x11410084970936) (w 0x78c12d400582f6 0x25c272856b0b62 0x7840ed409f82aa 0x27c207847b04b2)) (q (w 0xe0c178838b0ca2 0x127433b869106d6 0x80424b849b0932 0x7c3ae867b008a) (w 0x27d41ef803f0ce6 0x10cc3b585a50e96 0xb742ea86d315be 0x1ab40128155000e))) (w 0xf413b87af0eee 0xfc17b0c1a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,168800160675830036712926324623715286196244),(2,5131749242649214516916476910575637),(3,50779349004302458756177961),(4,2941237),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,810728206269186100),(14,89464347826474012186419205),(15,42039289800734730532935933621552095253),(20,103366240837765),(23,8707881124070914588813),(30,415985334364876313903940157481),(33,841834289141923651825940709396),(34,4464580491881843695657),(35,164715941505283885459060737727512552341524),(40,113262449844367),(41,1148538315999994054),(48,6641575533350331662388),(51,824241754735673440),(62,69825431593047),(65,108313439215748),(70,815247201072742524),(71,69826169790551),(72,127006882062505),(73,1144045712428351662),(75,886400735498763035595321565225),(76,9297983254904349687932),(80,1062178850868946647605405974547),(81,896324638145159302),(87,9442694481996107913105719558291113853659072254345729243116820247745806340),(91,138004548878532),(95,972894630990749843),(109,810701265616691252),(118,963869838073323654),(130,132506990731460),(133,12483518613),(144,17114833118),(146,1148557009375183037),(147,93393799624234754296659988),(148,9298140916629932490885),(149,140204713033911),(153,19948899517284195091136516),(154,6004316231097974687095264643186692),(168,102763306785655855682043957),(171,2150190453584585897409895756611588),(174,262460819745340580137078677510),(175,558499136728129567),(178,1085494515534733448),(182,855784546259615879),(192,9335119953376042066052),(196,17114325164),(197,1148555360108077246),(206,12483674284),(207,9408978987815210918053),(208,1040435979809554582),(209,995412079304810661),(210,37480611392548597035008028),(213,72846562326915467196104877),(214,138551150149807),(215,12685058222),(218,140203907670182),(220,140204511576247),(221,8117378109642684366900),(224,1148557005952614573),(226,140204712902839),(233,567506885604450356),(234,105015844151461),(235,140200551833772),(236,1148555358831902774),(237,221518342828355277054409305934823943817506024302100484),(238,16980091054),(239,1139492076028084276),(243,139100905971886),(248,17282053251296826546201529867038933014),(255,14610298719827592028177),(256,76469022671118276655489065),(258,9297825615172019339316),(260,698484571829897328955647687577591350349297777791357047742465441824834979209846802),(271,1134975282328625239),(272,1148518522441531542),(274,1148518522240204950),(281,9408924972107942928520),(282,1139531664621707438),(283,76473450466230945212580028),(284,11363464596172608667668),(289,11274756136),(297,8376892688969619483514553105850423),(300,11437260579666835849238),(304,93696104703966975753502742),(307,105014636109975),(312,46732801196053),(318,140203907727537),(319,59489240650537402473218025833338626086),(322,140203907596460),(323,2150158273491421285300415744196626),(324,666600921014648884),(331,140204713058494),(338,16174760113),(342,127008023060627),(351,138000991617174),(352,1148557009375191221),(353,140203907670193),(355,8043748802220925706372),(359,1139548159443722414),(366,67),(371,108311694327940),(372,109411205955716),(373,116008275722372),(374,124804368744580),(378,1148557009173799084),(379,1459212463857246212),(380,9335025395928628043977),(389,954875284611965060),(391,93089354384378223936118804),(394,12483698857),(398,12027664488512367419398),(401,8781695141208057831625),(410,40047841438432966402568670886589694087),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(415,981897982156251301),(417,139102986346644),(419,1866199586675493380595453123526664),(434,71939646596761015184359593),(436,1040433780048076967),(439,112709740839044),(441,9408695262137929769110),(442,113809252466820),(444,972894627433259077),(445,120406322233476),(447,27381252195),(459,139101979844796),(461,1491011),(489,812122821762932697843678453768),(507,12544200349672429617172),(510,36572293687334791633207316),(521,12617996333166656798742),(524,9408812373322977894598),(546,132504641413286),(557,119688268305299409180672066),(558,102762974739760578751537172),(560,1040449725517078678),(561,129661795582611912733114394),(572,462803294603477711304008013758753784512516),(573,70116664155208779348330140918032159017786481833362393385635360471295690063876),(601,17047478486),(603,12148088979),(654,16711999689),(660,93393873249063318258499606),(662,16712081609),(665,16711753897),(671,1035941177416278159),(673,8117540287059636330629),(675,277331515939624790701357154348),(676,9335070436322008604836),(685,1135039063399170220),(690,314470321470415540720478142508),(691,8376927351593283010995480424947750),(692,13503521126143398363182),(704,1080995317645164718),(705,1144046262788087982),(706,1144045712428294318),(722,3383639),(730,129359564235807841105625138),(748,7748766872050519959116362566647870),(760,16711876809),(775,52782397054999),(784,129757943226532),(810,1751936540138848260),(811,841834289141892124979079913492),(812,1769950938648330244),(813,1787965337157812228),(814,38386973832974677473402909),(815,1751958533056086060),(816,1823994134176776196),(817,1842008532686258180),(818,7748447747163028619411),(819,2089320948503085798942478038278166),(820,3514653),(821,3547445),(827,3547409),(828,1769972931565568044),(829,19949194611137382822494212),(830,3252501),(833,76775681939149551442460846),(837,3416349),(838,2352987313126665153439487945244684),(839,1143996227424780340),(840,3547421),(841,3383583),(842,3514655),(843,3547423),(848,3350821),(853,3481897),(854,3547433),(855,124826092160020613624643610),(856,14352044320389790793794),(859,1819512527466643500),(861,124826092304153396034289690),(862,103366375415956),(864,3416373),(865,140204712886453),(868,140204712902846),(869,990910679572709509),(871,93998336402091954316001318),(873,3547447),(876,138554573168781),(879,9298064316948259307644),(884,1139543211641372845),(885,120960709206217),(887,262470492037476336092465086468),(895,2039913),(896,3449161),(897,3481929),(898,3514697),(899,900800198816596040),(901,14610298737421724516418),(902,14295834771),(905,12617900199),(906,3514709),(908,13023824702788266934294),(911,3481959),(914,981901280825409620),(919,1134987379439861884),(925,3514721),(926,1143994578694602878),(928,1080944183911415920),(929,963850593599782998),(930,819735405523927094),(931,1035908187637710950),(932,80273342496864),(933,3383655),(935,389300641935232441916208542080267184160785),(938,8892375605650314944687),(941,3434472669205577010997255577311419464090288134),(944,100617259638807),(946,1117012568181407864),(947,108314177495172),(948,1116993323036344440),(951,3449209),(952,2892105),(956,8560329705973257527465),(957,103669742742809814099181590),(958,93696437038111870624899103),(959,113945538413550667857018900),(960,99517144924307),(961,3416445),(964,3383679),(965,9408924974859943280809),(971,140204713058524),(983,13872496536164938457144),(997,1139529467276435661),(1001,140200014823574),(1004,139652338819167),(1012,1085485721992159433),(1013,139104395944149),(1014,140204712763580),(1015,70125667436412475209220228),(1016,36573474445607390108893204),(1017,1022571721747150195846537592854),(1018,933433389199311043900706537479),(1019,56830784621826346681037256820187799574),(1020,1148550411634450633),(1021,140203236188335),(1022,1139511323186798761),(1023,123314344747336099095494722),(1025,1035937876733272169),(1028,1040432131183288470),(1031,131403921899695),(1035,972895731307823254),(1042,100617462030469),(1054,12618117933655130808342),(1065,22972247214609227875139588),(1066,2352974934330993490893130210467860),(1067,140204712640623),(1068,9408924972108412747945),(1069,100617462030484),(1070,990909030103941189),(1072,140200484135007),(1073,1139540462325563580),(1074,262468981064678267941168398340),(1075,1022566885453503851782761398294),(1076,8523395679932774531204),(1077,1144050653183541345),(1079,1116972980930379896),(1083,1130522268155822230),(1093,136903760986196),(1096,103366643851433),(1103,981902380337037398),(1121,93094261502034655320621076),(1134,103366958043230825345597513),(1135,103366958043227526810714191),(1136,8855473083358559150134),(1137,117661972242521),(1138,104465887043734),(1139,103367511432038939215175702),(1140,139652943691981),(1141,59489240650537402473281076778280206358),(1142,3383607),(1143,1071984270166614182),(1144,140203706269907),(1145,139105000104156),(1146,136354877857879),(1147,12617996333166656643094),(1148,9335115471769868869780),(1149,93696104730989123407880214),(1150,93694961032856553415680031),(1151,140204713017564),(1152,287233222348656069942127542292),(1153,1067452076055724084),(1154,1067469668241768532),(1155,119305065365576),(1156,119305065463880),(1157,140204712886460),(1158,990910679573217461),(1159,113945095817806883876028424),(1160,12654903335411828588624),(1161,36573474423088291454156820),(1162,119303454752840),(1163,119303454769224),(1164,8191327264457542975623),(1165,19608344260406572436277187413438677014),(1167,3088693),(1168,3416405),(1169,12581116359116990382160),(1170,15200554017583746711632),(1171,1139543212446990532),(1172,1062973770363863209),(1173,11363739315200122454036),(1174,140204713017532),(1175,8191327264457543041159),(1176,977381180335259702),(1177,887308094182588581),(1178,977380083239551028),(1179,1116974629257904180),(1180,139104395952316),(1181,139104060145843),(1184,77078356178966320754000048),(1185,824256599686299783),(1186,117110606307475),(1187,132503903371433),(1188,968384434159108228),(1189,9408924974860010389679),(1190,9408979020804317905071),(1191,139104999932085),(1192,120960709206197),(1195,855784545856962695),(1197,139654620700759),(1199,8560262140434176327816),(1201,886400735498763035597200875593),(1202,103065206019002957306298388),(1203,119305065381960),(1204,855784546259771542),(1206,1085495064887853192),(1207,3088725),(1208,972895729294057607),(1209,118211795779765),(1210,8892375573760652378248),(1211,9335137996364538290345),(1212,8892402610751847866504),(1213,103367622126017478889357334),(1214,1085478022457639048),(1215,1044959372659728548),(1216,93091568128783305247465492),(1217,106691540900119108827791368),(1218,140204713033950),(1219,20106967047813607907177496640575815688),(1220,122610379309262),(1221,76171182140357687318487176),(1222,93091568025198314727579684),(1223,1080973869852729385),(1225,886400735498763035596462563379),(1226,103367843486943064869191750),(1227,1139538264241840324),(1228,99517748903997),(1229,93696104730989123407880230),(1230,3514711),(1231,124523196739434889154707524),(1233,102762273731957281459183645),(1234,102762974748767778006278212),(1235,841837009926003066741935742996),(1236,140204578291884),(1237,103669742715787666243502102),(1238,7646755650474334818982092440109076),(1239,1085498367650693201),(1241,103366375415972),(1243,812122821504678280811744927752),(1244,139654890127481),(1246,99517749108884),(1247,109958746873937),(1248,1139538264241578148),(1249,6896643224502348265376767699206164),(1250,1785067471473744751977227037753366),(1251,140204713033918),(1252,14295670953),(1253,140204511314015),(1254,16712007893),(1256,841875393615923736397451247669),(1257,999917878962200759),(1258,972895731307806868),(1259,2576083923407838528698169916964895),(1260,1085498367650930864),(1261,77078171589914098054824056),(1262,1044935730206638215),(1263,841837009925958029095454613524),(1264,102763306749625409193877524),(1265,2150128559605231334346751075393563),(1266,972895730301067411),(1267,2393611563733162676467502080507924),(1268,103915996954748),(1269,109413689344135),(1270,69521204589670400959856808),(1271,8486452634044358377606),(1272,136905372786904),(1274,59489889687644719326815724926044258311),(1275,3088727),(1276,13909268418326325411862),(1277,140200014921894),(1278,1144052852273913953),(1279,139105000104124),(1280,8855401035659521876039),(1281,841874185612567443835707891794),(1282,1044962122310688903),(1283,1135043454063018097),(1284,972894631594852533),(1285,9408911461310067622054),(1286,124807187701924),(1287,99139185693987379016704008),(1288,124806717800596),(1289,77078356169944824760729720),(1290,1148555356685082799),(1291,3166850113202627131669033295454382120826470417),(1292,812120101089506725772176728081),(1293,1040432131183132807),(1294,1144032512986611838),(1295,1080963973643952151),(1296,886400735498763035596462563366),(1297,631424986791456282596437459078),(1298,99517748904069),(1299,140204511314031),(1300,103366958029716727928627222),(1301,100617462079638),(1302,15237542093418975084594),(1304,117659959222405),(1306,140200014946454),(1308,972894631594893460),(1309,1144046255204147297),(1310,102763306898245296610058260),(1311,1144013269788205108),(1313,102763306749625409194074141),(1314,1148548759615365286),(1315,130857454854342),(1316,103669226351082535891025928),(1317,7969952822021810364549),(1318,846786653983331405525146026057),(1319,1116992775226073129),(1320,1116992766971650089),(1321,1148550411030347948),(1322,1135007169977704471),(1323,138004548583588),(1325,1035927976699158551),(1326,139102986404027),(1327,116560313360519),(1328,9408812373322977894601),(1329,77078356169943726322843768),(1330,767558489734897463723628347399),(1331,1144034165945630846),(1332,990910679573217301),(1333,108203214796074095909396553),(1334,1148557009375166637),(1336,999917329072070806),(1337,1148550411030290613),(1338,108203214755541697383784486),(1340,767558489734897463724165423142),(1341,108203214755541699262603271),(1342,139100503318676),(1344,9408924972660920287408),(1346,139100503318692),(1347,1148550411634589886),(1348,9408924972110828986569),(1349,108312969494662),(1350,52782262820885),(1351,1040449725718405270),(1352,17613609726801645310645872814238875652),(1354,9298140916629932490900),(1357,103366375375023),(1358,77077913371529712034717864),(1359,7969961829224622252167),(1361,15827729787694709129230),(1363,9408924972109419585712),(1364,103366958002694580072947734),(1366,12987449133546267705432),(1367,9150670547930928717944),(1368,139104395690171),(1369,1139548160852983981),(1370,999919528229519510),(1371,2941239),(1372,15643275875352775950416),(1374,732897077100375133605813624840),(1375,138000857333908),(1376,15348127970173423124560),(1377,108202698242201285109932073),(1378,1080983771162443888),(1379,8560262142083443769477),(1380,9408965509455546138830),(1381,9408979020254428250318),(1383,1148555360107741359),(1384,1148557009375371469),(1385,767558491468895913001336619015),(1386,14462814868921438027822),(1387,1080990362527146057),(1388,100617260753065),(1390,9408924972110828871878),(1391,93696104843579114092019731),(1392,2040023),(1393,9408979020254427988142),(1394,3088737),(1395,104465885880343),(1396,124829818654540477128917062),(1398,1085495067505434800),(1399,130870499888153826834022420),(1400,1080956278069272616),(1401,75264229359064907378335784),(1402,972878136772558983),(1403,999917878962176183),(1406,1085498367919128657),(1407,103366958029716727928528918),(1408,131404995559591),(1410,1032492771227495677492816420904),(1411,950370032092782724),(1412,1035950523265114246),(1413,569517707998579934010404946054),(1415,140204713058492),(1416,140204713058485),(1417,1148557009375518910),(1418,1116985074954018856),(1419,103367622112502831582208031),(1420,36573843389496063554945046),(1421,1044942877837525140),(1422,1080973868241920017),(1423,8486358058452854882472),(1424,1134999472658194472),(1425,990912328840544404),(1426,104465886789671),(1427,1085495068713197741),(1428,2040049),(1429,8855193826645483528232),(1430,19608465930102068645621777045735596052),(1431,19608465930102068645621777045601361942),(1432,2040039),(1433,812120101642945084477869203464),(1434,1121515615501860904),(1435,118210252169394),(1436,756652569845366807),(1437,2576153250166027710283027342082068),(1439,1148539963522293935),(1440,1035925232349929606),(1441,124523196739434889154707464),(1442,7969961830873688367239),(1443,3088695),(1444,990910679573217413),(1445,887312492832915590),(1446,2040009),(1447,103065206037019005284663316),(1448,2454411748102172688156673689665565),(1449,1148550411030347951),(1450,9408884439714182586569),(1451,103366241099924),(1452,1148555360108077278),(1453,762606126184779812882075762717),(1454,14631280795),(1455,118760477474949),(1456,8560307171481238175876),(1457,139105000063149),(1458,17114833069),(1459,61662448698732287848677509),(1460,972895731106570390),(1461,20273120547284908781218140492195577876),(1462,76775017775289307506557078),(1464,2040021),(1465,972894631594926228),(1466,9408879927867479834831),(1467,12148162693),(1468,999917878962176135),(1469,2393557084698699248605933741490198),(1470,972895731106242695),(1471,1044931881915957383),(1472,1139528917520589001),(1473,1085495064887869575),(1474,930967483902603376592316440617),(1475,1148550411030487230),(1476,70126220906298579530875015),(1477,1130525566757953671),(1478,93091568025198314727579668),(1479,1085497268139327657),(1480,120960574890165),(1481,117112149426308),(1482,118209647952019),(1483,1135039055815188577),(1484,139650191532151),(1485,1135043453593198689),(1486,127558852575396),(1487,139104999809221),(1488,19275591001400993670946697155134767124),(1489,140201759989950),(1490,138554572218465),(1491,7969930299079227113605),(1492,999919528296767623),(1493,16712081577),(1494,9408924972659309617328),(1495,1144052852139696225),(1496,8892393620597305114799),(1497,65289927291497307614773383),(1498,77077913403062605470744752),(1499,139654889152609),(1500,140204511731887),(1501,999919528296767638),(1502,2039897),(1503,100616455241875),(1504,8560239617486827618436),(1505,8560329682331811217544),(1506,1144052860461187169),(1507,2039957),(1508,139102516601013),(1509,116010624778388),(1510,140202296664245),(1511,136353804632183),(1512,972895731106496695),(1513,968374537145360519),(1514,999917878961578119),(1515,2039977),(1517,1139538264241643693),(1518,1067469673342738564),(1519,139646366326880),(1520,113945095673670252974342152),(1521,999917328870719511),(1522,12550840489),(1523,119309763797158),(1524,113643491678315717419524149),(1525,7626485628130126933109549048455221),(1526,104466155495590),(1527,119309293969577),(1528,113945538413550667857018916),(1529,131949784932448),(1530,9408915934118469902432),(1531,131949919150176),(1532,138546988916832),(1533,1117024657372807265),(1534,119311306784854),(1535,1044935730676441223),(1536,139652943814862),(1537,262463237744553761983627837444),(1538,130857387352233),(1539,1135017065582436433),(1540,9150634492189901332561),(1542,119860593524832),(1543,262470492037476332790507159556),(1544,7646760607675248525644175455338518),(1545,999917878961954963),(1546,1139543212446843056),(1547,1044931881915957381),(1548,139104060407987),(1549,8781690621112601616550),(1551,118211661512887),(1552,549710667369995835210221011076),(1554,8560329705974398263431),(1556,15906472077),(1557,17614096571487847391846150224063021060),(1558,120960574890117),(1560,963883583378350217),(1562,118209782366374),(1563,767558491468922935149192454185),(1564,981897982155628657),(1565,118210252169382),(1566,8707908162161353261224),(1567,972895731307405448),(1569,2089320948503085798942478038278175),(1570,1035941177416278183),(1571,963883583378350231),(1572,812120101089506725772310945809),(1573,972894627567829125),(1579,9335043396577671454816),(1580,9408924972109151125670),(1581,27038940069582819646691275389140667763030266888198),(1585,990861195576344628),(1586,1022574140041488761575499587634),(1588,140200014921878),(1590,9297974247153996890166),(1592,100617260728470),(1593,140203907670214),(1598,28318010464897041616727438137292993056726893772804),(1600,1076464776828543126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c29c8c5b012d 0x55456f89f5003e 0xb7421985d5000a 0x16943bb86ad0da6) (w 0x9dc3d7876b0e96 0x160bd860d007a 0x7e56f801d0171 0xf7c00284b907e9)) (q (w 0x1db449084330b8e 0x183401e82770f5e 0x10c0bd80450402 0x248421985c707be) (w 0xf413b87af0eda 0x5ec02282010c1a 0x961118c64800b 0x1401fc64d0fc9))) (q (q (w 0x19a021c045093a 0x26f4638806781be 0x27e416822716ee 0x6bc12740b9908a) (w 0x10c05480b8820f 0x1f6a05cc17b000e 0x6d445741098086 0x266208ac8b51152)) (q (w 0x20c451686150436 0x1e0c3b585370a7a 0x53408a411d8eda 0x1b4c16e820915be) (w 0x128c25384a90eee 0xfcc022815f023a 0x35c20b85c70152 0x1dac2d284330212)))) (q (q (q (w 0x175405c82770f5e 0x5ec003804307be 0x424325815e82fb 0x5f60be80450086) (w 0x7c0a6864b0229 0x57c244845b0cfa 0x175408484a9094e 0x1b4c02182dd000e)) (q (w 0x5f41fa87770d5a 0x9dc3d7876d1242 0x10cc2e383df0172 0x1f0200fc17b008a) (w 0x7c46481098912 0x1db4490817d07ea 0xf7c05c82770f5e 0x7e00284330b8e))) (q (q (w 0x2e609681fd0305 0x28d208ac49d007d 0x2ddc31f88b500ce 0x9dc4168845044e) (w 0x57e021817b000e 0x22d44228a73115d 0x1254003864b105a 0x5f6021817b008a)) (q (w 0x11ec0ed41e18c7e 0x105c1c1838b0236 0x35c05782591552 0x19dc348804507be) (w 0x7433d87750e0a 0x5ec00382dd0d5a 0x1dac2d2874b13ea 0x1b4c0aa8adf0866))))) (q (q (q (q (w 0x1f6c2ea87af0eee 0x7433d848907ea 0x7840aa8adf13ea 0x10cc2ea85c707be) (w 0x7c0bd82dd000e 0x1ddc35686d30086 0x1d2c2d2876d1242 0x7e0af87af0ed6)) (q (w 0x1ebc00f81090239 0x17542e383df02be 0x22cc054817b000e 0x1ef2002c0050086) (w 0x1db44908a3d0c9a 0x140be82770f5e 0x660088018803f 0xf413b80470001))) (q (q (w 0x10cc2e383df003e 0x140bd8007008a 0xf2021c63f003f 0x7c24d80430002) (w 0x5ec0038045000a 0x1624487bc8003 0x5c397400788fe 0x87413a87f4803f)) (q (w 0x10e0008810807b 0x2c6a022c64b1165 0xa12023c13f0a4a 0x62057cb57054e) (w 0x134200cc017002a 0x426292813b0a9e 0x440e864d0085 0x16ec0c486388237)))) (q (q (q (w 0x4fc5ab824b054e 0x20b208ec0a9092a 0x47408a815f951a 0x153c26b411d8236) (w 0x23f20bec5250276 0x7863bb81db8da6 0x78e46d864d1169 0x3dc0cd411d823a)) (q (w 0x85c29280af027e 0x2be4168045115e 0x1ec03c85470c29 0x129c25187a10bea) (w 0x1f6c0ec829d022e 0x22cc16e84950f7a 0x1c543c387170d22 0x125408a80af17d6))) (q (q (w 0x10cc1fc89210eda 0x1142e385d507be 0x46c08e81e3022a 0x4561658a52815f) (w 0x46e24e80010f99 0x9240cf82290629 0x251a08ec2a9049e 0xaa43f0819f8582)) (q (w 0x78e5f587d083b3 0x21120cfc2a9033d 0x19440ec420197d6 0x24843b681e28413) (w 0x8243e787ad1346 0x171c1ef849d0236 0x180c0dc84330baa 0xb6a08dc495015e)))))) (q (q (q (q (q (w 0x2f945b283150312 0x1db410041e38552 0x20b40af83f91242 0x6e408d804303c6) (w 0x17542e383df0c06 0x2be05784950866 0x46e45a840d0fb1 0x14545ce40af815e)) (q (w 0x4400a801e8403 0x8262ae863a803f 0x318a111c4b9015d 0x2bc23a87bd0912) (w 0x4fc100424d8446 0x4f403382208403 0x38c4ab4067826e 0x1e00380ae84ab))) (q (q (w 0xa0610682130339 0x22cc24a81c51089 0x1c2a003c0070446 0x2843ed865b094e) (w 0x8f41fd80270222 0x1ef405a84871256 0x1db43ba866b1242 0x9d401e821d0eee)) (q (w 0xb74111800717d2 0x115c21985c707be 0x1e08d824d015e 0xf651a819f1095) (w 0x2860b482970b01 0x201c58c80cb1469 0x2be0008243100a 0x4463f281d90f9d)))) (q (q (q (w 0x46e41b885b109d 0xb2c10b812505b5 0x4744108833033f 0x2a408dc6510236) (w 0x193405787f10447 0x193411180ae849b 0xb9663688368447 0x208406480a518d1)) (q (w 0x194408d82e5007a 0x9ec36a86590036 0xfe4490876d0f5e 0x44406a80cf0446) (w 0x193412680cb0ca2 0x10cc2e383df07e2 0x74c057800105ba 0x1f1c0cf87c28037))) (q (q (w 0xf6328864d0f6a 0xcec1de83bf0c69 0x90c05a803c814b 0x3260008b190fe2) (w 0x90c3d78b050ed9 0x446000843307be 0xb6c0cd81c306e5 0x85c29882cb00e6)) (q (w 0x19345d2884f180e 0x66c266859c8237 0x20fc039853106b6 0x212c3cd821707a2) (w 0x7cc050419f8792 0x7144e3826f0786 0x12fc08d819f0596 0x1cd4208830d0ca2))))) (q (q (q (q (w 0x268c38889210b4a 0x10cc2ea83df007a 0x271c1e184b08143 0x75c1b9411b8d92) (w 0x32c0508110833f 0xf43d840a18192 0x6c05084810002 0x90c59c8b188037)) (q (w 0xf6003801b0002 0x193441b80471749 0x13b419d40a185de 0x25f41ad859b00b6) (w 0x209c0398531175a 0x12fc3cc83c907a2 0x28408e8833042e 0x248439983f505de))) (q (q (w 0x9d438d85a50152 0x103458c88e70fe2 0x10cc2ea85c707be 0x193452a40a18ca2) (w 0x2fa44b789a28193 0x3240ec87ad0f9e 0xf7c32880a101ae 0x28612884330b8e)) (q (w 0x3263e386c30f65 0x9d458c80d70f59 0x11d423f84810192 0xf4003801b0142) (w 0x5840338106807b 0x28d4077822713f6 0x2bc4168067908a 0x192c02388ae8143)))) (q (q (q (w 0xfd408e82ef1166 0x1fc438d80a91242 0x17542e383df11ce 0x22ca057c60f0866) (w 0x2bc23a86c3000a 0x1c01e80a10086 0x213a002c03d105a 0x5045b340438132)) (q (w 0xdc41fd82ef16ca 0x22cc08d815f01de 0x37c3a4806f02a2 0x211449082cb04aa) (w 0x2c6447382750e36 0x171c1ef840d0196 0x204411884330baa 0x77416d40998002))) (q (q (w 0x5440d382111166 0x211449082cb033e 0x2c6447382750e36 0x204421985d507be) (w 0x21f2050c0990002 0x169429884110626 0x290c3258711115e 0x204421985d507be)) (q (w 0xaac16d40af8002 0x66c3de80af1166 0x1d24454806f0272 0x9bc108822f02d2) (w 0xb2c0cf825518d2 0x26604c80011022 0x28404c860f1089 0x16002803d000e))))))) (q (q (q (q (q (q (w 0x67201ec22f1011 0xb6c54d8099858a 0x1ff415482170143 0x193432888db11aa) (w 0x2cc1e68c0e815f 0x22c043810301fe 0x48c08f87f1097e 0x1eac3f382b10902)) (q (w 0xaa410b82db0f92 0x236c46a86970e66 0x193432887210b4a 0x1c21985d511ce) (w 0x14000881f10ea 0x207c05788508167 0x1f9a057c8390002 0x22d405980af01ae))) (q (q (w 0x3052057c0051072 0xf241e888890a62 0x1cd446a84bf042e 0x12044d189210ca2) (w 0x10cc1ef87c90f56 0x440f864d11b6 0x2bc0028007116a 0x20242df8778800b)) (q (w 0x2042057c51f000f 0x1400080b38c8e 0x41e31f80048193 0x2f9429583150335) (w 0x126c03e4111827e 0xaa45ab4151800a 0x74e323863f1166 0x95404cc2c90131)))) (q (q (q (w 0x11d449c41d98ffa 0x19143f888af0423 0xaa40ec884501ae 0x191c3ed87491166) (w 0x2a405d80c1020e 0x544064800503a6 0x58c03481908193 0x88e323882c83a7)) (q (w 0x165a126c5250331 0x324111427b8a4a 0xbcc61540c9800a 0x2442c18c048447) (w 0x1e28d800685cb 0x25f40b081dd18ad 0x22a4189887d00e6 0x169441e80cb000e))) (q (q (w 0xfec4898711061a 0x191c45788b302be 0x10cc2e383df0c8a 0x5440648231000a) (w 0x211218fc475020e 0x1418f834d8c8e 0x14942a580b6863f 0x22cc457835b91e6)) (q (w 0x41c00286450c8e 0xc7e18f82ef08ea 0x25e41b3c3d70125 0xb6c162819d12ee) (w 0x14c40cc816103ba 0x22a4189887d00e6 0x1694208830d000e 0xfe43f887110196))))) (q (q (q (q (w 0x22bc459821702be 0x171c1ef86450c8e 0x1431284330baa 0x41c0a880c90462) (w 0x2cc002834d063e 0x1f6a059c0050002 0x191c3bb86d30efa 0x10cc2e38be9000a)) (q (w 0x22aa002c0b30192 0x32600280b38c8e 0x5340b484e3116d 0x22aa083c53b0a72) (w 0x23220a8c0050c9a 0x440a815103c6 0x1406488cd1062 0x2fa4516876a8193))) (q (q (w 0x290c3e04151843a 0x27ec083874d1242 0x54442481c51192 0x23340dc85bb0b8e) (w 0x440a8495011e 0x10cc06481511092 0x141ef85c70baa 0x6c45580048003)) (q (w 0x54400080b3119a 0x171c2ea84330192 0xe2000c00507be 0x1f8a002c4d70db2) (w 0x7dc2c1401b893a 0x2bc4048c1b04de 0xbf41ac408f82d2 0x2ce3b48220815f)))) (q (q (q (w 0x31c2064c76918e1 0x6ba083c227137a 0x4f4059415195b2 0x250c4374221826e) (w 0xb1606080bb0ed2 0x6620a8c22702a1 0x89c162431f9862 0xd3609d89c0858b)) (q (w 0x239a1b5c57309e1 0x16621b9c0d7093a 0x1a4437437d8af2 0x152c29284d0870b) (w 0x28344e0819c8713 0x66c0f481e71122 0x1cc29581e7832e 0x14bc425438d827e))) (q (q (w 0x1bc034872e874f 0xeae5ee84d08753 0x2f720f3c13f03cd 0xeb626984d1006a) (w 0x22ba1d8c0011161 0x19c45a43b39756 0xa22033c3b30c82 0xec403385ef01f2)) (q (w 0x8840a8824e80cf 0x88632188d9058a 0x29f40ec80bb10dd 0x213411088d7104a) (w 0x3e442d41d98002 0x17b2110c1d90bde 0xb163278289874e 0x472144c6490511)))))) (q (q (q (q (q (w 0xa2442885ef01f2 0x76411082c5109e 0x1a4176406780ce 0x14940f3838900de) (w 0x2d7a08ec13f096e 0xbec26b41d99462 0xbbc02341e78a9a 0x2a4490804787ea)) (q (w 0x127447389e70e36 0x178c1ef87e301ae 0x11fc32788d1085e 0x2342110c0010b96) (w 0xa26324811d823a 0x2362162c4650921 0xeb20f1c28903c6 0x1494144cb57141a))) (q (q (w 0xe9e15483f1027e 0xec411081e311ad 0x22ba033c0670002 0x19a0f1c8b30c82) (w 0x10c443e406797ae 0xece321882c8443 0x1b4c38f899304b9 0x178c55487210e3a)) (q (w 0x1b244c282b10aba 0x103e324882c87e7 0x40338bd71069 0xefc140831e80cf) (w 0x2024003822d11de 0xed419d400782d2 0xba222bc35d06c2 0x1bc4c5445993d6)))) (q (q (q (w 0x173c5d0445b8732 0x268c1e8892288bf 0x127423dc7c50f4e 0xf7c458847f0fc6) (w 0x32c4f344858002 0x1f140cf80b5090f 0x8cc16d88f50386 0x8ce10b85cf0596)) (q (w 0x279c245c0b50f89 0x8cc4268bcf01ae 0x190c46c87e3093a 0x14c40cd88b108fe) (w 0x85c242888500e6 0x8ce00085cf081a 0x2344242c64f1161 0x19c46b8233092f))) (q (q (w 0xf642ce42338002 0x128e21788b08933 0x1c1a119c0010466 0x8ca252c0df01c6) (w 0x2eac469423397ae 0xc6c18c8c0e894f 0x11e401383fa8957 0x173c3608921047e)) (q (w 0x11e623b8286804f 0x271225cc77b11cd 0x2132261c15b0636 0x234226ec7e301ae) (w 0x268c3e244df8c92 0x256c473871b1242 0x35c3f144e187be 0x234410b8c1489db))))) (q (q (q (q (w 0x12fc1e48c0907aa 0x1e9c490849d0e6a 0x1f144d184810fc6 0x127459644f387be) (w 0x19c27983b08a5f 0x186a119c0010466 0x2de2ab82fb016e 0x2820d2c1b70349)) (q (w 0xdfa050c2170aa6 0x2dac17983b18cc6 0x17ba29bc5cf08be 0x2d43e4453d9212) (w 0x114457985f28a83 0x11f41fc45459016 0x117c3638c5b0e2a 0x8742e783df047a))) (q (q (w 0x4c463e447d84e6 0xb6c0fe81830ac7 0xac415a847d0526 0x1aa438d8c37132a) (w 0x34406c80270d9a 0x55410e85db07be 0x26ac20a456b84e6 0x35c138856a8adb)) (q (w 0x15140aa82730ada 0x176c16e83df0936 0x15ae4088545843a 0xfec00183870ddd) (w 0x1284490802707f2 0x27142b686cd0632 0xf7c30784c304be 0x8742ed85cf05ba)))) (q (q (q (w 0x15ac0af827302aa 0xe1188bd70a8a 0x9cc04b8627186d 0x1c74369871f0f62) (w 0xf7c32e89950e42 0x1f6a013c3130bb6 0x9c408815513ae 0x2f5c1ef80030626)) (q (w 0x2cc44544003843a 0x17b428b8af0804f 0xa1c4ca415f9026 0x14dc35f85fb0b4a) (w 0x173c1ef823d08be 0x11e41fd43878bb6 0x169438a899507f2 0x117e1ef86bf0d8e))) (q (q (w 0x1c4436980250ac5 0x1042012c2730e2e 0x17f414385b5133a 0xfe41fd829f08ee) (w 0xdfc36d80251346 0x6dc09886630caa 0x3641c3845f047e 0x126c2ed85cf01a2)) (q (w 0x6de1ef821d04e6 0x19ac11e81a5047d 0x120415a82bb0e42 0x6dc4f384b911ce) (w 0x126c10e85db0b9e 0x2cc43df41a584e6 0x9c606b8270836f 0x12e4143c2bd0f59)))))))) (q (q (q (q (q (q (q (w 0x9cc0d280b504e2 0x1834013849b02be 0x8742ed82dd17ae 0x179429e415f8006) (w 0x204c28e880a834b 0x4c41d8802484e3 0x1c5c335823d047e 0x1eb2012c273043a)) (q (w 0x962e780251346 0x8fe3db851d0f7d 0x3442ed83df0049 0xa1a012c0d901ae) (w 0x944f384b90902 0x126c10e85db0b9e 0x1924441402584e6 0x9405a823e850f))) (q (q (w 0xc0af81a504e2 0x22e2001c2dd17ae 0x17b432485210a22 0x9428888a8804b) (w 0x11443db40258bda 0x14843e1415f8bde 0x149c41f423f8bda 0x1144290828684e3)) (q (w 0x8fa143c5ed0bde 0xa1c18986490cba 0xac45f3423f804a 0x1e3427385d9029a) (w 0x104438e899d0e3e 0x157c03e85db07be 0x17bc2f68521115e 0x8fc0d28313108a)))) (q (q (q (w 0x622001c003004a 0x8fe31c802596ca 0x26da143c59104f9 0x1b2214fc0650e06) (w 0x2d94248818908ca 0x26da15dc7ed1216 0x1c0c3d8837f80ca 0x1254208871d0f26)) (q (w 0x62459486c90f86 0xc4c15d82ab0f7a 0xfc42a081b70bbe 0x2f5c05a815f07be) (w 0x17b4288887e8577 0x2b221c3c5ef08a2 0xddc23286350b16 0x24b43f6890b0922))) (q (q (w 0x9bc13843b18c06 0x3d418d80cf08fa 0x125420889e70faa 0x62431b86c903e6) (w 0xec414982ab03ba 0x16941c384d90bbe 0x180c38b87110d5a 0x202c44489a30902)) (q (w 0x17bc2f684511212 0x173c2f283df07e2 0x1f6446e415f82be 0x1f244d187110b4a) (w 0x144445f83df081a 0x9c62f6815f116a 0xfc418dc5110761 0x1b2424a84be870f))))) (q (q (q (q (w 0x144445c8189079e 0x268c24089210e6a 0xaac2f68521004e 0x17b41ef81b7070e) (w 0x6de1d885ec804f 0x237438e829f0f25 0x2ca436487c3092a 0xaac18987bd0312)) (q (w 0x268c04b8844853f 0x1c7413789210e3e 0x125420880f50e36 0x18dc364855d03e6) (w 0x180c1ef81dd0312 0xf7c14f82ab0bbe 0x13640db83130bde 0x2ba4388429f87e2))) (q (q (w 0x1ec40c489a30d92 0x6dc155829f1022 0x9c26c85df0626 0x57c1ef83f104e2) (w 0xc16e8bd70576 0x18dc1e186c88007 0x132430e415f8c06 0x6de12782490b76)) (q (w 0x20ca138c40f1065 0x6dc138429f8c92 0x20e2138c5ed1652 0x6de2f68271036e) (w 0x20e44168b29053d 0xc5e381b70552 0x24d4154831a836f 0x9c62f685ef0bca)))) (q (q (q (w 0xa7e1f8831b0bd9 0x20bc1e7891111b9 0x18dc14b857d1066 0x7740c480db0902) (w 0xaac154882d0f66 0x6dc3018271053e 0xe00183df07e2 0x173c05a89651345)) (q (w 0x6de16f822281b7 0x88e25482bd0971 0x9c61348713163d 0x8e215dc30f0eb5) (w 0xaa414f42398cd6 0x1924460429f9062 0x258a18dc0031652 0x1d2c01383878bbe))) (q (q (w 0x22043e089a30e22 0x14e41ef85ef08a2 0x1602013c0030a76 0x9c14f43b183e6) (w 0x22ac001831b119a 0x154c0c440038006 0xe37f8002804f 0x24b214fc1c30295)) (q (w 0x166a18dcb13004e 0x2abc152840f8ae2 0x2d8c30286070eca 0x133c26882fb1266) (w 0x117e28984c50a96 0x11943b2447789be 0x24b4485839d08f3 0x271c0af857d03ba)))))) (q (q (q (q (q (w 0x11f65b281890d92 0xe5a111c0d70445 0xdc499830b0556 0x152c28784cf09a2) (w 0x120424344a1898a 0x12e624087c4890f 0x130e00d847b88f6 0x2364119823108ed)) (q (w 0x445d888508fa 0xbec43144778006 0x152c26f4537899e 0x11dc41a82a90a6e) (w 0x13141f888850a26 0xc45d847d11b2 0x128426f44778002 0xcf423e88d90462))) (q (q (w 0x2444473453987e2 0x1f8c3d380d707a2 0x14ee3e284810936 0x2a145bb81450191) (w 0x20d429d884d044e 0x236411984770a72 0x445d847d12b6 0x87411140c98006)) (q (w 0x406488b08447 0x60426940c98006 0x13cc22f4181899e 0xc44282311176) (w 0xc458800309be 0x2c4c013859688ef 0x2b0226fc2c30ade 0xf5624e892107aa)))) (q (q (q (w 0x1f8c4d184810f4e 0x137c46883df0f8a 0x2364458800309f2 0xc45d80c908ee) (w 0xf7c24d847a88ef 0x236223dc0031162 0x11dc23d853988fa 0x14da23bc0031176)) (q (w 0xaa423dc4c50a96 0x22c229bc88507e2 0x14dc29ec8d10c92 0x22ec064853909f2) (w 0x14de0018477106a 0x5242a2c3970615 0x152c26884cf0abf 0x13e428588d1098a))) (q (q (w 0xe9c468456b867a 0x15ac40d88b10c92 0xe9e19e82a907e2 0x13145ab813f0759) (w 0xcf427c850b1036 0x137c1d388d8875b 0xaa429b83ad11a2 0xfc445d8477106a)) (q (w 0xe9e06484f90006 0x88a1d6c3c912ed 0xb6a111c5d504ea 0xb9617280990416) (w 0xbec19f83d70b39 0x13442678605054a 0x11de2a58596867f 0x9e4121453789f2))))) (q (q (q (q (w 0x11ee27c847a8ad7 0xfc411885838942 0x15cc29b45898192 0x14de15181dd054a) (w 0x202a2c4c0c90b12 0x88c422458b931e 0x191c5fb45918fb6 0x16261d385890b5b)) (q (w 0x66403980f3000d 0x191c2c845b582d2 0x164610b840d0b6a 0x2f0c07a81410fdd) (w 0x1f6c1118845011e 0x21f431284f900e6 0xe9c2c485910c8e 0x662047c0c909f2))) (q (q (w 0x16dc19f4589862a 0xcfe2a589ff1562 0x23c2c8c6471151 0x142446a408f874e) (w 0xb9c0c045d9903e 0x119400a80170022 0xe7401286c902be 0x13142ec890b125a)) (q (w 0x11da2c1c4f90b06 0x177615281dd0ae6 0x940ee857d138d 0x160c29b85d90be7) (w 0x137c19f88888a6f 0x1b24232811a89bf 0x17de012890b0b07 0x22d22fcc40d1476)))) (q (q (q (w 0x137c20685f90bee 0x15f427845f989f2 0x1cc26288890bf7 0x77418a83690332) (w 0x14dc2fc82ab0546 0x17e611884f907e2 0xa8c0ee82a51295 0x142445c854b13fe)) (q (w 0x67a2fec60309f2 0x296c25f88b9075a 0x1fc439a86510196 0x12044d1849d1242) (w 0x1efc3ee80b51152 0x17e445f85fd1026 0x32427c83df011e 0x11ec43e408f874e))) (q (q (w 0xe9c06483f10c8e 0x20cc2848804875b 0xe9c1d685ac88f7 0xaa42ee847a875b) (w 0x32427c83ad0546 0x64a23dc08f074e 0x4fc1a6831506d2 0x16222d6c4c517ca)) (q (w 0xaa41b4882700e6 0xeb42eec2ab0546 0x23c06484f908f6 0x137a1d6c3a70b22) (w 0x160c361447b89f2 0x14dc23d85d9004a 0x22fc2fe881289bf 0x14dc15484de8b07))))))) (q (q (q (q (q (q (w 0x17dc41c44df8b06 0x14de27c840d0b5a 0x160e43f838d105d 0x137c2c185dd0a6d) (w 0x10341f8808f075a 0x23e1d380c909f2 0x134426782a90abd 0x2064262854b0942)) (q (w 0x133a1d6c4f91006 0xe242a581410a8a 0x12861f88389898a 0xb9442544df89f2) (w 0x13141a687e10446 0xb9631284f909be 0xb9425085ad1065 0x13e41c442e589f2))) (q (q (w 0xe242fb88d48713 0xb9620683f105ca 0x165c1c883b907b5 0x85c2a589390b3a) (w 0xeb427c82e515ae 0xfc419e850d0a0e 0xd941da831e85cb 0x85c0ee85730b36)) (q (w 0xc7e15182ab06d2 0xe2604c80df0341 0x9d410e80db115d 0x1d0409683891096) (w 0xc5460b819316fe 0xda418f87c31066 0xa8c15583df081a 0x9bc42340db8552)))) (q (q (q (w 0x22fc2c4822301e6 0x165c2bb81f303ee 0x85c0ee854b0fba 0xaa406d8ad7105e) (w 0x141c1d682e50546 0xfc4047833d0a1a 0x23e1d380c909f2 0x2212064c2cb052d)) (q (w 0x36e4428523067e 0x35c2b6849d1161 0x55410e82730fc6 0x14f2172c5df07be) (w 0x7b42c0431f81b6 0x8642328b3e874f 0x9410cc2db0922 0x24b4485839d16ca))) (q (q (w 0x8cc06d831f11b2 0xcfc46840db87e2 0x22c218fc4f909fe 0x13cc45843ad89c2) (w 0xc7c40d838d106a 0xc442808f01b6 0x202c19f881881b7 0x218c1c8859c863f)) (q (w 0xfc410b854b1272 0x137e00084f90943 0x137e26f8647115d 0x1fc423281b9143d) (w 0x12041ce80b50922 0x1f0c496890b1066 0x22bc301838d093a 0x128444188d50fc2))))) (q (q (q (q (w 0x13e41f8831f09be 0x428184fb0002 0x285a06dc08f01b6 0x12fc3d387e3079a) (w 0x248418c86910e6a 0x12044d1865d0e2e 0xb741ef88b10936 0xc660e888c5016a)) (q (w 0x7cc458848704dd 0x21340e2812b092a 0xc6446c818905ca 0x23c2ef82331036) (w 0x2d40ee82ab0526 0xaa441a85cf0f8a 0x2b02119c00301b6 0x268c2ce89210792))) (q (q (w 0x22c42a5849b0902 0xf7c27f88d1054a 0x35c1d642e589f2 0x16242548161109a) (w 0xb9440d80730fc6 0xb9627c88850c4a 0x13fc46882a51299 0x1204297431989f2)) (q (w 0x16240b088b1109a 0xc6440d80730fc6 0x8cc27c82e511b2 0x2214151808f0bbe) (w 0x173c3e280b503ba 0xc06d82a9106a 0x16240f985968467 0x77418cc54b05cb)))) (q (q (q (w 0x1f0c3db831500e6 0xc6218fc2a30f62 0x20441c6c87d00e6 0x427c82a50c8e) (w 0x58411188e0875b 0x206403985890fc2 0xa8c0ee83ad1106 0x36c26c800109f2)) (q (w 0x8cc00084fb0a06 0x253440f4223811e 0x45c03d8a16875b 0x1e7444087d5079b) (w 0x169446f831900e6 0x268c38b87110d22 0x427c83df0902 0xeb41c681d1016a))) (q (q (w 0x428184f9054a 0x127450f87f08633 0x16243f0848102c2 0x220c40c8073115e) (w 0xa8c14981dd0632 0x427d850309f2 0xb74111831f016a 0x13ec28184f901b6)) (q (w 0x88e04782330002 0x1cc0ee831505c9 0x209c40288331206 0xaa4151860d0446) (w 0x13ec28184f901b6 0x36e04782330002 0x88e1ef84c31161 0x2132119c00301b6)))))) (q (q (q (q (q (w 0x22c40a2853b0132 0xa942dd82db048e 0x177c29e8ab113fe 0x27fc1ce821885cb) (w 0x24b44858b65004a 0x5ec17288d90c06 0x13f408e421987e2 0x20d410c881b00ce)) (q (w 0xc06d808f0466 0xaa41118834823b 0xe00180db023a 0xc08ec5010001) (w 0xcfa001c08f01b6 0x1b3c12f408f8a46 0x21f206dc5a30b3e 0x222210cc8af011e))) (q (q (w 0x15cc0ee4223811e 0x2ac415242338b2e 0xa2609f828885cb 0x17ea18cc2751719) (w 0x265a18fc19d06d2 0xf5c207433f85f6 0x15bc2b88a66871b 0x145c28c8884875b)) (q (w 0xc8e2b88322881f 0x7a60f981e90b2d 0x75c2ba84790c71 0x187c2a9855105ea) (w 0x188223cc603125a 0x147444144878a1e 0x186c2db8c3c8943 0x137e2ef8a4c8987)))) (q (q (q (w 0x20a270c12f0475 0xe8461440318062 0xe862568ab48107 0x2dda279c44713a5) (w 0x148c0f34517844e 0x14762f18ade83cf 0x2462297c5c917d1 0x111c61f45378892)) (q (w 0xc662e483188a77 0x2192191c5190645 0xb7c42942e385c6 0x15162818abc85bf) (w 0x30da2afc5c91709 0x178404b456d8bc2 0x160e2e789ac812f 0x12aa2b3c5df0acd))) (q (q (w 0x178406d42e185c2 0x12ae2ef891a81b7 0x9fa19ac5730669 0x146c003427f82b2) (w 0x158e1398562800f 0xcd22b6c2730ad9 0x178413f433583e6 0x16460a6856684ff)) (q (w 0x303a2cfc1c70c39 0x166a031c3cb00c6 0x135a1e5c3d70af2 0x1b0446145a38616) (w 0x17665de80028b5b 0x177612c8ab7012d 0x24400383bf188d 0x148c4934007980a))))) (q (q (q (q (w 0x177e55b84e48123 0x142c1a280630691 0x1764251800280c7 0x88621782208947) (w 0x89c28b89bd0165 0x55428281f08167 0x204428188a883e3 0x204428488ae8bb3)) (q (w 0x207c28188be8bf3 0x263c595858a8bf7 0xd3c1c7830a8b17 0x128c21980028617) (w 0x10ce2df826a8007 0x131424381c31879 0x17fe03989748bfb 0x5400b801105d9))) (q (q (w 0x16fc116831e8c03 0xc7e0b481d704d2 0x21fa308c06905cd 0x57a309c88309f6) (w 0x17cc48546218596 0x1314289897e8c4f 0x123424787648c53 0x7ae0f5819c8c57)) (q (w 0x16e430282f90ec9 0x85c050859c85f3 0xbb417487788ca7 0x198e1cc84028cbb) (w 0x19b614a82990d6d 0xc1400a801705cd 0xdc4258466f8612 0x123c00c467186da)))) (q (q (q (w 0x37c01e4673891a 0x13dc1e3805c807b 0x30c3a443318662 0x1bc1c243c7817a) (w 0x36606c8a64870b 0x16d628d82170b69 0x198233ac0990341 0x2ae33680ab0162)) (q (w 0x23a250c9f10941 0x5ec22f466d8526 0x77430f445f8462 0xe340b2862b05f2) (w 0x117c40d821700e6 0x12844688885081e 0x10d421b842d0c92 0xbe421b853885f3))) (q (q (w 0x165217cc42d0bde 0x2abc29185750a96 0x23643cb848d0c56 0x101402b8b92871b) (w 0xf2c315445f81fa 0x15c22f81790797 0xf3222fc0fd1462 0x22c22f80a90cda)) (q (w 0x1a2c34a81230112 0x35c13186cd0da2 0x1034426821d057a 0x5343f188f5118a) (w 0x14c40cc87a70f8a 0x2aba22fc21700e6 0x284329861d0c0a 0x66422f816103ba))))))))) (q (q (q (q (q (q (q (q (w 0x206c298821700e6 0xaac261445f85ba 0x7741e5854b011e 0x148c04782a3054a) (w 0x27bc05e84048797 0x5b2250c76910de 0xafa0b6c1dd05aa 0x5b4311861f0aa6)) (q (w 0xafe61687690942 0x77430c82d906f9 0x16742a980988943 0x5dc137453985b6) (w 0xa44086801301be 0xa9416b8607045a 0x5ec1e5467b841e 0x12f4216838d08be))) (q (q (w 0x10d444282310976 0x5217cc2f9086e 0x100c437855707d2 0x57c3158c2d11fe) (w 0x236401282ff0e1a 0x221417c88d10c92 0x17bc21a8437085a 0x71c0c442f9885a)) (q (w 0x24b4531824f02be 0xe3632488d90552 0x234425dc2a9011d 0x20d44428937071a) (w 0xbe421a84370006 0x287c3fb42f996e2 0xfa420144bd9096 0x103408d467d891a)))) (q (q (q (w 0x9417f867d0cff 0x1a1e012815e8d0b 0x192446c4689958a 0x191c51d468b91a2) (w 0x46a345c68b0d37 0x1c0c1a282ef0cfa 0x67c426469d8e3a 0x1a7420980cb01ae)) (q (w 0x13f4189802516ca 0xf3c17c840d1176 0x12744688685110a 0x11f4345881b0fc6) (w 0x7cc571469f8d16 0x213417a826f0d47 0x1a7420980cb01ae 0xf3c20687e3093a))) (q (q (w 0x2d9445d831311a2 0x1a7c28582f9004a 0x1a2c342888511a2 0x25ea34ec68b08fa) (w 0x212c50f852f13ee 0x1d9a34fc7e1093a 0xfa433e89691692 0xb2c08d8ae3091a)) (q (w 0x2b5c45c83130d3e 0x1dbc29746a5881a 0x1aa62f985f68d4f 0x1a96441840d0d4a) (w 0x1d9c0b680bd0e81 0x19f448584051692 0x19fc34f848d07d2 0x1f8233fc313004a))))) (q (q (q (q (w 0x1884158884b11fa 0x12342478ac502be 0x1b4c33f88b90c4e 0x15ac2c5855f0eee) (w 0x194444186a51032 0xbe4342869d0baa 0x554433467f8d16 0x11e416581248d0b)) (q (w 0xc6e2f9831a88f3 0x14ba34ec3b70b31 0x219c3b6841309b6 0x9d435f86c10b4a) (w 0x24b401382da89b7 0x1a9616a8296804f 0x1ad610b86b3804e 0x11d430c8afd097d))) (q (q (w 0x18645da84b08d73 0x27fa367c63b091a 0x1b5e30186d58d4a 0xc4c38c46d98cfe) (w 0x117c2bc88850d72 0x22ec24d84750c56 0xf74534885488bf 0x1b444ce84150b42)) (q (w 0x18b22d0c0d711fa 0x12ac4ce85a90f1a 0x111444283130826 0x1012255c55d03e6) (w 0x18141f484730216 0x21bc0b1824c8217 0x2d2420280bd01ee 0x2142bc81fa8db7)))) (q (q (q (w 0x1a5c1318123029a 0x154439087650da6 0x16e41ee861b082a 0x5ec22f810b0db6) (w 0x126c15e80d7043a 0x1f8c15182a503ba 0x199c1e58884810b 0x1b8640d82730dbb)) (q (w 0x22ec24d8231010a 0x1b82042c7e301ae 0x1842370c0d70462 0x2d24202824d017a) (w 0x16e4479424d8806 0x2140f7845f049a 0x35c20684b303ba 0x22ec370821702f6))) (q (q (w 0x256c46c849b0cfe 0x2163f182f90db2 0x11d430f85b90db5 0x104c2d28733097e) (w 0x1114442831307a2 0x93610b87a70e26 0x251c1268ab105a5 0x1f8c06b86e1010a)) (q (w 0x236424d867f05f2 0x21636c82511176 0x93640d82310db9 0x117c0c880370815) (w 0x32c07980ef0ed2 0x7740bd816112d2 0xa8c15282ab0132 0x7ec2c8888488bf)))))) (q (q (q (q (q (w 0xeec1eb873309f2 0x15e425086b90b2e 0xa940ee862b0c32 0x2b9c20943bb8546) (w 0x1c0c37e871d0ace 0x141403283d10696 0xeec15f88850626 0x26422f881b0f4e)) (q (w 0xafe45d849b0556 0x104a1ddc52512ed 0x13e42d285670ec2 0x22142cb87330626) (w 0xf241eb83b9097e 0x18ac2dd80990776 0x188c30e82db08ea 0xeee24d82170142))) (q (q (w 0x83c33d848d0469 0x184611883ca88bf 0x1941e88a490825 0x184444283130a0a) (w 0x2492308c81b0936 0x221427c83d10ace 0x2bd420083cb099e 0x32c136814d02ee)) (q (w 0x11d42db85bb0c22 0x2642a986230c3a 0x1e9c22f82db0592 0x126c11882bf0776) (w 0x21442688bb11b2 0x21636c867f05f2 0x18641da810b0ec9 0x165c2cd836513b2)))) (q (q (q (w 0x1cec35c410b8a36 0x9cc47e85a10da2 0xafe149849b057a 0x16fc02883c109ed) (w 0x2640b7826903f6 0x42c40d82bf109a 0x256c20684b30fc6 0xa8c15282ab11b2)) (q (w 0x17f2028c1dd0ae6 0x11da085c54b0a1e 0x5be28d862b0ae2 0x16e430386db05a5) (w 0x251c2da816f0c3e 0xafe028840d042e 0x196433c80b1061d 0x18b40f285690eb2))) (q (q (w 0x10541d780410b56 0x26743c781230826 0x3fc08086c10d2a 0x2dec36686d10da6) (w 0xaf406b827311fa 0x143c2cb40b1843a 0x188c315857103cb 0x213416d80990aa6)) (q (w 0x231424d84d90162 0xa42187c58710da 0x181c116848d021a 0xa9416b8389046a) (w 0x21341878215041e 0x1f1415f881b0162 0x21b44ad85870fc6 0x136446c849b118a))))) (q (q (q (q (w 0x19fc17c808500a2 0x13e435340518db2 0x15e435c85970e6e 0x1234247861914ce) (w 0xfac0ec82ea810b 0x74c04284050816 0x8f411d80a9025a 0x87413a80d709b6)) (q (w 0x10343ec85c904a2 0x9a2042c2930fce 0x2a2c20382358b82 0x37c07980ef0322) (w 0x2640b0825512d2 0xaac0ee808510a2 0x14041114085842e 0x9d40f0852e857f))) (q (q (w 0x14e4298888883c3 0xd9610b83c907a2 0x57433c8ad509c5 0x10404481010b5e) (w 0x48c08f897b082a 0x14c41eb86528083 0x9b40a685671112 0x16943a580410196)) (q (w 0x12fc39f87330d2e 0x16ec53383a506ca 0x6c423a848d091e 0x28404c86230c3a) (w 0xac43d581e110a2 0x1f644668587128e 0xafc0bd87e7081a 0x21604287c90083)))) (q (q (q (w 0x299a050c0d70d09 0x123424786b90af2 0x8f41ee8a6882bb 0x29a20d8c8f7082a) (w 0x3540b682bb13de 0x7440ae81b10196 0xa8c0ee87c9054a 0x19ac43a88cd0526)) (q (w 0x1dd439d85a50eee 0x17a43b580a110a2 0x207c2b585c90bf6 0x1f643f388bf010a) (w 0xf4411140d5881a 0x154c3118475097e 0x117c16d87ab0132 0x3540aec40d0fb2))) (q (q (w 0x1dd439d80a110a2 0x15ac2fd85e90ed6 0xbe445f8085103e 0x1f9c20687d90b92) (w 0x146c23b40858c8e 0xa942b9810b01ab 0x21411882a303ba 0x12fc1d689ae82db)) (q (w 0x6c623a848d091e 0x1cec4bd830d046e 0x35c47e86d1133a 0xac42da885104ea) (w 0x146c10b840d128e 0xaee286847a846f 0xbe4323850f0361 0x1cec49c81b185ca))))))) (q (q (q (q (q (q (w 0x15ac15d85e90eea 0x2140b68237103e 0xbe420687d90fce 0x19fc02886470b92) (w 0x206a028c6d912b6 0x35c35a824d149e 0x213445d87e3093a 0x8c417c84790636)) (q (w 0x10241f4811a810b 0xd1425f82ef08ea 0x1c742d287030e66 0x67c42680d70826) (w 0x13f418980f901ea 0x22ec0c48907079e 0xc20685f30556 0x5b63f1849d11a2))) (q (q (w 0x21342d280d70825 0x2d9425f819f0e66 0x241c1e7831301ea 0x127446880031176) (w 0x5b448584750fc6 0x11f417c8051010a 0x21345278c42810b 0xbd407a8c8082db)) (q (w 0xc0ee890702da 0x298a126c81b0462 0x22ec12682bb82be 0x127423e802516ca) (w 0x21402882f90fc6 0x280456b869e810b 0x67c35288b91106 0x1134155840d01ea)))) (q (q (q (w 0xafe10b8026849b 0x2b1456b86210d3d 0x103445c88831402 0x1234247844d057e) (w 0xf6a126c24d1216 0x1e5a15fc59b1746 0x62415285770d9e 0x103415582a303ba)) (q (w 0x284189880a85eb 0xd162d280d70826 0xd963d183d110fd 0xe263ca83d10fa9) (w 0xd143cd83d11261 0x125425f83650712 0x624013858f0c76 0x242c49684750aa6))) (q (q (w 0x1dac00180c905ea 0x200c2f487750e76 0x17242ea856b089a 0x3261658ae6804f) (w 0x127425e85670826 0x22e44418a011032 0x9c2d2840d0fc2 0x17a43bb876b0da6)) (q (w 0x9342b5844d1006 0x103435485c90baa 0x14417c80850ca2 0x159c16a8b24804f) (w 0x113444480f502ba 0x1f9c05088510bf6 0x1f6445f856b103e 0x1dac3ba873b081a))))) (q (q (q (q (w 0x17242b585fb0bd2 0x35c4fc852e810b 0x58404c8be682bb 0xaac0ee815d10a2) (w 0x1f2428083130082 0x10343ec844d1112 0x22fc4ad80850fce 0x191c345805105f2)) (q (w 0x32c6384041804e 0x936118810a810b 0x24e420687d90361 0x157c3ba873b049a) (w 0x207c17c844d1112 0x1a2c4ad80510c8e 0x3520d8c0270082 0x85c11b81dd0ae6))) (q (q (w 0x10343ec87e70362 0x9c323868b05f2 0xb5437440418082 0x12fc13784750132) (w 0x1c0c2b38739029a 0xf44032834b0dfa 0x14140b680f50f4e 0x206c00189070626)) (q (w 0x9ea0b6c49b0462 0x85c24d84ab0a96 0x13e407d85888363 0x1b4c131814d0362) (w 0xaf406b84130e42 0x7745f7884d043a 0x241c189849b0546 0x84425f41b18006)))) (q (q (q (w 0x104c1e885a50e66 0xeec42680d70f4e 0xc48383130362 0x5b63f1816d0936) (w 0x213416480f50341 0x15cc06a881b0162 0xa8c0ee87c5054a 0x231443685870556)) (q (w 0x2c206ac8bb0936 0x21b42c387c50936 0xb5c0d040b1918a 0x3d43e2830f042a) (w 0x35445d80b1109a 0x2972058c7e302da 0x16d40b282d302de 0x206c10b894701f6))) (q (q (w 0x1f8c20680d50162 0x256c46c816d1176 0xbe4013868b0082 0x62408d402780a2) (w 0x24b42a9890b091a 0x17da020c40d0d4a 0x194441982a9081a 0x88a020c0270082)) (q (w 0x14606b82770cce 0xaa402889c9103d 0x2f6c2b9819c80a3 0x143c1728ab10b2e) (w 0x14445f854b098a 0x2142028c8390552 0x1f643f380511792 0x103402088390d16)))))) (q (q (q (q (q (w 0x106323802705f2 0x14606d8c110bd1 0x20d416082a90575 0xe32058c041004e) (w 0x20d405888d1018a 0x27fa058c041004e 0xaa406282490b76 0x20d4058868b01ab)) (q (w 0x9e5b880270082 0x19ba020c2730485 0x2c6479835b0c0a 0x271412f85af0bbd) (w 0x12542d983f281b7 0x554333850501b6 0x299a08dc3130bc6 0x2e8c250416d891e))) (q (q (w 0x24b42468c0d004a 0x22d42a58ad10f2e 0x10e443e416f804e 0x19448785e88363) (w 0x21f43d084390626 0x15e42cc83c907ae 0x846246848f181a 0xd1420980851089)) (q (w 0x169443e83130952 0x10e42f4876b0fb6 0x3064261852310fa 0x17242b5854b0bb6) (w 0x176445482ab105a 0x22a42ec82110216 0xa8c08581dd054a 0x15ac2a588110bb6)))) (q (q (q (w 0x22a2042c82d0b92 0xf2428780651666 0x15742cc85970f42 0x10e42ed84a90c5a) (w 0x1e2438287db0a1a 0x17a4158876b0eea 0x10e428685f505b6 0x21410c89ff05ca)) (q (w 0x22c4408856b0b92 0x152c2ed8587105a 0x774152837c810b 0x2140b742118546) (w 0x3141244085804e 0x21606a808482df 0x303206ac3d706bd 0x2c410cc48d091e))) (q (q (w 0xa045d8819c8163 0x152c2db8607069a 0x2ec40ee42238a4a 0x2c411189ff042e) (w 0x214013854b0a4a 0x158442e8062810b 0xc6404b851d0152 0x1b4c10e815501b2)) (q (w 0x1dac3a587770cd6 0x17542f487750e0a 0xe1a031c3130b92 0x12542ae84df0b5e) (w 0x18c42281c50256 0x189c45488ab10be 0x1d2c2d2890b0526 0x17242ea85e90ed6))))) (q (q (q (q (w 0xbfc48a867c80c7 0x1154001806310fa 0xbfc43e406387d2 0x18c21684390cfa) (w 0x23fc2b58557181a 0x22d4306821918c6 0x22bc2fc815f1022 0x1022031c8b5004a)) (q (w 0x2c61f4867d01f2 0x66c1e380fb0809 0x2c426384cd03a6 0x774606820b07d2) (w 0x86447f890b0aae 0x940af8063116a 0x22c44578645116a 0x184a013c085004e))) (q (q (w 0x2dc4013406395ae 0x226436b8892804f 0xc01386470ca2 0x2145948894810b) (w 0x2c60018027111a 0xc08d80d70fad 0x2f9c2f7411b804e 0x18dc2c081f31082)) (q (w 0x1444012815f0c06 0x224c32488990bda 0x223404288950162 0x20a20e2c003004e) (w 0x46c13982db0552 0x16040f6888f038a 0x17b431b815f0a22 0x192444c8603004a)))) (q (q (q (w 0x21444a80b11126 0x21e44468435101a 0x2502042c003004e 0x241410b86030a4a) (w 0x191c32888991126 0x2f5c44a40b18c1a 0xc013888d0162 0x4940474085810a)) (q (w 0x226444980b1804a 0x46e44686470ca2 0x149c19e89070bd5 0x2140018027112a) (w 0x9c00180850236 0x21621b81b0804f 0x16dc15582a91879 0x46e2a588f31272))) (q (q (w 0x1522092c44d0805 0x44337801705da 0x6c6247848d002a 0x1112092c2ff0249) (w 0x14ac1b041c582c2 0x7b617f844d00e6 0x133a111c52b12fd 0x133a11bc393071e)) (q (w 0x19bc008801505da 0x1fac3e583b9002e 0x152c10b8b8f0b2e 0x22fc28088888487) (w 0x98e0618bc0849b 0x1d2c3f9825709cd 0x9ee1f580a684af 0xa0645884351109)))))))) (q (q (q (q (q (q (w 0x1d5427781ab0339 0x18dc2db86090c16 0xaee165856f0586 0x291a063c0c71449) (w 0x2b1c17342c18ae2 0xbe64c083f885eb 0xc3e16d82910549 0x100a1a2c14f1521)) (q (w 0x5d2131c40b04c6 0xd3627884ef00b6 0x128c46b86431161 0x2d45a78a4286b7) (w 0xaac31143658b96 0xefc2cc437d8aa6 0x227c0018724870f 0x108c2de84f68713))) (q (q (w 0xe965a3899a871b 0xeb61da80150671 0x235a1d7c8770c35 0xf2e01383bb8c86) (w 0x10a4213846d0969 0x15ec19684ee87e7 0x9b411683148803 0xf161e280948813)) (q (w 0x102c20384670925 0x31cc02d81b488bf 0xa6e14d84e088cf 0xfbc11780e9014d) (w 0x11de2e08422814f 0x41e07a80f9020d 0x18da23cc5a715dd 0x9962dd826509d6)))) (q (q (q (w 0x1cca23dc22d0549 0xf0c1d8447d8ace 0x9bc2dd86390c6e 0x197224dc2cb18d2) (w 0x5a40cb89dd00de 0x2f9418a4197807a 0x12b400c43158322 0x128e54e84a1895e)) (q (w 0x11241ab8b7d05e9 0x20aa17ac327055a 0x14845b044ab804e 0x121e2a584868967) (w 0x39c2798b09084d 0x195a25ec44707ce 0x139a261c5c7087a 0x131e2f0815b062e))) (q (q (w 0x17a226dc3e307f1 0x111c21144e18a06 0x144613a88fa89d7 0xdec1b783751871) (w 0x9aa28ecae110de 0x148616581b90b76 0x9c397864f1819 0xdbc1ba851d113e)) (q (w 0x172c46b451d86f6 0x9c46b45398006 0x142e28588d08a93 0x27ea2b0c0c3080d) (w 0x15a61138a3500ae 0x162606f80e30e85 0x163e56280110a39 0x93c2d0c4cb080d))))) (q (q (q (q (w 0xd9614e83648b4f 0xb022dacb711131 0x71c34142c1865a 0x23622efc1a7037a) (w 0x55413045b58b6a 0x55418980da84c3 0x8b40ce40db8bc6 0x309440f45eb98e2)) (q (w 0x13e4126850d098a 0x50439e45f79112 0x222428685f7103e 0x1fa433e816c8bef) (w 0x1794326868b11b6 0x22d437582ff0886 0x27f20b6c8990b6a 0x16ec16a84650c3e))) (q (q (w 0x22d44f5826f096a 0x13cc5a28b7d065e 0x17ee1f384470bf3 0x1db429784411169) (w 0x17ec428892b0d82 0x287434785f70e7a 0x22640548033017a 0x5b444485b5025a)) (q (w 0x1a2c12188da8bef 0x2ae2121c5e50c9a 0x28645ea8703092a 0x90c40f80750a1a) (w 0x22243d583d10882 0x11d417785a101fa 0x101c01b8a1d080a 0x5b42fb83e7088e)))) (q (q (q (w 0xde45a85b51132 0x5b61df83c30851 0x27f2121c38f0b31 0xdc45388b5004e) (w 0xe0c17b40378b6a 0xe0e10b819285ef 0x10f4444852d11b1 0xc042b045b58876)) (q (w 0xf5c1ec8a668ac3 0xbfc201835908ca 0x14ec39e83290852 0x17de44c83e7143a) (w 0x17dc035870d0e79 0x222445383e70ac2 0x2ef446c8441086e 0x16d62da842d1132))) (q (q (w 0x167224cc5550931 0x109a2fbc54d0a4a 0xddc24945fb81c2 0xc8400845fd86da) (w 0xe4400c42c7858e 0xd82308c465076e 0x9c41b46138722 0x1884570882a8c43)) (q (w 0x194e03285448c43 0x504268845b09a5 0x12fc3b88a1888b7 0x20cc327862089a3) (w 0x20d432bc82d1652 0x18dc1d382da8cbb 0x11ee23d82da874f 0x20dc27c82bb147d)))))) (q (q (q (q (w 0x4281882f0006 0xecc41b46798cba 0x182431b43b38006 0x6433ec2cd0cf7) (w 0x2d54553856f02ea 0x20e403082c308ce 0x20bc26286790766 0x13e42868503104e)) (q (w 0x5ec2c3865d0002 0xb0c55384a280c3 0x20dc326882c8767 0x19742ce85510947) (w 0x20da33cc52307b2 0x19745b2867f8c9a 0x18441584a1050a 0x60c09681e68d07))) (q (q (w 0x1ab4341867903fa 0x20b421e85e90eee 0xecc41781550a06 0x20ac41c85c702f6) (w 0x175c2f28a4f00c2 0x1e621d9c65d1042 0x7f4161882f0ca6 0x19340dd46538cba)) (q (w 0x6ee32e85870722 0xa0c231809d08b9 0x197c35886550ffe 0x1a64350827f0366) (w 0xd0409a8545030e 0x1dd4418882305e6 0x24843bb86ad0da6 0x17a43b5874b0eda)))) (q (q (w 0x171c28685d7087e 0x196a09ac31102aa 0xfec385801d013a 0xc4412d8135134a) (w 0x131c2d885a90b5e 0x554271805109ce 0x16642ae856f105e 0x1b4c41888230a9a)) (q (w 0x1db449087770d5a 0x10fc2f4876b0e96 0xe042e3850d0bae 0x1ab4329882d0376) (w 0x175c21f85e90eee 0x171c2f28a4f0a1a 0x20841d988270cba 0x9d9072)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,623994323909180582197724250245),(3,8892371092703093907625),(4,2941237),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982156111924),(13,1116958684795887703),(14,89464347826474012186419205),(15,1135026966690889852),(18,17114833087),(19,2072663),(20,103366240837765),(23,8707881124070914588813),(24,13221855373),(27,139649050722388),(30,127005875314835),(31,138546586066974),(32,92362802389045),(33,9297839136966555172918),(34,138546586198112),(35,56497078329758781448929062903832289362),(40,20106967032958327989299375140134764566),(41,1148538315999994054),(48,8892141339295391055913),(49,1080990367828877417),(51,761165517469425716),(62,69825431593047),(65,1941645),(66,109959283679319),(70,815247201072742524),(71,139104395796668),(72,1139543212044132548),(73,1144045712428351662),(75,108202919607636518030991401),(76,12819292332),(78,596749063099234102284722274345),(79,100615246839860),(80,8376890210369236453171560085528607),(81,896324638145159302),(82,9408965503956914069638),(83,968374535534575763),(85,262463237855265752723526688774),(87,65289669028073076425818245),(88,140204713058505),(89,9408956470916921065592),(91,1139538263839187145),(92,89467041542035768988737574),(95,972894630990749843),(99,117110136520837),(100,140200013783063),(106,72846340893922941464002696),(108,767558490878600102642631122951),(109,17282053251296826214083571497975488534),(118,963869838073323654),(130,132506990731460),(131,14564122805),(132,132506319167657),(133,9335137995813507465384),(136,110513066680456),(138,1148550411030290604),(141,1139543212446941352),(142,544992185599828041),(144,17114833118),(146,120960574963913),(147,93393799624234754296659988),(148,9298140916629932490885),(149,140204713033911),(153,19948899517284195091136516),(168,103916131229865),(171,2150190453584585897409895756611588),(174,2454429081983027260147209089753119),(175,140204712779966),(178,1085494515534733448),(182,1076479072627450006),(183,117110606307506),(190,132504305901737),(192,76473118397796776538341508),(196,17114325164),(197,1148555360108077246),(203,1044962119425269924),(206,12483674284),(207,1148518521837527190),(208,1040435979809554582),(209,995412079304810661),(210,16710893640),(213,72846562326915467196104877),(214,138551150149807),(215,12685058222),(216,9335047913926496329892),(218,140203907670182),(219,262470492295739760873408970758),(220,140204511576247),(224,1148557005952614573),(226,1085478023397236905),(233,792729753027379335),(234,105015844151461),(235,140200551833772),(236,972895180478136453),(237,130869429986006400537894943),(238,16980091054),(239,1139492076028084276),(240,299612924825390811113144623135),(241,138554572267616),(242,1085498367919579312),(243,132504910110884),(244,1085497268139057319),(245,105015844151468),(246,117111948648617),(248,2089306092920198452038083394478102),(255,14610298719827592028177),(256,127006747828393),(258,9297825615172019339316),(260,140202632265839),(264,9335137998563561824445),(268,1139532216055480416),(271,1134975282328625239),(272,109957136179285),(273,1017930627264356516),(274,1148518522240204950),(281,76473450484245894215999664),(282,116011228913830),(283,127558517137613),(284,15975150614599996571668),(287,140204713132254),(289,8892402629995449065648),(294,9371981927318366920809),(297,8376892688969619483514553105850423),(298,104465886945415),(299,68623788879107757350288349883804409911),(300,11437260579666835849238),(304,767558491468895913001538101270),(305,70125815077935554990866600),(306,9408888943310924046503),(307,105014636109975),(312,8486358061201969529000),(317,7859114700806403817619),(318,140203907727537),(320,1117002666804453463),(322,140203907596460),(323,140203907686577),(324,8560244123286015221929),(331,140204713058494),(333,762608847411554062319732760617),(335,851279296895164548),(338,16174760113),(342,127008023060627),(349,1148550411701772471),(351,631422266597870847969235288240),(352,1085495069049020623),(353,140203907670193),(354,122610379292876),(355,981902929958609095),(359,1139548159443722414),(366,67),(367,2804229396311381688324),(368,262474421489161483201370275844),(369,32039670540121858879045636),(370,139104395690161),(371,108311694327940),(372,109411205955716),(373,116008275722372),(374,124804368744580),(378,70126220901799928511668391),(379,1459212464192790532),(380,56498437090246746967971531993240739860),(389,954878033323925636),(391,9224457508831194661018),(394,815244452428021896),(396,11363739317949035880468),(397,140204713058535),(398,12027664488512367419398),(399,9408884439711296618665),(401,1085494518957596873),(408,69823804943402543954854023),(410,596759340149382546285063635079),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(415,1139538264241840329),(417,139102986346644),(418,2150098843603716459575852614696964),(419,1866199586675493380595453123526664),(422,71939646596776408078729384),(429,1116962534630023253),(434,309511609325692409056575504413),(435,76775681952659249403863214),(436,1040433780048076967),(437,8892375605650314879142),(439,112709740839044),(441,846786653761943454492976930847),(442,113809252466820),(444,972894627433259077),(445,120406322233476),(446,139104395952301),(447,812122821504678280811744927761),(449,1085495064887869604),(450,1116985626119446648),(451,8892393607403165769904),(452,9335034403677772824780),(454,71939609662750368669941926),(459,139101979844796),(461,1491011),(464,1148538315932745878),(466,113945612209534162084208678),(467,77078245453459832895422652),(468,1135000024628928636),(469,70126036420842894237401220),(470,8486484173537817460935),(471,76473265944738765915865238),(472,1080995317645164711),(473,596747854173414487655547568169),(477,1135043454063018081),(482,14966702223),(483,117107988676704),(485,1116962534630105175),(486,386578382959305066761281567924922548912145),(489,812122821762932697843678453768),(490,844309262526116190605109616657),(505,9371918885175290282134),(507,12544200349672429617172),(510,36572293687334791633207316),(512,9408884439714182652111),(516,824256049930616982),(519,1085495618804056136),(521,12617996333166656798742),(524,9408812373322977894598),(537,124807321936022),(546,132504641413286),(555,574473699433001609407595872390),(556,896316943107244164),(557,9298240004618699743365),(559,9298131907780806213780),(560,1040449725517078678),(563,140203907670151),(571,999917878962077875),(572,130870610820823696716103700),(573,1085471976418894003),(574,874017103607254634468232208422),(578,136347831435377),(579,139104396042404),(581,1116958683990237205),(587,136355548995704),(588,8892375591354986004653),(589,1148549861811347606),(592,9408843898519966613556),(593,138550545686580),(594,900820540922560584),(595,1135044006637437040),(597,139102583685172),(601,75264524619575474135564420),(603,12148088979),(604,1116958684795871317),(605,139104395796661),(606,8486470664937690030214),(609,102763159216205216163799060),(616,17281931571695996486270527898881695761),(621,102762974726248130400124947),(622,1116992771199787031),(623,103366958029716727928602697),(624,930967483902603384839660306473),(629,999917329072144582),(630,1116958684124471319),(633,122060220833975),(645,9150665990448251215913),(648,93696215663658443332821014),(651,12282404997),(654,80273342496881),(656,140202632208534),(660,93393873249063318258499606),(662,16712081609),(663,13872496536165005320245),(665,16711753897),(667,999917328266281095),(668,1116958686137999445),(669,118211795378312),(670,136355549012088),(671,1035941177416278159),(672,1143983580289343509),(673,8117540287059636330629),(674,89464975227449398050234376),(675,277331515939624790701357154348),(676,136347764326487),(685,1135039063399170220),(687,113643491687314119574593577),(688,972894631594893445),(689,421971238626495623837783361260723659489286),(690,314470321470415540720478142508),(691,1022569908321500267456127115302),(692,140200014946439),(693,92367097372725),(694,11437445230550093045801),(704,1080995317645164718),(705,933434598162037657476048125972),(706,1144045712428294318),(708,963870935705747542),(709,1080973873006977129),(711,8855419053362740609158),(712,1022588948940079709260549382217),(719,1139548157296091301),(720,8597155632980245651604),(721,71335183601388607151308932),(722,3383639),(723,70427898945374173921714324),(726,126037490086533300331364372),(730,1144046804959764569),(748,1035920281392980064),(750,18278994567678179608431527191204118550),(751,9372031484513433788581),(757,100616992293014),(760,16711876809),(761,140204712976573),(763,1085481873164337321),(764,42207370399024067666572196142608531577),(765,972895731106496659),(766,16913244367),(767,8892375589154083643556),(768,124809201172684),(775,52782397054999),(776,1004424226965717044),(777,70125851971419304699134088),(784,136901278269492),(787,140204712976604),(788,127007888842916),(789,9335169515514951745656),(809,6004224664945352246253798059049001),(810,1751936540138848260),(811,16711581748),(812,1769950938648330244),(813,1787965337157812228),(814,12080578612),(816,1823994134176776196),(817,8744747601617900683469),(818,7748447747163028619411),(819,2089320948503085798942478038278166),(820,3514653),(821,3547445),(822,139104395796541),(823,119861063303365),(824,14967029965),(825,9335047913926496256052),(826,127005875339414),(827,3547409),(829,140203706245310),(830,140203706245295),(831,1135006070264832052),(835,17114833103),(836,9408979020253622796400),(837,139654621692001),(838,2352987313126665153439487945244684),(840,3547421),(841,3383583),(843,3547423),(845,139654083846241),(846,8892402629996657107120),(849,77078356133929224565670055),(850,140204713058493),(853,3481897),(854,3547433),(855,124826092160020613624643610),(857,140204713058480),(859,1819512527466643500),(861,124826092304153396034289690),(862,103366375415956),(864,3416373),(865,140204712886453),(868,140204712902846),(869,990910679572709509),(873,3547447),(874,140204713132273),(875,17114833137),(879,9298064316948259307644),(896,3449161),(897,3481929),(898,3514697),(899,900800198816596040),(902,14295834771),(906,3514709),(919,1134987379439861884),(925,3514721),(926,1143994578694602878),(928,1080944183911415920),(929,963850593599782998),(930,819735405523927094),(931,1035908187637710950),(932,80273342496864),(933,3383655),(935,389300641935232441916208542080267184160785),(946,1117012568181407864),(948,1116993323036344440),(959,113945538413550667857018900),(960,99517144924307),(961,3416445),(964,3383679),(965,9408924974859943280809),(1001,140200014823574),(1004,139652338819167),(1013,139104395944149),(1014,140204712763580),(1015,70125667436412475209220228),(1017,1022571721747150195846537592854),(1020,1148550411634450633),(1021,140203236188335),(1025,1035937876733272169),(1028,1040432131183288470),(1031,131403921899695),(1035,972895731307823254),(1067,140204712640623),(1068,9408924972108412747945),(1072,140200484135007),(1073,1139540462325563580),(1075,1022566885453503851782761398294),(1076,8523395679932774531204),(1077,1144050653183541345),(1079,1116972980930379896),(1083,1130522268155822230),(1093,136903760986196),(1137,117661972242521),(1138,104465887043734),(1140,139652943691981),(1141,59489240650537402473281076778280206358),(1142,3383607),(1144,140203706269907),(1145,139105000104156),(1146,136354877857879),(1148,9335115471769868869780),(1150,93694961032856553415680031),(1151,140204713017564),(1152,287233222348656069942127542292),(1157,140204712886460),(1158,990910679573217461),(1163,119303454769224),(1167,3088693),(1168,3416405),(1170,15200554017583746711632),(1171,1139543212446990532),(1172,1062973770363863209),(1173,11363739315200122454036),(1174,140204713017532),(1175,8191327264457543041159),(1179,1116974629257904180),(1180,139104395952316),(1181,139104060145843),(1186,117110606307475),(1187,132503903371433),(1188,968384434159108228),(1191,139104999932085),(1192,120960709206197),(1199,8560262140434176327816),(1203,119305065381960),(1204,855784546259771542),(1206,1085495064887853192),(1208,972895729294057607),(1209,118211795779765),(1213,103367622126017478889357334),(1216,93091568128783305247465492),(1217,106691540900119108827791368),(1218,140204713033950),(1219,20106967047813607907177496640575815688),(1220,122610379309262),(1222,93091568025198314727579684),(1229,93696104730989123407880230),(1230,3514711),(1231,124523196739434889154707524),(1233,102762273731957281459183645),(1235,841837009926003066741935742996),(1236,140204578291884),(1241,103366375415972),(1244,139654890127481),(1246,99517749108884),(1247,109958746873937),(1249,6896643224502348265376767699206164),(1251,140204713033918),(1252,14295670953),(1253,140204511314015),(1254,16712007893),(1256,841875393615923736397451247669),(1258,972895731307806868),(1260,1085498367650930864),(1261,77078171589914098054824056),(1262,1044935730206638215),(1263,841837009925958029095454613524),(1264,102763306749625409193877524),(1265,2150128559605231334346751075393563),(1266,972895730301067411),(1267,2393611563733162676467502080507924),(1268,103915996954748),(1270,69521204589670400959856808),(1277,140200014921894),(1278,1144052852273913953),(1279,139105000104124),(1281,841874185612567443835707891794),(1282,1044962122310688903),(1283,1135043454063018097),(1284,972894631594852533),(1285,9408911461310067622054),(1286,124807187701924),(1287,99139185693987379016704008),(1288,124806717800596),(1289,77078356169944824760729720),(1290,1148555356685082799),(1292,812120101089506725772176728081),(1293,1040432131183132807),(1296,886400735498763035596462563366),(1297,631424986791456282596437459078),(1298,99517748904069),(1299,140204511314031),(1300,103366958029716727928627222),(1301,100617462079638),(1306,140200014946454),(1308,972894631594893460),(1313,102763306749625409194074141),(1314,1148548759615365286),(1317,7969952822021810364549),(1319,1116992775226073129),(1320,1116992766971650089),(1322,1135007169977704471),(1323,138004548583588),(1327,116560313360519),(1328,9408812373322977894601),(1333,108203214796074095909396553),(1334,1148557009375166637),(1336,999917329072070806),(1337,1148550411030290613),(1338,108203214755541697383784486),(1340,767558489734897463724165423142),(1341,108203214755541699262603271),(1344,9408924972660920287408),(1347,1148550411634589886),(1348,9408924972110828986569),(1349,108312969494662),(1350,52782262820885),(1351,1040449725718405270),(1354,9298140916629932490900),(1359,7969961829224622252167),(1361,15827729787694709129230),(1364,103366958002694580072947734),(1366,12987449133546267705432),(1367,9150670547930928717944),(1368,139104395690171),(1369,1139548160852983981),(1371,2941239),(1375,138000857333908),(1377,108202698242201285109932073),(1378,1080983771162443888),(1380,9408965509455546138830),(1381,9408979020254428250318),(1383,1148555360107741359),(1384,1148557009375371469),(1385,767558491468895913001336619015),(1390,9408924972110828871878),(1392,2040023),(1393,9408979020254427988142),(1394,3088737),(1398,1085495067505434800),(1403,999917878962176183),(1407,103366958029716727928528918),(1408,131404995559591),(1411,950370032092782724),(1413,569517707998579934010404946054),(1415,140204713058492),(1416,140204713058485),(1417,1148557009375518910),(1418,1116985074954018856),(1419,103367622112502831582208031),(1422,1080973868241920017),(1423,8486358058452854882472),(1424,1134999472658194472),(1425,990912328840544404),(1427,1085495068713197741),(1428,2040049),(1431,19608465930102068645621777045601361942),(1432,2040039),(1434,1121515615501860904),(1435,118210252169394),(1437,2576153250166027710283027342082068),(1440,1035925232349929606),(1441,124523196739434889154707464),(1443,3088695),(1444,990910679573217413),(1445,887312492832915590),(1446,2040009),(1448,2454411748102172688156673689665565),(1449,1148550411030347951),(1450,9408884439714182586569),(1451,103366241099924),(1452,1148555360108077278),(1453,762606126184779812882075762717),(1454,14631280795),(1458,17114833069),(1460,972895731106570390),(1462,76775017775289307506557078),(1464,2040021),(1465,972894631594926228),(1466,9408879927867479834831),(1468,999917878962176135),(1470,972895731106242695),(1471,1044931881915957383),(1472,1139528917520589001),(1473,1085495064887869575),(1475,1148550411030487230),(1476,70126220906298579530875015),(1477,1130525566757953671),(1478,93091568025198314727579668),(1480,120960574890165),(1482,118209647952019),(1483,1135039055815188577),(1484,139650191532151),(1485,1135043453593198689),(1487,139104999809221),(1489,140201759989950),(1490,138554572218465),(1491,7969930299079227113605),(1492,999919528296767623),(1493,16712081577),(1494,9408924972659309617328),(1495,1144052852139696225),(1497,65289927291497307614773383),(1499,139654889152609),(1500,140204511731887),(1501,999919528296767638),(1503,100616455241875),(1506,1144052860461187169),(1507,2039957),(1509,116010624778388),(1510,140202296664245),(1512,972895731106496695),(1513,968374537145360519),(1514,999917878961578119),(1515,2039977),(1519,139646366326880),(1520,113945095673670252974342152),(1521,999917328870719511),(1522,12550840489),(1526,104466155495590),(1528,113945538413550667857018916),(1529,131949784932448),(1530,9408915934118469902432),(1531,131949919150176),(1532,138546988916832),(1533,1117024657372807265),(1534,119311306784854),(1535,1044935730676441223),(1536,139652943814862),(1537,262463237744553761983627837444),(1539,1135017065582436433),(1542,119860593524832),(1545,999917878961954963),(1547,1044931881915957381),(1551,118211661512887),(1552,549710667369995835210221011076),(1562,118209782366374),(1565,118210252169382),(1566,8707908162161353261224),(1570,1035941177416278183),(1572,812120101089506725772310945809),(1573,972894627567829125),(1580,9408924972109151125670),(1588,140200014921878),(1590,9297974247153996890166),(1592,100617260728470),(1593,140203907670214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96209ac56f03c9 0xac430483ad17c6 0x18ec31a88f10b32 0x32c18683a08367) (w 0x15d402884e70032 0x20bc0aa81b30aba 0x14342eb854f026a 0x128414284a1104e)) (q (w 0x1ab43a58653013a 0x17a43bb876b0da6 0xecc413850d087e 0x17944108a4f0bae) (w 0x20ac41c865d0b8e 0xa5c251405180c2 0x20e432e80510596 0x1861ec8aec80a3))) (q (q (w 0x27610781dd05c9 0x19bc09ac54d0209 0x14c5d483388367 0x20e44c288368377) (w 0x13aa0f2c6470c9a 0x794416427f87ce 0x1112141c6110772 0xf6c04a853702f2)) (q (w 0x15bc0dc8051100a 0x79441988390aee 0x12ac30886510c8e 0x20a41c8801908d2) (w 0x66141882d0ce6 0x19fa0f2c44915ed 0xcda00cc82d0032 0x1062141cc7308ce)))) (q (q (q (w 0x29ec569429791e2 0xcde0ee808e85cb 0xd621a0c06b06b1 0x2c1a1d6c41f173e) (w 0xdb447443b380e2 0x188432388348773 0xd621fdc82d0c1a 0x12bc4c2441f8766)) (q (w 0xb02231c57508bb 0x1a9431142c18a1e 0xb3c36444a38aa2 0x131e30189850aee) (w 0x12ac26384a30941 0x1662251c3fb1072 0x251c10b84c78c66 0x154402886a5100a))) (q (q (w 0x6441c84ab0942 0x663068621106a 0x14621580f50845 0x20e43528a6d0509) (w 0x128c33988290032 0x12ac33f401987f6 0x118c41c43fb881a 0x109a00cc6470032)) (q (w 0x3a413644a18666 0x30c52540e9845e 0x12ae06185428947 0x28e20180a308e5) (w 0x2612239c6091591 0x180c31c82cf03ee 0x2d44c089a289cf 0x1cd4490873f0cd6))))) (q (q (q (q (w 0x107620e863c89d7 0x9a229bcbfd0809 0x7aa134c63d0b76 0xe8a0dfc28b037e) (w 0x14743a0402f805e 0x52418384d483d7 0x6bc0a289b28517 0xe8e4728a2b0132)) (q (w 0x162c40d850b1109 0x225400188a28a17 0x2f406183748a3b 0x75611681d48a87) (w 0x1cc404826f0332 0xd822c5c51f032e 0x5a42c545a987b2 0x4140d184868b17))) (q (q (w 0x7d41e241a38a96 0x14e62e38538878b 0x1622140c0850501 0xb244b4458981ce) (w 0x18629180608c23 0x3622fdc3ef0bf5 0x174c27040d98bc6 0xa6e2e6829a89c3)) (q (w 0x95a14bc4af052d 0x141406d42578bc2 0xb962f082e481b7 0x22f21d6c5b90759) (w 0x234a329c8870a02 0x22f232ec81d0a12 0xe0a32fc8d309f6 0x2c9c09f8be506d2)))) (q (q (q (w 0xbec09a4369898a 0xe0e0eb8bec826b 0x24aa2fbc2170bed 0x4fc1d54127824e) (w 0x2072100c4c50402 0x1d121d5c8870a1a 0x19ce17482eb17a2 0x6da0c1ca790305)) (q (w 0xfd4081808b010e 0x1a5c490811f0246 0x2b4390871b10fa 0x78c59d84150a5a) (w 0x22ac3d082bd01ae 0x22cc24485cb07be 0x12a42ed87bd0006 0x3943a440ad8fb6))) (q (q (w 0x304127411f81c2 0x152c52b89fe8247 0x171c21f85e887eb 0x8b4084819c8953) (w 0xbdc1a441098b7e 0x1d2c47542f78696 0x13843bb876b0da6 0xd262e9850302aa)) (q (w 0x176e4598baf11ad 0x9d410e8a5504bd 0x66a33cc84f0baa 0x20dc05d83a9027e) (w 0x19e627c814d0cf2 0x4b405d8127106d 0x2dfc60b81930e5e 0x130c38b86d30cf2)))))) (q (q (q (q (q (w 0x10bc1ef87c70902 0x427c85391166 0x49e42780a911ae 0x235c261cba51165) (w 0x1cba093c127042e 0x67a33cc0c10176 0x10c4ee8bff037a 0x67a33fc2510e5e)) (q (w 0x197c22b821301e2 0xd40cb819b0ca6 0xea433f800d0066 0x8bc634403589f2) (w 0x49c01a80f181be 0x176c46b8001081a 0x194c2ff865e806b 0x49e09d84f9032e))) (q (q (w 0x19fc10b81410335 0xc7c06f865f0752 0x49e27c8127033e 0x1e2c42c854f0311) (w 0x11c41b4141842e 0x1c6c5d280b51242 0x12742408b1713ce 0x213c3f28a550f8e)) (q (w 0x10bc1ef8035024e 0x42ea85391166 0x7a01ac5db11ae 0xaec3fc81750cfa) (w 0x119c0da8b550ade 0xeac28188bd098a 0x176c01a881d0cba 0xd646b800109f2)))) (q (q (q (w 0x1ea2023c4810f8d 0x2cc445e412780ca 0x2a44e14197806a 0xc7e03886de833f) (w 0x29522edc64911b5 0xdfc3d445ff84a2 0xc4c4438b2911a6 0x1c0c01a881d110e)) (q (w 0x65c2ff8a290e3a 0xd45a688b3085e 0x17ba0cbc8b3043e 0xf544d1421f979a) (w 0x1f1c3f287a90902 0xdfe459842f07be 0x234c01a821f106e 0x234c2ed8197109e))) (q (q (w 0x65e01a8b291166 0x65a10fc035094e 0x87a1eac0351756 0x116c100421f86fe) (w 0x221c27e88bd098a 0x4421bfc8d309f2 0xf541bf811180e6 0x19c01a862107e2)) (q (w 0x225a0cbc197043e 0x234a10fc1971392 0x199c32888bd0ae6 0x7ec4278a5504ee) (w 0x1ac024826f110e 0x1f9424e8437009a 0x1cbc38680748093 0x27a416c82d50092))))) (q (q (q (q (w 0x65c44b8249018e 0x12607e88b3103a 0x221c1d58c0709a1 0x1cbc177847500d6) (w 0x8ac2518a09121a 0x1f9424e80490b82 0x65c44b80fd0f52 0x1264598437103a)) (q (w 0x234c323846711b5 0x9dc3338651117a 0x10dc113884f14aa 0x7ea063c7e5093a) (w 0x143c0b884f500aa 0x159c0aa820486ff 0xc4c1a586fd0c8e 0xcd41bf4205886e))) (q (q (w 0x81445e865111a6 0x9244f482d905aa 0x8c4206872f018e 0x19460380fb0756) (w 0x1134443881d0f52 0x12740cb88970092 0x1352063c8b30fca 0x52426280390106)) (q (w 0x87c02480fb0612 0x234a19ac197112e 0x132c26686510b3a 0xdc423583db1646) (w 0xa3c08782d906ee 0x8ac33289450496 0x22f419a80c707d6 0x1f94032849d040a)))) (q (q (q (w 0x207411887a9180e 0x11341d588871166 0x87c0cb88970092 0x31e5b888d68093) (w 0x1260cb88970092 0x2e9402c85190675 0xdb41c8835906c2 0x103417f845f0816)) (q (w 0x12407a80c701e6 0x8164598197112e 0x1ccc50c8379097d 0x92e38e85a50e06) (w 0x2434177847509a1 0x92c20a83dd1412 0x81444383ab180e 0x127406385d5086e))) (q (q (w 0x3d445987a90fca 0x87c40e8197112e 0x24aa063c0490196 0x9d42e4898d0156) (w 0xfa40198a388157 0xf5c195801f0e5e 0x1c3418f836106ba 0x4d417f8629089a)) (q (w 0x140c45e8197112e 0x13e432e83ab103a 0x13145448bae8067 0x22f401988a51166) (w 0xeac32e881d0a06 0x394070872e8067 0x3f405f831e826b 0x11945ea40bf818a))))))) (q (q (q (q (q (q (w 0xf9c0168a9500ea 0x124452895112e6 0xb605f80c501fa 0x31425b83a901f9) (w 0x18e45d7402d805a 0x11a423282d511ae 0x39454a8b4b16e2 0x22944a8897307ce)) (q (w 0xb445980c5018e 0x229406280c6805b 0x1162016c02d088e 0x12611380c10176) (w 0x27a416a8acf11b5 0x2afc4598647174a 0x2d744a340bf849e 0x236c1428189095a))) (q (q (w 0x199409b8647174a 0x4f439783ef026a 0x225c0cb88a5017e 0x23205fc8b3005a) (w 0x2e9410b813f03a6 0x235a046c0bf1166 0x229404680bf95c2 0x2360168897032e)) (q (w 0x225c0cb8ae11149 0x14940cd40c7805a 0xea45d28217027e 0x31c46b808d0176) (w 0xf8c0db408d9166 0x31e1fb83f907c2 0xfbc5e5802b0e5d 0x229209ec42517aa)))) (q (q (q (w 0xb444b8197017e 0x1840fe8544817f 0x2e9460387f9117a 0x12b425784bf003e) (w 0x3f402f813d092a 0x65c45287c70902 0x1dd439d87770d5a 0xcc2e385d70bd2)) (q (w 0x20743128c6d04ee 0x225c459843d011a 0x12fa09ec0bf005a 0x109c24a8329180e) (w 0x19e40cf83dd084a 0x65c45287c70902 0x1dd439d876d1242 0xcc2e385d70bd2))) (q (q (w 0x20743128c6d04ee 0x225c459843d011a 0x4f609e80bf005a 0x7c1e480af180d) (w 0x108425684af097e 0x11dc51240af892a 0x301c032834b061a 0x20740cb88a5110e)) (q (w 0x10f43d4808d0066 0x2fc01688971166 0x92416a8638833f 0x6de21184770b72) (w 0xc3419383491179 0x1cec057819f036e 0x9dc2f487750e0a 0x3bc079884f0bae))))) (q (q (q (q (w 0x4f406580e7026a 0x171c40e8197114a 0x2fc21e808d0066 0xb444b87c70902) (w 0x17044de40af9166 0xc3424a842b050a 0x1c1439d834b097e 0x9dc2f48775174a)) (q (w 0x301c63680650bae 0x112407c80f5110e 0x65c4528625015e 0x23401985c7103a) (w 0x120405f843d0f52 0x22cc01688970f8e 0x2fc4598baf005b 0x17bc07a849a811b))) (q (q (w 0xaac0e040af9662 0x4f6580841c817f 0x31220cfc80f163d 0x16ec09e41b787a2) (w 0x31a43e9842b15ee 0x4f616580e7183e 0x426308810904d5 0x195c41a83fb1059)) (q (w 0x20dc00c88328383 0x195c41a864d0ca2 0x660e0882b105a 0x14fa0e0c37708e5) (w 0x2ca445141fd8782 0x87e326889a840b 0x53c36986ad0305 0x60e108861c829f)))) (q (q (q (w 0xc62108c0b50631 0xc7e05a824b853a 0x2e60f380b900c1 0x15bc262850f0699) (w 0xd262a684d4866b 0x14ba1a6c1af0031 0x1b5c4534371874a 0x226a1bcc89b0c8e)) (q (w 0xde61bc88a10ca2 0x87e1bc821f1149 0x225a1bfc2a90031 0x18e21d2c0270c9a) (w 0x9c43d43a98c12 0xf0625789da8757 0x22821eac0e50941 0x2ca444143e18c9e))) (q (q (w 0x190c0cb43fb88a2 0xfec2f744158006 0x107632188ae87f7 0x11464528197112d) (w 0xfe222cc4ad0381 0x13ac25f445b88fe 0x7be0f7817888bf 0xd9e2ce83670b2d)) (q (w 0x2b12234c39d1589 0x2e944684473895a 0xd040f5447787f6 0xd0622482ad064e) (w 0xf9c5388a6108e5 0x5b414b44739702 0x132e56282c7094f 0x1a2a266c4ad1775)))))) (q (q (q (q (q (w 0x13461fd8477004a 0xfdc0ad802105bd 0x19a438a84e9022e 0x1b1c2d783e30e96) (w 0x2d411e8b510d7e 0x186c3e1829308ea 0x271c2ae8557125a 0xc3419388b909a2)) (q (w 0x87413a85c90bae 0x11cc449843d0c06 0x1a2c26684cb0702 0x11dc01388a10892) (w 0x8644183fb11a2 0x56e1c88393075d 0xecc0ad83ad0851 0x132c01084270bf6))) (q (q (w 0x220c3458449099a 0xfec23b80271142 0x1f0c33582108043 0x17a431187770526) (w 0x13e421e83910726 0xbf44af889306b2 0x9d42e485d71702 0x14c34480271142)) (q (w 0x1c401388a10892 0xc842108ac882b7 0x3840f5815b064e 0x1a2c301802101ca) (w 0x234423b80271142 0x86457888307f6 0x2284013864d11a5 0x8465a589d482b7)))) (q (q (q (w 0x24b4343846508d1 0xbf64858603047e 0x6740c489a90521 0x2e9415482fc8523) (w 0x6445788d10d16 0x1a2a010c3fb0042 0x2c0421342fd98d2 0xb2c4e387d3183e)) (q (w 0x228407384490d16 0xfec4688ba5004e 0x22bc010884b1106 0x2e94095868a875b) (w 0x11244578b690b02 0x2344073858b0c22 0xebc2e082fc875f 0x23440ad88af01ce))) (q (q (w 0x220c1fd83ad115e 0x9c2010c0211096 0x174c44e415b88f6 0x85424c42718baa) (w 0x134025826e85fb 0xeb62a68598809b 0xaac1d7c64d110d 0x11a632388888843)) (q (w 0x85421082db0596 0x221c35284688843 0x251c0ad44698c9a 0x108404c846902b7) (w 0xc326803488d3 0x19d201ac0e710f6 0xfec01a84690842 0x221a01ac87d0042))))) (q (q (q (q (w 0x16ec16a86431566 0x19d40b98a1b04de 0x3f2210c4a50e0e 0x111c1f380e70946) (w 0x221a234c0c30756 0x108423484738c86 0xb2c58983ae8843 0x11ca210c4211112)) (q (w 0x31a429d88890756 0x8bc06f803d00ea 0x84210800f0026 0x3e01a887910fa) (w 0x39c25e8b7d0fa5 0x108622383e7007b 0x222421083ab075d 0x3c43c887d0c8e))) (q (q (w 0x2742ce400f806a 0x48a01ac50f0a96 0x120c3dc41438286 0x145c3a443ab88fe) (w 0x191c1d180e301be 0xb0c5a043a38032 0x22321d7c2db128e 0x39c54a889b0002)) (q (w 0x16e423780ef01ea 0x5443fd8a230bb2 0x15a44fd83af035e 0x22d41658a73146a) (w 0x19340164151844e 0x841d1815113fa 0x8400c84bb0032 0xb2419b402d801e)))) (q (q (q (w 0x6be013837882a3 0x5460108151001d 0x56a113c0271135 0x6ba19bc02102a2) (w 0xb6c10a81a101ce 0x6860108151066e 0x67a19bc20f05b5 0x42c61e85970b7e)) (q (w 0x8c400785230a96 0x83c1558151005a 0x71401081a103ba 0x8400781a103ba) (w 0x42e32788b4801f 0xa5a0a8c3070021 0x2320cfc57b065a 0x2fa0d0c2a90c86))) (q (q (w 0x2dc422840bf8596 0xcb427a41c595c2 0x10bc22d42978ae2 0xc0cb85cb07be) (w 0xc1e32780208553 0xcb643480e503d5 0x21a2108c2110031 0x225a196c32d01c2)) (q (w 0x178c1b94047808e 0x926124801886e7 0x163a175c01105d5 0x11721bcc017002a) (w 0x2c743d243a38af6 0xbae00a82ea875f 0x1fb430f846506f1 0x123c1bc44218c06)))))))) (q (q (q (q (q (q (q (w 0x67c313845b891a 0xc4ef8196833f 0xc06180845688bb 0x181424680a30809) (w 0x115e2b2862c8147 0x2c82234c44f1019 0x204459488190006 0xa9c123446988d2)) (q (w 0x173c22f4473828a 0x17bc2348b3488ef 0x10641df898488d3 0x11a458a4419895e) (w 0x194436a881888f7 0x207c23d881d0c06 0x191c40884691036 0xc861908bb288f7))) (q (q (w 0x98e22682ff04c5 0x2e32234c4691035 0x40435744a58b9a 0x11a423d88108977) (w 0x11ee472801888d3 0x6ee1bb84ad0375 0xa22115c22b0031 0x39454742898a2a)) (q (w 0x4de09b80188997 0x62123c2470031 0xa9c00c42a18542 0x3160628018854f) (w 0x62127c24f0031 0x30400c40bb8176 0xabe11882ae8183 0x62122c2450031)))) (q (q (q (w 0x4fc00c42298452 0x5160a28018827f 0x52a0a4c1490031 0x243400c414b8462) (w 0x13a651a801889a3 0x62014c0290031 0x25cc00c44f59412 0x1456512801889fb)) (q (w 0x6228bca0d0031 0x8c40d6453f9422 0x3b60768018835b 0x622a2c7810031) (w 0x1b0c00c45658d7a 0x160658880188ae3 0x622c5cb910031 0x2d2c00c458f96ae))) (q (q (w 0x178e4a780188bb7 0x622ffcb950031 0x12dc00c461f92a2 0x18861188a5e896f) (w 0x6021a1c3430031 0x2cc00c41818462 0x5be0b780188167 0x12ca18ac3150031)) (q (w 0x169c00c44b38462 0xa7e118829e8b4f 0x622b4c5690031 0xa2c00c436986d2) (w 0x80610080188517 0x62017c231005d 0x2afc00c408d811a 0x18b65e580188c53))))) (q (q (q (q (w 0x62091c1230031 0x50c00c40498092 0x44608880188287 0x62083c1070031) (w 0x11cc00c41a18342 0x8c6118826288e7 0x236200cc2890031 0xa26451826386b6)) (q (w 0x1ada1adc21d16b5 0x1a0406e82b30572 0x18e2005c00b0cc2 0x940af89ff0842) (w 0x158a06ec8a70c06 0xe3c26b42b3856a 0x180215ac54d0b3a 0x170a15cc4f113b2))) (q (q (w 0x43a1c7c60b0452 0x14fc269442188d6 0xb3416c81fa88d7 0xc9c5d3834083f7) (w 0xe441c986228683 0x235c2f9862289e3 0xe34133863c8ac7 0x10a45aa857b0a3e)) (q (w 0xc9c21185bd0b72 0x11941c8876484cf 0xf9c2218a60871b 0x170e06186ca8af7) (w 0x1d2c12d85b11585 0x18063bb876b0da6 0xa9c041828b0101 0xc0c12780390a7e)))) (q (q (q (w 0x18d2041c14900e2 0x97a145c609095a 0x22ca29fc21d04ea 0x65a305c87d011e) (w 0xb9400541978006 0x16cc1f1825f04b6 0x5542f0860084b7 0xac410480968c03)) (q (w 0x8263b586010e96 0x22a231ec64d032d 0x18f440888af000e 0x141c286840d067a) (w 0x2112003c0010a02 0x1e0cb80070c9a 0x65a31ec3cb11b1 0xaec435465797f6))) (q (q (w 0x195c45d81970a1e 0x15940d088d88caf 0x269c054848b0166 0x195c26f871b1242) (w 0x10c40cb83df093a 0x1c42688b10a72 0x68621d88b0800f 0x5f408280f913d9)) (q (w 0xfdc21082ef014e 0x1a2c490837d0aa6 0x120425f88d70e6a 0x1f141e880b50c86) (w 0x2364458849f0f4e 0x8bc6388c690352 0x39c0d0886f07de 0xadc14a84ba814f)))))) (q (q (q (q (q (w 0x22c32d809b03fe 0x16cc2d583e305e6 0x24844d183f7018e 0x1cfc39a87330cee) (w 0xf442e7849f097e 0x22e0328481016a 0x1c041a58311018d 0x1cd439b85051242)) (q (w 0x12540b984bf1176 0x22c46c813d0fa6 0x173c436881b00ca 0xf4401d80e70342) (w 0x1f1424080b50f4e 0x187446b409b9162 0xb540c88643038e 0x16ec2f5840911b2))) (q (q (w 0x59c1c287d304aa 0x22c404d8bd30c22 0x26e053801301ce 0x51c2ac8a570c39) (w 0x1cd449083f705de 0x127c32184bf11ae 0x2342053c481016a 0x235c32782db042a)) (q (w 0x29c46c82cb017e 0x22c43d383d10f8a 0x15bc0848176814f 0x2364327863711a2) (w 0x9ac13786430b76 0x29c15582d511ae 0x29e458800d034e 0x260a05fc63711b1)))) (q (q (q (w 0x127c04584bf062e 0x206c2828065017e 0x22ec30881f30b76 0x19d42f58c7104de) (w 0xf4424080a70132 0x26c45887a70f8a 0x22e0d0886d01ce 0x173c360892105f1)) (q (w 0x213404588a28137 0x266a003c8c5000e 0x34c12f408b8232 0x22c12f40a782a6) (w 0x148c267408b843a 0x13a205fc2fb0a9a 0x285416d40c78b12 0x228a082c189033a))) (q (q (w 0x228a084c21f16e2 0x814450411997ae 0x117a09ec89b0c92 0x1b2402085cf092a) (w 0x94421829306fe 0x12041e8849b01ba 0x10b4445896701ea 0x2cc42f787bb0f3e)) (q (w 0x228c45381191136 0x229c36b88a5027a 0xf8206ec8a5027a 0x374451889b1652) (w 0x41e08385ee81bb 0x4664e381bf0b2d 0x92209ec21f01b9 0x73401c41538456))))) (q (q (q (q (w 0x281a0a3c14709aa 0x156c26a80371372 0x51e2de814707e2 0x6bc0b9c0271145) (w 0x29419e8021028e 0x150c17485b907ce 0x144c1b68359064a 0x11341b085270a46)) (q (w 0x29617f870d0766 0x3f20a3c0270bf9 0x29419d8059018a 0xd641b0851307ce) (w 0x1c341d9844d05fe 0x11341ff80fc82fb 0x144c1f3833b00b2 0x113417f835906c2))) (q (q (w 0x68638680a50766 0xcf40108ba50089 0x69c24288d6834f 0x68401785570042) (w 0x148c05282eb02fa 0xcf40f683610a4e 0xfa42de844d05fe 0x124a017c70d0766)) (q (w 0x125c46b40a58722 0x29411885270a46 0x156a0bec3e9005e 0x24a409d8aaf0726) (w 0x16f417f82230a66 0x5f60be802f07d2 0x130c0d0c64d17e5 0xe4417583d7034f)))) (q (q (q (w 0x5f4017870d07d2 0x8c429181a68353 0xbaa0bec17d0352 0x24a41ae8393076a) (w 0x16f422682ff0a56 0xbc38683b307d2 0x6fe01380dc8353 0x6a40be83e7035e)) (q (w 0x42401380a482fb 0xf9c017817d0b16 0x2fcc459402f87d2 0x5f62898b888213) (w 0xd6422d84650149 0x39419483210852 0x69a0d4c06b089a 0x7ac0d4821f004e))) (q (q (w 0x49422685610e1a 0x22c20d3c2ff005e 0x11942f881c1178a 0x5f41da845b06f2) (w 0x158438681eb00d6 0xe440d382ff089a 0x2e6a0e0c02f024a 0x73646888b108b6)) (q (w 0x7041ae8527028e 0x6a40d380dd00d6 0x11342b0870d03d6 0x51e17f802f024a) (w 0xd6429383250399 0x1ac0d3814706c2 0x158417f870d03d6 0x51e0178125089a))))))) (q (q (q (q (q (q (w 0xd841ab806b05d1 0xd7403984b2834f 0x1c34174886f05da 0xbc2b082ff09ea) (w 0x6a60a38523089a 0x12920e0c52d028d 0x8740aa80d70a52 0x23643e9884d14a2)) (q (w 0xa7445887e30c86 0x22ec054881b0f8a 0x111446b80dd11ea 0xca402c805b0382) (w 0x540be835d091a 0x28e427a81a900d6 0x69c1eb81250722 0x113401785610a46))) (q (q (w 0x6a60a382ff0e1a 0x148c1ae805b0889 0xbfc226806b028e 0x8243e9884e8383) (w 0x22f401988db09c2 0x11a4323864d086e 0x15ac18685c9043e 0x1afc476853e8067)) (q (w 0x1f6c0aa831901ae 0x18fc45a87d3108a 0x22cc45487bd053a 0x704019889b1022) (w 0xca402c805b04e2 0x5f41ae8465091a 0x28e4054806b002a 0x69c1eb81250722)))) (q (q (q (w 0x51c38685610a46 0x113401784f50352 0x1cc0c0403385fe 0xdec176835d0926) (w 0x69c1c8803305d2 0x4942b081470a46 0x1c34226802f09ea 0x2f7c459402f85fe)) (q (w 0x9f45d64033976e 0x2fc60640598aea 0xdaa05fc5b70c12 0x75c31b412582e2) (w 0x5f63278548828f 0x2de20d3c02f1005 0x48a0d4c0e516da 0x19ac1ad41238292))) (q (q (w 0x14bc48f892a8383 0x221457f88a2839b 0x7fe09683f483db 0xb4a102c55706f1) (w 0x259c497422383ee 0x8c6072840d110a 0x1a2c11f82c50c4d 0xeac0234255915e)) (q (w 0x160a88004808f 0x5461b683770921 0x2d4138c09b0ed9 0xa8421085fe856f) (w 0x13f430f85db05ce 0x13c40b42d3818a 0x31407280fd05d3 0xc2416942f9888e))))) (q (q (q (q (w 0xb4e09e84fd05f2 0x22c217fcbf50c6d 0xc8657083178c7e 0xbfa192cae11161) (w 0x1217fc34d05aa 0x15dc25681910a6a 0x18e42bf81f30afa 0x66c23440058c6e)) (q (w 0x22c40028bde8677 0xb6416a808d15c2 0x16ec127837f069a 0x30404185150292) (w 0xce40798426800b 0x62431b857f0afa 0xd340468321116a 0x18b4314837f054e))) (q (q (w 0x14015802900e2 0x16ec28a40058182 0x22bc2bb80298c6e 0x112c45880c10c96) (w 0x2341538189069a 0xd5e0f986368107 0x20c1b0c149049d 0xdfc1b040838182)) (q (w 0x20e060808306c3 0x20c01980c106c1 0x4f4002844b1162 0x1d1c1b48468800b) (w 0x7ac27c85010a1a 0xd861bf82488107 0x43c23883a90065 0x17fc12482a105aa)))) (q (q (q (w 0x1d2405d822b06c2 0x4f41928005027a 0x27fc6008b8a800b 0x8ae312832f1272) (w 0x21dc1dc82c50bc5 0x189411583258852 0x2344588bf706fe 0x8ae57080e50642)) (q (w 0xdfc2b8839d1259 0xe641c983588643 0xc3c239818886b3 0x23417f864b115e) (w 0x12bc2e082eb0642 0x4342148877084e 0x39411588b5099a 0xbae57088b10026))) (q (q (w 0x6f4148833717e5 0x16ec3018247011a 0xc3c11482a4837b 0x6f616d81bd074e) (w 0xd340468bf503f5 0x1804254424786fe 0xa4628085d704ee 0xa4423481370321)) (q (w 0x6f4158818905ae 0x15443e88a9048e 0xcbc199804f00b6 0x434175830d0652) (w 0x22d406384cd108a 0x39400680130456 0x4f40028ae11162 0x11a202ac2d3111a)))))) (q (q (q (q (q (w 0x6f615882910b1e 0x17040a88c0100a1 0x62401983610686 0x4de16a824f026e) (w 0x554115cbe10951 0x91e234827700ca 0x22340de830d026e 0xb54127812d0f42)) (q (w 0x16f419841378bae 0xf140fa8051012a 0x14619980e500ba 0x11a413b80650455) (w 0x1440dec14d02d6 0x4b43d081371152 0x22c42eb82d5049e 0x11a2028c88d15c2))) (q (q (w 0x140428688a90032 0x211406380328033 0xb5400c805103be 0xb4c57088b1001a) (w 0x245c09e8449000a 0x14602a80fb01f2 0x93c096813f048d 0x18da063c5010bae)) (q (w 0x15dc09681378c52 0x81c35688af030e 0x55425489870eee 0x175c2e3827700ca) (w 0x4fc0e941df8a02 0x18fc45a81df08d2 0xdfc1a682d9011a 0x21143d088a9018e)))) (q (q (q (w 0x2b8445880e508f6 0x7e450588b4818f 0x2340b8805d0c7e 0x9220b8c37f069a) (w 0x7e404a41df8b7e 0x6f402e833109ee 0x5c4127812d03be 0xd3202ec5d70f42)) (q (w 0x64457846902ca 0xccc02e85070a1a 0x14423d8845018e 0x112448b80f901f6) (w 0x22c40728055085a 0x14169888d15c2 0x17041244005827a 0x14632680048033))) (q (q (w 0x13a202ac2a70285 0x26fc1d7405d81ce 0x39c07c8324812b 0x1261bf85650092) (w 0xeb2063c69b0009 0xb6c02483910446 0x152c558893910c6 0x4f4063809d0093)) (q (w 0xfc4028808d06fe 0x50e3238898818f 0x31422382f90421 0x5940a1800482cb) (w 0x4f4028808d06fe 0xb1411f40c7818e 0x31c2b886030642 0x144046837f02ca))))) (q (q (q (q (w 0x19340464051827a 0x14941c2819a818f 0x85c0a1c4b7027e 0x66e55b8ac282e3) (w 0xdfc04e81650091 0x4f43458643011a 0x12602888d9000a 0x109a0a9c0bb02a5)) (q (w 0x39444289671292 0x39443741bd90de 0x2b8402440e181c2 0xa145fd4049827a) (w 0xdfc0468ae1054e 0x193c2bb88d083eb 0x25240fe81fa83f3 0x18dc2dc887716fa))) (q (q (w 0xd34070836f03f2 0xa9c0c4837f011a 0x43c2ff8ae10782 0x7ee0fa84ad0542) (w 0x18a40fcc1f90c6d 0x7ec0a4c0c10292 0x6241bf808d069a 0xa20fdcae1054e)) (q (w 0x7ec2be82a70312 0x18da014c0c1069a 0x3841b784a10b72 0xf0408785ff0052) (w 0xa9c0c482a1095a 0x2b841a681fb0afa 0xd340fd857d0c76 0x1aea014c2a70312)))) (q (q (q (w 0xc44171854713c6 0x28641a5820305e6 0x22ec0aa8065030a 0x18540a1846708d2) (w 0x1cdc35687830e02 0x12fc39f87350e66 0x13e431483d1025a 0xa944ec80f90f4e)) (q (w 0x17d4317864f11a2 0x10b424188c505ba 0xec1c084950b96 0x21ba0c2c1d103f2) (w 0x43c2ff81850292 0x7d425683c10fc6 0xa42238967112a 0xd3404687c50312))) (q (q (w 0xa4c1bf82a70542 0x2b8402e884d000a 0xa6028813d0092 0xe3c0c483370339) (w 0x93c0ef841b028a 0x514142405d81f2 0x2fec07c824f00ba 0x144024813d15c2)) (q (w 0x284a02ec029000a 0x2b8402e808d004a 0x4f402880490052 0x11fc2b8808c80bb) (w 0x15419640f988ea 0x5441e081891596 0x15c419085811426 0x1560b28ae1011a))))))))) (q (q (q (q (q (q (q (q (w 0x124570805d17f6 0xa4002813d00a2 0x1cd44908a02821f 0x2b840a9886e8293) (w 0xa1c26341238246 0xf041af830f06b2 0x8c44a48aaf0b72 0x340098885037a)) (q (w 0x12fa0a9c0e5099a 0x109c24a83dd0292 0x26a418741498852 0x9140a28189066e) (w 0x4c07284cd021a 0x43c014805d0246 0x616028813d0092 0x1941a382ef0691))) (q (q (w 0x16c3b2831508d2 0xf440a4830d065e 0x16e05480e50876 0x16c0de85c102a5) (w 0x15407b81850a2e 0x1334086800d0f4e 0x174091801301ca 0xa40b2889501f2)) (q (w 0x124570810f000a 0x109a002c051027a 0x1407e804f0032 0xa402e812301ca) (w 0xf2c002c13d00a2 0x16ec124401991b2 0x1260be88b08053 0x92411481450209)))) (q (q (q (w 0xf6a014c24f0052 0x1664338804f876e 0x193444640518c6a 0x16e0d0808c80ab) (w 0x17604680270009 0x169a07cc41d11a9 0x5bc2e089cd089e 0x3e4320810a820b)) (q (w 0x22c202ec05d0052 0x190c18b40f990d6 0x15444a410b806e 0x93c014810a80ab) (w 0x3b4092819c8217 0x163c0a284f91006 0xa24229800101fa 0x14206810b07e2))) (q (q (w 0x174014824f03be 0x9c04640ed8452 0x3b600280ed021b 0xd84046803301f1) (w 0x200a076c02901da 0x42c00084f9140a 0x77c002858f00ea 0x3e412780ed0056)) (q (w 0x1d6002810d0052 0x35c1ef81f1117d 0x3b642880370fce 0x190c44680ad1089) (w 0xac4013808d01da 0x17bc152842d05b6 0xfec082822908d2 0x2cc41248bab020e))))) (q (q (q (q (w 0xa4127800500ea 0x22d203ac05d0b0e 0x1d42968643062e 0x2362056c02900ba) (w 0x1d429680ad0066 0x434306802900ba 0x20c3834029800a 0x151423581d903a6)) (q (w 0x103400084f9027e 0x50c468405d800a 0xb641a6805d0092 0x1420684530052) (w 0x276415f405d87e2 0x13e428582a50aee 0x16941e8892480eb 0xdcc076c7a7015b))) (q (q (w 0xeac00287e3093a 0x2344588885109a 0x14110802906fe 0x1d41a6410587e2) (w 0x17408280010312 0xa415082a7000a 0x1d6183887c80bb 0x2ca438183d3115d)) (q (w 0x1941898aa90e3a 0x21143d088a901ae 0x2cc400283df0fb6 0x2492082c5ed09f2) (w 0x127406b866704a6 0x193c3f0410b8626 0x193c45c410b8216 0x212a04ac0950216)))) (q (q (q (w 0x4141d580950c9e 0x8841f8837f011a 0x17b427c80051662 0x2342348b2900ea) (w 0x19c014805d06fe 0x1402e85ed09f2 0x14284804880bb 0x126000804880cf)) (q (w 0x84088846900ce 0x19e0028b4d067a 0x12fc1e485230b35 0x1f8c1b985a50e66) (w 0xa942bb8b53092a 0x10bc1d5834d0312 0xa9c00288b1109a 0xfc41bf808d0542))) (q (q (w 0x12c203ac067169a 0xd342bb8b530cf6 0x13e45d68005081a 0x415282a70312) (w 0x1402e806700ea 0x15202ec0290542 0x166c5d183db005e 0xd340c4857713b2)) (q (w 0xa41bf808d054e 0xa8415285ed00ba 0x134402a40678052 0x12c41ed846d06aa) (w 0x1563388ba31312 0x1542cc84c9026d 0x6242bb8b531652 0xa9c002840d069a)))))) (q (q (q (q (q (w 0x174014837f011a 0xa415082a500ce 0x2234327889280ab 0x16a033c37f011a) (w 0x125c014805506fe 0xdfc046806716e2 0x156014805d00aa 0x16e1bf864f0119)) (q (w 0xdfc02d81e31169 0x16e01480550b0e 0x2f7a00cc0191161 0x1541bf808d0c9a) (w 0xbc43e405d8052 0x3e203ac88d00cf 0xa41bf808d00ba 0x2b41b9405d80aa))) (q (q (w 0x214444c87ab0fce 0x1f6421a83ab0c86 0x2f5c2344095881a 0x10c415e80d703e2) (w 0x22343ed88a907be 0x2dc404a88b5108a 0x16c02e8b3107f6 0xdfc046800500aa)) (q (w 0x16e04f80558052 0x41c02a80b30031 0xdfc063401980aa 0x6602d80190052) (w 0x2d3427f80490009 0xa432589368053 0x140868019169a 0x21ac046402988d2)))) (q (q (q (w 0x1da4458851d09d2 0x304002840d005a 0xb61fd8019018a 0x169402ac3730fc5) (w 0x213421782a90e22 0xfec00c80a91162 0xb6002833d005a 0x1401685030001)) (q (w 0x2232016c02908d2 0xb402dc937074a 0x314002802907f6 0xa6088833d0032) (w 0x1400c80c500b5 0x62016c019178e 0x1f426f405b978e 0x1a409f896c80bb))) (q (q (w 0x13e4031880300fb 0x1444287070002 0x136400c80bb0182 0x25602d802d0052) (w 0x1404234817117f5 0x65c04a805b0a0a 0x1f8a04fc005005a 0x137c24e809f0002)) (q (w 0x2a415487110b4a 0xb411083df0032 0x25402d80050052 0xa408e88b08053) (w 0x14016805b012a 0x1f410080628053 0xcf4286808308d2 0x6405d80c50182))))) (q (q (q (q (w 0x192c0cb405b89f2 0x1f602d8021000a 0x65c014864d1151 0x31cc0194083800a) (w 0x14001832b012b 0x11a2001c07d0106 0x193443e406980d2 0x1402d81970006)) (q (w 0x16e32687488007 0x6405d80c10006 0x2362001c005032e 0x5f41e5802108ce) (w 0x304437833d000a 0xc45d80190176 0x1f600188b10052 0x20e27c82010a15))) (q (q (w 0xaec02ac0551099 0x20c458841511b2 0x10c422e87110b4a 0x1f1445d807d110a) (w 0x30405484f90006 0x172c0148019018a 0x152001c005032e 0x2ec060886f0ad2)) (q (w 0x117438885a50862 0x65c2e580a9110a 0x6400180010f8a 0x40cb886b000a) (w 0x445880050006 0x12202ac0050006 0x82024c0050006 0x15419e804908ce)))) (q (q (q (w 0x6405d80c110de 0x1400180011176 0xc00082630052 0x645e3802d000a) (w 0x193c59488b88007 0x6659888a91662 0xa61fd864f0349 0xf7c1b28bd70081)) (q (w 0xc10e80290862 0x36a024c7ad005b 0x2f5c10e84690082 0x64001804901ae) (w 0x212a024c0290862 0x193c0248b29015e 0x148401688448093 0x32c2d284df092a))) (q (q (w 0x12244f089010e22 0xf7c00185cf016a 0x12401484310032 0x1f2200cc0490f7a) (w 0xa63de80190c86 0xb600c86411169 0x22a421883df00b9 0x117438885a5116a)) (q (w 0x173c598802d07f6 0xa400180b50032 0x190c59488d48053 0xa432780290032) (w 0x19a404581128033 0xb657080dc8053 0xb200cc5e50032 0x6600c85e5032e))))))) (q (q (q (q (q (q (w 0x7142f28ae1037d 0x645948892805b 0x64446802d0c9e 0x17e4428401996e2) (w 0xb6072801911b2 0x19344258ad1109d 0x1f4c42688450ca2 0x13345be8b69002a)) (q (w 0x12633980e50032 0x194442787eb1095 0x166202ac8450c9a 0x18fc5cb405d8a9e) (w 0xb3c2c2805d0212 0x9bc04c82c905ae 0xb3c46b405580aa 0x22c413786430592))) (q (q (w 0xf6c2378055109a 0xee44a484b51802 0x2de45be881716d2 0x394024802d0032) (w 0x19cc1ea853b0ce6 0x85c0c8402d8a76 0x23b4014404988d2 0x1294014c6bf0d8e)) (q (w 0x17dc234804102aa 0x100c1c6864f11a2 0x236426683c10cde 0xc14e84830c86) (w 0x1f8c3e280fd0152 0xb41ea88bb0bc2 0xef407280191162 0x12b43f5868a8083)))) (q (q (q (w 0x23fa02ac0191162 0x15425a80150732 0x10446b862b0806 0x39440b8019077a) (w 0x18a020c0e5084a 0x15627c81a71706 0xcc34587eb0351 0x12bc337405d8032)) (q (w 0x104072805d099a 0x300a02ecb790806 0x22c03b807902b2 0x44c08b810101fe) (w 0x19a4337840308ea 0x12bc35f86c711da 0xcc14e824b099a 0x2a401d82dd1166))) (q (q (w 0xc13a85d701fa 0x22ac3d087bd0fb6 0x1f61ea80e51152 0x303410c866311fd) (w 0x2db2041c4cd095e 0x1914457808b8fd6 0x39403e8083116a 0x3945b48c0080fb)) (q (w 0x17a457284be813f 0x193460388870882 0x2df400a8055091e 0x11d4232809f095e) (w 0xf5424a807d00ba 0x10413a85c90bae 0x1065bc8003005a 0x3940208949102d))))) (q (q (q (q (w 0x25445440418a76 0x156306830d0626 0x22d454382091151 0x5fc1b882b10566) (w 0x34432a86ed05ee 0x1542088417092a 0x22ac128839b0262 0x1c143b585a50a1a)) (q (w 0x1ddc36980d90eea 0x8742eb84390abe 0xed42cd405d84ea 0x31cc2b782830586) (w 0x2ac3de407d8a1e 0x22ac128839b029e 0x19ac36980d90a1a 0x175c21c855f0eee))) (q (q (w 0x22d204ac275043a 0x5fc1b882b300fa 0x1bb456182f71152 0x16bc1f2865500aa) (w 0x36404a813100ba 0x1dd4369874b0e0a 0x42af87770ed6 0x9441cd840d0872)) (q (w 0x9d410e85d71156 0x303202ac50d067a 0x176160850f13b2 0x12bc20085b716b1) (w 0x15bc145805c812b 0x50419a405d8586 0x2fa04fc2cd0596 0x174287807d16aa)))) (q (q (q (w 0x15bc04f86370b6e 0x27e06b886680bb 0x167430e86070549 0x1d4c0e08074815b) (w 0x21f42228469012e 0x2be42282750b92 0x152c08d81b10b45 0x345bf829f056a)) (q (w 0xa4c057833d0672 0x1ef415182a506fe 0x22a42bc81f30aba 0x2be18681dd0ae6) (w 0x14042ec844510f9 0x15cc45481f3015e 0x3ac13740af83ba 0x3c19e83390167))) (q (q (w 0x7dc0f98227015e 0x77445785730af2 0x2fe4af8c0c8177 0x16f423683b30646) (w 0x107c21340c18a32 0x186c18683910bf6 0x15742ab82fb012e 0x13340af89c7181a)) (q (w 0xac415e88b50c06 0x89c01380050ada 0x32c48b874d0d9a 0x138a002c87d004e) (w 0xaf42d888b510ae 0x1412c825f0562 0x1b340aa82770bae 0x28c16340058e9a)))))) (q (q (q (q (q (w 0x28e19483e71702 0x23f406b8aa30da1 0x8540e740c5893a 0x12b42578378818f) (w 0x366292892681a3 0x4b427c84410399 0x152c26a81810e0e 0x275405480d90122)) (q (w 0x9c3a184470ce6 0x1d24001801910de 0x1cbc17382ed03d6 0x376298846881b3) (w 0x7ac32386d70e79 0x1d92075c7490e5e 0x3641c480eb15c2 0xdd41b7872f06f6))) (q (q (w 0x3ae32383ca81b3 0xe3207fc65102f9 0x2a340014105876e 0x42e2eb8510820f) (w 0x99a086c36d0365 0x11342b0410f895e 0x46e2eb853e8223 0xd6a08ec2cd066d)) (q (w 0x11241a041238b9e 0x4de2e784ea824b 0xea209fc5d706e1 0xb7400541418312) (w 0x50e10984688017 0x11a209cc13908d1 0x85c23441458416 0x53e29284688293)))) (q (q (q (w 0x11a20a9c52b08d1 0x147c23441598a36 0x5be106846882cb 0x11a2039c07308d1) (w 0x1b4234406f80de 0x5860b0846880db 0x11a20b1c16308d1 0x5a4234416b82d6)) (q (w 0x4ee09d846882d3 0x11a20b8c18f08d1 0x59c234417d831a 0x5fe0c9846882cf) (w 0x11a20c0c19108d1 0x65423441858332 0x5d60bd8174831b 0x52a0bbc17b02ed))) (q (q (w 0x5ec29a414b82f6 0x133c0e3814a82f7 0x5240c2418f89a6 0x1124039835c8323) (w 0x1cc06e835c8327 0x3de07b833a832b 0x6663bb866b1319 0x6862ae89a9028d)) (q (w 0x29120d2c2cb02b5 0x16c06c41a78596 0x36615e810a80b7 0x6a602d801910dd) (w 0x63c0a5859309a9 0x136a0d8c149042a 0x4ec0c641b38b8e 0x3a40d4418d8286))))) (q (q (q (q (w 0x59c0d441bd80de 0x13dc0ba8158837f 0x2d642b785b709de 0x50c0b7819c8383) (w 0x3422683008287 0x1cc06e835e82df 0x74e13a8002838b 0x1bc07e80c31119)) (q (w 0x1a402041d981ce 0xf9c25e81d903bf 0x2ce0b380b283b3 0x10140168971078d) (w 0x39c5b482191692 0x6a2016c3e7108a 0x36442241e3817a 0xd7206cc0cb01ce))) (q (q (w 0xc9c22480710606 0x21a20f5cbf70a32 0x7ac08f84610182 0x112419382ad17ee) (w 0x300447980328183 0xc0c08f842910ee 0x18940e2819507ae 0x48c3de41958892)) (q (w 0x1b0431f860b0526 0xaf40ca856d0d9a 0x304454833d04ea 0x3520cac02f111a) (w 0x279421383f30766 0x148c0ca884501ce 0x22ba06ac4490c4a 0x5da0cac64b00ba)))) (q (q (q (w 0x8bc074826b05a2 0x1cc03581a9055a 0x1ae07380fd00e2 0x1772038c053017d) (w 0xa2c31c855d0562 0x2114281827702aa 0xc9c06580e71152 0x13342568609061a)) (q (w 0x6445841c580a6 0xb1c2538c0c83d7 0x170c08f41f1899a 0x20e09080830432) (w 0x63a0fac3e70d0e 0x1d2c3378ac30982 0x92c08f86bf16d2 0x22cc54a80a90186))) (q (q (w 0x226c1f381bb03ea 0x10b400c88b10502 0x141419e84d90f7a 0xf1c0fa8a94831f) (w 0x63c186881701ca 0xa0444d81bb07ce 0x10b419e84d90032 0x63c01e8844831f)) (q (w 0x64140889b07ce 0xf6216833d09b2 0x22cc48584190431 0x63e1f38293053a) (w 0x67e457819f0089 0xf445481f980ba 0x6445882811136 0x22ca01ec42d067a)))))))) (q (q (q (q (q (q (w 0x19a0fdc227032a 0x2404b403d807a 0x1664422855d094a 0x100c1c882870fa6) (w 0xc34606866f0a9a 0x47c5be881716d2 0x2a5405480c3078e 0x22a4017817b0376)) (q (w 0x9e42f2803d09f2 0x10b43de818f07ce 0x2621681f91166 0xf5410c83c70809) (w 0x5ea0c7c3e716ea 0x63c041857b08c6 0xf421683e70012 0x3bc54a40098bca))) (q (q (w 0x16e42dd860918d2 0x226c0178084807b 0x2600181eb0012 0x20e59881951161) (w 0x492042c3910c45 0x1742f9839709e2 0x43c60680831166 0x238c21f887d038a)) (q (w 0x22342168b311162 0x16b43f640838012 0x87413b8503000a 0x22bc35580b8800b) (w 0x22cc18f864b0d8a 0x21f428185c7000a 0xc05a827702aa 0x1b34360831e800b)))) (q (q (q (w 0x32c343811b1166 0x1f6a05cc1f1181a 0x71400180b9000a 0x16454815510fa) (w 0x16ec310835702ed 0xb2c3e98c6900d6 0x1442280e70006 0x10b4471843f10fa)) (q (w 0x20c004888d0f7a 0x1bc625400583d6 0x38c0b387d28013 0x22c4113810880d7) (w 0xbc14040838032 0x64458889b11c6 0xbf407281f08173 0xb2c0c482cd02f2))) (q (q (w 0xca40bc410980ba 0xa346068b3712be 0x6b414282af095a 0x42416d86a50386) (w 0x3745d681850676 0x52402e800300e6 0x5ee5be81788213 0x6b40bd814f0309)) (q (w 0xf9c0a482db0d4a 0x21f421f888d03b2 0x10b405c80050212 0x64458800300ba) (w 0x4e40208748838b 0x624166817b0302 0xf9c0a4853b038a 0x21f421f888d03b2))))) (q (q (q (q (w 0x1400c88b10212 0x71602e842d0172 0x47c0eccb0b102d 0xf9c0e2806f00d2) (w 0x42443e843f111a 0x22c4002842d00ba 0x1120e2c0b90032 0x22345b48339031e)) (q (w 0x6a421f83ef0bf6 0x1bc034887d023e 0x22c4002842d00e6 0x71445780b90032) (w 0x5941938070831f 0x67c446843f10fa 0x22c4002842d16ea 0x63c0e280b90032))) (q (q (w 0xc9c08780be80e3 0x223421f887d02ca 0x10b403883e707da 0x2e400c88b1000a) (w 0x1144584071831e 0x54c0c240bf8032 0x2b8c4e3814503e6 0x10fc43e80bf0312)) (q (w 0x1c400c88b1111a 0x140e288af031e 0x71445780bf16ca 0x140fa8044800b) (w 0x22c405c81c5115e 0x2752002c42d0032 0x2fdc45840718612 0x2e600288b50032)))) (q (q (q (w 0x22c419e800f0065 0x2e42c380050032 0x344b88040817f 0x3004202414587ce) (w 0x2da40a283c7031f 0x10fc44683e709e6 0x10b407380bf10fa 0x2fe00c88b1000a)) (q (w 0x10b408f818f1841 0x63e1e383e7000a 0x63c25582190065 0x10fc4468005085a) (w 0x63e00c88b110fa 0x22341f3842d0945 0x67e00c88b1087e 0x63c0cf811f16d1))) (q (q (w 0x21f421f888d07ce 0x63e21680191162 0x101c29d83090351 0x10fc44683c707ce) (w 0x63c21680191162 0x3643ed418f90fa 0x67e1f38b7881b3 0x67c25a83c30d39)) (q (w 0x77a0cfc54b013a 0x67a0e2c00d07ce 0x22340c780330fd6 0x14216887d087e) (w 0x63e00c88b10172 0x22c400280c11169 0x22d2060c18f0032 0xc05c800501aa)))))) (q (q (q (q (w 0x1f6c0c780191162 0x63c29180b881ab 0x66e0cd856c83bf 0x534096810707f9) (w 0xc0a481850676 0x16520f5c0191162 0x152c181830b015e 0x13040198091011e)) (q (w 0x1d40f585030336 0x211405c8005005e 0x644588003017e 0x304454818f067a) (w 0x1d60ef80d5061a 0x66c26080910065 0x1d403983510a06 0x2fc42280b9000a))) (q (q (w 0x63c00c88b10006 0x35418680c11152 0x1d415e87da80eb 0x1445a80bf108a) (w 0x1d4113803280eb 0x1600280191162 0x30d40c2822d0285 0xbec29185a880eb)) (q (w 0x2e61de8c44815f 0xba205fc3e703b1 0x7540c2404b8096 0x672060c26f04da) (w 0x75c116826f02c2 0x89c5fc40d5844a 0x50e00c88b1081a 0x63e0b481590309)))) (q (q (q (w 0x50c45a840d03f5 0x19a0cdc0191162 0x444685d51442 0x272a033c0191162) (w 0x32c07a8413007a 0xcec037805a83ab 0x35463481c3045e 0x56c035831303aa)) (q (w 0x192c42288af0292 0x26743b5852f0abe 0x140451087510e96 0x1754002802f10fa) (w 0x22c420682271166 0xc0a188b50032 0x179c11c405b9152 0x3d463441d58e2e))) (q (q (w 0x5bc3f741d7807a 0x113404180fd01ba 0x5be03583c700e6 0x16ec0a68a2700cd) (w 0x22d41658c690fa6 0x1dac3a585030286 0x14001827909c2 0x22cc2e2819b1152)) (q (w 0x64458840d044e 0x21f402a8bf283b3 0x32c0ec8845005e 0xc2818001111a) (w 0x89c459819b1152 0x15600c88b1081a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,52),(2,786521),(3,74957828417530803249389599),(4,972894627567804456),(5,2150148362716445149295238034014212),(7,1139511319159767112),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,249),(13,1116958684795887703),(14,89464347826474012186419205),(15,1135026966690889852),(16,16107044936),(18,17114833087),(19,2072663),(20,420608613493348021617515125740529206403092),(22,9335025397028340105270),(23,1745097),(24,13221855373),(25,17047715961),(26,139104396042448),(27,139649050722388),(30,9408974522701175234743),(31,138546586066974),(32,65289927318523849020072068),(33,9297839136966555172918),(34,138546586198112),(35,138552692973661),(36,1085458780668362792),(37,972895731307323527),(38,104465886683271),(39,122609573920968),(40,631424986791672484518025560240),(41,1148538315999994054),(42,52782396940311),(44,1148550411701575881),(45,574473699322213008539791319078),(46,140203907670112),(48,132504910110896),(49,1080990367828877417),(51,108202919607636519776084006),(52,9195020328),(53,140200014569512),(54,110510113611816),(55,9195003944),(56,972895731307413637),(57,13490004008),(58,72846340889406145347780648),(62,1148550411634524360),(65,16107880544),(66,1139540462124245180),(69,5152358509833411542635714327494806),(70,16912449588),(71,139104395796668),(72,1139543212044132548),(73,1144045712428351662),(74,9408924972660920344783),(75,108202919607636518030991401),(76,12819292332),(77,1032469801304868081667202785300),(78,16980517041),(79,1022566885453503851782761398303),(80,8376890210369236453171560085528607),(81,76472749417889753648931015),(82,138553297944785),(83,767558489734897463723628421127),(85,51177732271744540592822693277680771078),(86,9335137998565172445372),(87,1085486271211053192),(88,140204713058505),(89,968378385771323432),(91,1139538263839187145),(92,1035950523265114279),(93,626469901756309963631194144864),(95,69521204589672051367919750),(96,70124449793667727749087272),(98,240186664045588888474223894542),(99,8892393596405767504012),(100,140200013783063),(104,1148549861341847756),(106,1148518521837371432),(108,93699683800198826989191221),(109,2089306092919866334079714331009046),(110,132506789158952),(112,1117010915222388856),(116,118209782268051),(117,136347965464663),(118,849301824778242454126999568457),(120,17114259603),(123,1044931881580273704),(124,139654620749944),(127,136347025940567),(130,1117015317967151224),(131,6443147285),(132,77077913303971868393078824),(133,11437526295343385714710),(134,1085494518420775117),(135,9408879927867479810249),(136,117112082866309),(138,1148550411030290604),(140,77078356138432274840223933),(141,11437526291494960676886),(142,140203907317935),(143,118207634505824),(144,17114833118),(145,93090424327065744735379485),(146,8855477605105967636676),(147,1134975280717570057),(148,9298140916629932490885),(149,140204713033911),(153,19948899517284195091136516),(154,1135025313731870844),(155,874014987433613924766583267357),(156,95118829854760),(157,11611185192),(158,1753174),(159,299612924825278217823925477414),(160,140202632503468),(161,8523612247),(162,972895731307700359),(163,1148555359906357420),(164,16174686248),(165,774709854475821097),(167,16175145000),(168,14832795855),(169,15638011944),(171,2150190453584585897409895756611588),(172,132506789404712),(173,1085493966785708215),(174,2454429081983027260147209089753119),(175,140204712779966),(176,100617059360808),(177,96218475716648),(178,128108608430120),(179,100616522227752),(180,127005875298344),(181,127004801294376),(182,1076479072627450006),(183,631418941166337622157617266728),(184,128104178720808),(185,139104865665144),(186,819750800901324841),(187,1035923583015108649),(189,69521204589670400892715175),(190,128104313167912),(191,1044931881714614312),(192,792724804889280552),(193,9335178533710866284751),(194,1044931881714384936),(196,17114325164),(197,1148555360108077246),(198,8892375573760450822184),(199,8892371075659052679208),(200,1085495064686297128),(201,8560257634635324358696),(202,1148544906962083936),(203,8322211925),(204,113945538413550667991261220),(205,15502934103),(206,12483674284),(207,628950013407376351952511869063),(208,1148518521971769455),(209,9335137995815655211208),(210,1148550411567202487),(211,140203705950374),(212,9798992004),(213,72846562326915467196104877),(214,138551150108725),(215,16980295801),(216,8892348564807808483381),(217,102763159193688867495641107),(218,140203907670182),(219,812120101421584147896101838865),(220,140204511576247),(221,9408875425917187055816),(222,7932924201695576113192),(223,824250550828695592),(224,631422266339571391641284886662),(226,972895731307307048),(230,36573843362456871457030164),(233,8120639543),(234,103065390707123924634992660),(235,9408974522700973662386),(236,824241201624047657),(237,130869429986006400537894943),(238,16980091054),(240,299612924825390811113144623135),(241,117107988676740),(242,999917328870744247),(243,132504910110884),(244,1085497268139057319),(246,6937198167393267421107041015103510),(247,1035932929870848134),(255,1139543210030759973),(258,1139542663026655438),(268,1139532216055480416),(271,14362288214),(275,16980295776),(281,76473450484245894215999664),(282,116011228913830),(283,127558517137613),(289,8892402629995449065648),(294,9371981927318366920809),(298,626473226892794384900704272496),(299,8376907544552654404374835960995895),(301,17979519752925893938920176139958621337340605258167018982785028),(304,767558491468895913001538101270),(306,9408888943310924046503),(308,9408911456361728368806),(312,933434598162037659675272847380),(317,7859114700806403817619),(318,140203907727537),(319,122060220833990),(320,136352864346199),(322,140203907596460),(325,140203706245335),(331,8892375605649576943782),(333,93091900048575593386975273),(338,16174760113),(342,127008023060627),(347,933434598162037659675272847389),(348,596759038582150064513020723366),(349,1148550411701772471),(352,132506655056079),(353,140203907670193),(367,2804229396311381688324),(368,262474421489161483201370275844),(369,32039670540121858879045636),(370,7261870192367526728186649626689543),(378,70126220901799928511668391),(382,1085495067304075437),(396,11363739317949035880468),(397,140204713058535),(398,12027664488512367419398),(399,93091900341327161687711773),(412,1035941177416278150),(413,1044931881580167208),(415,1139538264241840329),(418,2150098843603716459575852614696964),(435,628946386445513125418316988590),(444,131956026753228),(446,139104395952301),(449,1148520721599004838),(451,8892393607403165769904),(459,139101979844796),(464,1148538315932745878),(465,1148557008704299215),(472,1080995317645164711),(476,17047478477),(477,1135043454063018081),(480,9408956492909435781240),(483,117107988676704),(486,386578382959305066761281567924922548912145),(506,1139543210030760100),(507,12544200349672429617172),(519,1085495618804056136),(521,12617996333166656798742),(524,9408979007059281985743),(537,124807321936022),(552,138552828133500),(555,4259615216634865371870020713575019373090258988),(556,1148549861811642583),(557,1139542661952872654),(561,1148557009375387855),(563,140203907670151),(571,16118796223202414948826817560723234845),(572,130870610820823696716103700),(574,874017103607254634468232208422),(579,139104396042404),(588,8892375591354986004653),(604,1116958684795871317),(606,8486470664937690030214),(613,1040449725718405255),(614,1148538315999994006),(622,1116992771199787031),(624,113643491678315167663718441),(627,140204712902876),(630,1116958684124471319),(633,122060220833975),(663,13872496536165005320245),(667,8117526774611486638166),(669,118211795378312),(670,136355549012088),(672,1143983580289343509),(673,117111881113734),(687,113643491687314119574593577),(689,77078171648469690242531448),(691,1022569908321500267456127115302),(694,11437445230550093045801),(705,933434598162037657476048125972),(712,1022588948940079709260549382217),(719,1139548157296091301),(720,8597155632980245651604),(722,3383639),(730,1144046804959764569),(751,9372031484513433788581),(757,100616992293014),(761,140204712976573),(775,52782397054999),(777,70125851971419304699134088),(784,116558232870965),(787,140204712976604),(789,9335169515514951745656),(798,1144050652847808599),(809,9298194951023394496617),(812,1769950938648330244),(816,1823994134176776196),(820,3514653),(821,3547445),(822,139104395796541),(823,119861063303365),(824,14967029965),(826,127005875339414),(835,17114833103),(837,139654621692001),(838,2352987313126665153439487945244684),(840,3547421),(841,3383583),(849,77078356133929224565670055),(850,140204713058493),(854,3547433),(857,140204713058480),(859,1819512527466643500),(864,3416373),(868,140204712902846),(873,3547447),(875,17114833137),(897,3481929),(898,3514697),(906,3514709),(925,3514721),(932,80273342496864),(933,3383655),(935,389300641935232441916208542080267184160785),(946,1117012568181407864),(959,113945538413550667857018900),(964,3383679),(1001,140200014823574),(1013,139104395944149),(1014,140204712763580),(1017,1022571721747150195846537592854),(1020,1148550411634450633),(1072,140200484135007),(1073,1139540462325563580),(1077,1144050653183541345),(1079,1116972980930379896),(1142,3383607),(1145,139105000104156),(1146,136354877857879),(1148,9335115471769868869780),(1150,93694961032856553415680031),(1151,140204713017564),(1157,140204712886460),(1168,3416405),(1180,139104395952316),(1181,139104060145843),(1188,968384434159108228),(1199,8560262140434176327816),(1213,103367622126017478889357334),(1218,140204713033950),(1220,122610379309262),(1230,3514711),(1231,124523196739434889154707524),(1233,102762273731957281459183645),(1236,140204578291884),(1251,140204713033918),(1256,841875393615923736397451247669),(1258,972895731307806868),(1260,1085498367650930864),(1266,972895730301067411),(1267,2393611563733162676467502080507924),(1279,139105000104124),(1287,99139185693987379016704008),(1313,102763306749625409194074141),(1320,1116992766971650089),(1322,1135007169977704471),(1333,108203214796074095909396553),(1338,108203214755541697383784486),(1344,9408924972660920287408),(1347,1148550411634589886),(1349,108312969494662),(1359,7969961829224622252167),(1366,12987449133546267705432),(1367,9150670547930928717944),(1377,108202698242201285109932073),(1384,1148557009375371469),(1390,9408924972110828871878),(1393,9408979020254427988142),(1398,1085495067505434800),(1415,140204713058492),(1431,19608465930102068645621777045601361942),(1435,118210252169394),(1441,124523196739434889154707464),(1443,3088695),(1444,990910679573217413),(1452,1148555360108077278),(1460,972895731106570390),(1465,972894631594926228),(1466,9408879927867479834831),(1472,1139528917520589001),(1475,1148550411030487230),(1484,139650191532151),(1485,1135043453593198689),(1490,138554572218465),(1494,9408924972659309617328),(1500,140204511731887),(1503,100616455241875),(1528,113945538413550667857018916),(1534,119311306784854),(1539,1135017065582436433),(1542,119860593524832),(1545,999917878961954963),(1551,118211661512887),(1565,118210252169382),(1570,1035941177416278183),(1580,9408924972109151125670),(1588,140200014921878),(1592,100617260728470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22c420682270089 0x3d401e40458032 0x2234033855d0c6e 0x1dac3a585030002) (w 0x7640a188b50596 0x1b4c02a8261108a 0x171400284e10eee 0x9e420682271166)) (q (w 0x1754001819b1152 0x9a201ec0191162 0x104c3f984950aba 0x8d4088887d0626) (w 0x37c3a4803d029a 0x211416581d901c6 0x1b4c2d2805504c2 0x43bb876b111a))) (q (q (w 0x1413c850309c2 0x89c45985c50baa 0x22d400c88b1081a 0x66c45480030286) (w 0x6442d08180807b 0x192c45780f50292 0xf1c06f874900de 0xb2c03587d3046a)) (q (w 0x22d420682271166 0x4446803d0286 0x104a02ac0191162 0x974158825710c2) (w 0x74c0a188b50baa 0x16943bb86d3043a 0x64458852f0ed6 0x22a41898003000a)))) (q (q (q (w 0x21f430780678336 0x223402a8845005e 0x53400c88b10002 0x22bc039819080ab) (w 0x13e428084fb10fa 0x64458814d00aa 0x15601e819b1152 0x290c14e80b503a9)) (q (w 0xcec1ef87bd025a 0x22bc0178149111a 0x22cc00284f909f6 0x103400c88b1044e) (w 0x1cc0cd88a90006 0x4b45f840df807a 0x74c10e852f053a 0x37442287bd0676))) (q (q (w 0x2234041816f0292 0x21f403980df0002 0x89c45985c5000a 0x22d400c88b1081a) (w 0xf40cd80030286 0x1d2c53a823a8107 0x17a43bb876b0cd6 0x16c0e181a081bf)) (q (w 0x2114165815b02c2 0xcec09680df04ea 0x17142ea8005030a 0x4446831300aa) (w 0x66c45480830a02 0x22d401e87bd053a 0x89c45980030286 0x620680191162))))) (q (q (q (q (w 0x19a02ac03d029d 0x6a4078884501ae 0x154000806900de 0xf40a188b50fb6) (w 0x66c45480830a02 0x22bc0a480191162 0x212000c03d008a 0x30342a885950232)) (q (w 0x180c5ac856f095a 0x1194606403d8746 0x21f419f86270242 0xf44578507098a) (w 0x65445982270746 0xd4c211403d89f2 0x153c26b859d069e 0xfb425681410276))) (q (q (w 0x5240308c0d008b 0x22bc28184f900b2 0x22a4280887d09f6 0x444d4055807a) (w 0xf401a80328003 0xca02cc5031152 0x1640a4859d0a96 0x154000405989f2)) (q (w 0x64a02cc05900ab 0x152c04785970176 0x161c113814909f2 0x19e262809080b7) (w 0x16342b981dd0c39 0x15402d80328107 0xf4033803280b7 0x16e02d85031152)))) (q (q (q (w 0x23cc232811f0851 0xcc11386050606 0xd3c1eb83d9181a 0x15402c805b06a6) (w 0x3034302808280ab 0x152c16082370b2e 0x13140198227006a 0x14040a488a9007a)) (q (w 0x13e402a887d0a1a 0x22a401e88b4806b 0xd445784fb0c8a 0x1fb42568c0c806b) (w 0xf62f983a30242 0x32c0858b470a5d 0x6e421582b1108a 0x89c30180050d92))) (q (q (w 0x1663f68c0c80ab 0x191445a803d044d 0xf6457864b1166 0x1541f381511215) (w 0x6244c282ab077e 0x89c001815f095e 0x192c4598645116a 0x16402ac035115e)) (q (w 0x22cc113803d08b2 0x22bc32288b50c96 0x864223840480b3 0x2a405a888d07ce) (w 0x164149823d0f7a 0x87429787770cd6 0xc2e4800504ea 0x22bc32588b3044e)))))) (q (q (q (q (q (w 0x30ea02ac055006a 0x2114165812b0d46 0x192c459822700aa 0xf44578645116a) (w 0x1561da8386807b 0x218a02cc17d0bbd 0x9b40b38169097a 0x154c063893b073e)) (q (w 0x52416d809906fa 0x111c016405b81ce 0xee4622842a805b 0x218c0a885b904da) (w 0x24e40d189ff1276 0x3c19e802d0a96 0x89c2c3825101ce 0x160c1cb81fe80cf))) (q (q (w 0x144468863016a 0x1ef449c84750a96 0x86406c8b688107 0x24e40018227088e) (w 0xc04189ff0b72 0x1894033884503a6 0x211429787770da6 0xd4002862500ce)) (q (w 0x22d2033c003007a 0x19e01e8067161e 0x1540c183b704fd 0x101430c86170432) (w 0x2a444683e7088e 0x1ddc33583190246 0x89c00281d30a5e 0x83c3de82930006)))) (q (q (q (w 0x1dfc2af408383ba 0x30ec10d816104f2 0xb244468c71020e 0x211401680e7001e) (w 0x17242c380050106 0xaac0ee82930006 0x89c35288b50ba2 0xb601e803500ce)) (q (w 0x984037814d0091 0x874065811f04be 0x71405f40498006 0x2dcc60640678212) (w 0xf9c22384cd16d2 0x20c083888c8107 0x8ec054812d0092 0x1ddc369866b0632))) (q (q (w 0x140e9821d0a5e 0x17445485d30b8a 0x1352024c0030526 0x8f4083888d0cde) (w 0x142f487770cd6 0xb2c21980030ba6 0xcea041cc690436 0x1d240378085829e)) (q (w 0x72c041827900d6 0x67425684af0386 0x8b45dc81b9054a 0x3c40738c690b76) (w 0x17140018049108a 0x22cc149805d1152 0x4c400e81cc8093 0x5542b6829b0016))))) (q (q (q (q (w 0x1ab43698275043a 0x34c29787770cd6 0x111c3ed8067019a 0x32c3de831f111a) (w 0x103402e88a91156 0x1429787770cd6 0xac40a482da803b 0x1b4c00e810b04c2)) (q (w 0x1429782750eee 0xc02e88a90ba6 0x140d28844800b 0x402e88b30092) (w 0xf401a802d0066 0x9e413884e08003 0x4e419d40058b92 0xe8200ec2850292))) (q (q (w 0xfb40f280e70672 0x1a940d2402d895a 0x153412184d4806b 0x12616580b2807b) (w 0x6cc14c82f30265 0x1db4490809b07ee 0x2d42978275039a 0xec4388653011a)) (q (w 0x221c3e38047087a 0xfc42288049109e 0xa2c14b82b880bb 0x1742b7815902d6) (w 0x1761f884510292 0x213c2d7834504b5 0x4c40d289a30366 0xa5436989210e96)))) (q (q (q (w 0x1dac2c182930532 0x157c00287770eda 0x174c00180b504f2 0x1742868467117a) (w 0x10f44648871110e 0x1f1c1f88047032e 0x13941b1831c80bb 0x16bc0ab82df0dee)) (q (w 0x268c1fb81b30cb2 0x160c490874b0262 0xa6414a876d0ed6 0x2d413c800509c2) (w 0x140c2e985c7087a 0x21c423388bd011a 0xcf40cb803b1192 0xa1402b818c8077))) (q (q (w 0x18400a84ad0742 0x52406e806d175a 0x1f1c02e89490076 0x19341f88451008e) (w 0x3400980010dae 0x10dc0e2821e8077 0x111c0bd4057885a 0x61202ec3e702c6)) (q (w 0x1364024805d00d2 0x53424e809e8093 0x1dac03481850fca 0x61202ec2750a5e) (w 0x213c1658167009a 0x225c024813d00ba 0x221c0a4808d0a02 0x193444b8057005e))))))) (q (q (q (q (q (q (w 0x119c45e4049829e 0x1f4a024c64d0092 0x213c021876b0b22 0x174c001815d0abe) (w 0xc4c24e84410a06 0x6c42cc4043827a 0x100c260855d014a 0xc3456180970a9a)) (q (w 0x1d2c42780150cde 0x5140dd8b69084e 0x157c22380e50ed6 0x110402183e70006) (w 0x34009802f110e 0x22f428185d3112e 0xec024803f08ce 0x3600086d70c9a))) (q (q (w 0xc4c2b380c912f5 0x284427802f110e 0x1dac2d28503093a 0x172421b827909c2) (w 0xbc03e40138fca 0x225c0018013117a 0x432686d7027a 0x1fe4145801e8027)) (q (w 0xbc443403b8ade 0x982021c897007f 0x213c05f86d30196 0x157c25e84470eee) (w 0x174c19e800304f2 0x4340084049917a 0xf9c223813516ea 0x2da4086801e809b)))) (q (q (q (w 0xa2c02683e7088e 0x225c02180490ade 0x10c220803e8087 0x1b5c32688970026) (w 0x5da009c00d0002 0x16ec5dc86370ade 0xb2c61d80e718d2 0x7c28789d8807f)) (q (w 0xa2c1618a87095e 0x10e1f884510ade 0x10c16681750369 0x10e1f88451007e) (w 0x221c0968127030d 0x12bc00f8061007a 0xa2c31b863b0b6e 0x16bc4e8403d84fa))) (q (q (w 0xac401e855d09c6 0x4fc35689210e96 0x5543bb876d0ed6 0x10c45e850309c2) (w 0x9e401f884f0bae 0x11442e3843d0006 0x1b5c326801307e2 0x194a009c00d0002)) (q (w 0x6b408e403d805e 0x5c429d80508087 0x18c4319859701ba 0x1092024c14905b6) (w 0x2aa026c447026a 0x1b3404480870d82 0x13409e88fd018a 0x4e40d483eb0092))))) (q (q (q (q (w 0x2324438812d038e 0x62415887c70fca 0xb2c42782750f52 0x25ea024c14905b6) (w 0xf44ce81c1061a 0x127447e81e10da2 0x9d43f2843714aa 0x5640f74051909e)) (q (w 0x134037801d0302 0x10c028821f07ce 0xb2c158864d0292 0x73c1ca8598803b) (w 0x374027404d8aaa 0x1342a785970b32 0x624024801d0c66 0x524001800d05b6))) (q (q (w 0x1b5c000864d0026 0x111c09a80be803b 0x1c141a58313043e 0x3c4427852f0eea) (w 0x17c03781a9180e 0x19344438441117a 0xbbc2b3899e8093 0x30c01c849d0626)) (q (w 0x12f40d48c07027a 0x6040a6817901e2 0x22f444384410092 0x1f9427c815901ba) (w 0xe632681490086 0x1cc2b7803d0091 0x72401c833b0b2e 0x1360a4864d0396)))) (q (q (q (w 0x1bc079827b0351 0x352027c33b01ee 0x30c0bc840b01ea 0xc41cf807f0302) (w 0x37401c80490102 0xa3402784f902b2 0x10c026819d051e 0x66429740318292)) (q (w 0x1104427803984ea 0x3740be88870706 0x13609685c909f2 0x102a01cc5c90071) (w 0x15d407a80ef1312 0x4540a380d51516 0x13e07882bb097a 0x13c02481790309))) (q (q (w 0xf4149819d009a 0x52402189a90316 0xc01881c30312 0x1b5c00e800d0026) (w 0x7601780010c9a 0x301c0398449015d 0x213c13a8137097e 0x12bc1498b37003e)) (q (w 0xb6c1468495095a 0x10c0c4819d050a 0xc60a487c7087a 0x61400f802d02f1) (w 0x1cc5d6803b0932 0x732016c14901ba 0x7bc4278181025a 0x70c042403b8596)))))) (q (q (q (q (q (w 0x2d421e803b05b6 0x10c01686530f8e 0x53c0bf403b8292 0x213c0bc81cd025a) (w 0xec03781a901e2 0x1f1c05a843d0ca6 0xb60a48043005a 0x6ac00f84af0381)) (q (w 0x56415d89d90516 0x11c018802d0ade 0x10c00e889708a2 0x3400981490006) (w 0x36000864d0dae 0x4e49c808f0345 0xfc400ec54b0466 0x121a00fc14902b2))) (q (q (w 0x304a00fc01f006e 0x6f40d489e50172 0xb6034806f01f6 0x7742f5805900b5) (w 0x167a018c0e702c2 0x6042dd809905aa 0xb4018826d1876 0x52400780e7067a)) (q (w 0xa4c17783f4801f 0x1db4490809b07ee 0x9340e6852f025a 0xd9a016c2750b6a) (w 0x1cc0c2854b03d2 0x1504240802d01ba 0xc63e481490006 0x53400480cb0235)))) (q (q (q (w 0x111c29d81810352 0xf4450789d48013 0x1bc0d487ab017a 0x1b4c382800900be) (w 0x222429787770eea 0x111c0e2802f049a 0x214401880371132 0x16d40a4801f001e)) (q (w 0x4bc00540098006 0xe406680a70046 0xb6c14987e70632 0x8745cc8279119a) (w 0x984158800310a2 0x1ddc09f86d30cd6 0x22fc12684e102aa 0x226404e8487005e))) (q (q (w 0x2e6413c85c9006e 0x1f22005c00310a2 0xb2007c2930246 0x23c49c84750a82) (w 0x19ac00783f10026 0x14bc3bb800304f2 0x24005800310a2 0x16d401981af004e)) (q (w 0x43238651001a 0x22fc04e801c801f 0xfc400784f90a06 0x2401385b50016) (w 0x19440068033035e 0x72005c0010c8e 0xfd2007c09d0a1e 0xa4c0968863072e))))) (q (q (q (q (w 0x22fc27080050b06 0x120405a854b001e 0x9e42e485b507e2 0x111c04584f2800b) (w 0x1f24002889907ce 0xc004800b01ce 0x432381af0ca2 0x952002c00d0066)) (q (w 0x262f986030fda 0x9d42978475056d 0x212c30d87c30526 0xde461d85570fda) (w 0x2b8c256806303e6 0x940908009138e 0x84220833d0bca 0x23545d281af0c06))) (q (q (w 0x1400183f10c8e 0x2e9434380010ca2 0x1944323800511aa 0x81447f40098002) (w 0x1a1c090845b095a 0x6bc00488930017 0x194400288d5174a 0x6a2000c0010c8e)) (q (w 0x160088015002e 0x6a2004c29d0245 0x6fa006c06900de 0x29aa008c0c10272) (w 0x1fb400240138b5e 0x1200ac68708b2 0x5245d68061008a 0x257c1bc401781ba)))) (q (q (q (w 0x1cc2248053021e 0x124200ec32702ca 0x48431387ed095a 0x254002401f8be6) (w 0x864ec856f0516 0x2a7a00ac01f0029 0x8e165803f183e 0x2e0406880a30845)) (q (w 0x2bb2013c44307ce 0x3a4006402d829e 0xc60ac816900ea 0xce2738ad10781) (w 0xde160810d0ec9 0x9bc2dd83b10c6d 0x7140f1403984d6 0xf9c5fe85371692))) (q (q (w 0x236201dc40d112a 0x235c44a86490016 0xf645884b911a2 0x100c33780e116d1) (w 0x120444a8bfd1692 0x23cc2dc86050f8a 0x235c01e8475081a 0x120c3e2403d9162)) (q (w 0x64458803d008b 0x118c3158032807b 0x11e2578b868067 0x116c324841911b1) (w 0x225401d83e717fa 0x1f8a01dc8d1081a 0x1361288049800e 0x1e9c1fc80130799)))))))) (q (q (q (q (q (q (w 0x1ccc34889210e96 0x12fc2f0873f0e6a 0x125445d829303a2 0x7c00a8ae30fc6) (w 0x14f446c8121004a 0xf3c43688c5007a 0x2d42e783f111a2 0x134426843b0f8a)) (q (w 0x4e44288b10076 0x5424a829308ed 0x10ec00382730242 0x23643f1800b112a) (w 0x1f1401e80130a7a 0x22c44688885079e 0x6ec09480e08017 0x10345fe83e7017e))) (q (q (w 0x7e06180708027 0x22c4468800b1735 0x14ec08881a88017 0x112444a83e7038a) (w 0x184c05b402580e6 0x54c343800505f6 0x39c1658038800b 0x7422c80048073)) (q (w 0x2344039864911b2 0x1600584491162 0x7644a80270d15 0x5414980290479) (w 0x294410e81550bc2 0x1f8c2578039109a 0x22ec32488d90242 0x173c1f888d1007a)))) (q (q (q (w 0x2c002801d016a 0x158a002c7c51162 0xe5c09283930722 0x43c2f980530eca) (w 0x14193853d11b2 0x2e6c00584490c1a 0x100a002c8b111a2 0x1662005c48f060a)) (q (w 0x23e40b68429020a 0x152c2a180e100aa 0x1d940cf801f013a 0x189400287eb0016) (w 0x103444a8bfd07ce 0x115a005c8b10776 0x4041c580790b56 0x45c1fb89a30206))) (q (q (w 0x1a4449087890226 0x12fc39f87350e66 0x127c21d80b507a2 0x218c1c880ac802b) (w 0xa4c0a7854b1272 0xaf43d3801507e2 0x14436803d0fc6 0xeec45887c50bc2)) (q (w 0xc4417140159162 0xbc42d782e509ca 0x1c541fb89a305e6 0x48c366874d0d8e) (w 0x2d42f0821d0136 0x7dc16d401d8876 0x5441c885990126 0x2742a5893910c6))))) (q (q (q (q (w 0x9c14e88d6804f 0x554282801d0526 0x2c1f8801514a2 0x1f14462803d0c4a) (w 0x21344588885000a 0x12c020400b9176 0x2ff41f3801f0026 0x23640028033081a)) (q (w 0x52435940138016 0xcec0348178802b 0x2ab4016401f82fe 0x1b1c24a83c10e76) (w 0x4b409d8241050a 0x87401e814f003e 0x10c14e8149109a 0x173c002801511ae))) (q (q (w 0x5621d87c5016a 0xa4c14e8b0f11ad 0x29440aa8505003a 0x23640098895002a) (w 0x231401e88bb0016 0x22c444280050f8a 0xfc4007400b909a 0x22543f580368027)) (q (w 0x4e0028013000a 0x143c2b782c30041 0x4c46b864311b2 0x2e45880050016) (w 0x10345fe81450979 0x5602488948027 0x4e12888850026 0x3e200ec62b06f9)))) (q (q (q (w 0x2da400e88d7007e 0x10341f38bfd028a 0x4c33a80050062 0x2c128801501ce) (w 0x7440bc400b910a 0x3f433086210d6e 0x32c06980cd0202 0x1a4c334874f0226)) (q (w 0x1b1c03c807b00ee 0x874120868d0d7e 0x2d42e787a70cda 0x190c46b802507e2) (w 0x21b401e884d057a 0xcec0968185118a 0x1f1400280dd0292 0x1cc3f188d9093e))) (q (q (w 0x17aa009c00b0892 0x4c07381610bbe 0x3740a481850676 0x5c0058073000a) (w 0x1f8a009c00b000a 0x2a00ac56d057a 0x23b400a4017805e 0x23c14981230d7e)) (q (w 0x143e28017112a 0x213445d88d90016 0xeec458801314a2 0x30ea00ac8d91162) (w 0x23c1b382d503d2 0x14291809d0a96 0x23641dd800b002a 0xac0a540159162)))))) (q (q (q (q (q (w 0x1d9417e81e7015e 0xac40658047099a 0x1afc476856d04c2 0x148c05888d70012) (w 0x29442f08017112a 0x4c00a8023109a 0x2c22480050f8a 0x21ba004c8bb1162)) (q (w 0xab426583e70222 0x236432188d7001e 0x1400580091162 0x16f455782f4801f) (w 0x3c56e8c5900a6 0x140048519064e 0x1600c800b0892 0x235a004c07b05c1))) (q (q (w 0x2342005c00502e6 0x3e00288a301fe 0x4e002863d1145 0x5600280eb1145) (w 0x1f445d80ed03d9 0x4c4518281110a 0x228c3f1849d0906 0x279a00bc7c5000a)) (q (w 0x268c05a871708f2 0xbc44a83df085e 0x1f8c24e87c50906 0x1cc06e833b025a) (w 0x228c0078149002e 0x5e00585cd000a 0x22ea00ec02f1129 0x228c10e80db00fa)))) (q (q (q (w 0x1e9a00fc885000a 0x7b438e8703036e 0xa0444283130a0a 0x7a010c0051146) (w 0x9940eb401f84e6 0xaec0d388950316 0x7c42680070596 0x236401088bb0ade)) (q (w 0x18343f1849d01d6 0x144518281110a 0x14142b38b42800f 0x6c451401f8626) (w 0x2cbc00e401b800a 0x23d42e687c50906 0x1c00d80051146 0xac40ed873e8043))) (q (q (w 0x1824241818b097e 0x213452883c90f8a 0xaec5408bad0eca 0x8420782c30ff2) (w 0x6c07588d90fc6 0x1c19e80051146 0x6c217801c8037 0x2c00b800f000e)) (q (w 0x228a003c0051146 0x11f200bc00501fe 0xf4419d84bf09f2 0x5343d381c30906) (w 0x3540ad87c5001a 0x236416580f10fa6 0x127406588bb002a 0x1445180d7109a))))) (q (q (q (q (w 0x2efc00640158292 0x52400a818f02d2 0x1f8c06b884d001e 0x228c44282810016) (w 0x3600380cb000a 0x21ac078801101a9 0xcec3f180d7109a 0x5c468814901ba)) (q (w 0x228c00680730016 0x3600380cb000a 0x4600284ed1145 0x22ec03283d1003d) (w 0x18e40c587a7092a 0x1f4c16585bb029a 0x44426801318d2 0x228c4428281001e))) (q (q (w 0x3400380cb000a 0xc6c01a84dc8023 0x2200ac8a311ae 0x90408b84110262) (w 0x1c4433586910b4a 0x10bc4d180b50e2e 0x1f1400e845507be 0x15d445d88f50eca)) (q (w 0x18dc0c587a70ce2 0xb2c10d85bb0c72 0x33c06b884d18d2 0x173402287e3093a) (w 0x44009800f002a 0x231400380cb001a 0x1f12002c0051146 0x22c4002800b053a)))) (w 0x180010032 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h64 h76 h80 h81 h92 h96 h114 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4013,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1189,Z2161,Z3129⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4108,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R u21 Z1456 21),Z2342,Z3427⟩,⟨Z621,Z1753,Z2655,Z3654⟩,⟨Z1001,Z1905,Z2855,Z3872⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1245 57),Z2214,(R Z3209 u122 122)⟩,⟨⟨Z429,Z4129,Z429,Z429⟩,(R u96 Z1527 96),Z2394,Z3496⟩,⟨(R Z748 u16 16),Z1796,(R u114 Z2684 114),Z3724⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),(R u57 Z2917 57),(R (R Z3909 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1313,Z2240,(R u64 Z3266 64)⟩,⟨⟨(R u76 Z499 76),Z4154,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1575 u32 32),Z2488,Z3564⟩,⟨(R u114 Z925 114),Z1822,(R u101 (R u85 Z2742 85) 101),Z3765⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),(R u121 Z2944 121),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z151,(R Z4086 u112 112),Z151,Z151⟩,Z1366,(R u37 Z2296 37),Z3325⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1672 1) 37),Z2615,Z3604⟩,⟨Z967,Z1870,Z2812,Z3830⟩,⟨(R u21 Z1143 21),(R u57 Z2070 57),(R u57 Z3014 57),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1206 u32 32),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z308,Z4113,Z308,Z308⟩,Z1470,Z2348,Z3449⟩,⟨(R Z644 u5 5),(R u114 Z1758 114),Z2665,Z3663⟩,⟨Z1014,(R u37 Z1911 37),Z2882,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R Z2221 u123 123),Z3227⟩,⟨⟨Z459,(R Z4134 u112 112),Z459,Z459⟩,(R u96 Z1539 96),Z2401,Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),Z1800,(R u114 Z2688 114),Z3746⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u57 Z2923 57),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1337 u92 92) u122 122),(R u76 Z2258 76),(R u64 Z3272 64)⟩,⟨⟨(R Z510 u78 78),Z4158,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 Z1584 96),(R u114 Z2580 114),Z3570⟩,⟨(R u114 Z929 114),Z1842,(R Z2778 u50 50),Z3774⟩,⟨(R u85 Z1110 85),Z2011,(R u57 Z2950 57),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4095,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2310 101),Z3337⟩,⟨Z554,(R u101 (R u65 Z1698 65) 101),Z2620,Z3613⟩,⟨Z971,(R u37 Z1879 37),Z2829,Z3854⟩,⟨(R u85 Z1156 85),(R u121 Z2096 121),Z3076,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1219 96),Z2191,Z3168⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4119,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,Z1496,(R (R Z2377 u78 78) u112 112),Z3458⟩,⟨Z681,Z1771,(R u114 Z2675 114),Z3707⟩,⟨(R Z1036 u92 92),(R u101 Z1933 101),Z2892,Z3892⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1288,Z2225,Z3253⟩,⟨⟨Z476,(R Z4138 u112 112),Z476,Z476⟩,Z1553,(R (R Z2430 u79 79) u112 112),Z3519⟩,⟨Z897,Z1810,Z2692,Z3757⟩,⟨Z1076,(R u37 Z1972 37),(R u57 Z2927 57),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1341,(R u76 Z2269 76),(R u64 Z3281 64)⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,Z1597,(R (R u114 Z2589 114) u122 122),Z3578⟩,⟨Z943,Z1848,Z2793,Z3791⟩,⟨Z1129,Z2029,(R u57 Z3000 57),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4099,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1393 u123 123),(R u101 Z2317 101),Z3372⟩,⟨(R u76 Z595 76),Z1723,(R Z2642 u123 123),Z3637⟩,⟨Z981,(R u101 Z1891 101),Z2838,Z3861⟩,⟨(R u85 Z1167 85),Z2117,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4030,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1231 u72 72),Z2195,Z3204⟩,⟨⟨(R Z377 u16 16),Z4123,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1517,Z2387,Z3488⟩,⟨Z736,Z1782,Z2679,Z3716⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),(R Z2909 u128 128),(R Z3901 u72 72)⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,Z1309,Z2231,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z480 u12 12),Z4150,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1570,(R u64 Z2438 64),Z3534⟩,⟨Z921,Z1814,(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨(R u21 Z1084 21),(R u101 Z1987 101),(R u121 Z2940 121),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1362,(R u37 Z2284 37),Z3319⟩,⟨⟨Z532,Z4166,Z532,Z532⟩,(R u96 (R u80 Z1646 80) 96),Z2594,Z3596⟩,⟨Z954,Z1866,(R u114 Z2797 114),Z3820⟩,⟨(R u21 Z1133 21),Z2049,(R u57 Z3010 57),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z261,Z4103,Z261,Z261⟩,Z1409,Z2335,Z3408⟩,⟨(R u80 (R u76 Z604 76) 80),Z1749,Z2647,Z3649⟩,⟨(R Z988 u81 81),(R u101 Z1896 101),Z2842,Z3866⟩,⟨(R u85 Z1171 85),Z2140,(R u57 Z3112 57),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1194,(R Z2164 u122 122),(R u121 Z3132 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4110,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1461 21),Z2345,Z3430⟩,⟨Z622,(R u114 Z1754 114),Z2656,Z3656⟩,⟨Z1011,(R u37 Z1906 37),Z2856,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1248 57),(R Z2217 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1530 96),Z2395,Z3500⟩,⟨(R Z749 u16 16),Z1797,(R u114 Z2685 114),Z3733⟩,⟨(R u21 Z1053 21),Z1957,(R u57 Z2918 57),(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1314,Z2251,(R u64 Z3267 64)⟩,⟨⟨(R u76 Z500 76),Z4155,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1577 u32 32),(R Z2511 u50 50),Z3566⟩,⟨Z926,Z1825,(R u101 (R u85 Z2746 85) 101),Z3767⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,Z1367,Z2299,Z3327⟩,⟨(R u76 Z546 76),(R u37 (R u1 Z1677 1) 37),Z2616,Z3609⟩,⟨Z968,(R u37 Z1873 37),Z2813,Z3833⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R u57 Z3015 57),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4022,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1213 96),(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z309,Z4114,Z309,Z309⟩,(R u85 Z1475 85),Z2353,Z3452⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1760,Z2666,Z3665⟩,⟨Z1015,(R u37 Z1912 37),Z2886,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3231⟩,⟨⟨Z465,(R Z4135 u112 112),Z465,Z465⟩,(R u96 Z1541 96),Z2406,Z3512⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,(R u114 Z2689 114),Z3749⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R u57 Z2924 57),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1338 u92 92) u122 122),(R u76 Z2259 76),(R u64 Z3275 64)⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R u96 Z1586 96),(R u114 Z2583 114),Z3572⟩,⟨(R Z930 u81 81),Z1843,(R u114 Z2790 114),Z3784⟩,⟨(R u85 Z1111 85),Z2023,(R u57 Z2952 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4096,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2311 101),Z3339⟩,⟨Z558,(R u101 (R u65 Z1703 65) 101),Z2627,Z3620⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z2830,Z3858⟩,⟨(R u85 Z1157 85),(R u121 Z2100 121),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1221,Z2192,(R u64 Z3174 64)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4120,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1500,(R (R Z2379 u78 78) u112 112),Z3460⟩,⟨(R Z694 u16 16),Z1773,(R u114 Z2676 114),Z3708⟩,⟨(R Z1037 u92 92),(R u101 Z1934 101),Z2898,(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1294,Z2226,Z3257⟩,⟨⟨Z477,(R Z4139 u112 112),Z477,Z477⟩,Z1565,(R (R Z2431 u79 79) u112 112),Z3521⟩,⟨(R Z906 u50 50),Z1811,Z2693,Z3758⟩,⟨(R u21 Z1077 21),(R u37 Z1973 37),(R u57 Z2928 57),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1349,(R Z2270 u112 112),(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,(R Z1605 u79 79),(R (R u114 Z2591 114) u122 122),Z3579⟩,⟨Z944,Z1855,Z2794,Z3792⟩,⟨(R u21 Z1130 21),Z2030,(R u57 Z3001 57),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4100,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1396,Z2325,Z3384⟩,⟨(R u80 (R u76 Z596 76) 80),Z1727,(R Z2644 u123 123),Z3639⟩,⟨Z982,(R u101 Z1892 101),Z2839,Z3862⟩,⟨(R u85 Z1168 85),Z2135,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨Z35,Z4031,Z35,Z35⟩,Z1235,Z2197,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z4124 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1518,Z2388,Z3489⟩,⟨Z744,Z1785,Z2680,Z3718⟩,⟨(R Z1041 u92 92),(R u101 Z1938 101),(R Z2910 u128 128),(R Z3902 u72 72)⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1310,Z2234,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u76 Z488 76),Z4151,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1571,(R u64 Z2441 64),Z3543⟩,⟨(R u114 Z922 114),Z1817,(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨Z1102,(R u101 Z1988 101),(R u121 Z2941 121),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1363,(R u37 Z2285 37),Z3321⟩,⟨⟨(R Z533 u12 12),Z4167,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2604,Z3598⟩,⟨Z956,Z1867,Z2803,Z3823⟩,⟨(R u21 Z1140 21),(R (R Z2059 u72 72) u112 112),(R u57 Z3011 57),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z262,Z4104,Z262,Z262⟩,(R (R Z1415 u12 12) u32 32),Z2336,Z3412⟩,⟨(R u80 (R u76 Z609 76) 80),(R u114 Z1750 114),Z2652,Z3651⟩,⟨Z989,(R u101 Z1898 101),Z2849,Z3868⟩,⟨Z1180,Z2141,(R u57 Z3117 57),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1195,(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z300,Z4111,Z300,Z300⟩,(R u21 Z1462 21),Z2346,Z3445⟩,⟨(R Z640 u5 5),(R u114 Z1755 114),Z2657,Z3658⟩,⟨Z1012,(R u37 Z1907 37),Z2858,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1251 57),(R Z2219 u123 123),Z3211⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1533,Z2399,Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),Z1798,(R u114 Z2686 114),Z3739⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R u57 Z2921 57),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4056 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1322,Z2252,(R u64 Z3269 64)⟩,⟨⟨(R u76 Z501 76),Z4156,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1580 96),(R u121 (R u114 Z2516 114) 121),Z3568⟩,⟨(R u114 Z927 114),Z1839,Z2753,Z3769⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2947 57),(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z160,Z4090,Z160,Z160⟩,Z1378,(R u101 Z2304 101),Z3328⟩,⟨(R u76 Z547 76),(R u37 (R u1 Z1678 1) 37),Z2618,Z3610⟩,⟨Z969,(R u37 Z1875 37),Z2823,Z3835⟩,⟨(R u21 Z1145 21),(R u57 Z2080 57),Z3052,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,Z2170,Z3158⟩,⟨⟨(R Z323 u5 5),(R Z4115 u112 112),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1478 85),Z2361,Z3454⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1765,Z2667,Z3668⟩,⟨Z1019,(R u37 Z1913 37),Z2888,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4041 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1274 121),Z2223,Z3237⟩,⟨⟨Z466,(R Z4136 u112 112),Z466,Z466⟩,Z1544,Z2420,Z3515⟩,⟨Z883,Z1808,Z2690,Z3752⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R u57 Z2925 57),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1339 u122 122),(R u76 Z2264 76),(R u64 Z3276 64)⟩,⟨⟨Z524,Z4160,Z524,Z524⟩,(R u96 Z1588 96),(R u114 Z2586 114),Z3574⟩,⟨Z936,Z1844,(R u114 Z2791 114),Z3786⟩,⟨(R u85 Z1112 85),Z2026,(R u57 Z2953 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z177,Z4097,Z177,Z177⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2313 101),Z3341⟩,⟨(R Z564 u79 79),(R u101 (R u65 Z1704 65) 101),Z2639,Z3632⟩,⟨Z979,(R u101 Z1889 101),Z2832,Z3859⟩,⟨(R u85 Z1159 85),(R u121 Z2102 121),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1223 96),Z2193,Z3183⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4121,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,Z1506,Z2382,Z3465⟩,⟨(R Z695 u16 16),Z1774,(R u114 Z2677 114),Z3713⟩,⟨Z1038,(R u101 Z1935 101),(R Z2906 u128 128),(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1296,Z2228,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z478,(R Z4140 u112 112),Z478,Z478⟩,Z1566,(R (R Z2432 u79 79) u112 112),Z3522⟩,⟨(R Z908 u50 50),Z1812,Z2698,Z3759⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R u57 Z2929 57),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1355,Z2276,Z3317⟩,⟨⟨Z530,Z4164,Z530,Z530⟩,(R u96 (R u80 Z1635 80) 96),(R (R u114 Z2592 114) u122 122),Z3582⟩,⟨Z945,Z1861,Z2795,Z3816⟩,⟨(R u21 Z1131 21),Z2031,(R u57 Z3002 57),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4101,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1398,Z2329,Z3385⟩,⟨(R u80 (R u76 Z598 76) 80),(R Z1735 u50 50),(R Z2645 u123 123),Z3641⟩,⟨(R Z983 u81 81),(R u101 Z1894 101),Z2840,Z3863⟩,⟨(R u85 Z1169 85),Z2138,Z3105,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1239 57),Z2201,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1519,Z2389,Z3491⟩,⟨(R Z745 u16 16),Z1787,Z2681,Z3721⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R Z2911 u128 128),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1311,Z2235,(R Z3263 u123 123)⟩,⟨⟨(R u76 Z489 76),Z4152,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1572,(R u64 Z2447 64),Z3545⟩,⟨Z923,Z1818,(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z2942 121),(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,Z1364,(R u37 Z2287 37),Z3322⟩,⟨(R Z534 u12 12),Z1659,Z2606,Z3601⟩,⟨Z957,Z1868,Z2806,Z3825⟩,⟨(R u21 Z1141 21),Z2064,(R u57 Z3012 57),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4105 u112 112),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1449 21),Z2340,Z3415⟩,⟨(R (R u76 Z615 76) u92 92),Z1751,Z2653,Z3652⟩,⟨Z990,(R u101 Z1901 101),Z2850,Z3870⟩,⟨Z1182,Z2143,(R u57 Z3118 57),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4018,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1201,(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z305,Z4112,Z305,Z305⟩,(R u21 Z1467 21),Z2347,Z3446⟩,⟨(R Z643 u5 5),(R u114 Z1757 114),Z2664,Z3661⟩,⟨Z1013,(R u37 Z1910 37),Z2859,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1265 121),(R Z2220 u123 123),(R u64 Z3220 64)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R u96 Z1537 96),Z2400,Z3506⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,(R u114 Z2687 114),Z3742⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u57 Z2922 57),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1336 u92 92) u122 122),(R u76 Z2253 76),(R u64 Z3270 64)⟩,⟨⟨Z505,Z4157,Z505,Z505⟩,(R u96 Z1583 96),(R u114 Z2579 114),Z3569⟩,⟨(R u114 Z928 114),Z1840,(R Z2776 u50 50),Z3773⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2949 57),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4092,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1384,(R u101 Z2307 101),Z3335⟩,⟨(R u76 Z548 76),(R u101 (R u65 Z1692 65) 101),Z2619,Z3612⟩,⟨Z970,(R u37 Z1876 37),Z2824,Z3840⟩,⟨Z1154,(R u121 Z2093 121),(R u64 Z3070 64),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1217 96),Z2188,(R u64 Z3161 64)⟩,⟨⟨(R Z326 u5 5),Z4117,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1481 85),Z2372,Z3456⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1770,(R u114 Z2674 114),Z3670⟩,⟨Z1031,(R u101 Z1932 101),Z2889,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1277 121),Z2224,Z3251⟩,⟨⟨Z469,(R Z4137 u112 112),Z469,Z469⟩,(R Z1551 u78 78),Z2425,Z3517⟩,⟨Z894,Z1809,Z2691,Z3756⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),(R u57 Z2926 57),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1340 u92 92) u122 122),(R u76 Z2265 76),(R u64 Z3278 64)⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,Z1592,(R (R u114 Z2588 114) u122 122),Z3577⟩,⟨Z941,Z1845,(R u114 Z2792 114),Z3789⟩,⟨Z1128,Z2028,(R u57 Z2956 57),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4098,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2316 101),Z3351⟩,⟨(R u80 (R u76 Z592 76) 80),Z1712,(R Z2641 u123 123),Z3635⟩,⟨Z980,(R u101 Z1890 101),Z2837,Z3860⟩,⟨(R u85 Z1166 85),(R u121 Z2106 121),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1226 96),Z2194,Z3194⟩,⟨⟨Z360,Z4122,Z360,Z360⟩,Z1507,Z2383,Z3467⟩,⟨(R Z697 u16 16),Z1775,Z2678,Z3715⟩,⟨(R Z1039 u92 92),(R u101 Z1936 101),(R Z2907 u128 128),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1305,Z2229,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,Z1569,(R (R Z2433 u79 79) u112 112),Z3524⟩,⟨Z920,Z1813,(R u37 (R u21 Z2710 21) 37),Z3760⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u121 Z2939 121),(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1358,(R u37 Z2278 37),Z3318⟩,⟨⟨Z531,Z4165,Z531,Z531⟩,(R u96 (R u80 Z1640 80) 96),(R (R u114 Z2593 114) u122 122),Z3589⟩,⟨Z946,Z1865,(R u114 Z2796 114),Z3817⟩,⟨(R u21 Z1132 21),Z2043,(R u57 Z3003 57),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z258,Z4102,Z258,Z258⟩,Z1403,Z2330,Z3399⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z1737 u50 50),(R Z2646 u123 123),Z3644⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),Z2841,Z3864⟩,⟨(R u85 Z1170 85),Z2139,(R u57 Z3111 57),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4033,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),Z2207,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1524 u32 32),Z2392,Z3495⟩,⟨(R Z747 u16 16),Z1788,Z2683,Z3722⟩,⟨(R u21 Z1046 21),(R u101 Z1940 101),(R u57 Z2916 57),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4053,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1312,Z2237,(R u64 Z3265 64)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,Z1573,(R Z2457 u16 16),Z3563⟩,⟨(R u114 Z924 114),Z1819,(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R u121 Z2943 121),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4085 u112 112),Z141,Z141⟩,Z1365,(R u37 Z2290 37),Z3323⟩,⟨(R u76 Z541 76),(R u37 (R u1 Z1666 1) 37),Z2610,Z3602⟩,⟨Z962,Z1869,Z2811,Z3829⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R u57 Z3013 57),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4107,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,(R u21 Z1452 21),Z2341,Z3424⟩,⟨Z619,(R u114 Z1752 114),Z2654,Z3653⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),Z2852,Z3871⟩,⟨Z1188,Z2150,(R u57 Z3124 57),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
