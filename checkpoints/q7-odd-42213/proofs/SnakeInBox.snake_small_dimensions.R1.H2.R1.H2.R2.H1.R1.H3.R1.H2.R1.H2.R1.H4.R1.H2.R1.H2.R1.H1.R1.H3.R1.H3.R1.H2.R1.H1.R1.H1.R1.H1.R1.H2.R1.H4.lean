import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2598536 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10470015004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 56630151028807) (lf 69826572574767)) (node (node (lf 110511187435657) (lf 12080144436) (lf 110511187435657) (lf 110511187435657)) (lf 1532079) (lf 16040845519) (lf 1157563658807279808)) (node (node (lf 117108257235077) (lf 13422805064) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607913) (lf 14832853147) (lf 3506487)) (node (lf 88521223397525) (lf 139101174472885) (lf 141302345474257) (lf 3416479))) (node (node (node (lf 4630814725) (lf 138549069316126) (lf 4630814725) (lf 4630814725)) (lf 10773096719422698307588) (lf 12101532530700077023240) (lf 132507057856721)) (node (node (lf 96217938927759) (lf 14227767350) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 114912858284177) (lf 3178761)) (node (node (lf 47832447000599) (lf 15033221216) (lf 47832447000599) (lf 47832447000599)) (lf 101167217803412) (lf 139103322218715) (lf 3195211)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 15839297700) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 704547) (lf 11208302727) (lf 11208302727)) (lf 30239724199943) (lf 1925325) (lf 1908921)) (node (node (lf 1543675923) (lf 12885778496) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 8855378520966094717072) (lf 3522845)) (node (node (lf 1261025489527685128) (lf 1925246) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288604825) (lf 9298167940976811278492) (lf 3277149)) (node (lf 53328528793629) (lf 141300197744817) (lf 1974505) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 11274731560) (lf 40134926016521) (lf 40134926016521)) (lf 128105521160357) (lf 14832738501) (lf 1153060608667254972)) (node (node (lf 29139004465157) (lf 1597547) (lf 29139004465157) (lf 29139004465157)) (lf 62125695639569) (lf 188022327394326) (lf 3244331)) (node (lf 102815008792731) (lf 35738221977629) (lf 123160269373598) (lf 3342701)) (node (lf 88521357631641) (lf 46734412161093) (lf 68727060930637) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (lf 7084274890716363292816) (lf 56630687948871) (lf 110621361574202983892762670)) (node (node (lf 7379454313395251101828) (lf 12080300084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430754) (lf 53331750412361) (lf 3227907)) (node (node (lf 117110136348821) (lf 14227955796) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320616) (lf 53332555817045) (lf 3408193)) (node (lf 121506572230805) (lf 103915996946589) (lf 8302034753247350751392) (lf 3473791))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 119311039013061) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 876598) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 123709085556937) (lf 3178773)) (node (node (lf 84023517438318590189256710) (lf 138553498501216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036613654) (lf 123709890928845) (lf 3342667)) (node (lf 122606352326811) (lf 69823216672799) (lf 57731273252903) (lf 9664380944))) (node (node (node (lf 13355901063) (lf 835619) (lf 13355901063) (lf 13355901063)) (lf 88859811120685952352403462) (lf 1794243) (lf 15638143161)) (node (node (lf 10403111059) (lf 12885934144) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 1531274456545656852) (lf 3195173)) (node (lf 119307280507017) (lf 864792845361676440) (lf 69825498701915) (lf 3440993)) (node (lf 53328528793617) (lf 7121298999747529801888) (lf 1908905) (lf 13087473688))) (node (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123428) (lf 5436465223) (lf 1720444884026638398)) (node (node (lf 83418980732527781374738436) (lf 16912449603) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524493969) (lf 15101272277) (lf 3457327)) (node (lf 120407194820755) (lf 68723839311901) (lf 53332690051153) (lf 3375473)) (node (lf 88521357598865) (lf 11953868503918561476612) (lf 16980517101) (lf 10469425180)))) (node (node (node (node (lf 1335443) (lf 109961766567966) (lf 1335443) (lf 1335443)) (lf 303139) (lf 113263053914246) (lf 62129856716849)) (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 62128917192781) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 14228111444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661720085) (lf 68725987057749) (lf 3522881)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 9445746396616225063072) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 7969930299079227113608) (lf 9445818463007429755056)) (node (node (lf 97317584773257) (lf 1032246) (lf 97317584773257) (lf 97317584773257)) (lf 7449485359) (lf 123709085556881) (lf 3375385)) (node (node (lf 1253401) (lf 16107044966) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 123709890863261) (lf 3473749)) (node (lf 8191075032088930599054) (lf 1581121) (lf 1612345848116068390) (lf 131951059927056))) (node (node (node (lf 22541666164743) (lf 1925283) (lf 22541666164743) (lf 22541666164743)) (lf 10920688686960707141640) (lf 6241787981) (lf 1711436585126035516)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622097) (lf 120960776315076) (lf 3309863)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 69825498701903) (lf 3539297)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 132506789159081) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 11275124776) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034107016) (lf 7449862223) (lf 17249050817)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849681) (lf 14564368537) (lf 3391797)) (node (lf 981886983818403986) (lf 106115557187765) (lf 12986944728738600452128) (lf 3482023)) (node (lf 123705863954577) (lf 14295834821) (lf 16980484301) (lf 109961632350236)))) (node (node (node (node (lf 2483101701) (lf 10604036126) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 12101532530700077023300) (lf 111225344864161882050265136)) (node (node (lf 9961593105864873598982) (lf 12885426230) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686309) (lf 62127843385361) (lf 3482023)) (node (node (lf 30238650343447) (lf 1925206) (lf 30238650343447) (lf 30238650343447)) (lf 101716973625493) (lf 68725987057693) (lf 3424585)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 15906414757) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 12175328519692063703106) (lf 2105577)) (node (node (lf 7674638256168252850316) (lf 116561118134336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91277957943850287122137102) (lf 132505178546321) (lf 3490073)) (node (node (lf 18143619751945) (lf 16108052592) (lf 18143619751945) (lf 18143619751945)) (lf 12953526453) (lf 139103053717661) (lf 3424599)) (node (lf 1318945) (lf 11806208975238779502624) (lf 62129454243913) (lf 86871619387416))) (node (node (node (lf 40133852209157) (lf 16912769148) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331913224) (lf 14027432133) (lf 140754468831452)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 990910679573102740) (lf 3457321)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 69825364418591) (lf 3457383)) (node (lf 35736342700049) (lf 581699) (lf 909419) (lf 131951596797976))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 1417379) (lf 16040730831) (lf 17248952545)) (node (node (lf 86321931657349) (lf 13422649416) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766673) (lf 14564270233) (lf 3359031)) (node (lf 51131384602653) (lf 139100906021045) (lf 141302345490653) (lf 3449251)) (node (lf 123705863938201) (lf 14295801989) (lf 69826572574823) (lf 10469818396))))) (node (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 56630687899719) (lf 69826438291535)) (node (node (lf 110512261177481) (lf 13087703092) (lf 110512261177481) (lf 110512261177481)) (lf 1925295) (lf 14966972559) (lf 3162371)) (node (node (lf 117110136316053) (lf 14227783764) (lf 117110136316053) (lf 117110136316053)) (lf 132503030800529) (lf 14967070875) (lf 3522871)) (node (lf 103914654638235) (lf 106115557073053) (lf 141302345474209) (lf 3359103))) (node (node (node (lf 10000343173) (lf 10604232734) (lf 10000343173) (lf 10000343173)) (lf 10773132750418740527108) (lf 12101532530700077006856) (lf 141303419347153)) (node (node (lf 113810124972175) (lf 704566) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 132506252353743) (lf 3227913)) (node (node (lf 47832446984211) (lf 15033262176) (lf 47832446984211) (lf 47832446984211)) (lf 103366241058964) (lf 139103053766869) (lf 3244363)) (node (lf 1302559) (lf 69823350956063) (lf 129757942939812) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 1335382) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 1695939) (lf 1777849)) (node (node (lf 1812111379) (lf 15772155968) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 8855446076609906966672) (lf 3490079)) (node (node (lf 1261025489527668744) (lf 138554572243056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953526441) (lf 9298154428528259072156) (lf 3318163)) (node (lf 35736342749209) (lf 106115557171361) (lf 16175145161) (lf 10200989720))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 128104447385737) (lf 15906480325) (lf 210015244632158)) (node (node (lf 46731190509573) (lf 1925315) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446929) (lf 1540282755446259734) (lf 3260715)) (node (lf 120407194837147) (lf 68723839311925) (lf 123160269275294) (lf 3211631)) (node (lf 88521357631633) (lf 42336097181701) (lf 68727060930605) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 10603642910) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 56630687883271) (lf 132507191861423)) (node (node (lf 15944059559941) (lf 123157382692916) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 62127843434569) (lf 3252619)) (node (node (lf 117110136283269) (lf 15772319828) (lf 117110136283269) (lf 117110136283269)) (lf 8855234388183685070992) (lf 68725987057755) (lf 3440961)) (node (lf 121508719730843) (lf 139100905971885) (lf 9445746397716005191840) (lf 3506559))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 12148088997) (lf 128106595131529) (lf 9445818464107210014896)) (node (node (lf 26939175854089) (lf 1925174) (lf 26939175854089) (lf 26939175854089)) (lf 8707709976289488437388) (lf 132505178579145) (lf 3227925)) (node (node (lf 87421443301523) (lf 15033417824) (lf 87421443301523) (lf 87421443301523)) (lf 170428463505446) (lf 139103322218709) (lf 3359055)) (node (lf 122606218076311) (lf 106115691405471) (lf 61029808136231) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 1335398) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 1925339) (lf 140753059381432)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 8781505959783715618958) (lf 121510599237829) (lf 3227941)) (node (lf 101715631349909) (lf 4228341787) (lf 53332690001999) (lf 3473761)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 15638012073) (lf 109961363914776))) (node (node (node (lf 110510650499207) (lf 116559507521576) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 6376005711) (lf 1720444884026638398)) (node (node (lf 83418980840616371454885892) (lf 16913031292) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 123709622493337) (lf 3178801)) (node (lf 837756402579759250) (lf 33538661785629) (lf 1585320401457348688) (lf 3408241)) (node (lf 106113677910169) (lf 117111747322053) (lf 16175177933) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 116558836432926) (lf 1597587) (lf 1597587)) (lf 319523) (lf 1646665) (lf 62129454063665)) (node (node (lf 112710479126669) (lf 131953475846196) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 53331750395921) (lf 3326211)) (node (node (lf 1237015) (lf 15033172054) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 53332555767837) (lf 3547567)) (node (lf 121506572181645) (lf 9298023808194401632412) (lf 15906709701) (lf 86871082516496))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 1024085)) (node (node (lf 114909770817673) (lf 12885450816) (lf 114909770817673) (lf 114909770817673)) (lf 3154436111) (lf 132505178579089) (lf 3408153)) (node (node (lf 18143619768341) (lf 16912449638) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036613654) (lf 139103322218653) (lf 3539285)) (node (lf 8191210140627843104918) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 138548129792016))) (node (node (node (lf 40133852209159) (lf 16107044899) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331929636) (lf 7315529805) (lf 141304224653501)) (node (node (lf 46731190509587) (lf 704579) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446959) (lf 120960776315028) (lf 3375401)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 69825498701855) (lf 3359079)) (node (lf 35736342732817) (lf 9445602263833815416992) (lf 15638012073) (lf 10201382936))) (node (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 385069) (lf 100949364644900102929432590) (lf 141304224686305)) (node (node (lf 99516339626131) (lf 13422477384) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 15101272265) (lf 3473717)) (node (lf 981886983952621714) (lf 106115557187741) (lf 1585320401457250336) (lf 3506545)) (node (lf 123708011454623) (lf 117111478853765) (lf 16980484269) (lf 116558702215196)))) (node (node (node (node (lf 2483134469) (lf 10604077086) (lf 2483134469) (lf 2483134469)) (lf 29140078370853) (lf 12101424440460528091144) (lf 13577312605488510795824)) (node (node (lf 87420906365063) (lf 548918) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 62128917192721) (lf 3514795)) (node (node (lf 47830836387863) (lf 16107044950) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3457353)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 15839592644) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 13423108168) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 1695949) (lf 2105561)) (node (node (lf 7674638256168252850312) (lf 12885606464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 132506252353681) (lf 3522841)) (node (node (lf 10330320810210796666888) (lf 16912449643) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973658265) (lf 139103053652125) (lf 3473751)) (node (lf 18144022470681) (lf 1441187619047604256) (lf 62129454243881) (lf 10200834072))) (node (node (node (lf 40134925950981) (lf 1032227) (lf 40134925950981) (lf 40134925950981)) (lf 101716705222821) (lf 14832771277) (lf 140754468831420)) (node (node (lf 29138736029701) (lf 835651) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446957) (lf 52232641372183) (lf 3506473)) (node (lf 1269787) (lf 68723839311931) (lf 123710025195679) (lf 3506535)) (node (lf 53328528744465) (lf 1614019) (lf 1941739) (lf 138548666662936))) (node (node (node (lf 110511187370117) (lf 11275321384) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 14027448463) (lf 17248952513)) (node (node (lf 99516339658901) (lf 15772221512) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 1008925627771322520) (lf 3408183)) (node (lf 85835946946058649289785356) (lf 139100906021021) (lf 123710025212065) (lf 3187075)) (node (lf 106113677893777) (lf 7822338331541218279556) (lf 62129856897103) (lf 15771861020))))) (node (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 47833655336967) (lf 69826438291503)) (node (node (lf 110512261243017) (lf 109963242962996) (lf 110512261243017) (lf 110512261243017)) (lf 1532067) (lf 8781650092566125265038) (lf 3187075)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607889) (lf 122060556427418) (lf 3277117)) (node (lf 121506840682651) (lf 139101174472877) (lf 141302345375905) (lf 3383707))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 128107132035271) (lf 141303419347121)) (node (node (lf 113811198713999) (lf 15033172022) (lf 113811198713999) (lf 113811198713999)) (lf 15906218149) (lf 123709085573265) (lf 3293455)) (node (node (lf 47832447049751) (lf 15772418144) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 121510733455517) (lf 3260747)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 61029942616135) (lf 109960827043856))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 1794255) (lf 17248887001)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 1744981) (lf 3522847)) (node (node (lf 101715094462613) (lf 16107159664) (lf 101715094462613) (lf 101715094462613)) (lf 12953526425) (lf 1826911) (lf 3375457)) (node (lf 53328528793625) (lf 141300197728433) (lf 16175145129) (lf 105563317338136))) (node (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521225897) (lf 15906611405) (lf 210015244632126)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 91882494649641645491191824) (lf 1540282755446259734) (lf 3309867)) (node (lf 102814874558611) (lf 35738221912093) (lf 122610177917086) (lf 3285391)) (node (lf 106113677910173) (lf 46734143692805) (lf 62129722466349) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (lf 8265006124671490523280) (lf 113812943986823) (lf 131407344681134)) (node (node (lf 42333143965709) (lf 12080431156) (lf 42333143965709) (lf 42333143965709)) (lf 3288703013) (lf 62128917192783) (lf 3260675)) (node (node (lf 6641530511650192507012) (lf 131955623329876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320592) (lf 53332555816989) (lf 3473729)) (node (lf 103914654638229) (lf 139100905971869) (lf 9445746397716005126304) (lf 3539327))) (node (node (node (lf 13221666949) (lf 442403) (lf 13221666949) (lf 13221666949)) (lf 11342749829) (lf 119311039013001) (lf 8892402629997261095088)) (node (node (lf 82209907429036952849072136) (lf 16107044918) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433647) (lf 114912724066449) (lf 3277077)) (node (node (lf 87421443301511) (lf 876646) (lf 87421443301511) (lf 87421443301511)) (lf 170428463505430) (lf 123709890928797) (lf 3375445)) (node (lf 122606218076303) (lf 106115691307167) (lf 1612349146718330950) (lf 9664512016))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 95668720124038) (lf 1053962173398220994) (lf 2072701)) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 121510599237781) (lf 3309861)) (node (lf 119307817394325) (lf 12819341499) (lf 69825498701911) (lf 3490145)) (node (lf 18143888220177) (lf 9445602264933595545760) (lf 16175145161) (lf 116558433779736))) (node (node (node (lf 92919001325703) (lf 11274993704) (lf 92919001325703) (lf 92919001325703)) (lf 8560118005452542083208) (lf 7449747535) (lf 17249050865)) (node (node (lf 86321931657363) (lf 1032259) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783057) (lf 14564368585) (lf 3309873)) (node (lf 981871590655615122) (lf 68723570810909) (lf 12986944728738600452128) (lf 3441009)) (node (lf 123705863954585) (lf 13758963909) (lf 139104396091597) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 10603905054) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351843) (lf 44535120437257) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 62128917192777) (lf 3350935)) (node (node (lf 30238247673875) (lf 835670) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 68725987057741) (lf 3178821)) (node (lf 121508719730829) (lf 1564735) (lf 15906709669) (lf 9663963152))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 1368103) (lf 8560262142083443769480) (lf 1024053)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 132506252353737) (lf 3424537)) (node (node (lf 13745439023113) (lf 1032294) (lf 13745439023113) (lf 13745439023113)) (lf 106115288703145) (lf 139103053717709) (lf 3359063)) (node (lf 8191210140627843104910) (lf 1441187619047702576) (lf 1612349146650951718) (lf 9664708624))) (node (node (node (lf 13745036271621) (lf 16107462768) (lf 13745036271621) (lf 13745036271621)) (lf 10920940888539839889416) (lf 5436448781) (lf 141304224522429)) (node (node (lf 15944596496389) (lf 1597526) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 118761551593620) (lf 3408169)) (node (lf 7969822186296669536392) (lf 1548349) (lf 69825364451415) (lf 3408231)) (node (lf 53328528777233) (lf 1597507) (lf 1925227) (lf 10201423896))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 14027448519) (lf 141304224686273)) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 123709622395033) (lf 3506485)) (node (lf 1286173) (lf 139101174472891) (lf 1585320401323032608) (lf 3539313)) (node (lf 88521223381137) (lf 13490495621) (lf 9298240007368015970476) (lf 10469687324)))) (node (node (node (node (lf 2483200005) (lf 15771877406) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 99135754491495030974873608) (lf 13577312605488242360368)) (node (node (lf 96216999387271) (lf 1597494) (lf 96216999387271) (lf 96216999387271)) (lf 11879686285) (lf 123709085573321) (lf 3547567)) (node (node (lf 30238247673863) (lf 16912449622) (lf 30238247673863) (lf 30238247673863)) (lf 103366442524836) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 15839592612) (lf 9664118800))) (node (node (node (lf 9597689991) (lf 14227767331) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 1679555) (lf 2105529)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 8855446076609906966728) (lf 3293467)) (node (node (lf 1261025489527685140) (lf 16913358972) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12416622761) (lf 9298167940976811344076) (lf 3490135)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 57731273269289) (lf 10939990040))) (node (node (node (lf 22541666230281) (lf 1335422) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 15906513101) (lf 140754468700348)) (node (node (lf 46730922074117) (lf 1597542) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 188022797295686) (lf 3522857)) (node (lf 10404369013426501148690) (lf 33539064504349) (lf 123710025097375) (lf 3539303)) (node (lf 53330676293657) (lf 1630403) (lf 1958123) (lf 10201579544))) (node (node (node (lf 110512261111941) (lf 12080037940) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 14966972615) (lf 17248821441)) (node (node (lf 117108525703317) (lf 131954818023496) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 6376104027) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 106115557138605) (lf 141302345490593) (lf 3219847)) (node (lf 123705863938193) (lf 1630279) (lf 62129856897071) (lf 131951865233436))))) (node (node (node (node (node (lf 1335429) (lf 92369580261406) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 56629748359175) (lf 110620845065368920025317422)) (node (node (lf 6198790635083801870468) (lf 116560312827956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925307) (lf 1712209) (lf 3195139)) (node (node (lf 117108525670533) (lf 14227914836) (lf 117108525670533) (lf 117108525670533)) (lf 7084346957107568115856) (lf 1810525) (lf 3375425)) (node (lf 103914386186389) (lf 139101174472861) (lf 9445746397716005191888) (lf 3441023))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 11611218085) (lf 114912455614601) (lf 141303419117745)) (node (node (lf 113810124955783) (lf 835638) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 132505178595473) (lf 3522833)) (node (node (lf 47832446984199) (lf 131956428636256) (lf 47832446984199) (lf 47832446984199)) (lf 34638307581975) (lf 139103053766813) (lf 3293515)) (node (lf 86441664369572614550765582) (lf 69823216672815) (lf 61029942616103) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 88859811084653856798556166) (lf 1925327) (lf 17248886969)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 51132995510293) (lf 3178789)) (node (node (lf 101715631349911) (lf 16912466044) (lf 101715631349911) (lf 101715631349911)) (lf 12416524441) (lf 53332690034775) (lf 3408225)) (node (lf 35736342749201) (lf 141300197728417) (lf 1908937) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 6789194545579406164104) (lf 14832738445) (lf 210015244501054)) (node (node (lf 83417800140907063963435012) (lf 16107724912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 123709622493385) (lf 3326251)) (node (lf 102815008776339) (lf 68723839311917) (lf 1843297) (lf 3342703)) (node (lf 123705863954589) (lf 11953832472922519257092) (lf 13429788191944845393964) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (lf 1335331) (lf 109964519030918) (lf 1974385)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 53331750395977) (lf 3293443)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 53332555767885) (lf 3506497)) (node (lf 121506840682645) (lf 139100905906333) (lf 9445746397715736690848) (lf 83572547584016))) (node (node (node (lf 13221798021) (lf 1335350) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 8560262142083443769540) (lf 9445818464106941382832)) (node (node (lf 114908697059465) (lf 16912449590) (lf 114908697059465) (lf 114908697059465)) (lf 4228259887) (lf 132506252353741) (lf 3293463)) (node (node (lf 86871553228934) (lf 1925222) (lf 86871553228934) (lf 86871553228934)) (lf 170427993604118) (lf 139103322218701) (lf 3391829)) (node (lf 7010483411371519295630) (lf 105565935583406) (lf 1612349146718330918) (lf 15771762704))) (node (node (node (lf 13745036271623) (lf 1335403) (lf 13745036271623) (lf 13745036271623)) (lf 1384489) (lf 5436448837) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 14227767363) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622121) (lf 119311307415701) (lf 3227943)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 53332690001951) (lf 3514795)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 16175145129) (lf 10201251864))) (node (node (node (lf 110511187370119) (lf 123156577386536) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 5302181903) (lf 17249050849)) (node (node (lf 99516071190675) (lf 1597566) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 119311307448473) (lf 3375413)) (node (lf 981886983952629915) (lf 95509714816837451367415836) (lf 1585320401457348640) (lf 3457393)) (node (lf 106113677910161) (lf 112713432342661) (lf 139104396091565) (lf 13087506460)))) (node (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 57729796874249) (lf 13577312605488510992432)) (node (node (lf 918828892453707908) (lf 12080627764) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 53331750363153) (lf 3449251)) (node (node (lf 47830433718291) (lf 876630) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 53332555702301) (lf 3375433)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 15637979301) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 8560262142083443753096) (lf 696373)) (node (node (lf 7674566190327676371080) (lf 109964048269376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243471) (lf 123709085524113) (lf 3473689)) (node (node (lf 18143619768329) (lf 16107044971) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703129) (lf 121510330736797) (lf 3408215)) (node (lf 8191210140627843072142) (lf 1441187619047702560) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 16912449571) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 7315628109) (lf 139104127525053)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 120960574849172) (lf 3424553)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 69825364418639) (lf 3424615)) (node (lf 53330676293661) (lf 565315) (lf 893035) (lf 15771828248))) (node (node (node (lf 110510650499205) (lf 131952670539816) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 14966989007) (lf 141304224555201)) (node (node (lf 117110136283283) (lf 13422608456) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 15101272217) (lf 3522869)) (node (lf 33537319477269) (lf 103916399665309) (lf 123710025212113) (lf 3252619)) (node (lf 106113677893785) (lf 14295867589) (lf 1957999) (lf 123155772080156)))) (node (node (node (node (lf 4630683653) (lf 131951999451166) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 12101532526851584983048) (lf 13577312604388730732592)) (node (node (lf 113809185431687) (lf 13422362678) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 132505178595529) (lf 3383707)) (node (node (lf 47830433718279) (lf 1032278) (lf 47830433718279) (lf 47830433718279)) (lf 103366442524820) (lf 123709890978005) (lf 3539273)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 15570862244) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 14228414548) (lf 10134560903) (lf 10134560903)) (lf 56627600613383) (lf 1794253) (lf 1908953)) (node (node (lf 1204243) (lf 12885737536) (lf 1204243) (lf 1204243)) (lf 11879702671) (lf 8265082710607389065360) (lf 3391773)) (node (node (lf 1261021641035644936) (lf 1032299) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416622745) (lf 8265136760400524181660) (lf 3539287)) (node (lf 35736342749213) (lf 141300197744829) (lf 62129453998121) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 101716168319113) (lf 14027432077) (lf 139104060407996)) (node (node (lf 46732801155093) (lf 1925187) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 188022797295638) (lf 3162411)) (node (lf 87421711769747) (lf 35738221977645) (lf 123160269373646) (lf 3309933)) (node (lf 53330676293649) (lf 1613893) (lf 1941613) (lf 86871887822876))) (node (node (node (lf 92919001391241) (lf 105565196386356) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 16040714439) (lf 141303419248833)) (node (node (lf 99516071190661) (lf 138551887888456) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 14967087323) (lf 3473719)) (node (lf 85837127663781805736230924) (lf 106115557138589) (lf 123709890961569) (lf 3391869)) (node (lf 123708011454621) (lf 47834058006599) (lf 69826572574799) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6fc4a4c39d076d 0x253620184dc9297 0x253e204854b09b9 0x254635a87790e91) (w 0x8a419249538ade 0xea43334955820a 0x1a7c39a84e292af 0x153c4acc1410d62)) (q (w 0x25762a784e292b7 0xdfc4afc337063d 0x258e3c2873492c3 0x107c27189658e2e) (w 0x16c24b3c4030b7a 0x1a6639d86990eb2 0x100c2de823d09c6 0x25ae3c286f892d3))) (q (q (w 0x25be196896d8d62 0x25ce06f8971827a 0x1dfa4bac55312ad 0x8dc19549778f02) (w 0x88413a8979874e 0x1a1434586c70dc2 0x25ee00086830d12 0x19924bec1210279)) (q (w 0x17a432c497f8bf2 0x604063816a9303 0x260e4b186b08303 0x17c0a0898589be) (w 0x1a5c3c38666930f 0x156c22646978e72 0x49419649898aba 0x26363c287829317)))) (q (q (q (w 0x263e095812d0029 0x137a4c8c12509c1 0x4942ac89938d2e 0x265e1f984d4932b) (w 0x218a4aec11b12b9 0x17a444a4999868e 0x17a4487499b9126 0x22f24cfc90d133b)) (q (w 0x231a4d0c6710cde 0x268e4d089290cfa 0xa224d2c1ed02ad 0x55a1d6c3ab075a) (w 0x13b444349a783d6 0x13b445c49a9910a 0x13e447849ab916e 0x13b43e649ad89e2))) (q (q (w 0x23d24d7c9ad0f96 0x1f424d8c4f909ee 0x26ce4d887cb09e6 0x1afa4dac341134d) (w 0x40c26946bf8f02 0x26e619f864a936f 0xd1c4ddc5d30c95 0x222c42f88950cde)) (q (w 0x1e1439649bd910a 0x251a396c4c90e6a 0x1e0438449bf8cb6 0x26661a289989383) (w 0x192c48085cd1289 0x251c33888c89387 0x271e4cc864a938b 0x272610281eb102d))))) (q (q (q (q (w 0x272e43584eb10dd 0x1e0c4e6c7850e89 0x1cea4e8c573139f 0x1cba4e9c7590ee2) (w 0x171c3e5472f8f02 0x275e1f8843293ab 0x1cd24ecc5cb0b35 0x15b62b689cd939a)) (q (w 0x1d324edc9cd09b9 0x277e38789dd8e9e 0xd0c3e249e18ae6 0x13424ccc9990f7e) (w 0xd1c42f49e387d6 0xe7c33349e5867e 0x27a619e89ba93cf 0x10d24f5c7850e0d))) (q (q (w 0x25ac38349ed896a 0xeec4f8c32b13df 0x27d62e6864a93e7 0x1fca4fbc3470fc9) (w 0xa224fcc7e70206 0x13e444249fb85e6 0xadc159832a93fb 0x27fe18083d28567)) (q (w 0xcaa500c1e10361 0x12d42c84a038df2 0x21ac081885e940b 0x23c40818884940f) (w 0x282e3c287689413 0x40c4504a0d8ea6 0x17a43304a0f90fa 0x1a4634886ae9423)))) (q (q (q (w 0x1abe48781031129 0x284e44b81031221 0x9c250ac22b0639 0x40c4864a178456) (w 0x1d142b94a199126 0x1b943a187269437 0xc7a50ec2750872 0x11bc26e4a1f81ee)) (q (w 0x2886112832488df 0x1b9a511c3810cb9 0x1972373c2750d2a 0x273c4ab4a25871a) (w 0x7840a84a278ae2 0x3ec07e88869453 0x14e426949f993f2 0x28b60f088069457))) (q (q (w 0x10d2517c9df0775 0x1bc2518c43308b2 0x17b43304a338f02 0x13e44794a358a76) (w 0x28e62a68572946f 0xc7a51dc5391449 0x1e0a51ec109071a 0x28fe1dd89eb93d6)) (q (w 0x2906445820510fd 0x205a521c30104e1 0x9b2522c1f903c2 0xa22523c215042e) (w 0x1e143a94a49853e 0x29362f486289497 0x1e0a372c6e504e9 0x14042c547839416)))))) (q (q (q (q (q (w 0x293e2998a249417 0x11f427f84610899 0x25fa528c58f0b22 0x1cd426f4a5393d6) (w 0x29563a287358d3e 0x263c40a4a578ae6 0x9ba4c7c84311aa 0xf4a52cc5d10602)) (q (w 0xeda52dc1f7070e 0xfc426a4a5d93de 0x2986040815094bf 0x55a531c1d50ae1) (w 0xfe426a4a658102 0xca64f7832894cf 0x221a534c45d0b35 0x21f2535c7cd067e))) (q (q (w 0x1f6a536c7c3067e 0x1a7c5014a6f8c6a 0x27ce1cf89f29407 0xcaa538c39f0655) (w 0x1dfa539c39f14ba 0x1e0436a477f9382 0x3e40ac49c18de2 0x1b5c3bc870a81f3)) (q (w 0x29de12983bd14eb 0x1cfa53cc4630be9 0x29ee38184e50d3a 0x29ca53ec3f10b3d) (w 0x13b452f4a7f83ae 0x2a0e10c82529503 0x1c0434d873d09b9 0x2a161cf854d0656)))) (q (q (q (w 0x1e1c39cc7790e71 0x1c62544c4dd150f 0x1d263a48a8b8ef2 0x2a3e2b98a8d8842) (w 0x1e1c37ec7790df9 0x2a4e333832b1523 0x1a2254ac0610f1d 0xa942fa4a978eee)) (q (w 0xa2254cc59b0b3e 0x1de436b4a9b8716 0x2a6a54ec76d0daf 0x2a5c3914a9b86f2) (w 0xcba54bc4390002 0x137254fc69f0df2 0x18cc3ed4aa18a9a 0x2a962f8859a9547))) (q (q (w 0xc72553c5f10b39 0xe3c144422f845e 0x8ac2ce4aa986f6 0x2ab64e786669557) (w 0x29e2349c6950d25 0x9c42cf829f0c4a 0x1a5619e822b0b3a 0x1e2c53cc9dd0ad5)) (q (w 0x2ac63a7873c955f 0x1c541f34ab38e02 0x3cc18f43e78d0a 0x2ade1cf8a92956b) (w 0x2a4a55cc6330f99 0xcaa55dc5530752 0x2af639e869b0e02 0x15bc55fc9df076d))))) (q (q (q (q (w 0x276e4ed856e9583 0x15ba561c4950ae9 0x1cf42704ac5939a 0x2b1e19887010d36) (w 0x1cf434d8701065d 0x1cf609084e30d37 0x1c724adc11b12b5 0x2b2e36d8ac98e9e)) (q (w 0x1254566c2570842 0x29ca567c2df0b7e 0x1a7435d4ad186d2 0xeb2569c1430d77) (w 0x7941e983d10706 0x2b5e24d857295ab 0x256cc0d90fcd 0x18a2344c68b0d12))) (q (q (w 0x254c0a144bf897e 0x254e02e81408d17 0x1b7256dc0cb0991 0x2b7612b86dd8d3a) (w 0x106a381c69d0e05 0x108256fc5750e92 0x18c570c4950b7e 0x1bde34e86f695c7)) (q (w 0x107a370c6e104e9 0x1c8c21c4ae580c6 0x2b9e1b882888e47 0xe261c483770511) (w 0x1dba574c4970f69 0x2bae3a5876f8ee2 0x2512576c5750c3e 0x1412577c9470cda)))) (q (q (q (w 0x1e043594af182c6 0x18dc42f46f18de2 0x2bce06c87f08f03 0x1c4430f869d0ee9) (w 0x1c2c37e8a708d3b 0x2bd6150831e8dfb 0x25ce08c83a912e5 0x1a7e34f86f914e1)) (q (w 0x1adc38dc7710e35 0x2b6606f8ad895ef 0x21fa57ccaf70285 0x1a7c3a24afb8c6e) (w 0x1e9234fc1dd0ae6 0x29ca57ec4950936 0x44c1974aff86aa 0x2c0e38583ba9603))) (q (q (w 0x2c16031805f0f31 0x2b860318af915c1 0x2c1e0a189510ae9 0xcc2584c5f30b39) (w 0x7443f54b0b8232 0x25b40a04b0d83ba 0x1cbc359496d8662 0x1a143418000961f)) (q (w 0x2c4631b88948d0b 0x1382589c3a91615 0x2c5e0908b158d36 0x1adc36cc7710db1) (w 0x41f386829633 0x25f44c184e087cf 0x15ba58dc1210d07 0x7442b74b1d8a26))))))) (q (q (q (q (q (q (w 0x2c8602e87a8963f 0x502591cabb1029 0x4841974b25823a 0x256e0e2895a964f) (w 0x1c2c35ac7790d69 0x2cae1ce83309653 0x2cb62a68ac51541 0x202a597c5130fd1)) (q (w 0x1640a14b318236 0x260c0a04b3381b6 0x1d142b74b359542 0x2ce61fc859e966f) (w 0xef459dcb290281 0x74428c8b36967b 0x2cfe06d8142966f 0x27125a0c635118d))) (q (q (w 0x27342b94b438c6a 0x2bdc0a049cd89c6 0x2d1e1fc84d8968b 0x13425a4c3f1086d) (w 0x153443d4b4b87e2 0x2b4c3a84b4d90da 0x277e4ef857495a7 0x1c5a5a7c4951399)) (q (w 0x18dc4874b518f0a 0x2d5628987fe96a7 0x2ec05a845f0979 0x2d663c286d296af) (w 0xea44ca46f98df2 0x2d7631b891096b7 0x192a5afc6371205 0x7a40ab4b61868e)))) (q (q (q (w 0xe741954b638102 0x1ed403f887a96cb 0x44c58a4b6782b2 0x2dae042815896d3) (w 0xef25b6c4f9068e 0x15d43a6874f0e1e 0x2dbe16e83bc8e9b 0x2b9a5b8c633110d)) (q (w 0x8c41904ae786fa 0xca619483ba96e7 0x19bc5bac635128d 0x118c2ce4b779256) (w 0x2b2c20f4b798b3e 0x3640e78b1a96f7 0x2dfe54e825696fb 0x2e061b481cf0779))) (q (q (w 0x199a5c1c1e116d9 0x50a5c2c5590746 0x16fc12b8b879632 0x18c12b4b8980c6) (w 0x192a5c6c5bf1717 0x15642714b8f8b8e 0xbb45734b918806 0x1fa25c9c3d1079a)) (q (w 0x14ac2684b9581b2 0xc725ccc4e9172f 0x2e6e325865b0b2a 0x198a14fc29f0cb5) (w 0x1e0c30e4b9d8bf2 0x1e1a5d0c663173f 0x2a1c3354ba38ef2 0x1e925d3c4df174b))))) (q (q (q (q (w 0x2b9a5d4c06300ba 0x1d6a5d5c381127a 0xe0c1444bad8e9e 0xf7c2d0438386e6) (w 0x2ec62e38434975f 0x2ece2d989d309c1 0x227a38ecbad0e39 0x28342d64bad8b8e)) (q (w 0x1de43b64bb58c2e 0x2ee63ab8617176f 0xe941d385551439 0x198c23584530bc6) (w 0x1e1c30e86170cca 0x1d5c3c287790ed2 0x17e411e85b30ea6 0x2ef63b4861c9777))) (q (q (w 0x55a5dccbb90b5d 0x941904bbf8082 0x255a5e0c0ff02b2 0x1bfc19949578ab2) (w 0x1de43c3866a8667 0x494199466b8eae 0x19ac2d743338752 0x2f0e1d485590cd7)) (q (w 0x16425e2c55b02e1 0x2f262978bc78952 0x24025e5c3811735 0x2e8c3ab4bcd8b8e) (w 0x22444c488089747 0xbec1d649899106 0x1d625e7c3cd07a6 0x17044a147598ee2)))) (q (q (q (w 0x2f4e251858e97a3 0x24325accb590ea5 0x3e25eac8f10b9a 0x165c26a40f980f6) (w 0x2f66243859097af 0x24744a385591041 0x55c011815297b7 0x2f7e07d832497bb)) (q (w 0x187c38ccbb70e31 0x2ede03084990846 0xeb45f0c2bb07a1 0xeb25f1c37d15ce) (w 0x2f961e683d305f2 0xeb417680a10595 0x2f941be8ae717c6 0x2f9e54384de97c7))) (q (q (w 0x2fa601180250649 0x241a5f5c5e90cb5 0x23f25f6c90d0bf2 0x293a5f7c91b0806) (w 0x2f9c4ab4bf18cee 0x13525f9c55912af 0x11742c84bf58206 0x1a4e349800097ef)) (q (w 0x2fe64a282e10f69 0x2b1a5e1c5f91785 0x247c4808bfb8806 0x17043254bfd9162) (w 0x22b4092881e97ff 0x300e04d80ba9803 0xe4a602c5c30c61 0x27ac3344c078502)))))) (q (q (q (q (q (w 0x302e2fc83b91813 0x17e430e87190841 0x2bd41904c0d8932 0x14001812e95eb) (w 0x1e2c55884e4981f 0x15641d18c0a9823 0x304e2fc86169817 0x305616f82dd0f61)) (q (w 0x1f62388c7130e21 0x2eca60bc78f05c2 0x250a60cc5f90806 0x1eb260dc7b305c2) (w 0xf4260ec93105c2 0x22b260fc1f3075a 0x2d4420f4c218b82 0x1de43ab47538ea6))) (q (q (w 0x1de629584d28eaf 0x2d461c283750511 0x1352611c475086d 0x4040ac8c25804e) (w 0x30a617088c4984f 0x1c4c3624c2b8f3e 0x30b62c986588d8b 0x27d25ccc52b1732)) (q (w 0xda43f44c2f89e6 0xda43fc4c31915e 0xda43f84c339266 0x14ac4c04c3591fe) (w 0x2e141d18a3e986f 0x208409288ae947f 0xdf417d83d29873 0x30f61c0831e9877)))) (q (q (q (w 0x1042306c5dd0c19 0xf6c1fd441187ba 0x93610b824c87f7 0x17d2207c3dd081d) (w 0x85411945f58bb6 0x30be33c8c2e8467 0x179a4b0c0fb12c1 0x84c12445e78bae)) (q (w 0x91e10982468493 0x18221f4c3d707d1 0x176430346098bb2 0x88610882208c0f) (w 0x2e42111c2110445 0x4945954b918236 0xa7e1c5829e9657 0x29421c5c9b11379))) (q (q (w 0x7bc5f249bd87b6 0x2e663378b9894a3 0x2eda237c55708dd 0x16e460c4bb785c2) (w 0x2f8e0f78be297cb 0x2eea606c5b91819 0x8444bd4bbb8b76 0x1a3e347800092f7)) (q (w 0x2343c6870001 0x1b7c13a40018d1a 0x9d637182748d1b 0x10e215cc6e90571) (w 0x1c9421c46df8e42 0x1ba639384388dc7 0x11ca21cc7290871 0xae2239c7850e56))))) (q (q (q (q (w 0x1d3c35c42b98ee2 0x1b0e3a786c28d73 0x1a9a360c7130d81 0x1dec34646a78e26) (w 0x1b263be86c88d1b 0x1b7a343c77d0d0d 0x1ddc35146df8efa 0x1aae3bb86aa8d47)) (q (w 0x1b3a365c7770d95 0x1d9400046cf8eee 0x9d63b282748003 0x1a92371c7650dc5) (w 0x1d0c35e46a58e86 0x1a3e3a1868e8d7b 0x52374c7430dd1 0x110c00a471391c6))) (q (q (w 0xf6e1ed80148887 0x52390c8e10029 0xf7400a43d587aa 0x10f621e801487bb) (w 0x52224c4490029 0x233400a472590ce 0x1ca646880148e4f 0x52395c8b50029)) (q (w 0x23bc00a474391d6 0x1d9647380148e9f 0x523b8c8d50029 0x237400a4777913a) (w 0x1df63e480148ef7 0x523c2c8d90029 0x1e8c00a47c99106 0x563f780148f47)))) (q (q (q (w 0x1132009c0130899 0x2422647ef906e 0x3e007844c8013 0x1c4a226c8510fdd) (w 0x213c390471390a2 0xf5641a83d48e43 0x1c9a392c8270e49 0x20fc39447279076)) (q (w 0x1cae419872a8e53 0x1d3a3a1c8590e85 0x21543b2474f90ba 0x1dc642187708ecb) (w 0x1dea3bbc82f0eed 0x1ef43be477b9096 0x1e1642387848efb 0x1e8a3e4c82b0f91))) (q (q (w 0x1f8c00a47978f2e 0x1e8e2df8bb6802b 0x1ffa34ac5c90d29 0x2d223f7c36106c6) (w 0x262a41bc4b50b86 0x1c0c1964867873a 0xc8244ec78d1107 0xea44c548b58456)) (q (w 0x3c40808724919b 0x12d42e8843491a3 0x2214201888c8ba3 0x224c2fc888c91ab) (w 0xe8c1ce88b091b3 0xd8c1b487e691bb 0x238e283857091c3 0x2b0a473ca7504a5)))))))) (q (q (q (q (q (q (q (w 0xb1c05a48eb83ba 0xac18e48ef857a 0x2ede24a84229693 0x50c587cb0f0991) (w 0xbe417682889833 0x30fe08a868885db 0x199a620c3a91025 0x124421c4c438a92)) (q (w 0x3540a14c45891a 0x5041938256988f 0x312e16f83bc9893 0x31362eb85d90c2d) (w 0x313e109821104a5 0x312636e86bb1891 0x1d7e374875f0bcd 0xcb2628c9cf0add))) (q (q (w 0x15242b74c53822a 0x96262bc50918ab 0x1c1262cc219009a 0x1ab213ac36f04ea) (w 0x143462a40018002 0xbe617c809686df 0x1ab63cf81e30fd5 0x19a2382c23d0b61)) (q (w 0xf5262ac3a90aa6 0x10c262dc0f70216 0x4242694c5d881a 0x278a630c53918bf) (w 0x42c2694c638a6a 0x319e066868e98cb 0x2400780130e55 0x31ae11d832e98d3)))) (q (q (q (w 0x2504004800f0e9d 0x23c03b80bc98db 0x300e0358c02811f 0x15d2637c5f90b59) (w 0x47461f4c718922 0x31ce0318140987f 0x31d60fd81e50f25 0x69263bc1190659)) (q (w 0x26343334c798d8a 0x31f606584d298f7 0x31fe15782b10cc9 0x1bae172868d0dd5) (w 0x3206109821104a9 0x16c2000c00101d5 0x3740a1403b8076 0xdfc3ff4c8380ae))) (q (q (w 0xe401d4c858702 0xee24487228073 0x1472643c3810639 0x1a243a080d1019a) (w 0x198a644c7230dc6 0x18c2104c8b8bb2 0x15cc2368662991b 0xbc1ed446d8aa2)) (q (w 0x324624b8422991f 0x952592c0511649 0x42c3a14c93803a 0x325e36c8256992b) (w 0x32660a18b1904b1 0x2eae1c088591755 0x31a2647c215191d 0x4641974c699186))))) (q (q (q (q (w 0x135423085409937 0x28c25380b8993b 0x181e3b38606993f 0x1b92650c9510281) (w 0x1dc2651c2cf05aa 0x24640098009001e 0x1d263a48422994b 0x29d412b4ca78ae6)) (q (w 0x3dc52f4ca98776 0x32b638883b69957 0xeda546ca8d0ae9 0x50a657c6b50e16) (w 0x26343344cb19652 0x32d660483ba9967 0x95a65bc96b0659 0x1c6c2114cb996b2))) (q (q (w 0x8f412a4cbb8d6e 0xc140f783ce997b 0x32fe2fb8662879f 0x2c4c660ca9112e9) (w 0x314662886669987 0x952662ccb10775 0x1c0c3ae4cc79632 0x15442a486e89993)) (q (w 0x15442a487229997 0x280e50186d2999b 0x31b64a0801318d9 0x28d2659ccb30e89) (w 0x50251ac66d071a 0x334612b8ccf9632 0x1d443888c490775 0x2b9a624c2df0ae6)))) (q (q (q (w 0x29445f18b930592 0x14642b74be383de 0xbec177828899a7 0x335610a831c85f7) (w 0xc8266bc1fb07a5 0x25442b94cd9821e 0x15aa66ec14319b7 0x42c00a47498e92)) (q (w 0x2f8c3d340158212 0x337e41f890b1026 0xf72670ccb70e0d 0xfbc21b4ce381ee) (w 0x3dc00a43ef895a 0x33961cf8cb6802b 0xfba581c6b51605 0x1c1c1dd407780ee))) (q (q (w 0x30a21f7c39f19ca 0x8f41944c2985ba 0x33a64b5833099cf 0x32a2675c0f709a9) (w 0x1b5c5414ced847a 0x2d265a4831e9507 0xca2677c98d0cc9 0x294c1dd4cf1873a)) (q (w 0x144c51287e899e7 0x273c3314cf58a0e 0x26c05a49cf8ade 0x33e608c881499ef) (w 0xcb2648c05f1921 0x69a67dc119073a 0xcaa67ec119073a 0xcba67fc39b0486)))))) (q (q (q (q (q (w 0x1b843478c3f048a 0x1d43954d018dca 0xb341374d0380d2 0x10644654d05846a) (w 0x2fd2683c3d907ae 0x2044344d0987e2 0x173433d864a9a17 0x27d627689f49a1b)) (q (w 0x343e0ed84970ae5 0xc7a58ec1d71639 0x12742c74d1181f6 0x64c04b4d138aba) (w 0x2ec14e802908ce 0x11f42084029816e 0x1ec07f81588327 0x4ac0968724853b))) (q (q (w 0x17a4339865888fb 0x44400580889a2b 0x34662018c0c9a2f 0x2a3a68dc0270e49) (w 0x29542b74d1d8806 0x348620189da9a3f 0x562691c5f30cb5 0x258c4a64d2580e6)) (q (w 0x34a602187249a4f 0x1c92695c49b15d9 0x564095812d00e6 0x4b40ab4d2d82a6) (w 0x34c603381e91a5f 0x154c699c5f90cd1 0x3bc3924d358746 0x187457585749a6f)))) (q (q (q (w 0x34ee3388bca9a73 0xfe0a9803f02b1 0x135a69ec5e910ed 0x1d142b544d78b32) (w 0x2e962fc8ba49a7f 0x153c2b94d41929a 0x2e8c2d74d438396 0xdcc1768ad49a8b)) (q (w 0x351e09084de86e7 0x17fc1ff846f08e5 0x274c2d6446f92c6 0x274e3c1861488e7) (w 0x8ba1b9c37314a1 0x139c5a5422f86fa 0x352e02f8d189a93 0x10826a6c96309c1))) (q (q (w 0x2e8c3324d4f8e2e 0x354e2a284de9aa3 0x355628585471a3d 0xcaa6abc4b50b1d) (w 0x4842704d598426 0x357602f87a09ab7 0xf6424384bb0836 0x35740a04d5f87ae)) (q (w 0x27fe19a89fe9abb 0x233a6b0c39f11d9 0x35964748d638c66 0x162a6b3c637119d) (w 0xb42694d698cfa 0x2c3c09e4d6b89a2 0x35b61028d68961f 0x1e3436283a90349))))) (q (q (q (q (w 0x1e826b7c9750aa6 0x13402f826f05fe 0x35ce31b88809ae3 0x35d63f68163101d) (w 0x4f26bbc0d710ce 0x77409e4d7981ae 0x7140e88d749af7 0x50403188649aeb)) (q (w 0x35844594d7d867a 0x13a46b34d7f9ad2 0x360e34b84e49b03 0x36458d4d858ab2) (w 0x36262768d6a9b0f 0x362e06c85130991 0x134c6c6c0c707a9 0x362628084ed1b12))) (q (q (w 0x363e2a6839f0d2d 0x173c46d870510c9 0x16dc20c849511ca 0x1d6438d83d707b2) (w 0x364e31a88809b23 0x35ac6c64d95867e 0x365e28084f109a6 0x30426cccd73119d)) (q (w 0xf640928b850ab2 0x366e0f6858a9823 0x366a6cec3d91ab5 0x36743e38d9b89ee) (w 0xf6455088d70cde 0x366e3378d9a9b3f 0x25f258ec54d1639 0x366c3e381cf01b2)))) (q (q (q (w 0x1aec3a28b1d11ae 0x1fb46cf873f12c6 0x367e280850302c6 0x1f1c33784f70b15) (w 0x6e40e581c311ae 0x139439f86c5034a 0x367c40781250ab2 0x56c1ec863311d2)) (q (w 0x1b161cf85010a06 0x356c6cfc8830e7d 0x233c6cb87c70242 0x36861ec839f0d8a) (w 0x35c3d08be31101 0x35d42a6813d130e 0x13a431d864311ae 0x5a43f683d51ad6))) (q (q (w 0xcb41d4880f02c6 0x356c39f87030d76 0x365c46587c70242 0x237c41a83d91b12) (w 0x23b46d088b30a02 0x35d63388a22930f 0x35ca6b6c4f71ad9 0x233c31988e91aea)) (q (w 0x23b46d088b3130e 0x261e280889b11a6 0xf526c4c1011b19 0x70468f4d8d81fe) (w 0x26da6cbc1250a9e 0xfcc26c4da189d6 0x12d446543f3820e 0x26461ec89909b47))))))) (q (q (q (q (q (q (w 0x1a5a6d2c33b1169 0x369e1ec8aa10a9a 0x49463ccc790e7d 0x5b26d4c9910a9e) (w 0x36126d5c1f903da 0x13926c2c12507b2 0x36b61ec8c7998f2 0xf526d7c3d909c1)) (q (w 0x128c6d8c0130012 0x36d646f845b1b67 0x36de2c7847b036d 0x36e60fb81eb02d9) (w 0x19826ddc2a50465 0x7ac0a94dbd870e 0x57c3f64dbf8682 0x370e1ec87049b83))) (q (q (w 0x36ca6e2c3870cb9 0x31c6c64db3895e 0x371e29c865e9b1b 0x3726063810707a9) (w 0x16b26afcd5f1b45 0x29f26a8c5f91aa2 0x17a42ce4da38456 0x37066e0880e9b97)) (q (w 0x23b41cf8da711a5 0x13a42958d6a9b9b 0x373446b4dcf87aa 0x17c432f4dd19b9e) (w 0x37366e688b29ba7 0xeec2b986110cd1 0x2ac438887450f16 0x2a842a6873f12c6)))) (q (q (q (w 0x37562e088e48c23 0x35ca6e6cdcd1135 0x375e1a78171071a 0x37660908d9f1b39) (w 0x376e33785330cb9 0x3645874ddd9bae 0x234c3e38121039e 0x21926efc3d709ee)) (q (w 0x22045a4833d0f46 0x129447287a10c6e 0x344c2c788cb1b6a 0x141c6ef855d07ae) (w 0x378658d88d28f47 0x6e40f687c701b2 0x14bc2ef80090f46 0x1fb40b6865d0cb6))) (q (q (w 0x235c3378dd71bba 0xf646e888cf1b9a 0xf544c3889b11be 0x19bc52747a39166) (w 0x2d2619c8b489b9b 0x19726e8c5391acd 0x37441c38dd78ce2 0xf541c38b491102)) (q (w 0x12942c74dd18f46 0x378e2e4864a9bbb 0x260c09e4de58686 0x378606b8de09bcf) (w 0xf326f4c3d903a2 0x37a43e383451b72 0x18dc4678dcf11ae 0xd3c1a88b491102))))) (q (q (q (q (w 0x19c46e887ed02e2 0x261c44d83d50f46 0x2c421580888f47 0x192c0aa8de509aa) (w 0xd1427883cb079a 0x35c6f3895c8857 0xc7c4aec88111a6 0x2d2608c81c107b2)) (q (w 0x4645a4833912b9 0x235c0e0842b0f8e 0x10ae33883d90a56 0x4640dd83d7161d) (w 0x8141e6495d81b2 0x14fc4ae87c7068a 0x203c3f6842b119e 0x141a8816702ca))) (q (q (w 0x141c33880c9018e 0x8140a9416588ca 0x29220b3c34509ee 0x20d41e683d3057a) (w 0x7ac0b7442b91be 0x25761a2842b03ee 0x6e40c28de10fd9 0xf6418f842b1102)) (q (w 0x1382215c95d0f8e 0x29261ec81d11bce 0x14ac467872d1b39 0xf5c06b8a4911ae) (w 0x2c6a396c1210a0e 0x235c46781c501be 0x57c2998539101e 0x234c1ec872d0fda)))) (q (q (q (w 0x1f1c21583391102 0x197432d816512ba 0x23b20b2c0c70ce2 0x1fb40eb842b965a) (w 0x141c297853b11ae 0x2982396cdd307b2 0xcfc18f495d83d2 0x10ae1ec842a9493)) (q (w 0x72c530c1d71b81 0x2d26283842b161f 0x203c3d0855d1bb9 0x36e60dc81bf03a6) (w 0x361c3e38a491ae5 0x14ac3f688cf1b72 0x2d2446b866f0a66 0x18425a4c0c707b2))) (q (q (w 0x23944768d8514c2 0x1974337866d11ae 0x18466b083d91692 0x1f1c2788a491b31) (w 0x220e39f88830242 0x220c530caa111d9 0x18446b083d911ae 0x237c063872d0026)) (q (w 0x14cc6ef87ec9107 0x13a432e88cf0a0e 0x4c30888830cde 0x59445988d30e5a) (w 0x379c272416591be 0x1cb619c831e8c23 0x235c6c087791acd 0x1cfc381898a9107)))))) (q (q (q (q (q (w 0xb9c0444b4989ca 0xf440a784f905da 0x5bc1d681eb02a6 0xe1c1c28b51068a) (w 0xd3c46f88350ce2 0x36061ec8b2c82df 0x10aa6c2c5c910c9 0x235c4678b0f0a26)) (q (w 0x57c3f684f709e2 0x36662898d808857 0x233c26985071b01 0x7b446b88ed1b32) (w 0x31c21581530372 0x10ae0af87ed0192 0x235c2838b0f1b01 0x31c278877909a6))) (q (q (w 0x23b419f88811ace 0x2642215c8b30856 0x264643387011562 0x234c459842b101e) (w 0x324063800502de 0x1cbc6c540c982ca 0x2df43f6416f8e12 0x18dc440838d0857)) (q (w 0x35841db4b0f87b2 0x1cfc0e783550e22 0x2df61ec87ed1ab6 0x70c2748da911ad) (w 0x62c40784d3073a 0x2c3c4678b7d02be 0x2df6063815b11a6 0x4841ec81d10d05)))) (q (q (q (w 0x358627487788d07 0x234c06b86831105 0xe1c1c087ed1102 0x3243e38b7d1166) (w 0x226c3d180c702ca 0xef445940c9930e 0x21941378d71059a 0x1346c88d7d00c6)) (q (w 0x327426941658282 0x59446584ed0d07 0x1aec388873b046a 0xf646ad873f0242) (w 0x18d44408c5b11a6 0x1fb446b81d111d2 0x234c1ec8121162a 0xda439688b282cb))) (q (q (w 0x220462d816506aa 0x5963f688e90c6a 0x1f1c6c484f10d05 0x13c4533416582ca) (w 0x299a3d1c3d51b92 0x3240b283d51b92 0x2192441c89b130e 0x1cb44404a679b86)) (q (w 0x364a62dc63516fb 0xe2262dcc5b06fe 0x255413682710576 0x237c41a8d7d0452) (w 0x13403188651b26 0x316c45981dd0282 0x1cfc39d86bb1b22 0x234c46581211ab6))))) (q (q (q (q (w 0x1e8c3e3888309da 0x235c47483d907aa 0x261c06481651b92 0x35bc47647a39136) (w 0x234c3e38121038a 0x234a441c8d709e2 0x22cc0e2839d1b52 0x2204524872d0f8e)) (q (w 0x220c269818b0c6a 0x37243d1815f101e 0x261c0ad889b02ca 0x59646b80c911d2) (w 0x22ca3d1c5bd1b85 0x33841db488383ba 0x358a64ec36318b7 0x59606488e902ca))) (q (q (w 0x299e2db85cf14cd 0xeea6c0c1cb0add 0x237c6d94d8985ba 0x232c5b688649b33) (w 0xe4c2dc85bb03f2 0x292457a88db069e 0x220433c8d8d11ca 0xec46ca86350c96)) (q (w 0x36a62db84f711d2 0xd146d9c67d0c95 0x36a44594db989ee 0x2d226d4c5b71b72) (w 0x162a5a4c39d024a 0xd3c1c981f90316 0x62e27b8a4915ea 0x354257acba30b59)))) (q (q (q (w 0x354646d8ba387b2 0x36340c5867911ca 0x23b41cf86351102 0x5946ca83b11b52) (w 0x62e44d80c911d2 0x55c06381ab025d 0x232c432808516da 0x15f446d85b90b76)) (q (w 0x13dc6a885b70c96 0x62c1cf81651b2a 0x6ae44d80c911d2 0x19e43258a6711b5) (w 0x1e1c3ab81ab11ca 0x5946ca84f713ce 0x151444d80c911d2 0xf420c5c8ed0316))) (q (q (w 0x199416681ab872a 0x1d643b487890c3a 0x236c2fc85ad1496 0x163c2438db511ca) (w 0xd1427b83d91ada 0x36e42db82050cfa 0x17e457a8b9c8afb 0x236c6ea8a6787b2)) (q (w 0x15f42a28db90b6e 0x261c0c588b311da 0xce46c9418b82ca 0x1e244f3857d9166) (w 0xcf46c94af58eb2 0x2bd46e188651aa3 0x13a46b14af58a8a 0x2bd46cac64b1b1b))))))))) (q (q (q (q (q (q (q (q (w 0x2bd646d86790b82 0x21946e180630ea5 0x363432585cf11b6 0xf5c1ec8c2f1196) (w 0x8f446d47538cf2 0x2194459836914e6 0x18d4440833d0672 0x161c0dc81850fda)) (q (w 0x36340c2c6790b1e 0x1d4e6cc8af50ea6 0x36b257acd8d11d1 0x36ba6d4c3a90ab2) (w 0x236c09085f908e6 0x358a6d7c3d911a6 0x57c1ea82311672 0xda40e187ed101e))) (q (q (w 0xe7c38883b50776 0x1d4c6d788e487ab 0x261c0b2818b0f8e 0x1d4e44d80c911d2) (w 0x36526dac12109c9 0x36744694dc18b6e 0x279c3c387391b93 0x370433e88b31b9f)) (q (w 0xb7c1ea4dc18a8a 0x1e3419e886507ab 0x16dc31a89e71102 0x236a6e8cdc10a8a) (w 0x22cc1a188650b76 0x36d26e0cdc11ba2 0xea463b4dd187b2 0x37466e888d298ef)))) (q (q (q (w 0x279c45983391b29 0x22046e88ab10f16 0x370447286790c6a 0x6126cac5b70a8a) (w 0xf544724dc19b32 0x236c1cf897e87ab 0x19f433c88b311ca 0xf544324dd18c96)) (q (w 0xce419e8dc11166 0x18cc46784e91ba2 0x2ac43c586351102 0xf566ca85b70e7e) (w 0x37226cac52909b1 0x324474875307aa 0x5940c587c7130e 0x18d447440c99136))) (q (q (w 0x62e5588d5a82cb 0x236a064c0c911d9 0x16e447243d59b86 0x261e2dd8ba28ea7) (w 0x6946e0c6c30e01 0x69608c8cfb073a 0x167a6e1c39f1745 0x22ca553caa707f6)) (q (w 0x6e40ff8dad073a 0x25946ad4dad824a 0x1f1c2df8063083e 0xf6419e833f10ca) (w 0x79c2c5496587ae 0x35f419c88829b93 0x22cc2dc8dc29107 0x19e433e88ed11ca))))) (q (q (q (q (w 0x8ac6e68cd89afb 0x219419e8d8d11d2 0x1d6431b87a31102 0x1f1c4658d9d0e76) (w 0x13a427b84f3119e 0x336646b80030016 0x192c32e83170ef1 0x2e665cc8d8d8a56)) (q (w 0xe040b886c51165 0x2e6c476834f071a 0x1b166be88e512ca 0x192c32d83150b39) (w 0x1b142e089658bd2 0x1b166be8b99119e 0x37343e3842b1165 0xf64325833f0672))) (q (q (w 0x336400586c48857 0x140c6cd46c591ae 0x61c0b8816b021a 0xc005865d069e) (w 0x14ac46d86c51afa 0x5ae46b8d6111ae 0x140c23b84af001d 0x359a0c3c58b0b22)) (q (w 0x236c362888102d6 0x36ac09681b682d7 0x17c0a046c58016 0x6e40f88d5c9733) (w 0x1d4e3a984189abb 0x35742c784870946 0x1cfc39d86bb0e36 0x15741eb83d91ab6)))) (q (q (q (w 0xd4436287c70242 0x5b40b8855d014e 0x233c294852d001e 0x2c46f85010c66) (w 0x1b1646b8d7d19b2 0x16440c384870ea5 0x1cec35d871b1aba 0xf640908d5b0e7e)) (q (w 0x299a6aec3d711be 0x151447288ed0b72 0x1f1c0f6858b030e 0x15920c3c8df1aba) (w 0x162c2c8850308ee 0x26464c888b294cf 0x5b26aec80f040a 0x56c2a285031b5a))) (q (q (w 0x357c3a94d9b901e 0x1c6c6cd8587090e 0x35743e38d5b0e76 0x23a4362818714ce) (w 0xf5c1ec8d7d02d6 0x236c66c88d70016 0x36a4476416b91a6 0x235c0ad8a670372)) (q (w 0x203c09288db19b2 0x2df4459418791a6 0x23a44768c110c6a 0x5b41a785330312) (w 0x2c0c3850102e6 0x5b6469880f11ae 0x203c0b6867d1321 0x1a520b6c8d711a6)))))) (q (q (q (q (q (w 0x22044c3886500e2 0x23944598635073e 0x19e433e88ed11d2 0x360a0b9c8df0cde) (w 0x1f1c09081850a8a 0x239425a8c2f067e 0xf644f48865130e 0x2e3a0c2cd93073e)) (q (w 0x22cc31a88810672 0xce45e54185830a 0x1b161cf8986830f 0x10ae2158d8d119d) (w 0x7b421a89bd086d 0x37643e3475380de 0x237c25a87531323 0x26423a9c89b0192))) (q (q (w 0x23943628865068e 0x5b4325839f0ea6 0x33640b588cb02e6 0x32446988db11ae) (w 0x14046b447539136 0x344c5e4800f0a06 0x1b14432450183e6 0x1d4c2e685d311ca)) (q (w 0x61447485011166 0x232c0b9816d11be 0x236c46b8cd902d6 0x23b444d80c911a6) (w 0x369c1cf857c82d7 0x219411e8b1682db 0xf641a283430f8e 0x6161f8859a82e7)))) (q (q (q (w 0x369a280c23d1509 0x23b40b988b3073e 0x234c2e3857d8c96 0x1d4e0b588db1136) (w 0xcf45128189063d 0x8f458a4189871a 0x1fb40c488651323 0x18dc6c588e91102)) (q (w 0x356c39b872f0c66 0x13b43e388cf0242 0xf5c1ec875309f2 0x5ac46d889b11a6) (w 0x1d6c5588a608313 0x29823a9c3d90f46 0xc0c3174a6187b2 0x12542fb87a111ca))) (q (q (w 0x10642d68487092e 0x502533c3d707b2 0x22cc3e381dd0242 0x8d41378173068e) (w 0x1a431785f70b6a 0x105c24b87a10606 0x1cfc35d83d9090e 0x364453385b911ca)) (q (w 0x298439d871b0eb2 0x8d46a8826e82e7 0x17dc2f485b511d2 0x105e1ec862f0c62) (w 0x22cc0ef8a3911d9 0x239418183010f42 0xf2c4594a398b72 0xa241a7835114e2))))) (q (q (q (q (w 0x23b411a824b044e 0x20d41a3826f04e2 0x8d458b4b7d91be 0x2f2e1ec83431ae2) (w 0x35dc4408883142d 0x3c5e588b31af6 0x17c3d084b3094e 0x105c5be87c70242)) (q (w 0x5cc20d804d1472 0x1d1453385b911ca 0x1aec38d87591b22 0x1cfc39d89630e06) (w 0x232c3a9886514c2 0xf5c46f83d90312 0x236c44d88d30192 0x15344f340c982d6))) (q (q (w 0x19ec47688b302e7 0xf644768aa1150e 0x105e2a68b9c8313 0x23944768aa1150e) (w 0x5ac06483d90312 0x32644d88d311b6 0x2b5a0b5c5cb14f9 0x3f4515475383b6)) (q (w 0x28e6243856a9107 0x3712530c0fd09a5 0x692533c6770a66 0x2fdc33041a58386) (w 0x19dc102858a96fb 0x2fde0658a5e9797 0x282a66cc1cf076d 0xcdc08845038a06)))) (q (q (q (w 0x66a088c15702a2 0x70c1db4a0b86fe 0x36626aec39d1aa3 0x3c6d84d77801e) (w 0x9a416183d09b07 0x128c46f8d769b27 0x360e46f8d829aef 0x16226ccc5210a09)) (q (w 0x156c6c14d9b8aba 0xfc42174da78aba 0x49453d88cc9b53 0x29ee22c8590919b) (w 0xcb222cc45909a1 0x1bc2084dab8752 0x36b62e38437085e 0x23b44078c1111a5))) (q (q (w 0x16246b681ed1166 0x14a42978d649adb 0x15926b6cd6d1b63 0x10fc21d859103da) (w 0x232c1f68dac9b87 0x370c21d88db1afa 0x5926b6cd6d1b62 0x373c4764d7d8cde)) (q (w 0x370e0f985649b5b 0x370c6d6cdad1165 0x36c42c84dc38a8a 0x1f1c21f843b1b86) (w 0x19f46d64dc39ada 0x35b43e385451b86 0x7f4049819c9b5b 0xb8c3f687a10a62))))))) (q (q (q (q (q (q (w 0x35741dd835506d2 0x239433788e90192 0x226c476839f0cf2 0x357633e88b30386) (w 0x3574383896b19f5 0x33ee44d867d1166 0x357629881e70b11 0x1c1c4c6897f11b5)) (q (w 0x1fb41b481cf076e 0xe7c67d880f1aba 0x23b447488e51166 0x1f1c33786790cfa) (w 0x33ee44d8dad1ada 0x36b467d8db10b0d 0xf5444d4cfb9136 0xf566c285b71496))) (q (q (w 0x4846aec39f0659 0xd0c3e388b31adb 0x8f44328d85868e 0x234c46d85f90b6a) (w 0x192c2dac3d911da 0x226c4b58a4b07aa 0xd1c6ce87c687ab 0x1c042dd8ab110ca)) (q (w 0x192c1ec85b50b5a 0x16d646d88d31136 0xcbc1a281210f8d 0x2194362823d1166) (w 0x16d43ae87031b0a 0x17e4469889b0c96 0x17242dac8ed11b6 0x1f1c09088d29b5b)))) (q (q (q (w 0x8f4459832f068a 0x1c0c6d688650d8a 0x23b42fc85ad0eba 0x226c1ec85b50b6e) (w 0x7cc6d3858e9b5b 0x8f44598333101e 0x126430e43338d8a 0x8143d088b305c6)) (q (w 0x157440746c58406 0x13fc2728d83024a 0x1b142c785910a8a 0x26ec4658daf0f8e) (w 0x36b4469833310ca 0x16b43ad87591562 0x226c1ec88ed0bf2 0x16dc1ea876919f6))) (q (q (w 0x203a199c8db0b6a 0x156c1eac8ed119a 0x1b162a283d90b6b 0x1b146c1855d07a9) (w 0xf56469854507b2 0x203c1b481e70fd9 0x10ac4748c1114e6 0x8f42e088ed11a6)) (q (w 0xcf419c88651166 0x14ac0b2442b8372 0x163c21588811ace 0x239446d83d50b0e) (w 0x2ffc44d8cfb0666 0x17d20b2c33311ca 0x167418e83338552 0x16dc432833d0456))))) (q (q (q (q (w 0xf564728ba3130e 0x10ae282851f1ac5 0x22041cf83d511b5 0x19f46be88ed1166) (w 0x33ec0b2866f0cf2 0x1e8c46d41659136 0x107438b8a4b101f 0x232c3d085bf00c2)) (q (w 0x35dc24e84a511ca 0x121c1eb83d91b06 0x1074064842a883b 0x186220ec1651136) (w 0xb842fc87a3141a 0x239446587a10b7e 0x360c6bb849d094a 0x226c32c85050bbe))) (q (q (w 0x10ae33784870192 0xb843d180611971 0x239446587a10b7e 0x360c6bb849d094a) (w 0x236c11e842b0a42 0x226c20e88e911da 0x16d46c1441d82ca 0x10742a2847711a6)) (q (w 0x10760b2889b07b2 0x16b43ad8ac91a0d 0xf64209842b8b72 0x16d646d88ed0bf2) (w 0x18d4282852111d1 0x27a424e88811b06 0x121c06485b51196 0x107620e886502ca)))) (q (q (q (w 0x1414290851f1ac9 0x32420e88e51aee 0xf5444040c982ca 0x16042c28d7d1afe) (w 0x226c064866f0cf2 0x32646d88ed02ca 0x32423b86c51b05 0x3260b2889b11a6)) (q (w 0x232c24385b511c9 0x59406484af0952 0x196a0b2caf50193 0x18a431882c11536) (w 0x20d46af85e90b82 0x31ba1eac66f11be 0xf6447688db0b72 0x22040b283d511ca))) (q (q (w 0x1cec38d87590c6e 0x233c3e388cb1ab6 0x13a427b84f311a6 0x32644d83d90192) (w 0x192a0b2c2df0c39 0x105c46d43d5868a 0xf6426e8ab10f16 0x23b406488d70a9a)) (q (w 0x16061ca81b2883b 0x10aa2c2ca4b0b61 0x10ae46583d90bf2 0x19a22dac39f0cc9) (w 0x1074469461993a2 0x1b1612f8432883b 0x1f1a3d0c4ed1ac5 0x1e1c39c8d9d1a12)))))) (q (q (q (q (q (w 0x153431989e7119e 0x18d444087a111da 0x226c46980c911ae 0x226c2be88da930f) (w 0x234c2e680c911ae 0x15f620e88e50cda 0x2faa57ac643063d 0x233c5878ba38cda)) (q (w 0x15f427c84ed0f8e 0x239444d898711d2 0x192a4c3c8d3083a 0x235c44d87a102da) (w 0x19ec46985cd0192 0x107447289871166 0x141c56d416d91da 0x1fb46ba837f0e5a))) (q (q (w 0x233c31b8d8b1102 0x5b4474857d09da 0xf5c6ce87370e5e 0x234c06488d71136) (w 0xf520b6c9871166 0x19ec0b687c709f2 0x23942e689871166 0xd145ff416d883a)) (q (w 0x15f620e88e50cf6 0x234a3d0c41d1ba9 0x32446b889b0312 0x236a3f6c41d11ca) (w 0x226c1ec88ed0a02 0x15f445980c911ae 0x1fb4325834710ca 0x35ca2bec8d30f42)))) (q (q (q (w 0x21942f4859d0456 0x1d6431987a311d2 0x23b446d8aa10e76 0x13c446988cf0c7e) (w 0x235c44d83d90afa 0x232c20e88e50192 0x133c190457d82da 0x25623d0c22b0b3e)) (q (w 0xc046b883d10372 0x23b42a68d8f1166 0xe541ec8b17046a 0x364439f8703065a) (w 0x23940c48d9d0e76 0x235c0b688cb083a 0x1f1c44d81210192 0x24c05e40c98afa))) (q (q (w 0x361447641898966 0x367439f87030192 0x32644d857d0f8e 0x1d64064880f10c9) (w 0x1f1c44d8d9d0e76 0x234c0b688cb0afa 0x5b61c68bea8193 0x18aa20ec35517d5)) (q (w 0x75c1db457d8c16 0x167c6dd859a8f47 0x1fb625a84368f8f 0x297a407c0f114bd) (w 0x40c190489b8202 0x232e16683b49167 0x235e11580ef0641 0x167a472c08502ad))))) (q (q (q (q (w 0x37c4be48e9899e 0x240098728930f 0x1ca256dc90b001e 0x662587c0ef01fe) (w 0x27ea58bc5310126 0x10c20849fb85ce 0x3046217843708fe 0x31be22b84fd0871)) (q (w 0x260265cc02f0465 0x4845cc4cfb8cda 0x1faa683c1db1132 0xaec1364d09871a) (w 0x4c3be4d5f84e2 0x358e3eb8009001e 0x3a1a8c35102e1 0xcb26b2c49d0952))) (q (q (w 0x35c64b58d678242 0xaa46b9c34d0511 0x35e26bbc65d0cb2 0x4b45144d7d8376) (w 0x360e1a881b09aff 0x361627880f109a9 0x362e24b81c90ae5 0x8824f1c52913c5)) (q (w 0x1a3c365812718d6 0x313a6c8c6e50dc2 0x137a6ceca710df2 0x2d646274da78a9a) (w 0x214c20182df0b62 0x84c2db85c11092 0x21242018a849b5b 0x1eea6d7c21310b6)))) (q (q (q (w 0x100c27b87010316 0x216c424884514e2 0x137a0c5c2131b5e 0x4946d7c7011562) (w 0x18cc41e4db19316 0x20a26e1c4f11b77 0xb7c6ce4dcf8c6a 0x37462e488249b3b)) (q (w 0x25fa6e9c7070769 0x2e126eac7030f1a 0x2e126ecc707131a 0x4f26eecab10f16) (w 0x171c41c4caf995e 0x37865ac85ae9bbf 0x256a6f3c4e91b75 0x33126f4c0630806))) (q (q (w 0x199a662c05d05ba 0x100c2d84deb8aa6 0x37be4248ded8426 0x13c45fa4df19496) (w 0x37d62fc85ae9be7 0x37de459859717e9 0x10da6fcc2e1189d 0x15343314dfb8972)) (q (w 0x37fe02e81429bfb 0x1962700c6f914e1 0x8ac6e54e038a56 0x381e3ac85ae9c0b) (w 0x17344294e098dfe 0x37b42fc8e0b9072 0x38362db82130b5e 0x2e6c1c08a711061)))))))) (q (q (q (q (q (q (q (w 0x2124706875d0e06 0x84c337864b10b6 0x2faa707c82d1082 0x38462f4859d062a) (w 0x383e27b833f1c1d 0x384e19781211081 0x139c70ac52b1695 0x20e41ca8bfa9c2f)) (q (w 0x15fc2798121079a 0x192c51188411092 0x20b410983810672 0x38663378e0f0f76) (w 0x2104279818b1071 0x16ec429418b8c96 0x20945f588491c37 0x3864418818b067a))) (q (q (w 0x3876416866f0b6e 0x167442485e91c35 0x387418a833d104a 0x16dc70c88310316) (w 0x214a70dc82d0cde 0x29c442d4e1d9b96 0x954369896b1c3f 0x209470d82110426)) (q (w 0x3864418818b067a 0x1f82710c82d0cde 0x373442081b91b0e 0x10dc41e83fd137a) (w 0x13cc25b8d8d086a 0x18c02e88390f2a 0xcf44128e21009a 0x213470c88310316)))) (q (q (q (w 0x19bc70787bb105a 0x384a6c3c5c70fc3 0x18c12a86d312d6 0x8441098d871072) (w 0x386c70787bb105a 0xcba3f0c7e11ba2 0x1a6c26f4d878e06 0x216c709c54d1c1f)) (q (w 0x20b410988410242 0x285270cc7e1108a 0x8ac70e4e1b8702 0x1cec3ac8ded0b72) (w 0x20e42a6840309ba 0x192c27c885b1092 0x38643dd88410b92 0x38663f08845067a))) (q (q (w 0x37b43ad8ab11541 0x383a70ec5bd0806 0x20e427c87bb0242 0x2104424854d1c3a) (w 0x3876109864b10b6 0x388626f854d10b5 0x20b409087e1108a 0x48419787011562)) (q (w 0x387419f87bb0426 0x1f844228e19104a 0x377a711c841105a 0x1bfc36c825500c6) (w 0x8441098121065e 0x388c2db8e19104a 0x2ac0d34ddf905a 0x200c3ca81250a9e))))) (q (q (q (q (w 0xe540dc81eb0402 0x20b41c083cb07a6 0x2ae16687e1108a 0x17344248ded1071) (w 0x2ac41882df10a6 0x1d643618255189e 0x84c37f87010db2 0x16dc70c88250422)) (q (w 0x377c3dd833f1c46 0x69e1098e1e8157 0xe04361c1eb0799 0xe5440181a71062) (w 0x2ac1978d59024a 0x1eec19f882d0426 0x2faa055c8411bbe 0x19c40554ddf8702))) (q (q (w 0x25fc2fc8d449c33 0x19a42a688409c3f 0x214c3f088450bf2 0x1e3442480ab0cda) (w 0xe7c1098a710e06 0x3864418885b105a 0x20f46d188388157 0x216c6ce88528fc3)) (q (w 0x84c338866d1062 0x2a7654e861c9b3b 0x313c03182df1c15 0x382e54886649b47) (w 0x20e2231c46307f5 0x48442d884917ca 0x36e432587bb09e6 0x200a70cc67d0426)))) (q (q (q (w 0x37e4092879517c6 0x1d7438186dd065e 0x209442488391bda 0x83c10985c90b8e) (w 0x38642db867d109a 0x192a107c82d1082 0x19f405588571bce 0x1eec10283d0909b)) (q (w 0x313c1ca8063059a 0x1c0c36e8d591902 0x173c6f688250eba 0x20e4424884d0b6e) (w 0x19f41078853185e 0x20b2107c841105a 0x69e1078831034e 0x21364248e0d10b5))) (q (q (w 0x19e442985f91091 0x216c1cf86650316 0x1c0c3ac878d109a 0x83c41881a70dfe) (w 0x297a0c5c841105a 0x20e453e81a78632 0x27b441c420f8b7a 0x32046f683fd009a)) (q (w 0x25fc429820f0b62 0x18cc41e84e91092 0x20940558857073e 0x1b6419c8831067a) (w 0x1c0c3c686ff0eb2 0xcfc3dd8121065e 0x84c416818b1082 0x368c640420f90b6)))))) (q (q (q (q (q (w 0x1bfc36c820f0b6e 0x20c43dd8121065e 0xcf419c833f104a 0x210441682130316) (w 0x1bfc3ac8dee8317 0x370c4d3420f8b6e 0x44c19c80ab10ae 0x49440181210f76)) (q (w 0x21044168213065e 0x9546f886d29007 0x84c1078803009a 0x20e42db88410422) (w 0x36b4418420f8b8e 0x21042e38839041e 0x105c424420f9ba2 0x84c593441790b6))) (q (q (w 0x21241098df49007 0x105c3c3875710b6 0x105e420818b108a 0x2092426cd870f19) (w 0x16ec2dc86330fc2 0x83c05588571092 0x153455b4417882e 0x20b4109885b0fc3)) (q (w 0x62c422884113db 0x1c045588e20964f 0x32063dd81211006 0xce433d89f51b75) (w 0x2ac42b8b271062 0x13ea6c3c41710a6 0x192c6c381310f42 0x214c33d8e1d104a)))) (q (q (q (w 0x62c4228339082e 0x1eea0c5c82d041e 0x19ec325818b1b86 0x83c05588570672) (w 0x20c2055c41710a6 0x2852055c0ab164e 0x50a0c5c33506e2 0x2ac6e7420f839a)) (q (w 0x1e862778a5e882f 0x192a593c4ed1695 0x18dc4144d8789ee 0x13cc3254da38156) (w 0x281627a8a049b77 0x31c25b5c4f516d5 0x36b441c4c718a1e 0x20c46dc87ba9b5b))) (q (q (w 0x1bbc4b58a711006 0x216c1aa80cb0626 0x14ac32e84d3105a 0x844109866f09d2) (w 0x368c41e80ab1052 0x20b2055c41710ae 0x2ac42283451902 0x1534201873c8423)) (q (w 0x216c42488390f76 0x192c27684f1105a 0x21146d1883d0426 0x215c33882110156) (w 0x27b44224211882e 0x2ae10888310156 0x484108cd8f1b4d 0x20a62e480aa8427))))) (q (q (q (q (w 0x20f605585c71b59 0x1e541a2820107a1 0x37e43dd8395059a 0x1b744018d59189e) (w 0x20c46f6875d0e06 0x20f442988491072 0x20946ce85c10b8e 0x2ac2db882d1052)) (q (w 0x1b0a055c41710ae 0x13ac3bc44178682 0x1e5629c8a108d87 0x14723ddc4770b21) (w 0x2ac420480388a2 0x20961fe84328157 0x20a61a0807902b1 0x18ac31884790c19))) (q (q (w 0x20c60268254905b 0x2df241cc02f07f5 0xe1c5f5483d8a5e 0x21160818b0e9083) (w 0x20da407c4ef101d 0x116c22c483789ce 0x214e0fe8b169093 0x235a42bc5d718dd)) (q (w 0xcfc459485b8676 0x27b6291898091af 0x3632587c1c319f9 0xce461e4b178cde) (w 0x1d7e2eb875e96fb 0x3312627c2e71b25 0x155c2374c6f83b2 0x1584222856288df)))) (q (q (q (w 0x158e2748b168ac3 0x11ba58bc54d1a81 0x774624446f8916 0x142428784389893) (w 0x2ac06a8c669903 0x2ea454a87ca98cf 0x280e5018252952b 0x23221f3c0ab07cd)) (q (w 0x8f41974ba98a9a 0x22fc1158863198b 0x13241ef85e90b46 0x1cdc397873f0e06) (w 0x22643e2812109be 0x144c51287ea8e6f 0x22f45d487370a0e 0x22ec2e684f909e6))) (q (q (w 0x289239bc4131356 0x19b40b64a258a4e 0x13c419f8df699fb 0x2ea44b488be9ab3) (w 0x22ec0908563117a 0x4f26c6c5c11132 0x8f454f86b117ee 0x363445b89ab117e)) (q (w 0x33f458684c510c6 0x22ec0908563117a 0x26ae2e088990f8a 0x340c5fbc0f71169) (w 0x341c3cf8303142e 0x100c271873f0d76 0xcf44fa88b7117e 0x22ec5d481211356))))))) (q (q (q (q (q (q (w 0x170444c8563117a 0x38122b1c7c50cda 0x260c6ad49ab8b82 0x285e201813f1307) (w 0x1a6a681c12100c6 0x6e460c469b8242 0x163c283804d07be 0x12d42c38435085e)) (q (w 0xff42a28ba9117a 0x1cdc34d8d5b09be 0x36411e8d03116e 0x26ac4318cfd0fd6) (w 0x19b42e088990242 0x22fc3e285631172 0x118441c45639176 0x17a467d859b0b3a))) (q (q (w 0x192c27884f90d37 0x19b42e08563067e 0x100c08b84e08ac7 0x26ae4c2813c8e6f) (w 0x16ba5d4c5c904d1 0x100c2d64c198562 0x341e090813e8b5b 0x363625a84e70b0d)) (q (w 0x2a5a6c9c11709bd 0x137c26e81170812 0x100c2704a978156 0x42e0858ce29b3b) (w 0x1822671c123065d 0x1aa407342b5856a 0x88a073c0ab0d0a 0x3fc6924da3851a)))) (q (q (q (w 0x154c2a7891e9a4b 0x20542a688229b5b 0x40c45a4dad9b5a 0x7543ef4dc3866e) (w 0x7243c84dcf8f26 0x1e926e7cdcf0382 0x125424d88fb05da 0x126c24b88fc9ba3)) (q (w 0x2400987969bcf 0x162a6f6c7af001e 0x49c07347bb8f76 0x2e726f7c1210246) (w 0x33841da49d193a2 0x35ca6fbc39f1be3 0x6640cd82c7054e 0x19a20ccc1b31402))) (q (q (w 0x4941984a01973e 0x15543314b9f8752 0x37e62f986589ae7 0x381608d81c30281) (w 0x38362b984510add 0x1a125ddc0ab1775 0x2ac34346858156 0x1a4e05586928d0f)) (q (w 0x1a3a344c0ab0d11 0x2ac372468f8156 0x1b9e05586e68dcb 0x1a32370c0ab0dc1) (w 0x2ac50e468d8156 0x328e0558ca2943b 0x9d2375c0ab0dd5 0x2ac64442758156))))) (q (q (q (q (w 0x605580009913 0x340261fc0ab187d 0x2ac6c84d018156 0x35461d18d508157) (w 0x24326c8c4f10f9d 0x243270cc90f0cda 0x37aa70ec7d909e2 0x383421c4deb8746)) (q (w 0x388e37187409c43 0x364448148039006 0x23fc24b87b29c4b 0x32b6656878c9c4f) (w 0x37ae0e583a31bd6 0x1a8603286850d41 0x19a2714c4950c39 0x4844d54e2b8a9a))) (q (q (w 0x1e12717c0d91c5b 0x24940098009001e 0x38ce34984389c63 0xedc1de83971945) (w 0x334e0eb8cd29c6b 0x67e0cf81a90341 0x1fca0d4c1bb12e5 0xa724b9c0df01ae)) (q (w 0x46c4d54e37866e 0xa041c84e398386 0x3040734e3b84ee 0x152c2a387229c7b) (w 0xcb44f7894a8e47 0xf84719494b873a 0x39062888d809c7f 0x94c721c6d70f0d)))) (q (q (q (w 0x17e42dd823d0cca 0x391e2ed865a9c8b 0x11042cd88390b39 0x10a42cd48398bb6) (w 0x392e081831e9c93 0x2462726c6331215 0x3140ac4e4f9a32 0x18dc4854e5182ae)) (q (w 0x395611e832a9ca7 0x246472bcb171281 0x13e427b88fb1c62 0xe5422584470882) (w 0x177418284be9cb3 0x396e2ed84470882 0x2c2a72ec5c11271 0x176c0c24b0b847a))) (q (q (w 0x25b272fc8fb030b 0x171c2ce4e61847a 0x94c5c6821911f6 0x13a441c4e638bb6) (w 0xce432584291cb6 0x166c2ce86291972 0x177413e867b0b82 0x8645d744298bb6)) (q (w 0x86431c859c975f 0x24e42dd85db04a6 0x1aec09f4e5b90ea 0x396c11e88aa9ccb) (w 0x396e43a8429059a 0x25042fc8dfd1949 0x1b4c4c6867d1c62 0x112c22384411cb6)))))) (q (q (q (q (q (w 0x61272dc4291272 0x2e846e88e678b8e 0x214416689190a9a 0x2872428ce4d050e) (w 0x16ec4284dd18bc6 0x10a449c85f910ea 0xcbc37c8e6290a3 0x358c4558121047a)) (q (w 0x112c2238441068a 0x171c6dd4e638b76 0x100c5dd88aa9b77 0x24647318dbb11f6) (w 0x17541668851124a 0x24e472d887511be 0x14ac72948518852 0x1dca731c5db0cb2))) (q (q (w 0x1dce714849514f2 0x15343b98e6711f5 0x111c2208e310a7e 0x398c3b9c5070896) (w 0x176c32c85f90b76 0xe1c1c08891194a 0xb34428893d1c8e 0x21d422584470882)) (q (w 0x250472d84291272 0x21463388e468853 0xa0c49e8bab1c8d 0x396e35c8d7c9757) (w 0x99412dc25b0b39 0x1dca733c4290bb6 0xb3431b890b0a56 0xc0449c89410bf2)))) (q (q (q (w 0x21441c385db0cb2 0x19c448c8bab1122 0x23ea3b9c429127a 0x16dc2dc864b09f2) (w 0x10a418089390ee6 0x1dce49e86711cce 0x110427984ed0a7d 0x17c727453f8896)) (q (w 0x358c6f1853f11f6 0x214432c83870ee6 0x176c166893d0ce2 0x112c22382ff1bda) (w 0x24e44a08e670882 0x106229fc4290602 0x166c1ef89190806 0x1db454585db0b92))) (q (q (w 0x17e42dc84990c3a 0x23ec2768e4c8ee7 0x37b41668de30ee6 0x1104225844705fe) (w 0xc0449c853f1cce 0x242a3b9c9410852 0x18d431988911b86 0x273a428c53f0852)) (q (w 0x38c4288854d03b6 0x61433e890b1232 0x11042db85b911f6 0x6162fc844b088e) (w 0x126c5d0854d1949 0x111c220867d1c62 0x24e40c285f90896 0x1dcc4288d631282))))) (q (q (q (q (w 0xbfc1808ded0a7e 0x111c22082cd0852 0x48454f41858896 0x14fe02e82568853) (w 0x1dce49e8dc70ff5 0x166a428c5db0cb1 0x9f45d0c59d1972 0x48c26f4dc78bb6)) (q (w 0x3bc09581529c9f 0x6160c2892e9ccf 0x18a2023c047177d 0x2efe49286790976) (w 0xfbe0ee812107dd 0x363e2a68d8f09c5 0x2aaa63dcc7b0e0d 0x39a64488aab8bb6))) (q (q (w 0xd541b083630ee5 0x136c19847738bb6 0x13a427988389cd7 0xc0c33684be9cdb) (w 0x2c5c3198939127a 0x177427c891911f6 0x24bc2ed84470882 0xfbc48c4441924a)) (q (w 0xb341cf84410fae 0x242c0c288c3124a 0xd5c1af86e68883 0x39b422088aa897f) (w 0x349c38344419282 0x1f5c1f788aa962f 0x249422084f11232 0x61446182cd1cda)))) (q (q (q (w 0x18cc49e44419282 0xfbc492866f1cdf 0x230c166864b1232 0x214449e4e71830a) (w 0x176c12d8e709ce7 0x37dc090891884b7 0x22ac16688910ee6 0x242c55581851186)) (q (w 0x250422088ab04b6 0x19540c8839284b7 0x26dc12e8159063e 0xa1c13e88d70206) (w 0x6461a3864b030a 0x24e449285f91c55 0x18d449e866d0cde 0x1dcc1da8707131a))) (q (q (w 0x22ac1cf81911122 0x24bc46182cd1232 0x394c1a3864b030a 0x110412d87d71282) (w 0xc8407d83928323 0x644734425b863a 0x23ec04084348323 0xfbc1fe84030fae)) (q (w 0x189c4928919150a 0x230c166864b0cf2 0x1a7a12ec92f030a 0x121c25d89250a9a) (w 0x177431e89190c52 0x97419f87d70bb6 0x24bc461823d1b8e 0x9f4184830710ea)))))))))) (q (q (w 0x6444558283030a 0x18a42838a3884bb 0x24f43a2866d10a2 0x15344a6863312c6) (w 0x13e4485891911f6 0x24bc2ed85dd09e2 0x24642a68d1c8883 0x16f40c288c303ba)) (w 0x1f5c47d8063125e 0x4418882 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,959366236432547868),(20,66800826099900788803485832),(28,1612345848115683335),(29,980480551227314684194674253890),(31,7969822190145161560199),(35,7969822193993922060423),(59,8560262140434175893637),(71,62871559003799854209179781),(85,421967749017640905964235219188644524998660),(100,67),(115,163423802254450952530827460612),(124,65289410679057909577621637),(133,7859209291242790887558),(136,35893456234921920675547322936431018116),(178,111225344864159681416273961),(179,1013416029299327124),(181,117111478624420),(182,1153060609002479773),(183,11843246591219194896409),(185,14093884482798926438455),(192,837758051981418645),(194,15772164273),(195,1153060607324856501),(196,72845344589573134576918664),(197,106115422920873),(200,129208186970281),(201,14966907014),(204,318541185977412686956187226029941211709588),(207,67405731857672160349945996),(210,3468280650071825137689),(211,7969952817076491428005),(212,38386530966984125564821529),(213,9445602261634255159359),(263,10330307299411780313096),(264,4685909891719199383574),(265,4685909891719199383577),(272,1315075283132653572),(273,1315079681447600132),(279,106115221594285),(281,810742502202318980),(291,10847144907794660253702),(292,10847144912193109417990),(294,11678310534),(301,623979815102190718018280259737),(302,1058473470277853311),(314,307041168527758110209454997532),(334,65289410679069454651039877),(335,1153060604975915181),(345,170427993677839),(346,13503584176538181550119),(348,128452426897000134244352014),(374,8633945523490613641361),(380,61662338040781445480423556),(381,8892384591956164354210),(404,19647332212727234408218646),(409,1135039063399170237),(424,981889732597473426),(439,12987079838376621506589),(441,633896029395834120409508454545),(449,8633945525139679756445),(452,8633927506343123763357),(453,54407307144844003168911400),(470,8633945526239057166495),(487,77380144655278989489987729),(490,1153049062452764825),(493,887298196832829572),(494,896305396087570564),(499,22972247214609227875139588),(500,1459212463857246212),(503,38386973832963681350451225),(505,8117540287063193264261),(509,954875284611965060),(519,13423403142),(520,13826056326),(523,77378373754336013704224921),(526,140754468872253),(532,1860034478551121945),(533,7379269648765816537155),(540,15053020595190753755202),(542,923326993851793540),(544,40047760313747218647402192924282847273),(545,932334193106534532),(548,986377388634980484),(550,119860593524899),(556,990910679573209293),(561,1067469673342738564),(566,14094897809208430420000),(567,15237582624165011775561),(569,1544795152307773510),(574,6198822165229935296552),(607,15089914069593136472110),(619,1067474072261402772),(640,314467903397401868480129982505),(641,9445746396066468855963),(671,89464347790445215167488017),(688,15034212510),(689,1139543209762267200),(694,12654903335411828523040),(702,77380144848956864486310063),(704,8191075032088930598975),(706,1860043827621445670),(726,13208364209916567281737),(730,1720444884026400823),(744,72846082639502610793832584),(755,1639378441399271468),(762,1135039063399170220),(771,15053047628335000698926),(772,13503584176538181550126),(774,16040706222),(776,28412966809682178847457300),(780,38387453493361538668937248),(821,38387453524891684802379814),(833,76170591758970140203647124),(834,1751936540138848260),(835,1769950938648330244),(836,1787965337157812228),(837,29319919527889374464344072),(838,1751958533056086060),(839,1823994134176776196),(840,3318039),(841,1842008532686258180),(842,9482761489647815434376),(843,188574767759422),(844,1544791853705510950),(845,1139543212446875848),(846,11843318661460032880688),(848,178283314408939000453610389508),(849,3252489),(850,3318031),(851,3547409),(853,3252501),(854,7084274891259944075280),(855,9297848145814540156980),(858,3449113),(860,3514649),(861,3547417),(862,3318043),(863,3416349),(864,3547421),(865,1139534415078301844),(866,574469467639158575650642927781),(868,3219749),(869,3252517),(871,3252519),(875,3449129),(876,3481897),(878,3547433),(879,14499618272979467206722),(880,1783483730447679532),(881,14794766178158820032578),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(885,277330607695589446404865884176),(888,2531609),(891,3547445),(892,2548009),(894,1445725303736819750),(897,3547447),(898,13208337187766832390185),(904,3547457),(905,129202415255684),(908,3023177),(909,3481929),(910,2941257),(912,80273342496875),(913,119687567288493311217205314),(914,756685010740740136),(915,900800198816596040),(916,954843394345042004),(917,864771401797632064),(918,106115490029716),(919,3416405),(922,227055460081686),(923,12618036865012607426579),(924,3449175),(926,3468379737511575207961),(929,1134987379439861884),(932,257520848090887012944982867976),(934,29319845686888028388589600),(935,80273342496894),(937,12987016787982039588881),(939,3449191),(940,3481959),(943,37480722203628425615786028),(946,1080944183911415920),(951,3481969),(952,80273342496854),(953,1058463014783000629),(955,80273342496822),(956,1139534415280119956),(957,80273342496870),(958,684627416702812184),(959,3121473),(960,98967321485352),(961,3137905),(962,1008886589873487968),(970,9445872508950462038173),(971,657604719426961424),(976,117111478493332),(977,11806353092076257116189),(989,9445746396616225054880),(995,1044942877770449028),(996,810728206269186100),(1008,4685909891719199383590),(1014,72846340934460285912645768),(1015,1134992872366907445),(1025,20605184100368234344513846969725632540),(1031,117111478493331),(1042,8560262138234817019975),(1044,65289115463598735545761925),(1046,9445818463007429492910),(1048,10921089541962360733732),(1051,1085491219550249096),(1052,129208187257032),(1054,77380587521266241387331744),(1056,1153060609002578077),(1058,815235655193903188),(1060,118761551700173),(1062,210560168017942),(1065,8301958157414907936913),(1067,15053034108739421585474),(1069,99517144965267),(1075,1396163717603188767),(1089,1139529467276009625),(1101,972894630990520453),(1102,210560637919254),(1113,959367887847719065),(1114,101167217844372),(1125,1441249191900201020),(1126,4685896380920652816415),(1128,7859069664260307075112),(1130,900818887359651892),(1131,117110136406169),(1132,1080962875139153972),(1134,4362592287),(1136,810733703222796349),(1137,12987503176741796053024),(1138,65289410679062857581273238),(1139,11843278096073809510436),(1140,1044954424857100437),(1141,106389641527147772022104089),(1143,7047444454062500708488),(1188,11806208974138932199455),(1189,2398346975798534316054),(1190,1540287703718486089),(1191,1540287703919812687),(1192,2892057),(1193,10330361346455935041553),(1194,6936804533563372576901),(1195,4685896380919645986838),(1196,28412966809682178847457288),(1197,3579060201952221798408),(1198,65289410566464070132859025),(1199,869298094323474580),(1200,106115020071065),(1201,3383639),(1202,9445872508951737335989),(1203,255044061059611549399232200712),(1204,31133308234815862091358230),(1205,3383607),(1206,18740379517029239962648584),(1207,154485544902678),(1208,2287643980713353723924),(1209,954848886466486293),(1210,1720444883153903647),(1211,3416445),(1212,1396185707164590121),(1213,421971238626495623837783320726126714732548),(1214,10330568524683647590420),(1215,1720444884228038718),(1216,140754468872412),(1217,1265559328744988697),(1218,154487692648470),(1219,84628017489329076144701465),(1220,8302039248048467902494),(1221,1396163717401862175),(1222,3383679),(1223,689133764974657566),(1224,3800421130838347161622),(1225,572008835561537558),(1226,572004985593061407),(1227,972894630990479493),(1228,101709120864280),(1229,1067452076055724084),(1230,1085497816552276052),(1231,1067469668241768532),(1232,141304223498304),(1233,141295566454848),(1234,68010047175512486482985096),(1235,65289115531152180200521864),(1236,977380080823631924),(1237,3468379716618840883220),(1238,119307279958088),(1239,119302649348120),(1240,119307280056392),(1241,119303454654488),(1242,65289115463598185789964424),(1243,990910679572979865),(1244,1153049062452666521),(1245,1153040265353035945),(1246,633896030576569881606447734944),(1247,1153051259596423292),(1248,2531625),(1249,9445705844422328844360),(1250,141295700901952),(1251,9445777919610364362792),(1252,869283249036984350),(1253,8006643616846426308648),(1254,29319919505397767626555414),(1255,4685968444013859799072),(1256,38387564200849228897583136),(1257,14130714927699797540944),(1258,128103305773080),(1259,8560262144832222838920),(1260,129755862565033),(1261,3579091739247999762464),(1262,3514721),(1263,1445708812874547232),(1264,1445708813008764960),(1265,1013428677710029001),(1266,101715093651496),(1267,1720444882952658999),(1268,1153040265353011369),(1269,3137857),(1270,1153060609002791125),(1271,2629943),(1272,176475777458214),(1273,4685765758937796493344),(1274,1153054010053828792),(1275,833251703238492188),(1276,689132662241525788),(1277,8633945523490613698722),(1278,977380085454143540),(1279,77380144655277889508679840),(1280,314470926191642825358326612016),(1281,31434358953969869062979620),(1282,77380144799410671112683673),(1283,6198795141428650868776),(1284,7379386762146062336052),(1285,66498041337256560517398676),(1286,3023207),(1287,689132662241542196),(1288,1153060609002799292),(1289,689132665060360244),(1290,103366442524841),(1291,255041944922837301300241268744),(1292,8855126288044705611828),(1293,1855536379099480096),(1294,262470492037476332793191841836),(1295,959370087072440467),(1296,6936804533563641110676),(1297,1153060607593291957),(1298,1153060607526084765),(1299,314466089898014505589134327839),(1300,65287861030954679275782280),(1301,1139529467276009620),(1302,6198831174628346757150),(1303,1589806406750830624),(1304,8560262140434176327816),(1305,3416373),(1306,1139543210634682525),(1307,119307279974472),(1309,1153060607123431581),(1310,1139527816062607517),(1311,4685864843627156733983),(1312,6641553030194527731764),(1313,72846340790327503502999688),(1314,725165861937872926),(1315,1044936279962443912),(1316,103366240968852),(1317,3383655),(1318,9445872508952140120272),(1319,1153060607928737949),(1320,633896029395852146902847185041),(1321,1445725306958438462),(1322,194070111248406),(1323,3579091736498750619670),(1324,72845197092194933510815880),(1325,77380587377133459179020441),(1326,1400655222401368096),(1327,118761551634580),(1328,990910679572783257),(1329,106389051217826614903808017),(1330,65289410679057909309161617),(1331,139103321989277),(1332,127557376254148),(1333,954864831465685016),(1334,101708449873944),(1335,138548666081304),(1336,1396185707835744294),(1337,4685765761687045324832),(1338,2629929),(1339,257511175429753319072905592864),(1340,1932097572764876880),(1341,77379554481080115515662496),(1342,127557644656804),(1343,38386973733881740769148957),(1344,14295834772),(1345,15532901661179784798246),(1347,3137879),(1348,210562785665094),(1349,3449161),(1350,257520848017045989606123896840),(1351,257520848090832965900962103304),(1352,3137847),(1353,572008833883758630),(1354,900803498021822473),(1355,465523892308108917260761160676294680166404),(1356,9298240005718614311108),(1357,9335106447525834768546),(1358,10957874947021486030896),(1359,227052842434582),(1360,1540300898059345990),(1361,138548666343448),(1362,139103791849668),(1363,9335097452972238733444),(1364,9335106447525364908189),(1365,129208187003049),(1366,194072325898302),(1367,1724931989905834064),(1368,3514711),(1369,2810167),(1370,846777897163399315),(1371,572008834085085222),(1372,116558434115608),(1373,572010482681298975),(1374,188570405363750),(1375,1589806406750928928),(1376,29319919527907518889558048),(1377,12987016787981905764384),(1378,1544788004811014176),(1379,3210048754887929675798),(1380,3514697),(1381,2695465),(1382,257515709381291302889053274120),(1383,279803768023161519357078847496),(1384,38388006751547118584070173),(1385,1589788262325714952),(1386,633896029395834128106291191965),(1387,12987016787982039646225),(1388,810733700538114069),(1389,981901280825409620),(1390,15975348768584749072392),(1391,240188175867022762855245283336),(1392,279803768023161506162335227924),(1393,99136086609449551411879961),(1394,99135754459968184181399577),(1395,8633945525140149616802),(1396,648587622084124745),(1397,3023201),(1398,279807093712985204193264795680),(1399,141295700902000),(1400,999920078253449373),(1401,7379400237759766667285),(1402,119309629563028),(1403,2695449),(1404,1481701871268823048),(1405,105565196558400),(1406,900799097895395409),(1407,6973441252752705765408),(1408,170434436194342),(1409,1265547233580154912),(1410,756683907134595081),(1411,29319845686869884097691656),(1412,139103791587492),(1413,93695551328666361425813529),(1414,864776896871931929),(1415,86441664383096057816621070),(1416,138550545711189),(1417,11437553313091718209561),(1418,391851654179504150),(1419,1445712111543705673),(1420,2433305),(1421,3210048751038095368212),(1422,106390158035979087915786269),(1423,12986944728738600034329),(1424,648565628093014025),(1425,5829743137776980123686),(1426,10330424401798990340103),(1427,14765695177),(1428,2629913),(1429,11437373174605322436639),(1430,4685909894469454970912),(1431,702614874425565238),(1432,711616573504430103),(1433,10330505473189352775685),(1434,314466089639660982975106039816),(1435,15200680120022714261529),(1436,127557644353669),(1437,1445673074249875464),(1438,19647258394216945212899336),(1439,10330415389651463372805),(1440,138551350526005),(1441,141295700410421),(1442,1481701871268839432),(1443,990910679572709509),(1444,3468379737512246435871),(1445,120960776315081),(1446,92365487071272),(1447,279803768798001336046537932822),(1448,9335106449725394895010),(1449,138552693194805),(1450,9297861642867715055701),(1451,4868332964281059952614886513688712),(1452,2941225),(1453,69824827285535),(1454,14228111413),(1455,14227783733),(1456,1153049062452568217),(1457,65289410679057359553347729),(1458,1396151622304055327),(1459,534845713462633787400818851856),(1460,680091377186824230),(1461,68009493773195773224362132),(1462,905316444572688532),(1463,11806208974137992675345),(1464,116560313163828),(1465,101167217672325),(1466,16912465973),(1467,141295700672565),(1468,15570935972),(1469,10957834394281592782856),(1470,139101174407316),(1471,13614165527149926465544),(1472,11806479192864883712025),(1473,7416352313389977116820),(1474,1720444882482896927),(1475,1337586683192967176),(1476,279796513545776008663348224020),(1477,89464347903039054343880729),(1478,89464679944432381115809817),(1479,140751985516728),(1480,103367843513964111937658905),(1481,5192876272810894574414864539975825),(1482,702608274738061333),(1483,1139534415280120004),(1484,10330505461644010897425),(1485,9445872495204888936629),(1486,1720444884228038750),(1487,11437553330685045162015),(1488,1062977067489263784),(1489,16980517052),(1490,12655038453846748414014),(1491,4685968442364122349590),(1492,828759099802173604),(1493,1153050710176604284),(1494,15636955190),(1495,15838257189),(1496,972891882211819656),(1497,33249297426088228964057110),(1498,34156213174255431560249392),(1499,99136086640987943144554504),(1500,34156213174255431560069158),(1501,172884213875445638383925584918761343156265),(1502,15200626083974682902576),(1503,72846562344939213768761440),(1504,7969822201690503454853),(1505,314470925970277389024216006687),(1506,68010305438936717872816274),(1507,77379554481080115515695264),(1508,77380587521266241387438240),(1509,76472860125378542650794137),(1510,15637397576),(1511,5192893616363044919269152202686623),(1512,138554102481008),(1513,77380144799411771631329440),(1514,1049455268926750792),(1515,1049457474728665236),(1516,9445746396616224669777),(1517,138549069316191),(1518,7969822190145161576581),(1519,6936804533563037032601),(1520,77378373754333815083688096),(1521,633896029395834130855070261393),(1522,38387564200843729929814038),(1523,210562785665046),(1524,846777897163235461),(1525,140754468872380),(1526,1080980467325198420),(1527,1080973869248733255),(1528,1139534413736353949),(1529,572004985123102742),(1530,972894630655205529),(1531,959367887847760019),(1532,1080943083862237225),(1533,31133049917342388060471318),(1534,7379265139665879220246),(1535,140753663361208),(1536,1080950779504418839),(1537,62871559003799854343397511),(1538,9445818463005819084976),(1539,9298023808193663434908),(1540,1445725306757038142),(1541,2576145825245690521095919175467039),(1542,314470925933248783541657018376),(1543,10604437637),(1544,8818588621107931717828),(1545,111225861386506744800010288),(1546,1080943079768596521),(1547,8855121781692070961176),(1548,13208337187765423038502),(1549,9298239956233342033961),(1550,1080943082251624489),(1551,5192876282482411811793592086970527),(1552,15637282870),(1553,70125667463443971799810184),(1554,972894627433619589),(1555,7969952807728964640901),(1556,1080969466973855761),(1557,8855301925678172479529),(1558,1153060608465928389),(1559,132506252288184),(1560,1134992872366907446),(1561,1134992874849968189),(1562,9298059818841827450941),(1563,1153060609002840277),(1564,1134993975838171159),(1565,77380144655275690485457056),(1566,1139516820946329748),(1567,14647012062339038109700),(1568,7822131125818600448055),(1569,1720444883154198590),(1570,123314603042287727034376258),(1571,10330320812410021150725),(1572,18777455051249496808386898365258080264),(1573,11806425149670160670752),(1574,1657386792460812336),(1575,633895424932924320242417828000),(1576,4685909895569302077472),(1577,1396149973036507155),(1578,14093884489946423025695),(1579,12987079838376621940768),(1580,10921215660898096906281),(1581,2398355985748178763798),(1582,65289669037080275546341511),(1583,990910679572979869),(1584,1139529467276206237),(1585,1139529467276402889),(1586,990910679572979845),(1587,14942159953224739758086),(1588,981897982156210240),(1589,1396146123806261255),(1590,119860593524862),(1591,2398355975300804935697),(1592,12987016787981436035104),(1593,10330505466592283009046),(1594,869283249304879120),(1595,1396185707164459033),(1596,232759024105051520956086042646),(1597,176480139853886),(1598,120960776314901),(1599,210015244132399),(1600,123314344747336099095494722),(1601,10330559509787811454981),(1602,869298644079050780),(1603,1139516820946329764),(1604,168797668150216573936684183442075429158916),(1605,210015244607582),(1606,99135754491495030974652441),(1607,108312969494662),(1608,99135754568056224505602065),(1609,89464347758918367367462917),(1610,76170185763930494244798588),(1611,15680200863405396246536),(1612,257506036793989633953746812936),(1613,1396146123605008409),(1614,37781330218940160975044630),(1615,72845418376549429549342860),(1616,1589788262325731336),(1617,14905446628855839596585),(1618,119860593524822),(1619,257520848090832965900827885576),(1620,257511175503540295367743766536),(1621,972894630990749843),(1622,1724914395572043808),(1623,19647332235236435579551764),(1624,1445673074249859080),(1625,1589840494832894014),(1626,38387453479834795660148768),(1627,227053312335894),(1628,887308094182588581),(1629,10367538587771379154952),(1630,89464348038150891455676424),(1631,210022760964190),(1632,1400689309610598431),(1633,4685909874125201203225),(1634,1396172513025007638),(1635,10367538566328553340936),(1636,2941239),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1639,1337586683192983560),(1640,257506036793998641153001570312),(1641,12987070831177568362525),(1642,103366442524835),(1643,77378373745326615895974033),(1644,11806208975238779346969),(1645,1265564827913945120),(1646,29319919473846178935898120),(1647,633889380303826250389373829136),(1648,176475777458198),(1649,1396163716931960851),(1650,1860056469454905366),(1651,255035295425001063863829135382),(1652,1860020734655774742),(1653,972894630655205523),(1654,2109625634075198725154377962881032),(1655,227057674862654),(1656,19647073926779507122102294),(1657,38387564200831634563792928),(1658,77380587323042429324140598),(1659,53198639737299335484866695),(1660,711616023815725079),(1661,16980517084),(1662,139104395632797),(1663,1396172513696210991),(1664,421967749342159459622661945971799740268548),(1665,31133049917338538830143508),(1666,8560118005450527875111),(1667,10330568524683177787400),(1668,9334917296341484306460),(1669,6198795139233184546856),(1670,1085486270942552248),(1671,12986944728737324933137),(1672,846777897163399321),(1673,77379554463060768935116959),(1674,139104395993308),(1675,4300366066397728973297321344311428),(1676,314470925933311835585707646984),(1677,7268773850052505419816),(1679,3579091739247999451158),(1680,31133418946815949248471072),(1681,140754468438189),(1682,65288783476248604302254213),(1683,1860043277261791305),(1684,7342560826347343609896),(1685,279807093712985204191117180945),(1686,4381456087104005929588244874403880),(1687,65288783381672462371586183),(1688,7969822189595405721735),(1689,14093884491596093440062),(1690,115457101755155197662339103),(1691,54710092132703402162421800),(1692,279807698175895011507852148768),(1693,1139529465934053557),(1694,1139541009127833640),(1695,1855536379099578448),(1696,38387564200847579160322110),(1697,12986944724889504325663),(1698,1724939137402593318),(1699,1540282755446136857),(1700,123709823819977),(1701,314470925933311835585707712529),(1702,227054990180374),(1703,15200585535083281694728),(1704,11806488200064943775769),(1705,188031454339094),(1706,4612122917624860639254),(1707,77380144799411771631280288),(1708,128107400306841),(1709,1540278906014588953),(1710,1396185707835744278),(1711,8560118008751278293128),(1712,139103322153108),(1713,981897982155882520),(1714,8634089656273023344775),(1715,1396163717401862169),(1716,8302034753247350628512),(1717,120960776315013),(1718,11437553330685716389913),(1719,38386973688830349721944086),(1720,1860034479021023257),(1721,1720444884026613847),(1722,139102986444981),(1723,77380587561800836117282978),(1724,10330415389651731947542),(1725,10330613566177009647636),(1726,10330415389101976133654),(1727,65287861030954679141466247),(1728,12986944728738600329247),(1729,4503234731599910820776388678795406),(1730,117111142949011),(1731,1153049063056670873),(1732,11806208975237504303121),(1733,12986944728737324982289),(1734,77380144799411771899814089),(1735,38386973832966430800666646),(1736,119311306506264),(1737,1540282755445891091),(1738,8302007727800557535380),(1739,3579082729297818148893),(1740,1139534415682822298),(1741,68010194893607205894095007),(1742,1540287703248609302),(1743,188570405363734),(1744,1013430876733087897),(1745,1315079681783144452),(1746,99517144965268),(1747,1540300898059345942),(1748,8560262144832692625606),(1749,1396185707164459030),(1750,10603995231),(1751,170980367065110),(1752,423386197889835039),(1753,1044958823105175736),(1754,12617996332615760011289),(1755,5192853998655858964055549866664086),(1756,127558449897625),(1757,140752589496504),(1758,9445872506202152771741),(1759,65289115463598185789964436),(1760,2547999),(1761,959372835650085017),(1762,1153060607593291933),(1763,129208186994856),(1764,77379554490089514531545245),(1765,139104396050596),(1766,139103321890973),(1767,711654512695975969),(1768,20771479616327491572077834781940203566),(1769,1855518784765788208),(1770,1400689310684733502),(1771,139102986444988),(1772,1445725305213296671),(1773,139103321948317),(1774,1544804497015447583),(1775,1153060609002578101),(1776,1337629569448730662),(1777,140751985377449),(1778,140751985451177),(1779,1080973868241920017),(1780,31133418915280303409061913),(1781,572010483352567839),(1782,981897982155816976),(1783,215421516141055859897210675204),(1784,2398355985748178894870),(1785,117111143178393),(1786,13208440776058102145062),(1788,140754468700333),(1789,72846340893919642593140872),(1790,1720444884026662999),(1791,10330361346455935025169),(1792,1337638912679927846),(1793,1153060608667295957),(1794,10330568530181138620424),(1795,1914090321752154150),(1796,1400679964231917606),(1797,170982581846078),(1798,1585320401457225760),(1799,423386197419933718),(1800,9445872508951737082037),(1801,4685909891718528155670),(1802,1139534415280120009),(1803,139103322153161),(1804,1157541660789178452),(1805,1139516820946329769),(1806,1080983215097413656),(1807,4685981958661636341798),(1808,8276094660117651752209828521984032),(1809,12876304794493026664514),(1810,119302783664152),(1811,9298059812248247607377),(1812,111225344864159682557190192),(1813,14093884489946423287870),(1814,3468379729263694389268),(1815,28412966877248818111553561),(1816,1008926177124515936),(1817,262470492037476332790507159556),(1818,1000352269719158943043713048608),(1819,65289410719601851297374341),(1820,3468379734761185419284),(1821,864795044384989340),(1822,163423802254450953630540414980),(1823,17614096571487847391846150224063021060),(1824,106390084249006641368277023),(1825,3137833),(1826,314470925933199235699418931236),(1827,140754468823228),(1828,1062977069972594889),(1829,959370087072440473),(1830,15772319869),(1831,1540282755446136851),(1832,7969822190145161552008),(1834,1396172513494884393),(1835,71028561330444216144830526),(1836,8670947100776257691751),(1837,15827545123067422515222),(1838,15772491888),(1839,129208187265096),(1840,255034388472318876668064350216),(1841,1153060608600186933),(1842,1950072384023330824),(1843,65288783476248604704972947),(1845,93695256293359970259755046),(1846,129208187363545),(1847,16913358933),(1849,140753260740732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598536,get4 s2598536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1104243863b0c51 0x97443a85db0bba 0xa0c13e81910612 0x19b47374441830a) (w 0x13b425c890b0c52 0xc1c2ed85dd0882 0xa0c0c2827d0612 0x17745df819104ba)) (q (w 0x64418483070bb6 0x646141818504fa 0x287212ec23d14e1 0x1672183c35b06ce) (w 0x1382220c2190bb6 0x39ca34fc40b024e 0x2502428c5070a22 0x7741dd41918322))) (q (q (w 0x2a1607d87fa9473 0x25625dfc6cb0dc1 0xc2268ec1c30236 0x614141827d0b82) (w 0x6160c885c90322 0x39aa0c8c1b90775 0x1b9c3b3427d8e06 0x1d9e2fe8a1c8613)) (q (w 0x1b4a188c3110779 0x371a6fbc2571a4e 0x2eae5d58e538686 0xd1c43a8e55125d) (w 0x19a42a689189cd3 0x18ac49c892f0bf2 0x39ae2ed85dd030a 0x1fec06c897d1231)))) (q (q (q (w 0x249429585331216 0x1ad473487d71cd6 0x1c1c385896b131a 0x19647238355076e) (w 0x2eac461839f0bb6 0x39ae49e89411156 0x21d44b582df1ba5 0x230c1aa83471cd2)) (q (w 0x249429987fa9ba7 0x374c3eb81dd039e 0x2eac461839f1cd6 0x24f472386591282) (w 0x17740c2862b1272 0x394a5d5c8ab0bb6 0x29746b34dd38672 0x394e1cf894094bb))) (q (q (w 0xcf4734c6351121 0x11047224bab9756 0x21d416f892f1282 0x374c4618e531756) (w 0x17740c2862b1272 0x2cb2220c8ab0bb6 0x100c1e889410372 0x246447d8e5910a2)) (q (w 0x13e449789251216 0x18ac49c8db909e2 0x192c2ed85dd030a 0x2f9c6fe48518882) (w 0x24642fc854d0242 0x18ac49c892f1282 0x1f5c2ed85dd030a 0x192a428c8511757))))) (q (q (q (q (w 0x374e49284411cda 0x395c497485190a2 0x13e4492891911f6 0x614315893909ee) (w 0x110432585db0bba 0x21444618e531756 0x1a0a220c8ab1ba6 0x1a0e08184f112c2)) (q (w 0x214622086711cdd 0x214448586831cd1 0x19f4338893d0896 0x397a341c7d70882) (w 0x22ac09084e30806 0x17e46fe87870e72 0x24bc34189410a9a 0x19f4492867b1272))) (q (q (w 0x19c449e8e4d0882 0x2242341c9190882 0xedc1aa87731c96 0x1fec3c681d70e22) (w 0x22ac1cf88830cd2 0x17e434188c309e2 0x15343368939125e 0x19bc49289411232)) (q (w 0x1bc38947738882 0x54c0ab8bdd018e 0x1fec40e81e10366 0x137c58e8113024a) (w 0x1e1c3c5873913ba 0x22ac1d7839f0cd2 0xa0c485883909f2 0x17e434188c3050e)))) (q (q (q (w 0x157c3368939125e 0x24642a6844b088e 0x110433789251282 0xcfc6e342838ee6) (w 0x16b2141c283068e 0x12544e842879496 0x227433443af8a9a 0x111e2a68121073e)) (q (w 0x24e449785f91156 0xa0c3eb89410cda 0x19bc49286831186 0x21d2141c9190882) (w 0x141c53c444b85be 0x22ac4f384d30f16 0x121c46184f10206 0x159c14186810c5a))) (q (q (w 0x17740c286830882 0x250448c854d0bb6 0x157e141893d1c9a 0x224414186351279) (w 0x2aac225455f8abe 0x2a14524444b876a 0x18d4448835506d2 0x1a0c4618283127a)) (q (w 0x1c4431a88910896 0x22ac1cf897f0f1a 0x24e434188c3125e 0x157c49289410cf2) (w 0x112e141893d0882 0x2a4a2afc9631b39 0x111c2a68d8f0b56 0x21d22eec121073e)))))) (q (q (q (q (q (w 0x18d411e88911556 0x25fc3c687030662 0x177449286791272 0x22ac48c839f0242) (w 0x230c2208941125e 0x1f5c141893d0d06 0x125450d42838896 0x112e16f8e448883)) (q (w 0x29e2316c2190625 0x24943ad854d092a 0x17e42018e630b66 0x21d449c88fb047a) (w 0x16dc2e485c10b8e 0x176c32c85070506 0x24bc4a088ab1232 0x19c472383811122))) (q (q (w 0x1a0e1ca897e8bb7 0x1c4e11e812117c9 0x1ebc4bf81ef0355 0x20743ac82e10f12) (w 0x100c5e185b31776 0x22ac48c85f9047a 0x61446f85d51282 0x21d42ed893d0b6e)) (q (w 0x24bc2e089390b92 0x61614185c711f6 0x37f43c387391299 0x18e40c245db8a9a) (w 0x7144e841858506 0x397414147738aa6 0x12542a6856a8f5f 0x1fee50685ac8faf)))) (q (q (q (w 0x134426a80fd0a81 0xa0c2e48874903b 0x214665883bc9073 0xe7c090889d13cd) (w 0x22465448b9c90eb 0xed238cc7191919 0x1d5c2d6490b86aa 0x24e62018890924b)) (q (w 0x24f4388890b1c8d 0x100c2d98bbb0eba 0x22ac48c839f047a 0x24bc47d85f90c72) (w 0x237c2ea89410b8e 0x1ebc16f82830b6e 0x190441c81851186 0xe7c67641858506))) (q (q (w 0xef453a82588507 0x19066ea8e548bab 0x8f44bf8e431719 0xed23d7c2df073e) (w 0x1b8241cc97f13d6 0x15346da48ab987e 0x154430186629187 0x45c068813e8cc7)) (q (w 0x108e031842291bf 0x311247dc4b70b11 0x242e2b785730a16 0x246608b811f0d25) (w 0x24be1b382db0769 0x2e7249ecc450ae5 0x146458f4941931a 0x48401a832e93d7))))) (q (q (q (q (w 0x29d6228861e9437 0x29e61d083990dc9 0x562542c5f90b65 0x9c26c4a89804e) (w 0x19dc2998dbc804f 0x2aae4c689e69527 0xabc16c83971439 0x2c7e2468c8085b3)) (q (w 0x18725c6c1df1b11 0xed2235c47108d6 0x49c349417782ee 0x32063398a4e9757) (w 0x146e37187410a35 0x95a371c3811a11 0x6ba3a0c2551b46 0x1bc3a14c8d82c2))) (q (q (w 0x3012684c0ef19db 0x19dc1e94c058bd2 0x5c6494d8f8702 0x5c00e82589927) (w 0x7b41018792803b 0xcdc1028d8e9b47 0x86c1af83129b6b 0x25ee10d897a9b7b)) (q (w 0x371e3f483871131 0x374e47a85330fe1 0x1682721c55b18d9 0xadc04c4e478cae) (w 0x1f9c42088928133 0xe045f588ac856f 0x39360f687de9083 0x13f428d845714e9)))) (q (q (q (w 0xdac189445788d6 0x8f42d9436b8436 0x13f6091832c88d7 0x8ec27080370e81) (w 0x8ee3648687024e 0x187a28dc5f30465 0x614144468785be 0x1b260c289bc8513)) (q (w 0x2b521d6c1850759 0x61434a49bd830a 0x29d60c28aa88d2b 0x2a621c4c1850711) (w 0x6145734a99830a 0xe0e0c283829553 0x294256ac185179d 0x61460f4a51830a))) (q (q (w 0x2d460c28b5095cf 0x2e4a54dc1851535 0x6140044b93830a 0xbb60c282ec8013) (w 0x4a007c185001d 0x6145f14013830a 0xbee0c282fa979f 0x35da1b9c18506e5)) (q (w 0x6144fd4be3830a 0x307e0c28d6493f7 0x88a0c2c1850331 0x1d0a0ccc253052a) (w 0x7cc3dc42958256 0x36726b2c9c90fa2 0x243e44d778226 0x395e1cd86e49ca7))))))) (q (q (q (q (q (q (w 0x1dda72cc0ef0e55 0x1d0a72ec0090026 0x307c0048e5f8026 0x31b260fc4a9093a) (w 0x1dea731c4a9093a 0x39a60048013001e 0x39ae46281e50ff9 0x1ab40f781e50f21)) (q (w 0x4c0078e528d5b 0x39b610a83209ca7 0x2aa2737c11302a5 0xf22627c22b189e) (w 0x185a738c3ad13f6 0x4c3924e738ede 0x27ec1e84e758012 0x363c0c589fa9cef))) (q (q (w 0x29c6c181b69cf3 0x37c3e140a7825a 0x37c4044d8390fa 0x3c72f4e7b8f72) (w 0xd7c3724e5f8012 0xda43f24e7d86ae 0x1f4406f888a9cff 0x3a0e0ec87909d03)) (q (w 0x224a270c40509c1 0x1f02742c7d901be 0x3a1e56c87b701ca 0x1fda270c12709c1) (w 0x1e42522ca451c9a 0x1e4a726c1e103d2 0x393672687df03ea 0x1f92744ca750cb9)))) (q (q (q (w 0xbdc1444a2d945a 0x46c6be42f785d6 0x3a2e0b082889afb 0x29d40d0819b0122) (w 0x3a3e0f9880a9d1b 0x2a6a748c5cb0865 0x126c3ce42c18582 0x3a560ef8ad69d27)) (q (w 0x6125cacb950f85 0x4143be418582be 0x2692082c7b701e6 0xe6c1954e9789ea) (w 0x39d215ac609056a 0x3c72e4e75801e 0x246423484389cbb 0x3742b98c571c1a))) (q (q (w 0x4ce1ec854d0266 0x66c0b0c1611ce1 0x119c17f809488d3 0xeb423481970792) (w 0x3a3c452409582c2 0x172c4fd827082c3 0x53a0c5c22b0316 0x6120cbc06d025a)) (q (w 0xbcc1d641858256 0x105e20b83d308cf 0xe141ba89fb15cd 0x39c62838a1088d3) (w 0x99a73cccd51cf1 0x9ba747c24b00da 0xf9471f4e998b8a 0x34406e86929c7f))))) (q (q (q (q (w 0x61600881849d37 0x394a74bc0851d2d 0x1c9a74ec55b0aba 0x127c3064e9f80da) (w 0x3a862ad8d628c1b 0x562751c2e70705 0x7b40a9426384c6 0x3a9e27989ba9d4b)) (q (w 0x34e2754caeb0c39 0x3643ee4d398936 0x3643e84eab9002 0x4cc26e4ead8fee) (w 0x4ce55889dd09be 0x3abe558878b1739 0x13e44724eb189be 0x3ace5ce888c91cb))) (q (q (w 0x252584c2271611 0x2561bf89551442 0x347a510c6991ab5 0x3ad6092854f0396) (w 0x3ade23783ff1a9d 0x3ae62f485c50b39 0xfea5efc38d17bd 0x2a6c50a4ebb88c2)) (q (w 0x285613682710576 0x3af611580850b96 0x3afe0e7839f195d 0x192a760c12b0eed) (w 0x3b162e78ec38cf2 0x1a4a763c06d0e9d 0x1a7e4a784390d3e 0x253e03c806d0e85)))) (q (q (q (w 0x3b2607d83890649 0x13dc765c6950c95 0x1a243914ecd8b92 0x13741f083e50246) (w 0x1cbc55884c91b3a 0x100c2d887550eb6 0x3fc3a180311266 0x1ffc45a85130196)) (q (w 0x8d415d89291d92 0x253c138826d1d9a 0x23fc2e4822b10b6 0x32431988af10b2) (w 0x21427c8eca87cb 0x1dd21f2c3e50ba6 0x144c3eb4ecb8e22 0x24d43fc89211262))) (q (q (w 0x3b36329859c8faf 0x291c50a4ecf864a 0x1e45534a158456 0x13142e4822b142a) (w 0x21450a4aa787ca 0xf961f28aa70ba6 0x25fa553c0791d3d 0x1cfa543cd9d150e)) (q (w 0x19b43254e659cca 0xb42314e9f8b9e 0x22ba016c59f0b3a 0x18cc47f44638c66) (w 0xb601683209da3 0x3b562e48ed38456 0x2c0c4be4ed7898a 0x102c1228ac69db3)))))) (q (q (q (q (q (w 0x1a7e4b1869e9db7 0x273276eca1b0281 0x3b7e2a5848d0812 0xcca770c1c51a3d) (w 0x167c771c59d07da 0x8ac2e98c2f063a 0x17f412185ae9dcb 0x17862f08dd08bfb)) (q (w 0x1eca6e8c6331251 0x18cc4a34ee78106 0x118c09082111dd3 0x3bae7728aa31ba2) (w 0x255455a80710e85 0x231c64287ff0316 0x3bb6288851310b2 0x347c0c581db1dcd))) (q (q (w 0x18cc2a68859118e 0x3bb42318ee90242 0x3b947758aa31ba2 0x3a9a551ced707ca) (w 0x144c5604ee78cde 0xe7c0e987d10a9a 0xd541c081050f8a 0x1f7418e878f116a)) (q (w 0x22f2082c22b0f86 0xd541c087f71d7e 0x22d418e80cb01e6 0x229449587850242) (w 0x3cc3f44ac18456 0x3cc4004ebf8eee 0x3afc09082110e9e 0x23404583e681e7)))) (q (q (q (w 0x1b04397817f0992 0x347c3a88747023e 0x22c43ce854d163a 0x22e28981dd0192) (w 0x32bc41185450b01 0x4846cb8d1f0422 0x31418e83550116 0x43c10680bf018e)) (q (w 0x77407981750a26 0x22e06584c50762 0x1b8c3f58ab50e55 0x23628385131aea) (w 0x1e5a05fcc871131 0x76c3718791156a 0x321c46440c783a2 0x4840638d1f0a9a))) (q (q (w 0x22d4045808d017e 0x20c77381051582 0x2a8c50a807100fa 0x3b5c20985d30456) (w 0x3b9c772408b87ca 0x2fe09587c8811b 0x7cc57382a107a5 0x38fc3818c52841b)) (q (w 0x4846ce8edb0e7e 0xf9e1668d4a87cb 0x3b822c0cecb0775 0x18cc44a46e38a9e) (w 0x378a643c08b1547 0x3afe3378caf89ee 0x105424588df1c7d 0x17e412286151ae6))))) (q (q (q (q (w 0x166c2ef899b17ca 0x236220ac12107be 0x121c2d685f7149a 0x172444b84150832) (w 0x1c6c3ac876f0f16 0x1cfc39d8ab10d76 0x235475f87c11ab6 0x3b9c3378885111a)) (q (w 0x321c326887d0192 0x8b475d44158116 0x266c67d8eb90b36 0x237e2e4864d1126) (w 0x293644b88d51541 0x3aee44688d90b59 0x3b5e558878b1d65 0x237c44b854d149a))) (q (q (w 0x7844044a4d898a 0x44c09287e702ae 0x1ce44ee84df163a 0xe7c69987870f16) (w 0x2234338889310fe 0x21427c864b1d3e 0x172444b8a4d0a9a 0x222c643887d0f82)) (q (w 0x21fa526c08b082a 0x3b8643e81210422 0xadc28381d11a3d 0x3b96338860f19f6) (w 0x1e2c7728eb31125 0x153477084df1562 0x222c5268121112e 0x22c43e8c87082a)))) (q (q (q (w 0x105658181408117 0x25c2526c2d30775 0xcf40454b03839e 0x32ee65d8140990f) (w 0x79c772c6430b15 0x3a1c33789951012 0x225c774c24f13ca 0x2254283888b0a8a)) (q (w 0x22c643887d0c66 0x3bb64c988969dd7 0x27943e081211dd6 0x321c127808b10fa) (w 0x141c0dc8ee49dd7 0x222c31988950cde 0x1f0409089710a8a 0x4847758eed13ca))) (q (q (w 0x22c43e89e50f82 0x225a772cc87049e 0x21f47728eeb873e 0x321c045834310fe) (w 0x3a1c2998ee89dcb 0x1f0409089930a8a 0x93c04589e510fa 0x321c4458633112a)) (q (w 0x1ccc3818d669dd3 0xf9444647338992 0x264c2aa85570192 0x279443e87c10242) (w 0x1ccc643824f0116 0x93c4f287c11dd2 0x3b94643808b10fa 0x37221f2cc87112e)))))))) (q (q (q (q (q (q (q (w 0x2b6458147338a66 0x225433787330fce 0x264c40485450c66 0x22142798897132a) (w 0x27943e0812107ca 0xd0c43f887d049e 0x3bac643888b0116 0x22c1a1887f10fa)) (q (w 0x84444b43e5990e 0x21fc1f289958242 0x22c4f287c10686 0x22e643887d049e) (w 0x155c301847309b9 0x13dc76243e58812 0x157e2af86b088e7 0x26ea581c33d1da9))) (q (q (w 0x367c6ce4c8789f2 0x392672486309b3f 0x3b56290852f1ca5 0x196c1e685f30759) (w 0x11a60f984691dcb 0xa52774c12b0ec9 0x11d42084295825a 0x1e1a775c433086e)) (q (w 0x18dc0454925924a 0x8b41fa859e9ddb 0x3b060968ec0845b 0x3bbe096812b0e9d) (w 0x2e0e44f8b830fd1 0x9b4778c2bb0499 0x349c3a24ef384e2 0x153c1ce8db09deb)))) (q (q (q (w 0x100c6a68d4e9b63 0x13471f841e9a9f 0x3be62a689389def 0x214277dc49b0ae9) (w 0x21460ec805f05c6 0x164277ecd451739 0x32c41db4eff895e 0x11ce1a384729963)) (q (w 0x4f26abc4f31aad 0xd1c6574f018386 0x321e1a38c86995f 0x9a2781c4fb0c95) (w 0x1e72782c215042e 0x3a9c44f43e787ce 0x10247194f07914a 0xb8c1dd4e338816))) (q (q (w 0x28c05d4f0983be 0xbd417482889e17 0x77c4f08f089e1b 0xb4465a4f0f8936) (w 0x3c46243841885a3 0x3c4e122840b1629 0x39da72bc3971cad 0x105c1c28375075a)) (q (w 0xe8c699441783d6 0x29d417b857c9cef 0x17142f48beb06f6 0x15f62ac8e3886f7) (w 0x2394728812d0e9d 0xd1c27c808501f2 0x3aa474a4a7583c2 0x1caa71cc49b05c6))))) (q (q (q (q (w 0x357278ac12b025a 0x13dc2c74f178e06 0x174412f8eb89e33 0x1b16362859e8ba3) (w 0x2002780c11b1e01 0x3ae442a4f1b81ca 0x2f9c62a4f1d842a 0xf325f3c54d024a)) (q (w 0x1ee40f28f1f875a 0x2fac3ec85f917ce 0xf32790c7bd070e 0x119e0f289bd08ce) (w 0x25ea791c4f9171d 0x348c790497b843e 0x49c7894d23870e 0x2b9c1768d169e27))) (q (q (w 0x345e1c28375070e 0x3c8632584f9113d 0x22943f48dc71bb5 0x22144fe8b8e9bb7) (w 0x3c9e1a2872d1e4b 0x1e3c60b81b91a55 0x2f9c3dc8bcf1dca 0x177c4d987d90bf2)) (q (w 0x1f0c5cd8beb0a0e 0xe043e98a230cb6 0x1f743df87c10672 0x2f9c4084c178f7a) (w 0x3ca627c8b9a9a57 0x34aa795c8f7111a 0x17e44d8814d1dca 0x20ec44f88fd1736)))) (q (q (q (w 0x2fac7958f23110a 0x3ca448049b1868a 0xd1479389b1112e 0x26c41c08f249363) (w 0x18dc7768c17068a 0x305e5be87c09363 0x22344458ef91125 0x224c77c888c9a57)) (q (w 0x222c08981669e4b 0x266c793cef917ca 0x225c446887d047a 0x193418f865b10be) (w 0x266c5d04f29868a 0x3cae6dc888b1df2 0x3cac2e08f271125 0x225c446887d047a))) (q (q (w 0x3ca41c2838110be 0xeb260bc64d182e 0x363e6c783cd053e 0xe043de87b91aca) (w 0x13ec5f281250ace 0x2fac5cd823d0fb2 0xce41c087d30f86 0x104c3ee87bf0f82)) (q (w 0x3b9409288089e4f 0x34ac11e820517ca 0x20ac446887d1336 0x196c326885f112e) (w 0x365c40c4f2997d6 0x3cb649087f9114e 0x22b4600823d158d 0x4945f24f2f90ee)))))) (q (q (q (q (q (w 0x22944378817047a 0x3cb42018f2f1df2 0x2ff60928bfc9e5b 0x24d44588823047a) (w 0xf341ca8f2d10f6 0x2e6c27b814d1dca 0x2fac7948cd501f6 0xd14209865d0a0e)) (q (w 0x55c68b8808829b 0x814089812517ba 0x17044498d2b17ca 0x21f411e8f2b0c7e) (w 0x217c44b882b111a 0xd140a683850702 0x26c42098c171e4e 0x18dc776864d098a))) (q (q (w 0x155c2aa8ef68c7f 0x2ac440684dd134a 0x49409381231592 0x2ecc27b875b0226) (w 0x17e411e88bd08d6 0x22fc44c84031df2 0x231479188b71192 0x218c43f8563067e)) (q (w 0x3bb431b863f0f8a 0x1dbc714463f8192 0x54c0378e588eb7 0x26c614e8f1502ae) (w 0x30a424d8ea915ad 0x26c40dc81e90f3e 0x22dc406863710fe 0x226477c85f917ce)))) (q (q (q (w 0x153431d863d117e 0x271446287c510c6 0x18fc33686711342 0x254a31fceed0c9a) (w 0x7144d5495383b6 0x3b5c26f49b18236 0x2ece0ed8dfe9593 0x76c56b8c1792a2)) (q (w 0x48411e8e0e95af 0x34ae446887d1a2f 0x2e22707ce6509bd 0x39946ce4e59839a) (w 0x46c2ac8e0e9ccb 0xf5e1eb8e3e9daf 0x2b64389899b1525 0x1934446887d110a))) (q (q (w 0x2b660318e649527 0x223443e8d031109 0x16741c28cb89def 0x17a478acbeb0b36) (w 0x34ae2a68d2a9e4f 0x206471681b91dc9 0x2f3c3ce4f29914e 0x345c456880b15ae)) (q (w 0x32c5f589b11e52 0xce41c08cd50e5a 0x18fc2a686711a56 0x3b944034ad78c6e) (w 0x26ac4d88d2b8372 0xe0439681210196 0x217c41388610672 0x3bb42a6863715ae))))) (q (q (q (q (w 0x26aa56bc6710c7e 0x3cae08d85590376 0x3a746898ed51ad1 0x7cc27986711792) (w 0x174663897c9ad3 0x2f3c77287ab0372 0x86468b8559102e 0xe04396831d0196)) (q (w 0x2484445823d0672 0x2022663c671108e 0x36ec19c8d6917e6 0x20625f9c1210ce2) (w 0x15fc0658ee51dae 0x288c39680631736 0x212c47b83390702 0x3bda76bc671111a))) (q (q (w 0x1c4c4084a939526 0x345c7728559103e 0x288c5cd8beb0afe 0x2a4c19c838119aa) (w 0x19c46638bf31dae 0x15fc772880a9527 0x288c06c8f2b1736 0x229441783390702)) (q (w 0x18fc549887d1bb6 0x2a4e31b8ad70ce2 0x32c7728f2b100d 0x1cb45cd857f0fca) (w 0xce41c08a2317e2 0x2a4c42f882710de 0x18fc7768ad70c6e 0x153c4d84a938ce2)))) (q (q (q (w 0x2ecc58c82529363 0x208c5e787b517f2 0x2fac10c80cb1362 0xce41c0831d0e5a) (w 0x22c411e8637112e 0x3bb449a887b10ba 0x2b5e54986710c7e 0x240258cc33910f9)) (q (w 0x225c19c8dbb15b2 0x48440080d90c6e 0x24d449588b114ce 0x2b5c54986710c7e) (w 0x2a4e7768a9310f6 0x315c028848d1911 0x50468f857318e2 0x1d1439f86bb01ba))) (q (q (w 0x12362a684df12c6 0x22fc11e8e131191 0x22640908eed10c6 0x325a56bc63f1526) (w 0x1e7c35b805d1852 0x2b660dc81f1027a 0x2fc62ad85031b31 0x2b646898bc918d2)) (q (w 0x3cac45b880d09e6 0x23143f5871301b2 0x18dc43f8563149e 0x48456b89a1117a) (w 0x232445f8899047a 0x3bb431f8a9310c6 0x293e31b888e8c7f 0x3c8c115814d11f1))))))) (q (q (q (q (q (q (w 0xe041a28a49063a 0x5363388637111e 0x38b440d81b91e3d 0x32c152884f1362) (w 0xce418f831d0faa 0x223c1c0865b029a 0x24fc338854d0c6e 0x13dc5cd414d9152)) (q (w 0x29261c083390ce2 0x2e9a549c1f31e3d 0x2a4c40d85590752 0xa9452487d50242) (w 0xce41c0831d0cb6 0x5344918637111e 0x2304338893f1152 0x53631f884f0bb2))) (q (q (w 0x16ec462856315f5 0x2294279889e8c7f 0x1efc27c88689037 0x24846dc87d2909f) (w 0x2b5e31b888c9247 0x24c42df88711606 0xd1479188f70d36 0x19c42db84c50fa6)) (q (w 0x16ec79387d895b3 0xce41a183451332 0x32e25d3c6710b6e 0x166c2ce83850702) (w 0x19c43ec85e917d6 0x13e434d88fc97e7 0x93c2dd85bd17e6 0x2fce2db86710c96)))) (q (q (q (w 0x13e42dc869b10ed 0x30a62db87bf109e 0x19c42f483011c91 0xf4417f878e98af) (w 0xeb44e781b903aa 0x1f642fc8d970f72 0x348c3db851318ae 0x1f7427d854d1612)) (q (w 0x159c26287bd0f86 0x27f2584c6710c96 0x5342db864b0c6e 0x16e431b88de98d3) (w 0x2c2427c8b0318d2 0x2e9c3258bf31852 0x5342db84c515b2 0x13dc49348df8ce2))) (q (q (w 0x104c2dc869b0fb2 0x248c5d3864b1366 0x5342db84c511be 0x30bc44248df8ce2) (w 0x3ca2491c88b1126 0xe0418f80cb16b6 0x153431b888d0672 0x212c45389350ce2)) (q (w 0x2c2619c8ad695b3 0x2c0c40c81a91119 0x24c42df887108d2 0x2c246dd88f70d36) (w 0x2b644908a670ff2 0x131449a88a71096 0x3c5256cc6710b6e 0x16ec31b88931336))))) (q (q (q (q (w 0x2b6433885b70c9a 0xd0c3c083430672 0x74471747818672 0x248c44b82b70a9a) (w 0x153449342b78ce2 0x23f44a28d1709e6 0x192c15b838117d6 0x210443e42b78ce2)) (q (w 0x16ec2de8637056e 0x1e0456c86710b6e 0x192c62b869a856f 0x34ac71648418ce2) (w 0x13cc4378b4d1362 0x32c43b85b910d2 0x217c1c0831f17d6 0x16dc338864b104e))) (q (q (w 0x222c2a68eb09363 0x225c2dc888509e6 0x16dc338864b1126 0x26c44208e1b0242) (w 0x21060a685b7098a 0x21044308e1b10f9 0x2b643c082b70c6e 0x8ca15bc14d11be)) (q (w 0x16741fa87818542 0x22dc2f48beb0b36 0xcfc2dd85bd118a 0x16dc31e8999068e) (w 0x3c8a420c8bf0f8a 0x16f446288b70cda 0x16e446248df8b76 0x26c62db88b70d36)))) (q (q (q (w 0x218c4d88ebd15f5 0x13143e2884111be 0xadc45f8833029a 0xd242b188c49083) (w 0x2bea46fc24f0b76 0x53446f8863067a 0xadc4208131117e 0x158e2b1887e91bf)) (q (w 0xadc45f863f0299 0x32c063813a8c7f 0xc84026808300e2 0x18dc43f822b142a) (w 0x153426f873f0d76 0x26c4773822d117a 0x48446f863f10c6 0x232445f88991082))) (q (q (w 0x5342db84c5056e 0x125c2b684de818f 0x146c2cf414d824a 0x8c42cf422d8b36) (w 0x2d6c3dc42b787ea 0x15b65ad88a48a37 0x18fe52389fb04dd 0x210641d8085148d)) (q (w 0x2e7246fc6370f81 0x15344c949b18f1a 0x382419749fb8242 0x301256cc5f9148f) (w 0x3c3934afb896a 0x582584c0130012 0xc4a0b0c1210236 0x15746db4ba78de2)))))) (q (q (q (q (q (w 0x2e841508bea97e7 0x2a92602c5e90b3a 0x17b43184aa587da 0xaee15d862a8bdb) (w 0x12e42b98c171bd9 0x18a260bc487093e 0xb1415d4c298c16 0x17043368c048577)) (q (w 0x30162fb8628858b 0x140262bc1cf0fed 0x15742c34c698806 0x1a3c73e4c89893a) (w 0x17c429d8658992f 0x32e62fc87d28a77 0x331e08f80511c1d 0x34ca68bc3491b75))) (q (q (w 0x34ae72a8d239522 0x229a229c4530ebd 0x7747164d998bf2 0x15cc48c8b1e9b6f) (w 0x277409e8c830ade 0x2c7e385870f0d6a 0x19aa641c637112d 0x16ec6edc39f047a)) (q (w 0x224c46c888d10fa 0x9226f6c54d018e 0xa4c12882590b76 0x1a3c1d086d114f2) (w 0x47c09a83bb077a 0x374246870f0db6 0x77409983ef01a2 0x153406382df0c9a)))) (q (q (q (w 0x162c5e48e9c8267 0x31c1d88d168493 0x31c6ed887c84a3 0xfbe42f888d0b76) (w 0x922128c2511115 0x7b4124cd131daa 0xfbc2ac880904a2 0x37b446c888b09e6)) (q (w 0xb1444988851906 0x2a5a128c63710be 0x32643b4805712c6 0x9d414b82930c2e) (w 0x19bc6f6888a84eb 0x18dc42f8251112e 0x7745704251858a 0x13dc0fc859087df))) (q (q (w 0x31343fd892c891b 0xf843af46d18bb2 0x1c6c3b784190c3e 0x1fee76583b487c3) (w 0x1e0e64587831899 0x122c23785ff1779 0x17fe1698e7c88df 0x2eda54bcd710d61)) (q (w 0x2b2e00b801d1596 0x3a72570c5331d11 0x19bc2c88f190a5e 0x3aea5dec1ed09ee) (w 0x45c71f841f0e3a 0x223c0318e65023e 0x223444985bf1102 0x59268bc41311aa))))) (q (q (q (q (w 0x21f4243846b141a 0x1c640b24a0d977a 0x7c4299858d090e 0x352c68b879b1d0e) (w 0x15544048a0d0f82 0x235449c85450ab2 0x222c33788d9111a 0xb7c641846f1e4a)) (q (w 0x18dc449885f0b7e 0xb1406382510826 0x17ee2fd87668e33 0x77c3b3c9e10779) (w 0x23961a388e4941b 0x2bea68bc6791aad 0x3240734afb8ce6 0x355e0648e3c81cf))) (q (q (w 0x39e20c5c3350315 0xcec75e4ddb866a 0x83610a820c9bdb 0x22d220bc341082d) (w 0x2c0534e0f867a 0x25619a8094814f 0x1782362c5cb0d89 0xf6471945e18bae)) (q (w 0x386e0938eda9c27 0x17ea34dc5c10d35 0x90c60c45fb8bb2 0x313e19a8c4e9833) (w 0x115a245c48b1d6d 0xe3455a4457989a 0x38be084831e989b 0x13a426885930c95)))) (q (q (q (w 0x164e337852b0cb2 0x2326edc3811bb5 0x1114053408d867a 0x6160768184814f) (w 0x11a204ac1e50129 0x46c37144698cee 0x341e0318d068dc7 0x38b2719c5130ae9)) (q (w 0x16442c381b90a8a 0x38b62998a251cc6 0x1ac24e1caef1385 0x38fe6bd8e3d953e) (w 0x12d431482c10cb5 0x17a471f892b15f6 0x2174326894515de 0x15c34f42c18b8e))) (q (q (w 0x1d44671825718e2 0x1adc35d896b0db2 0x7746bd85470d62 0x8f449f892b1b6e) (w 0x1a7e16f85bb0242 0x20040e78e3d12f9 0x1a7c33784f31c5a 0x31c11e81210582)) (q (w 0xe3468842c19202 0x277477d87b48d3f 0x94c3a786db1a62 0xc7418f821901de) (w 0x1674541870a9a23 0xd5432983bd1b6f 0x144c6cb88231a22 0xadc34f880103ae))))))))) (q (q (q (q (q (q (q (q (w 0x19bc2dd82df1256 0x13e419f8f231386 0x24042e382c10fba 0xb06063823d0c9a) (w 0x3ec0fa8b69029d 0x16143a249c3867e 0x20040eb85130aea 0x13403087b51386)) (q (w 0x8f44958495159e 0x1a6c4a285bd0806 0x104c0638d030fba 0x2ff22c2c4c50582) (w 0x390a4e1c8b111ba 0x19643dd858b0be2 0x2c5418d8e6e96d3 0x195c29783fb0b42))) (q (q (w 0x208c0f68bc116d2 0x19bc27b8b9b1386 0x340c3ee833f0b0a 0x8f416084130806) (w 0x131449a887b1162 0x38ca160c0c9018e 0xb0438c458593ba 0x2da60df8c0a8583)) (q (w 0x141c60b8c05139d 0x17a45088a35144a 0x9d251ac38d0cda 0x143c28483990742) (w 0x2c7c4e78cb5077a 0x22b42dd82df0bf2 0x331c3268175146a 0x31c2a680c903ba)))) (q (q (q (w 0x1e7213ac30f1152 0x19b42f486290972 0x366435d88ad1766 0x2c744e787510bee) (w 0x2eb413a87e90a26 0x1534453889f03ba 0x144c4e74275818e 0x22b43f485f903ae)) (q (w 0x2eb4790866d0d3e 0x153413a87c314da 0x9d6453830f018e 0x2894644883d1cb9) (w 0x20f61c6853303ce 0x7c435d8dff0f39 0x397430b8d130eea 0x196c290852f0bbe))) (q (q (w 0x177c7394a358cba 0xef458fc59d0e1a 0x17e451a8355062a 0x384445685bb05be) (w 0x1fa40e785c71b76 0x31c2be880b107a 0x29b4791483d8cde 0x206c337883d0f86)) (q (w 0x227c4538275114a 0x33f43fb4275861e 0x25f44bf81cf124e 0x1c0438186b90f1a) (w 0xe7c490823d0662 0x206e06381210422 0x24c40e782df1db1 0x10d241ec39f0ff2))))) (q (q (q (q (w 0x1341fe8791096e 0x4fc6ad81d9039e 0x1c0435c8ab112fa 0x384441e823d0662) (w 0x19bc2798dbb1b9a 0x31c1cf85c71036 0x2c2240dc2750242 0x15142c6845d094a)) (q (w 0x198463789930f4a 0x374c1c68a2503ce 0x15f4408839f0fe2 0x48410888f50cde) (w 0x25bc4be458d818e 0x1634512c1cf107b 0x9d41cf81211036 0x13e4325458d818e))) (q (q (w 0x259251ac33f1037 0x1f4c11e87e11366 0x31c33685cd146a 0x1c6416082750b1a) (w 0x30160f68d1297fb 0x17e42dd854d0cd5 0x19ae2fc866a9817 0xd5418a8b1f0769)) (q (w 0x196c2ef8bb8963f 0x302c4d9864b163e 0x8f42dd82df0bf2 0xe7c51a87d30fb2) (w 0x16345fe85c7018e 0x2ee638c82c104ea 0x13e40898b630f59 0x15341088f0f067e)))) (q (q (q (w 0x24843e989311032 0x302c3e84c17873e 0x8f43f04c6f8fb2 0x1c340c881568fc3) (w 0x1e1436c806f025a 0xc7c10c80ef04a6 0x36dc1da4191863a 0xb7c0c883550ca6)) (q (w 0x1f8449388170b76 0x31bc19f84f9056e 0x19bc5ad8c17047a 0xe7c5fe85c71772) (w 0xb042c680c704ea 0x131434d41918e32 0x1fea3f0c1910ca7 0x121c5cd816506aa))) (q (q (w 0x23d42a281ed0b1e 0x17e4605866b1366 0xe7c47b823d0b76 0xb7c2c687cb067e) (w 0x1f8447e8b5b1022 0x1c641608275018e 0x8f4605458d8322 0x163433788f511ee)) (q (w 0xe7c0c887e111fa 0xb0438c80c704ea 0x1ccc51287e48323 0x21bc2a2866f09e6) (w 0xe7c09082111326 0x31c2be880710c2 0x19b42e68a3484eb 0x1f8619f8f228b1b)))))) (q (q (q (q (q (w 0x3c3c0898b630f31 0x19bc437854d0422 0x21dc5ad88070fc2 0xcfc430839f0b1a) (w 0x21a413a87bf109e 0xb0438c80c70322 0x9d620986528323 0xf5c20f82870e2d)) (q (w 0x17e42aa8117023e 0x229c20189391cca 0x22a445685bf0916 0x341a245c06304ea) (w 0x122c1cf812112de 0x3be43ec448b818e 0x153449c88a68fc3 0x213e45688a50ff7))) (q (q (w 0x29c2214a2584ea 0x14bc0a98e5d01de 0x2f042c58ec10a42 0x15142ac880b03da) (w 0x229c13a88ad1272 0x20bc3e184f70d3e 0xc3c5368a250cde 0x31a43e94a258916)) (q (w 0xb7c65c8a0096c7 0x1f642a684950b7e 0x18725dcc39f0fa2 0x1cc43b7861708a6) (w 0xeec1b281790992 0x33bc3834179876a 0x31a4498417982f2 0x19c3bd4453924e)))) (q (q (q (w 0x2f7c626814f0462 0x75c517473181f6 0x7a439887f90fae 0x3c3c40c81130f5a) (w 0xe7c634854d0422 0x31c22982df16b6 0x5e422b84c88e63 0x292c1eb872f0ed2)) (q (w 0x16cc2aa81230eaa 0x386c6a085f917ca 0x24840bcc23d0806 0x16fc23786d10e62) (w 0x2ee419f845305be 0x122c064864d04ea 0x114e0638a25073e 0x16fc16f846f02f1))) (q (q (w 0x3243ea87d90fa6 0x31ec1da4179873e 0x1b4449b4457873e 0x161c26d8f108da3) (w 0xf5c2648507065a 0x2a2c27e84e10da2 0x1c2c4b589630e5e 0x15141da87070e12)) (q (w 0x115c2aa855707af 0x3bc3b24457873e 0x3cbc0898d3102a6 0x349411e8403158e) (w 0xb7c60a89310406 0x2e6c2db835508ae 0x5e419f84f70c96 0x114c2b3866f04ea))))) (q (q (q (q (w 0x31c3268a25073e 0x16f449841798916 0x1a6c43b42758b7e 0x104c262854d1272) (w 0x115e0bc886088a7 0x21c2245c4a51ce9 0x34f2229c17908a6 0xe342998661150e)) (q (w 0x48458d81cf0fca 0x100c0638457073e 0x114c437866f10e2 0x19c69b44c982f2) (w 0x26945e081530f32 0xf5c08981ed05c6 0x2d6c2aa8d9f100e 0x2e6c43b83551272))) (q (q (w 0x192c2db83e50d36 0x13243df833f09ee 0x21c4229886f0cde 0x104c0bc8457073e) (w 0x131438c82c10322 0x23e47764179818e 0x1f7453a88228323 0x174c0c842c19202)) (q (w 0x19bc78341918b6e 0x18dc43e43d78ace 0x1ac42d48ce887cb 0x9240dc897d1636) (w 0x19bc279808b111a 0x222c44788851012 0x484108857d0c6e 0x2392229c0c7073e)))) (q (q (q (w 0x2c7474a81131c9a 0x1e2c39c89dd09be 0x23643348be70f0e 0x27f474f854d1126) (w 0x1f0444283470716 0xf941cf84530c6e 0x93c063864d1906 0x1694596438b82f2)) (q (w 0x22a40458cf5139e 0x1534187866d114e 0x3cc45a4453915a 0x144c50a807100fa) (w 0x114c45385f9139e 0x31c0ee854d067a 0xf5c458889f114a 0x37b2079c191067a))) (q (q (w 0x227c19e87c31082 0x5e41c5819101e6 0xf5e2d4832e81e7 0x2c6c358896b126a) (w 0x3cc09081dd1af6 0x24ac187893f0116 0xe2c19e89011dce 0x1f72229c179018e)) (q (w 0x217448084531bda 0x2b02229c1790716 0x3b9c50a807100fa 0x31c108833d0322) (w 0x115e2628b030242 0x20c04280710209 0x159c19e8191142a 0x285442d8aa6820b))))))) (q (q (q (q (q (q (w 0xcf40c881050f96 0x211c6f687d0820b 0x26cc325866f11ea 0x3cc2298457020a) (w 0x5e40c8838b067a 0x76402f814281e7 0x16e434d88ac820b 0x104c2628eed114e)) (q (w 0x4846cf41919152 0x64431b839f111a 0x1a6c4984191818e 0x19a21c5c413098a) (w 0x1c0c3c58a710b4e 0x1534550873f1562 0xe2c2018653124e 0x31c1f2839f0826))) (q (q (w 0xe2c2dc8ad68717 0x3bb21c5c0f31906 0xe2e0bc838b149e 0x237c1f2c3471b0d) (w 0x320c0c8838b0cde 0x2c0c0bc80f30b92 0x13140bc80f30826 0x5e62ac8e7681e7)) (q (w 0x1ccc3dd8bc91d41 0x5e20c8c53303ce 0x3c8a1c5c98b1522 0x36e44644453868a) (w 0x132619c8dba88af 0x291a1c5c39f0715 0x8f42fc84e18b76 0x15f6090883c8aaf)))) (q (q (q (w 0xcac2d3ccc90b61 0x1a644a64661847a 0x1b462dd82528d33 0x1822397c1cf0279) (w 0xe5c1cd83ff0612 0x13747148687052e 0x1dbc1de83bb129a 0x1d143a5871112c6)) (q (w 0xb7c2df85730ea2 0x7743db4297892a 0x37bc108430983ae 0x37406487e91002) (w 0x31c0b6875581b2 0x29fa0b6c66d061e 0x1f4c3db87d7847a 0x3ab43aa87bf0fba))) (q (q (w 0x2bd41aa838d172a 0x20f618780c70196 0x22a443081331159 0x662099c0c91162) (w 0x1b343a88aed0dba 0x1a3c63884910a1e 0x666510840b1c26 0x210619786f904a5)) (q (w 0x1b7460b85bb0039 0x19a40eb878d01ce 0xb7c1878cb9196a 0x3041cf854d0fb2) (w 0x1f745ad8211024e 0xa4c111401d8f86 0x1b643838253076a 0x1a3c37f896b0d9a))))) (q (q (q (q (w 0x8f42dd8e1b0662 0x20f412840e79242 0x1d52366c41301e6 0x24f23aac30f19fa) (w 0x347c4b185090e8a 0x1aec592450989be 0x137c284873f1d36 0x16ec0cc45098242)) (q (w 0x14242a38935047a 0x21ec49f894505be 0x1d5409981210422 0x31c06e81dd01a2) (w 0x25920ccc0c9061e 0x1efc00e866d0b9a 0x105200ec0c70332 0x39a0ccc05d03b2))) (q (q (w 0x48467e892705be 0x229406e80d1073e 0x1f44756886f1256 0x94418780c9003a) (w 0x31c07984130d9a 0x131c3a888ea803b 0x12540a08cbb0d76 0x24044a285bf00c6)) (q (w 0x4cc090821110f6 0x39e06381dd02da 0x1efc3ee8b630f85 0x39e06380e70f96) (w 0x2e8c49387131241 0x21bc49588a5071a 0x39c3e888f51d5a 0x76079801d0e32)))) (q (q (q (w 0x1612073cdad14ad 0x1ed440086db0936 0x2040dc81e104ae 0x5540a98823009a) (w 0x2102099c113024a 0x5b619f8bdf0432 0xc7c10c835514ed 0x75c5e68f231d9e)) (q (w 0x16ec099816d1002 0x22c449a82df047a 0x104c065887b128a 0x163419f80c709f2) (w 0x7d45978d1e8267 0x5540ac81130372 0x17e471c879d0102 0x218445388ad0b76))) (q (q (w 0x169465a42518a9a 0x2040dc8c150506 0x5540a98501009a 0x8445ad8113182e) (w 0x153419f84f90262 0x7a40a94415873e 0x3c3c08988070f32 0x105443b821116b6)) (q (w 0x4cc2a68251073e 0x163419f84f90196 0x6e41414133818e 0x9460aa8153009a) (w 0xfd420ac5c70865 0x2b1c3c283fd00f6 0x944089812d0256 0xb7c2dd8b5b102e)))))) (q (q (q (q (q (w 0x2484493839f047a 0x4cc437892b114a 0x31c38c833f0b1a 0x7427c80f30196) (w 0x94611e8ace8267 0x355c49a805b0806 0x49c187813102ea 0x17941f043f59162)) (q (w 0x152c2a384db0e96 0xa5c2ba8aed0e46 0x38c0eb85130d12 0x30409383f51002) (w 0x22c449f80c90c9a 0x21ec16f85bf092a 0x8f449a43e1818e 0x18220b6c8b102da))) (q (q (w 0x8ec714839b0ec6 0x258c3b783bb1b3a 0x1d143a587110dba 0xa5c2ba854b0ea2) (w 0x38c06981d70a26 0xb7c1f0816d1002 0x194c4a284950b7e 0x21ec480893f1162)) (q (w 0x34e18780c70192 0x23da071c84f113d 0x5b61cf88fd1a56 0x153419f80e30e62) (w 0x24e443840e3818e 0x194c071886910ee 0xeea069c0d30a9a 0x8f450140e382ee)))) (q (q (q (w 0xcfc5ef82191242 0x249c16f85bf073e 0x8f45424177818e 0x292c490823b8806) (w 0x5dc3fb80e30e0e 0x194c49385bf05be 0x21bc49588a5073e 0x31c38c80d311ea)) (q (w 0x76079801d0266 0x77c24d89df1e11 0x4ce57987ca81a7 0x5de3df80d90fc9) (w 0x15640928daf173d 0xf866e68b94852f 0xfd611e84031441 0xeea263ca910661))) (q (q (w 0x1b6438382570272 0x1bfc4b582df0b76 0x8f470883310ffa 0x19bc6dd85c70ff2) (w 0x8f45fd4139873e 0x4e409987f90a13 0x31c1cf80d90242 0x1c2c54183228267)) (q (w 0x16ec2fc80e3163e 0x8f470887d905be 0x1f2c4ea8dbb0fa6 0x4e61cf866f0196) (w 0x1c1c525823b0fa5 0x1f6416f85bf01c6 0x1edc09c84130d36 0x3aac0bb839f0266))))) (q (q (q (q (w 0x3cc26283e11b9a 0x4ce38c80c7003a 0x7b409ccec102a5 0x2eb449c85591016) (w 0x192c45388b11842 0x54a0bbc66f09ee 0x1b4c0f689631aee 0xb7c4e182531046)) (q (w 0x2f3449a8945047a 0x8ee2db84f710f6 0xb7c11e88e701c5 0x21a43f888fd11ee) (w 0x305468c43e1873e 0x80c6d188191802 0x5540a9804d03da 0x38a2c2c113024a))) (q (q (w 0x1fe449882df19c2 0xe7c06585850a12 0x201c0898ea481c7 0x38c4388b5b1b3e) (w 0x5dc11d839f07c2 0x16dc5b983210432 0x192c791869b0d3e 0x1314099833f09ee)) (q (w 0x7433780f30196 0x1fa200ec719018e 0x225a071c87d01ca 0xe7c69541339e36) (w 0x8ee3008cb482ef 0xf8611e85a714e1 0x3b722c2c5451271 0x3b822c6c96b0d6a)))) (q (q (q (w 0x237c06f889701be 0x3cc74080c70762 0x20240f382488b4f 0x3a1c2798c8316b6) (w 0x19bc07980df1b06 0x266c32c42498b4e 0x19bc74385330c9a 0x18262dc888c8c03)) (q (w 0x22c12488850c02 0x169c00e80df111e 0x2d6c73d424981e6 0x3a1c27981910fba) (w 0x16e43e941918cde 0x6443e589811d0a 0x9243ea8eed1b06 0x742d3866f0a66))) (q (q (w 0xb020c8c0f31d0e 0x24ac45881331b62 0x104c063813101e6 0x2912099c01d0322) (w 0x39a124cb5b0422 0x2e0c45681f51d26 0x4cc12488a501c6 0x19b420980c701ca)) (q (w 0x44c5b681b9190e 0x741a3808502aa 0x64427c80f30196 0xe7c5d284de81c7) (w 0x224c43e80e58a9a 0x38c445888d112e 0x21433681550226 0x3cc0658c8709f2)))))))) (q (q (q (q (q (q (q (w 0x31c00e8191068e 0x1a6c3048892818f 0x18dc447808b110a 0x3afc00e84c5018e) (w 0x31e00e8191068e 0x31c07980cb1c1d 0x2a6c18f401d803a 0x2fe09680be818f)) (q (w 0x38e53c823b0dc9 0x38a073c1171355 0x38e2ff835706be 0x3ce29185351ce9) (w 0x28aa099cea90ae5 0x254409e419181ea 0x92601584d88477 0x3712160c06315a5))) (q (q (w 0xf6455045a78a72 0xedc2ff83ba8c03 0x14bc56d45ff94f2 0xfdc2d046098a42) (w 0xaf414446538be2 0x1b366ec8d508d3f 0x1fca389c2db14f1 0xa2238cc52b0a66)) (q (w 0x352444247318542 0xd641b286e48e97 0xedc38983bc86cb 0x1c4c1398e7c8e27) (w 0x48439a42738bfe 0x19dc32e45ff8a9a 0xb2c74581b48e27 0x369a0dac47908ee)))) (q (q (q (w 0x20f6358875592c6 0x21063dd88491ca5 0x1134007801307b5 0x1372226c3f907ee) (w 0x10144ac43d987b2 0xe1c3ca44dd80a6 0x237e2958d148f2b 0x1372472c3550cb9)) (q (w 0x14e457844dd823e 0x24f60908da691cf 0x22b2055c21b0155 0xc4412c49659b32) (w 0x1ae436c870f0623 0x262e16f81410d6e 0x328a4cdc1d91731 0x26ce1de83b70732))) (q (q (w 0x262a055c0c90155 0x2cc24c5c0630b7e 0x1b7418849c38242 0x136c2b943118e22) (w 0xc4438f875115c6 0x12540ee82df1316 0x50226dc5bf00c6 0x1aa4074498b99b6)) (q (w 0x3a32074c0c90d0a 0xdbc01d46a983c6 0x2b2a01dce0d0ae6 0x1d9a00fc5bf003e) (w 0x1e623b3c49505be 0x2da4eac2df05c6 0x27405a49df8136 0xea40928992813b))))) (q (q (q (q (w 0x27f61b0894a9327 0x65a501c12718d5 0x1b9c30341978682 0x9644e083128683) (w 0xf4c1618b508c0f 0xcfc43f49c187a2 0x35643254a15868a 0x148c2684a25867e)) (q (w 0x29160788764945f 0x4f2523c23d153d 0x48411e8a4f9c7a 0x88600d822094af) (w 0x26aa53ac0d70fd1 0x29de09081d101ae 0x9ba523c125148d 0x4942714a7f8106))) (q (q (w 0x359c72d87009507 0x74452b4a85824a 0x4844a94a5781ae 0x219e4b58866950f) (w 0x1ee2061c0c30349 0x2a120d2c1250242 0x2e9c0a14a858752 0x33ec265859a9543)) (q (w 0x2b0674f8aa78bd2 0x2b2e27883471d3d 0x378a567cb450841 0x26ea569c34309e2) (w 0xbfc3da4ad789da 0x13c45124af384de 0x2b062e78ac0944b 0x257a58dc0631c09)))) (q (q (q (w 0x7345cc495f8206 0x23362ac88cc963f 0x2b3a596c40f0909 0x13bc6314b2f8242) (w 0x2d1611e8a209663 0x27622480670139 0x2d8e273849d0b0d 0x161a062c0c50219)) (q (w 0x38125b9c4e70952 0xf525c1cd710d62 0x13c45b043d589e2 0x2e566168a2e96c3) (w 0x19725d2c44d172d 0x6e45ec4ba78a56 0xe7454b8f009773 0x23f42dd88f6952f))) (q (q (w 0x16e44384bd984ea 0x2f965ec887710d2 0xfd25f3c5591a39 0xbbc5a84bfb8b7a) (w 0x1fe40e887d297fb 0x305e1b28e349817 0x123c28bc5170ae9 0xb3e16783ba9843)) (q (w 0x134a60bcc170736 0x3f429c8c2d89de 0xb3e1d082ce989b 0x318e2b783951559) (w 0x25f2178c2f10511 0x48444f497d83a2 0xfc427784d098d7 0x31c666a882a98df)))))) (q (q (q (q (q (w 0xef41db82db1cad 0x322624885169907 0x78c0478c030e49 0x1476711851c811f) (w 0xf661ec8e4f1755 0x2cfa5d5c057188d 0x26342364c0380ae 0x311e07e84d888db)) (q (w 0x39d238ac6850e29 0x31b2651c4ad0942 0x250265cc4ad0942 0x1cc3934cc78a9a) (w 0x15bc2868c449993 0x17e46b94ce98ae6 0x29160808a4499df 0x320c1b2839b1499))) (q (q (w 0x172c21b43658dd2 0x29361f884ef010a 0x1a4a67ac1211af1 0x145a67ec0db019e) (w 0x128478544938926 0x340e041818a8a2f 0x1a3a04ac1090129 0xaec52c4b3f967e)) (q (w 0x347633a8bea9a23 0x138a69bc2111269 0x16a64b18a9f0b52 0x11d42088b31001d) (w 0x2145268a2f0866 0x166a526c3f109de 0x100c5724b31889a 0x311e2778c4695cb)))) (q (q (q (w 0xa1a2d6c5f90b59 0x10c21742878bf2 0x3c47634d3d886e 0x127c25580089aaf) (w 0x23ee0fe88fa9ab3 0x1e626b3c39f1ae1 0x136c1f74b1f963e 0x144205895889b7)) (q (w 0x19542694051823e 0x13c419f831f1aef 0x77c3c84d798206 0xe7c4304d7b83ae) (w 0x1cc7744d8390f6 0x34c4522815902a6 0xfc68d4a4583d2 0x11342684d1b82b2))) (q (q (w 0xb7c2dd8bb49b0f 0x24a433c8942976b 0x367631a88789b33 0x24ca6d1c5bf1c51) (w 0x36c6383896b1caa 0x24a4487883711fd 0x36de0ef8572906f 0x2b9c17dc37105f5)) (q (w 0x2f826e2cc3b15aa 0x27b42604be18586 0x35244f6c43f088a 0x34542604dcd8a42) (w 0x148421f84451ba7 0x37be765861a9bb3 0x17e4171839f0776 0x246c3d489151146))))) (q (q (q (q (w 0x121c25a891f1176 0x37646ffc6590bbe 0x27b44ce4dd98a42 0x193421f84450982) (w 0x17e46f783b8933b 0x2434488839f05c6 0x228445c87a7120e 0x744ce84b51b9a)) (q (w 0x19641aa85df1bb2 0x161c24381b90cba 0x14842c581f103e6 0x37641e1864a8773) (w 0x19740dc84bb0c42 0x3542310c5210cb2 0x17e430a87750e22 0x22ec48a891f0b72))) (q (q (w 0x1884260891b040e 0x197432c83550bbe 0x111440a87cf11e6 0x161c243858b087e) (w 0x188600e83b90a42 0x37fc32e83c31b75 0x18844cec4b70372 0x7429085870b16)) (q (w 0x161c4ce858a8c43 0x80c6e98521003a 0x162c21f84450c42 0x602310c5210b0e) (w 0x14843bc8505069e 0x4942018c788303 0x241c0ad83a90ab2 0x23c428289111142)))) (q (q (q (w 0x19740c088131206 0xee4290858b0372 0x26e41c841818c42 0x171c6dd83c30412) (w 0x14846fc865d096e 0x162c282834f0306 0x19742c381810772 0x359c38341818a42)) (q (w 0x22c20c1c39f076e 0x82646488231292 0x221c1dcc01d1111 0x1e9c02f88f0896f) (w 0x1fc40dd88108a0b 0x210c00e883e8c43 0x329400e8ada9293 0x26e60448158933b))) (q (q (w 0x1f224f6c8490981 0x18c6504c798c6e 0x50400b813c9943 0xb541b385d4802f) (w 0xe7c62d45d583ba 0x314c00b86929acf 0x1c1c385896b0d6a 0x2c3c6e08b2a9b9b)) (q (w 0x39040008033006a 0x1d1406180170282 0x153c4338a970d62 0x20444240018242) (w 0x4ac3cb40338f36 0x30e040807b0f26 0x20443d2812b1991 0x5640a9803f0186))))))) (q (q (q (w 0x1e5e1c283ac8187 0x9ee13d82810615 0x162c281852d06a1 0xc2e1188b388503) (w 0x22821a8c50b0871 0x179a281c8a3003a 0x243a2f3c6e70ec2 0x31ec1db47618d36)) (q (w 0x33261b08dea961f 0x37aa6e0c6351c31 0x100c5a74dd386c6 0x376616f8838969f) (w 0x1eaa4a6c5551299 0x1cba6f5c61d0932 0x290a6f7c0d70abe 0x17043e34a438b9e))) (q (q (w 0x25262c989488f8f 0x43a40dc5cd1035 0xc04782410f86fe 0x37fe0dc8d169bf3) (w 0xa1410a827904b5 0x3bcc03f830c84b7 0x854006827904d2 0x216213fc27f042e)) (q (w 0x172413f430d8c6a 0x1c008877684ff 0x744224e11801a 0x3419f832104b6) (w 0xc3212dc843042a 0x8542e0859d0bd2 0x1c006825b0f92 0x25b8022)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,170157302114651187086601204246794580754457),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,959366236432547868),(11,1261025489527685125),(14,16979255381),(15,34155733401252737667211269),(19,8117540287059636330629),(20,66800826099900788803485832),(22,8560244123285746786468),(25,6641516992599805034512),(28,1612345848115683335),(29,65803925514002631188525785215066701853),(31,7969822190145161560199),(35,7969822193993922060423),(40,31133308234798268361678855),(59,8560262140434175893637),(69,6235476935654773530676),(70,123708548489385),(71,4219238902654275056262650025615400),(74,64382421152935907599573149),(76,9961593115210722435078),(78,36391186522030295863961056291794813060),(83,67103020661321796974485639),(85,421967749017621098016838501415330152333316),(95,6641544022998964535348),(97,534845713462633787397194891280),(98,6641530511650326749316),(99,9334881263145949872276),(100,67),(105,4169401060404111065105),(113,8194407950801318875095517702299680),(114,314470925933356879279703908374),(115,3468379716618840866835),(116,25388475337673277540712452),(121,9335047913926496157736),(124,65289410679057909577621637),(130,10330505479785952739345),(133,7859209291242790887558),(135,524944914301482137382556942468),(136,35893456234921920675547322936431018116),(153,279807698175895012607363776544),(156,534845713462660811748839292982),(166,1967626492090101596012872405868561),(176,7121168344774290382871),(178,111225344864159681416273961),(179,1013416029299327124),(181,117111478624420),(182,594271669833859636084295000105),(183,11843246591219194896409),(185,14093884482798926438455),(187,38387564200847577683779625),(188,115457101755155196991250463),(192,9445872500154973249752),(193,38386604799000266578067481),(194,67103500276667713489936531),(195,1153060607324856501),(196,72845344589573134576918664),(197,7416460411876467294344),(200,1139529467276009619),(201,14966907014),(203,58336906516566133330575495),(204,19647332181198187853430801),(207,67405731857672160349945996),(210,711652309847171095),(211,7969952817076491428005),(212,38386530966984125564821529),(213,9445602261634255159359),(218,284510456374389121731173684360022534103182),(260,11806780985172442972192),(262,77379554359465331444195487),(263,10330307299411780313096),(264,4685909891719199383574),(265,4685909891719199383577),(272,1315075283132653581),(273,1315079681447600132),(278,9335097444174803566724),(279,106115221594285),(281,810742502202318980),(285,1589788262325731348),(291,10847144907794660253702),(292,8117540287062857785477),(294,11678310534),(296,2292167330179876211819899431231496),(301,132504037384345),(302,11437553339481809412137),(305,576945347090409416261014593684),(313,1000352270494138392211066626080),(314,131948442361897),(317,1080966726785761424),(318,130869725246509817381969958),(319,8855301947675452399769),(320,5192853998655858991077697386668178),(321,2576123542324171682469133957726216),(323,124826276857169123924959305),(324,102266259734690),(330,9297875169613139968124),(331,572004985123160095),(334,65289410679069454651039877),(335,1153060604975915181),(345,170427993677839),(346,906265805156997957200971833399),(347,127556839186565),(348,128452426897000134244352014),(349,9445818463007429484711),(352,13023730101353877544980),(354,139104395624616),(359,11806488200064071442464),(360,314470018906806646047871598609),(364,17614096554156082120668585983660662801),(374,869296994543485073),(376,8892168410377017901201),(379,1085469776657326242),(380,61662338040781445480423556),(381,8892199942172083364002),(387,2535563670948496279326200072478766),(388,702645111263600673),(389,127557644492933),(392,8782540869556344792471200375939080),(404,19647332212727234408218646),(409,1135039063399170237),(416,277332120402588641210264829996),(424,1010196854899879905402200621122),(434,435580207154399965940830382033066233430045),(437,11363433064927097757716),(439,12987079838376621506589),(441,77378373727300121617735825),(445,77380587593318885206802589),(449,869298643609600157),(452,851279847053607069),(453,38387564200843729393082399),(470,869299742987010207),(471,38387564200849228427763744),(476,139100301205556),(487,77380144655278989489987729),(490,1153049062251438233),(491,11437454260290409914390),(492,123625283051928447866822660),(493,887298196832829572),(494,896305396087570564),(496,38387232159441056772317225),(498,1153049063056547993),(499,3590343064965224055401564355346457),(500,1459212463857246212),(503,279803768023161519357078741012),(505,8117540287063193264261),(506,31435871731112846156963865),(509,954875284611965060),(519,13423403142),(520,13826056326),(522,972888033719779464),(523,77380587377125211902304409),(526,140754468872253),(529,99135754491495030840434713),(532,1860034478551121945),(533,7379269648765816537155),(540,15053020595190753755202),(542,923326993851793540),(544,15200626076827186176032),(545,932334193106534532),(547,38387453493357689371549721),(548,986377388634980484),(549,314470925933212750347061501988),(550,119861063303365),(553,140750978818201),(555,1044958818876768320),(556,990910679573209293),(561,16912130102),(563,633883637721715633571864240285),(564,76472859994754359093379231),(565,108202919607636518030991401),(566,15238595941778422620192),(567,38387564205347329960124464),(569,132506252026009),(574,6198822165229935296552),(581,68010121075103512023670824),(582,9445746396615687774361),(585,12986944719388724666385),(603,139102449467444),(607,15089914069593136472110),(611,1724912745834659862),(612,1153045213155434677),(619,1067474072261402772),(621,2292152471877090238220027570757657),(622,3468379739159299039239),(624,34156213151710491227504662),(638,1396163717401862163),(640,314467903397401868480129982505),(641,16980279350),(642,7822320286348798533641),(644,31133049917342388060495894),(651,62569327548896197049720968),(653,5829855744260405911576),(654,2515281262251981731506388558430236),(669,140754468577437),(671,89464347790445215167488017),(683,4685981958108659130390),(687,1265568125979009046),(688,15034212510),(689,1139543209761308724),(694,1008876141962518559),(702,3210012722241076404244),(704,1661864000788758560),(706,8227819876156455968841),(710,1042470337879146586326182313991),(713,139103322153144),(723,1153060607123529885),(724,124825465155388385798840342),(726,108203546837467972772749385),(730,1720444884026400823),(744,626470505961041921709750821033),(746,2535558721303479567159450793091080),(749,4685968447312595968073),(750,38387195238940657437827097),(752,309519165997544756919495245870),(755,37480722275684918933962796),(758,77380587593332631719747760),(762,1135039063399170220),(765,279808000370424893023302664236),(766,13208377720715449131055),(767,15237582615368918556697),(768,1540300898059345987),(771,257509664014224383754369138696),(772,9335065932723455115348),(774,1085498915863208110),(776,28412966809682178847457300),(780,38387453493361538668937248),(784,7379409283991684259865),(790,1387199398966370324),(799,70124818818631641123307656),(800,4685981958109129007145),(809,139102516781220),(816,3837386676580274069545),(817,1720444883556900943),(821,38387564205356127059689510),(833,1720480069539733607),(834,1751936540138848260),(835,111225344855152482161532969),(836,1787965337157812228),(837,29319919527889374464344072),(838,1751958533056086060),(839,1823994134176776196),(840,3318039),(841,1842008532686258180),(842,1157563654847406216),(843,188574767759422),(844,31435871762645741338148902),(845,139104395886792),(846,11843318661460032880688),(847,860289795288826018),(848,178283314408939000453610389508),(849,3252489),(850,3318031),(851,3547409),(852,626464157218677831915835392145),(853,3252501),(854,725166955476254736),(855,9297848145814540156980),(858,3449113),(860,3514649),(861,3547417),(862,3318043),(863,3416349),(864,3547421),(865,1139534415078301844),(866,7969898772232433770665),(868,77379554463061318557016224),(869,3252517),(870,4685864843627962032153),(871,3252519),(872,89464680079540369936924708),(875,3449129),(876,3481897),(878,3547433),(879,14499618272979467206722),(880,1783483730447679532),(881,436899747228540953),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(885,277330607695589446404865884176),(888,2531609),(891,3547445),(892,2548009),(894,1445725303736819750),(897,3547447),(898,13208337187766832390185),(904,3547457),(905,1139534415548391612),(906,1463706163987136516),(908,1139534415614607388),(909,3481929),(910,2941257),(912,80273342496875),(913,119687567288493311217205314),(914,756685010740740136),(915,900800198816596040),(916,954843394345042004),(917,864771401797632064),(918,106115490029716),(919,10330469431197724491796),(920,851282595832701090),(921,77380587521269540660175005),(922,227055460081686),(923,12618036865012607426579),(924,3449175),(926,3468379737511575207961),(928,732948758678933967724783665156),(929,1134987379439861884),(932,257520848090887012944982867976),(933,8302025742197388279860),(934,29319845686888028388589600),(935,80273342496894),(937,12987016787982039588881),(938,1860056471602651158),(939,3449191),(940,3481959),(941,128452537793668148296753200),(943,37480722203628425615786028),(944,1085484071851622484),(946,1080944183911415920),(947,279803768797938281253037219872),(951,3481969),(952,80273342496854),(953,38387564200849227957657625),(955,80273342496822),(956,1139534415280119956),(957,80273342496870),(958,684627416702812184),(959,3121473),(960,851279296895164548),(961,4685981960310971154480),(962,1008886589873487968),(970,9445872508950462079133),(971,9334921801041160978591),(976,117111478493332),(977,11806353092076257116189),(983,314470925933248780793347907609),(989,9445746396616225054880),(995,1085475274416783492),(996,810728206269186100),(1003,314467903397302783790098489373),(1008,594257162724064806676216750104),(1014,72846340934460285912645768),(1015,1134992872366907445),(1021,4685981954812271992886),(1025,20605184100368234344513846969725632540),(1031,117111478493331),(1037,1153054009248383129),(1038,623989487689483388551498858649),(1042,8560262138234817019975),(1044,65289115463598735545761925),(1046,9445818463007429492910),(1048,10921089541962360733732),(1051,76171218578922891496816712),(1052,38387564200831634563891248),(1054,1265581320789745686),(1056,42539859952037641271456353780348747828),(1058,815235655193903188),(1060,118761551700173),(1062,210560168017942),(1063,8855446031521943199798),(1064,34154847921514998585786385),(1065,8301958157414907936913),(1067,15053034108739421585474),(1069,99517144965267),(1075,1860034479222349855),(1082,4685896380920317272089),(1089,1139529467276009625),(1096,4685981958111276752966),(1101,972894630990520453),(1102,210560637919254),(1109,2150098843603716468584700197396484),(1113,959367887847719065),(1114,101167217844372),(1121,103367843486942513972305945),(1125,1441249191900201020),(1126,572004986129932319),(1128,7859069664260307075112),(1130,900818887359651892),(1131,117110136406169),(1132,1080962875139153972),(1134,4362592287),(1135,139104395993301),(1136,810733703222796349),(1137,12987503176741796053024),(1138,140754468700221),(1139,9335052420825128099997),(1140,1044954424857100437),(1141,106389641527147772022104089),(1143,7047444454062500708488),(1149,68010268698602296885616785),(1157,8276094665860639745236720700375072),(1164,15089828501747556081668),(1169,6789212528637135880244),(1170,14130701413602044862537),(1175,11806479219254303899693),(1180,4685981958111276752969),(1182,12618144956902162227225),(1184,1860056472676524126),(1188,139103321915555),(1189,2398346975798534316054),(1190,12618144960200965808201),(1191,9297920205609078169724),(1192,2892057),(1193,10330613552982870114321),(1194,6936804533563372576901),(1195,4685896380919645986838),(1196,28412966809682178847457288),(1197,3579060201952221798408),(1198,65289410566464070132859025),(1199,959372836119945369),(1200,106115020071065),(1201,3383639),(1202,131949919068214),(1203,255044061059611549399232200712),(1204,31133308234815862091358230),(1205,3383607),(1206,18740379517029239962648584),(1207,154485544902678),(1208,2287643980713353723924),(1209,954848886466486293),(1210,1720444883153903647),(1211,3416445),(1212,1396185707164590121),(1213,421971238626495623837783361260723659489286),(1214,84628386433217747979804692),(1215,1720444884228038718),(1216,140754468872412),(1217,1265559328744988697),(1218,154487692648470),(1219,84628017489329076144701465),(1220,8302039248048467902494),(1221,29319919473846178935914504),(1222,3383679),(1223,689133764974657566),(1224,3800421130838347161622),(1225,572008835561480223),(1226,54405240942857517915340825),(1227,972894630990479493),(1228,101709120864280),(1229,10330505479785952755729),(1230,1139530566720929996),(1231,1067469668241768532),(1232,141304223498304),(1233,141295566454848),(1234,68010047175512486482985096),(1235,65289115531152180200521864),(1236,977380080823631924),(1237,3468379716618840883220),(1238,119307279958088),(1239,119302649348120),(1240,1945624865596563550),(1241,1000352270494106844473351020576),(1242,65289115463598185789964424),(1243,990910679572979865),(1244,35893212823726174147578571369611313284),(1245,1153040265353035945),(1246,77378373727307818400473245),(1247,1153051259596423292),(1248,633901771793477297595206615200),(1249,86867257270295),(1250,141295700901952),(1251,9445777919610364362792),(1252,869283249036984350),(1253,8006643616846426308648),(1254,29319919505397767626555414),(1255,4685968444013859799072),(1256,38387564200849228897583136),(1257,14130714927699797540944),(1258,756683909819277361),(1259,8560262144832222838920),(1260,129755862565033),(1261,3579091739247999762464),(1262,3514721),(1263,62870046294216368882516103),(1264,1445708813008764960),(1265,1013428677710029001),(1266,101715093651496),(1267,1720444882952658999),(1268,1153040265353011369),(1269,12987070831177568067609),(1270,72543519129699226429751440),(1271,2629943),(1272,176475777458214),(1273,4685765758937796493344),(1274,1153054010053828792),(1275,833251703238492188),(1276,689132662241525788),(1277,4685909891718998056985),(1278,2398324456700885835798),(1279,77380144655277889508679840),(1280,314470926191642825358326612016),(1281,1396163716931985415),(1282,77380144799410671112683673),(1283,6198795141428650868776),(1284,7379386762146062336052),(1285,66498041337256560517398676),(1286,29319919473864323226796049),(1287,689132662241542196),(1288,1153060609002799292),(1289,689132665060360244),(1290,101715093749812),(1291,255041944922837301300241268744),(1292,8855126288044705611828),(1293,11437373169105750794247),(1294,262470492037476332793191841836),(1295,959370087072440467),(1296,31435871731111196889497625),(1297,1153060607593291957),(1298,140751784026265),(1299,314466089898014505589134327839),(1300,65287861030954679275782280),(1301,1139529467276009620),(1302,6198831172421740118044),(1303,1139531116745236676),(1304,8560262140434176327816),(1305,3416373),(1306,1153049061446033561),(1307,119307279974472),(1308,11806353092076257017881),(1309,1153060607123431581),(1310,1139527816062607517),(1311,4685864843627156733983),(1312,6641553030194527731764),(1313,8892199939422498881672),(1314,594276508710383447080162173040),(1315,15237474523478155927583),(1316,1139534413736353945),(1317,3383655),(1318,9335097453522061697177),(1319,2029313002487754702868),(1320,77378373745326614956466321),(1321,1445725306958438462),(1322,194070111248406),(1323,255044967753895187331483410457),(1324,72845197092194933510815880),(1325,77380587377133459179020441),(1326,26296534932603932728623129),(1327,118761551634580),(1328,990910679572783257),(1329,106389051217826614903808017),(1330,65289410679057909309161617),(1331,139103321989277),(1332,127557376254148),(1333,954864831465685016),(1334,101708449873944),(1335,138548666081304),(1336,1396185707835744294),(1337,4685765761687045324832),(1338,702591232240721941),(1339,29319919505384022590332953),(1340,14905541226988472623148),(1341,77379554481080115515662496),(1342,127557644656804),(1343,70125113957525223174881425),(1344,14295834772),(1345,12617996332615760011295),(1346,38386604753960420403027993),(1347,84628386433217748785111057),(1348,65289263105105319632732293),(1349,3449161),(1350,257520848017045989606123896840),(1351,257520848090832965900962103304),(1352,3137847),(1353,633893309312758013987875209375),(1354,900803498021822473),(1355,3210026233039891406868),(1356,1135039063063625924),(1357,1139514621721690274),(1358,10957874947021486030896),(1359,227052842434582),(1360,18135842811238431282331656),(1361,138550545391668),(1362,139103791849673),(1363,1139543212446916821),(1364,869298644079460514),(1365,1860056471401144375),(1366,194072325898302),(1367,1724931989905834064),(1368,3514711),(1369,2810167),(1370,846777897163399315),(1371,572008834085085222),(1372,116558434115608),(1373,572010482681298975),(1374,188570405363750),(1375,1589806406750928928),(1376,1139543211171578025),(1377,12987016787981905764384),(1378,1544788004811014176),(1379,3210048754887929675798),(1380,54406347864611475866157078),(1381,1139543211171455129),(1382,257515709381291302889053274120),(1383,257515709381291294091886379016),(1384,38388006751547118584070173),(1385,1153038615548600473),(1386,633898145016036472503902929055),(1387,1153038616085594281),(1388,38387564205356124442247190),(1389,981901280825409620),(1390,15975348768584749072392),(1391,240188175867022762855245283336),(1392,9445872500151751557277),(1393,99136086609449551411879961),(1394,812120101642940573180854870041),(1395,633893309312739995191319216287),(1396,648587622084124745),(1397,3023201),(1398,279807093712985204193264795680),(1399,141295700902000),(1400,999920078253449373),(1401,574462515688375872141606764560),(1402,119309629563028),(1403,2695449),(1404,1481701871268823048),(1405,1139543211977023664),(1406,900799097895395409),(1407,6973441252752705765408),(1408,170434436194342),(1409,116561655799977),(1410,756683907134595081),(1411,29319845686869884097691656),(1412,981897982156275784),(1413,93695551328666361425813529),(1414,864776896871931929),(1415,4685896368825488080928),(1416,138550545711189),(1417,11437553313091718209561),(1418,391851654179504150),(1419,1445712111543705673),(1420,106115287662644),(1421,84628017435291377369079833),(1422,106390158035979087915786269),(1423,693297202197227846362175053846),(1424,648565628093014025),(1425,5829743137776980123686),(1426,10330424401798990340103),(1427,14765695177),(1428,2629913),(1429,11437373174605322436639),(1430,71939277558301698305409158),(1431,2109586024527819312467904303407112),(1432,1062977070039736526),(1433,10330505473189352775685),(1434,314466089639660982975106039816),(1435,15200680120022714261529),(1436,127557644353669),(1437,1445673074249875464),(1438,19647258394216945212899336),(1439,8215069155850157857294708054753286),(1440,138551350526005),(1441,141295700410421),(1442,31435871731111196889522201),(1443,990910679572709509),(1444,3468379737512246435871),(1445,120960776315081),(1446,92365487071272),(1447,279805582297442755326731616278),(1448,1139516821281816738),(1449,138552693194805),(1450,9297861642867715055701),(1451,4868332964281059952614886513688712),(1452,2941225),(1453,69824827285535),(1454,14228111413),(1455,14227783733),(1456,1153049062251241625),(1457,77379554490089514330611913),(1458,1396151622304055327),(1459,534845713462633787400818851856),(1460,2576145825245690521095919175458845),(1461,68009493773195773224362132),(1462,905316444572688532),(1463,11806208974137992675345),(1464,116560313163828),(1465,77379554490089514330595529),(1466,16912465973),(1467,141295700672565),(1468,15570935972),(1469,10957834394281592782856),(1470,139101174407316),(1471,13614165527149926465544),(1472,11806479192864883712025),(1473,26296534932601182338883592),(1474,1720444882482896927),(1475,1337586683192967176),(1476,279796513545776008663348224020),(1477,89464347903039054343880729),(1478,11806353092076256960529),(1479,140751985516728),(1480,103367843513964111937658905),(1481,633883637795502616463772221585),(1482,77380587557297238369304789),(1483,1139534415280120004),(1484,10330505461644010897425),(1485,9445872495204888936629),(1486,1720444884228038750),(1487,11437553330685045162015),(1488,1062977067489263784),(1489,16980517052),(1490,9335065931074456166606),(1491,1153060607929000124),(1492,828759099802173604),(1493,10330361346456203501573),(1494,15636955190),(1495,15838257189),(1496,972891882211819656),(1497,10330613552982870097937),(1498,34156213174254879589802025),(1499,99136086640987943144554504),(1500,9445746396616224022561),(1501,172884213875445638383925584918761343156265),(1502,76472860062306153809518644),(1503,1319612968828518444),(1504,7969822201690503454853),(1505,314470925970277389024216006687),(1506,68010305438936717872816274),(1507,77379554481080115515695264),(1508,77380587521266241387438240),(1509,76472860125378542650794137),(1510,15637397576),(1511,77378373727310567179542673),(1512,138554102481008),(1513,77380144799411771631329440),(1514,1049455268926750792),(1515,1049457474728665236),(1516,131954817966121),(1517,138549069316191),(1518,7969822190145161576581),(1519,9334881263145278742681),(1520,9445602261634188107936),(1521,9445872497404113436834),(1522,131954818482281),(1523,38386604821521011883319304),(1524,846777897163235461),(1525,140754468872380),(1526,1080980467325198420),(1527,1080973869248733255),(1528,77380587521267891392741535),(1529,633893310161393813069164175510),(1530,972894630655205529),(1531,959367887847760019),(1532,1080943083862237225),(1533,3800421132487614603289),(1534,9335137974922786513058),(1535,140753663361208),(1536,1080950779504418839),(1537,10330415394599735599109),(1538,77379554463060768935108761),(1539,9298023808193663434908),(1540,1445725306757038142),(1541,702645111599407137),(1542,314470925933248783541657018376),(1543,10604437637),(1544,8818588621107931717828),(1545,111225861386506744800010288),(1546,1080943079768596521),(1547,1000352269719158940293994381341),(1548,13208337187765825708079),(1549,9298239956233342033961),(1550,1080943082251624489),(1551,9298172442926567202940),(1552,12986944719391476154397),(1553,70125667463443971799810184),(1554,972894627433619589),(1555,7969952807728964640901),(1556,77380144848956864553672879),(1557,8855301925678172479529),(1558,990909029500002452),(1559,132506252288184),(1560,1134992872366907446),(1561,1134992874849968189),(1562,9298059818841827450941),(1563,1153060609002840277),(1564,1134993975838171159),(1565,77380144655275690485457056),(1566,1139516820946329748),(1567,14647012062339038109700),(1568,7822131125818600448055),(1569,1720444883154198590),(1570,123314603042287727034376258),(1571,8117526769666905841817),(1572,18777455051249496808386898365258080264),(1573,11806425149670160670752),(1574,1139527817203261593),(1575,633895424932946841539089547424),(1576,4685909895569302077472),(1577,1396149973036507155),(1578,14093884489946423025695),(1579,8264843959344669401113),(1580,10921215660898096906281),(1581,2398355985748178763798),(1582,65289669037080275546341511),(1583,990910679572979869),(1584,1139529467276206237),(1585,7047228246642347704352),(1586,990910679572979845),(1587,14942159953224739758086),(1588,314467903397401870129397424169),(1589,900767759061950487),(1590,119860593524862),(1591,120960574890137),(1592,103366442377268),(1593,10330505466592283009046),(1594,869283249304879120),(1595,1396185707164459033),(1596,810728206269186133),(1597,176480139853886),(1598,120960776314901),(1599,210015244132399),(1600,1139543211976859805),(1601,1000352269977598010409483690016),(1602,869298644079050780),(1603,140750978621593),(1604,12987016787980898795549),(1605,210015244607582),(1606,57430876234641815261855886),(1607,108312969494662),(1608,99135754568056224505602065),(1609,10920940888539839766533),(1610,76170185763930494244798588),(1611,2150098845719558045365482201071620),(1612,257506036793989633953746812936),(1613,1396146123605008409),(1614,37781330218940160975044630),(1615,72845418376549429549342860),(1616,13023730101353877544982),(1617,8043721778971679006760),(1618,119860593524822),(1619,257520848090832965900827885576),(1620,257511175503540295367743766536),(1621,972894630990749843),(1622,1724914395572043808),(1623,140752589234329),(1624,19647332235236435579535368),(1625,1589840494832894014),(1626,38387453479834795660148768),(1627,227053312335894),(1628,981899631221940350),(1629,257515709381282286892631638024),(1630,89464348038150891455676424),(1631,210022760964190),(1632,1400689309610598431),(1633,4685909874125201203225),(1634,1396172513025007638),(1635,15237582624166085664855),(1636,4685909879623765975069),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1639,1337586683192983560),(1640,257506036793998641153001570312),(1641,12987070831177568362525),(1642,103366442524835),(1643,77378373745326615895974033),(1644,11806208975238779346969),(1645,1265564827913945120),(1646,29319919473846178935898120),(1647,633889380303826250389373829136),(1648,176475777458198),(1649,1396163716931960851),(1650,1860056469454905366),(1651,255035295425001063863829135382),(1652,8276094662233603991441753449431069),(1653,972894630655205523),(1654,76169742915970285777748092),(1655,14093884491596093415511),(1656,19647073926779507122102294),(1657,38387564200831634563792928),(1658,84628017354219986402648089),(1659,53198639737299335484866695),(1660,711616023815725079),(1661,16980517084),(1662,15089733919008555704326),(1663,1396172513696210991),(1664,421967749342159459622661945971799740268548),(1665,7416460411876467294353),(1666,8560118005450527875111),(1667,84628017435285879810891796),(1668,623982535000677781013844230268),(1669,6198795139233184546856),(1670,1085486270942552248),(1671,12986944728737324933137),(1672,42540184510209611642191548987187994760),(1673,77379554463060768935116959),(1674,139104395993308),(1675,1085491220154228896),(1676,314470925933311835585707646984),(1677,4381488278381025780342687930662952),(1678,139104395731132),(1679,3579091739247999451158),(1680,31133418946815949248471072),(1681,11474446833129337110590),(1682,65288783476248604302254213),(1683,1860043277261791305),(1684,7342560826347343609896),(1685,38387564200847577482453033),(1686,4381456087104005929588244874403880),(1687,65288783381672462371586183),(1688,7969822189595405721735),(1689,14093884491596093440062),(1690,115457101755155197662339103),(1691,3763572688033721802774),(1692,279807698175895011505704534033),(1693,1139529465934053557),(1694,8560262142083443753095),(1695,1855536379099578448),(1696,38387564200847579160322110),(1697,12986944724889504325663),(1698,1724939137402593318),(1699,1540282755446136857),(1700,123709823819977),(1701,314470925933311835585707712529),(1702,227054990180374),(1703,31435871731116695655464968),(1704,11806488200064943775769),(1705,188031454339094),(1706,4612122917624860639254),(1707,64381535583108583180501118),(1708,1085487370991116421),(1709,1540278906014588953),(1710,1396185707835744278),(1711,8560118008751278293128),(1712,139103322153108),(1713,981897982155882520),(1714,869283245211238424),(1715,4685765761687045275670),(1716,76472860030788104652841012),(1717,120960776315013),(1718,11437553330685716389913),(1719,38386973688830349721944086),(1720,1860034479021023257),(1721,1720444884026613847),(1722,139102986444981),(1723,9482765983353985802388),(1724,1157564206750802073),(1725,702640713217089569),(1726,10330568523584068886553),(1727,65287861030954679141466247),(1728,12986944728738600329247),(1729,92363339325480),(1730,117111142949011),(1731,990911779286196430),(1732,11806208975237504303121),(1733,12986944728737324982289),(1734,77380144799411771899814089),(1735,42540427871878387091561147708734701727),(1736,119311306506264),(1737,1540282755445891091),(1738,8302007727800557535380),(1739,3579082729297818148893),(1740,1157563651021733984),(1741,68010194893607205894095007),(1742,138549739823144),(1743,3800421132488084480022),(1744,1013430876733087897),(1745,111225344864155832655675433),(1746,99517144965268),(1747,1540300898059345942),(1748,8560262144832692625606),(1749,1396185707164459030),(1750,10603995231),(1751,170980367065110),(1752,11843944670601511624745),(1753,1044958823105175736),(1754,9335065917328211706009),(1755,12986944728737795022865),(1756,127558449897625),(1757,140752589496504),(1758,11363487112520941248532),(1759,65289115463598185789964436),(1760,1157541659983642677),(1761,959372835650085017),(1762,5192893613642961807120188782674079),(1763,1139514613868970012),(1764,77379554490089514531545245),(1765,139104396050596),(1766,8296300305348318085153005750108166),(1767,711654512695975969),(1768,138553498271829),(1769,4686035998006323879967),(1770,1400689310684733502),(1771,139102986444988),(1772,38387564200831634563891241),(1773,9335065917328211648672),(1774,1544804497015447583),(1775,1153060609002578101),(1776,1337629569448730662),(1777,140751985377449),(1778,140751985451177),(1779,1080973868241920017),(1780,31133418915280303409061913),(1781,7464481374806913532116191987441712),(1782,9334957824339279626393),(1783,255041944922882352690147565590),(1784,2398355985748178894870),(1785,117111143178393),(1786,13208440776058102145062),(1787,2109625642840833335628918249799688),(1788,8892375584756775329955),(1789,72846340893919642593140872),(1790,1720444884026662999),(1791,1085491220154228769),(1792,1337638912679927846),(1793,1153060608667295957),(1794,10330568530181138620424),(1795,1914090321752154150),(1796,1400679964231917606),(1797,170982581846078),(1798,1585320401457225760),(1799,12148088980),(1800,1335350),(1802,1139534415280120009),(1803,139103322153161),(1804,1157541660789178452),(1806,1080983215097413656),(1807,4685981958661636341798),(1808,8276094660117651752209828521984032),(1810,119302783664152),(1811,9298059812248247607377),(1812,111225344864159682557190192),(1813,14093884489946423287870),(1815,959370087072440477),(1816,1008926177124515936),(1819,65289410719601851297374341),(1821,864795044384989340),(1822,154485075001366),(1826,314470925933199235699418931236),(1827,1139532214914490532),(1829,959370087072440473),(1830,725163654659670032),(1831,1540282755446136851),(1832,7969822190145161552008),(1833,981897982156111924),(1834,1396172513494884393),(1835,14905446628856175190060),(1836,2292093038966997062968499383730193),(1839,1135026966690889852),(1840,255034388472318876668064350216),(1841,1013429776953188478),(1843,65288783476248604704972947),(1844,119860593524838),(1845,8855162322339282550812),(1846,101167217795220),(1847,7969822190145161560087),(1848,1153060609002537053),(1850,981897982156013608),(1854,14905446628856040955950),(1855,6198808639032118452264),(1857,5756032705080064180249),(1860,9445872497402972487837),(1863,55617081744409742328144007),(1864,7969898772232433639560),(1867,68009493773195773157253270),(1868,8892159402627806052488),(1870,8302039248048468779060),(1871,1139543211372904617),(1873,7121294490099581730973),(1875,1153045213155360937),(1879,1544804498760589406),(1881,14094123190073596559412),(1882,3579082729298489434143),(1884,139104395534500),(1888,716156463525953590),(1889,1085495068646375608),(1890,1085491219751436457),(1892,55617266207344130883035289),(1894,1157564208025936036),(1896,138551887568968),(1897,8560244123285746786473),(1898,9335065932723052249140),(1903,34155954870289456265691158),(1905,76171182117822646281805988),(1906,633901771793495316391427047583),(1909,8560262138234817020038),(1910,761166618121920597),(1911,716156463525953662),(1912,11879637126),(1913,8560118005452407636102),(1914,1589827299619561545),(1916,4685981958111478079561),(1917,12987016787981905428497),(1918,38387564232378275183968294),(1919,77380144799410672119685280),(1921,77379812753509346599960728),(1924,11806425167262682431505),(1926,837766848812695697),(1927,4169401061503622692881),(1929,56630687752199),(1931,1950128462002315286),(1932,9445746397715199426713),(1934,139099563647088),(1937,140750978744473),(1938,72542190576754770750021684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fe12d834704fd 0xe7c13f86410e49 0x1c006872b1c22 0x1d3c12d88550022) (w 0x1ef40088007001a 0x18cc41f425b9096 0x8542f485a084ff 0x8542e18a7c861b)) (q (w 0x1c00887708b43 0x3be442a4641801a 0x217442385c10e4e 0x19c44a483d51e46) (w 0x4431a8859068a 0x96c3de800d000e 0x18dc41f46418c82 0x14a45e346418c82))) (q (q (w 0x384e33d881a978f 0xe046384e1b868a 0x18cc42c4e239056 0x22cc41f8e231c5b) (w 0x854320882b066e 0x2162320c25b0f7a 0x8545bc427f84fe 0x16062c08e288f7b)) (q (w 0x2de62ce87bd0be9 0x1dc44258ef910b9 0x38ce00680070022 0x2de610a827916f1) (w 0xc8a71ac6411095 0x199271cc82b002a 0xcdc7114e3f874a 0x171c5bc4e419056)))) (q (q (q (w 0x20ec307864d1c87 0x743b84e499c66 0x171c53e8e5b907e 0x85400680070022) (w 0x38cc732c83b1cbb 0x388a719ce4910b2 0x3262711c30f0672 0x390a64cc1dd05be)) (q (w 0xd0c7534e499cba 0x14b426c4e738cfa 0x1c941fa87709cef 0x1ddc2dc86411bca) (w 0x211c33e84e90ef6 0x183c72487271c66 0x3926008800d000e 0x340038e2318f1))) (q (q (w 0x38b4724883f0022 0x1f8a711ce49107e 0xe741b4880503ce 0x1f8e0dc83bb077a) (w 0x31c419081090725 0x20ac142821504f2 0xd8c1b48e3884f3 0xa1610a800d06aa)) (q (w 0x11bc2aa85e11769 0x100c49c83990742 0x217442185f91072 0x1c9416f827f050a) (w 0x2de439385b70b92 0x20d430788591c86 0x443bd8e230e56 0x2e9a13fc00d000e))))) (q (q (q (q (w 0xa163378d61062e 0x217442185850b15 0x35845d3810d031a 0x1dec711825b0262) (w 0x19bc00680070022 0x2524142852b09d2 0x3994719884704fe 0x4413f8e5b04fe)) (q (w 0x162a13fc00d000e 0xcdc45942858a3e 0xd409f4215842a 0x11be31987288727) (w 0x227469945558e86 0x34406e868e8b0b 0x37638189b081a3 0x2a62402c89d0ccd))) (q (q (w 0x9fc21e83db0c1e 0x211e3198742906b 0x183c44ec5c71531 0x2de629684d09363) (w 0x10f4307864d1139 0x8b25dac27f07b6 0xf6c5da87430b8e 0x2c2413f824f061e)) (q (w 0x9fc21e84430892 0x2ed627684d0845b 0x110c2248b0907b6 0x130a638c27f087a) (w 0x172c21784330106 0x2c241ee83db0c1e 0x9fc21e84430892 0x3a42261c22d0e4a)))) (q (q (q (w 0x130c296810d010a 0x2c241ee83db09aa 0x31c41168725061e 0x9fc224843d0886) (w 0x110c2248b0909da 0x26c2116c27f087a 0x2674261cb0907b6 0x110c21e8449045a)) (q (w 0x1124261422d84fe 0x193413f843d0886 0x15bc2a6874e8987 0x1ddc4be86bb0ea2) (w 0x141c3be8e3103a2 0x2fd45cb80cb002a 0x267427684d5176a 0x32941ed84c30e86))) (q (q (w 0x10f422184491612 0x5611687c904fe 0x8b600a85b90ef5 0x1d3a261c5c91069) (w 0x130c2c98e311df2 0x22c394877b067a 0x54116830f0e42 0x112421e8443194a)) (q (w 0xfd43bb44c384fe 0x130c116877b0e4a 0x541ed8df30efa 0x112421e8443194a) (w 0x2674423422d84fe 0x10f4221822d0e52 0x31e4116c27f0892 0x172e31a87428987)))))) (q (q (q (q (q (w 0x9fc1ed84e9172e 0x130c394822d0f92 0x1d3c77c877a8987 0x110c2618e31194a) (w 0x5413f8449087a 0x1c86278881c8987 0x29a40ec4eb1ced 0x2a6241ac55d03da)) (q (w 0x3fc3b8484794d2 0x19c3b8499d81de 0x1e43b849b180e6 0x1ac4ef4a6980da) (w 0x2e5e2098bcc93bf 0xfc421b8c590b45 0x25dc36b86510bbe 0x16ec62587090e16))) (q (q (w 0x13cc33c894505be 0x42c52f4c5990f6 0x217462c864b0692 0x24d45e684f30762) (w 0x31b41b481cf081a 0x147c29488011cc6 0x1f7428384130a5a 0x19443bf8c4a8217)) (q (w 0x24d41fa88b08eff 0x77c5b743f5923e 0x12942588c6c96df 0x48439184de98b3) (w 0x1212391c0e90d12 0x35e451244858ac2 0x31c619f8e4a8ac3 0x1c5c7778dad1a4d)))) (q (q (q (w 0x12541e3841902a6 0x2514201892b0d02 0x1b4c4b58b2a98f3 0xb7c77782531046) (w 0x31e42c1845702a6 0x8f448f85bd128a 0x3bbc6d6896888af 0x2dec12a4b2b8226)) (q (w 0x24ac5958155009a 0x100c11e84570cf2 0x24042de891f1162 0x37cc52f83df0b2e) (w 0xcfc10c8231126a 0x289443d856109e2 0x8ac27884d318e2 0x115e44b89111426))) (q (q (w 0x192a2b0c22b112d 0x16f41fa4b2b97ae 0x13541f883f59202 0x18ec18d87dd10f6) (w 0x13b41fa4b7b926a 0x24d45bd8b2b07eb 0x21ec3ee83150636 0xc6e1fa887a862b)) (q (w 0x15d21facccf04b1 0x2dee2478b2b8a2a 0xc6e3ee831b1269 0x24024c5c0631315) (w 0xa944164c7194be 0x240214cc2770532 0x13541f8882d97f6 0xc6448f887b126a))))) (q (q (q (q (w 0x115c18d87dd1162 0x293a63cc911112e 0xc7c11e81210196 0x22c443d8935112e) (w 0xc5463c87dd123e 0x244444b84570ac2 0x200419c8e2e949f 0x293c0ee81d11192)) (q (w 0x115c2b083150fba 0x2f32527c911112e 0x247c458893517f6 0x31646cd4bcd90f6) (w 0x13640cd8163089a 0x208c3da852d0212 0x73c0e181d91002 0xce46d941638372))) (q (q (w 0x58e5e681631192 0xce433e8bcd0c95 0xda43868c4a8337 0xb7c12988010db2) (w 0x22c411e85bb0212 0x251c49a831f128a 0x8640d38593185e 0x66c464816310f6)) (q (w 0x22c20b1c7dd0636 0x69e49a819b97f6 0x2fec49a4bcd923e 0x2f344804c59923e) (w 0x293c4958163179b 0x1f742b0887b062a 0x58e488889708ae 0xc564588c5910f5)))) (q (q (q (w 0x13a45cb810b1b51 0x14ac4a3851f1cc6 0x1f7418a89011a92 0x208c0f98d128217) (w 0x22c449a823d1936 0xc4c33e86ef12d6 0x35c085836d1192 0x14ac6368801128e)) (q (w 0x3524294851f0a5a 0x86427483151202 0x247a085c7dd10f6 0x2004458893514ae) (w 0x21ec31a89470a72 0x42e085892b0fba 0x2f32124c02f0491 0x1f7443d810b1696))) (q (q (w 0x2f423d80b48217 0x17042f5859a862b 0x42e18d810a86db 0x8cc2ca82a10cb5) (w 0xf542cb84d50202 0xc3c5ba84f10ce2 0x115e31a8aee8637 0x1586080802f09a9)) (q (w 0x4a22cac635137d 0x3042d880390806 0xa842ca40398626 0x3061878233054a) (w 0x31c2094c2df0da1 0x8f418980390196 0x7840d0403990f6 0xd84400853901fa))))))) (q (q (q (q (q (q (w 0x395c41186910072 0x292c195832f16ca 0x1b543698a3312d6 0x1a0416f85bb04a6) (w 0x13c4098893f128a 0xe643d823d1192 0x159c01c860f08ad 0xa8415180c1126a)) (q (w 0xc3c10c82330516 0x2c5201cc8b10636 0xe20d0c23d0806 0x30201cc4f10ac2) (w 0x13c4337852b0492 0x42c5ba80391256 0x55c6ab81528073 0x164c5ba40c19dde))) (q (q (w 0x27f4400410b868e 0x13c448f8883024a 0x2d3a145c8231162 0xa2c4a342a18a9e) (w 0x2d0c5b0428b8c6a 0xa2e01c828b0b92 0xf7c201850715bd 0x6e448f849709a6)) (q (w 0x1ed448080f11b0a 0x1fc042874f0182 0x24d4026806d004a 0x3bba151c34709e2) (w 0xbe0aa84d5005e 0xedc2a3854b05b1 0x1c242b98493077a 0xc4c37a8a3313ba)))) (q (q (q (w 0x784464880106c2 0xb66476893f03d6 0x1c241de82e308ad 0x35ec1b083131466) (w 0x269c4648d310f6a 0x1d3c07e8eef1002 0xbc06580f10202 0xa8c1a384f10432)) (q (w 0x1ed2017c10b1256 0x30469881b905b2 0x3c408084950e9e 0x22c45eb89450196) (w 0x2d8448f89010b9e 0x24ac145802f15ae 0x86427883470216 0x157c09e402f8072))) (q (q (w 0x14e426b86588183 0x2004085c635128e 0x240406080cb01ae 0x22c4090893515ae) (w 0x37bc638428b923e 0x42e090810b1002 0x116c086852518d9 0x10cc21b800b081a)) (q (w 0x24041f884d11dd6 0x42c065802b0182 0x984321825f1192 0x22c4090828b0686) (w 0x1f74187891f126a 0x152c24489cc8217 0x91471e814084c3 0xe6c563424580a6))))) (q (q (q (q (w 0xdca145c1210486 0x232440087b50686 0x21740ee81d103b6 0x156c22c8c6c8547) (w 0x6e42c585910f76 0xb66151892b09d2 0x1ed41a182ff0419 0x20040e781cd1192)) (q (w 0xa8c49582d90a5a 0x26f47518466841b 0x1f74106810a8547 0xe40178b430217) (w 0xb660ee8b76841b 0x186a18dcb770215 0x1c8c2d584910bca 0x258c3b7832f1ab6))) (q (q (w 0xb6c383870d12d6 0x3c4c3478e571906 0x35c06d8aef126a 0x24fc1898635019e) (w 0x11663ee8a5d11da 0x286c3478c8308ad 0x4f40a08017019e 0x28cc4b586b90e12)) (q (w 0x48422c86ef0dea 0x247c3ee88ed127e 0x1f7408582d90432 0x22c4017820d0636) (w 0xc6e48881630072 0x32c1f880c11201 0x48429c84d309a2 0x325a22cc8b1123e)))) (q (q (q (w 0x30414580cf01b6 0x9160908403048a 0x91448084ed08b1 0x251c400891f126a) (w 0x22c418d836306c2 0x24fc085820d05b2 0xbc3ee803911da 0x3812085c91102c6)) (q (w 0x33c06d86b10d42 0x2a5c4338f0f0062 0x64445888dd0e9e 0xa8448084ed0492) (w 0x23b408d854f126a 0x1f740e18539049e 0x19bc495864d15de 0x239452e40cf923e))) (q (q (w 0x33c48f88b111ba 0x33e29c87dd0386 0x2324106c9c50b4d 0xbc01c864d019e) (w 0x8d457940cf9046 0x256c39e804d00be 0x192c274892b1b5a 0x240449a84031046)) (q (w 0x172448f834315ae 0x33e0678b74848b 0x9261a1867d1bc5 0x1c2441181bb0411) (w 0xec41b083131466 0x1f72104c0d70432 0x23244588b43048a 0x33c40087dd0412)))))) (q (q (q (q (q (w 0x58c01c802f0216 0x18c65e402f9222 0x33e2948efe8073 0x612085cc67182d) (w 0xac414416383c2 0x82622783e8830b 0x9161b481d30779 0x9a2145c67917fd)) (q (w 0x200216cc3350602 0x1494269431b81fa 0x113e07e881c87d3 0x24444958593128d) (w 0x8f455e84e488b3 0x100c092855910f2 0x22543578e0e88cf 0x11cc1c589428927))) (q (q (w 0x23fc49983a308ce 0x160c54444d78b26 0x22ba272cd6b09aa 0x135e2c9845909ae) (w 0x250c2fc82e31969 0xe7c26b8c2f1266 0x231c4108bdb0f66 0x6e410281ed0406)) (q (w 0x159c26284590b26 0x74c6d883b289af 0x1ffc1cf87ef05ba 0x95c5ac846a8767) (w 0x250c60d85f90abf 0x24cc201823d0516 0xecc4638db90b6e 0x19c43c88ff0f66)))) (q (q (q (w 0x3f43a1894f00de 0x2f7402680f10d5e 0x13dc26b815702a6 0x159c26284590b26) (w 0x119c79188fe89af 0x20846f285618752 0x247426b8933025a 0x116427b88c71346)) (q (w 0x3c43a184c50ace 0x135a2cac5930202 0x1c0c6ae891d0226 0x250c2fc86650f1a) (w 0x11641cf84731266 0x164c26285950ace 0x55c089894a8b2f 0x34c410180671042))) (q (q (w 0x165c43c83b30f66 0x1d0c3ff85950fde 0x3c408086af01fa 0x131422c859309ee) (w 0xa2c4a143b38ace 0xed22cbc5930b2b 0x110a2d8c2df1b62 0x2084226803f0256)) (q (w 0x135c1c5851f0b06 0x247426984d509ca 0xecc42c85c90c96 0x159c26284590b2e) (w 0x11362c984f71266 0x16c2272c52d09a5 0x13942cb88790fde 0x13dc1d9839f089a))))) (q (q (q (q (w 0x164c2b384c508b2 0x124c226c593115e 0x1c32249c4c50b26 0x16ec1cf83b51c0e) (w 0x22bc1aa823d0bf2 0x1abc22c831f1266 0x28946cc82df098a 0x21e42b3844d112a)) (q (w 0x20821dac5930926 0xf6c09585c90ac2 0x135c26a8933007e 0x24744578c270766) (w 0x231c4d18db9040a 0x164c22c8859076a 0xece27b8567098a 0x1b921dac1c71b11))) (q (q (w 0x11142a0444d9996 0x171c6d444598876 0x77401987c08927 0x184c65a44d783be) (w 0x116c72945618c32 0x134a2c1c4ff08ee 0x1314283851913f2 0x16c64f3887c8b2f)) (q (w 0x20e22f2c3f71b29 0x74c65445eb873e 0x17ac44b41d380c2 0x128c28f8e528c37) (w 0x33c74e8f190b16 0x2ef45f888408c87 0x7b4278866f0a56 0x7b427b86428d23)))) (q (q (q (w 0x12bc4c446438cf2 0xa2a350c58b0b22 0x3b5455146af89ee 0x1a8432188870946) (w 0x1a8627b81a303da 0x221c3508bbd1545 0x1a0c1e846438c86 0x2efc11146838f12)) (q (w 0x641498cff06b6 0x25dc12b82530ca2 0x1dd43b587030dba 0x16ec11e82df0d0e) (w 0x1b1c2fe868c8527 0x95c12980190446 0x1dd43b486dd1496 0x662dd823d05be))) (q (q (w 0x88e25884a51ca5 0x640b285f9112d 0x121c2dd888f06b6 0x121c14985e30c36) (w 0x6644682df111e 0x26241ce866b112d 0x123478c85310a8a 0x223411e85bb0032)) (q (w 0x2e7a00cc1f910fa 0x225c4448b851522 0x217c11e86431012 0xa4e446887d195e) (w 0x15142c585070031 0x17ac33581b911c2 0xb7c44b839f19e6 0x21f4657885f047a)))))))) (q (q (q (q (q (q (q (w 0x224c2db84f7111a 0x1d6434140198b82 0x23545dd846b059a 0x285444b888911b2) (w 0x220400c887f1482 0x21f44468567111e 0x171c2db8caf10be 0x12da00cc5c11126)) (q (w 0x123644a8a150766 0xd544fc8b69112d 0x1a445d38d611012 0x223444484b7003a) (w 0x6424682df112a 0x17044498caf10be 0x2eec13e878c8033 0x16ec16f897f0cd6))) (q (q (w 0x223c44082931126 0x2234657885f047a 0x21f444b839f1112 0x9f600c8db910fe) (w 0x16ec40485590cd5 0xb1425b88930d22 0x22241cf827d112a 0x646dc889710fe)) (q (w 0x223443e885f047a 0xfc444e4019995e 0x2212149c9e304fb 0x22c44382930b5a) (w 0x217c27b8889111e 0x1c0c3c3875704ba 0x19bc1cf897f0f1a 0x224c44b867d10fe)))) (q (q (q (w 0x2dc2246c0190cf2 0x12342dc88850526 0x225433c889309ee 0x223443e80190cde) (w 0xb2616482888033 0x2252246c98d12fd 0x153444443b98772 0xe7c44985bb0cd6)) (q (w 0x223411e80191116 0x217c44b8895058a 0xd240988a6d10fe 0x8f406e832e8bc7) (w 0x186e16288928bfb 0x35a4445854d0bfa 0x217c442888d112e 0x2c644448121112a))) (q (q (w 0x190e2f183450f82 0x22243218b5b1011 0x178e44b85e31632 0x26a4321c671171d) (w 0x22141dc85e3112a 0x217c0bb887c8d07 0x1534341887f111a 0x178c2c9888b112e)) (q (w 0x1a0e1dc8887112a 0x2222346c66d13e9 0x178c34688930d06 0xee44438885112a) (w 0x111c52687c08bc7 0x2252223c67110fe 0x22141dc88871c2e 0x1f042ee887e8d07))))) (q (q (q (q (w 0x3a7c565868d8686 0x22344d4887d112e 0x221c2f188951112 0x1a46341888b0772) (w 0x1a3612789e50d19 0x2364346844715ad 0x2234341888b0d22 0x178c2e9887d1112)) (q (w 0x225444283b9110e 0x17743e043b9912e 0x178e634888c888f 0x223477c8ac11125) (w 0x225425b88970772 0x1a0c1628f248d07 0x1a0e44a83b9112e 0x225444b8ef90c35))) (q (q (w 0x223230dc88d0772 0x1a0c30d887d0d1a 0x12343a2461b912e 0x17b2341c4950aea) (w 0x186c44444b38966 0x436001810c8bdb 0x394a30dc39f10f9 0x352a346c4a3095e)) (q (w 0xf0c3cd887f05c6 0x6042c3858b0446 0x2e9c44989390a8a 0x13a42958593186e) (w 0xee444b8889096e 0x643e088950cde 0xee644685ed1116 0x221425bcbfb10f9)))) (q (q (q (w 0x643e0885f0b8e 0x17b62e4888d1112 0xd0c32584e916e1 0x17b62f683b90cfa) (w 0x4842ac8daf1625 0x26241f6836c8d23 0x1a4440481f31a2e 0xdb643e80190f82)) (q (w 0xdb444988d909c1 0x2fec442823d0242 0x643e0885f10fa 0xdb62f68889111a) (w 0x18c431782a90591 0x1be458942a9869a 0x1ce446a8a828593 0x21f44ba87871112))) (q (q (w 0x3be444443ed8aa6 0x1d144c68eb289c3 0x1386270888c8bdb 0x16f4571871d0b65) (w 0x126c2f685708d23 0x8043f3879b0a32 0x1a861dc81b903ee 0x1bc00a80f116e1)) (q (w 0x22140ab8bdd02a6 0x1f9c07c80be8da3 0x15c40e481d51012 0x2fc40440f98936) (w 0x221c4fc81010382 0x2dc1f582f88dab 0x12402284310176 0x4042b88015090e)))))) (q (q (q (q (q (w 0x18cc44386d501fa 0x1e6c0198e5102b2 0x1a8436885ed01f2 0x386c44988890a9a) (w 0x561dc888509f2 0x146444389f91859 0x221400a85070a22 0x144437140158772)) (q (w 0x254c24d8cda808b 0x18cc1dc40b783b6 0xb061608ac281f3 0x14fa17ccb710771) (w 0x21346fe43eb85c2 0xc1425c862f0bee 0x1ac42e689530f36 0x8f42fe84291126))) (q (q (w 0x15341a1885f111a 0x1f0458c8121112e 0x17f4446453f868a 0x224a2f6c1210a9a) (w 0x153429f867b1592 0x1f0458c8121112e 0x2fec446453f868a 0x217c58c853f110a)) (q (w 0x14fe1a287c10686 0x2222350cd450cc9 0x17b43e0453f8a7e 0x224c44485db002a) (w 0x2ffa2f6c8970a7e 0x14fc2f686d18cf6 0x17b436888d88bdb 0x21f444688970a7e)))) (q (q (q (w 0x1ce41eb88c28bdb 0x1e343c381210e06 0x222400a8dfd0f82 0x223446c887d0b72) (w 0x56307853f112e 0x276454c84651769 0x22c442888707e2 0x223446c88890bb6)) (q (w 0x223c30780150b92 0x217c44b83b90c9a 0x173c32540158bda 0x217c00a88930cf6) (w 0x34fa00ac53f0bda 0x18bc4b18519090e 0x1f042fb88c30fce 0x13c42ed8403137a))) (q (q (w 0x264c44389a91012 0x2234444854d0116 0x225c415888f10fa 0xd0c33d80150772) (w 0x26a21ebc5cf0602 0x541dc84658c66 0x1d144f587e68a7f 0x20242a685a9137a)) (q (w 0x22243e0888d0242 0x221c278887d07da 0xf5c29f841301f2 0x225c41583430602) (w 0xf5e33d80150772 0x217c1f6c4b71119 0x222427887c107ae 0xf5e1dc8b71002a))))) (q (q (q (q (w 0x12de56a82ef0705 0x119229fc9bd03ca 0xf5e00a83b907ae 0xf5c44984e1112d) (w 0x5600a83b908ca 0x225c00a836d1115 0xbbc5a88bea802b 0x8ee11d857486db)) (q (w 0x14e02c80530d11 0x6c40b4815f0a81 0x2cc03387c9017e 0x116c2c180af00e6) (w 0x2ce2f482ba815f 0x22320b4c553144d 0x1e6c44282e31a96 0x1a34111849d1126))) (q (q (w 0x643e0845b1ca6 0x2dc215dc01510fe 0x22241dc82bb0a3e 0x2dc215dc88b112e) (w 0x15342d843d78a4a 0x13863a2898d08cb 0x1f9a2c1c5751112 0x225c2c181d707ae)) (q (w 0xee415d8507090e 0x1c821ebc01510fe 0x2bc0a880bf07f2 0x78429e80fd09e2) (w 0xaec2b383d70a82 0x2be1dc864d08b6 0x21fc1ebc4e1112d 0x77c2ba82bb002a)))) (q (q (q (w 0x5443f8507090e 0x3ad440444e18576 0x141c270879b015e 0x1f0443e801510fe) (w 0x225a057c8890576 0xf5c2ba446588ca 0x121c05781dd1112 0x5443f82bb0a0e)) (q (w 0xa1e1438896815f 0x1d2a15dc0af1a91 0x2c9c25e43d78b72 0x183c21f8445015e) (w 0x1064143871689c3 0xaec442888911aa 0x13a426883df090e 0x2bc27083d7015e))) (q (q (w 0x126c5314287910e 0xdb633a836c8577 0xf5e2a981c50ae5 0x162a153c2a7012d) (w 0x3092057c58f015e 0x40401344198202 0x1f9c4fc8a28804f 0x154c5568d8089c3)) (q (w 0x160e2928af08a7b 0x2e62005c00b0219 0x82420f410d83b6 0x7f42c442098842) (w 0x16c61cf8b8c8b53 0xeea2f6c39f1c3d 0x3ec3e5468d873e 0x1f6a36ac8850fe2))))))) (q (q (q (q (q (q (w 0x1a7a37cc879068e 0x277a14dc34d0536 0xeac646469f895a 0x1fd21d5c1e305da) (w 0x250a38ec7cf01ae 0x2ce41ed4723906e 0x130c3b2474b8b3e 0x1d2e3a582310ecb)) (q (w 0x312a3b5c27f10a9 0x32d23e4c0631676 0x743e7481d8ab2 0x74436482b8f9a) (w 0x3054615483790d6 0x213631a891c9083 0x250a42fc63511fd 0x1494005489d8c6a))) (q (q (w 0x110a46ec4d509a2 0x39d2472c0f10202 0x912476c51f0a52 0x1384404494b85ba) (w 0x363a4adc36906c6 0x26260f983810cee 0x30a107c0d7041d 0x168442a40c3935e)) (q (w 0xe4c19845a184fe 0x1aac61f868901d6 0xe4e0908ac681d7 0x1daa13fc27f1e39) (w 0x14ac304430d861a 0x1aae6fc876a8c13 0x301242ace5d1bd9 0x7ac0cb499389ea)))) (q (q (q (w 0x26a62948b72832f 0x290a4dfc66f174d 0x13a45bc49df8686 0x124e276849293c7) (w 0x270213fc27f06f5 0x148c5ca437b842e 0x27f633a85a69383 0x2b922ebc5d70bcd)) (q (w 0x16e42d645e78b7a 0xaa614d82a88b5b 0x26021a0c5d90681 0x19fc6e24a158cea) (w 0xa4e27682928cff 0xe2130c3ff04c1 0x16e46a740398b7a 0x66616e81989437))) (q (q (w 0x30a401c4511005 0x11ec0da40c38262 0x289e042818a836b 0x1d9221dc43b0a85) (w 0x9dc60345438012 0x290631a89329453 0x1a7a414c0ff1051 0x12c4584469f8126)) (q (w 0x8f45e14a43894a 0x23e404588f2949f 0x295c2db8ed294af 0x295e442833f11e2) (w 0x221452b81031c1d 0x564012822c94af 0x1b540fc8325007e 0xd541b48c35156a))))) (q (q (q (q (w 0x221419f84f70262 0x19bc47f867d116e 0x227a36ac67911fa 0xb7c36a88f70bd6) (w 0x22dc47e8a5710d2 0x1b56480867d0cf2 0x23c452bc01d1da1 0x1b544798a2514c7)) (q (w 0x32b42da46d5910a 0x134a541c1cf073e 0x19f41e64a8981ea 0x2042548c33906fe) (w 0x1b343e94a9796b6 0x206444188bf06aa 0x156c2d3865d126a 0x14cc3dd858b1cd2))) (q (q (w 0x74483866f09d2 0x6344df46cd922a 0x21243668d611547 0x245400e890709d2) (w 0x1b3455185908d9b 0x241c27485330cde 0x241c6b08915003a 0x23aa366c915003a)) (q (w 0x2072551c1dd1942 0x156c142481d8746 0x2ab60bb8932850b 0x251c2578ab59286) (w 0x162c3dd85451cbe 0xa040028088957b 0x20d447281b102a2 0x397c23d84a517e6)))) (q (q (q (w 0x307c55e857708b6 0x13dc42c81ed050a 0x4c437c8347115e 0x161d98345118e) (w 0x24720a8c28b1569 0x2ac46a941b19ada 0x1f6c0d881210e02 0x24cc2dc8eec8363)) (q (w 0x3a5c4a1890f11fe 0x21e449d84730766 0x4844574281923a 0x247414087db08f7) (w 0x2c42140c91d1872 0x2c422bbc879011a 0x15dc472c90f1606 0x367a55ac879121e))) (q (q (w 0x2b064578abd873e 0x251c48e8de31346 0xa4c47f4ac79266 0x2ad42748ec5158e) (w 0xa0614088790ace 0x239643c8ea711c9 0x21e447284e91bc5 0x44c560893291cb)) (q (w 0x251c2b389a30502 0xa0647f891d11ca 0xa042bb8293121d 0x1a32140c8e50cf2) (w 0x4f2149c1d905c6 0x243c29684e918fa 0x231c62d89870fde 0x48419e88950686)))))) (q (q (q (q (q (w 0xa04457891d0df2 0x160c72f457790f2 0x14b42c484b1094a 0x70c41081b909d2) (w 0x1ecc2bb81cf0ffe 0x1ae44b587070526 0xd1c0d88d6d0e02 0x1be4457839f123a)) (q (w 0x21e41408343118e 0xa0419e889516a6 0x37222bbc94710f2 0x2e443ff88210a5a) (w 0x97c0b545839bde 0x2ac42c188ff0e46 0x24cc0d88d6d0e02 0xd1c48784e9128e))) (q (q (w 0xcf444a8343118e 0x22bc37c891d0242 0x15dc2b38d990502 0xcf444a863710f2) (w 0x2e0a0d8c8790502 0x2082140c39d00c6 0x5422bbc94716b6 0x15140d883b9067e)) (q (w 0x54631b84f7128e 0x51431e80050b21 0x14a41fb85e5089e 0x397c0a8890f0766) (w 0x15dc0f6855b0aba 0x232c05c400589ee 0x14c40cf81ad06aa 0x1ffc258809310a6)))) (q (q (q (w 0x7640e78e5f0f66 0x156c2ae80cb0372 0x1ac44108d070282 0x18c6b882810e0e) (w 0xe7c00287db0242 0x24ca002c1b1128e 0x5463ed814597f6 0x24ca0a2c1450361)) (q (w 0xd546f8419f9a32 0xb74030819e835b 0x67e27b81b10b2a 0x20846988e670e85) (w 0x1ecc1018d2516b6 0x13dc19f8947033e 0x397c25189428503 0x162c2d985290bf2))) (q (q (w 0x7b43ac82851e32 0x119c72a88210dfe 0x24cc11e85bd0806 0x140d8824f0c7a) (w 0x6c44878151073e 0x1f6c1408b10800b 0xecc0a84145828a 0x6c40a2890f000a)) (q (w 0x1427b8150800b 0x5164a380058362 0x16420a8c33f1621 0xa1460f8e5f0a52) (w 0x13dc6898151121e 0x14463415183da 0x119e1a28281915e 0x24cc298c23d1bed))))) (q (q (q (q (w 0x16fc0308545115e 0x250c60d87b30b16 0x6c425784b108b6 0x247447f81ed09ee) (w 0x17e4201855e895f 0x18449988af047a 0x12944a18c1b0f66 0x12bc2db8e5f0946)) (q (w 0x307c47f84670c96 0x24744a384f70362 0x157e14584c0895f 0x231c2af8bcf1621) (w 0x216447f8467000a 0x10fc222891d128e 0x13dc2578285121e 0x544791444583da))) (q (q (w 0x243a222c8af088a 0x157472f85291622 0x11142c88f190ab6 0x222257c4f703da) (w 0x19fc60d455f9e46 0x23fc0028531118e 0x2164026855f00de 0x15144a381b1049e)) (q (w 0x16dc48e84451e32 0x7b45e088af0c96 0x14c627b84af1266 0x39444d2812d0e85) (w 0x13dc2578bc10a62 0x119c47f44af83da 0x54648e894702a2 0x157472f852916a5)))) (q (q (q (w 0x11142c88f190ab6 0xa02222c4f703da 0x23fc22283b9179e 0x12bc48e894710b2) (w 0x5460a88f2302a2 0x164427f843b0ac9 0x255a140c4f71e32 0x2f6c41088af1872)) (q (w 0x5444a3891d0877 0x23fc0cf87b282a3 0x1d0c0378067123a 0x55c0a98bdd01de) (w 0x5444d1894709ee 0x67e1dc833f0ace 0x4b44578bdb1559 0x159c6cc89a30362))) (q (q (w 0x5da222c151128e 0x1d0c499812b17b6 0x268c27b81b1053a 0x5444a385671b32) (w 0x2472222c33f088a 0x268c22288ff000a 0x22bc0a889470ace 0x33841da40058772)) (q (w 0x5444d189470746 0x1ecc45781b10ace 0x140f682031042 0x17b2002c6370226) (w 0xed62dd8203847a 0x97449944459266 0x6e41dd870712d6 0xe7c0d88d9905be))))))))) (q (q (q (q (q (q (q (q (w 0x251c2b389a3115e 0x1431b819f02a2 0x243c31e83b2800b 0x6c2002c151000a) (w 0x5020a8c947088a 0x137c02685451bfe 0xff435c8ab1086a 0x48419883930e02)) (q (w 0x24cc48e839f047a 0x250c2e684b5128e 0x1f6c0d884f302a2 0x51448e4151800a) (w 0x24720a2c15111fe 0x6c400287db17f6 0x5144d18dba82a3 0x67e0a888ff0ace))) (q (q (w 0x9760d88557128d 0x297c1f880230f8d 0x250c47f890f0e46 0xce444a825d0c6e) (w 0x6c41278567033e 0x23fc2798145118e 0x48448e414582a2 0x24cc00287db028a)) (q (w 0x51638a8208800b 0x304a002c005115d 0x147c6a441518b76 0x1aec3a8846c833f) (w 0x393453241b18d62 0x27742d88b1d0f66 0x13e43c6878b0e22 0x16f42d288ff0cd2)))) (q (q (q (w 0x44c19f89330a02 0xe7c1088b5b0fb6 0x14494854d0426 0x2a1c5e787b28413) (w 0xa5c358882104bb 0x23fc70d87db0852 0xce449985bd047a 0x2c4410488c70cf6)) (q (w 0x251c43c88591286 0x82645780051252 0x21e410485bb1265 0x19ec10988c68413) (w 0x183c002892915de 0x119e1098946888b 0x251c236c54d0bf9 0x48449980051252))) (q (q (w 0x11b2257c94310f2 0xce412e446d8242 0x2a7c46388210d62 0x11144a38213052e) (w 0x144948859095e 0x21e4090823d1622 0x1ec676425d9266 0x269c684815280f7)) (q (w 0x75c628429783d6 0x1449480fb0ffe 0x6e416e8ca8888b 0x5540a987b3009a) (w 0x2d5422244af92ba 0xe7c257844581f6 0xadc4a38297118e 0x1449484f90b8e))))) (q (q (q (q (w 0x21e4499823d0412 0x2c4412e87db067e 0x1a6214bcc390226 0x82414b88ff0806) (w 0x82643c8933047a 0x82443c896911fd 0x2e744a142979266 0x231c7918e1b138a)) (q (w 0x9743ed833f052e 0x137c558878b1622 0x251a12ec9330412 0x24a4104825d0422) (w 0x15344a34209800a 0x14494820904bb 0x3be447f4209915e 0x2f841c142979266))) (q (q (w 0xf4a257c26f07a6 0x13fe0dc81d1190a 0x216409d804d0315 0x364642872c8277) (w 0x1aec27f813b0196 0x48427d84df0e7e 0x153445784c50262 0xc040028929128e)) (q (w 0x22c2db867b0c96 0xee4104833d1276 0x28d4581413b8c6e 0x131433d813b0fb6) (w 0x18dc04585b70772 0x24ca09dc93b0412 0x62e4a188ff0b72 0x1eca27fc859144d)))) (q (q (q (w 0x258c3a287531a06 0x13fc3ed812109be 0x153409d89430316 0x24a442c8947115e) (w 0x18dc04583b9000a 0x111209dc93b0412 0x84c3ed839f0a9a 0x18dc1dc8947115e)) (q (w 0x4ec46380051252 0x18dc1dc833d116a 0xf1c725413b8412 0x13c451281530317) (w 0x2892222c13b121e 0x62e09d890f0316 0x32ac14e803f0e85 0x24e449944ff89de))) (q (q (w 0x19ec4e289430a9a 0x13fc47f8a251346 0x4ec48783b10316 0x1cc03387428317) (w 0x14061aa831e80e7 0x253a298c0051251 0x40c19d815917ee 0xf7c4b389328aaf)) (q (w 0x247467588210a9e 0x106447f8743052a 0x56427f8113009a 0x14c40818153007e) (w 0x13fe19f855710f2 0x40c0aa8cab00f5 0xd5450f807280f7 0x14c45c683b70f66)))))) (q (q (q (q (q (w 0x1c1c433891c80e7 0x13fc0dc839d00e6 0xcfc0aa88791042 0x111448e40738206) (w 0x1cc46344458206 0x552039c33f088a 0x40c19d8bf7129e 0x111403988ae888b)) (q (w 0x338428083b680e7 0x231c1ce81130206 0x1cc0a388210372 0x2472222c8af09fe) (w 0x51c08184450316 0x262039c4ff00e6 0x2e3460b80ad0d4a 0x10143a887110d4e))) (q (q (w 0x98416e89cd0ae6 0x23fc713825d00c2 0x1ecc46387ff1276 0x68c0dc8531132e) (w 0x22bc14a811303d2 0x40c48e8da510f2 0x13fc03981eb03c2 0x24cc63489468133)) (q (w 0x264298807b11fe 0x369443c81eb118e 0xcfc27f80730206 0x1ce278891d115e) (w 0x1ee487813b1239 0x18c345407380e6 0x2b6319813a8133 0x151c21c8c451655)))) (q (q (q (w 0x29920a3c90b0a96 0x311c443418b8402 0x1a8212ec5070a22 0x23642dd8295847a) (w 0x222c4918c2f111a 0x21fc43e839f0426 0x54098824f0692 0xfb644b83ed110a)) (q (w 0x51a222c35b18b5 0x90427fc9dd1b9a 0xb4c51c83290e1e 0x1c3a120c1dd0242) (w 0x3aa27fc12109fe 0x1aec27e80170c66 0xda40a387510e06 0x24bc1db86e10dce))) (q (q (w 0x90409081dd088a 0xee400a887f10fa 0x13fa075c88f1102 0x3ac383870b0b1a) (w 0xee4440888f03ba 0x21f4090801510fe 0xd401b839281d7 0x4844b781210282)) (q (w 0x1cdc55984fc806b 0x1b3c3448065048e 0xb8c16986e10d46 0x220465b87070776) (w 0x25bc00b8141088a 0x4841f6888f006a 0x5443f836710fa 0x13a427240178772))))) (q (q (q (q (w 0xb4c37280d1110e 0x23841b380170652 0x4f406584451102 0x222c447803512de) (w 0x21f409083b901d6 0x21fc62d801510fe 0x5e43e8121002a 0x162411182871119)) (q (w 0xd626284e90a5a 0x225c01a854510e9 0x1e6c3f380f9110e 0x5c0dc81d9039e) (w 0x21fc43e80eb1116 0x5e00c87c1002a 0x5443f861b112d 0x12645674017802e))) (q (q (w 0x6e44708d66806b 0x151440480af03ce 0x225c090887516b6 0x21fc1dc84e910fa) (w 0x19e400c87c1002a 0x5e17c80171126 0x222200cc2fd05e1 0xe8c29e4017802e)) (q (w 0x1e3438885b0806f 0x8f40e58cf080cb 0x22244ca887c815f 0x5443f80171116) (w 0x3ae10e85d481a3 0x1c44270895b0f45 0x20143c688090226 0x15341cf817316b6)))) (q (q (q (w 0x21fc1dc887d112e 0x13406887c1002a 0x3e400b888b1112 0xda428c874c828f) (w 0x2354128421d83ae 0x222c00a887f111a 0x27940a38889002e 0x104c0688a6d0f82)) (q (w 0x9061f882f88447 0x15d438284d71049 0x1b4c52585c704ba 0x8f412b86db13ba) (w 0x16ec0a382df14da 0x222c1118885111a 0x5443f83b9002e 0x51e06887c113ca))) (q (q (w 0x121c24d8033086d 0x22142e38241028e 0x1f0400b888b0446 0xcc6fd414781a2) (w 0x1c442d882410f36 0x222c44b81730f1a 0x222400a887f002e 0x279444285c714da)) (q (w 0x5ca019c0d10f82 0xcc449406580ca 0x225a019c7e7028e 0x21fc00b888b0bc6) (w 0x1f044f28889002a 0xce01980d114da 0x20240dc80bf02a5 0x135429e8c5107f2))))))) (q (q (q (q (q (q (w 0x21f42a6839f0b2e 0x3e444389f9112e 0xee400b888b0066 0x1f04444801510fe) (w 0x1534669403381a2 0x11943c5889713ba 0x222c00a887f0772 0xce0198889002e)) (q (w 0xbe205fc39f0f45 0x2a3a019c03309e2 0x276a068c48907fe 0xcc22340f98a8e) (w 0x21f444b888d1112 0x5c445801510fe 0x5e2448572802b 0x16a2019c0410499))) (q (q (w 0x8b448d41478a5a 0x386c71b8d311ca2 0x104c0f58337146e 0x11dc05342238102) (w 0x2ec05a845f097a 0x1cb2053c09b00ce 0x3ec05340b581de 0x2d44d88771029e)) (q (w 0x88c0f583c1077e 0x210c19b8bcf0cf6 0x228a053c1a3131e 0x1fd405ac1c102d2) (w 0x54c1bf8507131e 0x40c4af8d25136e 0x906100833709e2 0x904123c6331205)))) (q (q (q (w 0x23cc33d891b092a 0x2e4c48f867100e6 0x244c10083371086 0x2ec22f80968483) (w 0xdf414d82c711de 0x36b462840979552 0x240c2898395123e 0x29c40a81c10206)) (q (w 0x3ec3fa891301fe 0x245410c8e44814f 0xbfc18e891b10da 0x247c45182cd060a) (w 0x25c053867d07a6 0x3ec19b8843072a 0x3bc4d8820101fe 0x5a42438bb0812f))) (q (q (w 0x62c40a80490382 0x90428c822309f2 0x228c48f80731226 0x25c5c986710cfa) (w 0xcdc42182011362 0x3fc3b880fb0fea 0x19c41e6404981de 0xbec1e840978702)) (q (w 0x36d2053c67b079a 0x6e4631418b86da 0xf4c0f58dad123e 0xdb41e5818b1226) (w 0x19d450885071086 0x9c20c5c3370702 0x216c11585c514d2 0x3292111c3370602))))) (q (q (q (q (w 0x52120cbc917e2 0x14bc652424d9552 0xe0400a42518a42 0xa1e31a801484bb) (w 0x325214dc39f0529 0x6ec4b842c781ee 0xbe60dc81b285e3 0xbee2948a7b09a1)) (q (w 0xbf60e2854f1315 0x1972182c8e90649 0xe0461e8393899a 0x1fcc2888c848773) (w 0xfb6289890e877f 0x10621dfc3bf0a32 0x384c48043ff8292 0x2042223c345128a))) (q (q (w 0x117e1a2881f1c26 0x2b2232c4b71379 0x26b451b84b7803a 0xd1436888fc89af) (w 0x1bc69744e189ae 0x13fe338889c89fb 0x114e2708e1b08a6 0x13f4280c12b0ec9)) (q (w 0xfc407812e8a43 0x1484319890d1432 0xd1470d8015053a 0x250c03781570a5f) (w 0x135c22980151a76 0x14f62708e1b068a 0x1d94077852f02a5 0x34ec4a1829d0a7a)))) (q (q (q (w 0xd1426b8453002a 0x36aa229c4e11c36 0x135e4ba878d0e06 0x117c26b8c011235) (w 0x114c10281eb124e 0x111c2708e1b115a 0x114e25b890c888f 0x117e4788a5711e5)) (q (w 0x14643f881091415 0x35bc628815b0a0e 0x23d46d688ff038a 0xe5422f84e90772) (w 0xeb440881191202 0xce433d8c3b014e 0x19ec44f8bff0f96 0x313c4ff43b98672))) (q (q (w 0x1cfc3818b0b10de 0x205c092855909be 0x21aa26bc9131242 0x241c585837f13fe) (w 0x146428887030fe6 0x7144ba8c510f1a 0x1ce44e184de89c3 0x138433388150f0e)) (q (w 0x135e26b8dad00f6 0x13861c0836d07a5 0x135c297c6331221 0x30ec05383ad072a) (w 0xce433d84e100f6 0x228c02288a089af 0xeb426b88a51016 0x138403d8c3b014e)))))) (q (q (q (q (q (w 0x1f3a022c3390cf6 0x1143ee87c30a36 0x343427984ed0b9a 0x30ec05383ad0772) (w 0x43a022c3390cf6 0x33547368d0d09da 0x11400880071076 0x12dc48d40458672)) (q (w 0x249c33e8dba821f 0x4241bf872c8773 0x10a43a289eb0ffa 0x16ac46144d7847a) (w 0x273c3a289630852 0x1ff40e8851913d6 0x207c26b8877012a 0x246c2a6876b16b6))) (q (q (w 0x34ec4a189451262 0xee404ac33909da 0x1f64456810f121a 0x5419c804511fa) (w 0x38540024045888e 0x13cc31b8635121a 0x138647e804509af 0x1c045588da71289)) (q (w 0x48443b823d065e 0x1f6448d88ad1262 0x146c1a189ba8a37 0x14f631b890c8a37) (w 0x146e493851b09da 0x155e08380f50ec9 0x23f427084ff0a35 0x1cc2270c045088e)))) (q (q (q (w 0x10b452c89df0586 0xf441e9834d0552 0xd0c18086ab1376 0x1ea154c5cd0cf6) (w 0x1fcc1c382c38c6a 0xd36481854d14ee 0x1ac41e789530f4d 0x2d6c2ff83951026)) (q (w 0xd342a68121100a 0x21ac45089111206 0xd36154867b0c6e 0x297c53e802b0f8d) (w 0xf3e27685cd07e2 0x1384154830f069a 0x18d4022434d808a 0x18c423c8b088a37))) (q (q (w 0x17a429185350c56 0x23c42e08a1506da 0x156e41d867b14ae 0x146c2afc8ff11e6) (w 0x1121a6c4e1069a 0xf3c3e6451b8c6e 0xaa4022830f0a36 0x1384223834d0f96)) (q (w 0x64c02187ec869b 0x241228dc4b50d92 0xd0c76245658c6e 0x160e31a80048aef) (w 0x1636154830f058a 0x165618783cf0ac9 0x1696482801d1ba1 0xd34154858d0b29))))) (q (q (q (q (w 0x117a154c04509c2 0x156c42f434d89d2 0x23cc02284e10552 0x330463b40458552) (w 0x117e31a855e8553 0x21aa162c30f0589 0x18cc48244e18c6e 0xc3c1e782c28ab7)) (q (w 0x2282161c45f058a 0x183431543cf8c66 0x10b4688455f8c62 0x17a418086310abe) (w 0x2b5c2e6863500f6 0x117c16183431376 0x7448842c38cf6 0x20ac056442d923e))) (q (q (w 0x1f2c4fa87cf0f9a 0x1ea056c3390cf6 0x19ec4fa845f8c66 0xefc68f455f8672) (w 0x31d21dfc54d06fe 0x1fcc4358a8712ea 0x146411586bb0f16 0x369c68f873f1562)) (q (w 0xc742a681210372 0x22844828121077e 0x30bc0dc80ad0abe 0xce433d89f500f6) (w 0xce44fa807b0a5e 0x153468f43bf8cf6 0x48448889050abf 0x288c281801d0a0e)))) (q (q (q (w 0x19ec4fa8c2f077e 0x6e400a80ad0672 0xe04738855e877f 0x79454b43818cf6) (w 0x1fc428c8d1e8abf 0x4841c088ff0abe 0x13a447a854d0372 0xce43684381913e)) (q (w 0x157c1c08a628abf 0x1141df8901015a 0x2b61618015088e 0x19ec4818ddf08bd) (w 0xce405688f313ea 0x2b633d82c3002a 0xee43ec809508a5 0xce422380ad11fa))) (q (q (w 0x2b445680ad1236 0x13fc56b853c812b 0x8f449842c38686 0x33d4358896b065e) (w 0xe063ec8121002a 0x2a1c3588a471261 0x39ac0fd881f0f62 0x135c49383810ffa)) (q (w 0xb0c43b81b90762 0x1f6404a8015115a 0x2b402288fd088e 0xae2022c0ad1236) (w 0xacc30282431832 0x10342174095874e 0x6cc24181ae83f7 0xace03987da8367)))))))) (q (q (q (q (q (q (w 0xae628885190fe5 0x202a161c33d050d 0x118c45043818a9e 0xefe4c68dfc8773) (w 0x26ca206c6370029 0x2432231c2cf1cfa 0x18cc43544838c66 0x13fe31988b889af)) (q (w 0x244a29ec2870009 0x18d4298455f803a 0x165656284e28b1b 0x130a2d4cccb04e5) (w 0x22c21f9c3f31512 0xd9c37345b38a9a 0x1fcc00e87f48b8b 0xbf608d82fc8bab))) (q (q (w 0x33722f1cd1b09b1 0x12dc48f45e580be 0x183627884d28bfb 0x1f2230dc54709bd) (w 0xef2333c1cf06d2 0x25dc38786510522 0x19461b386b30d72 0x350a222c3970889)) (q (w 0x54a345c8670e8a 0xb8c50646998a02 0x49c20284e28d47 0x1f3c6dc8912880b) (w 0xeec6828a708d4b 0x15d43a887110e06 0x26342da43bb873e 0x157e2af89048d4f)))) (q (q (q (w 0x56460a81ad17d1 0x4b43b280ff1a4a 0x520d6c1130256 0x18cc104431f863e) (w 0xea40e08c508413 0x349434c46c98aa6 0x1a2a34cc1e91a62 0x14e43fa468b892a)) (q (w 0x1dc34f872a8d9f 0x1b46319881280ef 0x21e238ac12119f1 0x2bdc21147239cfe) (w 0x1c8c43144239a0e 0x22ec1b487f48e47 0x150e00785428e63 0x2b423a6cce50d61))) (q (q (w 0x4c2a1479b839e 0x1f0631988f08a87 0x1f2645c801d1175 0x4840e7836918b5) (w 0x1fb66f387b08fcf 0x1fbe20985751586 0x20262a3850d1a3d 0x23ca412c2131205)) (q (w 0x214e481883b89da 0x1c1a42cccb30add 0x13b447f46a78d4e 0x18dc429485f80f6) (w 0x1c0435c813e90a7 0x148c29a854290cf 0x1e343818c768a47 0x12a625485428a6b))))) (q (q (q (q (w 0x119243ec045116d 0x1f7a232c1e50cf6 0x46402f8c750d5a 0xec40dc813d0286) (w 0x1b546a387ca8d5b 0x1e1c39c889f0c6a 0x23dc47e8901173a 0xcf400a487f8a8a)) (q (w 0x21fe43f88f29103 0x21fc442c08d050d 0x23429e487f800a 0x221e04680148a7b) (w 0x185c30f84510bf5 0x13a42968c5e88a3 0x23c400e88f28bf7 0x35b447946178b26))) (q (q (w 0xe7c334878d0e06 0xd0c44f87cb116e 0x24042fc8617068e 0x21fc2a288f711fa) (w 0x7c42ae82408c3f 0xa4c63b87a9102a 0x19a43c687110e06 0x2454451839f0bf2)) (q (w 0x22ec48d891f0f9e 0x348c6b642418a8a 0x1f344888889873e 0x243445c88a1120e) (w 0x321c120801d1c2e 0x19bc30f8e7309e6 0x2602120c54510fe 0x173c2e8851b0af6)))) (q (q (q (w 0x160c33c84f3185e 0x13cc33c89e9002a 0x21d444f451b8482 0x1f2c480854511e6) (w 0x11428d88b708e6 0x1032120c2410c1e 0x185c2c1451b867a 0x122bdc3470daa)) (q (w 0x23c428d86170f82 0x23f438382928a37 0x1e946b684a312d6 0x212452188f31612) (w 0x19bc29581810b0e 0x227c45b82c30a62 0x240412085670686 0x33622c1c51b069a))) (q (q (w 0x1c442fd87f1186a 0x17e42da839f0f1a 0x23dc1a68ec511fa 0x240428d85830b26) (w 0x164c0028287113e 0x22da28dc51b0b06 0x9261a6851b0492 0x926124857b0f95)) (q (w 0x2d8c6b1434d910a 0x14ac0c083e51352 0x159c1a685310cde 0x92427985d30482) (w 0x19bc1f2882a8a37 0x9242e9851b0a7a 0x146e319890687cb 0x221a28fc51f09a1)))))) (q (q (q (q (w 0x244429ec2490c6e 0x10dc731851f0af7 0x160e12484f30ba6 0x15ea0c0c66f0301) (w 0x15ee124858307e2 0xcf619e80f70641 0x5431a8e170a61 0x14f4488802f067a)) (q (w 0x15ec03e80710e9e 0x354203ec2490ace 0x375219ec3a314a6 0x35b22bdcc770752) (w 0x2fb4450839f1c16 0x32722c1ce731172 0xd8452e45b5873e 0x4842da85310e32))) (q (q (w 0x6e42c388a1073e 0x160c33c8d17096a 0x13cc2b3808d002a 0x14f44818e731172) (w 0x1f41f282490482 0x359c0e78e8280fb 0x2d8c6c68542811b 0x19bc29581811352)) (q (w 0x159c03e834d0a62 0x1f612484f30482 0x281a094c23d0251 0x21ac3d082418c6a) (w 0x21c46ee8b908493 0x24e4436434d90d2 0xdfc00a43e58a8a 0x14f619c801486ff)))) (q (q (q (w 0x17045d082990b39 0x4840e885948b07 0x21843df8b4d0806 0x21c42e083d510da) (w 0x165630780ad0cf6 0x1652143c339050d 0x1f9443784d70a32 0x11e4079869a8b2b)) (q (w 0x17a41b686310c56 0x209c43c85c11302 0x183c05684130cf6 0x201c143846486db) (w 0x209c430886d16b6 0xa1e1b6859510f6 0xa1c41b867b186d 0xdb619c80151b3a))) (w 0xdb423cc4e90515 0x8244364287850e 0xa1c43588370413 0x50f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,170157302114651187086601204246794580754457),(2,16913277052),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,1474612),(11,12986944728737727979552),(12,1085469776657268881),(14,16979255381),(15,34155733401252737667211269),(19,8117540287059971874949),(20,66800826099900788803485832),(22,8560244123285746786468),(23,11073994836),(25,11678310537),(26,2292169798806289013269453636509704),(27,572010485164548127),(28,89464311009554755215458329),(29,65803925514002631188525785215066701853),(31,7969822190145161560199),(34,12952928328),(35,7969822193993922060423),(36,7121258448107080917078),(40,31133308234798268361678855),(41,14647043593583743614985),(50,38386973832963681350393873),(57,138550613057660),(59,315817929816908765501308214031454087290944),(61,16913170556),(62,15100878920),(69,6235476935654773530676),(70,386280818272310534105861398550),(71,4219238902654275056262650025615400),(74,1052357243690982083009507156015),(75,9334921800491069776032),(76,240188780772654411993527296020),(78,36391186522030295863961056291794813060),(83,72844901930778956081152160),(85,421967749017621098016838501415330152333316),(86,132504104075336),(87,255044966942238445339484086294),(89,9445872508951737000103),(90,38386973855493226036977693),(91,34155733495824480477560849),(95,96718751479049958212427805),(96,31133049917325893372657684),(97,455610297135174791814160039952),(98,6641530511650326749316),(99,9334881263145949872276),(100,67),(103,77380144799408472895103136),(104,257520848090864494397089906696),(105,4169401060404111065105),(110,1400689310684733534),(113,8194407950801318875095517702299680),(114,314470925933356879279703908374),(115,3468379716618840866835),(116,25388475337673277540712452),(117,2535558721303479567159450054754309),(121,9335047913926496157736),(124,3579082731498989207584),(130,10330505479785952739345),(133,435579043268545366038795617218795504050182),(134,10330613570575056158737),(135,16107044949),(136,35893456234921920675547322936431018116),(148,89464680079549716725309476),(153,279807698175895012607363776544),(156,534845713462660811748839292982),(157,138546787311701),(162,54500457405776322641773450942004379652),(163,68010268680586249578455185),(166,1967626492090101596012872405868561),(168,111225861386506744732450857),(176,7121168344774290382871),(177,8191345248066774179987),(178,111225344864159681416273961),(179,1013416029299327124),(180,38386973855489925824380959),(181,117111478624420),(182,594271669833859636084295000105),(183,11843246591219194896409),(185,14093884482798926438455),(187,38387564200847577683779625),(188,115457101755155196991250463),(192,1139534415682822360),(193,38386604799000266578067481),(194,65289115463601484794634373),(195,1153060607324856501),(196,72845344589573134576918664),(197,9335137974922249445462),(200,1139529467276009619),(201,14966907014),(203,7121204408210355814535),(204,2398355975300804952081),(205,4649043425170081259545),(207,123709756711113),(208,3800421132487614603286),(210,711652309847171095),(211,567501386703773721),(212,38386530966984125564821529),(213,9445602261634255159359),(214,2676383458364609883196917595548056581942206505),(216,1265581320789680160),(217,7637807818416556556438),(218,34730280319139297086324912641604313245),(233,2109551357672841570808838131785745),(253,70125667467950870096281735),(257,38387564205356125113475113),(260,138549740085288),(262,76472417272881743771172928),(263,10330415388002196004872),(264,4685909891719199383574),(265,4685909891719199383577),(266,959372835650035865),(270,4612122911576070422557),(272,1315075283132653581),(273,8892199937773231349846),(278,815231805896556657),(279,106115221594285),(281,810742502202318980),(285,29319845686869884097708052),(288,6198795141431402594344),(290,11806479192864883712017),(291,14228103254),(292,7416347806489666813992),(294,869298643609600052),(296,1139534415615606870),(301,12886237208),(302,139101174472756),(304,3579060206902842753046),(305,576945347090409416261014593684),(313,1000352270494138392211066626080),(314,131948442361897),(316,9298118385435709562932),(317,1080966726785761424),(318,1135039061788557513),(319,9445872508950059229341),(320,5192920848324527169835883442700441),(321,2576123542324171682469133957726216),(322,77379554476576516424859807),(323,132504104534056),(324,102266259734690),(325,132506252411064),(329,96718751551107551914565649),(330,38387453524891682654838825),(331,76169705905376451808206935),(332,1153054011328667813),(333,38387453524891682856165417),(334,65289410679069454651039877),(335,1153060604975915181),(336,279805582297411222430007156758),(337,77378373727303970109776029),(339,918838238302544004),(340,572010482681241625),(345,138550612819992),(346,906265805156997957200971833399),(347,127556839186565),(348,954848891298914397),(349,106389641527148872808505361),(352,279803768724151291762180300820),(353,12416524413),(354,139104395526197),(355,9298118379386046562428),(356,10957937967175269867545),(359,11806488200064071442464),(360,314470018906806646047871598609),(364,72846340790325854235574436),(374,869296994543485073),(376,18740379485502393303613460),(379,1085469776657326242),(380,8191210140077751713825),(381,9445746394417000456352),(382,29319661219451688064376857),(386,70125704383946569150800036),(387,2535563670948496279326200072478766),(388,702645111263600673),(389,127557644492933),(390,16980148387),(392,8782540869556344792471200375939080),(394,7637744768020833730696),(397,959350843269693468),(399,103366442254388),(404,19647332212727234408218646),(409,1135039063399170237),(414,38387564200831634429435929),(416,33854018585804027250196524),(422,495226795284440768011607203865),(424,1010196854899879905402200621122),(434,435580207154399965940830382033066233430045),(437,11363433064927097757716),(439,12987079838376621506589),(441,77378373727300121617735825),(445,77380587377133459179102368),(447,106115556941876),(448,711622073814540342),(449,869298643609600157),(452,851279847053607069),(453,38387564200843729393082399),(457,9445872495756322504853),(469,477898356109135971996419629198),(470,869299742987010207),(471,38387564200849228427763744),(473,1013427026496004220),(474,4685981958109330333737),(476,16913170486),(477,315812612174597928253880203830851872940064),(479,1860056472475148375),(487,14228103222),(490,1153049062251438233),(491,12987079838375883300889),(492,123625283051928447866822660),(493,887298196832829572),(494,896305396087570564),(496,38387232159441056772317225),(498,67403813121543624895045672),(499,3590343064965224055401564355346457),(500,986407079945412756),(501,89464680084040121072164881),(502,9298113844446847803421),(503,279803768023161519357078741012),(505,66498890031621679220834417),(506,257506036793989633953746829320),(509,954875284611965060),(511,959350843404001413),(514,12617996332615961337863),(518,1474645),(519,13423403142),(520,13826056326),(522,972888033719779464),(523,77380587377125211902304409),(524,972894627769163909),(526,140754468872253),(529,2109586024527819303460705652645908),(532,1860034478551121945),(533,7379269648765816537155),(534,16980279422),(540,15053020595190753755202),(541,1134993976039800919),(542,923326993851793540),(544,15200626076827186176032),(545,932334193106534532),(546,4611978784842451255318),(547,106113140654152),(548,986377388634980484),(549,314470925933212750347061501988),(550,2576128492272046993798201285656620),(551,1013427027301343385),(552,500914421643819640010615308132436888911916),(553,131955623329879),(555,141295700803637),(556,1135030266232430748),(559,16913170517),(561,1000352270494106844472881258528),(562,8892199939422029078685),(563,76166901865148914948562969),(564,76472859994754359093379231),(565,108202919607636518030991401),(566,314470925933356879279032705049),(567,954843394345042045),(569,132506252026009),(572,132506252386488),(573,1134975281656963095),(574,6198822165229935296552),(577,131955623436400),(578,71939351345277993009528974),(581,68010121075103512023670824),(582,1860056472676524094),(585,117111948648646),(596,8855450585157538005193),(599,42540001862045827366334352098336153736),(601,77380587593332631518183569),(603,712789),(607,15089914069593136472110),(609,80273342496881),(611,1724912745834659862),(612,1153045213155434677),(619,116559507857448),(621,2292152471877090238220027570757657),(622,3468379739159299039239),(624,116559507267624),(626,1013428677709635732),(638,65289410679057909711839367),(639,116561118470208),(640,8855153311844110745732),(641,16980279350),(642,7822320286348798533641),(644,31133049917342388060495894),(651,62569327548896197049720968),(653,14228103270),(654,2515281262251981731506388558430236),(655,1013430327178862788),(656,4868313155728683744143699696869508),(657,1139542661952872654),(663,14228111485),(664,16912449632),(666,1724948479962505241),(669,140754468577437),(670,12953526324),(671,77380144655275689210273949),(673,131956026753228),(682,1135023664128901252),(683,1080981019094589574),(685,123159530414176),(687,139103255036000),(688,2576145827361974932342054689685536),(689,1139543209761308724),(690,123159530176565),(694,1008876141962518559),(699,1085491219751510185),(701,4685981958108659048473),(702,3210012722241076404244),(704,2292184663456931848695686485114912),(705,1153054011597160616),(706,38387564200847577482453014),(710,16912220213),(713,139103322153144),(715,65289853261284844677865524),(720,14295834787),(722,123159530176599),(723,1153060607123529885),(724,435582533445409076593525453312685498605600),(726,13208440776058034905161),(728,96718751479049957876768785),(729,53332690001974),(738,123617277219031559224901678),(741,1134987379439861813),(746,139102449270812),(747,4575283464424686731308),(749,4685968447312595968073),(750,38387195238940657437827097),(752,309519165997544756919495245870),(753,36558151411977648787767205642412113960),(754,240188780329932549276225929233),(755,99135717629532080812924953),(757,38387564200831634429632560),(758,38387564205356125113475110),(762,1135039063399170220),(766,1032277),(767,15237582615368918556697),(768,1540300898059345987),(771,257509664014224383754369138696),(772,1139534415615606868),(774,120960574496916),(776,28412966809682178847457300),(779,1139534414206140488),(780,38387453493361538668937248),(781,1540284404982276118),(784,7379409283991684259865),(790,1387199398966370324),(799,70124818818631641123307656),(800,10939588632),(801,1139529466470998200),(808,10367633169960086642720),(809,139102516781220),(816,3837386676580274069545),(817,1720444883556900943),(819,309519164669266573278274854934),(821,38387564205356127059689510),(831,596755108134178589692453453983),(833,314470925933356882029019906080),(834,1751936540138848260),(835,111225344855152482161532969),(836,1787965337157812228),(837,34155733464316877956636703),(838,11806488200064608370720),(839,1823994134176776196),(840,2292184663154700393794776561139737),(841,1842008532686258180),(842,1157563654847406216),(843,188574767759422),(844,594276507640458780006126092433),(845,139104395886792),(846,11843318661460032880688),(847,61964864567030738534408327),(848,4685968447862754230310),(849,34155733495845923638968337),(850,1044941222865190936),(851,1445725306756800567),(852,626464157218677831915835392145),(853,1044941228771451043),(854,693304758610789744546911821844),(855,132506252148889),(858,3449113),(860,3514649),(861,3547417),(862,3318043),(863,3416349),(864,3547421),(865,1139534415078301844),(866,7969898772232433770665),(868,4685909894467307167773),(869,3252517),(870,139103321694310),(871,1139532216054497308),(872,116558836768798),(874,1013419877589385268),(875,3449129),(876,3481897),(878,3547433),(879,14499618272979467206722),(880,1783483730447679532),(881,436899747228540953),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(885,277330607695589446404865884176),(888,2531609),(891,3547445),(892,1135008819244761112),(894,1445725303736819750),(897,3547447),(898,13208337187766832390185),(904,3547457),(905,1139534415548391612),(906,86865109786647),(908,1139534415614607388),(909,3481929),(910,702645110525304853),(912,76170591758968490332553369),(913,9298023796647515365416),(914,756685010740740136),(915,900800198816596040),(916,954843394345042004),(917,864771401797632064),(918,106115490029716),(919,10330469431197724491796),(920,864776898751414333),(921,77380587521269540660175005),(922,227055460081686),(923,12618036865012607426579),(924,3449175),(926,3468379737511575207961),(928,732948758678933967724783665156),(929,1134987379439861884),(932,257520848090887012944982867976),(933,72544109425494189019381894),(934,1265581318641999894),(935,80273342496894),(937,12987016787982039588881),(938,1860056471602651158),(939,3449191),(940,3481959),(941,128452537793668148296753200),(943,37480722203628425615786028),(944,1085484071851622484),(946,131951194325124),(947,279803768797938281253037219872),(949,1966243),(951,3481969),(952,80273342496854),(953,38387564200849227957657625),(955,80273342496822),(956,1139534415280119956),(957,80273342496870),(958,684627416702812184),(959,309519165960660268824102510624),(960,851279296895164548),(961,4685981960310971154480),(962,1008886589873487968),(970,9445872508950462079133),(971,9334921801041160978591),(973,38388006751547118584045593),(976,117111478493332),(977,11806353092076257116189),(983,314470925933248780793347907609),(989,9445746396616225054880),(990,15570935971),(995,1085475274416783492),(996,139102449565760),(1003,314467903397302783790098489373),(1008,594257162724064806676216750104),(1009,792349633234360415119676465200),(1011,37782141889194051502317593),(1014,8855337954478413062225),(1015,106394327211814426788831264),(1021,4685981954812271992886),(1025,2515281262251981731508037960089628),(1026,572008833883758614),(1028,3579078225696647258134),(1031,117111478493331),(1037,1153054009248383129),(1038,38387453448309597328900127),(1042,64077754349465416191369241),(1044,65289115517646879346335877),(1045,139102449238040),(1046,60450940024156627608608793),(1048,10921089541962360733732),(1050,8301967165713808564359),(1051,139102449369128),(1052,38387564200831634563891248),(1053,119311306506312),(1054,1265581320789745686),(1056,1080969473349263401),(1058,815235655193903188),(1059,1135039063063666884),(1060,118761551700173),(1062,16912138293),(1063,8855446031521943199798),(1064,34154847921514998585786385),(1065,119302783565877),(1066,1139521218791415961),(1067,15053034108739421585474),(1068,38387453493361539474243616),(1069,99517144965267),(1071,138553028739144),(1075,1400633229484130312),(1082,4685896380920317272089),(1086,109958679560256),(1088,12416524340),(1089,1139529467276009625),(1092,314470925933343368480821796889),(1096,4685981958111276752966),(1101,972894630990520453),(1109,2150098843603716468584700197396484),(1113,959367887847719065),(1121,103367843486942513972305945),(1126,572004986129932319),(1128,7859069664260307075112),(1131,117110136406169),(1134,66196658576715274691739783),(1135,139104395993301),(1137,12987503176741796053024),(1139,9335052420825128099997),(1141,106389641527147772022104089),(1142,8302030245798761267240),(1149,68010268698602296885616785),(1164,15089828501747556081668),(1170,14130701413602044862537),(1180,4685981958111276752969),(1182,12618144956902162227225),(1184,1860056472676524126),(1188,139103321915555),(1189,11806479192864413949969),(1190,12618144960200965808201),(1192,2892057),(1194,6936804533563372576901),(1196,28412966809682178847457288),(1199,959372836119945369),(1200,106115020071065),(1201,3383639),(1202,131949919068214),(1204,31133308234815862091358230),(1205,3383607),(1206,18740379517029239962648584),(1208,2287643980713353723924),(1209,954848886466486293),(1210,1720444883153903647),(1212,1396185707164590121),(1213,421971238626495623837783361260723659489286),(1214,84628386433217747979804692),(1215,1720444884228038718),(1216,140754468872412),(1217,1265559328744988697),(1218,154487692648470),(1220,76472859994754359898685599),(1221,240188780329932554224498057238),(1222,3383679),(1223,689133764974657566),(1224,3800421130838347161622),(1225,9445746389468392448153),(1228,101709120864280),(1229,10330505479785952755729),(1230,815235655193903190),(1231,1067469668241768532),(1232,141304223498304),(1233,141295566454848),(1234,68010047175512486482985096),(1235,65289115531152180200521864),(1237,3468379716618840883220),(1238,119307279958088),(1239,119302649348120),(1240,689131017068421206),(1242,65289115463598185789964424),(1243,990910679572979865),(1244,35893212823726174147578571369611313284),(1245,1153040265353035945),(1246,77378373727307818400473245),(1247,139103322153148),(1248,9445872504552818409685),(1249,86867257270295),(1250,141295700901952),(1251,9445777919610364362792),(1252,869283249036984350),(1253,8006643616846426308648),(1255,4685968444013859799072),(1256,38387564200849228897583136),(1257,14130714927699797540944),(1258,756683909819277361),(1259,8560262144832222838920),(1260,129755862565033),(1261,3579091739247999762464),(1262,3514721),(1264,1445708813008764960),(1265,123709353918621),(1266,101715093651496),(1267,1720444882952658999),(1269,12987070831177568067609),(1270,72543519129699226429751440),(1271,2629943),(1272,176475777458214),(1273,4685765758937796493344),(1274,1153054010053828792),(1275,833251703238492188),(1276,689132662241525788),(1277,4685909891718998056985),(1278,1139543211171651741),(1280,314470926191642825358326612016),(1281,1396163716931985415),(1282,77380144799410671112683673),(1283,6198795141428650868776),(1284,7379386762146062336052),(1287,689132662241542196),(1288,1153060609002799292),(1289,689132665060360244),(1291,255041944922837301300241268744),(1292,8855126288044705611828),(1293,34155954825249611298553864),(1294,262470492037476332793191841836),(1296,31435871731111196889497625),(1297,1153060607593291957),(1298,140751784026265),(1299,7416460411876467294361),(1300,1135012671898640540),(1301,1139529467276009620),(1302,6198831172421740118044),(1303,1139531116745236676),(1304,8560262140434176327816),(1305,3416373),(1306,1153049061446033561),(1307,119307279974472),(1309,1153060607123431581),(1310,1139527816062607517),(1311,4685864843627156733983),(1312,16912269365),(1314,594276508710383447080162173040),(1316,1139534413736353945),(1317,3383655),(1318,9335097453522061697177),(1319,314470925970277389024216031263),(1320,77378373745326614956466321),(1322,194070111248406),(1325,77380587377133459179020441),(1327,118761551634580),(1328,990910679572783257),(1331,139103321989277),(1332,761192459464155222),(1333,954864831465685016),(1334,101708449873944),(1335,138548666081304),(1336,1396185707835744294),(1337,4685765761687045324832),(1338,702591232240721941),(1339,29319919505384022590332953),(1340,14905541226988472623148),(1342,127557644656804),(1343,70125113957525223174881425),(1344,14295834772),(1345,38387453349227657217417241),(1346,38386604753960420403027993),(1348,990910679572783251),(1349,3449161),(1350,257520848017045989606123896840),(1351,257520848090832965900962103304),(1352,8301904132363133386909),(1353,633893309312758013987875209375),(1354,900803498021822473),(1356,1135039063063625924),(1357,1139514621721690274),(1358,10957874947021486030896),(1360,18135842811238431282331656),(1361,279803768724151304956923813910),(1362,139103791849673),(1363,1139543212446916821),(1365,1860056471401144375),(1367,1724931989905834064),(1368,3514711),(1371,572008834085085222),(1372,116558434115608),(1373,572010482681298975),(1374,38387195193896964582727702),(1375,1589806406750928928),(1381,1139543211171455129),(1382,257515709381291302889053274120),(1383,257515709381291294091886379016),(1385,1153038615548600473),(1386,633898145016036472503902929055),(1387,1153038616085594281),(1388,38387564205356124442247190),(1389,981901280825409620),(1390,15975348768584749072392),(1392,9445872500151751557277),(1395,633893309312739995191319216287),(1396,648587622084124745),(1397,3023201),(1398,279807093712985204193264795680),(1399,141295700902000),(1402,119309629563028),(1403,2695449),(1404,1481701871268823048),(1405,1139543211977023664),(1406,900799097895395409),(1407,6973441252752705765408),(1408,170434436194342),(1409,116561655799977),(1410,756683907134595081),(1411,29319845686869884097691656),(1414,864776896871931929),(1415,4685896368825488080928),(1419,1445712111543705673),(1421,84628017435291377369079833),(1423,693297202197227846362175053846),(1424,648565628093014025),(1425,5829743137776980123686),(1426,10330424401798990340103),(1427,14765695177),(1428,2629913),(1430,71939277558301698305409158),(1431,2109586024527819312467904303407112),(1432,1062977070039736526),(1433,10330505473189352775685),(1434,314466089639660982975106039816),(1435,15200680120022714261529),(1438,19647258394216945212899336),(1439,8215069155850157857294708054753286),(1440,138551350526005),(1442,31435871731111196889522201),(1443,990910679572709509),(1444,3468379737512246435871),(1445,120960776315081),(1446,92365487071272),(1447,279805582297442755326731616278),(1448,1139516821281816738),(1451,4868332964281059952614886513688712),(1453,69824827285535),(1454,14228111413),(1455,14227783733),(1456,1153049062251241625),(1459,534845713462633787400818851856),(1461,68009493773195773224362132),(1462,905316444572688532),(1463,11806353092076122742801),(1466,16912465973),(1469,12987070831176427577376),(1470,139101174407316),(1471,13614165527149926465544),(1472,11806479192864883712025),(1474,1720444882482896927),(1475,1337586683192967176),(1476,279796513545776008663348224020),(1477,89464347903039054343880729),(1480,103367843513964111937658905),(1481,633883637795502616463772221585),(1485,9445872495204888936629),(1486,1720444884228038750),(1487,11437553330685045162015),(1489,16980517052),(1490,9335065931074456166606),(1492,828759099802173604),(1493,10330361346456203501573),(1494,15636955190),(1495,15838257189),(1497,10330613552982870097937),(1498,120960574890180),(1499,99136086640987943144554504),(1500,9445746396616224022561),(1501,172884213875445638383925584918761343156265),(1506,68010305438936717872816274),(1507,77379554463064067738771616),(1508,77380587521266241387438240),(1509,76472860125378542650794137),(1511,77378373727310567179542673),(1512,138554102481008),(1513,77380144799411771631329440),(1514,1049455268926750792),(1515,1049457474728665236),(1516,131954817966121),(1518,7969822190145161576581),(1519,9334881263145278742681),(1521,9445872497404113436834),(1522,131954818482281),(1523,38386604821521011883319304),(1525,140754468872380),(1526,1080980467325198420),(1527,1080973869248733255),(1528,77380587521267891392741535),(1529,633893310161393813069164175510),(1530,972894630655205529),(1531,959367887847760019),(1532,1080943083862237225),(1533,3800421132487614603289),(1534,9335137974922786513058),(1536,1080950779504418839),(1537,10330415394599735599109),(1540,1445725306757038142),(1541,702645111599407137),(1542,314470925933248783541657018376),(1543,10604437637),(1544,8818588621107931717828),(1550,1080943082251624489),(1552,12986944719391476154397),(1553,70125667463443971799810184),(1555,7969952807728964640901),(1556,77380144848956864553672879),(1559,132506252288184),(1560,1134992872366907446),(1561,1134992874849968189),(1562,9298059818841827450941),(1563,1153060609002840277),(1566,1139516820946329748),(1567,14647012062339038109700),(1568,7822131125818600448055),(1569,1720444883154198590),(1570,123314603042287727034376258),(1572,18777455051249496808386898365258080264),(1573,11806425149670160670752),(1574,1139527817203261593),(1576,4685909895569302077472),(1577,1396149973036507155),(1578,14093884489946423025695),(1579,8264843959344669401113),(1580,567493688914419737),(1581,2398355985748178763798),(1582,65289669037080275546341511),(1584,1139529467276206237),(1585,7047228246642347704352),(1586,990910679572979845),(1587,14942159953224739758086),(1588,314467903397401870129397424169),(1589,900767759061950487),(1590,119860593524862),(1591,120960574890137),(1593,10330505466592283009046),(1595,1396185707164459033),(1597,176480139853886),(1599,210015244132399),(1600,1139543211976859805),(1601,1000352269977598010409483690016),(1603,140750978621593),(1604,12987016787980898795549),(1605,210015244607582),(1607,108312969494662),(1608,99135754568056224505602065),(1609,10920940888539839766533),(1612,2292169806059659504054935750869000),(1615,72845418376549429549342860),(1617,8043721778971679006760),(1618,119860593524822),(1619,257520848090832965900827885576),(1620,257511175503540295367743766536),(1621,972894630990749843),(1622,1724914395572043808),(1624,19647332235236435579535368),(1626,38387453479834795660148768),(1628,981899631221940350),(1629,257515709381282286892631638024),(1631,210022760964190),(1633,4685909874125201203225),(1634,1396172513025007638),(1635,15237582624166085664855),(1636,4685909879623765975069),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1640,257506036793998641153001570312),(1643,77378373745326615895974033),(1644,11806208975238779346969),(1647,633889380303826250389373829136),(1649,1396163716931960851),(1651,255035295425001063863829135382),(1652,8276094662233603991441753449431069),(1653,972894630655205523),(1655,14093884491596093415511),(1658,84628017354219986402648089),(1659,53198639737299335484866695),(1661,16980517084),(1662,15089733919008555704326),(1663,1396172513696210991),(1664,421967749342159459622661945971799740268548),(1669,6198795139233184546856),(1671,12986944728737324933137),(1673,77379554463060768935116959),(1674,139104395993308),(1675,1085491220154228896),(1678,139104395731132),(1679,3579091739247999451158),(1680,31133418946815949248471072),(1682,65288783476248604302254213),(1683,1860043277261791305),(1684,7342560826347343609896),(1685,38387564200847577482453033),(1686,4381456087104005929588244874403880),(1688,7969822189595405721735),(1689,14093884491596093440062),(1690,115457101755155197662339103),(1691,3763572688033721802774),(1692,279807698175895011505704534033),(1693,1139529465934053557),(1694,8560262142083443753095),(1696,38387564200847579160322110),(1700,123709823819977),(1701,314470925933311835585707712529),(1702,227054990180374),(1706,4612122917624860639254),(1708,1085487370991116421),(1709,1540278906014588953),(1711,8560118008751278293128),(1712,139103322153108),(1714,869283245211238424),(1717,120960776315013),(1718,11437553330685716389913),(1719,38386973688830349721944086),(1721,1720444884026613847),(1722,139102986444981),(1723,9482765983353985802388),(1725,702640713217089569),(1726,10330568523584068886553),(1727,65287861030954679141466247),(1729,92363339325480),(1731,990911779286196430),(1733,12986944728737324982289),(1734,77380144799411771899814089),(1736,119311306506264),(1737,1540282755445891091),(1739,3579082729297818148893),(1742,138549739823144),(1744,1013430876733087897),(1745,111225344864155832655675433),(1750,10603995231),(1755,12986944728737795022865),(1756,127558449897625),(1757,140752589496504),(1758,11363487112520941248532),(1759,65289115463598185789964436),(1760,1157541659983642677),(1761,959372835650085017),(1763,1139514613868970012),(1765,139104396050596),(1767,711654512695975969),(1769,4686035998006323879967),(1771,139102986444988),(1772,38387564200831634563891241),(1773,9335065917328211648672),(1776,1337629569448730662),(1778,140751985451177),(1780,31133418915280303409061913),(1781,7464481374806913532116191987441712),(1783,255041944922882352690147565590),(1785,117111143178393),(1786,13208440776058102145062),(1792,1337638912679927846),(1793,1153060608667295957),(1796,1400679964231917606),(1798,1585320401457225760),(1800,1335350),(1802,1139534415280120009),(1803,139103322153161),(1804,1157541660789178452),(1805,132504641609881),(1806,1080983215097413656),(1808,8276094660117651752209828521984032),(1810,119302783664152),(1812,111225344864159682557190192),(1813,14093884489946423287870),(1818,1335320),(1821,864795044384989340),(1823,1720444884026351671),(1824,1139516819536814132),(1827,1139532214914490532),(1829,959370087072440473),(1830,725163654659670032),(1831,1540282755446136851),(1832,7969822190145161552008),(1835,14905446628856175190060),(1836,2292093038966997062968499383730193),(1840,255034388472318876668064350216),(1846,101167217795220),(1847,7969822190145161560087),(1849,123708548587689),(1850,981897982156013608),(1860,9445872497402972487837),(1863,55617081744409742328144007),(1868,8892159402627806052488),(1871,1139543211372904617),(1875,1153045213155360937),(1879,1544804498760589406),(1882,3579082729298489434143),(1884,139104395534500),(1888,716156463525953590),(1889,1085495068646375608),(1892,55617266207344130883035289),(1894,1157564208025936036),(1903,34155954870289456265691158),(1905,76171182117822646281805988),(1906,633901771793495316391427047583),(1909,8560262138234817020038),(1912,11879637126),(1913,8560118005452407636102),(1914,1589827299619561545),(1916,4685981958111478079561),(1917,12987016787981905428497),(1918,38387564232378275183968294),(1921,77379812753509346599960728),(1924,11806425167262682431505),(1926,837766848812695697),(1927,4169401061503622692881),(1931,1950128462002315286),(1932,9445746397715199426713),(1937,140750978744473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c141668c0d10f5 0x209c1b989bd0f32 0x19f4143887710e2 0x165600e820886db) (w 0x1ac447684a5163d 0x35343f2858b0b1e 0x7cc090836d07ca 0x21c443084e90806)) (q (w 0x1654435867d10f6 0x39421b6c28710ee 0x129441a84c30112 0x16d62c5858f11da) (w 0x16d22e8c8ed1b0d 0x17443dd855d0a5a 0xa141b687bf184e 0x21dc2ca886b09d2))) (q (q (w 0x104c0f9867d050e 0x162c2958d9c86db 0x16541f2887a8b2b 0xce400a84e109d2) (w 0xa1c43b887106da 0xdb643681f30cfa 0xf963df89991e45 0x21e431a84c90029)) (q (w 0x19f41b68869106e 0xa145e38e748993 0x21a42798d130992 0xdb633e81f306da) (w 0x201c43d8b5b10d9 0x21e21b6c86106da 0x24e443444c9906e 0x21a427684d689c3)))) (q (q (q (w 0x16d65578b9c8b2b 0x16542e8cef910d9 0x21dc1b6886f10e2 0xce42064595850e) (w 0x21bc2e888708673 0x1036143887706da 0x21b4276801d10d5 0x165443c840d10d2)) (q (w 0x289400a440d90f6 0x17ee31a87bf0b2b 0x16d230fce4b0029 0x21dc438849b169a) (w 0x21ec1b6886f050e 0x41c69480288c57 0x121c540849301ea 0x2d3477c85b510d2))) (q (q (w 0x21ec43b887110da 0x39d43cc80a30a0e 0xa1c29b85250c56 0x18cc435836d10de) (w 0x34b2014c5070372 0x26643cc8d3111a2 0x1f940e881d50f7e 0xdb443783b10052)) (q (w 0x6e4319886b081a 0x125468581588053 0x1f943cc85b501fa 0x7242a987bf1332) (w 0xa440381c50382 0x21dc43883b10a0e 0x10341b6886f050e 0x6e443d863310d6))))) (q (q (q (q (w 0x266407e85e28053 0x2a0443444938f7e 0x21dc438886d1df2 0x18cc1f8886a8b6b) (w 0x178c2e888688bc7 0x21bc43d887710e2 0x10c22e8c28706da 0x21a41fe806b1946)) (q (w 0x21b45a68ef91122 0x42439285d111ba 0x76c3cc85b5020e 0xec454484930262) (w 0xdb4437840d10e2 0x18cc435828710ee 0x10c601481b910f6 0x54c0ac802708f9))) (q (q (w 0x201c3cc8d3111a2 0x7040ea87bf1332 0xa421887e503a2 0xdb443783b10372) (w 0x9e319886b081a 0x1464014cb4d139d 0x21c42fc886f0fca 0x141c014443190f6)) (q (w 0x21ec43885f910de 0xa1c43b836d004e 0x21b41df86b08053 0x23a1dfc113027a) (w 0x126c3cc809b0756 0xebc4e88869090e 0x21c4413886d169a 0xdb4437828710ee)))) (q (q (q (w 0x21c42fc83bf10f6 0x1c9407e87bf0196 0x21bc43d85b5020e 0x9c21880291512) (w 0x21ac143887706da 0x2182014c40d0c66 0x1efc01488070552 0x9c21885b501fa)) (q (w 0x21bc319886b10f6 0x9e143887706da 0x21a2014c53518a9 0x21dc4388ef91696) (w 0x15340e889ce811f 0x14e43f283e5020f 0x3be4434808f0a0e 0xa1c43b83b10bf2))) (q (q (w 0x1034338836d10de 0x21e4436883710e2 0x1efa013c87b004e 0x23e0658a0712fa) (w 0xa1e1e88bfd0799 0x16241b6c3e90915 0x14b407e89cb07ee 0x1e643f287bf089e)) (q (w 0x6e40e381bf0386 0x520e1c86b10de 0x1c8c1b181c78212 0x21c21d5c8630c9a) (w 0xefe43d88770bf2 0x1c2c35a897d10c1 0x152c4f543e590da 0x1aec3288a1d0ea2)))))) (q (q (q (q (q (w 0x4841cb808f1012 0xedc1de82af10c2 0x1f94184851907ca 0xeac50381090f7e) (w 0x218c43988650196 0x54262886d004e 0xabe0908860811f 0x5a07cc50b01f1)) (q (w 0x3ad443043e58a96 0x21b2206c02710c6 0x3ec00a4431896e 0x21e4104824081f7) (w 0x15d422a808e8413 0x77428c863502fe 0x10c443583ab10c6 0x1acc35f80270196))) (q (q (w 0x4243f286bb0ea2 0x10c44358635002a 0x23c157813c811f 0x218c0ee80cb10da) (w 0x21e410487bf004e 0x42643a8860811f 0x8264388d2110d1 0x822120c5110819)) (q (w 0x72c30685070492 0x21ac2a7802710c6 0x443042098482 0x8243df86e30a32) (w 0x9c43181cb10ca 0x422000c8070c6a 0x218c43d8209969a 0x18343df886d004e)))) (q (q (q (w 0x14444358507011e 0x349423e424190f2 0x367400a89e502a6 0x23c436800109e2) (w 0x77c3cc81b910f2 0x9c43181dd0f7e 0x11f2124c87909ae 0x27940ac81530832)) (q (w 0x28b42788635081b 0x113e0ba886b0346 0xabc4368b4d1a3d 0x4218844f0f7e) (w 0x90443c808f10da 0x360c43140018492 0x31ec3d1408f804e 0x218c43d8b4d011e))) (q (q (w 0x439187e5004e 0xcdc00a4001804e 0x8961128014811f 0x52120c33f0029) (w 0xc7400a424992c2 0xc861908014863b 0x5219bc3710029 0x40c00a433f86fa)) (q (w 0xc8e19180148207 0x52192c3250029 0x3bc00a437192aa 0x3de07b801481df) (w 0x5207fc0ff0029 0xc6400a4317862e 0xcd619a80148633 0x5219dc33b0029))))) (q (q (q (q (w 0xc3c1c842298452 0xdde1bb801486fb 0x521bcc3790029 0x8c400a422b8456) (w 0xd2618783488463 0x52119c30f0465 0x26dc00a438d871a 0x10c634a80148723)) (q (w 0x521c4c3890029 0x2fd400a444f9736 0xa7e14f801488ab 0x5223eca9b0029) (w 0x318400a448b9726 0x142e61e80148927 0x52288ccab0029 0x2f3c00a453599be))) (q (q (w 0xa7614e80148b6b 0x522e8c72d0029 0x368400a45e39446 0x19465be80148c57) (w 0x5234ac8450029 0x216c00a46b59166 0x1c9657a80148dc7 0x52396cc810029)) (q (w 0x370c00a47c191ae 0x209e69280149013 0x5241aca3b0029 0xc3c71d483797ee) (w 0x216e6ed8014908b 0x52435ce6d0029 0x215400a487f9aea 0x2216764801490ab)))) (q (q (q (w 0x52016c02d0029 0x2c0c00a488797be 0x223651e80149117 0x52447ca490029) (w 0xadc00a4891946a 0x224e4af8014856f 0x520c3c1870029 0xc2c00a40c7818e)) (q (w 0x19fe33f80148617 0x523e3c30f0f8d 0xc3c0624215842a 0x8b61168014818b) (w 0x1e0244acdf30029 0xb6400a4781861e 0x225e675801485b3 0x5244ec9890029))) (q (q (w 0xc3c005474b8e96 0x22ce54880148017 0x52414c8290029 0xacc00a407380e6) (w 0x29e05380148567 0x520c5c18b0029 0x12400a48b5933a 0x88e11180148093)) (q (w 0x5204bc0970029 0xb1c00a4305860a 0x232e5138014858f 0x52468cd3b0029) (w 0x1a6400a41ad835a 0x235663280148d33 0x52187c30f0b05 0x19f478c4015845e))))))) (q (q (q (q (q (q (w 0x204c5ad8910845f 0x1bc45a45839206 0x2fca46bc15302ae 0x17c10748d99602) (w 0x149429b8542841f 0x246c16088f291bb 0x141c2d185c10b8e 0x244c18982190cae)) (q (w 0xd5431b89030a56 0x32441a586ea8583 0x5f41958257176e 0x1afc4b586d90e36) (w 0x50c35986b10d6e 0xfc447985bd00c6 0x244c0e882c107be 0x18dc15689030a56))) (q (q (w 0x210c48b835516a2 0xdac2838915047a 0x228c098871d0fea 0xd0c436853d0762) (w 0xab657c8bb682fb 0x25e445542c183a2 0xce4481434b865e 0x246c2dd8df48673)) (q (w 0x228c11e8d1d0b47 0x1d6448a834310da 0x378412a46b38dfe 0x246a375c5bb0bf2) (w 0x87c02b86eb1a3a 0x228c48f8915047a 0x1c6e1a1886d0a7a 0x245c1ae86b30695)))) (q (q (q (w 0xdac48a823d11a6 0x21b429e88a3123e 0xd2a1aec71b0686 0x1d6438187891c7e) (w 0x16ec2fc85af0eba 0x247c38d8beb1236 0x1fd438e836b02fa 0x14f409888d3122e)) (q (w 0xd0c43688a3047a 0xce20bec671122a 0xe1c338865d0a72 0x1c742d389028673) (w 0xb5c02b834a8b5f 0x25ea359c25304aa 0xd541ae471b874a 0x5f44c085a286bb))) (q (q (w 0x1bfc51987590672 0x21b4451823d0df6 0x247c33889150686 0x1c741ae831282fb) (w 0x25ec09883390fea 0x45448f832b074a 0xcbc08e88d3122e 0x21b411e853d02fa)) (q (w 0xce645189150686 0xe402285bb0d65 0x25ec19c86f30db2 0xcbc1d28115023a) (w 0x245c48f817d0656 0x228c11e853d11a6 0x213448a834310da 0x219c197417d8a7a))))) (q (q (q (q (w 0xcac1d2834a8673 0x38241a5c21f0436 0x234c48b891f0bf2 0xd7648a85bb047a) (w 0x21322d1c6711099 0xd74359c91b058a 0x93c359435d849e 0x294459086ea8df7)) (q (w 0xa4189881506aa 0x247c2d385f90e3a 0x245411e81311086 0x164c48986710df6) (w 0xd7431b890302fa 0x19c42d7435d909a 0x2bac3f745af923a 0x141c52881d10c2a))) (q (q (w 0x197440a87f50bbe 0x17e43b985a70cb6 0x16bc1898355123e 0x244c47984950b72) (w 0x2474338859315ae 0x210c31b89030c6a 0x21b40be89150262 0x2d42375c60f06ba)) (q (w 0xb0432e804d1abe 0x17242cf83df0996 0x164c48986711bca 0xd74436817d1086) (w 0x24542dc86eb0432 0x11a40d488148583 0x210c4818de509f6 0x247c338817d0262)))) (q (q (q (w 0x15cc148844c8353 0x185430e8e3f1842 0x26343b7809513ba 0x12540e8896b1496) (w 0x244c37786f30dea 0x234c48b85930582 0x247c2fc85b902fa 0xd2c01c4291922a)) (q (w 0x1bbc379896b0db2 0x234c48b823d06ba 0x16e46fa42c1922a 0x1bbc48a8a4b11e6) (w 0x83c3d4444d923e 0x11941e887f503de 0x113448d867b0602 0x5f4421832b072a))) (q (q (w 0x1ae447982c110da 0x25ac63b88150dea 0x2a82226c91f0dde 0x9a40268219083a) (w 0x2cc5a8441d84de 0x25ac19583950796 0x7bc3d4820f0d62 0x74420e823506f6)) (q (w 0x18d448e84691226 0x5f433d83011086 0x247c160886d0b9e 0x4c438e87f511e6) (w 0x1c541d482f08167 0x1fd438e80b3102a 0x12ba059c91f0262 0x5d409f86ad009a)))))) (q (q (q (q (q (w 0x13a41548912841f 0x1ae410780df1206 0x1c543258c770e02 0x14fc2e78301102a) (w 0x104c16080b310da 0x210c48d80450cf6 0x16ba059c91f02fa 0x37e06f81310c6a)) (q (w 0x1934307853704f9 0x2cc123820f964e 0x9f4321891c84fb 0x1bc41ae427d82fa) (w 0xa8c3d4886d1766 0x244c014881506e6 0x210c13e863b09e6 0x245405985f902fa))) (q (q (w 0x205206fc0df123e 0x2cc48f89150af6 0x9f42d182a284fb 0x37c47982c110da) (w 0x37e48f817d1086 0x6a213ec64d1099 0x299c3fa85931ce6 0x36ec22642a382fa)) (q (w 0xa8c436823d06ba 0x5f448a827d123a 0xb5c02b8d0084fb 0x38fc1298255022a) (w 0x1b6404a834b065e 0x1bcc4b58a4b131a 0x8f41ae85bb0dde 0x2cc2fc88d3122e)))) (q (q (q (w 0x6a204ac91f122a 0x1c743fa88f30522 0x2cc04a886d01be 0x214c4dd40b38262) (w 0x21b42d1817d0826 0x18d448e80b3012a 0x97c6118522812b 0xfc40b58bb50d8a)) (q (w 0xb4c4f940b38b8e 0x2cc5af40df8486 0x214c2e3860f0c96 0x2ce4798635123a) (w 0x2ce05983b510d9 0x151424389d31a65 0x5ae2fc858b0b22 0x5ac0c68a830fe9))) (q (q (w 0x13a41aa86590bbe 0xe7c2fc8d61137e 0x22ec31a891d0a56 0x19bc4898b5f0b72) (w 0x6a631a891d1226 0x36c02c83e30559 0x314c71f8d01143a 0x15442dc896b131a)) (q (w 0x17e424a86190a92 0x185425f885680b3 0x1d143b483b711d6 0xb6c2a880590e0e) (w 0x77406f85810c32 0x12541cf85f90b72 0x13a404a888a80b3 0x17246f288a30d4a))))) (q (q (q (q (w 0x205206dce730ace 0x245206fc813003a 0x12a2121c907003a 0xddc1914253893a) (w 0x10dc021874a8523 0x1672021c897085e 0x13ac27242a38666 0xab61ad85c48553)) (q (w 0x2d1a178c23d14e5 0x33407343238202 0xd2e02288c4819b 0xa2a141c2dd0505) (w 0xb121adc4f70482 0xc921adc35b08e6 0x241a19dc0ff0676 0x1a540a9435d973a))) (q (q (w 0xdee14e84fd0a42 0x54a1f1c08f03d6 0x4ea20ec3451c4a 0x32c190413b803a) (w 0x55c07689b0889b 0xd8462d447382a6 0x83c338891c8953 0x104c1a1804515ae)) (q (w 0x25fc48a420f9206 0xe7c1db8707131a 0x12bc67d891a895f 0x247c62687cf03ba) (w 0x22ec03e89130a72 0x240c20988a3041e 0xac1528232841f 0x12be2cf859b09aa)))) (q (q (q (w 0xd8c1b086cf1239 0x5f41a287ce8997 0x148644988ba89ab 0x141c28c862b1225) (w 0x209c05a898e8a7f 0x23c0988201083a 0xf1c01f89b8816b 0x246c24a80b507f2)) (q (w 0x165433e867b1226 0x4c429f8d91112a 0x20240478103098a 0x24741bf87f5123e) (w 0x22ec29088f304ba 0x10da05ac1030f42 0x2b5220ec5c31ab2 0xa1e33a82870f2e))) (q (q (w 0x22d2290c2410641 0x148229fc10116be 0x240c31b85498462 0x18d42a4457b9ac2) (w 0xc29f857b123a 0x1874243822e8007 0x1b744a087750a8a 0x269402682570da6)) (q (w 0xf4440a898f059a 0x13dc35083950752 0x19f426a82050006 0x8f409886a50b6e) (w 0x17e443685671146 0xa2c48f891b122a 0x247a001c4f709aa 0x246c5ec822f8bda)))))))) (q (q (q (q (q (q (q (w 0x8f427b828b1b76 0x8ba29fc9151146 0x8f4162891b0b76 0x904426891510da) (w 0x22ec43688a30a7e 0x17e414d88a2845f 0x19e448f891b0b76 0x21b400188bb045e)) (q (w 0x29a42184003922a 0x2474117c6350dc6 0xd1c2e4864b0cde 0x8ba001c4f70006) (w 0x18cc712422f8c9a 0x14fe5eb85208863 0x4c46c8810316c2 0x321c31a888b0a93))) (q (q (w 0x1a6a117c22f0af7 0x13141a38e9f09f2 0x17161cf86828b5f 0x24540eb8619923e) (w 0x1fd411588868c3b 0xd1c51b861d0c57 0xc48985af1236 0xdc44c781528c87)) (q (w 0x6e40e5838d01f6 0x245430e85c50fea 0x16bc48d80031226 0xdc61a38643123e) (w 0xdc61b8885511e5 0x244c1b885130c55 0x22ec31b83470006 0x1dc21b8c22f123a)))) (q (q (q (w 0x34c472881590202 0x16022d7c07f03d2 0x11ca2c0c2e303be 0x1fd478b81f50226) (w 0x205469a8cc90f1a 0x244c2c087a90b5e 0x247c2fc839f0006 0x2b2c48d85b9068e)) (q (w 0x3a3a239c915123a 0x16bc174812f0456 0x40c41b8a6902aa 0x235432a833a825f) (w 0x82c0d1898f0452 0x29a40ac8155025e 0x40c2a48837018e 0xc4218473111a))) (q (q (w 0xdc471289031176 0x8bc48e83470262 0x23cc2e98a4c818f 0x24741b88903018e) (w 0x1962063c8a3045e 0x1fd42ef81c111c6 0x1dbc4ee8a5b0c2a 0x28043c4878b059a)) (q (w 0x16e42fc84951a66 0x321c4798347122a 0xea400189131b5a 0x31c3388417102a) (w 0x4be48f88a31086 0x4bc48d8acb0d35 0x31c097c671190e 0x82c2bd891c8417))))) (q (q (q (q (w 0x29a40788246845f 0xd1c4da824782a6 0x18ec105891d018e 0x614779433b845e) (w 0x4ac4c7812d14d2 0x31c1a381a30676 0x61611786390c76 0x55a19dcc0f17b9)) (q (w 0x362c3d44247848e 0x2774042807f11e6 0x228c40a89750f16 0x244c48f81851b5a) (w 0x7246b743718006 0xbfc1a987a902b6 0x9bc31f83c1078a 0xdc47288771008e))) (q (q (w 0x205419d82470226 0x8bc31d8639030a 0xc489820b123a 0x228c48f80c7068e) (w 0x88c24d891a82b7 0x5a628c863502d2 0x20540b4812f1239 0x8040f587f50f52)) (q (w 0x228c0ad81b903ee 0xc48980c7123e 0x62c2f4830e818f 0x2802097c671018e) (w 0x16ec2fc849b05c2 0x1a6c6c8864a82b7 0x16c20b4c66d0b82 0x246c09788bb13e2)))) (q (q (q (w 0x8f4001891302b6 0x56e48a80c710da 0x5a6336881b02d1 0x5dc664891b0482) (w 0x8040fa88bb0fea 0x4c41d4815b0f52 0x154c063886d122a 0x56e45180031226)) (q (w 0x247a0c2c2e10265 0x246a0adc91d02b6 0xaec2b88497015a 0x8043fa87a90a32) (w 0x68c6d681b903ee 0x228c4ba878b13ba 0xc489891f02b6 0x1ea40fa87308347))) (q (q (w 0x68c45d85b114e6 0x8f44ba878d0e22 0x24540ad891f1146 0x31c43680031226) (w 0x146477d415b8372 0xb74122870f13ba 0x8f437e85b08347 0xc48989151146)) (q (w 0x31c43681e90f52 0x56c40a81eb1176 0xb1448d415b923e 0x228c11e891f0bda) (w 0x2134063886d122a 0x7242dd86b28393 0x726063886d122a 0x90409881691239)))))) (q (q (q (q (q (w 0x12120b4c91b0392 0x327c25380a50c16 0x2242078ca50032 0xe2429b819507fe) (w 0x54c0ac803f06ee 0x389430f83e909a6 0xc09888431206 0x3ec120815b018e)) (q (w 0x5a448d81c90c66 0xbc445140a58826 0x1fd439881d7123e 0xc4898915014a) (w 0x5a41d880c710da 0x25d411e84c6814b 0x44c4c788a30746 0x28dc46b829d123e))) (q (q (w 0x244c48a80a511e6 0x56c063886d0006 0x228a052c1c90482 0xa74089898f015e) (w 0x24544798a3711ae 0x244c0e4824102b6 0x21b405282df0006 0x72c19440af818e)) (q (w 0x1fd20b4c113131e 0x13407d8ca903ae 0x9040ad815702a6 0xc48985bb0392) (w 0x21b411e80a505be 0x5a20cac0c7122a 0x56c0ca81ad0676 0x244c30781c90482)))) (q (q (q (w 0x8f405282df0006 0x31c451891510da 0xd544f78b6e82d3 0xc7c3d48113065e) (w 0x56c07f882717ba 0xc48981c90482 0x31c48a886d047a 0x35ec0d187a8832b)) (q (w 0x22d407d80670fea 0x6544c7815702a6 0xc4898169073a 0x2940e4824102b6) (w 0x10c406388a310da 0x186448a41698262 0xc48988a3014a 0x244c0eb8513015e))) (q (q (w 0x29c448f40af8006 0x86409486d312d6 0x2940e48241110e 0x21b411e8169123a) (w 0x29606388a3122a 0x16540818d770c3d 0x1fd405789031c4a 0x9040b4891d014a)) (q (w 0xa22052c1310392 0xf4c14f82bd04f6 0x25c0c5825d0092 0x31c42186510ce2) (w 0x29445d84d502b6 0x2be1708d388093 0x148401285c70111 0x963258159007e))))) (q (q (q (q (w 0x247431980b51205 0x18d4024c0a50092 0x2d4097891c816b 0x5c2097c0a51176) (w 0xafc07881af1382 0x263c5a8837502a6 0xea41e883cd102a 0x246c2fc8295072a)) (q (w 0x309c45185b7025e 0x2d448e867107aa 0x210c4818e25123e 0x31c43689150262) (w 0x29445d84d502b6 0x126024863702ea 0x205411e8abb123d 0x210c48d84651146))) (q (q (w 0x21b40018913122a 0x29445d84d5018e 0x247a05ac0490fea 0x244c42189bd1646) (w 0x29445d84d50006 0x21b411e80490fea 0x2b72097c0c7122a 0x38a43d4877500c2)) (q (w 0x3c8c40a88f306e6 0x210c2fc82950752 0x22ec26a80031226 0x16ec02487f5014a) (w 0x2454436823d016a 0x247c09782cd018e 0x92405288bb0b46 0x22ec02487f51146)))) (q (q (q (w 0xb044364049814a 0x19fa052c0451146 0x132c45d40b583e6 0x4be1d48294818f) (w 0x2a620adc4a118b9 0xfc421284750a46 0x1bc20a8c6f08b6 0x13bc44d880f0eca)) (q (w 0x171c21b416987e2 0x203c3b2806f02d2 0x5a6277889b07e2 0x10dc217806f07b9) (w 0x10cc04287c68317 0x115440785a107ba 0x170c277889b07e2 0x189c74c419582d2))) (q (q (w 0x11542578c87068e 0x1684407889b0316 0x13bc03784330096 0x6541f881690b86) (w 0x15042f48b3080df 0x188c12f8ad682d3 0xfc42e189d914fa 0x12e452f8023010e)) (q (w 0x1bc1f88433085e 0x2c4317418b8b86 0x8c52f40b18b1e 0x104c03e84ae8047) (w 0x18a20cac5c307e2 0x65422c85e90cda 0x3bac208842708fe 0x62e2e183f10316))))))) (q (q (q (q (q (q (w 0x1bc0c5800b14bd 0x7ea005c3f109a2 0x27d20c5c00f093e 0x12e4311808704be) (w 0x10cc2178a7d0b36 0x168452f80f507ba 0x14dc292818b00de 0xfc42e1800b1696)) (q (w 0x3d4011841c81eb 0xfc40058b4b0a4a 0x2c0e38a5e8017 0x134425a81688047) (w 0xf7421e8443085e 0x2c44b85c30b42 0x34f2011c02307e2 0xfc4011818b0956))) (q (q (w 0x8e2e1800b056e 0x3d64e187151145 0x166c18c862313e9 0x112452f8d3d14fa) (w 0x2c44b82b70046 0x2e2e183f10b42 0x8e32a8c2908f9 0x56a005c4ed0015)) (q (w 0x1b9c674406b80d6 0x5ec00d831282b7 0x147200dc6bf1466 0x2ac4706878b1ae6) (w 0x1cd426f8d1f0e8a 0x5a676f854d0bf2 0x21a44f281e906f5 0x1e641b089af0f7e)))) (q (q (q (w 0x3c241db85dd075e 0x13144308d8310f6 0x9c43181d710e2 0xd640ad417b8c1e) (w 0xedc14782d313ba 0x5e41d1881d0f16 0x2194439887b0bf2 0x9c43181d710e2)) (q (w 0x36da0bcc8070a9e 0x71c272418b892e 0x2a0c31a87e5032b 0x9c43187bf10c2) (w 0x68e43885f909d2 0x7b431a81030819 0x18320d1c1a309d2 0x2bdc08241ad8206))) (q (q (w 0x134c1ef80cb0836 0x1e64582840309a2 0x7c424388690f7e 0x162c2c38d8d03da) (w 0x21b4013886310e2 0x2182082c67909d2 0x7c43df82af011a 0x14b4251858f03da)) (q (w 0x21dc33c810511da 0x21b401388630346 0xd8c0ca408d89d2 0x9c431808d0e46) (w 0x23643d864d09d2 0x1e644348d4b10f5 0x7c412989d50f7e 0x162c2c3887703da))))) (q (q (q (q (w 0x19bc2958181020a 0x218c438808d000a 0x236274886d004e 0x12942018b05159d) (w 0x94c73a886917ca 0x6042c384871092 0x46c27488710cde 0x416046880710da)) (q (w 0xd63cc8b050069 0x1f94430839d0fcd 0x2f94201803503fa 0x9c431887110d2) (w 0x21dc436811b0372 0xcf443d403590f2 0x218c43888fb0e46 0x28fc43d41a3804e))) (q (q (w 0x41401a81a313aa 0x21b4013886310ee 0x6e4046880709d2 0x36341a6887a806b) (w 0x9c43180350cf2 0xd6046880710da 0x4161ce81250951 0x6b40fc87e510c2)) (q (w 0x218c0dc80350f7e 0x234403886d004e 0x1c8c258836c806b 0x20741db89d50756) (w 0x1e3438883a309d2 0x218c43c886d170a 0x21ec43b81c3004e 0x162c3378679077e)))) (q (q (q (w 0x218c26280350b12 0x201c2748567004e 0xe8c6564035811a 0x1c8c43d81a3970a) (w 0x14b43f281bf10da 0xd4295802710c6 0x21b201ac08d100e 0x23601388630412)) (q (w 0x1e34388817b02f1 0x21ec43688711a66 0x360c01a886f169a 0x16520bcc02710c6) (w 0x5e443b866d058a 0x443d808d0f7e 0x33ea046c03510de 0x13c453041798a72))) (q (q (w 0x2343f2817b8a72 0x23601a886f0002 0x218404685dd0f7d 0x21b4013886310e2) (w 0xd601a886f10f6 0x1efc43d888910c1 0x9c431887100de 0x23601a854510da)) (q (w 0x6b63c387570b59 0x218c43d8d831a81 0x21a401a8545004e 0x236438886d011a) (w 0x3cc23b84810c51 0xd42e085e91302 0x23604688770cda 0x21b4013810910c5)))))) (q (q (q (q (q (w 0x17ec01a854510f6 0x3522079c08d10f2 0x443780f30af2 0x21dc2708035011a) (w 0x21bc079867910f6 0xd42a2808d0002 0x135c000c87110da 0xd400084c8806b)) (q (w 0xd60b780be8003 0x247c00e8e171221 0x34ac2db89c6811b 0x19dc1d8890702d6) (w 0x7400140f3840a 0x177c1d480f28213 0x94c5f8865901be 0x28142c885450696))) (q (q (w 0x104c33b83b11796 0x42410284f5011a 0x16141a540f380de 0x15141d4812506b6) (w 0x12744c9858f01be 0x240c48380f30c12 0x104c33b83b100de 0x42410284f5011a)) (q (w 0x344c5e4854281e7 0xea43dc8d6517e2 0x16ec30785f9052a 0x1f401380450fa6) (w 0x159c079882b09ce 0x3ce04684130cee 0x7cc5f88d1315b5 0x171c1d48813154a)))) (q (q (q (w 0x241c5f685bb052a 0x9c0468677003a 0x11430784f300fa 0x3cc33b827d0826) (w 0x385c33b84f3030e 0x19741e18592804f 0x13a433b852b0f76 0x204a079c82b011b)) (q (w 0xe541d4870311b2 0x8f423582950eba 0x24442fc8de50002 0x100c1ad85b7121a) (w 0x23c44838db909ee 0x3cc10281090092 0x3ce04680270cee 0x11a44888b5b01bd))) (q (q (w 0x25400e8bfb0002 0x23401386171292 0x2fec478416f81e6 0xd0c00e80010387) (w 0x234013816f09aa 0x18dc48340f381e6 0x11a2046c08d01e6 0x2a1448840f38686)) (q (w 0x7441580df0baa 0x36c274846914ce 0x36e45f28de50686 0x1dac2db80270cee) (w 0x36c46f869a81b7 0x182468a40db804e 0x9f43e7416f803a 0x23433b816f0006))))) (q (q (q (q (w 0x5be2748ba48007 0x5ba0e4c4d50b25 0x18820b7c08d087e 0x1f4a0fbc9ab0846) (w 0x121c0fb87cb12d2 0x151400083df034a 0xf0c28f82850b22 0x13a40c080cb0686)) (q (w 0x169c32e8d610b26 0x19dc0e4816f0a86 0xc06d808d004e 0x7413e416f8a56) (w 0x6060b7882b0cee 0x24445ad80f31025 0x23c44838bfb0002 0x5bc41581811206))) (q (q (w 0x3ce001876b004e 0x3cc08486090e25 0xbb40d54181811a 0x24442f884c102d6) (w 0x16441a2890d0ed6 0x19642ef820509ee 0x241c33b81090c12 0xc06d808d004e)) (q (w 0x6041ba80f30212 0x1de4078809c81b7 0x1304153854305da 0x13ac2c883231092) (w 0xdd41c38b5101b6 0x81408486090302 0x234001876b01e6 0x160a046c0270cee)))) (q (q (q (w 0x23c44e850b0206 0x27604681091c82 0x21fa06dc4991435 0x36c48685770afe) (w 0x216c10387a70a0a 0x241c0908bfb0002 0x2743e6808d1206 0x178a079c02711e2)) (q (w 0x23433b80f30a56 0xea40318e6081e7 0x23cc445891f0002 0x6ec07a8915004e) (w 0x2744158a670baa 0x23429e889d01be 0x3cc262801d1086 0x2360908610804f))) (q (q (w 0x41204ec1211579 0x2aac38340df837e 0x4641d489708213 0x1a3c2314119838a) (w 0x474342416b9806 0xfb43ff4115822a 0x743d4411d8572 0xe7c48f41818f4e)) (q (w 0x1cbc358896b065a 0x34c0c041ab81b2 0x2ea417b8f0d1236 0x8f419380010456) (w 0x144c1bc8843046a 0x175412e87c90356 0x90c024882b071a 0x77457f40d39206))))))))) (q (q (q (q (q (q (q (q (w 0x6ae1cf844a8303 0x8640d58ba31235 0x17042ce41ab8486 0x36ec34d41bb8bd2) (w 0x19bc12783b10692 0x24541da891a838b 0x128c0118bea8393 0x33ec2958251038a)) (q (w 0x19b402488430bd2 0x71601388bb0b82 0x237c48186371115 0x714000807d0826) (w 0xd545d141c59146 0x18c5c3803883ef 0x247c0c081aa83f3 0x244c02487cf0016))) (q (q (w 0x2454451823d038a 0x42c3fa41ab8376 0x1c34592869b0a72 0x7e436d86d90d72) (w 0x8640d588f30072 0x245c67d88a30376 0x1f3c0ee891511a6 0x42e0e289130092)) (q (w 0x20d5c3930e49 0x7ee08581f98456 0x19b41aa80c71421 0x247a063c1fb0762) (w 0xc4c5198709017e 0x33ec29c871d0fea 0x244c10c81fb018e 0x3ae402488a3038a)))) (q (q (q (w 0x166a063c10b0002 0x7ee2f485cf08c2 0x247c2cd83df0069 0x240c02487cf1226) (w 0x9fc2938ca4806b 0x26040fd80350fea 0x173c0e2866d0bd2 0x31c08580011146)) (q (w 0x254328403583ee 0x3a7c45184fb099a 0x1243e7817d038a 0xd445d80ad0826) (w 0xc3a063ccfb0c1e 0x22ec336825d0cae 0x42e0638cfb006a 0x183c02480a50f9d))) (q (q (w 0x61c0d584fa814b 0x247c336810b014a 0xd445d80ad0826 0x31c02481c50c1e) (w 0xe546d6866a806b 0xc7c0c780971dca 0x247c451823d012a 0x246c2dd80490f9e)) (q (w 0xe1c3388915006a 0x13544218a671226 0x19c41c3865d0002 0xbb40f783d0812f) (w 0x31e04a88a2814b 0x974085c0490f9e 0x9c451417d9bae 0x12404a87ce830f))))) (q (q (q (q (w 0x36b41d48858812b 0x2bc3d4418f902a 0x247c2fc818f0b6a 0x42dd8843012a) (w 0x19c448a80351236 0x1fd448981d109aa 0x141c02487cf012e 0x256451818702fa)) (q (w 0x50c2d5875b0d6d 0x16ec03183ef1712 0x247a04bc1dd05be 0x22ec45180af8392) (w 0x25601a8001012a 0x5f64408ea71115 0x244c45180d30301 0x247c02487cf02fa))) (q (q (w 0xc72069c0951102 0x34c45d417d8456 0x254440817d04ba 0x97454188ba81a7) (w 0x247c45185f906aa 0x246c48a888d0fea 0x25444080d3006a 0x22040be80490f9e)) (q (w 0x22040be40d3812a 0x17e4541417d812a 0x1fd402487cf122a 0x22ec0be8355071a) (w 0x246c48f80d30ce2 0x228a069c8a3006a 0x17e402487cf1506 0x5f61aa89151236)))) (q (q (q (w 0x16431b820f11e5 0x246c48a88d3122e 0x34c48f8095006a 0x1fd445180490f9e) (w 0xd5448f803502fa 0x5f406388ba82fb 0x31e06980490f9e 0x1f40bec1a91145)) (q (w 0x1f3c0638913030e 0x246c48f80950092 0x31e0698915006a 0x228a085c10b01a5) (w 0x1ea2059c9150166 0x1a3478482cd14fe 0x8d4353839f03ba 0x60647985f90bda))) (q (q (w 0x22ec48a85f90d4d 0xd448d891f0216 0x240c2cc8bb4830f 0xeec283850f0cbe) (w 0x184c3d4808304e2 0x1a3478485a9059a 0x234c48b8561030e 0xe7c0ee80c70bf2)) (q (w 0x174c03e89130302 0x34c08588bb11e6 0x1243e78095123e 0x18f401a891b122a) (w 0x34c08588bb0166 0x228c01a891b123e 0x234c02c88a2812b 0x22ec04a80d3122e)))))) (q (q (q (q (q (w 0x246c48a891f0216 0x5f402487cf006a 0x247c069810b012a 0x1243e780351236) (w 0x9c40004035922a 0x974319807280b3 0x2ce0778320812b 0x2512063cafd0fd9)) (q (w 0x22b43fe881f0d92 0x42e047831e81a7 0x249c3fe851901a5 0x5f62b6881681a7) (w 0x208c09285091269 0x47462841819162 0x5f449541879b5a 0x19f4012417d8092))) (q (q (w 0x13d45b581590102 0x2062040c205011e 0x286c0c7c8a716b6 0x22b428489308353) (w 0xe5424381810352 0x16d424585c10502 0x5640898025009a 0x1b5433e85951c6a)) (q (w 0x4c46dc84f702ce 0x9741bf8049011e 0x404082050216 0x13dc1318520804b) (w 0x94102808f1b72 0x20604a810a804b 0x1eaa04ac215107d 0x373c40b87f7037a)))) (q (q (q (w 0x1d144c6835c82cf 0x1e9c15c854d0576 0x16540c0c7f31222 0x974039837f0092) (w 0x6a42ca89048353 0x9412e80730c66 0x16ec52741a98216 0x228448885350357)) (q (w 0x23c0248595120e 0x61a0dec0a90002 0x1fcc48885350382 0x5f40de8809038b) (w 0x16d424583950c66 0x1dac0d480a90402 0x1cc1bf808f0c1e 0x6a6012810b04ba))) (q (q (w 0x5f41ca85950389 0x23c04a85b50916 0x94085825d06fe 0x20604082010152) (w 0x24320dec4b70091 0xeb41e882ef0b2a 0x7ac0de8095049a 0x6a4085833f011e)) (q (w 0x61c62088a0812b 0x53441141878c66 0xae40c388b10f6a 0x222c000414d9b5a) (w 0x24841d481250a12 0x53449588a5102e 0x59c0568e1b0b2a 0x6a4040809501a6))))) (q (q (q (q (w 0x974039837f0092 0x5f2040c0250216 0x293c44f4095804a 0x183c5ec80c311ee) (w 0x2b424a8748815b 0x2241ef802f0152 0x144444b86b517b2 0x134c116804d0a0e)) (q (w 0x401f81590676 0x23c262880909e2 0x12404a8dad078e 0x2a608580810c1e) (w 0x1fcc45086c91025 0x2a431982b91222 0x42c12e807306fe 0x19ec0694095812a))) (q (q (w 0x974039837f012a 0x25604080250216 0xfc0ac84190111 0x131427883e30d32) (w 0x25408583c7011e 0x243201fc0810cf6 0x22634c86330302 0x2fb448385db11e1)) (q (w 0x12404484f90c66 0x97403980810cf6 0x25401f808f06fe 0x20a428040898216) (w 0x42c04083c71b7e 0x9c2054c095032e 0x4ac0a487650452 0x1e43718764815b)))) (q (q (q (w 0x2a432280ad029e 0x23c33d8089032e 0x42c04083c7078a 0x16e40454089812a) (w 0x24d449f89451202 0x12433d8b6d1222 0x204404810b078e 0x20401f852e8103)) (q (w 0x42c12e80730112 0x2414404803e8103 0x20412e80730c66 0x284a012c0250216) (w 0xfe0248025096e 0x13dc002828b0905 0x94081808f111e 0x6bc19b8bc48103))) (q (q (w 0x541d68a93036e 0x3ec0968111007a 0x81409886410206 0x3fc07780810986) (w 0x13dc047867d004a 0x12449c80808113 0x15643684081807e 0x1401281030102)) (q (w 0x124044803f111e 0x23c33e8dbb0daa 0x6ac3198a0e807f 0x2260f584fc8103) (w 0x20608180810da1 0x22c441182b91b2d 0x224040892b1002 0x12427c88d100e6))))))) (q (q (q (q (q (q (w 0xfc08180fb011e 0x9407f80ef0986 0x232c20984470002 0x1a6c040c1310c82) (w 0x29a044c0250206 0x14d40f581d518c6 0x22408e86c91026 0x3be42a68a190cf6)) (q (w 0x4c432080fb011e 0x24140408a0913f2 0x40c4508049007e 0x940818911004a) (w 0x201fc049096e 0x6f4483406d80da 0x9601f80250206 0x684000403f8c6e))) (q (q (w 0x22611e8acc8103 0x23fa045c6350049 0x19ec4a18ef900de 0x12403d89471266) (w 0x1bc03d408f8a62 0x23fc77c8bd0812b 0x251c04783d5012a 0x12403d89330a62)) (q (w 0x1340638420811f 0x349c4d38a450e2e 0x6842a681131802 0x24c45f78927128a) (w 0x13c40248345088e 0x44c4188156812b 0x338c19781eb0e36 0x37447c88111406)))) (q (q (q (w 0x331c2a68ef90da6 0xa541d4823d0192 0x37aa053c0250bf2 0xdd452582ed0ed2) (w 0xf441e6846b059a 0x29c47a89c90806 0x17e414a83950752 0x25427881311c6a)) (q (w 0x16dc00080490b82 0xecc047867107aa 0x5c40d940a7868a 0xe141ba80f1075a) (w 0x208c0f58ee502a6 0x31b40408113024a 0x29c01789010ca6 0xd1401f81311c6a))) (q (q (w 0x13c402489c11106 0x206047867107aa 0x329c1ef8e4709a1 0x2943d681d500c2) (w 0xe141ba8781075a 0x20640f58ee5184e 0x1fe42a6849516b6 0x20449a892111ee)) (q (w 0x9400085c1012a 0xecc02481311c6a 0x16dc2788883068a 0x206047867107aa) (w 0x256047867115a5 0x170444f884f1161 0xecc02480950102 0x23c33883d5068a))))) (q (q (q (q (w 0x3c8c478408180de 0x1241a28ef9012b 0x3cc48289070ce2 0xfc040808f1142) (w 0x29e040803f1222 0x111c48684130d35 0xfc0478081014e 0x1bc44f403f8116)) (q (w 0x22e07e82a88103 0x2047c5c90001 0xb5437340a784da 0x12fc1db83bd0732) (w 0x2ca463940a9859e 0x1f7a056c1dd077a 0x1f42069c1d70396 0x1eaa077c30918ae))) (q (q (w 0x1f42079c78f03ba 0x175207fc1d903be 0x3f4281410b8b26 0x35fc27885028223) (w 0x1dda033c0670222 0x13c454484d907f2 0x19e033850301fa 0x43938bfb1095)) (q (w 0xb343f1411187b6 0x15142fb8d170c5e 0x1c1c3c689e70cca 0xe7c198896b0e06) (w 0x1dec419823d0e9e 0x12d433c80450b9a 0x1dc409081110826 0xf6c00084c30eca)))) (q (q (q (w 0x52601387768223 0x20ba0a6c63505b1 0x17043b2414f8222 0x53e0a783da82cf) (w 0x323c0a681490e86 0x59c3b283db042e 0xf6c71a81490e86 0x1ddc16181108293)) (q (w 0xa2c2e08dcb0e86 0x52412d8c8f0eca 0x53a088c4e907b6 0x1ef41fd841300fa) (w 0x38d43b2813b0b82 0xf6c3b881110e52 0x4461a186aa80fb 0x38443bd85dd0ee1))) (q (q (w 0x16f400081111066 0x16843938e350ef6 0x16dc03e878507b6 0x323c6e5855480fb) (w 0x21742db807d0eca 0x372c2e5407d87b6 0x4463b28c8f0b82 0x21ac33d84cf0c95)) (q (w 0x8f4000414984f2 0x52444087771442 0x1dc42018e3500fa 0x1d942e08c8f1b96) (w 0xf6c2d087270ef6 0x372c3a1846f0222 0x1f664787650b82 0x94a088c743061a)))))) (q (q (q (q (q (w 0x440884149896a 0x3ce07f80f28223 0x1a7a07fc1ff1165 0x152c068414d83c6) (w 0x6e070801a81a3 0x2c20a7c49b0d45 0x195c01140b18976 0x2ae10f80aa8047)) (q (w 0x203bc1e300ed 0x5f63258171868e 0x20c0c5cf0001 0xbd4000418785e6) (w 0x6a61128000832f 0x20d7c2e70001 0xc0400041b385fe 0x6f62e98000836f))) (q (q (w 0x20e2c3430001 0xc0c00041c9866a 0x7ae175800083b3 0x20fbc2e90001) (w 0x1fc00041fb84ca 0x20e041800080ff 0x2042c0850001 0x1d4000407980f2)) (q (w 0x1a6034800080eb 0x2038c0710001 0x89c00041ff8496 0x81644080008403) (w 0x2103c2690001 0x9ac000420984ce 0x82e12782328003 0xd22043c24f010d)))) (q (q (q (w 0x4ec0b4420f849e 0x17a42e0859a82d3 0x8563a1876500fa 0x85210bc1f90b3d) (w 0x18cc10a42238c6a 0x1f41118216844b 0xa94105416782ce 0x22e210bc59b0b3e)) (q (w 0x3b0a113c8b700de 0x8a60b8818109ee 0x10f4115c72108dd 0x38d4224864d00fa) (w 0x8543b282290262 0x85e10b82408453 0x13c43b884b70e51 0x8a403e8216845b))) (q (q (w 0x192c33c822a842f 0x193403e8765042e 0x38d4224843d042a 0x1d942e0822d0262) (w 0x21c0c980b0842b 0x81421b8c11085e 0x173461784b509e6 0x19e4111821500fa)) (q (w 0x84c3a7407d8eca 0x59c5fd80450e56 0x1dec10a877d0986 0x604102864a810f) (w 0x19e403e872717f6 0x1d94043878509d2 0x1dec11182150efa 0x1dc43bb82250e52))))) (q (q (q (q (w 0x1f4c01f88be80fb 0x2c63368a10810f 0x96411f80210289 0x1ce436b87371716) (w 0x2a2c2f380630806 0x2f401e80b8828b 0x4b4095807c807b 0x4a41cb80aa8173)) (q (w 0x1b641958ce319fe 0x8f437786f312d6 0x3166b580c48157 0xfc42e388470085) (w 0x40c29f864a825b 0x6040be41678482 0x23c0be41938cda 0x8960fc87c0842f))) (q (q (w 0x8a602c86250b39 0x339a115c6550721 0x1a04325422d85be 0xe7c0d6897e845f) (w 0x24a40c9892b124e 0xfc45e89210c6a 0x6b611288f5114a 0x5c404781f90059)) (q (w 0x6b44828637035a 0x16477880a6835b 0x6b427885a48467 0xfc42af8680835b) (w 0x12c21a84330c4e 0xfc05380590466 0x6f40be808502e2 0x1bc2b2404b89f2)))) (q (q (q (w 0x12e0d6804b03f2 0xf820d6c06f0b49 0x229449084030b7a 0x12c0d688f51256) (w 0x33da025c03f117a 0x181433241ad80d2 0x87c30342338742 0x29e441c423f80ae)) (q (w 0x4dc0b5424585be 0x1b6435c870904b2 0x36f437986f51466 0x8fc34782450436) (w 0x23d209bc2df0b76 0x34088423f8016 0x6a402c4111800e 0x6a60ff80410512))) (q (q (w 0x91606b87951001 0x1f2123c00b1201 0x26004800f0026 0x3e45c80271141) (w 0x4440c0802317d5 0x2fec45740138c9a 0x6a410340239266 0xa142ae80088223)) (q (w 0x17cc100859c8353 0x1b403c82228403 0x88e025891280db 0x44402c807900f9) (w 0x3ec442829103d6 0x7e44f280b30302 0x24c04f854280f3 0x1e4a01ec03d0176)))))))) (q (q (q (q (q (q (w 0x22049c1fd03ce 0x3403e409f8146 0x12f2003c011000e 0x2f418a82ab08ba) (w 0x88c3e8400d8122 0x564095806c8023 0x4d436387408147 0x1f0a059cc93022a)) (q (w 0x1d9205ec899004a 0x203ac06900ea 0x85207dc1f90302 0x2c3e541018202) (w 0x1fac0e0880c822b 0x27c05d40d381a6 0x2204fc1e30312 0x7640c4809f094e))) (q (q (w 0x22bc033879c813f 0x27e0f1809e80cf 0x198a05dc2b10681 0x15442b98745131a) (w 0x42405f412b8912 0xc6c3ee410986c2 0x1c4435d816a8313 0x706366892082d7)) (q (w 0x1d403e802b0019 0x1aa40ce81ad02be 0x65c1c7827703c6 0x22006c0070122) (w 0x202a015c4a50962 0xb7c6ec85eb0746 0x1ff41da87e88123 0x31606284d282bf)))) (q (q (q (w 0x65e24b81db0bc9 0x6040cec1c50c95 0x141c67d41ad8cf6 0x85600383ac83fb) (w 0xe22124c0071379 0x1c126424b800e 0x93e0038382849b 0x2b9a128c00714a1)) (q (w 0x1c5a84253800e 0x96e0038be284b3 0x3a2212fc00715c1 0x1c3544263800e) (w 0x6d600381b484cb 0x119200cc0070031 0x1c2da4267800e 0x2d600380b484d3))) (q (q (w 0x10a135c007050d 0x1c0524043800e 0x1e60038078814b 0x442096c0070259) (w 0x2dfc6d14007800e 0x4462df85f9047a 0x442136c2150799 0x1b2137c06105c2)) (q (w 0x3b60ab815301da 0x9b20abc35f0bad 0x61e12481e5030e 0x8e611c8c7f04ad) (w 0x162136c361017d 0x1fe2019c2070066 0x1db2138c8191992 0x59616f8165028a))))) (q (q (q (q (w 0xef213bcef50ae5 0x254468742798d3a 0x349c358410d821a 0x14c77a803a84f7) (w 0x7742a6827b0286 0x9ee6f7811701ae 0x200c21c8cfd0131 0x5ac39f427d891e)) (q (w 0x2a3c08b827d129a 0x4ec2a684dd12b2 0x18c2de80d10806 0x1814168416b83ba) (w 0x1a2434786e114f2 0x186c710405580aa 0x102c4b1875119fa 0x256435886bb0362))) (q (q (w 0x13c02a41b18282 0x61c0d7824e809f 0x6bc12c40558492 0x2a3a0c3c3cd07a2) (w 0x9b2124c4030b7a 0x422127c1d713c2 0x2afc0c542598a9a 0xe7c587427d83be)) (q (w 0x153458b87a284ff 0x40607881008503 0x18603084970491 0x30841b783e50871) (w 0x75c38387450152 0xa1e29c82648153 0x5fa144c1df00c1 0xc4c110815d0a1a)))) (q (q (q (w 0x1b84070801b0d96 0xe6c1cb82db0d1e 0xef472784050d7a 0x1b044b18c830f46) (w 0x1d1c3a287110dee 0x75c24a85730ea2 0x4a415a401b86c2 0x1b7c3af87630436)) (q (w 0x1dbc4ee8da31842 0x87413c896b0dae 0x1c1c385870d0e1e 0x125462582df0b7e) (w 0x276a094c36103ae 0x5620aec1d70a32 0x8220bfcd310202 0x3c4080806d008e))) (q (q (w 0x16f42018088808f 0x3c60df81a28113 0x24cc080cef9128d 0x68e48e894310be) (w 0x36e0b0805f01b5 0x5860438121114d 0x21c10dccf5114d 0x200477c87f08443)) (q (w 0x2482147c7fd0ff2 0x4449388f501b6 0x1f6467a88ac81b7 0x1d5463587ca8523) (w 0x88414882959df2 0x15cc3a887450d76 0x3be43d242218a9a 0x1ec43d687b50f56)))))) (q (q (q (q (w 0x35c08c42918f52 0x46604388a71032 0xa764568a85103d 0x17e444f80291021) (w 0x1f2a14ec29d1df2 0x46414e87d91df2 0x208c4e182a08233 0x1f7449a89451202)) (q (w 0x205a08cc28f0232 0x24ac3fb88a5150a 0x46601a81190022 0x231445f8ef9116d) (w 0x227c13d88a6853b 0x153406481091152 0x42412c87c28213 0x4846f7429f853a))) (q (q (w 0x240446488b1054b 0xa3c14f87dd126a 0xa9e04e88a4853f 0x23d449588bd1242) (w 0xa7e01a829f0022 0x46411081ef018d 0xec401a828f0372 0x100c2dc8b2e8443)) (q (w 0x1ed445880c700be 0x1f7449a89451202 0xec408c822103de 0x46614f80350372) (w 0x205c0f780db0521 0x24ac49389390ab2 0xa7c01a892111ea 0xa5c4a140db8232)))) (w 0x4665ba884d0c6a 0x241a06dc0db0b1a 0x13c44d68e1d1df2 0x2218262)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(1,9335137992515239993397),(2,16913277052),(3,574460400068223070638363279400),(4,14631420108),(5,16174981321),(6,42041703699666476780890653022158463016),(7,1139534415010627648),(8,15033171992),(9,633901773564531379452405776424),(10,106115221528628),(11,12986944728737727979552),(12,132503634845841),(13,10323037385190202541865016822528507107593207136285),(14,16979255381),(15,34155733401252737667211269),(17,9297717507337063047193),(18,12953264180),(19,139103321989175),(20,4685968444011242053657),(21,123709689569425),(22,8560244123285746647092),(23,11073994836),(25,8560118009301369651240),(26,2072662),(27,572010485164548127),(28,89464311009554755215458329),(29,65803925514002631188525785215066701853),(30,4868318109604165922084120947654791),(31,1581209),(33,594281344524473001369568575540),(34,12952928328),(35,35893476495053439618538792478409400360),(36,1253462),(37,123155570753623),(39,11601851326021518975445353038336094262323702800393),(40,31133308234798268361678855),(41,14647043593583743614985),(42,9445602261633114284072),(44,8560118009300698333224),(48,255044968012293730546609291281),(50,38386973832963681350393873),(51,66496786850569306704887824),(52,79723788034088),(53,7969925795479465107591),(54,689131016530862120),(55,14295834777),(56,110510113611816),(57,138548733771828),(58,1080944184649654312),(59,38551993385853120788729408145759281216),(60,1085453832127152168),(61,16913170556),(62,9798992004),(63,84122371432488),(64,117108256604214),(65,110510650499112),(66,110511187370024),(67,6845628440),(68,255041945181172799619887079432),(69,123709353599129),(70,28412966809694823700963348),(71,1908776),(72,47757255856735961731268649),(73,1013398437380734992),(74,9445687830025631072328),(75,279805582297348167637781389332),(76,240188780772654411993527296020),(78,38387195193896964582727705),(79,72845824128356207287140392),(81,4381456084686117369848141829283880),(82,77378373754334915199230097),(83,8560118003803140194344),(84,560806444330315277978652228222634265223197),(85,6267544374017579297857590547357737),(86,240182432915918712263783161878),(87,1080911193931440169),(88,139104395952316),(89,49183545378065376905500901325257498645),(90,8892344059559383654452),(91,34155733495824480477560849),(92,87421443301508),(93,33854018585804027250221100),(94,35187996393496),(95,96718751479049958212427805),(96,31133049917325893372657684),(97,455610297135174791814160039952),(98,66498890031596939873804341),(99,1080973871396167761),(100,67),(102,3468379716619109343251),(103,77380144799408472895103136),(104,31435650370187261385113608),(105,864778000343506977),(109,72543814219031218991857717),(110,1400689310684733534),(111,3210026233041367851037),(113,8194407950801318875095517702299680),(114,314470925933356879279703908374),(115,3468379716618840866835),(116,25388475337673277540712452),(117,2535558721303479567159450054754309),(118,534845713462651804549718122536),(119,1008892088639037473),(120,4685864843627962032157),(121,1008889889078911009),(122,10603405335),(123,117107988783156),(124,4612122917624860950560),(125,8892123368331013423144),(127,1013416031782412340),(128,76166901937215307227258953),(129,117108257234996),(130,26296534901074885502820381),(131,38387453493360439626801177),(132,495214402687985073640865767449),(133,1139534413132169244),(134,3579091728798478155793),(135,16107044949),(136,2576145825246059492003441606467592),(138,1085484618385784856),(140,1135039060915265589),(142,1135023664799686749),(148,11510585530380419750598320479263254050956061777949),(149,4685936918815461416992),(150,9298239995821734567988),(151,38387453524891682184962079),(153,279807698175895012607363776544),(155,95043005503197983679880139653632428742667049717874694),(156,534845713462660811748839292982),(157,8322211925),(162,69952732903821922914033695318264324121),(163,68010268680586249578455185),(164,123709689569481),(166,7564070381167729320071),(167,4169401061503622676497),(168,111225861386506744732450857),(171,307042075775556673538621874222),(173,479136350120297425260026634645980542402589),(174,37782510954693659789369373),(175,72541305133042529749770268),(176,56080932012055),(177,8191345248066774179987),(178,1260141845240478669240731666710986653316751385),(179,1153040266158088244),(180,172884047721946165269810483385545120776214),(181,11602052036813190164409318060932028972446676910105),(182,594271669833859636084295000105),(183,76472860084831298301386805),(184,12416393256),(185,14093884482798926438455),(187,38387564200847577683779625),(188,139104395894941),(189,139102516387993),(190,1153049062452437032),(191,534854479060301240246912295048),(192,16175145000),(193,38386604799000266578067481),(194,2292184663456931943279523587686417),(195,77380587377136758250799144),(196,959348642702131224),(197,12986944728737325260817),(199,86869942255703),(200,1139529467276009619),(201,1139543211372650536),(202,1013428677709635636),(203,3579091728798478139409),(204,2398355975300804952081),(205,4649043425170081259545),(206,1153049062452764712),(207,123709756711113),(208,3800421132487614603286),(209,1135039062056337505),(210,711652309847171095),(211,567501386703773721),(212,633893310419688775145080750239),(213,38387564200843728721879071),(214,132505648242728),(215,106114751782952),(216,11601851326022018003905713063947442415175295213576),(217,106114751537192),(218,4239536171769933726358021428469917),(219,132504104607784),(221,16980517028),(222,15638011944),(224,139098757840992),(225,524947026748403106550892535833),(226,12953526312),(227,117108525670452),(228,106115287646248),(233,2109551357672841570808838131785745),(236,132503030603816),(245,132503030849576),(251,97318524297256),(252,11073388584),(253,128105521225768),(254,16980516957),(255,96218475716648),(256,139103791587368),(257,38387564205356125113475113),(258,12415565864),(259,8560118009300832780328),(260,6789194543930004275240),(261,774709854475821097),(262,76472417272881743771172928),(263,864792843481686057),(264,4685909891719199383574),(265,4685909891719199383577),(266,106115691282591),(267,140751985123368),(269,84628570900657385765052441),(270,4612122911576070422557),(272,72543555752926308914094164),(273,15033639008),(274,117108256440360),(275,864775246732394560),(276,77682376285819732105429032),(277,77682818935635851693203508),(278,279805581116707001826910928918),(279,76171182117835291940618424),(280,11074052148),(281,1720444883556638767),(284,945875655210623438293335089160),(285,29319845686869884097708052),(287,1085490669793574984),(288,12416393268),(289,16980279398),(290,5192923329040345844970404203143189),(291,132505446367304),(292,2089328377956710272180613495914504),(293,103915527053364),(294,106115557081140),(295,314466089897960454147268845597),(296,9445602263833815277713),(297,77379554359465331444252831),(300,38386973832963681350492189),(301,1153060607593275566),(302,139101174472756),(303,1153060607928680605),(304,3579060206902842753046),(305,1153060607593136285),(306,76472675441731484377055377),(307,1085473625417703581),(308,9445602261633114185780),(309,9335137974922450829471),(310,96718751479049957876867101),(311,314470925933356871582451310609),(312,47758325830942084060160053),(313,1000352270494138392211066626080),(314,131948442361897),(315,31133418946813199999639584),(316,279807093712908628154850344992),(317,172881056756109265415283791985043514302489),(318,29319919442339125969518609),(319,4685896368825353822240),(320,2576121064631516120100024168710173),(321,2576123542324171682465285062926344),(322,77379554476576516424859807),(323,76472417187314452443332753),(324,255044968012293730548219977745),(325,132506252411064),(327,8855337961074476113948),(328,1080987069294182416),(329,96718751551107551914565649),(330,1022598924349087056215111639127),(332,1153054011328667813),(333,38387453524891682856165417),(334,72542928739268188256788544),(335,626470203692621467360378945589),(336,279805582297411222430007156758),(337,9298240004617223512228),(338,255041944922882353791269838873),(339,554635524795084800213155061785),(342,15089999660526313381934),(345,138546787024920),(355,9298118361792853803060),(356,10957937967175269867545),(380,8191210140077751713825),(381,9445746394417000456352),(382,29319661219451688064376857),(386,70125704383946569150660660),(387,2535563670948496279326200072478766),(389,127557644099636),(392,8782540869556344792471200375939080),(395,103916265185332),(398,103366442385460),(400,101166076821556),(402,846777896022474804),(404,19647332212727234408218646),(409,1135039063399170237),(411,106115557187636),(412,2029312998639262662664),(421,131948912115776),(424,1010196854899879905402200621122),(429,139104395993241),(434,435580207154399965940830382033066233430045),(437,11363433064927097757716),(439,12987079838376621506589),(443,103916399468596),(444,139100906020916),(446,7084401006900166230069),(447,106115556941876),(448,711622073814540342),(453,38387564200843729393082399),(474,4685981958109330333737),(476,16913170486),(487,14228103222),(491,12987079838375883300889),(492,123625283051928447866822660),(499,3590343064965224055401564355346457),(500,986407079945412756),(501,89464680084040121072164881),(505,66498890031621679220834417),(506,257506036793989633953746829320),(511,959350843404001413),(532,1860034478551121945),(533,7379269648765816537155),(534,16980279422),(540,15053020595190753755202),(541,1134993976039800919),(544,15200626076827186176032),(546,4611978784842451255318),(550,101166076035093),(551,9445872495204888936500),(552,500914421643819640010615308132436888911916),(553,131955623329879),(555,141295700803637),(559,16913170517),(563,76166901865148914948562969),(566,314470925933356879279032705049),(572,132506252386488),(573,1134975281656963095),(577,131955623436400),(582,1860056472676524094),(585,1139529467276009524),(596,19647332212729982784610326),(601,77380587593332631518183569),(603,712789),(621,2292152471877090238220027570757657),(622,3468379739159299039239),(639,116561118470208),(641,16980279350),(651,62569327548896197049720968),(653,14228103270),(663,14228111485),(664,16912449632),(669,140754468577437),(670,12953526324),(683,1080981019094589574),(685,123159530414176),(687,139103255036000),(689,1139543209761308724),(702,3210012722241076404244),(710,16912220213),(713,139103322153144),(714,140751783796788),(715,65289853261284844677865524),(723,1153060607123529885),(728,96718751479049957876768785),(729,53332690001974),(744,106115489759284),(746,139102449270812),(749,4685968447312595968073),(750,38387195238940657437827097),(752,309519165997544756919495245870),(755,99135717629532080812924953),(762,1135039063399170220),(766,1032277),(767,15237582615368918556697),(768,1540300898059345987),(772,1139534415615606868),(776,28412966809682178847457300),(790,1387199398966370324),(816,3837386676580274069545),(819,309519164669266573278274854934),(835,111225344855152482161532969),(837,34155733464316877956636703),(839,1823994134176776196),(840,2292184663154700393794776561139737),(841,1842008532686258180),(843,188574767759422),(844,594276507640359697515453489204),(845,139104395886792),(848,4685968447862754230310),(855,132506252148889),(858,959367886706778164),(860,3514649),(861,3547417),(865,1139534415078301844),(874,1013419877589385268),(876,3481897),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(891,3547445),(892,1135008819244761112),(897,3547447),(898,13208337187766832390185),(904,3547457),(908,1139534415614607388),(918,1139543211976663092),(921,77380587521269540660175005),(926,3468379737511575207961),(934,1265581318641999894),(937,12987016787982039588881),(938,1860056471602651158),(940,3481959),(944,1085484071851622484),(947,279803768797938281253037219872),(959,309519165960660268824102510624),(961,4685981960310971154480),(973,38388006751547118584045593),(983,314470925933248780793347907609),(989,9445746396616225054880),(992,117108995465268),(996,139102449565760),(1003,314467903397302783790098489373),(1008,594257162724064806676216750104),(1021,4685981954812271992886),(1026,572008833883758614),(1042,64077754349465416191369241),(1045,139102449238040),(1046,60450940024156627608608793),(1050,1153060607123234868),(1053,119311306506312),(1054,1265581320789745686),(1056,1080969473349263401),(1058,864795044049289269),(1059,1135039063063666884),(1060,118761551700173),(1062,16912138293),(1064,34154847921514998585786385),(1071,138553028739144),(1082,4685896380920317272089),(1086,109958679560256),(1087,139102986444852),(1089,1139529467276009625),(1092,314470925933343368480821796889),(1094,1139527816062410804),(1096,1153049061445804084),(1121,103367843486942513972305945),(1126,572004986129932319),(1134,1080985420899664029),(1135,139104395993301),(1139,9335052420825128099997),(1164,15089828501747556081668),(1170,14130701413602044862537),(1180,4685981958111276752969),(1182,12618144956902162227225),(1184,1860056472676524126),(1189,11806479192864413949969),(1190,12618144960200965808201),(1196,28412966809682178847457288),(1201,3383639),(1202,131949919068214),(1205,3383607),(1206,18740379517029239962648584),(1208,2287643980713353723924),(1209,954848886466486293),(1215,1720444884228038718),(1216,140754468872412),(1217,1265559328744988697),(1218,154487692648470),(1221,240188780329932554224498057238),(1222,3383679),(1224,3800421130838347161622),(1228,101709120864280),(1229,10330505479785952755729),(1231,1067469668241768532),(1232,141304223498304),(1233,141295566454848),(1237,3468379716618840883220),(1239,119302649348120),(1247,139103322153148),(1249,86867257270295),(1250,141295700901952),(1255,4685968444013859799072),(1259,8560262144832222838920),(1262,3514721),(1265,123709353918621),(1267,1720444882952658999),(1269,12987070831177568067609),(1270,72543519129699226429751440),(1271,2629943),(1274,1153054010053828792),(1275,833251703238492188),(1276,689132662241525788),(1277,4685909891718998056985),(1278,1139543211171651741),(1291,255041944922837301300241268744),(1296,31435871731111196889497625),(1300,1135012671898640540),(1301,1139529467276009620),(1303,1139531116745236676),(1304,8560262140434176327816),(1312,16912269365),(1314,594276508710383447080162173040),(1322,194070111248406),(1333,954864831465685016),(1334,101708449873944),(1335,138548666081304),(1336,1396185707835744294),(1338,702591232240721941),(1339,29319919505384022590332953),(1340,14905541226988472623148),(1342,127557644656804),(1344,14295834772),(1345,38387453349227657217417241),(1350,257520848017045989606123896840),(1354,900803498021822473),(1358,10957874947021486030896),(1361,279803768724151304956923813910),(1363,1139543212446916821),(1368,3514711),(1371,572008834085085222),(1372,116558434115608),(1383,257515709381291294091886379016),(1388,38387564205356124442247190),(1396,648587622084124745),(1398,279807093712985204193264795680),(1399,141295700902000),(1405,1139543211977023664),(1411,29319845686869884097691656),(1414,864776896871931929),(1415,4685896368825488080928),(1421,84628017435291377369079833),(1427,14765695177),(1430,71939277558301698305409158),(1433,10330505473189352775685),(1434,314466089639660982975106039816),(1435,15200680120022714261529),(1438,19647258394216945212899336),(1439,8215069155850157857294708054753286),(1440,138551350526005),(1442,31435871731111196889522201),(1444,3468379737512246435871),(1445,120960776315081),(1447,279805582297442755326731616278),(1451,4868332964281059952614886513688712),(1453,69824827285535),(1454,14228111413),(1459,534845713462633787400818851856),(1469,12987070831176427577376),(1472,11806479192864883712025),(1480,103367843513964111937658905),(1487,11437553330685045162015),(1493,10330361346456203501573),(1494,15636955190),(1495,15838257189),(1500,9445746396616224022561),(1501,172884213875445638383925584918761343156265),(1513,77380144799411771631329440),(1514,1049455268926750792),(1516,131954817966121),(1523,38386604821521011883319304),(1525,140754468872380),(1526,1080980467325198420),(1527,1080973869248733255),(1528,77380587521267891392741535),(1532,1080943083862237225),(1533,3800421132487614603289),(1540,1445725306757038142),(1541,702645111599407137),(1550,1080943082251624489),(1552,12986944719391476154397),(1559,132506252288184),(1560,1134992872366907446),(1561,1134992874849968189),(1562,9298059818841827450941),(1563,1153060609002840277),(1567,14647012062339038109700),(1569,1720444883154198590),(1570,123314603042287727034376258),(1572,18777455051249496808386898365258080264),(1573,11806425149670160670752),(1577,1396149973036507155),(1580,567493688914419737),(1587,14942159953224739758086),(1588,314467903397401870129397424169),(1593,10330505466592283009046),(1604,12987016787980898795549),(1605,210015244607582),(1612,2292169806059659504054935750869000),(1624,19647332235236435579535368),(1626,38387453479834795660148768),(1628,981899631221940350),(1629,257515709381282286892631638024),(1631,210022760964190),(1633,4685909874125201203225),(1634,1396172513025007638),(1636,4685909879623765975069),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1640,257506036793998641153001570312),(1643,77378373745326615895974033),(1644,11806208975238779346969),(1651,255035295425001063863829135382),(1652,8276094662233603991441753449431069),(1655,14093884491596093415511),(1658,84628017354219986402648089),(1662,15089733919008555704326),(1674,139104395993308),(1675,1085491220154228896),(1683,1860043277261791305),(1685,38387564200847577482453033),(1691,3763572688033721802774),(1694,8560262142083443753095),(1706,4612122917624860639254),(1709,1540278906014588953),(1712,139103322153108),(1718,11437553330685716389913),(1726,10330568523584068886553),(1737,1540282755445891091),(1750,10603995231),(1758,11363487112520941248532),(1760,1157541659983642677),(1763,1139514613868970012),(1769,4686035998006323879967),(1771,139102986444988),(1780,31133418915280303409061913),(1783,255041944922882352690147565590),(1792,1337638912679927846),(1793,1153060608667295957),(1802,1139534415280120009),(1803,139103322153161),(1804,1157541660789178452),(1806,1080983215097413656),(1813,14093884489946423287870),(1830,725163654659670032),(1835,14905446628856175190060),(1836,2292093038966997062968499383730193),(1847,7969822190145161560087),(1879,1544804498760589406),(1888,716156463525953590),(1894,1157564208025936036),(1903,34155954870289456265691158),(1905,76171182117822646281805988),(1914,1589827299619561545),(1916,4685981958111478079561),(1918,38387564232378275183968294),(1921,77379812753509346599960728),(1924,11806425167262682431505),(1927,4169401061503622692881),(1932,9445746397715199426713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598536 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c40f4814f0521 0xa741b0854d1df2 0x124025828f007e 0x3bd40c5429781b6) (w 0x24c440f81e90522 0xa74664854d052e 0x124025828f007e 0x93c44f418b81b6)) (q (w 0x62c40881e9018e 0xfc2a6829d1992 0x36c024804b051e 0x177c047859c818f) (w 0x152c13c81290317 0xa440a782e30a8e 0x6e4082882303d2 0x12c24a893f0192))) (q (q (w 0x24044a285b90092 0xfc4648361126a 0xa3c00e802f1162 0x36c06380490096) (w 0x36c024804b0232 0x1d4435d821a818f 0x3be424a87d30ae6 0x22b206dc0350a9a)) (q (w 0x1f645f780d7011a 0xd42a680db1262 0x7443f08c0a81b7 0x36e01a828f01b6) (w 0xa5444f86b119e9 0x23dc47e87cb03a2 0x36e01a828f01b6 0x25c40e28395030d)))) (q (q (q (w 0x22c43388bfb0242 0x35c48080c7053e 0x24d414787dd03a2 0x33d206dc03501b6) (w 0x100c452821b9306 0xd449088f50022 0x9441c28214852b 0x22920c3c1c5030e)) (q (w 0x1eac0c3829797f6 0x73c0e688bd1342 0x24e42ac8817052a 0x23d449589210fee) (w 0xd406d8011124e 0x163408c80db818e 0x93c45340db81b6 0x1242a68ef9092a))) (q (q (w 0x93c12c88ac849f 0x93e024803f053a 0x62e1b0818b04f1 0xb34171804716cd) (w 0x152c09481710316 0x232449f80c90a8e 0x24d42dc8495007e 0x1d9c00d404789e2)) (q (w 0x24fc0648105008e 0x22c401f88c906c2 0x93c4a2842d005e 0x6e024801d051e) (w 0x122023c29d1191 0x6c480889f04b2 0xa3c01f804703ae 0x12402581190092))))) (q (q (q (q (w 0x2d0200dc0c701b6 0x13c40bf40c7807e 0x29ba03fc07f02e2 0x18d43ff40c7818e) (w 0x4160f4807e81b7 0x67208cc0351099 0x6f41b288c9138a 0x1c3c3a88cc51912)) (q (w 0x1ac435c86bb12d6 0x24d4064812119ea 0x244427688b1127e 0x1bc3ee41298276) (w 0x2514488812902ff 0x4ec2a3854b0a9a 0x4f641e813c8253 0x17e44e78507164d))) (q (q (w 0x29dc45888a71142 0x1bc3e9418b8276 0x1f12127c24303d3 0x26643258671044e) (w 0x4ec20989af052b 0x4143da429d837a 0x41648887dd1046 0x17e41cf8c0904d9)) (q (w 0xa7406f814f020a 0x2302136c24f0276 0x56a14ec7d5007e 0x1d141d383a506d6) (w 0x56e4a08d2b0dde 0xa7e464803f0fb9 0xcbc07083d919d1 0x374757815b0e8a)))) (q (q (q (w 0x32414e829f1282 0x5fc48840dd847a 0xa5206ec0dd076a 0x3740de826d06c2) (w 0x4ec20989af049e 0x5c40de822e81c3 0x24cc3ed80dd007e 0x104c4d7812901c2)) (q (w 0x2043e140dd8276 0x104c06e88a101c3 0x93c49940dd8276 0x4a40c580dc82b7) (w 0x9fa06ec01b0232 0xd2c4a288ad06c2 0x6c209812901ba 0x1fc3cf40dd8232))) (q (q (w 0x19c43e287c901a6 0xfc463407f8372 0x1fc32540d38fb6 0x3bf203fc1bd1332) (w 0x4a62dd85f9047a 0x4a43e1803f1131 0xa7c2a680d300fe 0x7544d780870696)) (q (w 0x104c06e81d103ae 0x1fe08c813b0036 0x1f6206ec06f0fb5 0xfc45c417f80de) (w 0x6f40be418b8f9a 0x18d403f41d589f2 0x6760de819c80ff 0x75e3fc846d1001)))))) (q (q (q (q (q (w 0x75c0ce867101b5 0x1fa431b87f309da 0x177440041d78fd6 0x75e0eb87f90fd2) (w 0x1a3c02b821f1931 0x39c08f813701c6 0x15e2a685bb027a 0x1fca073c1d70ff9)) (q (w 0x1edc3fa813b00de 0x1fd400d80e70c6a 0x13b40ce407f80fe 0x12dc66289a3120a) (w 0x2484358896b0c6a 0x275a073c121117a 0x16ec5a283fd0b8e 0x268c482818709da))) (q (q (w 0x22f4490813b0a62 0x205c02687ab0c6a 0x35f409f81b9039a 0x35c09080e719ea) (w 0xe7c49540e7914a 0x39c452812112e2 0x3bc008891301ae 0x249c48987f701ce)) (q (w 0x6c03f82230022 0x86c17c880c8037 0x24e45ad834f0a8a 0x314464825b06fa) (w 0x26fc04788450402 0x22dc44c88bf0806 0x14ac4d18131038a 0x4ec007859309d2)))) (q (q (q (w 0x6c2b385310232 0x151449c88b080ff 0x229c4df83c30b16 0x1fc107816f113e) (w 0x164c29589a30262 0x46409d800f09d2 0x1fe00d85670a62 0x1fc45680271189)) (q (w 0x1fe00d85670a62 0x3162c885290351 0x1f0a03fc63500fd 0x159c298803f02de) (w 0xa7c09488c481cf 0x1f140a5858b0a8a 0x35844cc80e71132 0x3c274852b0b26))) (q (q (w 0x14c44d18035003a 0x1f3a094c0870ace 0x18d409441378092 0x1f6203fc01b00fe) (w 0x1632094c8c5007e 0x24d209ec567006a 0x229c09084a9073e 0x21240d4413f839e)) (q (w 0x13a4295858b0b22 0x3d43ce850303e2 0xd846f788510242 0x24020ebc66f01ae) (w 0x227c09084a9073e 0x159c298813f03ae 0x6c03f813d039e 0xa94456413d8c6a))))) (q (q (q (q (w 0x4f4498891b11fa 0x5c42c9413d80fe 0x185209fc7d30486 0x1c1c3b483b71772) (w 0x177c2fc839f091a 0x5c43e186590fba 0x19bc274852b0b26 0x85a09fc13f0b72)) (q (w 0x19bc09f882b09ee 0x212401584c0827f 0x52c5f885910f76 0x14ac2c98d611032) (w 0x229c12184f701be 0x75e33781370fa6 0x6fc3b489411045 0x19642ef82790d0e))) (q (q (w 0x121c42485450352 0x83c0a585910b16 0x13a429585931ac2 0xb7c33783610762) (w 0x8061da842c837f 0x2f640eb81bf0a06 0xd842b38531027e 0xac0628f18827f)) (q (w 0x3160f684e9050a 0x1fc00d8635027d 0x2f640df413f827a 0x4ec478859302e2) (w 0x18d447b85670a62 0x1fc00d813f0f96 0x27b209fc13d026e 0x207c2c887bb018a)))) (q (q (q (w 0x164c6b080df0296 0x19bc48688ad0a56 0x13dc2b385310276 0x4dc09f87d90c6a) (w 0x1fe00d807f027a 0x742798e15001d 0x6c2b38531006a 0x10b40e78182818b)) (q (w 0x75470b85031056 0x37e1b0866f006a 0x385c28182010485 0x6c2b3853101be) (w 0x2432062c07f018a 0xd400e80c51c2a 0x1fc27985670a62 0x1fa203fc6350036))) (q (q (w 0xfc06d85d502de 0x1fd404e8800818b 0x1fc206dc7e90ff2 0x27dc3db80db1696) (w 0x1fd409d87190216 0x159c29885d509d2 0x1fe40af880081b7 0x6c06287eb01b6)) (q (w 0x247200dc63500fe 0x29541eb407f806a 0x1542a688190236 0x125433881c5126a) (w 0x23dc4998087117e 0x169a062c07f1242 0x1fc77c85311346 0xe1c29c8dd681b7))))))) (q (q (q (q (q (q (w 0x36e06d88ff01bf 0x31406d820d128d 0x36e02388bc818b 0x31600d807f018a) (w 0x24cc085c5391695 0x2374593411b89da 0x1ecc04181b30a2e 0x20843a281e50ea6)) (q (w 0x153409080290eaa 0x271406988af0bf2 0x13b40ce89a30ce2 0x1ac00440838236) (w 0x1dc035c3f1145e 0x20343a287530f3e 0x64409080290eaa 0xa62a685f9118e))) (q (q (w 0x232401488830f89 0x231c44c853907e6 0x13b408d8083117a 0x1fc00d80c5037a) (w 0x22845ad842c8053 0x19c40e280551026 0x6c014890f1172 0x24ca014c07f0276)) (q (w 0x23fa02ac01b01be 0x1fc00d80df0046 0x3be414f40778052 0x1dc00887cb0107) (w 0x36c03f803f00aa 0x46c00d405580fe 0x6c29c8b2680ef 0x251c23688ae818b)))) (q (q (q (w 0x15403b80c50a62 0x34a03bc07f0052 0x13b400d80770216 0x11b4281405580aa) (w 0x24140c5842d0486 0x4ec0148055121e 0x37c486402980fe 0x6c01488c51286)) (q (w 0x1a3a014c07f0276 0x258c1398d931666 0x1d443a287110d76 0x7742a684dd0ae6) (w 0x24b446d8935092a 0x229c0908d3680ab 0x3160bd87d280ef 0x1de490893300ee))) (q (q (w 0x36e2ee8ef9113d 0x1dc06d82a711e9 0x98c0fb800081b7 0x6d45ab40df811e) (w 0x25c401e809b072a 0x192426980cb0aae 0x14e400681e303f6 0xf60fb8262801b)) (q (w 0xf4104800d0001 0x32c060400d8a72 0x77429c81f704ca 0x191c000403d8242) (w 0xa44006803d0412 0xbc026805f11ce 0x2b3c41182350a8a 0x4843458a21169e))))) (q (q (q (q (w 0x100c0ee80db0276 0x1fc01480770b72 0x36c45884950036 0x2404014807f0036) (w 0xa403f801b01b6 0x6c01480db1256 0x40447f400d80fe 0x1fc0148077007b)) (q (w 0x3600685310036 0x2cfa04dc17502d1 0xd5c07186bb009e 0x1d4c0a7875106be) (w 0x534035404f83ba 0x45c027879d00d7 0x17742a688a90136 0xc60ee80310192))) (q (q (w 0x6f409d802f14f9 0x22a44e1809a809f 0x77402785dd0062 0x13b429c83f30192) (w 0x13e25080088063 0xff43d584351462 0x2ac43838d5b0526 0x1514380896b11ce)) (q (w 0xe2c4448d6d102e 0x1c4018892b114a 0x6f403f853907e6 0x121c69e403189da) (w 0x2a0406585570476 0x141c038c4ed07e2 0x22bc0ee8121164e 0x340de80310a62)))) (q (q (q (w 0x6c03f802900ee 0x7840368158801b 0x208c0b884f102c6 0x14e40ba87dd0312) (w 0x72c0ef81048063 0x26e44187ca80db 0x6c03f813b135e 0x153c01840c1801a)) (q (w 0x125413b40318a8a 0x3be4018806d01b7 0x1b644187c28063 0x1c44784806b0f1d) (w 0xe7c3dc8e2b0f1a 0x220c3ee85f90716 0x26bc06083f300da 0x1dc09d85390062))) (q (q (w 0x34008801b00fe 0x28c07640318052 0x1a040ea406b83c2 0x36c47f406d8fb6) (w 0x20840e5854f00da 0x1be407e84f100d6 0x3400880310fb6 0xec403f801b00ee)) (q (w 0x2c9c47b400d8052 0x136a018c53900aa 0x55c0a840558806 0x12441d083991896) (w 0x4cc65a87070ed2 0xb7c2fc854d0eaa 0x2402036c5bb03ba 0x14e40368077964e)))))) (q (q (q (q (q (w 0x33ba036c03100aa 0x33f41888c450f1a 0x4cc08f8057026a 0x16ec2a681dd0bf2) (w 0x3abc300405785be 0xb7c2a6878300ae 0x15403680770b76 0x1fc00d85390062)) (q (w 0x23fa018c029001a 0x15e4998055164e 0x15c28385c700e1 0x15447f81dd0036) (w 0xc423d807f1266 0xc6014800d00fe 0x23d202ac2971241 0x14e403f8055164e))) (q (q (w 0x3400d80310a62 0x15e062801a8063 0x26a036c17b0fb9 0x14e409d89af164e) (w 0x1c603f80310036 0x1a3c6de8e570cc1 0x48c055805b01d2 0x32416f81270112)) (q (w 0x1de24a84030b76 0x15c0388ef900d9 0xc4008807f0036 0x100c4c888ae80af) (w 0x1dc457406d9266 0x24cc09d817500da 0x37447f406d9276 0x4402b806d00e3)))) (q (q (q (w 0x1fc00d800d0062 0x5a4216400d8052 0x233c484801b02ea 0x1fc09d890f0486) (w 0x484281403183ba 0x241448780290062 0xc603f813b001a 0x243c12180e50859)) (q (w 0x15e03f813b1142 0x78407682210859 0x15c08981251026 0x20ac450801b02e2) (w 0x80403f813b121e 0x90c48280311142 0x1fc09d800d121e 0x17744a2400d8052))) (q (q (w 0xa449388ad1262 0x220a014c00d00fe 0x243401487d91c3a 0x4ec00d800d1286) (w 0x1ccc406400d80fe 0x232449c8b5b0a8a 0x71444c8b4b116e 0x19bc2b381c10a66)) (q (w 0x83a014c59309d2 0x371c4df4031804e 0x5d40148031000a 0x164c098801b00fe) (w 0x24a014c00d000a 0x1514383858b0526 0x35b4444838b12d6 0x166403a80de80af))))) (q (q (q (q (w 0x164429d89e30982 0x6340ff86590f76 0x14cc5a589bf04be 0x155c27481910cde) (w 0xec4107406d9ac2 0x1b42c981310052 0x22b400d800d000a 0x6c2c9806d0062)) (q (w 0xa6098800d000a 0x23c4450809d0859 0x15c4504031801e 0x14cc01884f3085a) (w 0x19bc00d85670382 0x24340068005001e 0xa603f813b0052 0x1b407380fd041d))) (q (q (w 0xc600285931ac2 0x80427b866f042d 0x3c486882b1142 0x140e080290062) (w 0x1fc09d800d0ace 0x123c546400d8036 0xfc45b401b8a2a 0x20b449a40298f96)) (q (w 0x121c21581648063 0x17e449c85450b12 0x203401f87b880af 0x1b60a2870a807f) (w 0x1fd2006c6350019 0x1fe203ac81504ce 0x19b453b80778b4e 0x90c45f88a70a9a)))) (q (q (q (w 0x46400689211266 0x24e0908a168113 0x71413581b90119 0x1ecc3cf87930a9a) (w 0x26e08c800d0f56 0x8d437b862d0001 0x1534461873d0e7e 0x28e0f781868003)) (q (w 0x429888bd102e 0x13402f809b03b2 0x340c088cd0126 0x608c80890806) (w 0x3d405181970f39 0x169c3f481d11356 0x22bc45288990a9a 0x2cd2000c0010232))) (q (q (w 0x1e443fb805f03b6 0x26e0e282668127 0x153402f81db0361 0x46445e88c10f3e) (w 0x26c2d3882080bf 0x34064809300be 0x100c466812101ae 0x28c3ff405f8232)) (q (w 0x32fc16540938136 0x28411a878b072a 0xa1c39e8ab10d2e 0x231c3f5854d1186) (w 0x4642018093117a 0x335a049c00d03b2 0x1f7c4068387038a 0x17c0ec80931042)))))))) (q (q (q (q (q (q (q (w 0x464201800d119a 0x1fa202fc0d70196 0x22bc44c80938b4e 0x22400080d700be) (w 0x19b433d88c68003 0x22e427d81ac8113 0x229c0b089708137 0x17bc10a80f48147)) (q (w 0x22942d9865b0c22 0x28c201857d115e 0xe5408c800d0112 0x1de03b89328147) (w 0x1dc02f8093115d 0xf2c0dc80a301ae 0xd540db81c507a6 0x1de00680890002))) (q (q (w 0x23458685390161 0x22642a6840300be 0x1dc45e88c7117e 0x22408c800106aa) (w 0x8d419c4001801a 0x1641038121009a 0x251c01788b1048a 0x340c081b7038a)) (q (w 0x404488c90232 0x3409884130136 0x17e00588b88003 0x183c0008045116e) (w 0x30dc0074001801a 0x340448001000a 0x2cb2000c6370c6a 0x284034860b094e)))) (q (q (q (w 0x239c131809f0012 0x14c429c81d90966 0x1fdc40b87ab0a8a 0x2e444cd84e30c6a) (w 0x60420984031bde 0x248435c8121001a 0x35b43808ab1127a 0x241411f80010232)) (q (w 0x35b43808ab1127a 0x1de08c8001001a 0x2004046c5391301 0x4846f7800d128e) (w 0x24d448880010232 0x91c006409380ee 0x18d403b80931222 0x9ec04687e880ef))) (q (q (w 0x22a445380c9001a 0x24e08c88a50002 0x34049800b113d 0x1dc45088af1162) (w 0x37bc38c40778c6a 0x17a470182431302 0x4640908001001a 0x24e03b85670b1a)) (q (w 0x1404dcc370019 0x6e44b9857c813f 0x137c2a28d170e66 0x2d6c38088131562) (w 0x13cc4888d6d073e 0x34002809f11e2 0x46409080770002 0x1632002c6350126))))) (q (q (q (q (w 0x1445085670136 0x12dc08c400580ee 0x14c2002c00500ef 0x19b431a88af0426) (w 0x464000800d000a 0x34002860f08ae 0x5844c28c728003 0x1608c854d0002)) (q (w 0x400681fd0131 0x22844fe8a748127 0x145fd88990126 0x4006813b0046) (w 0x1631a81190a9a 0x90c45f89fd1815 0x140c4fe87e88127 0x4c40498bfb1132))) (q (q (w 0x18d4011409383a2 0x3400280930137 0x17a002c1190002 0x1402288b70c6e) (w 0x229a002c00d0c1e 0x3449088bf0006 0x229446f85028007 0x464006800317f6)) (q (w 0x2f4c00440038002 0x13a406782850352 0x4001809a8013 0x22f2001c0050232) (w 0x11445b820f185e 0x3430780050006 0x5aa001c0010262 0x84c45388a90c6a)))) (q (q (q (w 0x1620980c90212 0x248452085930d35 0x4c41d8820f001a 0x400180050826) (w 0x164c450405f8232 0x18d4452813b0a62 0x464002805f17f6 0x400183b1041e)) (q (w 0x27d412140058262 0x3452088f70cda 0x227c00588a080bf 0x46400685dd0c6e) (w 0xec4107800500be 0x17e00080030262 0x19b42c989f511e9 0x157c61788f08127))) (q (q (w 0x18d409d85310126 0xec4107800500be 0x46409880010006 0x1649a8003801a) (w 0x66a02fc2670fd1 0x1408c80010006 0x400182468003 0xc5ae4001801a)) (q (w 0x140c1dc40018002 0x160f380088007 0x322a049c1790019 0x1204dc5d9124a) (w 0x2a9c32540058cf2 0x340c080c7013f 0x1aa050c0011332 0x18d4044406b81fa)))))) (q (q (q (q (q (w 0x40c580a1001a 0x28e278817c8143 0x604051808d0f6d 0x9645378001001a) (w 0x60405187dd0f86 0x409b80a1001a 0x1ac12c87fe811b 0x1f6c37c84f1115e)) (q (w 0x409b860f15de 0x23431a800d0cda 0x18d43b0406b8142 0x1ae006841300d6) (w 0x2262046c0a30f85 0x100c466808d0cf6 0x62c043829f007e 0x340c08001026e))) (q (q (w 0x2ae0c789348143 0x28c04681a50421 0x340c08001026e 0x1ee46e987da811b) (w 0x19b431a843a8147 0x340008137011a 0x208c5a488b0811b 0x36b40558403011a)) (q (w 0x409b806b0142 0x204c5ad88a0811b 0x4dc035808d1222 0xfe4105406b8002) (w 0x17a42ce859b0532 0x1704000808901a6 0x40c58635001a 0x349c054408980d6)))) (q (q (q (w 0x32404987b7011b 0x4dc3e9854d0faa 0x1f3453780a18002 0x2a6000808900d6) (w 0x229c12c80930ff1 0x290400081370112 0x22bc29c80668127 0x19c04687e880cf)) (q (w 0x26c1448c690192 0x409b854d0b7a 0x22403580930c6a 0x31a445040678152) (w 0x28ac499408d920e 0x9c42788dd301fa 0x24e00087d31032 0x26e00080a10145))) (q (q (w 0x202c66488830fd1 0x10ec09b40a189e2 0x26c05086350002 0x234033809318d2) (w 0x409b808900d6 0x340dd894680cf 0x19e0338635005e 0x1ae006854d048d)) (q (w 0x408a819300e1 0x19c4d78635001a 0x37040ea40718002 0x183c03888f10f9a) (w 0x1c60008067001a 0x1ae000806b026d 0x1734336820f0c95 0x11400087cb0fb6))))) (q (q (q (q (w 0x89a044c00d0c1e 0x24e006860f008a 0x26e000815b11ed 0x8f40338ab7048d) (w 0x24c04d800d00e2 0x1ac00089af0112 0x19c070806700e2 0x18a2035c6350002)) (q (w 0x267c3d385f70972 0x1c1c3c685b10cd2 0x29c470c896b0e06 0x24442a6839f0c6a) (w 0x8f409b800d0c1e 0x23c448380011142 0x1c403588b917aa 0x343078067008a))) (q (q (w 0x3446f853080cf 0x19c31a80010022 0x1f341ad858c80d7 0x34033801100d6) (w 0x292000c0770002 0x9441ba8385042a 0x3e007890e801b 0x1ba201dc0530075)) (q (w 0x30841b78ccb002e 0x13e256804e802f 0x22ea033c51506a1 0x2442035c8b9096e) (w 0x411240718bfa 0x4336859480ef 0x3c3c34c87ac8113 0x31a45ad89311032)))) (q (q (q (w 0x42a6839f02da 0x2043fd88ac8127 0x22427882410126 0x403b806f0206) (w 0xbc11583248103 0x204278824102ce 0x40248103098a 0x20436182228103)) (q (w 0x2712040c0010206 0x21c094804b1df2 0x13c42b18d6102ce 0x1bc0248081116e) (w 0x4c4081802500e6 0x211c02140258002 0x104163832080df 0x6040db820700b2))) (q (q (w 0x1ce00081c903f2 0x7ac0ff806901f5 0x424940698002 0x2262ff84408103) (w 0x2b3c11a804d014d 0x119c29840939442 0x68c096803c8137 0x26c46380731286)) (q (w 0x943ed807f115e 0xf600089330a62 0x1f6c03f85dd115d 0x231c4998531004a) (w 0x23fc42f812c80e7 0x8c022409b8002 0x3be404d40238c1e 0x251c03980231286))))))) (q (q (q (q (q (q (w 0x1f6c2988933007a 0x27a011c07f004a 0x404782050cda 0x3be453e87ca807b) (w 0x443ee803d0fb2 0x7e4102808f0b26 0x1f12039c0010fa6 0x44536853d18d2)) (q (w 0x19b42e088df013e 0x403987d3022a 0x3be40bb80e08137 0x26fa050c7d30a9a) (w 0x46b08593062e 0x14f4338844e8147 0x2844d787c504ba 0x131404d87d91df2))) (q (q (w 0x9403f80730fa6 0x401180a30022 0x29f2039c0250fba 0x26e000808f03f2) (w 0x41c45b850710fd 0x1fc42fc889f0bba 0x447e88f711ea 0x25643a2803a8143)) (q (w 0x22b4461812112c6 0x32449c8403126e 0xee2a681d1019a 0xec45380891261) (w 0xee2a6828f03a2 0x268c12e83050c95 0x2484452809d117a 0x223404d80a10076)))) (q (q (q (w 0x7e4102808f007a 0x8c051807f00e6 0x177444f403b8002 0x2faa044c8f711ea) (w 0x18c204ec00106f2 0x9243ce84870032 0x660318bfb00c2 0x229c090874d18e5)) (q (w 0x27402a854d0032 0x14f42b180ef0112 0x19b42e0809f106a 0x405185e90016) (w 0x1774236834a8033 0x7440c2879c80c3 0x28bc24387e9009e 0xfc402185bb0102))) (q (q (w 0x227c4b288ad09da 0x2eb4030854d0002 0x2dc3d6409d80c2 0x28bc453804f0242) (w 0x13b41f885c70086 0x153404e88f71262 0x174668409d8002 0x1eac0e682e100bb)) (q (w 0x22940278121047a 0x10c0408a2f0fee 0x16ec27683f10b8e 0x27449388f51242) (w 0x22b2027c0010146 0x2762a6893917f6 0xa4429e86710019 0x484624810d008e))))) (q (q (q (q (w 0x125403182750826 0xbf440c88a70002 0x153404e8931092a 0xec00c804f00aa) (w 0x28c03f8073004a 0x69c480400d8046 0x240200cc00b007a 0x16ec02e40258136)) (q (w 0x25140e88bf90f6a 0x20451788011972 0x13b41f885c70086 0x48411e89010002) (w 0x24aa012c0250032 0x9449a403b8146 0x24a012c8b10076 0x25140e885b9092a))) (q (q (w 0x814047888d1002 0x640908bfb03f2 0x9445880010806 0x1fc0118073001a) (w 0x8c00680a31256 0xc72006c00d126a 0x1f5a00cc00104ba 0x435a402386d2)) (q (w 0xae0158146804b 0x1a4a01dc1cb0541 0xc8201ec43901aa 0x2dec183404781ee) (w 0x1d441198c43076e 0x1ae435d898d0e1e 0x11a027c12b0d62 0x126465d40478002)))) (q (q (q (w 0x50c70080b280ab 0x8f42de804f12da 0xe7c0ee80630192 0x33344f5404f8002) (w 0x30fc36d89dd16f6 0x3240a18bab0166 0x16f411e81d100c6 0x1bb4172405d8002)) (q (w 0x15d400b828d092e 0x1d4411c803904ae 0x1adc35d898d0db2 0x74403180c90d62) (w 0x50200bc5bd047a 0x744031801700ba 0x8f43cd40178a32 0x1560e6805480bb))) (q (q (w 0x81c185804100f9 0xb7c5c0404180b2 0x6040db804080b3 0x10600081f9008e) (w 0x16f416e806d1295 0x33401e809880db 0x4ac07c801b00a2 0x18c0e885190a9a)) (q (w 0x1f6201ec4030b7a 0x1463e187d30406 0x16f402785d90535 0xccc3128032809f) (w 0x16740e383f71452 0xc7432583210b3e 0x19340fc8205011e 0x244a039c001001a)))))) (q (q (q (q (q (w 0x1743fa804f032a 0x3400588f3123e 0x4b202ec001122a 0x206000800d0c9a) (w 0xec4039805d015d 0x32c202ec1371146 0x2dec6668053089a 0x1c3c4b589dd18a6)) (q (w 0xe7c58783b70e0e 0x7740068917123e 0x14e00081f9040a 0x19342cf83f70545) (w 0xd540294093801a 0x7e4102808f060a 0x244c41d88a30192 0x409b805d09d2))) (q (q (w 0x14c027891e80a7 0x17441d84e91226 0x4dc00688a3122a 0x81402088ba80a7) (w 0x5c03a405d8002 0x192c27489131986 0x23cc11e853d0cf6 0x245c48a88bb123e)) (q (w 0x2c2e0805d1146 0x14c09b800d0c1e 0xcdc00340178002 0x814325831d078a) (w 0x6bc003405d8002 0xc1403ac337049a 0x22ec185807d00ba 0x7e4102808f008e)))) (q (q (q (w 0x319c58340998002 0xdfc03387f503a2 0x7bc1e486e50dce 0x100420382cd05ae) (w 0x9bc34881110f52 0x23cc0318917092a 0x20541d383a5072a 0x16ec2fc86a10752)) (q (w 0xfaa04ec001047a 0x1ea41668499153a 0x19f40f9826907a2 0xea440a809d1226) (w 0x23cc2fc86a1072a 0x34326812d123e 0x246c2dd853d047a 0x247a04fc001122a))) (q (q (w 0x13a42768913013a 0x22ec48d853d013e 0x5c04c88a3122a 0x324006813700a6) (w 0x1a412540178002 0x9f470e87b70f1e 0xe7c77c854d0502 0xc2c023807d098a)) (q (w 0x23c0fc830506aa 0x26c3e587d3040a 0x4274801100ee 0x1dc00b87c30fba) (w 0x24a029c3b100e6 0x3bc079824b00d2 0x7e4023807d00ee 0x4102808f0616))))) (q (q (q (q (w 0xddc0f5800680d3 0x872003c0010496 0xcc16681d915d2 0x24ac00388011452) (w 0xc14006864d048e 0x1f41d8807309d2 0x23c18581f9008e 0xce0498001040a)) (q (w 0x14c1aa80170306 0x7e418284e900d2 0x81404783b100e6 0x1c3f440538002) (w 0x3be42a688ad02ba 0x227c45280330806 0x13a403e8053114e 0x1cc02383050616))) (q (q (w 0x7e4102808f0136 0x41d88017001a 0x14e72680c28067 0x31a45cf87cb0482) (w 0x2012034c001047a 0x1eb412081f51cde 0x5d40e380690fa6 0x1534032839f098a)) (q (w 0x40b9878d0e06 0x31a401187f080d3 0x1fe461980be8133 0x1e3438880690132) (w 0x652034c64d02e6 0x2a5414140998002 0x240dc81f10f1e 0x1edc1b480f10f72)))) (q (q (q (w 0x1f4c3e585bd0132 0x1a4008867902ce 0x264044409b8002 0x1440c409d8016) (w 0x2745fd892116b6 0xcc005809b13f6 0x2761cf8017001a 0x30d419889ef19b1)) (q (w 0x4845fd823d0fe2 0x11c416a80ba813f 0x2a0c59e8805088a 0x1fe46198063039e) (w 0x48404e809f11ee 0xcc00b864d0136 0x2c307839f001a 0x1f4c63480108137))) (q (q (w 0x2fec490409d935e 0x2744fd80898112 0x2c04d84f109d2 0xe7c0198017098a) (w 0x1a40bb817e8137 0x52204fc00d0a9a 0xfc42e38043033e 0x21040e940438002)) (q (w 0x3c440f8a450f62 0x90404587fd06d2 0x2f6402882030daa 0x8f404f80110086) (w 0x3401983b1002e 0x146000809b073e 0x54c0ac83ff0171 0x30cc078881903da))))))))) (q (q (q (q (q (q (q (w 0x12c120808b0ff2 0x7a43e980690206 0x5c006864d00a2 0x272028c0010066) (w 0x131402884f109d2 0x249a028c033002e 0x1e344bf88fd0086 0x2fec11e83310e06)) (q (w 0xaa034c9fb0242 0x1fe43d681c707d2 0x21d433381990a8a 0x24c4490804311ee) (w 0x344fd812100d2 0x222015c001073e 0x27ec01584e909da 0x5c1cf809b00a2))) (q (q (w 0xbc3e0402b8066 0xbe00084c50fba 0x2c01840518056 0x5c028802b0066) (w 0x15bc1b3845080d3 0x1c1c3a287691896 0x178416f823d0852 0x48476f822d0736)) (q (w 0xab413c408983ba 0x311204dc56900ce 0x26c3bf8aed055a 0x2261cd85e10112) (w 0x1a401580810061 0xae019801700a2 0x11141168d550111 0x2d1416f81dd0812)))) (q (q (q (w 0x2f6447e88f911ea 0x2fec01584e909da 0x48401980c9001a 0x206034801700a2) (w 0x312432782370135 0x1254056826119a2 0x23dc0ee80631546 0x13a4276892117b2)) (q (w 0x24b449882df0056 0x14409080690102 0xcc00b80c9001a 0x393409c880a8057) (w 0x165c144815d006e 0xa2c185804b0a9a 0x29b400685c1005e 0x229c07084030206))) (q (q (w 0xde00087c309e2 0x6e40f083810491 0x12e0aa8153009a 0x202c76082310049) (w 0x1fa402581130076 0x229c0068495043a 0x13c408180e114da 0xdc45682df0f86)) (q (w 0x4019802b002e 0x5641ff8ec0804b 0x30c404881ed02a6 0x94008808b1162) (w 0x40c2788037115a 0x3432687c314da 0xac4538033002e 0x3ac53c40258002))))) (q (q (q (q (w 0x10e448c82ad161e 0x6c4ac86050dd2 0x15342ed812b01f2 0x16f4201806303ba) (w 0x7c4036879c8037 0x19e400280090fd2 0x2f9c405801b114a 0x18c45480c9098a)) (q (w 0x227c45888a70806 0xcc00b800d0016 0x1ba002c0250056 0x193444f8bad07e2) (w 0x40158005001a 0x2b3c48c80668013 0x12540688a8d003e 0xb7c0318403012e))) (q (q (w 0x2200dc1dd0b76 0x3400d889f09da 0x22a401980170192 0x144568025114e) (w 0x15c45840098056 0x1aec58d880b03ce 0x13641ef85e70e3e 0x1643f481c70a5a)) (q (w 0x10c44f81450e16 0x16ec00488a509d2 0x9400288ad05be 0x1314019802b114e) (w 0x400b80c9001a 0x81402087c4800b 0x107a004c00100ee 0x1b4c02d82550042)))) (q (q (q (w 0x1d64382401b8e2e 0x123c21c894d0e76 0x6c34980670ad6 0x176c69386030e8a) (w 0x16f411e84030a9a 0x6840178123024e 0x3400580290012 0x21c14e80170192)) (q (w 0x14f43e24009800a 0x26bc09680288037 0x4006864d098a 0x240948083003f) (w 0x260028017010e 0x1c3aa8b370fd5 0x232403e83050a9a 0x104023830b00e6))) (q (q (w 0x1400681f9040a 0x170400b80090242 0x9a43d640078002 0x15345ad810d1032) (w 0x22fc29e867b126a 0x2c003887d17f6 0x2409080050c1e 0x1ca003c001002e)) (q (w 0x7e4023807d00ba 0x404782050616 0x8404983048043 0x1c0fc8205011e) (w 0x13b409640258002 0xa6000800d0c9a 0x245fd80610062 0xae0128007002e)))))) (q (q (q (q (q (w 0x302c0e3837f0ba1 0x484098854d1316 0x23dc62c8001092a 0xac49888bf0052) (w 0x5c0048007004a 0x13a445e4007800a 0x410280410042 0xa2c0b3801a8013)) (q (w 0x400884e90cf2 0x248429e84788037 0x2400d8bfb117e 0x4307800b10fa) (w 0xfc34c88408013 0x90414f81ab1776 0xa7400687c50206 0x7c04384030252))) (q (q (w 0x94a00dc00109d2 0x2eec00a803f059a 0x14f433e829f0356 0x100c27480210036) (w 0x21c0088129003e 0x24064800d053a 0x1d445e40118002 0xc1418584e900fa)) (q (w 0x8140478021008e 0x240200dc00103f2 0xd2c2dd802915b2 0x4840048bfb047a) (w 0x1c00d80170022 0x17d45d7401f800a 0xbec0e6805507ea 0x7cc3fc87ad183a)))) (q (q (q (w 0x206404c801504d2 0x23dc49a806316b6 0x13a4021867d17b2 0x24c445f89210a7a) (w 0x44090801b003e 0x3432680070012 0x1e0008005002e 0x37a401e805f1015)) (q (w 0x2c020887d1162 0x22a4064800d0c1e 0x5c44c853d114e 0x40028007017a) (w 0x227c77c88b08013 0x5c00488ad0052 0x94a004c007114e 0x54405826907ce))) (q (q (w 0x227c45889390ab2 0xa2c021867d115a 0x14f400488a509d2 0x1c45380bd1132) (w 0x160008017000a 0x7240fc837f0639 0x386444840078002 0x4da004c0010f9a)) (q (w 0x171c004800b8276 0x1a6c4864009800a 0x400482b3000a 0x21411440098016) (w 0x14a006c00103f2 0x1940118b9f13f2 0x1e34381800d047a 0x2244024891102e6))))) (q (q (q (q (w 0x22843e6890d14d6 0x104c00289070316 0x2431980010b8e 0x1e40ae87f2801b) (w 0x244404684030a9a 0x14483818b11e2 0x3431980010092 0x240028ab90012)) (q (w 0x3600280090906 0x243c03f85dd0859 0x11400289071172 0x4ec03f40118826) (w 0x22ba008c011002b 0x3400280110a06 0x5400287608023 0x209448840118022))) (q (q (w 0x18cc00288b9000a 0x141e78413008a 0xb200bc011001a 0x142e081f9040a) (w 0x13c62c401b8002 0x1448388f10036 0x19ec781401f8c66 0x170427f80010a7a)) (q (w 0x7c00285670262 0x3600680170022 0x440068005079d 0x34087890c801b) (w 0x3b3418e400d800a 0x10b42a6817703f2 0x142e3889100fe 0x3be448140118002)))) (q (q (q (w 0x244400bc005120e 0x14483801111e2 0x29ac3e6818b0566 0x252008c001000a) (w 0x159c00280170d02 0x62c48883b10c1e 0x19340028a6b0f9a 0x46000800d0022)) (q (w 0x4600886330016 0x1445086330015 0x1774488400b8022 0x4600580051206) (w 0x17f4109863300fd 0x52008c00b0022 0x4448380178c66 0x460028003000a))) (q (q (w 0x240c3f9811d020d 0x14f40fc8019000e 0x183c002891117da 0x11b448840078002) (w 0x1c00289071206 0x4400b80051172 0xa003c00d0016 0x1e0038003800a)) (q (w 0x143e68a6b0d5d 0x1448689050002 0x418e400b800e 0x46000853c801b) (w 0xb200cc0010e59 0x407f401f8002 0x8e00082688043 0x812012c0010169))))))) (q (q (q (q (q (w 0x40fc40298002 0x600080128057 0x2600586330011 0x5400280070ab5) (w 0x1e0038005120a 0x345430484a30001 0x6002890f0ce6 0x2bec1cf82cd19cd)) (q (w 0x241c5fd88f11222 0x48400e81cf0002 0x1ec00c80350baa 0xa46174001800a) (w 0x4e014801e8017 0x1c005c00b0035 0x6e41668328802b 0x15142fb8d170c5e))) (q (q (w 0x1c0c3c689e70cca 0x19e411e81210662 0x12d41cf89071206 0x400285c30c66) (w 0x6600a8009000e 0x2431981c31205 0x5400c851b000a 0x240038001000a)) (q (w 0x4002852e802b 0x60038009002a 0x11200ac00500d5 0xb2440a40198826) (w 0x2fec10c80250072 0x17040088045003e 0x54005823d0032 0x240038001000a)))) (q (q (q (w 0x22fc013845e802b 0x40028015120e 0x2fec0224015800e 0x2400388c90016) (w 0x24d40008015123e 0x142294001802a 0x600180011236 0x167c006866f1dc5)) (q (w 0x6f427980290c96 0x5c015800511e2 0x26000860f000e 0x22e433e80110c95) (w 0x241c27985c7076a 0x2400b800511e2 0x4a004c001000e 0x104c002802b011e))) (q (q (w 0x36472c400b8012 0x8c3fa82cd0f52 0x440f9802107a2 0x22ec40a83950cfa) (w 0x17e43d7812f0d42 0x240c09b8915047a 0xed4121400d8b7e 0x3403d813b001e)) (q (w 0x400380090016 0xed40c5400f800a 0x40058633120e 0x146a008c00f000a) (w 0x34007801117f6 0x1c00080050016 0x1403840018012 0x30002))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598536 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3960 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,Z1771,Z2815⟩,⟨⟨Z185,Z4036,Z185,Z185⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R Z3314 u127 127)⟩,⟨⟨Z500,(R Z4113 u127 127),Z500,Z500⟩,Z1226,(R u101 Z2311 101),Z3578⟩,⟨Z698,Z1539,Z2475,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u50 50),(R Z1843 u44 44),Z2897⟩,⟨⟨Z334,(R Z4054 u91 91),Z334,Z334⟩,(R u85 Z1107 85),Z2044,Z3351⟩,⟨⟨Z522,(R Z4134 u115 115),Z522,Z522⟩,(R (R Z1338 u89 89) u122 122),Z2358,Z3663⟩,⟨Z723,Z1562,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3997 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z953,(R u101 Z1892 101),(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R u1 Z408 1),Z4073,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),Z2060,Z3458⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4161 u127 127),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1437,Z2379,Z3746⟩,⟨Z781,Z1641,(R u124 (R u114 Z2684 114) 124),Z3923⟩⟩,⟨⟨⟨Z160,(R Z4018 u91 91),Z160,Z160⟩,Z1030,(R u101 Z1936 101),(R Z3210 u122 122)⟩,⟨⟨Z476,Z4093,Z476,Z476⟩,Z1201,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3521⟩,⟨Z647,Z1512,(R (R Z2431 u107 107) u127 127),Z3817⟩,⟨Z804,Z1723,Z2767,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z824,Z1782,Z2832⟩,⟨⟨Z190,(R Z4040 u107 107),Z190,Z190⟩,(R u85 (R Z1075 u69 69) 85),Z2016,Z3321⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,Z1230,Z2330,Z3615⟩,⟨Z704,Z1543,Z2483,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,Z923,Z1855,Z2906⟩,⟨⟨Z353,(R Z4059 u91 91),Z353,Z353⟩,(R u85 Z1111 85),Z2048,Z3412⟩,⟨⟨Z534,Z4139,Z534,Z534⟩,(R (R Z1362 u25 25) u28 28),Z2366,Z3670⟩,⟨Z754,Z1572,Z2604,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4003 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,(R u101 Z1898 101),(R u124 Z3098 124)⟩,⟨⟨(R u65 Z443 65),(R Z4078 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1170 85),(R (R Z2139 u41 41) u44 44),Z3489⟩,⟨Z600,(R Z1441 u91 91),Z2385,Z3760⟩,⟨Z786,Z1653,(R u124 (R u114 Z2688 114) 124),Z3927⟩⟩,⟨⟨⟨Z173,Z4022,Z173,Z173⟩,Z1037,(R u37 Z1959 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,Z1214,(R u124 Z2261 124),Z3540⟩,⟨Z657,Z1516,Z2437,Z3826⟩,⟨Z808,(R Z1737 u50 50),(R u114 Z2790 114),(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1817 u107 107) u115 115),Z2869⟩,⟨⟨Z287,Z4045,Z287,Z287⟩,(R u21 Z1080 21),Z2025,Z3326⟩,⟨⟨Z510,(R Z4123 u127 127),Z510,Z510⟩,Z1305,Z2341,Z3619⟩,⟨Z713,Z1547,Z2487,Z3896⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R u114 Z929 114),Z1866,Z2911⟩,⟨⟨Z396,(R (R Z4064 u91 91) u127 127),Z396,Z396⟩,(R u21 Z1133 21),Z2052,Z3432⟩,⟨⟨Z565,(R Z4150 u115 115),Z565,Z565⟩,(R (R Z1366 u28 28) u59 59),Z2370,Z3712⟩,⟨Z772,Z1606,(R (R Z2618 u49 49) u59 59),Z3914⟩⟩,⟨⟨⟨Z149,Z4008,Z149,Z149⟩,(R Z1010 u28 28),(R u37 Z1907 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z463,Z4082,Z463,Z463⟩,Z1190,(R (R Z2164 u105 105) u122 122),Z3505⟩,⟨Z613,(R u85 Z1487 85),Z2390,Z3764⟩,⟨Z790,Z1657,Z2692,Z3931⟩⟩,⟨⟨⟨Z177,(R Z4027 u115 115),Z177,Z177⟩,Z1041,(R u37 Z1972 37),(R u124 Z3303 124)⟩,⟨⟨Z489,Z4103,Z489,Z489⟩,Z1218,(R u124 Z2265 124),Z3564⟩,⟨(R Z669 u69 69),Z1527,(R Z2459 u64 64),Z3830⟩,⟨Z812,(R u114 Z1752 114),(R u114 Z2796 114),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3974 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,(R Z1839 u44 44),Z2882⟩,⟨⟨(R Z326 u5 5),(R Z4050 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1103 85),Z2030,Z3335⟩,⟨⟨Z518,(R Z4128 u107 107),Z518,Z518⟩,Z1328,Z2345,Z3654⟩,⟨Z719,Z1557,(R u114 Z2586 114),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨Z403,Z4068,Z403,Z403⟩,Z1154,Z2056,Z3437⟩,⟨⟨Z576,Z4155,Z576,Z576⟩,(R u124 Z1433 124),Z2374,Z3719⟩,⟨Z777,(R Z1630 u64 64),Z2653,Z3919⟩⟩,⟨⟨⟨Z156,Z4014,Z156,Z156⟩,(R Z1015 u28 28),(R u101 Z1932 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,Z1196,(R Z2169 u122 122),Z3512⟩,⟨Z617,Z1503,Z2401,Z3789⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3936⟩⟩,⟨⟨⟨Z181,Z4032,Z181,Z181⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u124 Z3307 124)⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,Z1222,(R u124 Z2269 124),Z3572⟩,⟨Z687,Z1533,Z2464,Z3861⟩,⟨Z816,(R u114 Z1758 114),Z2811,(R Z3954 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1773,Z2823⟩,⟨⟨Z186,Z4037,Z186,Z186⟩,(R u85 Z1068 85),(R u101 Z1999 101),Z3317⟩,⟨⟨Z501,(R Z4114 u107 107),Z501,Z501⟩,Z1227,(R u101 Z2317 101),Z3579⟩,⟨Z700,Z1540,Z2477,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3980 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z908 u50 50),(R Z1844 u44 44),Z2899⟩,⟨⟨Z335,(R (R Z4055 u91 91) u107 107),Z335,Z335⟩,(R u85 Z1108 85),Z2045,Z3353⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,(R (R Z1339 u89 89) u122 122),Z2361,Z3665⟩,⟨Z724,Z1563,(R (R u114 Z2593 114) u122 122),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3998 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,(R u101 Z1894 101),(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R u1 Z411 1),Z4074,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1166 85),Z2061,Z3465⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4163,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u124 Z1438 124),Z2380,Z3756⟩,⟨Z783,Z1644,(R u114 Z2685 114),(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z161,Z4019,Z161,Z161⟩,Z1031,(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z477,Z4094,Z477,Z477⟩,Z1202,(R (R Z2195 u44 44) u59 59),Z3522⟩,⟨Z648,Z1513,(R (R Z2433 u107 107) u127 127),Z3820⟩,⟨Z805,Z1725,Z2768,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3965 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z827,Z1785,Z2842⟩,⟨⟨Z258,Z4041,Z258,Z258⟩,Z1076,Z2017,Z3322⟩,⟨⟨Z505,Z4119,Z505,Z505⟩,Z1231,Z2332,Z3616⟩,⟨Z707,Z1544,Z2484,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z924 114),Z1860,Z2907⟩,⟨⟨Z359,(R Z4060 u91 91),Z359,Z359⟩,Z1128,Z2049,Z3415⟩,⟨⟨Z539,(R Z4140 u127 127),Z539,Z539⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2367,Z3680⟩,⟨Z763,Z1582,Z2613,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,Z968,(R u101 Z1901 101),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,Z1180,Z2154,Z3491⟩,⟨Z603,(R u21 Z1461 21),Z2387,Z3761⟩,⟨Z787,Z1654,(R u114 Z2689 114),Z3928⟩⟩,⟨⟨⟨Z174,Z4023,Z174,Z174⟩,Z1038,(R u37 Z1960 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z484,Z4100,Z484,Z484⟩,Z1215,Z2262,Z3545⟩,⟨(R Z665 u69 69),Z1517,(R (R Z2456 u44 44) u64 64),Z3827⟩,⟨Z809,Z1749,(R u114 Z2791 114),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z842 1) 21),Z1818,Z2878⟩,⟨⟨Z288,Z4046,Z288,Z288⟩,(R u21 Z1081 21),Z2026,Z3327⟩,⟨⟨Z512,(R Z4124 u107 107),Z512,Z512⟩,(R (R Z1309 u25 25) u28 28),Z2342,Z3620⟩,⟨Z715,Z1550,(R u114 Z2579 114),Z3897⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3988,(R u1 Z89 1),(R u1 Z89 1)⟩,Z930,Z1868,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z397,Z4065,Z397,Z397⟩,(R u21 Z1141 21),Z2053,Z3433⟩,⟨⟨Z566,(R Z4152 u115 115),Z566,Z566⟩,(R (R Z1367 u25 25) u59 59),Z2371,Z3715⟩,⟨Z773,(R Z1627 u28 28),(R Z2619 u59 59),Z3916⟩⟩,⟨⟨⟨Z150,Z4009,Z150,Z150⟩,(R Z1011 u28 28),(R u37 Z1908 37),Z3199⟩,⟨⟨Z466,(R Z4083 u107 107),Z466,Z466⟩,Z1191,(R (R Z2166 u105 105) u122 122),Z3508⟩,⟨Z614,(R (R Z1496 u89 89) u125 125),Z2392,Z3784⟩,⟨Z791,Z1658,(R u124 Z2693 124),(R Z3933 u115 115)⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,(R u21 Z1044 21),Z1983,Z3304⟩,⟨⟨Z491,(R Z4104 u107 107),Z491,Z491⟩,Z1219,(R u124 Z2266 124),Z3568⟩,⟨(R Z670 u69 69),Z1529,(R (R Z2460 u44 44) u64 64),Z3831⟩,⟨Z813,Z1753,(R u114 Z2797 114),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3975,(R u1 Z41 1),(R u1 Z41 1)⟩,Z894,(R Z1840 u44 44),(R Z2883 u64 64)⟩,⟨⟨Z331,(R Z4051 u91 91),Z331,Z331⟩,(R u85 Z1104 85),Z2031,Z3337⟩,⟨⟨Z519,(R Z4129 u107 107),Z519,Z519⟩,Z1331,Z2353,Z3656⟩,⟨Z720,Z1558,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3994,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,(R u101 Z1889 101),(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z404,(R Z4069 u107 107),Z404,Z404⟩,(R u85 Z1156 85),Z2057,Z3439⟩,⟨⟨(R Z587 u44 44),Z4158,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1434,Z2375,Z3721⟩,⟨Z778,(R (R Z1631 u28 28) u64 64),Z2654,Z3920⟩⟩,⟨⟨⟨Z157,(R Z4015 u127 127),Z157,Z157⟩,Z1026,(R u101 Z1933 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z473,(R Z4089 u115 115),Z473,Z473⟩,Z1197,Z2188,Z3514⟩,⟨Z618,Z1504,Z2412,Z3791⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3938⟩⟩,⟨⟨⟨Z182,(R Z4033 u127 127),Z182,Z182⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R u124 Z3308 124)⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,Z1223,(R Z2271 u107 107),Z3574⟩,⟨Z692,Z1536,Z2465,Z3866⟩,⟨Z817,Z1760,Z2812,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1774,Z2824⟩,⟨⟨Z187,Z4038,Z187,Z187⟩,(R u85 Z1069 85),Z2009,Z3318⟩,⟨⟨Z502,Z4115,Z502,Z502⟩,Z1228,(R (R Z2325 u105 105) u125 125),Z3602⟩,⟨Z701,Z1541,Z2481,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1850,Z2900⟩,⟨⟨Z336,(R Z4056 u91 91),Z336,Z336⟩,(R u85 Z1109 85),Z2046,Z3388⟩,⟨⟨Z531,Z4136,Z531,Z531⟩,(R Z1340 u122 122),Z2362,Z3666⟩,⟨Z747,Z1566,Z2600,Z3906⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,Z956,(R u101 Z1895 101),(R u124 Z3095 124)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1168 85),Z2117,Z3467⟩,⟨⟨Z594,(R Z4164 u127 127),Z594,Z594⟩,(R u124 Z1439 124),Z2382,Z3758⟩,⟨Z784,Z1647,(R u114 Z2686 114),Z3925⟩⟩,⟨⟨⟨Z164,Z4020,Z164,Z164⟩,Z1033,(R u101 Z1939 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,Z1206,(R (R Z2196 u41 41) u59 59),Z3524⟩,⟨Z650,Z1514,(R (R Z2434 u107 107) u127 127),Z3823⟩,⟨Z806,Z1727,Z2769,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z829,Z1798,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z262,(R Z4043 u115 115),Z262,Z262⟩,(R u21 Z1077 21),Z2019,Z3323⟩,⟨⟨Z506,Z4120,Z506,Z506⟩,Z1232,Z2333,Z3617⟩,⟨Z709,Z1545,Z2485,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3985 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z925 114),Z1862,Z2908⟩,⟨⟨Z378,(R Z4061 u91 91),Z378,Z378⟩,Z1129,Z2050,Z3417⟩,⟨⟨Z543,(R Z4148 u115 115),Z543,Z543⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2368,Z3707⟩,⟨Z765,Z1587,(R (R Z2615 u49 49) u59 59),(R Z3911 u115 115)⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R (R Z988 u91 91) u115 115),(R u101 (R Z1904 u69 69) 101),Z3158⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,Z1182,Z2156,Z3495⟩,⟨Z604,(R u85 Z1475 85),Z2388,Z3762⟩,⟨Z788,Z1655,(R u124 Z2690 124),Z3929⟩⟩,⟨⟨⟨Z175,(R Z4024 u107 107),Z175,Z175⟩,Z1039,(R u37 Z1961 37),(R u124 Z3301 124)⟩,⟨⟨Z486,(R Z4101 u127 127),Z486,Z486⟩,Z1216,(R u124 Z2263 124),Z3550⟩,⟨(R Z666 u69 69),Z1519,(R Z2457 u44 44),Z3828⟩,⟨Z810,(R u114 Z1750 114),Z2793,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3971 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z862 65) 85),Z1831,(R Z2880 u64 64)⟩,⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),Z2028,Z3328⟩,⟨⟨Z515,(R (R Z4126 u107 107) u115 115),Z515,Z515⟩,Z1325,Z2343,Z3632⟩,⟨Z717,Z1553,(R u114 Z2580 114),Z3898⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z936,Z1869,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,(R u21 Z1142 21),Z2054,Z3434⟩,⟨⟨Z567,(R (R Z4153 u115 115) u127 127),Z567,Z567⟩,Z1431,Z2372,Z3716⟩,⟨Z774,(R (R Z1628 u28 28) u64 64),(R (R Z2620 u49 49) u59 59),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z152,Z4010,Z152,Z152⟩,(R Z1013 u28 28),(R u37 Z1909 37),Z3200⟩,⟨⟨Z470,(R Z4084 u107 107),Z470,Z470⟩,Z1193,(R (R Z2167 u105 105) u122 122),Z3509⟩,⟨Z615,Z1500,Z2394,Z3786⟩,⟨Z792,Z1659,Z2700,Z3934⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3305⟩,⟨⟨Z492,Z4105,Z492,Z492⟩,Z1220,Z2267,Z3569⟩,⟨Z671,Z1530,(R (R Z2461 u44 44) u64 64),Z3832⟩,⟨Z814,(R u114 Z1754 114),Z2803,(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3976,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1841,(R Z2884 u64 64)⟩,⟨⟨Z332,(R Z4052 u91 91),Z332,Z332⟩,(R u85 Z1105 85),Z2042,Z3339⟩,⟨⟨Z520,(R Z4131 u107 107),Z520,Z520⟩,(R (R Z1336 u89 89) u122 122),Z2354,Z3658⟩,⟨Z721,Z1559,(R (R u114 (R Z2589 u113 113) 114) u122 122),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,Z945,(R u101 Z1890 101),(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z405,Z4070,Z405,Z405⟩,(R u85 Z1157 85),Z2058,Z3447⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4159,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u124 Z1435 124),Z2376,Z3722⟩,⟨Z779,(R (R Z1632 u28 28) u64 64),Z2657,Z3921⟩⟩,⟨⟨⟨Z158,(R Z4016 u127 127),Z158,Z158⟩,Z1027,(R u101 Z1934 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z474,(R Z4090 u115 115),Z474,Z474⟩,Z1199,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3515⟩,⟨(R Z644 u5 5),Z1506,Z2417,Z3792⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z183,(R Z4034 u91 91),Z183,Z183⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u124 Z3309 124)⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,Z1224,(R u37 Z2278 37),Z3575⟩,⟨Z694,Z1537,Z2471,Z3868⟩,⟨Z818,Z1765,Z2813,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z823,Z1775,Z2829⟩,⟨⟨Z188,Z4039,Z188,Z188⟩,(R u85 Z1073 85),Z2011,Z3319⟩,⟨⟨Z503,(R Z4117 u115 115),Z503,Z503⟩,Z1229,Z2329,Z3614⟩,⟨Z703,Z1542,Z2482,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z922 114),Z1851,Z2905⟩,⟨⟨Z344,(R (R Z4058 u91 91) u115 115),Z344,Z344⟩,(R u85 Z1110 85),Z2047,Z3399⟩,⟨⟨Z532,Z4137,Z532,Z532⟩,Z1358,Z2365,Z3668⟩,⟨Z749,Z1571,Z2601,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,Z959,(R u101 Z1896 101),(R u124 Z3096 124)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),Z2135,Z3488⟩,⟨⟨Z597,(R Z4167 u127 127),Z597,Z597⟩,(R u124 Z1440 124),Z2383,Z3759⟩,⟨Z785,Z1648,(R u124 (R u114 Z2687 114) 124),Z3926⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,Z1036,(R u101 Z1940 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,Z1213,Z2260,Z3525⟩,⟨Z656,Z1515,Z2435,Z3825⟩,⟨Z807,(R Z1735 u50 50),(R Z2778 u50 50),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,Z830,(R (R Z1815 u107 107) u115 115),Z2859⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u21 Z1078 21),Z2022,Z3325⟩,⟨⟨Z507,Z4122,Z507,Z507⟩,Z1288,Z2340,Z3618⟩,⟨Z710,Z1546,Z2486,Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3986 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),Z1865,Z2910⟩,⟨⟨Z386,(R Z4063 u91 91),Z386,Z386⟩,(R u21 Z1131 21),Z2051,Z3428⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z4149 u115 115),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2369,Z3708⟩,⟨Z771,(R (R Z1601 u91 91) u127 127),(R (R Z2616 u49 49) u59 59),Z3913⟩⟩,⟨⟨⟨Z146,Z4007,Z146,Z146⟩,Z989,(R u37 Z1906 37),Z3178⟩,⟨⟨Z462,Z4081,Z462,Z462⟩,Z1187,Z2158,Z3501⟩,⟨Z612,(R u85 Z1481 85),Z2389,Z3763⟩,⟨Z789,Z1656,(R u124 Z2691 124),(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z176,Z4025,Z176,Z176⟩,Z1040,(R u37 Z1971 37),(R u124 Z3302 124)⟩,⟨⟨Z488,(R Z4102 u127 127),Z488,Z488⟩,Z1217,Z2264,Z3563⟩,⟨(R Z668 u69 69),Z1525,(R (R Z2458 u44 44) u64 64),Z3829⟩,⟨Z811,Z1751,Z2794,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z868 65) 85),Z1837,(R Z2881 u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z4049 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),Z2029,Z3333⟩,⟨⟨Z516,(R Z4127 u107 107),Z516,Z516⟩,Z1326,Z2344,Z3652⟩,⟨Z718,Z1554,(R u114 Z2583 114),Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1870,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,(R u21 Z1143 21),Z2055,Z3436⟩,⟨⟨Z570,Z4154,Z570,Z570⟩,Z1432,Z2373,Z3718⟩,⟨Z775,(R (R Z1629 u28 28) u64 64),Z2647,Z3918⟩⟩,⟨⟨⟨Z155,Z4013,Z155,Z155⟩,(R Z1014 u28 28),(R u37 Z1913 37),Z3204⟩,⟨⟨Z471,Z4085,Z471,Z471⟩,Z1195,(R (R Z2168 u105 105) u122 122),Z3510⟩,⟨Z616,Z1501,Z2399,Z3787⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3935⟩⟩,⟨⟨⟨Z180,Z4030,Z180,Z180⟩,(R u85 Z1060 85),(R u101 Z1986 101),Z3306⟩,⟨⟨Z495,(R Z4107 u115 115),Z495,Z495⟩,Z1221,(R u124 Z2268 124),Z3570⟩,⟨Z683,Z1532,Z2463,Z3854⟩,⟨Z815,(R u114 Z1755 114),Z2806,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3977,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R Z1842 u44 44),(R Z2885 u64 64)⟩,⟨⟨Z333,(R Z4053 u91 91),Z333,Z333⟩,(R u85 Z1106 85),Z2043,Z3341⟩,⟨⟨Z521,(R (R Z4132 u107 107) u127 127),Z521,Z521⟩,(R (R Z1337 u89 89) u122 122),Z2356,Z3660⟩,⟨Z722,Z1560,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,Z946,(R u101 Z1891 101),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z406,(R Z4072 u115 115),Z406,Z406⟩,(R u85 Z1158 85),Z2059,Z3452⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4160 u127 127),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u124 Z1436 124),Z2377,Z3724⟩,⟨Z780,Z1636,Z2666,Z3922⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,Z1029,(R u101 Z1935 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,Z1200,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3517⟩,⟨Z645,Z1511,(R (R Z2429 u107 107) u127 127),Z3816⟩,⟨Z797,Z1712,Z2753,Z3940⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1996 101),Z3310⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,Z1225,(R u101 Z2304 101),Z3577⟩,⟨Z697,Z1538,Z2474,Z3874⟩,⟨Z819,Z1770,Z2814,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
