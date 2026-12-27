import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 117661166649416) (lf 35736342700049) (lf 35736342700049)) (lf 1630279) (lf 139103322218653)) (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (lf 483373) (lf 15906480325) (lf 8302034753247350751392)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 5704933395) (lf 13503521126143398363182)) (node (node (lf 10404369013426366930962) (lf 105563585773596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557187741) (lf 136903762043093) (lf 8523817079))) (node (node (node (lf 11074117765) (lf 3178773) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893785) (lf 131955757547606) (lf 106113677893785) (lf 106113677893785)) (lf 127008023109831) (lf 69825498701911)) (node (node (lf 774704907479523460) (lf 3260747) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686309) (lf 14027448519) (lf 61029942616135)) (node (node (lf 117108257235077) (lf 3539321) (lf 117108257235077) (lf 117108257235077)) (lf 33538661834773) (lf 102762974726248130400518164) (lf 62129856946257)) (node (node (lf 85837127663781805736280084) (lf 123155906297886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401632412) (lf 136904298930329) (lf 16712122584))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 11611218085) (lf 139654889193596) (lf 11611218085) (lf 11611218085)) (lf 99135754527523827993837576) (lf 140202833862875)) (node (node (lf 927837190414786694) (lf 3473751) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 62127843418185) (lf 66527500755017)) (node (node (lf 10256777027746147745798) (lf 85771570872336) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4362412057) (lf 122610110881943) (lf 1007733)) (node (node (lf 34636831121431) (lf 139649252048936) (lf 34636831121431) (lf 34636831121431)) (lf 140200551866527) (lf 9224371956933029675162) (lf 68726792364093))) (node (node (node (lf 40134926016521) (lf 3211569) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774343) (lf 1794253) (lf 9371954918371161129118)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 132506252353741) (lf 16175177933)) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311931) (lf 53332287348761) (lf 2023635)) (node (node (lf 1318945) (lf 1835104) (lf 1318945) (lf 1318945)) (lf 106115489988768) (lf 68725718556701) (lf 69826975227999)))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 136352864600136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 47833655336967) (lf 139103053652125)) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532077) (lf 8707854109071898083468) (lf 1013430876934635680)) (node (node (lf 46732801122309) (lf 3441009) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 14698586323) (lf 140203907735759)) (node (node (lf 102815008776339) (lf 123155772080156) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 123709622509721) (lf 8523800663))) (node (node (node (lf 13221798021) (lf 3277079) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 131956428636256) (lf 123708011454621) (lf 123708011454621)) (lf 1035945575865450695) (lf 69825498701855)) (node (node (lf 1171471) (lf 3359055) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 14966972615) (lf 108203214782563847118798886)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 990910679573217476) (lf 13577312605488510992464)) (node (node (lf 86322065875085) (lf 138549069316126) (lf 86322065875085) (lf 86322065875085)) (lf 69823350956079) (lf 9150593986187843240088) (lf 8523849851))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (lf 99517413499013) (lf 114912455614601) (lf 140202833862863)) (node (node (lf 82209907429036952849055752) (lf 3391835) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 62127843385361) (lf 66528037642281)) (node (node (lf 118208171548823) (lf 105562780467216) (lf 118208171548823) (lf 118208171548823)) (lf 4228358203) (lf 8191327264458147414166) (lf 974947)) (node (node (lf 86441664369572614550765582) (lf 116560312827956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1581121) (lf 53332555816989) (lf 14020088513050138345532))) (node (node (node (lf 92918464454791) (lf 3506485) (lf 92918464454791) (lf 92918464454791)) (lf 1384489) (lf 5436448837) (lf 53332690051153)) (node (node (lf 10403111059) (lf 3342691) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 123709085524113) (lf 132507057627309)) (node (node (lf 88520954912905) (lf 116558433779736) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977645) (lf 53332287332425) (lf 2056371)) (node (node (lf 53328528793629) (lf 2064508) (lf 53328528793629) (lf 53328528793629)) (lf 1459208065542299652) (lf 105181121517887267174711324) (lf 14093884496544365527102)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (lf 12027736546106405347334) (lf 9298167940976811278492)) (node (node (lf 9887797121270329483268) (lf 3375433) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 7449747535) (lf 15906660517)) (node (node (lf 117108257235091) (lf 3359091) (lf 117108257235091) (lf 117108257235091)) (lf 8855234388183685070992) (lf 14698569875) (lf 140203773452463)) (node (node (lf 981886983952629915) (lf 138548935098396) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557073053) (lf 123709622493385) (lf 16712130775))) (node (node (node (lf 2617319431) (lf 3244315) (lf 2617319431) (lf 2617319431)) (node (lf 123708011454609) (lf 131956831289446) (lf 123708011454609) (lf 123708011454609)) (lf 1035945575865442438) (lf 69825364418639)) (node (node (lf 96216999387271) (lf 3391829) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 16040714383) (lf 1108016365720846502)) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846776247694688404) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 103914386137229) (lf 105564391079976) (lf 103914386137229) (lf 103914386137229)) (lf 11732417495893935505438) (lf 6376104027) (lf 8523833403))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 810742502202318980) (lf 972891882211819716) (lf 140202699612319)) (node (node (lf 7674638247921714299016) (lf 3342685) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 123709085573321) (lf 13282196226605859799080)) (node (node (lf 711652314142883974) (lf 123154966773776) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107355) (lf 9076798001593970114710) (lf 1007699)) (node (node (lf 105014032031887) (lf 131953475846196) (lf 105014032031887) (lf 105014032031887)) (lf 11806208975238779502624) (lf 53332555767885) (lf 139104127525053))) (node (node (node (lf 110512261111943) (lf 3211583) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 7315497029) (lf 12986944728738600517712)) (node (node (lf 1220629) (lf 3260777) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 720660063086346376) (lf 131951596797976) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311917) (lf 48933972287513) (lf 1126035161941164210)) (node (node (lf 35736342749201) (lf 117660629778496) (lf 35736342749201) (lf 35736342749201)) (lf 14295834821) (lf 139103053766869) (lf 1148555360443678910)))) (node (node (node (node (lf 9463472261) (lf 3326221) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910161) (lf 138552693194836) (lf 106113677910161) (lf 106113677910161)) (lf 113812943986823) (lf 53332690034775)) (node (node (lf 112710479126669) (lf 3490121) (lf 112710479126669) (lf 112710479126669)) (lf 3020201997) (lf 7449862223) (lf 15168209060)) (node (node (lf 86321931657349) (lf 3424633) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 102762974726248130400632900) (lf 1080995317645164718)) (node (node (lf 33537319477275) (lf 105563719991326) (lf 33537319477275) (lf 33537319477275)) (lf 139100905971885) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 4764852231) (lf 3522845) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 57729796874311) (lf 105784551419033653416149022)) (node (node (lf 113811198713999) (lf 3539285) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 62127843434569) (lf 9076870067985174806694)) (node (node (lf 47830433718279) (lf 3441023) (lf 47830433718279) (lf 47830433718279)) (lf 8120705077) (lf 103367511432038939215151126) (lf 1085498367919390896)) (node (node (lf 8117414157133615939724) (lf 126455112319016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117051) (lf 14967087323) (lf 17114816731))) (node (node (node (lf 40134925950983) (lf 3309867) (lf 40134925950983) (lf 40134925950983)) (lf 1324083581899038726) (lf 972891882211819656) (lf 140202699514015)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 123709085573265) (lf 62129722466349)) (node (node (lf 1677910025) (lf 139647641436176) (lf 1677910025) (lf 1677910025)) (lf 12550824091) (lf 66526426882133) (lf 679987)) (node (node (lf 8191210140627843104918) (lf 1572928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 869299194305052832) (lf 53332555702301) (lf 1139548160517701820))) (node (node (node (lf 110511187370117) (lf 3326271) (lf 110511187370117) (lf 110511187370117)) (lf 92919873962120) (lf 14832771277) (lf 12986944727638820388896)) (node (node (lf 46731190509587) (lf 3211631) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783057) (lf 8855446076609772716176) (lf 69826572574799)) (node (node (lf 972865490711134344) (lf 86871887822876) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723570810909) (lf 66526963769369) (lf 8389566549)) (node (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (lf 117111747289221) (lf 139103322218709) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 141838207991812) (lf 3252619) (lf 141838207991812) (lf 141838207991812)) (node (lf 53328528744465) (lf 123158724870216) (lf 53328528744465) (lf 53328528744465)) (lf 47834058006599) (lf 139103053717709)) (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (lf 483375) (lf 13758931085) (lf 1013431976714764448)) (node (node (lf 29139004465157) (lf 3342703) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 6107619411) (lf 140203907735783)) (node (node (lf 87421711769747) (lf 109961632350236) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 119311441764505) (lf 8121147495))) (node (node (node (lf 13221601413) (lf 3326229) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 136353804124246) (lf 123705863938201) (lf 123705863938201)) (lf 118211393151111) (lf 53332690001951)) (node (node (lf 918828891648401540) (lf 3293515) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 14966989007) (lf 61029942616103)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 4094074901) (lf 121510599237829) (lf 62129856946225)) (node (node (lf 85837127663781805736230924) (lf 126454441230366) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298010295745849426076) (lf 136903761928345) (lf 16712122584))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 99135754527527676485877768) (lf 123710025162959)) (node (node (lf 927837191354310790) (lf 3490135) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449600047) (lf 62128917192781) (lf 66527500754985)) (node (node (lf 87421443301523) (lf 86871082516496) (lf 87421443301523) (lf 87421443301523)) (lf 8120705065) (lf 135804250415303) (lf 958563)) (node (node (lf 34636696870935) (lf 1474612) (lf 34636696870935) (lf 34636696870935)) (lf 140200551768223) (lf 1810525) (lf 14020088513050675347548))) (node (node (node (lf 40134926082057) (lf 3309875) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427527) (lf 1794255) (lf 9371954918370892693662)) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (lf 62125695688721) (lf 123709085556881) (lf 16175177901)) (node (node (lf 84122774184073) (lf 1245208) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504349) (lf 66526426882121) (lf 2023603)) (node (node (lf 18144022470681) (lf 1884262) (lf 18144022470681) (lf 18144022470681)) (lf 1613893) (lf 68725718491165) (lf 14093884496544902529118)))) (node (node (node (node (lf 9798992004) (lf 3350935) (lf 9798992004) (lf 9798992004)) (node (lf 88521357631641) (lf 138551887888456) (lf 88521357631641) (lf 88521357631641)) (lf 56629748359175) (lf 9298167940976811344076)) (node (node (lf 15944059559941) (lf 3342661) (lf 15944059559941) (lf 15944059559941)) (lf 1532079) (lf 1695823) (lf 1859683)) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607913) (lf 14295916691) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 126454307012636) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138605) (lf 136903762043081) (lf 7986798679))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677861009) (lf 136354475212896) (lf 106113677861009) (lf 106113677861009)) (lf 963883583378350214) (lf 69825364451415)) (node (node (lf 9961593105863934074886) (lf 3178833) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 16040714439) (lf 108203214755541699262988326)) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (lf 103366241173668) (lf 990910679573217428) (lf 13577312605488510992432)) (node (node (lf 103914386186389) (lf 139648580960286) (lf 103914386186389) (lf 103914386186389)) (lf 69823350956063) (lf 9150562459341049888920) (lf 8389615707))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (lf 12148121765) (lf 119311039013061) (lf 140202833862815)) (node (node (lf 114910844690577) (lf 3440987) (lf 114910844690577) (lf 114910844690577)) (lf 11879702671) (lf 62128917192721) (lf 62129453998121)) (node (node (lf 118207768879239) (lf 109960827043856) (lf 118207768879239) (lf 118207768879239)) (lf 8254890043) (lf 9076798002144061571222) (lf 974931)) (node (node (lf 88521357615255) (lf 117659824472116) (lf 88521357615255) (lf 88521357615255)) (lf 35738356260897) (lf 68725718605909) (lf 114852565098911132447113276))) (node (node (node (lf 110510650499207) (lf 3522869) (lf 110510650499207) (lf 110510650499207)) (lf 89464347790445215167578120) (lf 6241787981) (lf 53332690051105)) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 132505178546321) (lf 16980484301)) (node (node (lf 119307817394325) (lf 117657945423896) (lf 119307817394325) (lf 119307817394325)) (lf 35738221977629) (lf 66526963769429) (lf 1859795)) (node (node (lf 18144022437905) (lf 2080894) (lf 18144022437905) (lf 18144022437905)) (lf 1459212463857246212) (lf 123709890978005) (lf 14093884494345342271550)))) (node (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 88521357598865) (lf 126458065109076) (lf 88521357598865) (lf 88521357598865)) (lf 12027736550504854511622) (lf 9298154428528259072156)) (node (node (lf 86321394720901) (lf 3408201) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 6375989319) (lf 15906414757)) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320592) (lf 1744981) (lf 140203773255855)) (node (node (lf 981886983818403986) (lf 139648446742556) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472877) (lf 136904298930389) (lf 17114783975))) (node (node (node (lf 4764803079) (lf 3277083) (lf 4764803079) (lf 4764803079)) (node (lf 7084274890716363292816) (lf 138553901154406) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1646665) (lf 52232641437727)) (node (node (lf 113809185431687) (lf 3424597) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 8781650092566125265038) (lf 1071983720075411622)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 1761367) (lf 132507057660081)) (node (node (lf 6936696433977169445004) (lf 109962437656616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11732696719620923932702) (lf 6376087635) (lf 17114833147))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 7969930299079227113608) (lf 140202699579599)) (node (node (lf 7674638256168252850316) (lf 3211615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 132505178595529) (lf 1941613)) (node (node (lf 963857191810515078) (lf 131951059927056) (lf 963857191810515078) (lf 963857191810515078)) (lf 16845873339) (lf 1777753) (lf 1007667)) (node (node (lf 122606218043535) (lf 136351522422836) (lf 122606218043535) (lf 122606218043535)) (lf 106115691421857) (lf 68725987057749) (lf 139105000063196))) (node (node (node (lf 84122371432581) (lf 3244351) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 7315628109) (lf 12986944728738600517664)) (node (node (lf 15944596496403) (lf 3178861) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 136349643374616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311901) (lf 66526426865689) (lf 8389599349)) (node (node (lf 53328528793617) (lf 123158187999296) (lf 53328528793617) (lf 53328528793617)) (lf 117111478853765) (lf 121510733455517) (lf 1148555360443547838)))) (node (node (node (node (lf 10000343173) (lf 3244303) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954577) (lf 139652204838996) (lf 123705863954577) (lf 123705863954577)) (lf 127008023060679) (lf 69825498701915)) (node (node (lf 112711552868493) (lf 3162443) (lf 112711552868493) (lf 112711552868493)) (lf 7315234853) (lf 6375989263) (lf 129757540286628)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 102762089264516544363790356) (lf 1144046262788145326)) (node (node (lf 51129237069845) (lf 109961766567966) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971869) (lf 136903762026649) (lf 13872496543863466164312))) (node (node (node (lf 2617434119) (lf 3359007) (lf 2617434119) (lf 2617434119)) (node (lf 1315075283132653572) (lf 139654083887216) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 57729796874309) (lf 105785658228184424664121374)) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 62128917192783) (lf 66528037642343)) (node (node (lf 47830836371475) (lf 3506559) (lf 47830836371475) (lf 47830836371475)) (lf 3557105689) (lf 103367511405016791359471638) (lf 1085498367919390896)) (node (node (lf 8117414157133615890572) (lf 131952670539816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691307167) (lf 16846135515) (lf 17114816699))) (node (node (node (lf 40133315338245) (lf 3326251) (lf 40133315338245) (lf 40133315338245)) (lf 1324114368627269638) (lf 972891882211803272) (lf 9371954918371161194702)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 123709085556937) (lf 1639371844329504812)) (node (node (lf 18143619751945) (lf 85772107743256) (lf 18143619751945) (lf 18143619751945)) (lf 16845856923) (lf 48934106603545) (lf 111830139851395718072385586)) (node (node (lf 8191210140627843104910) (lf 1638472) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115624304816) (lf 68725987057693) (lf 139104060407996))) (node (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (lf 96768366002312) (lf 15906513101) (lf 123709890961617)) (node (node (lf 46732801122323) (lf 3244399) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 1728595) (lf 69826572574767)) (node (node (lf 972865490711117960) (lf 92369446043676) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570745373) (lf 66526426767385) (lf 8389566517)) (node (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 13758931077) (lf 123709890928797) (lf 3162371))))) (node (node (node (node (node (lf 1106053) (lf 3260675) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 126457259802696) (lf 53330676293657) (lf 53330676293657)) (lf 56630151028807) (lf 121510330736797)) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 163831125229612) (lf 15906611405) (lf 1013431976714698912)) (node (node (lf 46731190509573) (lf 3375473) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 5839151123) (lf 132507192058063)) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 123709622509769) (lf 8121147479))) (node (node (node (lf 11074183301) (lf 3211543) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 139652339056726) (lf 106113677893777) (lf 106113677893777)) (lf 127007486173319) (lf 69825498701903)) (node (node (lf 918828892453732493) (lf 3342667) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686285) (lf 16040730831) (lf 61029808365639)) (node (node (lf 99516339626117) (lf 3219847) (lf 99516339626117) (lf 99516339626117)) (lf 93091568025196665124454420) (lf 121510599237781) (lf 62129856913489)) (node (node (lf 88521223397525) (lf 131951999451166) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 9150593986187843240136) (lf 2040024))) (node (node (node (lf 10134610055) (lf 3326245) (lf 10134610055) (lf 10134610055)) (lf 12148088997) (lf 99135754527527676485861384) (lf 140202833862871)) (node (node (lf 44533509398543) (lf 3539287) (lf 44533509398543) (lf 44533509398543)) (lf 91277957943850287122137102) (lf 62128917192777) (lf 57731273269289)) (node (node (lf 118207768879251) (lf 98965710602256) (lf 118207768879251) (lf 118207768879251)) (lf 8120705049) (lf 122609976533143) (lf 958547)) (node (node (lf 86441664369572614550798358) (lf 105565196386356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 864796144299262110) (lf 53332555817045) (lf 14020088513050675347516))) (node (node (node (lf 79790579942186610048679940) (lf 3391797) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 95668787273862) (lf 14631420108) (lf 9371950412022486253726)) (node (node (lf 10403094675) (lf 3228003) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 132505178579089) (lf 139104396091597)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860085) (lf 48934106505241) (lf 2056419)) (node (node (lf 18144022470673) (lf 1966192) (lf 18144022470673) (lf 18144022470673)) (lf 46734412161093) (lf 105180088500219139439820828) (lf 14093884496544902529086)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 88521357631633) (lf 139651399532616) (lf 88521357631633) (lf 88521357631633)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (lf 12483674284) (lf 5436465223) (lf 23757373539)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 14698602707) (lf 132507191861423)) (node (node (lf 120409073901723) (lf 131951865233436) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138589) (lf 119311441666201) (lf 17114800375))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 123705863905425) (lf 138553498501216) (lf 123705863905425) (lf 123705863905425)) (lf 1035941177416278150) (lf 52232909938719)) (node (node (lf 9961593105864873598982) (lf 3211601) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218149) (lf 13893165199) (lf 108203214782563847118569510)) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241173652) (lf 972894631594852500) (lf 13577312605488242360368)) (node (node (lf 103914386186381) (lf 98967321215016) (lf 103914386186381) (lf 103914386186381)) (lf 69823216705567) (lf 9150593986187708924056) (lf 8389615675))) (node (node (node (lf 13355901063) (lf 3326247) (lf 13355901063) (lf 13355901063)) (lf 11611185285) (lf 119310502109321) (lf 140202699612375)) (node (node (lf 6493974569610265067656) (lf 3178845) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 101553901283135817486237712) (lf 66527500509225)) (node (node (lf 118208171532435) (lf 116557896908816) (lf 118208171532435) (lf 118208171532435)) (lf 4228341811) (lf 9076770979996205891734) (lf 974899)) (node (node (lf 105014166282391) (lf 123157382692916) (lf 105014166282391) (lf 105014166282391)) (lf 4362592305) (lf 51133398294557) (lf 14020088509751603462204))) (node (node (node (lf 92919001325703) (lf 3178813) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824421) (lf 7315529805) (lf 53332689952801)) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 132506252353681) (lf 16980484269)) (node (node (lf 119307280490633) (lf 123155503644696) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311925) (lf 53332287332377) (lf 1859763)) (node (node (lf 35736342749209) (lf 109964048269376) (lf 35736342749209) (lf 35736342749209)) (lf 117111747322053) (lf 139103322218715) (lf 115457101795695841518534718)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910169) (lf 131955623329876) (lf 106113677910169) (lf 106113677910169)) (lf 118211393167559) (lf 9298167940976408625308)) (node (node (lf 95117487743109) (lf 3424585) (lf 95117487743109) (lf 95117487743109)) (lf 3288702989) (lf 7449731143) (lf 15839543492)) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 51132995625029) (lf 1144046262788341966)) (node (node (lf 981886983952621714) (lf 98966650126366) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472861) (lf 123709622493337) (lf 17114783959))) (node (node (node (lf 1543626759) (lf 3293467) (lf 1543626759) (lf 1543626759)) (node (lf 8264866511433774596240) (lf 139653412798566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 44535120453701) (lf 69825364418591)) (node (node (lf 96217938927759) (lf 3473749) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488437388) (lf 1712209) (lf 1108012517094375590)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 4362510377) (lf 103367511432038939215151174) (lf 132507124990160)) (node (node (lf 8117288054694580748428) (lf 116559507521576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11732696719620923834398) (lf 8255168603) (lf 16980599003))) (node (node (node (lf 40133315338247) (lf 3244331) (lf 40133315338247) (lf 40133315338247)) (lf 56628003282983) (lf 936859236700815496) (lf 122609976598687)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 114912858284177) (lf 68727060930637)) (node (node (lf 1253401) (lf 136349106503696) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 53332287348821) (lf 811091)) (node (node (lf 7010483411371519295630) (lf 138550545711156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691323553) (lf 53332555767837) (lf 139105000063164))) (node (node (node (lf 92918464454789) (lf 3277119) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 100344827939109294114897932) (lf 12986944728738600452128)) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (lf 97318524493969) (lf 8855446076609906966672) (lf 62129856897103)) (node (node (lf 972865490711134356) (lf 138548666662936) (lf 972865490711134356) (lf 972865490711134356)) (lf 33538661785629) (lf 66526963769417) (lf 8121131093)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (lf 13490495621) (lf 139103053766813) (lf 1148555359906676926)))) (node (node (node (node (lf 11074084997) (lf 3326223) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454623) (lf 123159664394326) (lf 123708011454623) (lf 123708011454623)) (lf 118210990497927) (lf 53332690034719)) (node (node (lf 95118293049477) (lf 3195211) (lf 95118293049477) (lf 95118293049477)) (lf 4094009357) (lf 7449731087) (lf 15839297700)) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 102762974726248130400632852) (lf 1144045712428351662)) (node (node (lf 33537319477269) (lf 116558836432926) (lf 33537319477269) (lf 33537319477269)) (lf 139100905906333) (lf 136904298930377) (lf 16712122584))) (node (node (node (lf 4764917767) (lf 3522847) (lf 4764917767) (lf 4764917767)) (node (lf 1315079681447600132) (lf 138555109113976) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 99135754527527676485877828) (lf 105785658223678075989245982)) (node (node (lf 113810124955783) (lf 3408215) (lf 113810124955783) (lf 113810124955783)) (lf 7449485359) (lf 53331750412305) (lf 62129454243913)) (node (node (lf 47830836371463) (lf 3539327) (lf 47830836371463) (lf 47830836371463)) (lf 8120606761) (lf 103367511432038939215052822) (lf 132507124760752)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 140200686117039) (lf 14832853147) (lf 16846119099))) (node (node (node (lf 40133852209157) (lf 3440943) (lf 40133852209157) (lf 40133852209157)) (lf 96218610196615) (lf 181425459019852) (lf 8265145767599913156766)) (node (node (lf 1812111379) (lf 3473761) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 132505178579145) (lf 1639378441399271468)) (node (node (lf 2214797321) (lf 86871619387416) (lf 2214797321) (lf 2214797321)) (lf 9224227824150620029082) (lf 53332287348809) (lf 2056439)) (node (node (lf 8191210140627843072142) (lf 1736788) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115624304800) (lf 68725718556749) (lf 2089087))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 92919001391241) (lf 92919001391241)) (lf 96768365985928) (lf 14027432077) (lf 123709890961569)) (node (node (lf 46731190542357) (lf 3260783) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 5839167571) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 98966515908636) (lf 32437673631771) (lf 32437673631771)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 7852433461)) (node (node (lf 53328528777233) (lf 139650862661696) (lf 53328528777233) (lf 53328528777233)) (lf 14295801989) (lf 139103322218701) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 131954818023496) (lf 53330676293649) (lf 53330676293649)) (lf 56630687899719) (lf 139103053717661)) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433773) (lf 15906480269) (lf 1013431976446263456)) (node (node (lf 46732801187861) (lf 3408241) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 14430150867) (lf 132507192058031)) (node (node (lf 120407194837147) (lf 117658213859356) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 136904298930391) (lf 8523800679))) (node (node (node (lf 13221666949) (lf 3227927) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 127008023044231) (lf 53332689936415)) (node (node (lf 918828892453707908) (lf 3391821) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 14027448463) (lf 108203214782563847118798918)) (node (node (lf 117108525670533) (lf 3375485) (lf 117108525670533) (lf 117108525670533)) (lf 103915996995749) (lf 119311307415701) (lf 62129856716849)) (node (node (lf 103914654638235) (lf 136350046027806) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956091) (lf 8265118743802991411352) (lf 2056315))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (lf 11342749829) (lf 114912455614661) (lf 123710025162911)) (node (node (lf 82209907429028706310520840) (lf 3359067) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702695) (lf 53331750363153) (lf 66528037642313)) (node (node (lf 87421443301511) (lf 1179664) (lf 87421443301511) (lf 87421443301511)) (lf 8120508441) (lf 9076798002144061571270) (lf 1007735)) (node (node (lf 86441664369572614550798350) (lf 109963242962996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1144019321196232862) (lf 68725987057755) (lf 14020088513050675216444))) (node (node (node (lf 84122371432583) (lf 3424565) (lf 84122371432583) (lf 84122371432583)) (lf 126455515504774) (lf 1679437) (lf 1843297)) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 119307817394327) (lf 109961363914776) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860061) (lf 66526426882073) (lf 2056403)) (node (node (lf 35736342749213) (lf 2031736) (lf 35736342749213) (lf 35736342749213)) (lf 46734143692805) (lf 105181121531399715726917660) (lf 14093884496544902398014)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910173) (lf 117661971955796) (lf 106113677910173) (lf 106113677910173)) (lf 56630687883271) (lf 9298167940976811344028)) (node (node (lf 42333143965709) (lf 3342663) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 6376005711) (lf 1892579)) (node (node (lf 99516071190675) (lf 3506545) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 14430134419) (lf 140203773452495)) (node (node (lf 837756402579759250) (lf 136349911810076) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 136903762043033) (lf 16712130791))) (node (node (node (lf 1543577607) (lf 3522841) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (lf 1035945575462789254) (lf 69825364451359)) (node (node (lf 87420906365063) (lf 3375445) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 16040845519) (lf 1108016365720846534)) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99517749035156) (lf 990909030104334484) (lf 13577312604388730732592)) (node (node (lf 121508719763613) (lf 1376296) (lf 121508719763613) (lf 121508719763613)) (lf 69823216607263) (lf 1794139) (lf 8523833435))) (node (node (node (lf 13356032135) (lf 3522857) (lf 13356032135) (lf 13356032135)) (lf 12148056197) (lf 119311039013001) (lf 122610245099679)) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 101553901350691461298487312) (lf 13282196226605860044840)) (node (node (lf 118208171532423) (lf 117657408552976) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 9076798002144061472918) (lf 1007715)) (node (node (lf 87421577519247) (lf 126455917625396) (lf 87421577519247) (lf 87421577519247)) (lf 4362592289) (lf 68725718605853) (lf 139105067180221))) (node (node (node (lf 110511187370119) (lf 3326269) (lf 110511187370119) (lf 110511187370119)) (lf 92919941079177) (lf 6241755205) (lf 53332555735073)) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91880723694654925561987088) (lf 8855446076609906966728) (lf 1135039063399170220)) (node (node (lf 119307817394313) (lf 126454038577176) (lf 119307817394313) (lf 119307817394313)) (lf 35738221912093) (lf 66526426865737) (lf 1728691)) (node (node (lf 53328528793625) (lf 116561118134336) (lf 53328528793625) (lf 53328528793625)) (lf 13758963909) (lf 123709890977949) (lf 1148555360443678942)))) (node (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 136353669906516) (lf 123705863954585) (lf 123705863954585)) (lf 127007486189767) (lf 1826911)) (node (node (lf 95118293082253) (lf 3457353) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 5302181903) (lf 15839543460)) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (lf 1378133375302656018) (lf 51132995510293) (lf 1144046262788341934)) (node (node (lf 1286173) (lf 1294366) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 136903762026697) (lf 16577781975))) (node (node (node (lf 2617368583) (lf 3326235) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671624773776) (lf 136355548954736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 40136939708425) (lf 69825364353055)) (node (node (lf 113810124972175) (lf 3490133) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 53331750412361) (lf 1108016365720617126)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 4362510361) (lf 103366625961301253300994070) (lf 132507124990128)) (node (node (lf 8117414157133615939732) (lf 123156577386536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 104576584825608357357961242) (lf 16980598971))) (node (node (node (lf 40133852209159) (lf 3260715) (lf 40133852209159) (lf 40133852209159)) (lf 56628003266567) (lf 972888033719779464) (lf 140202699579551)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 18143619768341) (lf 138548129792016) (lf 18143619768341) (lf 18143619768341)) (lf 16845889723) (lf 48934106603593) (lf 811059)) (node (node (lf 8191075032088930599054) (lf 139650057355316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557105825) (lf 68725987057741) (lf 139104999932092))) (node (node (node (lf 92919001325701) (lf 3309887) (lf 92919001325701) (lf 92919001325701)) (lf 96768366002340) (lf 14027432133) (lf 12986944728738332016672)) (node (node (lf 29139004465171) (lf 3342701) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 8855446076609906933904) (lf 62129856897071)) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570810925) (lf 53332287234073) (lf 8121131061)) (node (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 14295867589) (lf 123709890928845) (lf 1148553160883421374)))) (node (node (node (node (lf 13221568645) (lf 3522833) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 127007083520135) (lf 53332690001999)) (node (node (lf 112710479093893) (lf 3244363) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 100949364644900102929432590) (lf 1892455)) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 102762974708232082422267924) (lf 1974385)) (node (node (lf 33537050976269) (lf 117658348077086) (lf 33537050976269) (lf 33537050976269)) (lf 7084401006900703232156) (lf 123709622395033) (lf 2040054))) (node (node (node (lf 10134560903) (lf 3326241) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 99135164195684672269221896) (lf 123710025195735)) (node (node (lf 113811198828687) (lf 3424599) (lf 113811198828687) (lf 113811198828687)) (lf 4228243495) (lf 53331750395977) (lf 62129454243881)) (node (node (lf 10256524826167014998022) (lf 83572547584016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8120606745) (lf 122610110881991) (lf 132506990543024)) (node (node (lf 34636831121435) (lf 138549740404776) (lf 34636831121435) (lf 34636831121435)) (lf 140200686117023) (lf 14967070875) (lf 2072701))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 1695949) (lf 9371954918371161194654)) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 114912724066449) (lf 16980517101)) (node (node (lf 84628054144109948558278664) (lf 92369177608216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1548349) (lf 66526963769431) (lf 2023651)) (node (node (lf 8191210140077751713934) (lf 1753174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115624206496) (lf 51132995575837) (lf 69827243663455))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 110511187435657) (lf 110511187435657)) (lf 385069) (lf 14832738501) (lf 1013431976714764496)) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 6107603027) (lf 69826438291503)) (node (node (lf 50029859676187) (lf 1277980) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187765) (lf 119311441764553) (lf 2023543)) (node (node (lf 53330676293661) (lf 116561655005256) (lf 53330676293661) (lf 53330676293661)) (lf 954875284611965060) (lf 123709890863261) (lf 3195139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27fa521c343135d 0x14d2522c5750ad6 0x14d2523c4070aba 0x2792524c40d0c3e) (w 0x29364f18a4b8d76 0x293e507855f1421 0x293c2b585591439 0x19c039800a949f)) (q (w 0x9241cb833294a3 0x90c1994a53824a 0x1ea43f34a55824a 0x296627e853894af) (w 0x296e3e187510a31 0x29761dc83bd0519 0x297e3a587510fcd 0x298603780790015))) (q (q (w 0x14de29e874b0a6d 0xcb229ec4830145 0x194c2a34a63871a 0x24d445d4a658f2a) (w 0x24a2534c89114cf 0x29b646c8a6b9256 0x302537c6730f86 0x1bcc3f24a7185b2)) (q (w 0x29c05980d094e7 0x1d9c3f74a7588ca 0x1b7c3e94a778ec2 0x63a53dc7b514f3) (w 0x20b20d2c1a501ca 0x19042324a7d94ce 0x1f4a540c64914ff 0x155c28e4a838f66)))) (q (q (q (w 0x1e542a54a8589fa 0x2a544c149150f 0x24ca545c10f023e 0x2a3e4938a8d926a) (w 0x18d43e38a918fce 0x2a549c7a90f12 0x2a5e0a18a95828e 0x15262a487610a9d)) (q (w 0x14b22a7c643082a 0x241a54cc12b07e6 0x241e39487c314d6 0x2a6e4e886df13a9) (w 0x5e254ec75d0fa5 0xeec1464a9f842e 0x8540bc4aa1876e 0x166c2d189fe9547))) (q (q (w 0x28242cc8a16954b 0x165c4b44aa5954a 0x2a9e552897312ce 0x2aa62d185a11405) (w 0x2aa4515859f1411 0x259c2ce896c9553 0x2452554caa912e6 0x1f5a555c933126a)) (q (w 0x48c2954aad8f66 0x22ec49a88ae955f 0x2ace492889c9563 0x2ad611782151341) (w 0xe3c5564ab782f2 0x2aee49a88d69573 0x2afe33b8abd9266 0x1d6e40a89110eb5))))) (q (q (q (q (w 0x27ca488c55f0ced 0x85c4cc4ab7956e 0x2ade0bc8ab7045e 0x2302560c41d00a1) (w 0x279a561c8ef121a 0x24ac4584ac58f4a 0x1a52564c8d9158f 0x16644f74acb8dbe)) (q (w 0x2aec45d4acd93da 0x1ad2567c5351577 0x238446f4ad18836 0xf4433b888111bf) (w 0x2b5620d854c95a7 0x1f8a56bc91b1165 0x24ea56cc5350ea2 0xfb42944adb9022))) (q (q (w 0x28342cf8a2e95bb 0x266c2cf89a095bf 0x2b8e3d987d495c3 0x2772572c41d0a91) (w 0x2b92573c9db0b32 0x24d443e4ae98c8a 0x2bb6110897895d7 0x752577c825027d)) (q (w 0x8fc1464af18416 0x25f4091898495e7 0x2bde3b1832c95eb 0x14c257cc2ff0519) (w 0xc2c1f04afb87da 0x2bfe10581d695fb 0x2c064c1859f1311 0x2c0e4ff8123138d)))) (q (q (q (w 0x2772582c9351209 0x1f6a583c9c30246 0x48c50d4b098dbe 0x9141954b0b93ae) (w 0x216446a88a2961b 0x1e82587c28508ba 0x28245008b118f22 0x2c5618d832c9627)) (q (w 0x45c0054b17822e 0x125c24e8ad89633 0x2b6618583da892f 0x1cda58dc41d0015) (w 0x2c7e36f8b1d8e16 0x1482590c38f0fad 0xf7a28dc51b0e8a 0x216a591c215077e))) (q (q (w 0x14aa42dc2851016 0x13c13c4b258a0e 0x8fc52e83da964f 0xe6c3eb4b29871e) (w 0x2cb63c48a3e9657 0x2a22597c7b70519 0x244c4134a898cae 0x46c08e89c8904f)) (q (w 0x181c2954af595ea 0x115c23b84589663 0x20ae405882a9667 0x219259ac2a10519) (w 0x168c51148659256 0x163c5004b378b1a 0x22d259bcb371412 0x2b2433c4b39921a)))))) (q (q (q (q (q (w 0x2bae57589329677 0x22da290cb3b0a41 0x1bb41464b3d91c2 0x273411789c4967f) (w 0x287411789f09683 0x2d16185827c9687 0x2d1e111822113e5 0x245a5a4c91b1231)) (q (w 0x18fc5724b4b958e 0x2d3e2f58464969b 0x24d44754b518bee 0x2d4e3d787e691d7) (w 0x1cda5aac7b50b81 0x17d42324b578dbe 0x216642c828496b3 0x24ca5adc78d0f41))) (q (q (w 0x98413d4b05960a 0x2d7e3008b2a96bb 0x12a42dc847f08c9 0x1c625b0c6870d12) (w 0x1fbc3f98b6385ae 0x2a045b3c7b916cb 0x2da626884db08ca 0x9f25b5cb4b0f35)) (q (w 0x14e25b6c2ff047e 0x22ec4998b6f94be 0x157c33b88d7102a 0x2dc60a2800a9267) (w 0x46c0bd4b738296 0x2a5c4ce4b758442 0x24ce310893296ef 0xf825bcc30b04f5)))) (q (q (q (w 0x24b25bdc221072a 0x4ac58c4b7d9236 0x2dfe2ed87c69633 0x14b257dc60515f5) (w 0x1e3c3d14b8187e2 0x2e160fe86749707 0x1a525c3c7470f8d 0x2e2e23b8b8988f6)) (q (w 0x2e364ed856913b9 0x2e3e08c810d0015 0x3325c8c11902f5 0x16fc32d41a98352) (w 0x196e1f886988b7f 0x1e8a5c9c7bd0ee1 0x7d44ae4b958b2e 0x2e6648d88be972f))) (q (q (w 0x2e7629a8b9b9272 0x236c5cfc91b1129 0x19dc5d1c4431743 0x2e9e3d987ee974b) (w 0x21545d4c9131001 0xf8c34a4bab8006 0x1ff444383ea975b 0x1bba5d7c45d1136)) (q (w 0x2ec634a8699055a 0x1bbc15382ad04f9 0xe1c1cc828c9767 0xc5d4889e976b) (w 0x1b4c3e24ba988ba 0x2ee646f8676976f 0x2eee40689290f8d 0x19e45deca6d0f8d))))) (q (q (q (q (w 0x2f063108534977f 0x24ac4494bc38f12 0x17d42e04bc59162 0x1bac34a45f5830e) (w 0x2f263758696978f 0x2f2e18e87b70ee1 0xa325e6c24b0655 0x2d621cec389073a)) (q (w 0x2af43f346098c12 0x2026405880896b3 0x19c2405c04f04c9 0x249a5e7c93b11be) (w 0x23844614bd194ce 0x1ff444383e89187 0x2f4e22e889b110f 0x1f9a58ac1131629))) (q (q (w 0x295a5eac3a50f4e 0x24e433987c70796 0x205440788d7124e 0x1e2429a88bb117e) (w 0x174c3bc87a909fa 0x20563d487c28797 0x1dc25ebc2390d31 0x41c28e4bd98f6a)) (q (w 0x1e7a5edc77d0baa 0xf8c34c4bdd8f1e 0x1ea43e34bdf8a32 0x2f8e536867897c3) (w 0x19ca567cacf0ce5 0x24b43e14be59592 0x2f9e28e88b3101e 0x14725f4c4c50cf1)))) (q (q (q (w 0x2ef43394beb89fa 0x1cf4153873497db 0x2fc655d867297df 0x22625f9c7bb0519) (w 0x204c4174bf591c2 0xf7c1c88aa097ef 0x19da5fcc20f07c2 0x3f44be4bfb8996)) (q (w 0x236425a867897fb 0x300656b892c97ff 0x1b4c1f187c30a36 0x300e3bc86970d32) (w 0x30163e387510a39 0x203c408892d116e 0xa408c86710d2 0x2042400c8031002))) (q (q (w 0x22cc28e48038ef2 0x2ac45e0480f901e 0x204627e87890a3a 0x219e16782c707b5) (w 0x240a459c50d1725 0x11c43e1490390b6 0x1ff447986da9783 0x1ce2603c45d1136)) (q (w 0x9144d74c09896a 0x303634c8c0b9386 0x146a607c1011385 0x204c4274c1181e2) (w 0x304e18d800a909f 0x1f9260ac25f0519 0xb7439183d9074a 0x131436584428e47))))))) (q (q (q (q (q (q (w 0x21aa60cc063182f 0x2eac142486b9026 0xcb41278c129757 0x12041ff4c1b8666) (w 0x2e865d08678983b 0xa1260fc4c50879 0x227c22e485590aa 0x30861bf828c913f)) (q (w 0x308e1cb83850519 0x1464612c7510f8d 0x203640688b11252 0x2374485c90d1215) (w 0x309e33c872f1253 0x1ee432881870b81 0x30ae2ea85209853 0x2762616c2a90659))) (q (q (w 0x270a617c9af0682 0x225a618c9d9066e 0x4045fe4c33921a 0x1314265894a97fb) (w 0x30de04981ba986b 0x1a5a61cc6ed0fb1 0x7ec4c04c3b8dda 0x1d4c3f34c3d840a)) (q (w 0x1ff43fd8002987f 0xc44387fa8ffb 0x221e2ea86728ff7 0xf2a620c1fb0ce5) (w 0x2fc45e143cb8c42 0x204c45c4c438c42 0x31163d987f09027 0x25fa623c4fd1785)))) (q (q (q (w 0x4dc4cb4c498baa 0x313600f800a9897 0x2a627c50b0015 0xff434c4c51849e) (w 0x31562c087a298a7 0x6da62bc0290015 0x25c0694c598306 0x317630b8a8698b7)) (q (w 0x317e29b8abb0ced 0x116a630c3fd0a61 0xfc42944c6387e2 0x319e1e087f898cb) (w 0x41c3be85d51021 0x31ae099817098d3 0x1e8a636c59b0f45 0x11f42774c6f8b46))) (q (q (w 0x26ba638c0d5019a 0x2cec5ed4c73866a 0x1e9259dc4fd0baa 0x82c0ba4c758b46) (w 0xde40f48bec98ef 0x240c3804c798ef6 0xd9424882c31207 0x1f8c52b829f0e42)) (q (w 0x24e43e187c70ce2 0x24d448d892711ae 0x1e2462388bb117e 0x31ee2e987a90ef6) (w 0xd661ad83590ee1 0x1f121adc62118f5 0x19c263dc6d706ee 0x14c0b84c7d9576))))) (q (q (q (q (w 0x2e6429a4c7f8266 0x117455988d29903 0x319a31ec63d1567 0xb440604c678f76) (w 0x3216041817a9907 0x132c4a34c878b46 0x30861c58c209913 0x277a645c24f065d)) (q (w 0x300428c4c8d89fa 0x141c2964c8f8f9a 0x324e1058c869923 0x325631a83ab0fcd) (w 0x2a1464bcc010f8d 0x1dec1bc81070bc2 0x1cf423d87369933 0x327616880c29937))) (q (q (w 0x1fb6353874f0fd9 0x159420386350a6d 0x32863aa86a6993f 0xbe46104ca38a76) (w 0x8c4652c3df07ba 0x13243f28947074a 0x25fa653c7a90de6 0x8a40af8ca981fa)) (q (w 0x17845424cab83c2 0x2972657c0fd195b 0xe341ee83e1060a 0x32ce3c6879e9963) (w 0x161c5884cb593d6 0x8746258caa996f 0x20bc4098cae9957 0x15941148cab12fe)))) (q (q (q (w 0xa8419548138ef2 0x20be15387d50ed2 0x78c64f8a7d02bd 0xf745508997026e) (w 0xab44bf87a50cfa 0xcb4195860101e2 0x15941c787d50fae 0x19f64f58cb713be)) (q (w 0x57c4cb81eb128d 0x3c41568aa1061e 0xcac1ee83e10d2a 0x25fc4f2838d065a) (w 0x110c65783e3194e 0x224445789390882 0x22fc49a891b105a 0x15943c5853b1176))) (q (q (w 0x204c3bc84fd080e 0x7ae4ed8cb713be 0xcac1ee824b1541 0x22ee2648442905b) (w 0x24ac4a389e51126 0xf7c45882f905f6 0x30844bf83bb195e 0x4dc4cb882d071a)) (q (w 0x15943bc881303d6 0x276c65b89df080e 0x2fc0ed41eb93d6 0x20b664b851c9027) (w 0x22fe3bc87a90bc2 0x1f8a53ec0b501a9 0x178428e4c978de6 0x5f40bf8b0e994f)))))) (q (q (q (q (q (w 0x5fe582872c82fb 0x1e82582c91b1271 0x2b6c52b4cab8b26 0x32be04b81ba95b7) (w 0xc4265cc7110519 0xf7c1ee82cd0546 0x32f65e284449977 0x32fe286863f0a8d)) (q (w 0x33061f082a10665 0x330e52c8ab10a39 0x33161c083910519 0x331e3568ac30a75) (w 0xf82664c0fd117d 0x32d44f34ccb8452 0x279a667c347199b 0x27a2668c3470f3e))) (q (q (w 0x18c362867d03d6 0x164c2ce89dd13b6 0x1d8c3c789e30f4a 0x1f74668875d0ebe) (w 0xcec1a389e71386 0x19f6309867e83d7 0x334637e86ff161d 0x11020f5c1eb199d)) (q (w 0x246c4844a6994d2 0x9a40f58c2e9213 0x333e020817883d7 0x155c5428ab10a75) (w 0x2ac627e878b080e 0x47c0bd801d065d 0x335617d83de99a7 0x335e3d285a112c5)))) (q (q (q (w 0x1f1a66cc74f0d4d 0x136c3444cdb8bc2 0x30043e54cdd8bfa 0x30060f58cd68f97) (w 0x2a82582cb0511d9 0x337e1ee83e1060e 0x1a1a477c90d11dd 0x190c343490d8c8e)) (q (w 0x1e45c84ce189ae 0x5e400d817499c7 0x339e08d833299cb 0x5e40ba810f14a1) (w 0x242444a4a51845a 0x33a616383de912b 0x33ae1c58c211542 0xf741f083051541))) (q (q (w 0xbe405a82da99db 0xe2c6108ceb1542 0xc141f04ceb99da 0x32941de8a5d1842) (w 0xcb2678c23119df 0x2df448c4cf38ed2 0x1ea45bec79b0f8e 0x299c48a4cf58ee6)) (q (w 0x101c3cd853719ef 0x178467a4cf98ac6 0x1cf267dc7810ab2 0x3ac62b4cfd89ce) (w 0x1e6a67fc52b0a62 0x33dc29c4aab9556 0x156427e8d018f36 0x17e4300812e9a07))))) (q (q (q (q (w 0x341600280090fae 0x295a683c18506b9 0xcca684c7811556 0x258a685c01b003a) (w 0x2d2c28e41eb83d6 0xf72686c79b1697 0xb1c6104d0f845e 0x343e687822f07be)) (q (w 0x344636686c31409 0x344e3b987751431 0x165467a85e113b9 0x276a68ac7810aa6) (w 0x33d45b9856f00f2 0x1e0467d85e113be 0xc6c626852c9a2f 0x1b4c34d4c4d8ede))) (q (q (w 0x5c402082649a33 0xb3c02582649a37 0x347e5b58a849a3b 0x34863c287750bc2) (w 0x1f5c3ed87b7167d 0x2a164ed8a850b86 0x2a1259fc6df0fa9 0x1b3469089e916d6)) (q (w 0x1dd44ef89db0f0a 0x154c2c4859f12fe 0x5e4078811b160e 0x99461080411a36) (w 0x3474167822f063e 0x1bcc509426584d2 0x18d46844a85942a 0x28842038a069a37)))) (q (q (q (w 0x343c13289e69a3b 0x162464689dc84cb 0x3c41994c8d8b2a 0xe2c1f08d210542) (w 0x92c1994d0f94ba 0x22c465380f11a43 0x245c4cb892b1542 0x34241af879b0c6a)) (q (w 0x8bc68789eb1a2a 0x276c3c283a50aa6 0x16544ee87750b3e 0x119405980ce9a2b) (w 0x17b433d80a70622 0x5b454586eb0dbe 0xcb43ea87d7023e 0x20bc146831906ae))) (q (q (w 0x27a41c783e10592 0x2ce117897f1a2a 0xf8433dc2c91669 0xcb41998319166b) (w 0x2cc1c6811b1a2b 0x8bc13489db0d9a 0x10c35a40b38b3e 0x33061c58cc09a47)) (q (w 0x5c2692c0b313cd 0x1ae42158043009a 0x1fc43fb87650c92 0x349e2cf85890f26) (w 0x34a61178c2107b9 0x100447088990885 0x1db43cd86b9123e 0x27aa695c32d0ec6)))))))) (q (q (q (q (q (q (q (w 0x27a44bf8d2719f6 0x34ac1af838f071a 0x276c3c28553045e 0x16544ee87750b3e) (w 0x225c59c8ca69a4f 0x10041c7844313d2 0x2a2c4bf805107ba 0x3c408d816502da)) (q (w 0x279403084c91a4e 0xb3416582fb128e 0x154c1178d2905f2 0x1b342ca89dd0eea) (w 0x279c1ef859f13b6 0x994646822f1a4a 0x5b611783de82cb 0x2264470891f0f35))) (q (q (w 0x279403084c90886 0x34a417c82fb128e 0x278c3ba840702da 0x344405989dd13b6) (w 0x167c2ca85530f0a 0x277c646816513ce 0x2dac65340b38b12 0x33dc3cd41658ab2)) (q (w 0x225e3c28d0284cb 0x225a44cc1230a59 0x136406748e18eea 0x29c02286df0622) (w 0xa9c0b18a8b08ca 0x34542fe85ed0592 0x1f5c3ea83e107ba 0x2ce6117838f16be)))) (q (q (q (w 0x27ac45b863515b5 0xa844bf8a5d194e 0xcac1f080f10236 0x1dfc3b187751a2a) (w 0x22de1d2855909fa 0x29742f08a9313d5 0xd7c1c6838b12fe 0x8bc45b83a50eea)) (q (w 0x185c3fa89ea916f 0x2794364889719f6 0x308416682fb12fe 0xf741ef835f071a) (w 0x277c59c89e9116e 0x4cc54b8b73132e 0x334c3ae877504d2 0xc4245bc22f0ec6))) (q (q (w 0x2ce43ea86df14a2 0xb24417828d06ae 0xf7468a83e1023e 0x9a411789e9071e) (w 0x304a528cc010166 0x2ce61968adb9a16 0xe3408d8b75007e 0x323660089e69827)) (q (w 0x33de01f81631671 0xfc4681c56313b5 0x3ac2e1852d19ea 0x2dcc0058cff13be) (w 0x27746268cd3065e 0xd7c1c6897f1a2e 0x1e040b1803f19ee 0x1ae43b287f0989b))))) (q (q (q (q (w 0x11fc3094cf78f26 0x1a1c34484530b72 0x1db41954cff89ce 0x34963c986b49a2f) (w 0x114c34d875f16d1 0x1a5c3b287f496d3 0x2a065b483ef1502 0x1bbc26d84850d11)) (q (w 0xf7c1668cf71502 0xe2c610832914ba 0xa9c68b86969503 0xf741f08a5d0496) (w 0x1112540ccff1502 0x1db41974b698992 0x33fe283889899ef 0x1a22693c2cd0fe1))) (q (q (w 0x33dc34c4d2988f6 0x34b600e801f1a57 0x34c39d8487014d 0xb5c67e808909da) (w 0x34be17d83df05aa 0x5f2404c8090005 0x7940d081a3011a 0x5f63228548811b)) (q (w 0x68634787970d69 0x276c3f986cd1a1d 0x184c3dc8a81116e 0x1a1c34189eb08f2) (w 0x22f452c86170c6a 0x13f465388b11256 0x277c4cb87850ab2 0x2dcc54b804b009a)))) (q (q (q (w 0x47c0918b071516 0x5ec099897f01e2 0x8bc18f817916ea 0x1fda458c7730f7e) (w 0x4cc45b88970c2e 0x27741f88898912f 0x2241ef82cd112e 0x31344f58cf114ba)) (q (w 0x3ac69789e50d92 0x2dcc0058c2113be 0xfc6098d2d1672 0x8bc13481751982) (w 0xf72075c8b10ee6 0x33d4684835f074a 0x5f430b89eb0f02 0x347a44bc7730a92))) (q (q (w 0x15bc44b89df0f0a 0x178402189db0d9a 0x2a2c0b1897f14c2 0x3c408d810f160e) (w 0x8bc18f88b101d6 0x346c4cb40eb8ee6 0x1dcc52e8aa113d6 0x2cc0754163874a)) (q (w 0x2ce5288c01191a 0x1ab2075c5e112fd 0x1e2464a4897880e 0x22de1d58a929163) (w 0x1bcc1e88aeb0fd5 0x1cb444a844294a3 0x14d244ac4c90de6 0x996028840104ca)))))) (q (q (q (q (q (w 0x5963ba84fd02c9 0x1162540c6e10e75 0x30b41974a93883e 0x2426484891895d7) (w 0x276248cc645150d 0x304e4f38b398686 0x140a94c2d8166 0x1e946164c4d800e)) (q (w 0x3236379872a985b 0x22da0b2c78502c9 0x22de1b985e10ef2 0x220a660c34313cd) (w 0x24f41e88883910a 0x1b4c3d387d899e3 0x30b42d08c129a1f 0x33ec4ad40b38166))) (q (q (w 0x258a616c35f071a 0x101c6634d1b868e 0x1fc2663c7890de6 0x13f445f4d1f97e6) (w 0xf7a696c0fd0ab6 0x7aa697c21d1542 0x1409740b38166 0x2c143f541eb8012)) (q (w 0x1e2420386f30d5a 0x23b648d88ec9a63 0x14aa48dc34112c5 0xb345f94d338bf2) (w 0xe4c1c1828c9a6b 0x34263b98d089a6f 0x34e63be8107194d 0x330a69dc68f0d5d)))) (q (q (q (w 0x7c2964cc389fa 0x1d84090817b1a7b 0x350620385349a7f 0x32026a1c0611175) (w 0x20f2640c9390c6a 0xcf44f3483d910a 0xb5469b4d459386 0x35262d087a49a8f)) (q (w 0x2ce0598c011a89 0x2cb2600c59d0f49 0x1ea464a4b2d8f0a 0x27a41b9897e992b) (w 0x1fcc3858bf29a97 0x1b545e94d4d8fee 0x1b343648a069a9f 0xe2c18383e09aa3))) (q (q (w 0x35563b2869a9aa7 0x2fcc14683c10fe5 0xe3c68a83dc9aaf 0x1fd43ae87f69a2b) (w 0x1fde18d81528feb 0x29c26acc63514ad 0x8c29e4a718962 0x32760238c9c8a7b)) (q (w 0x153a641c0471905 0x1e4462a454f8b0a 0x33fe2c18cfe98ab 0x2ba2531c11b14c5) (w 0x1c45ae4ae98b0a 0x311e2aa8c4696bb 0x29ca523c78b148d 0x1e2c5244d5b8f0e))))) (q (q (q (q (w 0x35763c087e69493 0x327a60cc5771831 0x1de46534c9f826e 0x32563c48c94994f) (w 0x33d2417c399105d 0x1e246ac4cf58f02 0x20462aa88109ab3 0x2cea1e5c5550795)) (q (w 0x8646764b3b8aaa 0x125e318849699db 0xd6a499c7851265 0x176c63c435b8aaa) (w 0x2f9e3bc8be698f3 0x1fb267cc78b19f1 0x1e1c52847ed8f0e 0x34c635e8d3094a3))) (q (q (w 0x33aa663c6bd198d 0x1af444a4ceb8432 0x201e4038002912b 0xa3ffc7ff0005) (w 0x21441424003900a 0x21464298284900b 0xb12142c8570509 0x218c18b42c590ba)) (q (w 0x214e44d845c862f 0x117242bc89d08b9 0x228c22e485d9142 0x1176452845c90c7) (w 0x127a23ac8a708e9 0x231c2db449f9152 0x227646485b69137 0x1a322dbc8cb0b6d)))) (q (q (q (w 0x23a434648a191ca 0x1a36473868c9147 0x127a41dc9351075 0x24d444d449f926a) (w 0x11d649584749137 0x20e244ec92b1139 0x221440f4839910a 0x20164918804903f)) (q (w 0x1ffa429c92310a5 0x249442847ff924a 0x215e492885690a3 0x2122421c9131085) (w 0x244c44448499226 0x2226489888c910b 0x23f2446c9131141 0x23fc47848a191fe))) (q (q (w 0xe47f8002914b 0x2172142c8ff0509 0x235441a485d91fe 0x201e46a8806906b) (w 0x21e2431c8d510c5 0x21ec40e487990f6 0x211643d8844903b 0x213241bc87b106d)) (q (w 0x21ec411484d90f6 0x21be43d886e9047 0x20fa40cc87b1031 0x1554634483f90f6) (w 0x125e3c4849690f7 0x29d2453c6c119f1 0x139c63148a9800a 0x139c1fa845a918f))))))) (q (q (q (q (q (q (w 0xc6437183a09193 0x33dc199832f0d2e 0x138439a48cb848a 0xac43eb48d58dc2) (w 0x91418d832e91cb 0x23a6090800a91cf 0x139c22c48f18222 0x23fe19c89c291fb)) (q (w 0xf12489c7030e6d 0x1ecc5d387f305ae 0x14142048800878b 0x27aa491c5390a6e) (w 0x156452c49258756 0x2424397492b8f0a 0x24d636384c90f36 0x1ac4371825f17e5))) (q (q (w 0x1e4c38189130fe2 0xa8c69a4a758d1e 0x33e61de83de98d3 0x14ba69ac56d142d) (w 0x15dc5f44d5f87c6 0xb2416a80cc97d3 0x140427f8ba89ac3 0x359626284449ac7)) (q (w 0x14862ea80fd0a41 0x15425d0cba10889 0xa9c5974d678c2e 0x1fca597c7db0fae) (w 0xbe41464d698f66 0xe941ec4d6b860a 0x2d4e30d8b529adb 0x35be25d84c308b9)))) (q (q (q (w 0x4ba6b8c61d0ce5 0xc646834d73804e 0x1bc430b87ee9aeb 0x193c28685f49aef) (w 0x53407745f58f6a 0x60c18d8d798a1e 0x35ac4a34d7b8226 0x218c47a86dc9afb)) (q (w 0x360655e86729aff 0x360e2e2861b0ce5 0xed26c2c7951ad1 0x265a141c3b30506) (w 0x35c21d9c9eb077e 0x297c28e43b58b8a 0x236446b8ac7151a 0x19342324d718ce6))) (q (q (w 0x195c1df8d849b0f 0x362e24180a69b13 0x29926c6c41908a5 0x180c56e4d8f882a) (w 0x1ca468787e295bb 0x2bc04b80cc9a1f 0x364e26186789b23 0x250a6cac3ad0fcd)) (q (w 0x2b926cbc225041e 0x174c33c4ae5829e 0x2014436837c9b33 0x1f343e1834b10db) (w 0x366e32a85488697 0xd9c6cec7ad0f8d 0x36863ca87f89b3f 0xaee15d82bd0fc9))))) (q (q (q (q (w 0x22aa6d1c6e714b9 0x369626688ab90a6 0x1f326d3c2d31769 0xd846ce4da98526) (w 0x36b601e86aa9b57 0x36be1c7838d1321 0x1cf26d6c03b1b59 0x3cc2f44db18e06)) (q (w 0x217440088cf01ea 0x1da43eb40f3913e 0x1ec46ae4db38662 0x106c3574db5874e) (w 0x14ba6dcc7031b6f 0x195c4cb4dbb8a0e 0x36fe27584549b7b 0x189433b84910fc5))) (q (q (w 0x36f66de89ea9b83 0x36ea6d4c2971b51 0xc3c4a34dbb87c6 0x11fc3084dc393ca) (w 0x1b9c5714dc58a5a 0x11b452d4dc78732 0xdc45d54dc988d2 0x2e8e5d186789b97)) (q (w 0x1fa26e6c4ff0a31 0x35323f4c7eb0e8e 0x297468f47eb94ba 0x1c0268fc30705f6) (w 0x137423249019202 0x1edc3ea4dcf89a6 0x36066c08a569ba3 0x36145d382d71aad)))) (q (q (q (w 0x1b9c3ea4dd39b8e 0x2fb26eac28d176a 0x37663148dd78f52 0x218a6edc3c31a99) (w 0x227a6eec6250c36 0x30826efc6250c36 0x33b46758ca505ae 0x174c3394ceb8432)) (q (w 0xc1c17d828c9bc3 0x371e6e38a5c9bc7 0x27a26f2c769065d 0x109c2a64de78ba6) (w 0x37ae1c683329bd3 0x26ac4bc8cb11285 0x37b620a84649963 0x37be39789290ce9))) (q (q (w 0x11626f8c5071531 0x1142035c06b09d6 0x14b26f9c459003e 0x2b2428e4df5822e) (w 0x2e9a6fcc6731bef 0x114a5b1cd8516c6 0x2cac4bf4d85807e 0x2a6fdc5c30baa)) (q (w 0x2af43f14dfd8a1e 0x1ea43f14dff8ce6 0x1b943018a829c03 0x34e05a80d29c07) (w 0x12dc21e84930ced 0x2bc049800a9c0b 0x19da703c0d501ae 0x19342a34e098c4e)))))) (q (q (q (q (q (w 0x36e63ca8db89c17 0x2df63a5875116f9 0x1d1c706cb490f35 0x383e3398bed11b6) (w 0x652708c4ab0859 0x163c3d0419581d2 0x131433847a18f22 0x1854230860e9c27)) (q (w 0x185646f891e8c1f 0x165c3d24e158ce6 0x386626386769c2f 0x1a1a443c56b110d) (w 0x1ea44834e1b89a2 0xb5406049078de6 0x10c2060c1d903ae 0x13f46864e1d8952))) (q (q (w 0x1bc0054d0d8ab2 0x5d40bc810f1c3f 0x1e408f817a9c43 0x1e6a710ce211c47) (w 0x17e42984e258d82 0x38a648587289c4f 0x2cf43cd892f170d 0x1e6a5c3cac7122e)) (q (w 0x1b8c52e4e2b8ade 0x1e4c3818d1e9c5b 0x225620388949a3f 0x153432180430859) (w 0x1b5c5874e2f8a96 0x38ce369869c9c63 0x348a71ac4e108c9 0x16845ad4d238082)))) (q (q (q (w 0x38e62fb84649c6f 0x14e2536ca6d0ce9 0x2b3a71dc6731576 0xde47074e3d880e) (w 0x19da71fc7770bb6 0x31e2720c79b0c2a 0x24da63cc6290f52 0x18543cd4e439776)) (q (w 0x391e363879a9c8b 0x392636384c51c81 0x3462048c8190121 0x51c0bc481987c6) (w 0x393603382131c97 0x393e37a84050d4d 0x18a4728c6f30fd1 0x24a433c4e538756))) (q (q (w 0x1eac5874e558e5a 0x395e36b86d50f8e 0x38867108e2316e5 0x354c72cca5d07b9) (w 0x397672288869cb7 0x2d243e187470f35 0x397e46c88db14d6 0x39864d986c11371)) (q (w 0x398e0ba803f02f5 0x1a625f1cbe30f99 0x1ec45874e658ebe 0x1fa43f384950df6) (w 0x399e5338a8d0a6a 0x39a6371824b0d2d 0x14ba735c6c71375 0x1a3c34b4e6d8d26))))) (q (q (q (q (w 0x39c60fa8ace9cdf 0x295a739c68f0d29 0x15b46f04e758f12 0x39de283854c9bc3) (w 0x2fe273cc6d31811 0x2e9273dc3811ad6 0x181c556415982b2 0x2d643394e7d872a)) (q (w 0x4d409c880896b3 0x227c22e89231cff 0x100c24b849e9d03 0x125e5468a670df2) (w 0x325a24fcac30d4d 0x2a743cf4ac38f0e 0x141c2944c978dbe 0x3a163c48cc29d07))) (q (q (w 0x33b2743c58b0f45 0xb346624e7b9cf6 0x83c1df83dd0fea 0xe2c5e64e8997f2) (w 0x3a2e2c88c64979b 0x2c9244ac05f1129 0x23ac6514e8d8afa 0x12d43964ca394ce)) (q (w 0x139c39f46818d02 0x22ee02f88ba9d1f 0x16ce2d885b30a39 0xf841ee83550cf5) (w 0x3a4e34787709d23 0x19e274ac0771721 0xc6c62b4e9783f6 0x14bc74cc333065a)))) (q (q (q (w 0x3a76094838d1d37 0x18842ea81ff0ce5 0x1c2c3fa4e9f8aaa 0x1fd416c81dc9d43) (w 0x3a960f98bfa9d47 0x19fa557c595155d 0x14c2753c4e70b0a 0xcc2754c12707e6)) (q (w 0x105c3574eab849e 0xcca756c7930e1e 0x1c0c3f74eaf848a 0x160c5444eb18f26) (w 0x19243fa4eb38a0e 0x3ade1fa84529d6b 0x3ae61a8838d0325 0x94275dc7970a99))) (q (q (w 0xe543ed4ebd855a 0x3b061858b7a9d7f 0x5d2761c30b1645 0x20c0bb4ec5842a) (w 0x2b563cb8ad49d8f 0xcca764c3950fad 0xe4c3ea4e919d22 0x1a72765c6ed0f66)) (q (w 0x640b94ecd87e2 0x1a1a767c1190376 0x12a42a644d989b2 0x1f40b844a98a96) (w 0x11fc2964ed18426 0x37142954ed38a56 0x3b562108a649b8b 0x152a76bc5f70a61))))))))) (q (q (q (q (q (q (q (q (w 0x152276cc547009a 0x154276dc14f0846 0x1b7c34b4edd829e 0x3b86025854c9dbf) (w 0xcba771c2110d05 0x3b9e3b18ee5848a 0x3ba6283857f15b9 0x2cc2775c4230aa1)) (q (w 0x141c2c18b31823a 0x3bbe55083d89ddb 0x3aba778c4d308b5 0x12d43384ef3871e) (w 0x3bde20f84569deb 0x107c34782611a49 0x1d743b38ed89a4b 0x34a669487da9df3))) (q (q (w 0x2b9277dc22f0d05 0xfbc2294ae58c8e 0xe347574efd89b6 0x8a41c681b69dff) (w 0x1b7c2e187d29e03 0x3c16185873e9e07 0x43c18d850f01dd 0x2d342324f07828a)) (q (w 0x191433f4b4d8a9e 0x3c2e285852a9e13 0x3c3613b82cf07bd 0x1cea6e8c6df1ba1) (w 0x1e4464473b8592 0x107477e8b4c9193 0x2e025a6c06f0296 0x1a3c34c4efd8a16)))) (q (q (q (w 0x3c4631f8b549e1f 0x1702789c30907c1 0x1fd278ac6410f72 0x1f4a78bc4a3094a) (w 0x11dc23d85290ece 0x1e5c20d86b69e33 0xbb4264872c9e37 0x3c7e15886ee9e3b)) (q (w 0x3a1a790c50d1db1 0x143c56a4e878f22 0x3c8e55f87e895ab 0x35a792c5a70f49) (w 0x2cfa04cc4e50132 0x1cf2272c7b30736 0x129439b4f2789a6 0x1c3439b4f298e7e))) (q (q (w 0x1bc25184529e57 0x19ca796c14b0a92 0x3cc60f48f2f8c46 0x6da799c42d0a8d) (w 0x9e279ac2210236 0x2dac28c4f3784c2 0x2c9279cc5d316d7 0x3a0a592c1230b06)) (q (w 0x14342a54e8387e2 0x3cf63b586949e77 0x1a5279fc10f11cd 0x3af63b586991d7a) (w 0x3bf27a0c4e708b5 0x1bc0bc4f438222 0x38ae3ba8e2a9e8b 0x116a7a3c7b314f1))))) (q (q (q (q (w 0x17e42944f498106 0x3d362fc8a829e97 0x5da7a7c123065d 0x5e27a8c01f004e) (w 0x3d562cf8f538106 0x35d27abc5270d31 0x109c6fe4d758782 0x37f63cb85490a96)) (q (w 0xcaa7acc2cd0e35 0x2be27adc2450632 0xbdc39b4af985e6 0x3d763ed839d0e0e) (w 0x3d7e12f82f704f5 0x116c25580430861 0x7a45f24f6188a2 0x1aba7b1c5d517b6))) (q (q (w 0x1ea45374f658f26 0x9427b3c7790ba6 0xe6c4c04f698052 0x1aac16082589ed7) (w 0x1ea46ff4f6d8d4e 0x393a7b8c5d31edf 0xcdc4b14e4f8d7a 0x2e5e1028b969ee7)) (q (w 0x3dd607d81091011 0x3c427bbc5d31019 0x64a788c5ed0a1a 0x136c232419386aa) (w 0x28c27bcc4d106ab 0xa327bdc6c10d8e 0x1f4c1588f7d869e 0x157c3394f7f8fae)))) (q (q (q (w 0x8400c82749f03 0x9400d82748033 0x1e542868e0a9f07 0x64e0c981d69c17) (w 0x2dfe3d4837916fd 0x5ea7c2c3770f8d 0x3e260418f878b32 0x3e2e26381f30ced)) (q (w 0x3e3616c84b10e31 0x2fb27c7c48d0821 0x2e8a7c8c5db06e6 0x18a43394f93898a) (w 0x37c62bf8df09f2b 0x1e143fc86171a01 0x3e5e44488fa9a03 0x34cc7ccc76f065d))) (q (q (w 0xe3c5864f9b848a 0x3e7610a83dc961b 0x3e7e283857f1701 0x1c0c7d0c7931889) (w 0x3e960918eae9f47 0x10f26dbc68f1b6d 0x47c1994fa788e2 0x3eae0788c029f53)) (q (w 0x3eb663687631e9d 0x3ebe3d486210fc5 0x19e25f5c5d317d5 0x12045d94fb1898e) (w 0x3bba7d9c6970d32 0xdfc7ad4fb5842a 0x308452e8cd49f6f 0x2e0266ace5b1aa6)))))) (q (q (q (q (q (w 0x1b40b84e5b8b32 0x3cbe0f78f2e9f73 0x3212793c7091e4d 0x20c2d24c858b3e) (w 0x364a7ddc17502e2 0x164c3d24d938ba2 0x3efe3858d369f7b 0x5ca7e0c2f514f9)) (q (w 0x128c3444fc38106 0x3f1e23585e89f8b 0x5ea7e4c22b07c1 0x51456a4fcb80ee) (w 0x3f3601483fe95ab 0x3022694c5fd1a51 0x16145724c098de2 0x3a0e2bf8e8295cb))) (q (q (w 0x2b527a1c5991e85 0x16444634ad58b1a 0x231e23c8f188b23 0x232278cc78d0fe5) (w 0xe3479a48c98b3e 0x3f3e2f88a7a9e6b 0x2dfa5a6c58d1699 0x1de44064b7f8ef6)) (q (w 0x34363c28d0c901b 0x397a5c3c773170d 0x1d145be4e5f8ee6 0x2d8e3ca8b6296fb) (w 0x328a786c2f31e19 0x7ec2904ca38f16 0x37263bc8dc88a43 0x381a724c5751c91)))) (q (q (q (w 0x18c424b4e07841a 0x383e3b98e0e892f 0x13de27c845f09ed 0x13e632f84630cc5) (w 0x197e359875f0d6d 0x3432331c7891f5d 0x15b429046b38eea 0x1ade2ee8dc88a43)) (q (w 0x374a24bc4b9092d 0x1c40054d0d8f2a 0x17142e8845c9b93 0x36cc3b38e6c9ba7) (w 0xe6c30387d70fb6 0x34447304db38252 0x39b624087da9cc3 0x1a5c7d7c47f1f99))) (q (q (w 0x3f3636f8c970d2a 0x159428281350a75 0x1a9a7e8c78b080e 0x13ec6af4fd3880e) (w 0x24545338535087a 0x1f6a6afc91f17ea 0x38aa7eac6e70732 0x1d0c3a4856f1696)) (q (w 0x185433c47498eaa 0x234c31d46158f36 0x101c29d463b90ae 0x172c28c48d38f16) (w 0x2d2e40487fb08ba 0x2b1c2ee8bc10a31 0x546e54fd794d6 0x2b1c28e85190f8e))))) (q (q (q (q (w 0x20840854dcb94d6 0x43c0ba48218ffa 0x8bc0bd4fd9828a 0x131c30a4fdb8b2a) (w 0x3f7e67b8c529fbb 0x39227f0c1230486 0x188c5124fe383d2 0x18844d54fe58c52)) (q (w 0x27aa4cfcfe5133e 0x176c7074fe58f02 0x1c3421480509fcf 0x1c4432f405185b2) (w 0x3fa63c289de8853 0x3fae4a085db12ad 0x279a7f6c7110ff1 0x91413a4fe99fd2))) (q (q (w 0x3fc679f800a9fdf 0x9747f84ff380da 0x30847f08ff31fde 0x3e967d2837f15f2) (w 0x3f864a181fd12f1 0x3f840f481f31281 0x1e4c65c86b89fc3 0x132c2638a069973)) (q (w 0x3f167e286829fdf 0x15543388abb14b1 0xb043964abb8ba6 0xa5c6bf42c18572) (w 0x2b0a7f8c7290e5a 0xf0c4094ff5957e 0xb541578f7c9027 0x76457f81b5036e)))) (q (q (q (w 0x12c0278548855f 0xfc021854885ab 0x5fe0bf87e895ff 0x32fe3cb841b197d) (w 0x3df63d7862b0fc5 0x26ba447c88f0821 0x3d4e2cf80b31ea6 0x3fde3158631161d)) (q (w 0x19ca7fcc6ed0fa5 0x2c3a7fdc67708d6 0x1d3461f4ffd896e 0x25cc2c18a228e9b) (w 0x16042cd896a987f 0x1cf44f24581987e 0x1bc433b84b50e4e 0x374c33a4c3f85ba))) (q (q (w 0xb9c39386f910b6 0x1e3c4f14727857a 0x1e92800c7a31fff 0x30fc4f390038aa6) (w 0x219446f887f07a2 0x18a43f481f510d2 0x1f44a348658756 0xcd44d782ed1ee6)) (q (w 0x283c2c7896890d3 0x3842c0818117b6 0x299c0e481c71786 0x236446b883d158e) (w 0x125424e867711c6 0x297c8008701097a 0x1f9c3d88b530fd2 0x291c50744bd8c52))))))) (q (q (q (q (q (q (w 0x374c6b84a0f954e 0x166c2c78a0e987f 0x291c2c08968941f 0x30fc3d28aa7141e) (w 0x33447fd88d714ce 0x21a417884bd0dfa 0x2d4c52f81f504fa 0x26bc19b83390e82)) (q (w 0x218442d82dd066a 0xa14419885111f2 0x1f9c3d887e9057a 0xa4480183ab0c52) (w 0xce443283250472 0x18a43f387410e9a 0x166c4b142918756 0x12f63d289dd05e3))) (q (q (w 0x10d46234581866e 0x168c2c78a071442 0x170c4f48c9712e2 0x154c56986730a3e) (w 0x2b1c43e8a67066e 0xf4444088df10fe 0x1d0452b8a5f0f4a 0x22141f448518fce)) (q (w 0x147c262889f002e 0x40042a98ad31ff6 0x297c4288a510df2 0x1f9c3a08b530fd2) (w 0x220446f887f158e 0xc94148858107a2 0x1d340fa833910ca 0xeac31487e70e82)))) (q (q (q (w 0x233a00bc33913ce 0xd4404429190ba 0x66c07b81c5038e 0xd40e340f78206) (w 0x40e0c08035838a 0x3f1c07d819b9eea 0x214c41b88cd01ee 0x19dc7fd849108ba)) (q (w 0x237c43e883b0ce6 0xce44f340f79102 0x201c42582588b03 0x218606d8dad10a3) (w 0x72406e803710a1 0xde3518861038a 0x37622e88370335 0x20940c081410389))) (q (q (w 0x50640087ff1062 0x3720cdd0030b01 0x235c33b8ffb0922 0x41c4628a67107a) (w 0x200447d40dd81f6 0x2f0c24a84090e02 0x12446e941c5948e 0x20ec46b86730cee)) (q (w 0x3ec0838f750282 0x229436741418212 0x60401788330886 0x20f45cf80350392) (w 0x1bf433b88e311b6 0x18a424a849d0922 0xf9423a88d8893b 0xa5c14a8ffb097e))))) (q (q (q (q (w 0x20dc142885d1ba6 0x12d439e42859066 0xd441d88d70cee 0x50424e82850302) (w 0x1e643788a5f038a 0x3ec08382bd05ba 0x18a43f480dd0212 0x36941728b0e838b)) (q (w 0x722142c6771ff6 0x1b446d686ab0072 0x22844528701006e 0x23ac01a81811066) (w 0xa1447188d7107a 0x400201ac2bd03ea 0x50459b80350dfa 0x3ec08387990e9e))) (q (q (w 0x1f9c3d889630212 0x18a43f481f516a6 0x2ac0e340358756 0x215441e818105ca) (w 0x2004471881b1062 0x14e424a803d050a 0x27940e280351786 0x3ec08382bd14be)) (q (w 0x1f9c3d880dd0212 0x18a40fa87e916a6 0x40c40340358756 0x238c42c883d106a) (w 0x42401a872705ce 0x2d4c0fa810701f6 0x1fa415e87e70f62 0xf4425e86290756)))) (q (q (q (w 0x7d419b833501ee 0x1ec45a98a570fd2 0x5c1d586290fce 0x400200bc19b0b02) (w 0x1e244b189df0b1e 0x279c00b83370f0e 0x1e9200bc0170f02 0xe743eb40358b36)) (q (w 0x1e7c169875d006f 0x17544f4897f0e7a 0x9ec01a89dd0ba6 0x13144a389e500fa) (w 0x12d42e186291f16 0x1e4462389de8073 0x10041f88c6f13ba 0x168c041845b08b2))) (q (q (w 0x19dc25a803913b6 0x277a01cc6290ce6 0x31bc4ee87910aaa 0x20c2a9845b07e2) (w 0x277c3c88c6e8157 0x1d8463240dd8aaa 0x3744ee80f7972a 0x2ac25a86750b86)) (q (w 0x31544ef40ab8aa6 0x276c5c6855d01bb 0x18a47b980390156 0x24ec46f89391732) (w 0x220c63983d105ba 0x7d41d58017127a 0x1ce200bc33913ce 0x96201cc2ad0542)))))) (q (q (q (q (q (w 0x2e9a055c8551092 0x13140bf41038f1a 0x5fe262872c8283 0x66e31085551ae1) (w 0x71630c85c51bf1 0x28d214ac06d02f1 0x1cd2150c78d0f1e 0xcaa23ac6e509ba)) (q (w 0x3314665449d95b6 0x163e2dc84648b03 0x383233ac4c517a5 0x2972351c8db0e8a) (w 0x1b7c39f46cf9d96 0x11fc73646d189ce 0x1f6c3da860c8e4f 0x3efc622481b8faa))) (q (q (w 0x20c63b68d18904b 0x285a419c5630a69 0x28d22b8c57b0ae2 0x1a2241ac7810f06) (w 0x6ea41dc22f0b12 0x197a428c2b30562 0x2bfc0b94861982a 0x2bfc56048658296)) (q (w 0x2962434c14b05aa 0x254066487d8ab6 0x1a7243fc0731ad6 0x1bfc356424d849a) (w 0x3dd4446840904ae 0x95e587845d113e 0x1e0431884031065 0x10247ba88a29067)))) (q (q (q (w 0x1ffc5774881880e 0x228e21386b49143 0x227a452c0db1041 0x29247cc61f0c32) (w 0xf945d442b38566 0x24f62cc853091f7 0x14ba507c3f30242 0x4dc29c4a218256)) (q (w 0x10aa528c7890c6a 0x1dbc44c4ac18086 0x1ac402786ae95a7 0x227c444841095b7) (w 0x2cde446889e95df 0x5ea5a9c4271db9 0x29ca61fc17901c6 0x175430a4a738f52))) (q (q (w 0x31ce0908fda98cb 0x1fc2665c4070879 0x20244474d718f26 0x369601383fe911f) (w 0x333a736c0b3135d 0x4440bb4ccf8096 0x5240b84edd828a 0x3f1e18d832a9f7f)) (q (w 0x40063d585cb0f85 0xcaa802c1490a91 0x13c77050078ec6 0x4026027842c9dc3) (w 0x19ca805c6f7161d 0x1f12806c5d30aaa 0x48c196500f8f52 0x1d3c4758fd2a023))))) (q (q (q (q (w 0x1af433b8ff511ae 0x18843798787098a 0x3db4403884aa027 0x291c3aa8fd2a02b) (w 0x198c49c8b9911da 0x3fd280bc7870c42 0x19c280cc62903de 0x1574809501b8c42)) (q (w 0x407608e8174a027 0x2e763c38b9d1585 0x85c0a48ce51bf9 0x407e260872e99cb) (w 0x24e43aa88ed1fa5 0x1bcc3c38ac3173a 0x19c0bc48ed880e 0x408e024842ca043))) (q (q (w 0x4096129805304f5 0x409e31286fd0fc5 0x23ca6e6c5cb1b99 0x22ac2675029900a) (w 0x22ae37c872c899f 0x1aca6dbc7971b6d 0x1f12815c8e102ae 0x2b0a816c7ad06ca)) (q (w 0xa5c394502f8f52 0x176c62050318e5a 0x40ce2e886789883 0x1ca281ac46b0e5d) (w 0x29ac36a87c308d6 0x40de48e890b122e 0x3afa81cc4fd1fad 0x1bcc44b503b8c02)))) (q (q (q (w 0x31860938c60912f 0x1aa281ec84d04b1 0x1aa63798ac30e9e 0x5da81fc35f1d5d) (w 0x163476350418242 0x410e14f872e9d8f 0x154280ec2212039 0x42440050458086)) (q (w 0x41262e68856a08f 0x412e24c848f0e59 0x1cba826c03d1149 0x380235bc6b70daa) (w 0x413e3188535092a 0x179e42e88cf0bcd 0x3e0424685c5113d 0x1e1448885351ff6))) (q (q (w 0x3daa42ec55909fa 0xd3418b48cf871e 0x3dae3798ff0862f 0x414610782291341) (w 0x414e4f48ab913d5 0x1cbc16f8da90695 0x415e0c281d4a0ab 0xec282cc347135d)) (q (w 0x380468483490586 0x40e422e505b99ea 0x417631586310f52 0x2ea243cc8790761) (w 0xf8282fc3e70806 0x409f5061871e 0x11bc6e98bd31056 0x93c70f40018b8a)))))))) (q (q (q (q (q (q (q (w 0xccc0b880ed0b4a 0x3cd41108a6302ea 0x258c299897f0236 0x144c3cc88e10266) (w 0x17546d785c320b2 0x290c4f089d90ba6 0x2f541ee40ed8166 0x3b46a2482b8fae)) (q (w 0x2f5635980ed8f32 0x4142e685df1751 0x27845af897e9753 0x8b44a14b5f8f66) (w 0x2cc4f05063842e 0x222c82f83e8a0cb 0xf9422e43e99012 0x419e1178d149117))) (q (q (w 0x3652834c22f20c1 0x1ebc22e4d958f62 0x41ae3f487e7092a 0x1fa43d784950bcd) (w 0x1ebc3ad4d5d9aba 0x13f41f2905f1102 0x139c228488181f6 0x7a4450506d8b3e)) (q (w 0x41be06d8887020a 0x1f8c18b849510c5 0x1f9a18bc7530e9a 0x3d92838c7b10692) (w 0x2cda839c7030d1e 0x1d6a59bc403080e 0xe544ec50758d1a 0x172c44f507792fe)))) (q (q (q (w 0x1b7c34e50798bba 0x27dc83689eca0f7 0x1462836c9f312ca 0x54826488b9116) (w 0x2b1c53385190a6a 0x1e6c4708917122a 0x156427e87850eea 0x41f659f89e4a09b)) (q (w 0xf4837507f871e 0x247c53388df0a6a 0x1dd43cd88e1122a 0x41342ac84fd0f0a) (w 0xcf45ea80ed20df 0x2282076d06520b2 0x102482f4bd583ea 0x4f47ba505f87ca))) (q (q (w 0xf9482f845d0a76 0x3afa840c0fb09fa 0x11c43974ebf8dbe 0x179c2399034a107) (w 0x11722f3d04b0b62 0x35c281acd6f2106 0x1c0c358504b8e06 0x14ea841c7930d1e)) (q (w 0x20a42498633027e 0x13f47ba800308ba 0x270a414c0fb0212 0x1bcc83a5085a0a6) (w 0x1d9434a47df8fbe 0x2ea607c8ba8a0eb 0x265c1d9838f1f39 0x27a44e18c1312c6))))) (q (q (q (q (w 0x1e6483286230c42 0x421e19e80ed20b2 0x27f2844c00f0889 0x275c4bb8a2f20ce) (w 0x42262359088a0cf 0x2792845c1fd0cf1 0xecc1ee508d99aa 0x18843118c13211f)) (q (w 0x19e43e681e106be 0x3b43cc846908e2 0x245c535851704d2 0x1dd43cd891f11be) (w 0x31a848c7850ab2 0x9fc6d4829d015a 0xa6c11e40ad86fa 0xbac6d486da818f))) (q (q (w 0x9fc16086da847b 0x31c11e826b04b6 0x19e410480ad0f9a 0x1d6c21a84370f5a) (w 0x36c07c80df0a76 0x188c19e84fd1012 0x299c490881f109e 0x242c48f88df122a)) (q (w 0x207400a8bd3123a 0x20fc437884d108a 0x23d447c888d08ba 0x245c535909110c6) (w 0x1e142ac90870f36 0x187c30c87750a2e 0x2b6134905901da 0x258c4a3822b02e9)))) (q (q (q (w 0x110c09984c71826 0x2b420480590a76 0x42445e984330b4a 0x245448f8a6717ea) (w 0x144c00a90870f36 0x1dd43cc84fd0a66 0x3c482c85590f0a 0x3b430c861f0cce)) (q (w 0x1dd479c40ad84d2 0x13f40569087018f 0x2b613485590f0a 0xcca06fc0db1141) (w 0x2b4832423d9842 0x96e0a1800a815b 0x1f0c3e3837b0db5 0x23cc6d68c170e9e))) (q (q (w 0x2024469840700b2 0x16622e8bd310a6 0x11c433c819d0f99 0x187c07c805908d2) (w 0x174c13480ed0c32 0x29ac27e80c7002a 0x24544758a67122e 0x1e6c48f88df17ea)) (q (w 0x1663c285590eea 0x208c46980db0215 0x42e00a845d17a6 0x3514609908d13d5) (w 0x11c433c905503c2 0x242c02c810b08d2 0x24745358a6711be 0x1e6c48b8915123e)))))) (q (q (q (q (q (w 0x13f484385d3018e 0x15643c287750f32 0x187c056833d20b2 0x9a407686190c42) (w 0x8bc4c44059a0ca 0x174c35940ad8442 0x39b402c89e1018f 0xb741ec405984d2)) (q (w 0x9a402c908681db 0x147a02cc2691486 0x1644d7410b9752 0x258c60786b284d7) (w 0x265476189d08537 0xc2c6a98d2e853b 0xf841c58a5c86fb 0x308472c443787be))) (q (q (w 0x10de21b82f305fe 0x19d240ec0831e81 0x247c46f86151b26 0xd2a33ac7750f36) (w 0x1ca46d482bd033a 0x2f4c6a786b70f9a 0x20c43e6434b802a 0x3abc122835f065e)) (q (w 0x20c61228d2a9047 0x25d475780fd1b5d 0x262410e8978909b 0xf8c411484fa0a2) (w 0x245c5638a6b0a32 0x1e143ba84fd0f36 0x2134078826b0ab2 0xa6c359826b01e2)))) (q (q (q (w 0xf8417f8a5c8537 0x154221484d87ba 0x20fc7ba905f0412 0x5435b903517a6) (w 0x2a02ac0fb020e 0x29743f946b780ee 0xcbc1c587630ed2 0x3c430b82451d5e)) (q (w 0x1d8c5388d0090df 0x76c1ae8133028e 0x2be45f9818503b2 0xf64179830905fe) (w 0xf7a446c3bf0442 0x41c4bc82210766 0xa765918623053a 0x23d65a081070159))) (q (q (w 0x9dc489806d04cd 0x297412086e304fa 0x23d41ef83bd0616 0x21bc4f2830b053a) (w 0x1ada14ec29b04d6 0x5d40bd8e630286 0x26541a584330b4a 0x784078851313aa)) (q (w 0x264416e80548697 0x13f41df888d07b2 0x245c5358ac702aa 0x2474485891f17ea) (w 0x1e142ac87750f36 0xf62446c10703c2 0x26a402a82dd0766 0x2fd45358155111a))))) (q (q (q (q (w 0x78448e890b123e 0x2b1c28c80150cea 0x1dd427e879b122e 0x822446c7850ab2) (w 0x1174587883f05c6 0x1f346d487ad08e2 0x2fd453580550f8e 0x19d448e890b123e)) (q (w 0x245c5638519002a 0x15643ba84fd0f36 0xd7c4f481070f0a 0x19b41a58155111a) (w 0x242c28c80150cea 0x245c48e8ac714d6 0x188c30f86190f36 0x1e6427e85330cce))) (q (q (w 0x185c2ac87850eea 0xa7414d826b10de 0x2b847448b0080ab 0x5d40b880530886) (w 0x124c247853b0266 0x1f342da84710c76 0x299c5fa85190f8e 0x245448f8ac714d6)) (q (w 0xd7c3c2879b122e 0x1dd42ac8617109a 0x3a244c8420989fa 0x82630b82091352) (w 0x42046a783230f99 0x2b1c5358a670a32 0x13f43cd8917122a 0x4242ac87850eea)))) (q (q (q (w 0x8244f4862d0c66 0x15447a89c3020e 0x9ac078886f053a 0x1b8c34e40558536) (w 0x1544f542098482 0x1dc13e40558d66 0x1544ec429b87fe 0xa7657c83d880ab)) (q (w 0x3bcc4e142e39542 0x9ac07889630202 0x2be21a5c0550d66 0xccc1968b290632) (w 0xe0c57c45b5871e 0x265410a8b23109a 0x18ce6e38ad88c5b 0x297433acaf907bd))) (q (q (w 0x21341c98383107f 0x18ce1c7863290df 0x2784446c22f10dd 0x16d407886b291eb) (w 0x29c610a8aec93ab 0x41c3594ae190de 0x9ac4ea862d15c2 0x18b602a834b0c46)) (q (w 0x15431688f504d5 0x3edc57c40558696 0x1544f5434ba0c2 0x2ed41e18ea080ab) (w 0x23d61e1828c8c5b 0xf1202ac05513b1 0x275677287630632 0x27541e18ee71ad1))))))) (q (q (q (q (q (q (w 0x7724eaceaf176a 0x64e0a380bd0326 0x258a576c6ed15c5 0x2652594c9c30202) (w 0x26ba5a0c95d0202 0x2f4e1f180f11062 0xaa607cdad1ed9 0xdb43e64d018126)) (q (w 0x371e1a289629a57 0x2b1c28c805917a5 0x13f43c2879b122e 0x2f4e35985590eea) (w 0x1644d7882313d1 0xf8c53586b301e2 0x1e6c48b8ac70a32 0x15643ba84fd0f0a))) (q (q (w 0x3b0e03e894a9047 0x3212772c59f1f85 0x4044e64ee78446 0x20c47e49cd92da) (w 0xe6c7574ef38b3e 0x20762cf881c9e73 0x7727e1c3c31ad1 0x1e4c1e087f51f1a)) (q (w 0x3a8a81acd57051a 0x41c4b04ea38786 0x3fb25fecbfd12b6 0x2a828c7930786) (w 0x60c146809d813a 0x41560dd81b7030a 0x15281acea32069 0x250202acbd311fe)))) (q (q (q (w 0x250a830c20b0426 0x41868308979043e 0x2ae4840cdc713b1 0x174c2e189e9210f) (w 0x3abc4d7508d80aa 0x25fc078839b2123 0x17542e9805913d2 0x320c00c509380aa)) (q (w 0xf0c40981db0596 0xac61181ad0126 0x2c03b824314aa 0x82c7dd8143028e) (w 0x26a44df89910236 0xe6c08d90908033 0x18b63168aac835b 0x423400c81ad12fd))) (q (q (w 0x144c849851f07c6 0x1643cc84fd0a66 0x174c31186670c2e 0x1e6c48b8ac70baa) (w 0x1e142ac877500aa 0x276411484368033 0x6b613589e11b8e 0x25fa409cdc712c9)) (q (w 0x17844f441ad835a 0x24720d6c055035a 0x421c0d649bf9c52 0x6b600c80550b86) (w 0x2fd429d8c7f0885 0x123c48a891f14ce 0x18ec4ed879b0926 0x27a408d85dd190a))))) (q (q (q (q (w 0x1dd427e8b5f12fe 0x1542d885590f0a 0x265c10b8059135e 0x31fe00c81ad13c2) (w 0x279436989bf0f35 0x18b424784990fa6 0x177c4f4863b0f66 0x1dd44cb8c7f0bc2)) (q (w 0x170c30b85590f0a 0x177e00c80550b62 0x2782316c30d04f5 0x3054214463b8032) (w 0x3abc1c283971846 0x234c4f184010236 0x276c27e81330a76 0x1644d7811b190a))) (q (q (w 0x88c3cd891514ce 0x10a63c285590eea 0x5c44dfc0771fe5 0x25fc08d82230852) (w 0x3c3a214c059135e 0x17842144c7f848a 0x10a631d81ad00aa 0x9d423282c91e2d)) (q (w 0x320e78a825d08f6 0xca40d2800b0cfe 0x43c08f816902d6 0x1644ea89ae82d3) (w 0x1b464149d58c2e 0x5a4005818f0d0a 0x2754087811f0652 0xe1c5da83c50ec2)))) (q (q (q (w 0x2d7c55681970fa6 0x26bc4f490530f66 0x1542e1861700b2 0x177c0de81ad0032) (w 0x5da00cc4290c76 0x20fa0b4c0830b3e 0x6b642683810722 0x73c1ce82f50199)) (q (w 0x73e04981b50376 0x270a1c0c3451389 0xcfc4b640198032 0x177e19c8b468853) (w 0x18ee02a85d313c1 0x20fe17b83030519 0x644eac33f12c5 0x38a61ce90549907))) (q (q (w 0x3fce538820b1331 0x2b84829c33913b1 0x18ec4f48059135e 0x15431185d51906) (w 0x6b231dc9e10032 0x8744cb4ae18452 0x25fc0d689d8a0ab 0x199c4bf8b47135e)) (q (w 0x320c31d81ad80b2 0x27625a3c0190672 0x320c31d9087845e 0x27a231dc0190672) (w 0x26bc641c9d910de 0x2d1c2f0908d80b2 0x6419c863b00aa 0x61414e401993d6)))))) (q (q (q (q (q (w 0x1dd4722900c80ab 0x238214ec5590f0a 0x39147c0463b826e 0x15643c2877503c2) (w 0xa74815906e968f 0x2d1c846429d818e 0x40ac5ea429d853a 0x14d47c08015007a)) (q (w 0x2b1c53388df0a32 0x245c48a891f01b6 0xa743cd88e10d66 0x15643c2877509fa) (w 0x27a455c89d8853b 0xa744e185d30b86 0xa764ea80191b8e 0x3eea06fc10901bd))) (q (q (w 0x237c3398b4783c2 0x1e6c359891f01e2 0x1dd43cc85330a26 0x2f5633385590f0a) (w 0x35a462284af0cb9 0x4cc5ea826a9f03 0x8844bf502b91c2 0x26bc4f4886f20df)) (q (w 0x174c2ea89d900b2 0x4cc5ea502ba056 0x40ac14e4bd591c2 0xb345da429d8032) (w 0x137423a87d50e7e 0x196423244758dca 0x10d43fd502b8ca2 0x146406d801508d2)))) (q (q (q (w 0x245c56386b30ce2 0x14d401e891f11be 0x1dd43cd891514ce 0x238427e87850ab2) (w 0x270c3d98b2a88d3 0x174c2e189e912fe 0x2cae00c84690baa 0x37c40081f510b9)) (q (w 0x14d401e80db0212 0x423627e87850ab2 0xa7614e83391655 0x2382595cca912c5) (w 0x4dc82a4ca98032 0x258c4ec89c3086e 0x9ac14e8ca913c2 0x270c11784369953))) (q (q (w 0x424613589e113b2 0x32a2849c183055d 0x2a654c29d2122 0x256c848c113024a) (w 0x425e6e38ca8a12b 0xfa244ec7ab1139 0x1f343e384710f56 0x36c826810506e6)) (q (w 0x2b1c0aa851d0a32 0x14d401e891714d6 0x1dd43cd891514ce 0x238427e87850ab2) (w 0x1e4c38886ae87d3 0x3abc4f18cf71846 0x276c4bf8407048a 0x1644d7840102d2))))) (q (q (q (q (w 0x426608d897ea09b 0x27842f08133209a 0x1e6c48a8a670a6a 0x13f43c285590eea) (w 0x2a7a1f4c3e911c2 0xfa44e1504d8b3e 0x426e1f1883087d3 0x85c75783992069)) (q (w 0x2f4c4e143998c96 0x1ecc53c89e48c97 0x100c84d810a97a7 0x4f45638a670a6a) (w 0x1e6c4cb8917122a 0x276c5e9871f0732 0x13f40b489e916be 0x9ac2ac87850eea))) (q (q (w 0x278447081330b86 0xa7465483e90c96 0x9921ccd0970032 0x1b412e82750596) (w 0x2ab41948bb50016 0xe64087811f13d2 0x13f413588e10266 0x170c2ac87850eea)) (q (w 0x32a484b83e90c96 0x42a00cc019053a 0x1dd427e840320be 0x270a085c5cd0ab2) (w 0xa744f040198032 0xa764ea801884cb 0xa7400c81070359 0x5940d6432984ca)))) (q (q (q (w 0x6b6194829d04ca 0x1644d790871905 0x6b614e8265035a 0x6b2132cf551415) (w 0x264a00cc0190672 0x644f541ad8baa 0x172c59b875a8033 0x39fc246845c853b)) (q (w 0x3fc33b8d831ff6 0x23844b1862102ae 0x2f0c48f88df0c42 0x1dd43cd891514ce) (w 0x156427e80190f0a 0x27646d78eae8653 0x2c03884568733 0xf8c4bf8a550226))) (q (q (w 0xe644ed89d91b5e 0x1e6429986670b52 0x299c5e184010a26 0x175428f80c7122a) (w 0x2b1c27e83290a3a 0x1dd400c879b122e 0x31e13587850ab2 0x20cc1f38e8112c5)) (q (w 0x24545338621018e 0x14742e2851f08de 0x245c56384fd0652 0x15643ba80190f36) (w 0x2caa063c9c30f0a 0x276413580f11dfe 0x30b40788eae8653 0x265c0b180548733)))))))))) (q (q (q (q (q (w 0x9ac77f897e80ab 0x1140ec43e982ca 0x265c02a816303b6 0x2d74560827480ab) (w 0x1bc413086b9084a 0xe9453987e513c6 0xbfc68b900707b2 0xdf44f28055047e)) (q (w 0x14cc4f089970016 0x1ea431a86170f0a 0x9ac0898125071a 0x1e143cd8915151a) (w 0x18d442787750ab2 0x31c1f4897f0032 0xb8a02ac32902ca 0xccc11f8163830a))) (q (q (w 0x27620c2c38d1e02 0x2eda02ac9c300aa 0x2782171c69706be 0x34544f44329a0aa) (w 0xc2c7b08cfc86fb 0x100e1a589e887d3 0x18d402a83298652 0x276413580c70032)) (q (w 0x41e482d40559386 0xe6407f880110e6 0x1254470803d01b6 0x14d43d48a8d0fc6) (w 0x643cd891514ce 0x13f43c285590eea 0xe6409b89628733 0x213c1be439991c2)))) (q (q (q (w 0x3c44b180fd0c76 0x9ac02a80c70732 0x1d6c352868c8733 0x1ea454687e3069a) (w 0x1d6c3528aee869b 0xec409d831720be 0x21dc161803d0eea 0x2a343f1849510c6)) (q (w 0x1e142ac8a670a6a 0x1254431834d09fa 0x2a3428f85350fc6 0x17742e58ac714ce) (w 0x1acc4708917122a 0x13f43d48d090f36 0x642ac87850eea 0x9ac0638328862f))) (q (q (w 0x31e02a8399062e 0xca61c78cf31641 0x154063863b12c5 0x25fa02ac9c313b2) (w 0x265c2e185e1030a 0x1efc55a882313c2 0x31e00c86210c6a 0x6165d488091115)) (q (w 0x2ad407880c706f9 0xdf600c86210c6a 0xdf40b29099018d 0x3edc57c827c818f) (w 0x31c201437d848a 0x188402a826b156a 0x5c2063c0190c6a 0x424a1ccc06d028e))))) (q (q (q (w 0x3e40c245a98286 0x31c4ec4185820a 0xbfc55040c79386 0x18ee7ce83e10b9b) (w 0xe4c1c18af91a5d 0x2f52352c63b0c97 0x8bc4f082211892 0x208e063805504d6)) (q (w 0x47c005806d06f9 0x4cc7dd884f821e 0x14cc289866711c2 0x9cc1ec488b8f32) (w 0x2da44804b378666 0x172c28b840710c6 0x33ec67a8b011282 0xb0c59b835f071a))) (q (q (w 0x3804029807d092a 0x2fd40b881750a6a 0x4cc81c8a67151a 0xe9448b8915123e) (w 0x342418b879b11c2 0x1e143ba84fd0f52 0x208c44580190ab2 0x100c1358055018e)) (w 0x63c26b1046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16118775923458627952947131184775880710),(1,220453289377796),(11,4685909879624235917343),(12,567520080482197589),(26,16711852185),(27,1139548159443583133),(28,1085498366040055973),(40,40047841438432966402568670886589694087),(42,45943645725843942057443380),(44,544992735355641897),(53,8892303531561723240583),(70,47189460025189667374672626098035130385),(72,15089778950056423038980),(76,72845344589573134576918664),(78,779209056996925574),(85,2140029502325107515398),(86,869283249036984348),(89,1843241),(96,549707643026093256057979797638),(99,3914953232533713605710645863907380),(105,62870636662092569238446220),(110,16711852118),(111,25691629156803867679301638),(117,85770296336469),(118,869299194304921649),(121,2515249074903823188992562502352900),(123,1121517267991568585),(129,1148557009912447198),(133,56494644222704111030465741333138128902),(160,2576145827361938038853907807453232),(172,17281931571694787265271481241279078423),(177,477901681024119831346986328219),(178,37783396443445195127889940),(180,8301940149613401129108),(182,1013416031782568089),(190,9408852906269715513494),(191,111225344864159682557190192),(194,462803294644049959058610420553077078794246),(201,4503234736435614099234905578946695),(202,981886983952621719),(205,2576153251072722070489298540691476),(208,127008023036070),(210,837758051981418645),(212,435803256654214220941869826184),(214,9371648620262064889941),(226,2352999701897524548000900513529876),(231,344402312521997222101737868195732145635461),(245,954848893111279751),(260,132504305901737),(286,869294245563105428),(294,129755526832261),(299,2194628657982152998633011713861661529459939796772435886101),(301,716156463525970052),(306,623989788112905138417150427208),(309,756671264831758421),(321,1432213955031851038),(322,32154284995056160535286354257552133638542059749408),(328,191870819483724),(330,7969754636150751019143),(333,524948239253386518023917306009),(334,37726404976256243263424555574306977904988250497074),(336,136905774579814),(343,4503239673990855957787666187206804),(345,1067465272343003277),(349,14093884496544902029359),(352,13577312602188096593959),(354,126941269622481847775969294),(362,999917878961823879),(369,114856291642981586230526068),(376,136903762026520),(404,1139531664957284500),(421,1139516820744904864),(422,562213598743353020234251729283961921724475),(426,1013429776953229513),(428,1108009767241474203),(429,314474552673922235021151223861),(446,106115020169352),(448,864790092622233625),(460,6235720160275651002503),(462,139100905914525),(473,106115690905630),(474,106389051204313617334009887),(482,77078356160941473930887326),(485,38388006895679902000398401),(500,40047658884367738124248332023035863209),(532,1008889887535661109),(539,1148524019999645856),(558,224306412503116),(564,36573843403010711197769813),(570,9335178533708785852597),(587,124826276857160326758129737),(590,846776246754943110),(591,103669742959008987713650758),(596,9076770979996205965462),(606,16710795288),(615,33853465129440271045066768),(620,8302034751047723122833),(626,1148557009375109277),(635,1080987069898621072),(636,1144037465621446814),(653,12544200349672429617172),(656,35062427820024499074736153),(667,12617996333166656798742),(670,108313439240333),(676,999917878962077846),(679,1013428127551529110),(696,1117009261793714201),(704,1013416030843027613),(711,122610379243724),(712,1085491219550249096),(724,549711874266461908909560070291),(729,102762974739760578751537172),(730,9408978994412616229012),(731,126941712488478997090025498),(735,9371954918370892693659),(742,869299743322611871),(751,5940558740996733272117),(755,7464233777429549249599166499651612),(762,1139531116677685405),(772,139103053660317),(775,1135030266232471708),(778,2454463750953809599533818548191264),(790,1085460430070096008),(793,9408979020801700700329),(797,7121289982101303845017),(798,38084668604606074516504606),(805,9335065917328748519583),(813,124259109773476),(815,130857387475110),(817,14093884498193632993367),(826,869299194170777760),(829,105015844151461),(830,5111724360241326109880550195560604),(832,61149051897978828111922237476950573104),(838,27112816739),(849,13023946316472021352531),(850,76472859994746112152166553),(852,7748766872050815147554488925798438),(857,4464580490782332067860),(859,761192459464155270),(871,140204712665279),(872,1139543211977023664),(913,63474551769297054193658676232479154225),(915,139101979844796),(925,8892402629995650343087),(932,36573843412016810471006228),(934,1720444882952634419),(941,124826092412252981700476978),(976,16711868569),(997,103065538357668497993728060),(1007,68629589690348594783829128449303920690),(1012,1720444884026638398),(1013,9408947495606255362220),(1014,7748766872050519959116362566647870),(1018,140203706269886),(1019,7896021713497137275014),(1021,2804229396311381688324),(1022,213856219611140),(1023,216055242866692),(1024,218254266122244),(1025,93394131665628081068408852),(1026,213858904293420),(1027,222652312633348),(1028,224851335888900),(1029,109413085282471),(1030,126035128795223068785541180),(1031,127243722573444371188432916),(1032,314471832406338143370275766292),(1033,105563317805080),(1034,14020097521899197530204),(1036,124255820685381),(1037,76473265962750964663812252),(1038,8892344063958235553945),(1039,3547409),(1040,15717068780756244143063044),(1042,77078356160951919358492861),(1043,3252503),(1044,3813588058012331324871311365600783513331867654),(1045,7748506932752857873148704843546718),(1046,2535603292888287801877792377241620),(1047,139100369068205),(1048,107764287611028),(1049,103367843595028905834700873),(1050,139653412757623),(1051,3350811),(1052,3547421),(1053,8302025743298779947161),(1054,3547423),(1055,132503634845865),(1057,3252517),(1058,3350821),(1060,3252519),(1062,1148524020469407904),(1063,869294245227470997),(1064,8744747577974843482260),(1065,213861052039244),(1066,217707194990636),(1067,216060075294796),(1068,222105241501740),(1069,224854020571180),(1070,8032705816201340521614119382196256),(1072,8781690619463803961513),(1073,222657145061452),(1074,67103352950413652806238343),(1075,106115489980583),(1076,67103352950436192794558599),(1077,3547445),(1078,19345063877848428137775132),(1079,1148557006153785504),(1084,15089724917309073899550),(1085,38386973832974677473402909),(1086,103367511432038389324652566),(1087,477901076598062975933941399685),(1088,37726427271556591028104045687359086459100659359750),(1089,3547457),(1090,3252549),(1091,106389936675054051691593757),(1092,3252551),(1094,9408979012005607579801),(1095,30830486416546749686530052),(1098,2576145825245727513670405222244369),(1099,7261417110544757609586151284875302),(1100,7969952822025031950489),(1101,124826092304153396034289690),(1102,126035128804232467466305562),(1103,217709342736460),(1104,1106912743459221716996),(1105,9076838540038265684103),(1106,15717068780757343856017412),(1107,36574286151890077655572502),(1108,4422080338314117699579800034803847),(1109,111225861386504544165945392),(1112,14093884496542821785631),(1113,9076816018191838306482),(1115,38388006850642804872568861),(1117,812122821762932697843678519313),(1119,314474552157359355011298205716),(1121,3514711),(1123,1139529467276435661),(1124,1085491218744549509),(1125,76171218831155811610493076),(1127,1139514621720789020),(1129,103366958002694580072947734),(1130,132507124900045),(1135,3514721),(1136,4464580491881843695638),(1138,1139548160584810669),(1139,99517144924307),(1140,959350843269857414),(1141,3383655),(1142,2576168111189339567431426643779657),(1143,3481959),(1144,117108257235078),(1146,1148522920823586975),(1148,1783478785128718412),(1149,222854899623056136557652131844),(1150,8892344072204908544136),(1151,12080586817),(1153,33854018585804027250196524),(1155,2576175539736601708340871393149008),(1156,3088753),(1157,3481969),(1158,8302007728900270194847),(1160,106389936675054051826204704),(1161,1148550411970207920),(1164,9408852906269715611798),(1165,10201079849),(1169,8052963399303364421297108674592772),(1170,139642339319839),(1172,3023201),(1173,12618117933655130808342),(1177,314473343563590139808772784150),(1178,2454463750954141690464541191045137),(1182,8117526769666905809044),(1231,1144031963700273247),(1247,99517144965257),(1254,8264952076524132671509),(1258,10201538613),(1287,990909029500002437),(1296,8117526774614708363397),(1313,11275280449),(1314,954873080286290009),(1315,103366958043230825345597513),(1316,103366958043227526810714191),(1317,131949516365927),(1318,131956831363177),(1319,1008923978503233625),(1320,103367843446410118131081241),(1321,99517413433477),(1322,846776247090651269),(1323,14093884498194169839678),(1324,103367511432038939215175702),(1325,7708157486397560813708492415868996),(1326,140200686117036),(1327,1720444882952806462),(1328,110511187443849),(1329,869294245831483545),(1330,9408812373322977894598),(1331,3383639),(1332,103669226351078687398985736),(1333,3416445),(1334,14056855885013754445856),(1335,2535603292888878138225496202870816),(1336,869283249036443676),(1337,115457101809206640602046526),(1338,9408924972108412747945),(1339,140203706269907),(1340,139105000104156),(1341,139104395952347),(1342,62870636662092569238446216),(1343,1148541615004565708),(1344,1085498366040318128),(1345,140204713017564),(1346,8855473099851636269140),(1347,9408839395470833500310),(1348,9408812373322977501337),(1349,99516071190662),(1350,3383679),(1351,3137917),(1352,14056991008397483294782),(1353,8523368653936024158343),(1354,716156463526068356),(1355,87421443301508),(1356,7969952822025367494789),(1357,1067452076055724084),(1358,139104798736604),(1359,8302007698110253547656),(1360,106115691282591),(1361,7969862721992052097160),(1362,977365239832674376),(1363,977347095474798616),(1364,977347096280104984),(1365,14130750960895399886936),(1366,140204712886460),(1367,8302025742199402438809),(1368,287233222348656069942127542292),(1369,192970331111500),(1370,869283249036984350),(1371,65287639638491247896166430),(1372,1148557007965921461),(1373,309520676712115436784521445398),(1374,3137889),(1375,14130642861308324216864),(1376,963883583378350217),(1377,14093884496544566927454),(1378,1769592),(1379,3416405),(1380,2892117),(1381,139104396001476),(1382,8006751703236677795904),(1383,2393564522011669832017055712854048),(1384,9076838540038265970854),(1385,7969952814327443906713),(1386,1040449724912705683),(1387,3449173),(1388,1085473625820594345),(1389,1108016365720846471),(1390,9335025395928628043977),(1391,9371923354684687646792),(1392,1148541612990996637),(1393,140204713017532),(1394,1013428127148531847),(1395,119307279958088),(1396,9408852905719019782279),(1397,99517749108884),(1398,140204712624301),(1399,30830929165428868883472390),(1400,57429843203460139597349006),(1401,837769048171552933),(1402,689132662241525788),(1403,135802303979668),(1404,106115355779241),(1405,7969952819276588228756),(1406,1085473625686220960),(1407,999917878961578119),(1409,7379386762146062336052),(1410,3137895),(1411,84122639433780),(1412,139104395952316),(1413,9371635122109512581172),(1414,1139516820744978601),(1415,3320765255823988736044),(1416,16711876823),(1417,972887478728573000),(1418,103366241001619),(1419,117110606307475),(1420,117110136283270),(1421,968384434159108228),(1422,1148550411969757359),(1423,1148557009375068335),(1424,1139548159443738805),(1425,1148524019664019609),(1426,990910129817165977),(1427,896309245586243719),(1428,98966247743509),(1429,85772108210197),(1430,139654620700759),(1431,1139531664621707438),(1432,9335025395928627650713),(1433,972890232944377992),(1434,7121303503347291300000),(1436,12885893161),(1437,29319661241973535297241117),(1438,3514709),(1439,139105000104124),(1440,6641539518845151330325),(1441,7895931627206777421888),(1442,1085473624411111560),(1443,5030592243528567645564446555930657),(1444,3449209),(1445,3791296844209257404693797833607582357229977604),(1446,1013428127148482695),(1447,1013431426489106636),(1448,123709890928846),(1449,74357461301979076927676551),(1450,9335052421375286984858),(1451,139104396099760),(1452,2576168112700238546999185020272672),(1453,17114800344),(1454,1040442026653720711),(1456,8302007725051375820960),(1457,77078356133924276226678990),(1458,77078245480486929828659406),(1459,77078097879507244292989134),(1461,2454463750953809577013621186773060),(1462,869294245496037512),(1463,7748727257969557929808502066757654),(1464,968358042658717828),(1465,118207768879236),(1466,7969862734086948462728),(1467,7822108621017824526366),(1468,1085473624411127944),(1469,1139516820409262233),(1470,37783396443447944108728380),(1471,14020097521897922011165),(1472,972894631594893460),(1473,16711999704),(1474,106389051217826614903808017),(1475,103065538353158300222816316),(1476,124258841370820),(1477,15168315597),(1478,116561655111769),(1479,86321931657350),(1480,7969714102104837128325),(1481,9076816018191502762162),(1482,136905708183753),(1483,711652310518341665),(1484,3449175),(1485,3137879),(1486,2576168111189302633407583976308806),(1487,3449161),(1488,2109610786955935926285395390889992),(1489,2109610786955935926285395525107720),(1490,2109610787560398836092710112460808),(1491,1148557009711120606),(1492,3431477246561202905094),(1493,2140029502323630850052),(1494,15839543365),(1495,3320792278522472734724),(1496,1135039062660972740),(1497,9298240007366002417800),(1498,139100905971886),(1500,15827743316089602965536),(1501,15385147574505182036028),(1502,13023964333070359429180),(1503,2535603292888472287334577115463712),(1504,114852565098911131373248581),(1506,2793801),(1507,139103389196484),(1508,139103389196452),(1509,9335160511064274591891),(1510,106115020243117),(1511,14130642861308592717904),(1512,3121495),(1514,3428106069242997031021915797119061),(1515,15168208933),(1516,9335160511064878760114),(1517,102762273731957281459183645),(1518,2040039),(1519,841867537073921337796724432978),(1520,14020097521899197399100),(1521,2535588435190149223542019976560672),(1522,12581116359116990382112),(1523,309521886043754414385807376404),(1524,106389641527147772021833753),(1525,841837009926003066741935742996),(1526,2535603292888472296343975930331168),(1527,132507124760749),(1528,12654903335411828588576),(1529,140204578291884),(1530,3514697),(1531,3547417),(1532,106114684543133),(1533,106389641527148872540094481),(1534,810733705034899477),(1535,15348632374980956061728),(1536,16711950537),(1537,559598468327831592215935361044),(1538,7708157486397560741648699153154068),(1539,4132561614353581309996),(1540,1085497264380436561),(1541,11073388584),(1542,124257967702056),(1543,7261830582517546880698291272876055),(1544,12544457057050414456900),(1545,16644571177),(1546,1040433780048076967),(1547,812122821504678280811744927752),(1548,99136086609449551411879961),(1549,103366240927878),(1550,1067469673342738564),(1551,812122821762973238486863757380),(1552,106115557138606),(1553,103915996954781),(1554,14020088509750529646652),(1555,2292179711696774792755625400336416),(1556,9408830389920510238877),(1557,2352999700990719471290939779293204),(1559,12886278169),(1560,12886376473),(1561,3481929),(1562,900799097895395409),(1563,66497856775238581375606917),(1564,1139548159443697837),(1565,139103388934308),(1566,864776896871931929),(1567,972865490711109768),(1568,106390084249006641569308697),(1569,314466089824209518745889587232),(1570,1148557009711120574),(1571,12618144956902162473030),(1572,85768417288277),(1573,86867257270295),(1574,117658348609669),(1575,117112149426308),(1576,99516876472454),(1577,124259109470341),(1578,16711868629),(1579,108312969494662),(1580,66497856775239681491239059),(1581,62870636653085369849487502),(1582,9408812373322977427551),(1583,240188780625143531241661005846),(1584,990910679572783237),(1585,972894631460675720),(1586,20106967047813608239363025499005911069),(1587,9408947493956987871391),(1588,1148555909729329329),(1589,720660062952030231),(1590,136905708183705),(1591,136905708085401),(1592,4868332964281059952614886513688712),(1593,8301994206003068993669),(1594,16711753881),(1595,7969709598505209872532),(1596,38388006895680449608409117),(1597,114852565098911132782338093),(1598,12654903335411828588624),(1599,127006747828393),(1600,948300457841202021045948170271),(1601,1148510824450457664),(1602,8301940149613870915732),(1603,9187383865151929393300),(1604,79172421296209),(1605,99517748904069),(1606,111225861386506744800010288),(1607,2535588435189964738085235238404156),(1608,972895731307806868),(1609,75263048623324056102576276),(1610,14093884498192089227295),(1611,139104932995292),(1612,37783433260371048564957213),(1613,132507124736176),(1614,113260906135695),(1615,103367843513964111937658905),(1616,108203214782563847118676038),(1617,1022571721747150195846537592854),(1618,869299193835159697),(1619,102763306749625409193877524),(1621,136905708282069),(1622,841837009925958029095454613524),(1623,66497856833787026402869393),(1624,477899564961164089680644505616),(1625,2089209),(1626,2039934),(1627,16711950551),(1628,77077544414117043620905126),(1629,72544367589844176610787472),(1630,103064763441275221303656456),(1631,8523409192380991725769),(1632,16643530793),(1633,2393611563733162676467502080507924),(1634,106115557081245),(1635,2576145825245727513675354702397462),(1636,314474552157359355011298205721),(1637,812120101642945084477869203524),(1638,1032312),(1639,972869339471618183),(1640,38387490413869084560539692),(1641,7969808689242353901701),(1642,1148550409084117152),(1643,16711950360),(1644,108203399286036679835312198),(1645,114852565098911130903347229),(1646,9335065929974206242976),(1647,1085473625686147231),(1648,8892344072205848141984),(1649,7969898751339095335045),(1650,69823768117495883099267225),(1651,846776246755106969),(1652,869299193432563872),(1653,106115020087441),(1654,106115489849489),(1655,1148524019999572113),(1656,14130498728526183006240),(1658,38388007003775639376035900),(1659,124806717800596),(1660,1148524019664150688),(1662,1085498367181136048),(1663,968391031027835033),(1664,59243416400319521383055493),(1665,109959283679319),(1666,76473782476075430529114247),(1667,75564874335441879278280861),(1668,38388007003775639510253630),(1669,103366240837765),(1670,77078356138423477337497759),(1671,4259943270604754603766150645590459758932639824),(1672,1035937873579024425),(1673,138552693170293),(1674,1139516820744831124),(1675,124807187701924),(1676,124257968619629),(1677,10201538601),(1678,8855401035659521876039),(1679,1148550411634352305),(1680,103366241132692),(1681,1108012517093875847),(1682,1148544912062750855),(1683,9408965512751396298927),(1684,9335065929974206136480),(1685,114852565071885135562416181),(1686,38388006850642804537008153),(1687,1013416030843011231),(1688,314470925933343368481358725158),(1689,9335065929974743187604),(1690,9150539889658148102169),(1691,139101174472878),(1692,102763306749625409194074141),(1693,135255904018630),(1694,7969952822021810364549),(1695,9113664467040757555333),(1696,846786653983331405525146026057),(1697,812122821762932697843678650385),(1698,16644472873),(1699,1139516821416157327),(1700,16711950489),(1701,138548934615101),(1702,9408947495606255337644),(1703,309519165997544756919897989124),(1704,1080973869852729385),(1705,1085473625216491680),(1706,138004548583588),(1707,9408947485157673500831),(1708,14093884498192089202719),(1709,14093884496544566927422),(1710,519972560664945459071521020202317666304028),(1711,4203989953799610364607341038379338966522994758),(1712,7047444454062500708488),(1713,3136320334185749331972),(1714,812122821762973238486863740936),(1715,9076766473646993752159),(1716,1148557009710989502),(1717,106115355779217),(1718,869298093987987519),(1719,1837530776884428881),(1720,1148555359906750654),(1721,7822306782151550607506),(1722,77078245219249011094184093),(1723,1148555360442638431),(1724,7932901679850289528979),(1725,968373436358566035),(1726,106115355779088),(1727,4575283472122610548780),(1728,2576175540340474259280834415018016),(1729,106390158035981287140532256),(1730,65289669010057028514799751),(1731,1148540514956067020),(1732,1148557007630377119),(1733,887303695062114436),(1734,65289669037080275546341511),(1735,9408812373322977894601),(1736,435807185773826451725500874887),(1737,106389641527145573804253216),(1738,14093884494344268242975),(1739,869283249304879120),(1740,106390084249003342833516576),(1741,7969961827575153287318),(1742,14020088509750529458235),(1743,14020088509750529450013),(1744,9408965508355497582782),(1745,9408979020804653588671),(1746,954875284611965077),(1747,1139542110049312935),(1748,14020088509750529368109),(1749,14020088509750529499195),(1750,108203214755541699262603271),(1751,869298644079050780),(1752,1148550411634475184),(1753,139102516584605),(1754,14093884495993535733819),(1755,130857387614409),(1756,9408924972110828986569),(1757,990910129816895557),(1758,122609975935006),(1759,8892235975917911023752),(1760,7748752016770491319457928652120096),(1761,106114751266832),(1762,623989487689483388551901184148),(1763,10201538625),(1764,905316443633033348),(1765,38091780385588636199186320060911211887806214455302),(1766,102763306875729497698246724),(1767,132505782591689),(1768,139104395690171),(1769,1837521980522930254),(1770,9335178533707510620334),(1771,2576175539736011349473519827648544),(1772,2576175539736011340464119670374431),(1773,77078097884006442719346847),(1774,1824027674583752780),(1775,1783495277937418316),(1776,106390084249006641368006681),(1777,132504104681649),(1778,138000857333908),(1779,138544975421525),(1780,74357461274957479163379847),(1781,869294244891959444),(1782,981902929958609095),(1783,2292179711696774801765023678332960),(1784,968391031363379333),(1785,972891882211819653),(1786,7969952822025031950483),(1787,106691983639995675218427924),(1788,2352999702804366491168061698342932),(1789,9335178500716188377173),(1790,8523395679932774531204),(1791,2576168112700718175857000131002400),(1792,14093884498194169970782),(1793,1148557009375371469),(1794,7140220300586809573380627290947616),(1795,62870636590033325060661384),(1796,106389051190798420002734111),(1797,1148538315999994054),(1798,15532703510497325809752),(1799,2535600813381616266739538607964192),(1800,1076486768202145926),(1801,106389641527148872808988745),(1802,13909281932424078098464),(1803,16711852233),(1804,106389051217824415410814993),(1805,8302034751047723458720),(1806,1035950524204638342),(1807,905307647540011140),(1808,7969961824275477561497),(1809,7969898762884168753285),(1810,113643491687329514750935113),(1811,9335065929974743072916),(1812,626464157218668824716580651142),(1813,13872496543862660702281),(1814,1148550412037005503),(1815,4990042282926429514369593045598345),(1816,309519165997544756920166334510),(1817,13154680941),(1818,1085491219885859022),(1819,140204444491929),(1820,1013431426824708302),(1821,2393564522011669832017055712542742),(1822,19608202266205466020106811986078670880),(1823,2535600813381616266737337235669021),(1824,2454463750953809599534918059819040),(1825,14130768977492932526140),(1826,13023946316472826789976),(1827,113643491687329515422023753),(1828,299617157098894243277373513760),(1829,7969714103204348756103),(1830,972864940955279495),(1831,108203214796074095909396553),(1832,14093884491596093440062),(1833,115457101755155197662339103),(1834,2292184663456931934276724996833312),(1835,63140865388220205712150747939890217006),(1836,1148524020469432480),(1837,959382182840967316),(1838,20106967047813608239390048746373120029),(1839,106692315812004387575529560),(1840,1035937876733272169),(1841,972865490711117959),(1842,16577495204),(1843,4605276766547374598339218445303158230772858924),(1844,132506319233197),(1845,8855193826645483528232),(1846,1843368),(1847,15839584420),(1848,19608080564319599263883720399700631583),(1849,15839584452),(1850,14093884498192559169598),(1851,9076770979996407218326),(1852,1085498363892047953),(1853,106113543676049),(1854,1148557007496159389),(1857,120960709206217),(1858,2576153250166027710283027342082068),(1859,16711868617),(1860,1148539963723473053),(1861,1013430876733325513),(1862,1013430876867567764),(1863,1085497267669508272),(1864,7121289988698373578900),(1865,1126035162276708530),(1866,7969754636151019479173),(1867,106389051208817216625811481),(1868,887312492832915590),(1869,66498779337639292866560134),(1870,66498779337642041645703302),(1871,106390158035979087915786269),(1872,1148550411030347951),(1873,9408839372927153725590),(1874,106389641527148872540086289),(1875,8892344075504718635209),(1876,8117540287063193264261),(1877,846776247694557317),(1878,1148544913740783817),(1879,103366241099924),(1880,1148555360108077278),(1881,1148536116774953113),(1882,1148548761964372158),(1883,7969930299079226622085),(1884,8043649714781443809426),(1885,8523368657784919343254),(1886,950367285595668612),(1887,1139543211641413789),(1888,9335137974921444171929),(1889,7379458821942680289296),(1890,7969862721992052097172),(1891,7933005268139210096788),(1892,1139548159443738781),(1893,140204712665261),(1894,129756667912356),(1895,544758906216522944908151144581),(1896,6235715653377287422097),(1897,972894631594926228),(1898,9408879927867479834831),(1899,8302007727800557535380),(1900,9076798002144061571207),(1901,8191327264457945768071),(1902,7969961830870668173448),(1903,139104396001444),(1904,9076770979996205637767),(1905,8302034753247350349981),(1906,68009493705636830541693076),(1907,8301940149613669589140),(1908,1139528917520589001),(1909,74357129229057803783684231),(1910,1139528917520195737),(1911,7121289985950399856799),(1912,8892303534860459868296),(1913,8892344063958369771673),(1914,12987449133546267705432),(1915,8523368650087397916807),(1916,1130525566757953671),(1917,8302034753247350628505),(1918,972894630990479507),(1921,139105000104029),(1922,1085497266528592041),(1923,968373436022988947),(1924,9408852908468806017232),(1925,990910679572709523),(1926,869290946692677792),(1927,15503753380),(1928,1139534415481462938),(1929,869298093518225553),(1930,9408852908469007302810),(1931,140201759989950),(1932,1148555360644874430),(1933,1071983719337238694),(1934,111225344864159680946511889),(1935,1135039063399170237),(1936,9076798003793396162695),(1937,314470019017617729175188652064),(1938,9187487472685860585624),(1939,1148550410023805104),(1940,132506990534832),(1941,1085497266461343919),(1942,534855084371945943980223701127),(1943,106389051208817217095589913),(1944,106389051208817217095589917),(1945,4990042282019735149658621567631494),(1946,8117436686676624883865),(1947,1040424433662099591),(1948,1139510222869733524),(1949,9076798003793396162710),(1950,15839420612),(1951,99517144965267),(1952,8892344072204908527752),(1953,117111478493331),(1954,7969898751338826875015),(1955,140204713058524),(1956,7969930299079092674713),(1957,9335065929974743187652),(1958,1148557009039925461),(1959,959366238378950809),(1960,972885831676248197),(1961,1013420427815624854),(1962,8301940149613870915734),(1963,1017932827092877461),(1964,1144046262788145329),(1965,103366643851433),(1966,76473450484245343721824413),(1967,1085494515534733448),(1969,240188780625134525140777033757),(1970,1148548762367180998),(1971,314474552895283167754157989920),(1972,887308094182588581),(1973,61147063979169079650284075099575926860),(1974,7261830582517546880698291272876038),(1975,2576175540340953888138649525747744),(1976,2576175540340953888138649257287712),(1977,10201079861),(1978,1842018980395655174),(1979,1032479775975951629076266516540),(1980,123709689569481),(1981,1080990362527146057),(1982,14093884494345342246999),(1983,1139548159443722414),(1984,631425893670441575936614187166),(1985,792726454291046533),(1986,114852565098911131373051949),(1987,7859218286896569548936),(1988,7859218291844841676948),(1989,106389051217824415410806801),(1990,131957436235919),(1991,12027736547755672788998),(1992,2535603292888472296341775363342365),(1993,2292169806060655839924442538180616),(1994,106390158035981836895911967),(1995,3006791),(1996,116010624778388),(1997,76472860098353094246867092),(1999,118211795820692),(2000,1148557009174192318),(2001,1148557009375518910),(2002,959372835650085017),(2003,812121612837113087063264665670),(2004,846776246755074181),(2005,559598469213288835045818826837),(2006,1121513417351659673),(2007,995412079304810661),(2008,106389051208817216156074001),(2009,9298240001316339613832),(2010,7121289985950399848601),(2011,106115422920873),(2012,6235720156976914792583),(2013,5030592243528567645568295047970964),(2014,16711950549),(2015,7932820615056929751176),(2016,62870599741582824055120008),(2017,9408979023552425877663),(2018,1013430876934627488),(2019,103366241058963),(2020,869298093987930257),(2021,7969754636150751002757),(2022,9335174030110567858376),(2023,139104395944149),(2024,12618036865012607426579),(2025,886400735498763035597200875593),(2026,1139543211641315501),(2027,1032479776197398126353701290061),(2028,7969961813278951940243),(2029,8301994206003069091976),(2030,20106967047813608239381041546313072657),(2031,959366237439295621),(2032,711654512695975969),(2033,2454463750954141640928243824713757),(2034,17046642807),(2035,2535600813381616266737337705431069),(2036,16644751479),(2037,9297861653862831333392),(2038,77078245480481981489201327),(2039,1080973868241920017),(2040,7464233777429770646554098381996108),(2041,5940558740992907526172),(2042,2576168111189302646921681460396064),(2043,38386900045993434027507756),(2044,139104999932077),(2045,12986944728738331992096),(2046,240187571441019956135555612716),(2047,16712130662),(2048,14020088509751603454037),(2049,2039897),(2050,8191327264457341788313),(2051,135802303979684),(2052,1035941177416278183),(2053,279808000370424894123485380652),(2054,106390084249006641502658592),(2055,14020097521899197530172),(2056,959370086871089305),(2057,38387564200849228427763744),(2058,59485346393230877836646678015892307972),(2059,314474552969101674194794111049),(2060,2576168111189302646918382388240409),(2061,106390158035981836896362576),(2062,7969952812676565639318),(2063,111225344855152481960271920),(2064,7969714099905612619911),(2065,1035941177416278159),(2066,96768364961801),(2067,115457101795695841048797263),(2068,200664764760108),(2069,140202699489439),(2070,14020088509751603191861),(2071,14093884498193834369118),(2072,13577312605488242360365),(2073,106389051190801168849281056),(2074,77077876437481676487254166),(2075,933444573054567718107344601165),(2076,1032479776197398126353835532365),(2077,1139540463197888669),(2078,1841997539046645766),(2079,99517144924221),(2080,7969952790685863182469),(2081,111225344837124888237309997),(2082,74357129229057799958372487),(2083,14647097629632178044934),(2084,14499559723435532320797),(2085,1148555360108077246),(2086,8301940144115842990216),(2087,7748727257969816292311925057536079),(2088,9408965504507206557855),(2089,12885893173),(2091,57430876234641815261855886),(2092,11275280409),(2094,8458775002182810418343014640050261),(2095,27204041057644087159070738),(2096,725163654659670032),(2097,1013398437112299536),(2098,786473),(2099,628950009975867557095984758808),(2100,9335065917328211706009),(2101,1010274529158647972564272996414),(2102,490283500006225885933737607192),(2103,106113677860892),(2104,14093884494344268259387),(2105,140203907670214),(2106,16846258372),(2107,139100905013276),(2108,1783494178157273166),(2109,139104395755684),(2110,139104999669872),(2111,1139548157631701104),(2112,12886147193),(2113,140203907670182),(2114,990898029350322228),(2116,6652887869636691537966286678171653),(2117,106389051208817216625811473),(2118,3925396681325878579465735760617648464737787925),(2119,869298092913967134),(2120,99516339626118),(2122,6678405983748827086872),(2125,99517144924229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5e12e806d04e9 0x154135884f018d 0x23ea02ac9c313b2 0x3fc40440c787ce) (w 0x371c02a40f581ea 0xccc67b82e281ff 0x100e37d87e485c7 0x208e4f08c8513b5)) (q (w 0x1ea43ba824505c5 0x1dd43cd891714d6 0x9ac00c87850ab2 0x25fc79c89e885c7) (w 0x14ec0178440909f 0x2fd448a8a670812 0x85c4114409923e 0x2ea420489e1132e))) (q (q (w 0x1e6c27e8517109e 0x18843c285590eea 0x9ac00c86310c6a 0x9aa171c2e301fe) (w 0x2b1c17185192136 0x13f43c2879b122e 0x147a171c5590eea 0x2b1c27e82e32136)) (q (w 0x15643ba879b122e 0x25fa171c26b0f0a 0x1d3c6ad416582ca 0x356c1d482588883) (w 0x3db4379874f0d5a 0x279479b89e3080e 0x914016806d20f6 0x23ac02c89e90016)))) (q (q (q (w 0x47c0878915151a 0x13f4078851f07c6 0x1e143cd8917158e 0x4132445c7750ab2) (w 0x167c72548fb8106 0x276c00582170106 0x59444589e1132e 0x147c23788631096)) (q (w 0x46c087811f0d66 0x2b1c27e82e301e2 0x1dd402a879b122e 0x18d431087850ab2) (w 0x9ac00c86310c56 0x41e46e540ff81fe 0x342409f83a9104e 0x36d448b8c950f52))) (q (q (w 0x13f429a803d151a 0x1dd43cd891514ce 0x6447087850ab2 0x2284082884e85c7) (w 0xb8c29a803d04d6 0x13f441988e101b6 0x1dd43cd891514ce 0x55400c87850ab2)) (q (w 0x3572425c05501fe 0x61428c88a52112 0x22c41d587af018e 0x2a3448b8ac71096) (w 0x14d401e891f17ea 0x20cc47080db05c6 0x1e6c48a8a6709fa 0x643c285590eea))))) (q (q (q (q (w 0x61602a80ff02aa 0x199c2d289bf02ed 0x1e642998513030a 0x9ac07f88e10266) (w 0x1ea414e41858866 0xa763c2877509fa 0x85c0b883990d6d 0x4cc45080d9132e)) (q (w 0x42c6ae42e382aa 0xb8c64a83ab0276 0x2442171c03d13c2 0x10d41718667168e) (w 0x1acc28f846f07ce 0x1e642998513030a 0x237c5468917158e 0x299c27e8535123e))) (q (q (w 0x15643ba879b122a 0x3fc47081330f0a 0x616135801900aa 0x222c4bf9049108d) (w 0x2454533883302ca 0x147c359846f0236 0x245c56384fd01e2 0x15643c280190f36)) (q (w 0x3a7c4bf41658eea 0x1540b2818485c7 0x5a44ed416584d6 0x4cc135816993c2) (w 0x61607f88e102ca 0x31421ad03f07a1 0xeac0c084cd038e 0x4fc41b88ad1ca6)))) (q (q (q (w 0x209c6e9885715de 0x784488885d091a 0x11a42e885c51f76 0x36c0c286671d3e) (w 0x220c3cc85330a26 0x247c46f8921107a 0xf40998a8d1b6a 0x245453384fd0a6a)) (q (w 0x1e142ac87750f36 0x6402a80ff11c2 0x3160b2826b02aa 0x10d209fc13302d1) (w 0xeac3f486ff050a 0x123457780011ca6 0x17147dd81e11222 0x147c237813f0cce))) (q (q (w 0x14cc28980c50d66 0x2b1c49088830f32 0x36d448f88df122e 0x14d401e8133151a) (w 0x1e6c48a8a6709fa 0x23843c285590eea 0x55400c805501fe 0x276a000c16504d6)) (q (w 0x265c10b80c59eaa 0x29e468e413f93c2 0x5a60bc859f04ca 0x8b44a58ef312a5) (w 0x27844df840102d2 0x33441b783d105ca 0x12540f38aef1ca2 0x1e9c3d787e91aba)))))) (q (q (q (q (q (w 0x4fc64a88b10756 0x36d449088830a66 0x14d401e8133151a 0x1e6c48a8a6709fa) (w 0x23843c285590eea 0xb8c23785c30032 0x3c408d86b30a3e 0x245c56381650002)) (q (w 0x3fc135891f11be 0x6402a879b09fa 0x63c285590eea 0x371a07fcf391655) (w 0x64e180550002 0x2ff44e68ee31681 0x1e6c48b8ac70a3e 0x15643c2877509fa))) (q (q (w 0x188430b8001063e 0x16ac2e180190c6a 0x144c21987990a66 0x97c1308e2880ab) (w 0x3d74398865e827f 0x5964f089e50d0a 0xbb40b4c6a513b1 0x19409f81650bce)) (q (w 0x111440b840113c6 0x1ffc29d88d313d2 0x37c2ee846b12fe 0x3c407d81070212) (w 0x2fd4485851f1052 0x24742048ac714ce 0x1e6c48b8915123e 0x15643c2877509fa)))) (q (q (q (w 0x18ac30b800100b2 0x278410b81550b86 0x18d402a89970c42 0x1dd427e8b6b0032) (w 0x202ac5590f0a 0x3c441140658672 0x1e6c48b8ac70a3e 0x27544f082170eea)) (q (w 0x1e1427e8055132e 0x18d431080010ab2 0x15602c89af0032 0x4fe82f83150539) (w 0x1ada0b2c30b17f1 0x6161cc81710b52 0x1cac35682b91fed 0x1f7c34683650f82))) (q (q (w 0x31c18a875b064a 0x464086800b005a 0x279463d823b030a 0x4fc29d813302ca) (w 0x1641f3833913b2 0x18d44cb82170c2e 0x2484435862113c2 0x24544758a6714d6)) (q (w 0x40e4431891d1216 0x211431586310f52 0x2b1c69c897f20ba 0x1dd400c879b122e) (w 0x13f400085590f0a 0x15602a85170b86 0x61607181191529 0x1544ed88231eaa))))) (q (q (q (q (w 0x278431a8997042e 0x2b1c69c897f0c42 0x1dd400c879b122e 0x13f400085590f0a) (w 0x1d6c12b882280ab 0x3e14190836501e2 0x23ac02a8cf50d66 0x245c48a8a6b2072)) (q (w 0x1dd427e87a90f36 0x18ac00085590f0a 0x18d44cb82170c62 0x15600c862113c2) (w 0x1940b4c21702d1 0x18844f0805513d2 0x275400c8635132e 0x15602c89af0002))) (q (q (w 0x3ec084880120f1 0x278212bc51f0a32 0x41b44b180ad018a 0xce41d8902f026e) (w 0x2224438834d0822 0x174c42b8863027e 0x40e409985cb20f2 0xb0c2008d390f52)) (q (w 0x380424a825707c6 0x299c29a803d151a 0x1dd42ac8785158e 0x4245d540ad89fa) (w 0x14747c2907101f6 0xf416180ad19ea 0x299c54685351c02 0x245c48a8ac714d6)))) (q (q (q (w 0x1ea4684879b11c2 0x15643c2877509fa 0x2b602a80010032 0x3162038a690a69) (w 0x28a09fc5df1311 0x40ec0dd848710a2 0x1dc03e89d920ee 0x88c2e181710672)) (q (w 0x147c078810712fe 0x238448b8133158e 0x1e143ba84fd0f36 0x27a402a80010ab2) (w 0x8847dd40a3815a 0x147c84680f113b2 0x4cc5638a6711be 0x25fc48b8915123e))) (q (q (w 0x27842ea879b11c2 0x14cc28981550146 0x1e143ba879909fa 0x275402a80010ab2) (w 0x1b7c83a40a38002 0x25d44b8825794f2 0x281c760898284cb 0x2a135c9ed1416)) (q (w 0x42c83b428580da 0x14d4415813b027a 0x299c546822f132e 0x24544ec8169158e) (w 0x1e6c4708065122e 0x15643c2877509fa 0x27a42e180550032 0xa54005410b815a))))))) (q (q (q (q (q (q (w 0x41dc06c82211d9e 0x175429a905f12fe 0x27842d28a670b8a 0x42c48a813313b2) (w 0x10cc3cd88e100ca 0x1e6427e85330a26 0x1542ac87850eea 0x2b44f480a30b86)) (q (w 0x14d4200845680cb 0x167c3cd891514ce 0x15643c2877509fa 0x20c05183e300aa) (w 0x2792085c06513b6 0xa564ec89e91d82 0x9842458f590cbd 0x276c4f18aef16ba))) (q (q (w 0xafc81e429d8802 0x103472886a91ba6 0x2c14a871f053a 0x8847dd8119021a) (w 0x14d401e833913b2 0x4cc53388eb151a 0x1e6c470897f122a 0x42c4f085c50baa)) (q (w 0x13f4299851300ca 0x15643c287750f32 0x400c87dd00b2 0x28c23780ad00aa) (w 0x226a032c00113aa 0x31c83587530386 0x14641f288331102 0xf47ba8a8d01f6)))) (q (q (q (w 0x14743c28a670a6a 0x28e27e85590eea 0x3c4083813f1f75 0x23843598bd50266) (w 0x43cc85330a26 0x42e269871c815b 0x276c05682231dc9 0x14d401e80df0146)) (q (w 0x41c5638a6712fe 0x245c48a813301e2 0x1dd43cd88e10d66 0xcfc4b180550032) (w 0x1e142ac800100ca 0xe94076400189fa 0x44d740198e5a 0x11ac21e400180b2))) (q (q (w 0x16608d8ee680ab 0x1f2a032c2f31989 0x28e69c85e106f2 0x2b611185a102e9) (w 0x21b2076c9290e59 0x70e161813f853e 0x13f474f85d51bed 0xb8e6408c94853b)) (q (w 0x1aac3a7868b1805 0xc861208c3a85cb 0x1ac21a6c0810c59 0x2fcc6ba436f8e0e) (w 0x81c7d843d1851a 0x10467118a968813 0x35ca21ac0691b21 0x345c195869b0636))))) (q (q (q (q (w 0x1f1c369835f0666 0x41a2234c51317ce 0x339a235cfb715f2 0x30ec146448d8736) (w 0x16ae00089e6899b 0x177e0418b271de5 0x2ed47ad8d170999 0x133613c827d058e)) (q (w 0x3f0a2f3c2450106 0xccc1978bb50ec6 0x1a2e11283d88d0b 0x46c056839904b5) (w 0x168410b8e95042e 0xcbc73187f684b7 0x46c12d8223015a 0x1dc14240ad8b42))) (q (q (w 0xf8c3698c8e84b7 0x278434c86970ba6 0x3abc0568cf706be 0x46c27e8533048a) (w 0x1d8c3cf40ad8b56 0xb92346c245065e 0x278c129878b080e 0x1b44758f3704f2)) (q (w 0x47c653800b115e 0x3cfc2f0868d01e2 0x13f44ed897f048a 0x1a9660e869685cb) (w 0x2b62d580ad05c9 0xb9608d8c230665 0x27a2056c0ad13d1 0x99a056c0ad0ef2)))) (q (q (q (w 0x31d405646b3809e 0x1a141e240ad8b56 0x1d8c1998387071e 0x9142664685865e) (w 0x1ade79f825b099b 0x2b62d59003015a 0x27944f186f3202d 0x1bfe4f489db13c2)) (q (w 0x1a6434b80271839 0x1d7c3b1832f0e3b 0x1f2e122879f0eb7 0x39d240bc5ab0a26) (w 0xd845468dcb0752 0x236446b8139026a 0x8146f08e3b17da 0x174c3bc878909fa))) (q (q (w 0x2bda1b0c6210f52 0x209e0788b2b071a 0xcb4199831915e5 0xc0421a48299846) (w 0x20ae0f78e3a886b 0x20ce34b83ef1e3d 0x32d2422c6d51c61 0x30044f089e906c2)) (q (w 0x44c234436192c6 0x2cf400587a9125e 0x1474038807b12ee 0x1de42e9837d1966) (w 0x9144ba896d12ca 0x11a634680f11802 0xdf452a8b151b91 0x17544fd8daf1322)))))) (q (q (q (q (q (w 0x80c806484b8ba6 0x2b1c4a3862111b2 0x32cc28e808113d6 0x27a44ec877906fa) (w 0x278442580f109fa 0xd842348c010d1a 0x16ac40b80ad09fa 0x11a6473800a86c3)) (q (w 0x44e005811312fd 0x146c047808b0ff5 0x4e441c8ac70346 0x3a7c71d88e311b2) (w 0x27ac4a387890c42 0xd7c2ea820509fa 0x4bc06c831b0656 0x3c42898113032e))) (q (q (w 0x2c1c78fc68117 0x2784234808b13b2 0x1ec0408c0112c6 0xd842668cb300e2) (w 0x16ac40b8433048a 0x30044b3408b815a 0x156c2aa855712da 0x22e2d580ad0116)) (q (w 0x87469782a907c1 0x17bc2ff8464815b 0x44e16e889481b3 0x20aa1b0c3bf1e31) (w 0xe544e244698c46 0x22c4e1468d92fa 0x1fee38987f88117 0x355a40bcc330885)))) (q (q (q (w 0x31347a8482b9bb6 0x1c3c3c98ba69097 0x1b841f7869c909f 0x21763478ede90a3) (w 0x1c72436c5b90c19 0x28ea438ceaf1a2e 0x401a440ca291c6e 0x5ac4264883848a)) (q (w 0x1a52445c38f0b6a 0x1192225c73f0896 0x2a8244ac5ed0bfa 0x226e3ea83dd0dda) (w 0x115c22d84a10861 0x2296026800a9143 0x1fe2456c70f0855 0x1a72458c1dd1f1a))) (q (q (w 0x2962470c24707ea 0x174c3108be117a2 0x276c649897e9203 0x24b406f880e9223) (w 0xf2c00b8be1007a 0x174c1b6877d09fa 0x203e3118e7081bf 0xdb43be80df1201)) (q (w 0x1df4083829c81bf 0x24061638266853b 0x27aa4dfc27d04f2 0x1a3c7d940df81be) (w 0xebc37c8b0e939b 0x31ec6ac87e31b2a 0x17742e58a6b1276 0x21f466188bd1186))))) (q (q (q (q (w 0x1ea4080877d0c6a 0x295618f8c3090fb 0x29a62ee85cb161d 0x21f2577c3791991) (w 0xd7c6b6487d826e 0x2c060788fba95e7 0x26fa593d0290db5 0x291a4dfc247139a)) (q (w 0x1f0a4e6c4c518fa 0x2cde3d486630e42 0x2d060b88c871d85 0x3dc47fa86f9111d) (w 0x3fbc0f9813d1886 0x13f46438b411336 0x2f9a447c7a90ba6 0x13f43d486630e42))) (q (q (w 0x1dc4df4b478ba6 0x267c0a381430016 0x2cdc50649bf8a66 0x13146438a6b1276) (w 0x3c445e88c303c2 0x330c52c8e3b1576 0x4cc2e984fd137e 0x13142658b40937f)) (q (w 0x38ec55d80f103c2 0x2aee2e984fd1986 0x1bfa59bc6f10cc5 0x2d06333843317ba) (w 0x2a3446c8b470ce1 0x13f428e88af158e 0x3c44884b478ba6 0x41bc4474911820e)))) (q (q (q (w 0x3ec08381091222 0x2aec5a08b4701e2 0x1d3c24f488f8efa 0x23b42038a47093f) (w 0x2d1a488c6f30c42 0x132c33c4abb8c42 0x2aec4f54b418406 0x2d1e080877d13ca)) (q (w 0x2f6c2ea81fb17c9 0x3bcc5b0881c96bb 0x2b24338481d89ce 0x13843444b5f8a3a) (w 0x19c43788e7896d3 0x1ea431086630f86 0x2ea626e873e96d7 0x2ede4b18d490b55))) (q (q (w 0x2eda5e1c78b13c5 0x37a5dbc08b14aa 0x16ac5e189e11966 0x30c42d58bdd0116) (w 0x27645db808b063e 0x331442640df93d2 0x88466283e0909b 0x2136110884c976f)) (q (w 0x21341de82f307bd 0x2d1e3ee8b46909b 0x230402984b5102d 0xc9240bc27b0e7a) (w 0x335c4f04bd18472 0x25dc6a48a2e97a7 0x235c49d8b6a97ab 0x22f453388c314d6)))))))) (q (q (q (q (q (q (q (w 0x13f452389e297cb 0x31d44b14bfd8c42 0x2ff4616c9db183b 0x174c3be8bdd17ca) (w 0x32d42d54be58616 0x22c5e98be517fb 0x1bfa5f2c5ab01be 0x2f744b184331a92)) (q (w 0x1e9237fc5ab17ca 0x1e345ea4c319552 0x461886ff0f3e 0x26fc44746ff8b56) (w 0x18843c487dd0efa 0x37c04589e512c6 0x2ff437f8be50b56 0xb5c40b8c9e8dff))) (q (q (w 0x16041ef8997059e 0x101c185822902ca 0x1a5c056899682cb 0x28c55886d3026e) (w 0x278c0b2897f0bc2 0x1ea4080877d09fa 0x251a051c08b0616 0x265c73d8bf90226)) (q (w 0x2794577887d12fe 0x28c3c484fd13c6 0x2f743cf85a70ebe 0x14cc28984330f4a) (w 0x1bfc0aa85ab01be 0x30044ed40a38116 0x28c0b2c9e10227 0x28e2d58cb50b56)))) (q (q (q (w 0x2a345a3830b16d5 0x24bc56388d9115e 0x4042e9851d167a 0x28c65a877d09fa) (w 0x16ac06f808b0dfe 0x88442640a393d2 0x16ac0008c3081bf 0x28c2ad85570aaa)) (q (w 0x1bfe19b89f88147 0x119240bc4a508c9 0x10ac35c484d8bda 0xe0c55086748d73) (w 0x18ee10a863b0726 0x2dec1ca82f3165d 0xe7441f8f2a8ceb 0x20fc79443898712))) (q (q (w 0xe2636f83891ba2 0x1bac1f790750fa5 0xda466887ec873b 0xeac1da8d951ff6) (w 0x73a1b4c1f5002e 0x73e03e8a970232 0x22c310810117a5 0x2f4c2d543b58b56)) (q (w 0x21f604581010fdb 0x101c5ce849f0a69 0x278a24fc7890de6 0x3f044a3488f97ba) (w 0x170c25a84c71c52 0x31428c843d00a6 0x30cc45e8ac7080e 0x31627e8a471182))))) (q (q (q (q (w 0x3144dfc3e31595 0x265c3af820b0732 0x1e244f2879f12fe 0x23bc46b893b06d2) (w 0x291c4608a671186 0x1df427e89e3080e 0x28c2d58bdd0f12 0xed4045810701e2)) (q (w 0x22c080896310fa 0xda663a89da818b 0x4044b180c50b56 0x223c2d540c58116) (w 0x31443e83b59222 0x31d44ed84fd0f12 0x22c08089630b56 0x22c19b87ec818b))) (q (q (w 0x101c78188108fdb 0x2f743cf89e30eba 0x314045877d13ca 0x21f63f680a30b56) (w 0xe7453c87b508c9 0xa744ed897f0712 0x30b41028df90b86 0x188405185ab10fa)) (q (w 0x22c3be80c50fda 0x2782051c9e509fa 0xed43f640c59a92 0x28e27e87890146) (w 0xcdc0518c2d0b55 0x19da051cbfd0116 0xa5214ec7291252 0x101c43d897f1222)))) (q (q (q (w 0x278c3c487bf09fa 0x2f4c4b18cb517ba 0x34da14acc2d0116 0xf841ef873d05ae) (w 0x37e433881e1096a 0xe763cc8c308713 0x2fe41dac5cd07b9 0x13f45ae45cd841e)) (q (w 0x17344cb47ed8c42 0x1d743cf487d826e 0x330c2e189298fae 0x1fb44bf839510fa) (w 0x276431081010efa 0x278c65a87ed8f16 0xed41f0487d97ba 0x1f9a1dac21d0c96))) (q (q (w 0x8ec140827f0762 0x3db43ab874f064a 0x1ffc4398841108e 0x4d409b88010ffa) (w 0x4d620387890272 0x27940af9025198d 0x265c83b8c9703c6 0x23145fb864b15f2)) (q (w 0x22f4563851d0b86 0x13f43c484070a6a 0x4d41c181010efa 0x21f44f0826906be) (w 0x230447788c510d6 0x147c1f388c31276 0x22f43be8101158e 0x13f43c484070a6a)))))) (q (q (q (q (q (w 0x2b1c28e85c31252 0x1df427e8535117a 0x4d620387890202 0x4d431a83b5132d) (w 0x22c43e89e102ca 0x223c65a89d9052a 0x4e61648b2e826b 0x78e4a38d7d1f91)) (q (w 0x1e7c3ae907720f9 0xda4203891110f6 0x223c4b1878909fa 0xa0683289ae84ff) (w 0x1fca13fc13504fe 0x88472c42958d9e 0x305a1dacecb072a 0x9fc65a464b80c2))) (q (q (w 0x1fc42578d6884ff 0x2bdc4e147578f66 0x21ce1c789c29083 0x278c4f2891113c1) (w 0x2cfc3d285a113d6 0x1e3c3bf875d09fa 0x30b44b188730f3e 0x9fe4ec8cb304fe)) (q (w 0x9543d888791add 0x2b0c7288f7d0ce2 0x23ac54688d90d52 0x13f428e88af158e) (w 0x95637986210f12 0x251a354c33b135d 0x1aa413f487989d2 0x7846ff487b826a)))) (q (q (q (w 0x265c12a889b0e82 0x279437986210f12 0x4dc2344255967e 0xe3c59085c304aa) (w 0x13f44e1882713c6 0x1d743c4827f02aa 0x26bc43d879f0f1e 0x4d41404255826a)) (q (w 0x355a12accb504aa 0x35a41e18bb515da 0x9fc09a8c2e8503 0x1e2c7e9413584aa) (w 0x27842ce89da84ab 0xf6c3738aa084ff 0xc2c225478f8faa 0x1af44f2444b8dbe))) (q (q (w 0x258c2d18fcd185a 0x4d42898fff0f4a 0x27aa413c79f0ebe 0x1aa23f6c78d0fda) (w 0x41fc4e1487b84d2 0x3ffc3ae86bf10f6 0x1e942258fcc90f7 0x1af43f6827e8897)) (q (w 0x144c4d7844b13ca 0x21ec3d28fff0ebe 0x112e09a879f104e 0x112c4d78b0d1385) (w 0x1d8c09a882710f6 0x1c9a09ac9d90f3e 0xa47b483ff0726 0x1a3c36f86950d2e))))) (q (q (q (q (w 0x1fb609a85aa8897 0x14e2413c13513cd 0x180433a487b8266 0x3d5461f8c4d0262) (w 0x3e8c6d1873690fb 0x1a6244dcd1f0e06 0xffa462c3f5049e 0x244612787278e4e)) (q (w 0xfbc23284d30e7d 0x24a634a87b51bc6 0x2b2e69b870716ad 0x378a576c33d135d) (w 0x35444d94aef9ba2 0x2c36576882695ef 0x2d1e4bf8f63132d 0x8bc4f084fd0c42))) (q (q (w 0xc2c31d8b7b07c2 0x2c025aec30b1596 0x170c499819b0266 0x251c59784cb03e6) (w 0x265c1d2830905e6 0x144c1ee83e113ca 0x18ec33387750a66 0x66c1108b468337)) (q (w 0x66e31084fd0c76 0x21f2580c08313b5 0x144c4f088230b3e 0x20c31d831f0a66) (w 0x208c11789e09047 0x2d7409a819b13b6 0x4d64138963161a 0x2c040cdcaf904f5)))) (q (q (q (w 0x4d41c98383182a 0x24a209ac963161a 0x1b7c59f8dd10eca 0x4d609a89e29047) (w 0x28ea494c8230895 0x163a580c9c10d92 0x12143678d690eae 0x2c043c98aad15c6)) (q (w 0x378c565458f9252 0x3e82586c3831253 0x2d1e3678d370e22 0x163e2c78b0d1602) (w 0x3e02580c6231ec5 0x1b3c5568d690b72 0x199c4f58b0d8f26 0x32125aec63b0a66))) (q (q (w 0x28bc56f822f10fa 0x2c3243ec0830c76 0x2b7e31d886f045e 0x2d7456f887d1419) (w 0x21f618f85330a26 0x28343c987110d61 0x305413d80830d1e 0xe4c1c18d3715f2)) (q (w 0xc7c289858f10fa 0x34dc6f18b1c8b1f 0x28c436f8b3f0706 0x289a43ec7b30d92) (w 0x262c11789a31602 0x26e406f886f0c76 0x4d42c78a3510fa 0x209c3f684fd12c6))))))) (q (q (q (q (q (q (w 0x1a5448889c6826b 0x1a3c36f88230d2e 0x26b22c7c1350a26 0x26ba43ec9d10d92) (w 0x1fb42c789e50d92 0x24a443e458f904e 0x1fb42c78383071e 0x21722c7c135104e)) (q (w 0x305413b487d848a 0x3edc122832115f2 0x4d44e189298d1e 0x208c518458f8b1e) (w 0x179c4dc4adf8d92 0x28144e7838f15be 0x209c3f6858f12de 0xe3c4884135826a))) (q (q (w 0x1b7c22586970d2a 0x39844dd844b8d1e 0x91c39386948b1f 0x144c3478edf0dbe) (w 0x1294278472793ca 0x1cdc117822b08f2 0x1b7c58483e10e7e 0x1c9c7bd896f0616)) (q (w 0x10cc36686c70b1e 0xc2c56547278a26 0x1c9c4f189e51223 0x10cc36686c70b1e) (w 0x209c3f68513026a 0xfd41238f0e826b 0x1fb646c86708e4f 0x26e64b3882312e1)))) (q (q (q (w 0x26ee4d988231375 0x2c2440d84790e7d 0x2dec1f0822f0dbe 0x26ec4f285130616) (w 0x436186bb1372 0x1cda4ddc135104e 0x1b7c565c19b05a6 0x2be40418d3715bf)) (q (w 0x1efc4bd898d04d6 0xe22135c3950706 0x18842ea8bdb1592 0xe26083877509fa) (w 0x1b464d986d1136d 0x276c4bdc08315bd 0x29346f183890da2 0x9ac00083831a6e))) (q (q (w 0x1b0c4dd869f12c6 0x4d441380010d76 0x34dc57c8b1e8713 0xe0c4af897112ee) (w 0x26ce58f89c08da3 0x266c0d1808f0119 0x1f40418fe11296 0x20e45338a4915be)) (q (w 0x17545ed88b9115e 0x23615b810709fa 0x25ec501888d1419 0x378c4d9863b011a) (w 0x34dc4f280010d86 0x1aec1ca838306be 0xe24368826b0002 0x435d86c31376))))) (q (q (q (q (w 0x2b2a046c135104e 0x2a6c0418d3715f2 0x271c4b089ad13a2 0xe3c1c187bf011a) (w 0x435d86c31376 0x2046c135104e 0x234413808f8d82 0x1bac571408d826a)) (q (w 0x9ae41189e4826b 0xcfc4e1438393b6 0x26bc4948a4c8713 0xe0c000871f0712) (w 0xe0e0468827068e 0x209c1c1838f0711 0xe240464383811a 0x1c1c69b408d904e))) (q (q (w 0x91443846d18e6e 0x10cc289858f10e3 0x436386cd071e 0x27641c1808d104e) (w 0xe0e1f78bc6811b 0x29f22c7c6e70519 0xb1c39b42fd85fa 0x209e38687348dcf)) (q (w 0x2622373c2d30dcd 0x60c57841f983f2 0xf061e088f4911b 0x37fa47ac6f3111d) (w 0x26b66fc897b8e82 0xe7a4d9c78b1a81 0xf3c5dc49bb869e 0x13140bf8141121e)))) (q (q (q (w 0x243e37a900a8283 0x1ad2524c119186d 0xb6435c4425884a 0x362a05dc0bf0176) (w 0x121c15946b98046 0x29f62c28cbe8567 0x3df2564c1971fe5 0x16344344acb8f12)) (q (w 0x2b7e2c18edc90d3 0x2052578c7811c01 0x195c68648158ee6 0x2c363bd8f849603) (w 0x323258ec5611e5d 0x1dcc7234b1f8d76 0x29ce3c38a7296bb 0x409a5b5c77b18f5))) (q (q (w 0x308c1e84bb98f0e 0x2f1e3bd8d2a87a3 0x3a9240ec59f1039 0x1de47bb4bd58c52) (w 0x2ff63bc8fd697cb 0x26ba617c64719c9 0x240c9416982d2 0x2ee16880ba8327)) (q (w 0x142157c20b055d 0x140c0e240518e0e 0x23b635e88ec838b 0x27320b1c20f02c5) (w 0x1af424f49cd8aba 0x11a62b08468893f 0x73a3efc7e10fbd 0x1e2473341cf841a)))))) (q (q (q (q (q (w 0x2d2e6b18b4a8fc3 0x10d261bc39b1629 0x8ac43f4435841a 0x30be2c48c2e90ff) (w 0x16a20c9c4630325 0xb4c02845a9821a 0x7162aa81c480a3 0x2d2a234c13708d1)) (q (w 0x1d7c7e64b4b8ef2 0x13f46fc4c3b8f3e 0x26bc48d808c989b 0x30b41a0808c9237) (w 0x31f62898c3a98f7 0x31f263dcc7b135d 0x18844f04c818866 0x278447a8140990f))) (q (q (w 0x321c4f286cb05d2 0x32060468e6d1902 0x28c636586c51461 0x32d463d8c81135d) (w 0x1f6c3db858e98f7 0xcdc046458f8fae 0x310a616cc2d1386 0x22c6fd89ad0d42)) (q (w 0x13f43cf888f0eba 0x8143108789063e 0x44c65a89e1011a 0x276c2f389628227) (w 0x44e63d8c2d0226 0x27924d6c2451dbd 0x223c35e8c2d9876 0x10cc04685130146)))) (q (q (q (w 0x25da051cc7b0226 0x155c1ce411396b6 0x279c051855b0aaa 0x3e3c7cb87008147) (w 0x1c0660989bc873b 0x386a63dc18703b1 0x8144ad4c818c92 0x15544b64c8783fe)) (q (w 0x246e63a891b0ab6 0x32362aa85571405 0x23d436582e90281 0x23431089db13ca) (w 0x27ac63e89af191a 0x2320a0c91b13c2 0x26f451585551982 0x1fea0a0ccb30282))) (q (q (w 0x1fd23fdc6590786 0x1cdc30682c90b72 0x139453c86df08ea 0x1ecc59f8bb50e16) (w 0xf240a0870088eb 0x5064f08555011a 0x350a272c10712fd 0x39b40a047019866)) (q (w 0x246e59480a28283 0x127c6164b2998ea 0x144c44789e10c42 0x2ca448d836909fa) (w 0x2ca648d8d49196a 0x2ca42aa85571861 0x3fa48dc91b02aa 0x50448d80a301e2))))) (q (q (q (q (w 0x144c2f387ca8147 0x279c051891b0282 0x26dc3618a268147 0x257c361896e81ff) (w 0x27043618a348283 0x35447358af69237 0x2ed4385873492bf 0x1ecc23a8b3f09ce)) (q (w 0x107c00544758dbe 0x1564521808c936f 0x6342e049c18146 0x156447f808c95ef) (w 0x1a8429a4b298146 0x23435b8dc68d43 0x2ca44e080a30ab2 0x3d7c5608860811b))) (q (q (w 0x273a051c28b0e0e 0x2812430c9d10d76 0x19da4e0ca070d76 0x2d1c55640ed81da) (w 0x314c0128530939f 0x23945414b2987fa 0x49c0dd48e58f66 0x1a3c32d4c318126)) (q (w 0x77425180d498fb 0x4e41f04c8f816e 0x180c232413987ba 0xa3264ac5f11927) (w 0x136c22d42c98592 0x32fe5ee89e69953 0x314a660c33913dd 0xa32661c68f048e)))) (q (q (q (w 0x1ebc2db42a98552 0x21622dbc62b0a06 0x32fa1b1c36306ea 0x31621bac9630712) (w 0xb0416247af822a 0xde30380368583 0x1192162c6c70e51 0xcfc37f4c5987ee)) (q (w 0xe5411481388dff 0x2dbe3c48b6e997f 0xe7a663c76b0705 0x140c29c4cc986a2) (w 0x4f44914cd78c56 0x18d44cc413d9002 0x339630b8efb13fa 0x3c3240bc477102d))) (q (q (w 0x14243e98f4b0d26 0x3f1469b86650f6a 0x5a41178efb0272 0x17e44d788ff13b2) (w 0x27846a289e70b2a 0x2e0a332c3750a66 0x19961ba86650b36 0xf7c1f082cf1a6d)) (q (w 0x339e1c788229707 0x1b7c1f88f3d1701 0x17c4284852899e7 0x1d5e367875699f7) (w 0x1192686c40120e5 0x20c5bc4d1d8be2 0x7542df81dc9a57 0xcaa2dfc0b5191e))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c5508769047e 0x1e3e1c7830b15b2 0x2092454c0431151 0x1192412c39314ba) (w 0x1d9459f4c8f8dd6 0x35063038ec89a73 0x1b7c64b85230d29 0x95c3da8c588a47)) (q (w 0x158c501425794f2 0x350e3208eb0992f 0xa322c7cd370b1d 0x1edc190883f1e56) (w 0x34da190c6df0eca 0x3ad23dbc30b1e56 0xcfc1c0483f877a 0x12cc454842e8703))) (q (q (w 0x2e6231845f0172 0x17e453c832104ad 0x2b762cc8adc9153 0x3bea441c38f1105) (w 0x1bac2fc859514fe 0x2cc46644a7f9e9a 0x2ab42848f15155e 0x20fa664c5950bf2)) (q (w 0x2abc4dd47138e26 0x88c2528f1714ee 0x19242ca8fc50cfe 0xe2655c8388907f) (w 0x258a4ddcf7b1381 0xe262fc8a7f0712 0x2c8412287690655 0x1c4c69b49c1871e)))) (q (q (q (w 0x19fa53fc5f9155a 0x38c0964d5789a2 0x281c35f8a049abb 0x19244274a079462) (w 0x28c617d8d36909f 0x325a40ec22f1039 0x7ec4bf4c978abe 0x12fc2ec86789adb)) (q (w 0x5cc2858e1e9ae7 0x5ce2cc8a0f0a56 0x82c6baca0f152e 0x4743038d749b17) (w 0x36461c78d449aeb 0x26ba6d1c9af0f32 0x40444b14daf9a8a 0x368c59f87691b5e))) (q (q (w 0x36be3cc89af068e 0x1e1433986a3159d 0x36bc60946a38abe 0x24fa6d7c799135e) (w 0x1a326dac95b03fa 0x36444ec468d919e 0x2792467c9af0f32 0x132c6be4d919b5e)) (q (w 0xb741888c270516 0x1b3c1ee83db0456 0x1b4c2af834712c6 0x1f5c2e18ae30dda) (w 0x26bc6c886c90f66 0x1e646098daf119e 0x1b3c1ee4311935e 0x35f618881e1119e))))) (q (q (q (q (w 0x40d43b18eab152d 0x2664091902b0502 0x260461e81e912c6 0xc440f08d7d138a) (w 0x1bb4375860715da 0x36bc3d98ae30fae 0x3512140c9eb119e 0x7a483b43118f32)) (q (w 0x21ee27d887a919f 0x127e4768751093d 0x23b64d78da31671 0x2b4e808859915a5) (w 0x30f61f885990a51 0x1b4c26582eb1bdd 0xc642e187d503c6 0x48c80883290ed2))) (q (q (w 0x279436486210622 0x36bc4d7834712c6 0x34520f1c8ed0502 0x258c0f08d45160e) (w 0x78c57689af068e 0x26c20f1c799011a 0x290c3cc81e31826 0x248c09d813c83c7)) (q (w 0x4f614885e88277 0x1664295887b02e5 0xa06033817082e7 0xa4626185d90ce1) (w 0x26544be8d8b138d 0xca637887388623 0x24f20b9c11d02e5 0x1c1c2c745e987e2)))) (q (q (q (w 0x19cc25a85c30e7a 0x7a44d5487b8cee 0x8ac43748ed9326 0xf6249ec9eb128e) (w 0x351c1ef49b19a6e 0x1f411580d507c2 0x18ec4cb4a438612 0x3f82467c3c9119e)) (q (w 0x78431d88cf1e26 0x1f42df89b0919f 0x48454b45bf8612 0x20c7c4899702f2) (w 0x25fc4ed8ae703d2 0x5cc4bc49b183c2 0x35d44ed41739336 0x73c7684d4592fe))) (q (q (w 0x263479c89d0839f 0xc2c5bd88ce9aeb 0x9840748152919f 0x278c03e865f02e2) (w 0x7840de81f3128e 0x2b341f88f489afb 0x362e36f8f0513da 0x36461f885991e91)) (q (w 0x20c5078a951545 0x2a564c185991e86 0x6dc3d7809d02c5 0x4741ca83990376) (w 0x364204ec173152a 0x181c3388983096a 0x135423241738b86 0x16646c884df19f6)))))) (q (q (q (q (q (w 0x13564c1894107e2 0x2a5604681971361 0x135408e85e913b5 0x2a540b9809d03e6) (w 0x265204ec1e113b2 0x248a0b9cfa50c76 0x360998a97001a 0x2a8452f828f0fc1)) (q (w 0x227c00685bf074a 0x251c4cb893d092e 0x299c29987bf1906 0x73c4a2400d951a) (w 0x73e3038db3132a 0x5ce35b81731389 0x1cdc2528c9504ad 0x276436f830b1e0a))) (q (q (w 0x1ddc4e1428f83c6 0x1e147d289e51c92 0x135614789d903c6 0x78c26a86b711fd) (w 0x25f4303867489ab 0x2bd43468eaf138a 0x2340b985bf83d2 0x7d446789d882e7)) (q (w 0x17a64f281e309aa 0x343c0db86f11af9 0x276473e839513d6 0x4746af8401080e) (w 0x17a4262897f0c0e 0x245448e8a8d1216 0x7a42df87770f36 0x1e14046853303ea)))) (q (q (q (w 0x13540f081e30abe 0x17a646789e48b7f 0x7f414885c90019 0x131433881e10cce) (w 0xe641438e28801b 0xe540db899702c6 0x170c006897f023a 0x27642f484c50ce2)) (q (w 0x1e6c48a891f11be 0x78c2af87850eee 0x5cc2df84d503c2 0x25fa006c4d503c6) (w 0x81c19c8af5039e 0x13542df800d03fe 0x27b2006c1e3011a 0x276a0b1c9c71f4a))) (q (q (w 0x13344e141739b22 0x78c0b18083039f 0x12d40b94291801a 0x1e6c48f88df0cee) (w 0x157c3c282910eee 0x23fa0b9c00d03c6 0x5cc4ed8083099a 0x26c20b9c00d03c6)) (q (w 0xa460f08f89023a 0x7d40ff8d451335 0x237c04e439983c2 0x1e6c48a891f14ce) (w 0xa441cc81630eee 0x1e14046800d02e6 0xfaa006c1e30abe 0x276221843d0022))))) (q (q (q (q (w 0x58e0068623132d 0x58c19c863b13b1 0xc5c005416383c6 0x2c1c122868482e7) (w 0x78c04681631386 0x18844f5800d0c2e 0x2041be400d801a 0xa46006896282c7)) (q (w 0xa4218bc3f108a9 0x27921ccc9c3067e 0xdf21f5c9d90c66 0x1a8c20389db00e2) (w 0x4ac08b85c30016 0xe640f185b51572 0x16fe1a289d889ab 0x2e226ac29109aa))) (q (q (w 0xb5c3728465069a 0x3f543ed87b510ce 0x2b641858b210b1e 0xc8459f40b9871e) (w 0x2e42f8860308ca 0x8d41d28933096a 0x36cc56c84f91896 0x27941c7878f15fa)) (q (w 0x199c29989eb13b2 0xe64148800d03c6 0x58c4a3400d8d3e 0x276c4ec855f17f6) (w 0x1d043cd40b9a026 0x236c5468b491586 0x1e144f580b911ae 0x341cc81e30abe)))) (q (q (q (w 0x36148834509aa 0x27641d988831ad1 0x188c1a2861713d6 0x78c1cc800d0c42) (w 0x24a40f1400d8522 0x16fc00689e30732 0x10d4777400d8522 0x30c43d783090016)) (q (w 0x41dc4cb89470c0e 0x7840f189d912fe 0x80c0f781fb040a 0x1aca006c291001a) (w 0x20c5bc845705a6 0x276c5738b5707e2 0x2e618586c10d3e 0x2e20b1c6e716f1))) (q (q (w 0x2e600681e3011a 0x1edc13284dd1a39 0x26e436f83f11e0a 0x1aec3df80b912ce) (w 0x2e60f1800d0d82 0x134c26e8cfb08c9 0x2b344f68d8b07e2 0x23452580b912ca)) (q (w 0x2e600686c103c6 0x324a132c37512dd 0x2cfc5848fcf0642 0x27940f189e31222) (w 0x26dc22b42918172 0x16640418f4307e2 0x278c4ed83219986 0x340f182910d8e))))))) (q (q (q (q (q (q (w 0x2e64ec80b904ca 0x95a132c33f10c1 0x3c143db84dd1a3a 0x1efc54d89c71046) (w 0x78c19f86c10d76 0xdd40068265001a 0xdd44f180b902aa 0x2e41c080b902aa)) (q (w 0x279436389da8173 0x2e647f80b884af 0x99638f83eb03c5 0x26b44b2838f1a2d) (w 0x41ea148c6b7048a 0x1adc122896707e2 0xd3600686c103c6 0x1b044ec8ce713b5))) (q (q (w 0x2e41a68345001a 0x2e414881e28703 0x299c5468b6e8523 0x21ec1ccc3a511ae) (w 0xc2c56c86211896 0x27ac4f1838f0f1e 0x157c132829113b2 0x9961c080b903c6)) (q (w 0x21f4148c6b712dd 0xd141c080b903c6 0x345c32d426584ca 0x27dc1c0c245071e) (w 0xfae34f86bb1376 0xfac4fa83811375 0xfae49489f68703 0xfac363892913d9)))) (q (q (q (w 0x78c1c0824518fa 0x25c21c0c0b9001a 0x13321f5c96f0d76 0x25c4142cf3f050a) (w 0x1b1c1428966886b 0xfc44ed4285886a 0x29344f28c7f0d8e 0x340f180b904ca)) (q (w 0x99647f828e8173 0x78c132834d0521 0xa3e05c828f040a 0x78c147887d04c9) (w 0x11946638adc84cb 0x364467d84570942 0xa3e1f885990106 0xa464c186c71319))) (q (q (w 0xfaa1a6c2650701 0xc421c0c9bb051e 0x47419c8d750d8e 0xc8414282910c0e) (w 0xe040fa81ff1986 0x99405c834d040a 0xa12148c1e3001a 0xdd41228cc318fa)) (q (w 0xd3410283810522 0x340f180b904ca 0x28d43608a0c801b 0x27dc35d89f48173) (w 0x99600689e083c7 0x26cc1f184fb1e95 0x1a0c25a8617087a 0x17e411785950d12))))) (q (q (q (q (w 0x33242324285880e 0x2ab447286eb107e 0x2832148c5f91e9a 0x39b41324311963e) (w 0xd362848c288643 0x10d622d804308a1 0x25da266c29112c9 0x18d445344d59616)) (q (w 0x101c7e8901489f3 0xe2653f83888b93 0xa144ec44cd899a 0x247c5fa89db14ce) (w 0x340c3c2879b122a 0x1ddc4b18321051e 0x1b6458f428584ca 0x2ac42382e710ae))) (q (q (w 0x328c356803b04b2 0x23ac3c28407092e 0xe9c54686f31596 0xce4142403b8752) (w 0x280c147896c84b3 0xa161c086c11152 0x419a173c44104a9 0x3404684cd09aa)) (q (w 0x274423589f68703 0xea65828254874f 0x11064e3846b13d9 0x158c24f816919c9) (w 0xe043ee83a70882 0x34142825904d2 0x9942ca88a90bf2 0x275a0b4c321051e)))) (q (q (q (w 0xe062ca84d51f36 0x2c0c1228f99155d 0x242401d4441938e 0x23ac12a87430f36) (w 0xee37985630f0a 0x3c7483183cd0d01 0x185c379803b120a 0xee2b1849f0c6a)) (q (w 0x1bcc4758a8d05cd 0x1d0c1d48d5a85cf 0xb9c48a879b0e82 0x158c4f286f30076) (w 0xf2414883810882 0x2342ca828f02d2 0xa1412c82690f0a 0x99445485f9001a))) (q (q (w 0x2704409403b8642 0x9942fc803b12c2 0xc84006828504b2 0x27644e089c28077) (w 0xec19f82650bf2 0x278c01d83450642 0xdd414886648077 0x19941c4803b001a)) (q (w 0x36132803b001a 0x2c62c82610849 0x389c3b0850b0a12 0x48c661868f1a66) (w 0x27044ec41698b2a 0x994190800d0bf2 0x9640b48dc684b3 0xec190800d04ca)))))) (q (q (q (q (q (w 0x28ac2ae8a08801b 0x299c47585c88077 0x7fc103894082d3 0x15742b0896684b3) (w 0xa162de860a84cb 0xa4632285850a8d 0x151a173c0792081 0x34ea190c5070afa)) (q (w 0x316429443818e0a 0xea66f9800a8713 0x176c1e6c37917d9 0x1b2c0bf442583f6) (w 0x11ae23886da8883 0x1336358880b0d5d 0x33a226ac37f1bc5 0x1d7c5d845c9859e))) (q (q (w 0xd440d3818e8bd3 0x1f5c319c1cb01d2 0x2b94462800a8c77 0x118c7e784f28ccb) (w 0x19d62f68e8b08c2 0x1f5c7fc8665073d 0x62c0c68f3b0ebe 0x8443da8f110c76)) (q (w 0x19962f68683043a 0x19d650b85090ce9 0x1994340ca7909e5 0x118c33a808d1446) (w 0x86c33f87b508c2 0x1a02332c5ed0d06 0x1ed42f6846108c6 0x86c33f86651802)))) (q (q (q (w 0x27ba332c5ed0d06 0x2340068969068a 0x1a161a2896a8ceb 0x111c79d8c511cc9) (w 0x27c2223cae50a92 0x19d4223868d8d0a 0x62c33f82170cca 0x8440c6839f0396)) (q (w 0x1f4c1588683043a 0x1a043da85ed0fae 0x1a0c10d846108c6 0x6363da85ed0cfe) (w 0x19d40c68f110d19 0x1a0c10e82170cca 0x3c44342418d8bda 0x2343da87d7034e))) (q (q (w 0xf2433f84e90466 0x72e0c685ed0d06 0x1f5c1a881a502ed 0x3c4431d85490892) (w 0x1a0c33f818d0f6a 0xce44e542118bda 0x39b210dc08d070e 0x3fe410d839f0bce)) (q (w 0x72c11182110fae 0x17b434187b50792 0x199c1088b428397 0x272a108c5ed0d06) (w 0x27c44b58b21067e 0x86e04685ed0f6a 0x2c841cfc9d51385 0x19fc27486830466))))) (q (q (q (q (w 0x69e0d387d68467 0x84410d8f110466 0x63434187b50396 0x10b20e5c5ed011a) (w 0x18cc0c785490012 0x1a020c7c7d706a2 0x1ed42308463045a 0x72c2f686830cfe)) (q (w 0x1a0c0d38f108423 0x259a0d3c5ed0f6a 0x29ea10dc5730ade 0x234346422d8bda) (w 0x1e5c31d8f3a8467 0x8cc788818f831e 0x8b42798231044e 0x118423181cb0422))) (q (q (w 0x17b4341867f0f6a 0x118c0c741cb831a 0x6342f686830f6a 0x2344ef81a71e22) (w 0x63c60089e6831f 0xcfc4b4418f8396 0x17041a881a4834f 0x17b43da85091a66)) (q (w 0x1a0c3da87d713ba 0x6360c7818d0bda 0x355a0c7c4150a8d 0x1e0471541a58c86) (w 0x8463c08a248397 0x63e3218585031d 0x386a113c3af0805 0x151a116c5850c86)))) (q (q (q (w 0x8ce34c8e650ed6 0x1192223c795174d 0x190c26c44618942 0x138c7c180a689b3) (w 0x34dc5218b831ac2 0xf7c5bd817b0726 0x8bc184807d07c2 0xf7c16b8b5689c7)) (q (w 0x13a61178e6d05e6 0x13a4279884d1075 0x13a6736858909c6 0xb5c2e487650d61) (w 0x1f4c11782f307be 0x30fc2878a9d1c5e 0x231c23d8131028a 0xd2c27485fd1076))) (q (q (w 0x39b41798b7b0b12 0x398c5b844e9845e 0x8bc2c484e902ea 0x13a47c18fca89d3) (w 0x162411782f30b92 0x18fc0c644e99cda 0x162469b8d288b83 0x17042748465045e)) (q (w 0x1b4c3ea44e98b12 0x251c4f2856f126a 0x27743bb8fe513b6 0x1dd449a45e793ce) (w 0xe9c4a289c90ade 0xf242f389d3138e 0x17e4271834b0f42 0xb7425284471f8a)))))))) (q (q (q (q (q (q (q (w 0x1b4c6708e6d07c2 0x190c11786870faa 0x279a1d3c58909d2 0x2be41ab83a71fca) (w 0x1e8469b83e107ba 0x1a1c25284471cda 0x16242748643045e 0xbcc2e48274874f)) (q (w 0xe9c03b8fcb004a 0x15240a581450016 0x13a432186870942 0xe9e2c4822f1cda) (w 0x16242e08cdd08c9 0x8b611783a7045a 0x1f32148c7950521 0x1fa21d3c7c90e82))) (q (q (w 0xd32271c6250df2 0x1af4665434d8be6 0x1c3c2108f6489d3 0x18ce2bc8d348bcf) (w 0x18ee3ca86451ad1 0x420a1c9c3931541 0x3b4a332d073009e 0x93c7ef46758ede)) (q (w 0x1a160948e8c8d03 0x1a363b1876f0a8d 0x1a8e4ef808d13b9 0x1ace42d88f70db9) (w 0x5a35bc621093d 0x1eac422401786da 0x176c6cf8e568db3 0x1b663d686d88db7)))) (q (q (q (w 0x14da35bc55d0d6d 0x1b765338ca31aee 0x1b9e1148cc507b9 0x1bae281862b1365) (w 0x1c16046800d1421 0x2b542c68ee10751 0x317a3a1c41b0f2e 0x1e3e20384c50aba)) (q (w 0x1523dbc5890d0d 0x2acc31c405588de 0x1f2632284468c73 0x411a3e6c7b3167d) (w 0x7f470c47db81f6 0x202e250842c8fc3 0x19c241dcb7d0a39 0x2aac57846278c4e))) (q (q (w 0x1ede32287b6907f 0x21361f286d514b5 0x3832430c1510aa1 0x19cc6ff88db0e82) (w 0x17ec29847418f02 0x202c10e890c90cf 0x152e2a5854702a2 0xffc241847701ad)) (q (w 0x20ee3ba883a88ef 0x152a342c5fb0d09 0x1f1a2a5c6450f2a 0x1774426487b8b96) (w 0x21f659a83dc909b 0xf72441c5d30ce1 0x22a63fa83df18d2 0x14a2463c5a316b5))))) (q (q (q (q (w 0x94c44b48cf8b2e 0x131430c8670912f 0x219e2ca886691ef 0x3b6247fc6431db1) (w 0x1d4429d49098c7e 0x1de451e453b8e8e 0x1b2c51b490d811a 0x14645e284e88d97)) (q (w 0xe82488c4fd0aae 0x248e1a78287077a 0x1f12494cb891761 0x24ce42d884506f6) (w 0xd5249ac1210a59 0x1a0c7e286890c82 0x1d6441643558b3a 0x1de440183250ea6))) (q (q (w 0x15c3c581688ea7 0x175c33c416980ba 0x10841c04803897e 0x20b61f88ebc8703) (w 0x24f606b84a70199 0x1e3a416c82d1701 0x1942e649458c46 0x37a441a406597f2)) (q (w 0x12bc2a445cd8efe 0x17cc23249618956 0x17dc5b4497d8c0a 0x26b62858df4932b) (w 0x26c61bd86d7074d 0x26de3b985db1fb9 0x26da2d4c20b0b51 0x18fc79d49b783fa)))) (q (q (q (w 0xfce1f989349373 0x14aa49ac11d1325 0x47443349c18be6 0x27162cd817490cf) (w 0x238422d84db1765 0xe3c78f44db87ea 0x94073800a91c3 0x5e40368e6c81cf)) (q (w 0x14ac00f8c4e9393 0x17ec4338e6302f6 0x121c34e45fb8446 0x2ea235cc0a70d72) (w 0x5142a646e98dd2 0x117c231861090cf 0x27463108dd69397 0x13d24e9c56d1b31))) (q (q (w 0x38c7cf49d78946 0x176c57a852a944b 0x3b5a521c5130b86 0xb640614a4b87ee) (w 0x297e1a783c685b3 0xa3253dccbb0fe1 0x7343434a7f85ae 0x53c0a6800a839b)) (q (w 0x140964a959bfa 0x18fc26b8e349537 0x29fa341c6830d12 0xd3c39f873d0562) (w 0x33844ca8b4e8563 0x3132341c57d0d06 0x19c2344c5d30ef2 0x26563bc85d3177a)))))) (q (q (q (q (q (w 0x29fe1108cf9176d 0x83c66f82fb1989 0x34dc5774a9d97f2 0x15d44db4aab85f6) (w 0x2abe6788a56936f 0x39ca1c0c7970701 0x3c842164ab38dc2 0x12c416c4acb9c16)) (q (w 0x141c2c1854685b3 0x41cc332842a959b 0x199653b8a648857 0x20ea53bc4a50942) (w 0x132c5c2483b970e 0x1d5e3ca875695b3 0x1d0631481e90e81 0xa5256ec1491545))) (q (q (w 0x7bc33b42958f2a 0xb4c35a4ae58c52 0x1c6c3cb841b0d1e 0x19145b147158e2a) (w 0x1c24329844695cf 0x1f8c24a843c888f 0x104a3f1c625096e 0x104e21e84450066)) (q (w 0x2bbe31284b70ce1 0x2a343e181c315e1 0x245c48a834914d6 0x1ea43cd8d0919ea) (w 0x1f8c6b141c38f02 0x1c6e38d865e8fc7 0x3aea57ac7950fd5 0x106418b4afd884e)))) (q (q (q (w 0x13f4234431780e2 0x48469e44698ba6 0x2c0e30e8b0e8243 0x2c16115830f01ad) (w 0x2c2e3c086291fc5 0xec20c4c1891af1 0xb0c8388b0f06e2 0x21dc3d487e71c02)) (q (w 0x2454d437190c6 0x218e3b9900e8763 0x1fcc7bf82d7174d 0x12dc70448778f66) (w 0x176c3bd83cc9537 0x150c3fc43cd8f52 0x120c1ff453f8a7e 0x46c4b340238046))) (q (q (w 0xb222a1c9c71306 0x25a2164c34f0546 0x143c0a845718ae2 0x1e54322854702fa) (w 0x35ac1db9056938f 0x2cb410843b7841a 0x2c7e0ff8f908423 0x303a316c07d0c59)) (q (w 0x299c29b85350eaa 0x14445c9475591d6 0x3144629800a8a23 0x2d0e2868bd8966b) (w 0x2d3e12783fb0d35 0x25aa5b1c0230d35 0x28225b4c969011a 0x1b2e4af89bd0d96))))) (q (q (q (q (w 0x14b429485f30761 0x172c44e495f8a12 0x1664173489d89fe 0x26f626e845a85cf) (w 0x136209fc349027d 0x3ebc42e44d98462 0x308a5b7c6df1ce6 0x3abc46586b104be)) (q (w 0x1a3c122871d0eb6 0x51e0a382809707 0x19cc33b85c71ff9 0x10b42a642819ff6) (w 0x20542368fa6970b 0x2fd448b8a6b00aa 0x1dcc3c0879b123e 0x39d41618e00970f))) (q (q (w 0x24363ba890c9713 0xea108c7990421 0x19040c6403b992e 0x62618e8188831b) (w 0x2922144c28910fd 0x4ac340487f843e 0x1ede11787b68d03 0x40b20d2c5850349)) (q (w 0x14344844a498ef6 0x219e28788669213 0x400253bc65314ed 0x180465f4b938ef2) (w 0xac616482b08c03 0x1992108c5cd0421 0x155434445cd8ca6 0x44e08989728ccb)))) (q (q (q (w 0x1092051c2870145 0x1ec26d44258ef6 0x5a6031816889b7 0x1162217c54b085d) (w 0x270a2a5c0830b3e 0x104447d4689848a 0x10462cf8e6d042e 0x1c7438388291195)) (q (w 0x278c4f2868f1706 0x276c34486c10d8e 0xf2419c85131386 0x3494393800a9053) (w 0x99c2ef8a4c8e4f 0x9e413e82c70e4e 0x39b40418f3f048a 0x25fc4cb88b713d6))) (q (q (w 0x27a44e180590822 0x23473688290672 0x259a02ccdc70002 0x25bc1f586c119fa) (w 0xe2c6108c1505a6 0x12721f5cfb715f2 0x9dc13e83eb0082 0x25947db824515f2)) (q (w 0xfae02c8e6d0002 0x29343608cfd13b5 0x308460a82d313c6 0x9f4020849d0716) (w 0x9147db8af904ee 0xfac00085bf1cda 0x1644ec439f873e 0x90414d820880b3))))))) (q (q (q (w 0x276c36089e28413 0x82414680a30537 0xac41a784d709c2 0x8bc18583df07c2) (w 0x1c6a051c2571cda 0x152c526828b09a2 0x2b84667804d0336 0xdf461f81310016)) (q (w 0x167c6428f5309b6 0x8bc051881d0106 0x14cc736839f00b2 0x166000808d0a26) (w 0x2aca051c08306f9 0x1ee46a1419b87de 0xa2e3508e008413 0x1d945f982c70d61))) (q (q (w 0x914352437d8f26 0x20521cfc68f18fe 0x1dcc42289330bca 0x214c466845d0f52) (w 0x284c36189b487d7 0x55c5cc85388823 0x1bcc5618dff1272 0x55e2b086210f12)) (q (w 0x27c224ec4bf2065 0x13464fc89ef00b2 0xb0c39084911205 0x3424578867119a2) (w 0x14e61fa869889b7 0x152e3cb868f15a1 0x177e36f8d55167d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,220453289377796),(6,139102516093015),(11,4686035998006323879967),(12,7464404635824395861757095815282751),(17,116561655931021),(26,16711852185),(27,1139548158973821085),(28,1085498366040055973),(29,1117015866312695895),(40,596759340149382546285063635079),(42,99135754550050072937701446),(44,123703179010133),(50,106114214781085),(53,8892303531561723240583),(69,761165517469425716),(70,16979255381),(71,544992185599828041),(72,15089778950056423038980),(76,72845344589573134576918664),(78,6653432566578523140756518742859846),(81,905329640121639065),(85,2140029502325107515398),(86,1013416030842953887),(89,1843241),(92,9371981927318366920809),(93,609136323133382041685091147919),(96,549707643026093256057979797638),(98,16711360608),(99,27203967239142594794635270),(105,62870636662092569238446220),(108,123709890871453),(110,16711852118),(111,1148524019194241177),(115,98417364869254),(117,85770296336469),(118,2292184663456931943283924251574304),(121,2515249074903823188992562502352900),(122,1842018978516606982),(123,1121517267991568585),(127,8486511172590022500448),(129,1148557009912447198),(133,76775681952659249403863214),(137,972861090852438040),(144,7969952822022145908869),(154,140204712763580),(156,1139531664957341856),(157,8052963399303364421297108674666500),(158,37480131907821365579317276),(159,32945590051500394952376348),(160,8486258962214796730392),(163,5903674260050381250695),(171,21103969166862767283573406774688161813),(172,17281931571694787265271481241279078423),(177,8892393599154680832136),(178,16710893640),(180,1022569908321504767206523871241),(182,1013416031782568089),(185,53199193184667989278081156),(190,9408852906269715513494),(191,111225344864159682557190192),(194,716158662683582613),(196,968376734893375635),(198,1148557008301678808),(199,9076811512392852299977),(201,67103020661321796974485639),(202,981886983952621719),(205,132506654974153),(208,127008023036070),(210,1013430876867518665),(211,954846692007116853),(212,435803256654214220941869826184),(214,9371648620262064889941),(225,172884214037729674316414464327813597397020),(226,35062427847049946270531604),(229,13872523567109692366921),(230,68010268680583499658551447),(231,139099563425844),(241,8855473088856117289024),(245,954848893111279751),(252,8264843959344669401113),(260,1148550411634614491),(264,76774759484807189300715639),(269,900803496478711893),(275,115457101795695841719476255),(278,1139534415212847257),(281,8191327264457342091428),(286,869294245563105428),(294,129755526832261),(298,108202919607636519910301769),(299,131954818097257),(300,702640713217089569),(301,92919001399433),(306,900803494868099159),(309,1139521219596877936),(319,136903761068104),(320,58488567355925535491650972809385312288),(321,1432213955031851038),(322,9298167940976408625307),(324,7121222419309793493125),(325,520008283728189317666372485627078737846354),(327,1139527817203359897),(328,9408852905719624179910),(330,9408979025751449460929),(333,126457259958377),(334,2292184664666116030829683314130976),(336,136905774579814),(340,103916332499109),(343,549711874229559411913618800788),(344,132505111355581),(345,130302598054029),(349,14093884496544902029359),(352,69791933985249925317984317072556285966),(354,111225640025578960065265737),(356,12819341489),(362,999917878961823879),(364,131402243891334),(369,2576175540340142186356811485421599),(370,815247201072816281),(371,959377231817392261),(376,136903762026520),(382,72845455265533977341075592),(392,7464555668134527290955672108728368),(395,7859249837935705792647),(400,9076811516241478590662),(404,1085497266528452719),(421,1139516820744904864),(422,1148538315798208669),(426,9408960997608910299296),(428,1108009767241474203),(429,314474552673922235021151223861),(432,9408965514402811355295),(433,1819487788119474205),(436,16711360584),(439,9076883578784056729766),(440,63473212974270073294717581424647970846),(442,15503622296),(446,9408970011955728621740),(448,132506655056079),(449,139103389196489),(452,8117549295912521187534),(457,1139516821416157343),(460,106694750809236017345388566),(462,2271904729128305565936462770585606),(463,8523350635138126258308),(467,1711436585126035516),(468,7969930299079226704006),(472,810733705035423879),(473,106115690905630),(474,1148557006153687193),(475,58337201659966613343051918),(480,140200551743647),(482,77078356160941473930887326),(485,38388006895679902000398401),(486,314474552489441284032781615133),(488,9408654724793481027741),(500,40047658884367738124248332023035863209),(501,4237314471934856119136044651306018708541358126),(505,7969952822025367265413),(513,115457101795695841719599151),(516,106389051208817216156344337),(520,8486457129394494054484),(521,54504960150234700260387877024921362500),(530,309521885637935051961304064025),(532,1008889887535661109),(533,9408924972110023606472),(535,347126234128313063458570337420229009883270),(538,972891882211803271),(539,1148524019999645856),(544,111225344864155832655675433),(547,1148557009375387855),(549,76473450461716898882527400),(558,224306412503116),(560,119860794851527),(564,37783285731455555479003161),(565,1639371844329447468),(570,9408979020802975932597),(571,524947030216791854562606645380),(582,1139510222534189209),(587,124826276857160326758129737),(590,106389051190801168647921696),(591,38387564200847579227545673),(596,9076770979996205965462),(606,16710795288),(614,9076870067985174610088),(615,33853465129440271045066768),(616,9150598488138068787264),(618,1085473625753428145),(620,8302007728900203356305),(621,2341916595716227707822813106356631589625984298311194460204),(625,14093884491595690663998),(626,85767611654165),(628,812122821726039217393512292420),(635,1080987069898621072),(636,314473344264638476052802560022),(648,9076816018189959184531),(653,12544200349672429617172),(656,35062427820024499074736153),(657,9335174030110567899349),(667,12617996333166656798742),(668,124258304163973),(669,12618126937555850543126),(670,108313439240333),(671,77078245444445487419154622),(673,7379368705414207340568),(676,999917878962077846),(677,127008023060646),(679,1013428127551529110),(696,9150539907249797234761),(704,1013416030843027613),(711,1139543211641413806),(712,1085491219550249096),(724,8191345248066774179987),(725,136346421878869),(729,102762974739760578751537172),(730,9408978994412616229012),(731,15495837029652341907482),(735,12885893145),(736,1139534415481471191),(740,106114617499808),(742,9408911453064871403718),(751,1139543210030760100),(755,1148544913740849359),(756,1135042911891194052),(762,1139531116677685405),(765,8302007727797335957652),(768,139103321989277),(772,139103053660317),(775,1135030266232471708),(778,2454463750953809599533818548191264),(787,106389051208817216626221087),(790,1085460430070161553),(793,1117009262330716185),(796,29017724957496355706208286),(797,1148557008301646014),(798,38084668604606074516504606),(805,812122821504678280811744927761),(813,124259109773476),(815,130857387475110),(817,14093884498193632993367),(818,37782510954693660795731988),(826,972894631259168916),(829,105015844151461),(830,5111724360241326109880550195560604),(832,14295670917),(833,1085491219684565152),(834,1013428127954018461),(836,11342749748),(837,7121298999746992775313),(838,999917878962077875),(849,16980295892),(852,11274723353),(857,4575283464424686731308),(859,4685981958111478079561),(860,774709306331340932),(869,1117024662406365289),(871,140204712665279),(872,76473450484245341910048944),(876,4612240023311276949550),(877,63140865388220205712173265938026971165),(878,68626567915889585532600269657413828630),(883,1013416031782551709),(884,1085480223628460205),(885,103367843513966311968006217),(895,136352327180313),(896,1052283189384296471174108749841),(898,1139533859148005463),(905,1148541613930717359),(906,9372026984761090752713),(910,1017930077441392789),(913,63474551769297054193658676232479154225),(925,8892402629995650343087),(928,2576165634402566604937207688192029),(929,69823399128566814393819289),(932,36573843412016810471006228),(934,1720444882952634419),(937,309512818362206001125912772628),(938,68627358603005040672876071147077681192),(939,1148557007630491841),(941,1112505669616312484),(967,279805582297442755326731616278),(976,16711868569),(983,66498779238544706425299091),(987,9408852905719489896601),(996,1148557009174143191),(997,1121512868871053481),(998,140204713058492),(1005,1787975784867209222),(1007,8377635460247557398709697350615090),(1008,106389051217824415410790417),(1009,2341898636784074730485737110994914867697741227612937699332),(1012,1720444884026638398),(1013,9408947495606255362220),(1014,15348127970173423124560),(1018,140203706269886),(1019,7896021713497137275014),(1021,9408965512752537133215),(1022,213856219611140),(1023,216055242866692),(1024,218254266122244),(1025,106390084249003342296588320),(1026,213858904293420),(1027,222652312633348),(1028,224851335888900),(1029,1035942826683719814),(1030,126035128795223068785541180),(1031,2393564521407059343750802237300767),(1032,314471832406338143370275766292),(1033,105563317805080),(1034,14020097521899533074524),(1035,131406270963909),(1036,124255820685381),(1037,76473265962750964663812252),(1039,3547409),(1040,15717068780756244143063044),(1041,1139543210366345404),(1042,9408979023553701093565),(1043,1085497266528706735),(1045,9408947495606255190175),(1046,65289853477487868126593156),(1047,139100369068205),(1048,107764287611028),(1049,76171182090801048517583012),(1050,139653412757623),(1051,3350811),(1052,3547421),(1053,309521583664725558138837106708),(1054,3547423),(1055,2576175541247943486331990578020440),(1056,135802303709236),(1057,3252517),(1058,37783101318059662709833774),(1060,3252519),(1061,7969957318475283374213),(1062,7708157486397560836224291328073801),(1063,1148557008704381135),(1064,132504910110884),(1066,217707194990636),(1067,216060075294796),(1068,222105241501740),(1069,224854020571180),(1070,139104396042404),(1072,4990022472863264961729953019347078),(1073,14020097521899533074492),(1074,67103352950413652806238343),(1075,9076770979995400216723),(1076,8191322753158112985223),(1077,3547445),(1078,8265145769249046364316),(1079,1148557006153785504),(1080,954873084783272105),(1081,139101174472756),(1083,1148557009710989532),(1084,123709085523984),(1085,114852565098911131306205244),(1086,869298094659117216),(1087,8117414155484079988869),(1088,9187559496739021783136),(1089,106390084249006641569767504),(1090,3252549),(1091,106389936675054051691593757),(1092,3252551),(1093,77078356030321141080203417),(1094,57429843203459589640183950),(1095,2039910),(1098,139103322218702),(1099,7261516148468168042114743429423177),(1100,7969952822025031950489),(1101,1148557009375518913),(1102,15385147559110341468186),(1103,217709342736460),(1104,69521204585161854402232454),(1105,9076838540038265684103),(1106,109411541598340),(1107,36574286151890077655572502),(1108,9408970003157085569184),(1109,111225861386504544165945392),(1110,77077839584549018143350918),(1112,42374213577184149730500987348122329238),(1113,9076816018191838306482),(1115,38388006850642804872568861),(1117,812122821762932697843678519313),(1119,314474552157359355011298205716),(1121,3514711),(1122,124258304303237),(1123,140204444295321),(1124,1085491218744549509),(1127,9187469457737461080260),(1129,103366958002694580072947734),(1130,132507124900045),(1135,3514721),(1136,8855504620655411175605),(1138,140204712886445),(1139,99517144924307),(1140,959350843269857414),(1141,3383655),(1142,9371657643955940237345),(1143,3481959),(1144,117108257235078),(1146,136897721409647),(1147,871543943390394558302225358921),(1148,1783478785128718412),(1150,8892344072204908544136),(1151,74357239914028594649227399),(1152,126455716831366),(1153,33854018585804027250196524),(1155,2576175539736601708340871393149008),(1156,9076811514592278274183),(1157,3481969),(1158,136347294294101),(1159,34156250045217882449068076),(1160,2353039319605706712966174352154692),(1161,1148550411970207920),(1164,9408852906269715611798),(1165,9371981909726180876393),(1169,9408974489714014150812),(1170,139642339319839),(1172,1135039062661013700),(1173,12618117933655130808342),(1178,9371905340287721914396),(1182,7637744768020833730696),(1186,279805582297411222430007156758),(1199,66196658576715274691739783),(1200,1076479072627450006),(1213,2576158208878172437911143644332064),(1214,121510330744989),(1226,309521885637935051963451965500),(1231,1144031963700273247),(1238,972894630655205523),(1240,14020088508101261893661),(1241,103366958029716727928602697),(1243,309521584181288440345229762577),(1244,9076811514592278274198),(1245,1080990367828877417),(1246,8892303533760948240520),(1247,139104396001349),(1248,8080646798916378140820),(1250,9187437903399185727636),(1251,631417430082859085714297127046),(1252,8302007698660009361543),(1253,1135030266232430748),(1254,279805582297442758076450619465),(1255,1148557008704340161),(1256,2576175539736011340464121482543136),(1257,106390084249001693230137369),(1258,10201538613),(1259,8855446084306689687696),(1283,1080990367828746281),(1287,990909029500002437),(1296,8117526774614708363397),(1298,968391031363133587),(1304,1139543209829441713),(1313,534854480019500388186961190964),(1314,954873080286290009),(1315,103366958043230825345597513),(1316,1711436585125765173),(1317,1013428677710028948),(1318,131956831363177),(1319,1008923978503233625),(1320,103367843446410118131081241),(1321,99517413433477),(1322,12885336089),(1323,14093884498194169839678),(1324,103367511432038939215175702),(1325,7708157486397560813708492415868996),(1326,140200686117036),(1327,1144019321397559454),(1328,110511187443849),(1329,869294245831483545),(1330,9408812373322977894598),(1331,3383639),(1332,37782363340203724858834988),(1333,3416445),(1334,14056855885013754445856),(1335,2535603292888878138225496202870816),(1336,869283249036443676),(1337,14093884498193834369086),(1338,9408924972108412747945),(1339,1148536666665394383),(1340,139105000104156),(1341,5172633493308611860998266431996048),(1342,1040455223679312073),(1343,1148524019664003225),(1344,1085498366040318128),(1345,140204713017564),(1346,8855473099851636269140),(1347,9408839395470833500310),(1348,9408812373322977501337),(1349,99516071190662),(1350,3383679),(1351,3137917),(1352,14056991008397483294782),(1353,8523368653936024158343),(1354,8523395679932774604932),(1355,87421443301508),(1356,7969952822025367494789),(1357,106389051190797869844267039),(1358,132504104460445),(1359,8302007698110253547656),(1360,106115691282591),(1361,7969862721992052097160),(1362,977365239832674376),(1363,977347095474798616),(1364,977347096280104984),(1365,139104395731121),(1366,140204712886460),(1367,2576175540340363448195508410384416),(1368,287233222348656069942127542292),(1370,869283249036984350),(1371,65287639638491247896166430),(1372,1148557007965921461),(1373,2576175539736601658792478325252116),(1374,3137889),(1375,14130642861308324216864),(1376,963883583378350217),(1377,14093884496544566927454),(1378,1769592),(1379,3416405),(1380,725165861937610782),(1381,5172623584951930333818784113606856),(1382,9076798001594171441305),(1383,2393564522011669832017055712854048),(1385,7859218306690127929497),(1386,1040449724912705683),(1387,3449173),(1388,106389641527148872808505361),(1389,1108016365720846471),(1390,7969961819875954598024),(1391,968391028141875336),(1393,140204713017532),(1394,106390158035979637335777305),(1395,77078356133924276428005582),(1396,9408852905719019782279),(1397,99517749108884),(1398,11275280437),(1399,106390158035981836896297033),(1400,14093884498194371297374),(1401,869291495843684413),(1402,9408924967162288283820),(1403,75566055071195379099197599),(1404,106115355779241),(1405,7969952819276588228756),(1406,8523368657784918950023),(1407,999917878961578119),(1408,9408979020803177095327),(1409,240189082487614001732624154655),(1410,72845455346594921403482248),(1411,84122639433780),(1412,139104395952316),(1413,314473344264683517546634403869),(1414,14020088513049064284205),(1415,3320765255823988736044),(1416,16711876823),(1417,972887478728573000),(1418,103366241001619),(1419,117110606307475),(1420,117110136283270),(1421,968384434159108228),(1422,12986944727638752878617),(1423,309521886338924840862033125405),(1424,1139548159443738805),(1425,1148524019664019609),(1426,990910129817165977),(1427,4132561606655657492524),(1428,1017934476562047109),(1429,85772108210197),(1430,139654620700759),(1431,1139531664621707438),(1432,9335025395928627650713),(1433,972890232944377992),(1434,1017930625921990790),(1435,14094388902452416749655),(1436,12885893161),(1437,29319661241973535297241117),(1438,3514709),(1439,139105000104124),(1440,106389641527147773028409361),(1441,9335160511064878801074),(1442,1085473624411111560),(1443,1148557008704118973),(1444,3449209),(1445,56494725339962520523142921374530584580),(1446,1013428127148482695),(1447,1062973770632175749),(1448,123709890928846),(1449,74357461301979076927676551),(1450,9335052421375286984858),(1451,139104396099760),(1452,2576168112700238546999185020272672),(1453,17114800344),(1454,113643639274794003492175945),(1455,2352999702804366491168061698736148),(1456,8302007725051375820960),(1457,8707881132868349755533),(1458,77078245480486929828659406),(1459,77078097879507244292989134),(1460,1139528367697231896),(1461,14020088513050473570349),(1462,869294245496037512),(1463,9335137995815655211208),(1464,968358042658717828),(1465,118207768879236),(1466,7969862734086948462728),(1467,7822108621017824526366),(1468,1085473624411127944),(1469,1139516820409262233),(1470,37783396443447944108728380),(1471,14020097521897922011165),(1472,972894631594893460),(1474,4990042280206309504228332823298182),(1475,314474553374930035568724746310),(1476,115457101809206639326847023),(1477,15168315597),(1478,116561655111769),(1479,86321931657350),(1480,7969714102104837128325),(1481,1711436585126027349),(1482,136905708183753),(1483,711652310518341665),(1484,3449175),(1485,3137879),(1486,2576168111189302633407583976308806),(1487,3449161),(1488,2109610786955935926285395390889992),(1489,2109610786955935926285395525107720),(1490,2109610787560398836092710112460808),(1491,1148557009711120606),(1493,2140029502323630850052),(1494,15839543365),(1495,3320792278522472734724),(1496,1135039062660972740),(1498,139100905971886),(1500,14093884496543895789647),(1501,15385147574505182036028),(1503,2535603292888472287334577115463712),(1504,114852565098911131373248581),(1505,15436013655),(1507,14020088505352482988085),(1508,139103389196452),(1509,9335160511064274591891),(1510,106115020243117),(1511,14130642861308592717904),(1512,93093376058321316285399060),(1513,16710893592),(1514,106390158108042179712901137),(1515,15168208933),(1517,102762273731957281459183645),(1518,2040039),(1519,841867537073921337796724432978),(1520,14020097521899197399100),(1521,2535588435190149223542019976560672),(1522,126035128817741066922393660),(1523,309521886043754414385807376404),(1524,106389641527147772021833753),(1525,841837009926003066741935742996),(1526,2535603292888472296343975930331168),(1527,132507124760749),(1528,12654903335411828588576),(1529,140204578291884),(1530,3514697),(1531,3547417),(1532,106114684543133),(1534,126035128930331057606770765),(1535,15348632374980956061728),(1536,16711950537),(1537,559598468327831592215935361044),(1538,7708157486397560741648699153154068),(1539,4132561614353581309996),(1540,1085497264380436561),(1541,11073388584),(1542,124257967702056),(1543,7261830582517546880698291272876055),(1544,12544457057050414456900),(1545,16644571177),(1546,1040433780048076967),(1547,812122821504678280811744927752),(1548,99136086609449551411879961),(1549,103366240927878),(1550,16711753752),(1551,812122821762973238486863757380),(1552,106115557138606),(1553,103915996954781),(1554,14020088509750529646652),(1555,2292179711696774792755625400336416),(1557,2352999700990719471290939779293204),(1558,1139547609151111280),(1559,1040455223410417817),(1561,3481929),(1562,900799097895395409),(1563,139100368904339),(1564,1139548159443697837),(1565,1139547611097366728),(1566,990909030104375449),(1567,972865490711109768),(1568,106390084249006641569308697),(1569,314466089824209518745889587232),(1570,1148557009711120574),(1571,12618144956902162473030),(1572,85768417288277),(1573,86867257270295),(1577,124259109470341),(1578,16711868629),(1579,108312969494662),(1580,119861063303365),(1581,62870636653085369849487502),(1582,9408812373322977427551),(1583,240188780625143531241661005846),(1584,990910679572783237),(1585,972894631460675720),(1586,20106967047813608239363025499005911069),(1587,9408947493956987871391),(1589,720660062952030231),(1590,136905708183705),(1591,136905708085401),(1592,4868332964281059952614886513688712),(1593,8301994206003068993669),(1594,16711753881),(1595,7969709598505209872532),(1596,38388006895680449608409117),(1597,67103463518288104782012566),(1598,127007888842916),(1599,127006747828393),(1600,9408852906269178667168),(1603,702645111263600673),(1604,79172421296209),(1605,99517748904069),(1606,1008916273667170389),(1607,139104127500494),(1608,972895731307806868),(1610,139103053717710),(1612,37783433260371048564957213),(1613,132507124736176),(1614,113260906135695),(1615,103367843513964111937658905),(1616,108203214782563847118676038),(1618,869299193835159697),(1619,102763306749625409193877524),(1620,8302007723402242588808),(1621,136905708282069),(1622,841837009925958029095454613524),(1623,66497856833787026402869393),(1624,477899564961164089680644505616),(1625,2089209),(1626,2039934),(1627,16711950551),(1628,77077544414117043620905126),(1630,103064763441275221303656456),(1632,954868682239672373),(1634,106115557081245),(1638,1032312),(1639,972869339471618183),(1641,7969808689242353901701),(1642,1148550409084117152),(1643,103367843581520306378563606),(1644,108203399286036679835312198),(1645,114852565098911130903347229),(1647,1085473625686147231),(1649,7969898751339095335045),(1653,106115020087441),(1654,106115489849489),(1655,1148524019999572113),(1657,9335137987568781041812),(1658,38388007003775639376035900),(1659,124806717800596),(1661,1139531116745236676),(1662,1085498367181136048),(1663,968391031027835033),(1664,59243416400319521383055493),(1666,76473782476075430529114247),(1667,75564874335441879278280861),(1668,38388007003775639510253630),(1669,103366240837765),(1670,140203907670087),(1672,1035937873579024425),(1673,138552693170293),(1674,1139516820744831124),(1675,124807187701924),(1676,124257968619629),(1677,10201538601),(1678,1139532216055480524),(1679,1148550411634352305),(1680,103366241132692),(1681,1108012517093875847),(1683,9408965512751396298927),(1685,8892235973167320187033),(1686,38388006850642804537008153),(1687,1013416030843011231),(1688,314470925933343368481358725158),(1691,139101174472878),(1692,139104396009660),(1695,9113664467040757555333),(1696,1139548158973976733),(1699,1139516821416157327),(1700,16711950489),(1701,138548934615101),(1702,9408947495606255337644),(1703,309519165997544756919897989124),(1704,1080973869852729385),(1705,1085473625216491680),(1708,14093884498192089202719),(1710,6641530511650326749316),(1712,7047444454062500708488),(1714,812122821762973238486863740936),(1715,9076766473646993752159),(1717,106115355779217),(1718,85768416796697),(1719,1837530776884428881),(1720,1148555359906750654),(1721,106389051190796770332639261),(1725,968373436358566035),(1727,4575283472122610548780),(1728,2576175540340474259280834415018016),(1729,106390158035981287140532256),(1730,65289669010057028514799751),(1731,1148540514956067020),(1732,1148557007630377119),(1734,65289669037080275546341511),(1735,9408812373322977894601),(1736,959381083329470617),(1737,106389641527145573804253216),(1738,14093884494344268242975),(1739,869283249304879120),(1741,7969961827575153287318),(1742,14020088509750529458235),(1743,14020088509750529450013),(1744,9408965508355497582782),(1746,954875284611965077),(1747,1139542110049312935),(1748,14020088509750529368109),(1749,14020088509750529499195),(1750,108203214755541699262603271),(1752,1148550411634475184),(1753,139102516584605),(1754,5756068777312087449624),(1755,130857387614409),(1756,9408924972110828986569),(1757,990910129816895557),(1758,122609975935006),(1759,8892235975917911023752),(1760,7748752016770491319457928652120096),(1761,106114751266832),(1762,623989487689483388551901184148),(1763,10201538625),(1766,102763306875729497698246724),(1767,132505782591689),(1768,139104395690171),(1769,1837521980522930254),(1770,9335178533707510620334),(1772,2576175539736011340464119670374431),(1774,1824027674583752780),(1775,1783495277937418316),(1776,106390084249006641368006681),(1777,132504104681649),(1778,138000857333908),(1779,138544975421525),(1781,869294244891959444),(1782,981902929958609095),(1784,968391031363379333),(1785,972891882211819653),(1788,2352999702804366491168061698342932),(1790,8523395679932774531204),(1791,2576168112700718175857000131002400),(1793,1148557009375371469),(1794,7140220300586809573380627290947616),(1795,62870636590033325060661384),(1797,1148538315999994054),(1799,2535600813381616266739538607964192),(1800,1076486768202145926),(1801,106389641527148872808988745),(1802,13909281932424078098464),(1803,16711852233),(1806,1035950524204638342),(1808,7969961824275477561497),(1809,7969898762884168753285),(1810,113643491687329514750935113),(1813,13872496543862660702281),(1814,1148550412037005503),(1817,13154680941),(1818,1085491219885859022),(1819,140204444491929),(1820,1013431426824708302),(1821,2393564522011669832017055712542742),(1822,19608202266205466020106811986078670880),(1823,2535600813381616266737337235669021),(1824,2454463750953809599534918059819040),(1825,14130768977492932526140),(1826,13023946316472826789976),(1828,299617157098894243277373513760),(1830,972864940955279495),(1831,108203214796074095909396553),(1832,14093884491596093440062),(1834,2292184663456931934276724996833312),(1836,1148524020469432480),(1837,959382182840967316),(1838,20106967047813608239390048746373120029),(1839,106692315812004387575529560),(1840,1035937876733272169),(1841,972865490711117959),(1842,16577495204),(1844,132506319233197),(1846,1843368),(1847,15839584420),(1850,14093884498192559169598),(1851,9076770979996407218326),(1853,106113543676049),(1854,1148557007496159389),(1857,120960709206217),(1858,2576153250166027710283027342082068),(1859,16711868617),(1860,1148539963723473053),(1861,1013430876733325513),(1863,1085497267669508272),(1864,7121289988698373578900),(1865,1126035162276708530),(1867,106389051208817216625811481),(1868,887312492832915590),(1869,66498779337639292866560134),(1870,66498779337642041645703302),(1872,1148550411030347951),(1873,9408839372927153725590),(1874,106389641527148872540086289),(1875,8892344075504718635209),(1876,8117540287063193264261),(1878,1148544913740783817),(1879,103366241099924),(1880,1148555360108077278),(1881,1148536116774953113),(1883,7969930299079226622085),(1884,8043649714781443809426),(1886,950367285595668612),(1887,1139543211641413789),(1890,7969862721992052097172),(1891,7933005268139210096788),(1894,129756667912356),(1897,972894631594926228),(1898,9408879927867479834831),(1900,9076798002144061571207),(1901,8191327264457945768071),(1903,139104396001444),(1904,9076770979996205637767),(1908,1139528917520589001),(1909,74357129229057803783684231),(1910,1139528917520195737),(1912,8892303534860459868296),(1914,12987449133546267705432),(1915,8523368650087397916807),(1916,1130525566757953671),(1917,8302034753247350628505),(1918,972894630990479507),(1923,968373436022988947),(1924,9408852908468806017232),(1925,990910679572709523),(1926,869290946692677792),(1931,140201759989950),(1932,1148555360644874430),(1933,1071983719337238694),(1935,1135039063399170237),(1936,9076798003793396162695),(1937,314470019017617729175188652064),(1938,9187487472685860585624),(1939,1148550410023805104),(1942,534855084371945943980223701127),(1944,106389051208817217095589917),(1945,4990042282019735149658621567631494),(1946,8117436686676624883865),(1949,9076798003793396162710),(1951,99517144965267),(1952,8892344072204908527752),(1953,117111478493331),(1954,7969898751338826875015),(1955,140204713058524),(1959,959366238378950809),(1963,1017932827092877461),(1971,314474552895283167754157989920),(1973,61147063979169079650284075099575926860),(1975,2576175540340953888138649525747744),(1976,2576175540340953888138649257287712),(1977,10201079861),(1978,1842018980395655174),(1980,123709689569481),(1981,1080990362527146057),(1987,7859218286896569548936),(1989,106389051217824415410806801),(1990,131957436235919),(1993,2292169806060655839924442538180616),(1994,106390158035981836895911967),(1996,116010624778388),(1999,118211795820692),(2000,1148557009174192318),(2002,959372835650085017),(2004,846776246755074181),(2005,559598469213288835045818826837),(2006,1121513417351659673),(2010,7121289985950399848601),(2011,106115422920873),(2012,6235720156976914792583),(2014,16711950549),(2015,7932820615056929751176),(2021,7969754636150751002757),(2023,139104395944149),(2028,7969961813278951940243),(2029,8301994206003069091976),(2032,711654512695975969),(2034,17046642807),(2035,2535600813381616266737337705431069),(2036,16644751479),(2037,9297861653862831333392),(2038,77078245480481981489201327),(2039,1080973868241920017),(2040,7464233777429770646554098381996108),(2042,2576168111189302646921681460396064),(2043,38386900045993434027507756),(2050,8191327264457341788313),(2051,135802303979684),(2052,1035941177416278183),(2054,106390084249006641502658592),(2060,2576168111189302646918382388240409),(2061,106390158035981836896362576),(2062,7969952812676565639318),(2063,111225344855152481960271920),(2064,7969714099905612619911),(2065,1035941177416278159),(2071,14093884498193834369118),(2072,13577312605488242360365),(2075,933444573054567718107344601165),(2081,111225344837124888237309997),(2082,74357129229057799958372487),(2085,1148555360108077246),(2087,7748727257969816292311925057536079),(2088,9408965504507206557855),(2089,12885893173),(2092,11275280409),(2096,725163654659670032),(2104,14093884494344268259387),(2105,140203907670214),(2107,139100905013276),(2109,139104395755684),(2112,12886147193),(2113,140203907670182),(2114,990898029350322228),(2117,106389051208817216625811473),(2119,869298092913967134),(2120,99516339626118),(2122,6678405983748827086872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8466280970371 0x191476c41b98776 0x45478546a18f2a 0x12cc16b87168d4b) (w 0x1c5e0a7842303ba 0x124e249849515e1 0x1246248848f15e1 0x1c6e03f81231f0d)) (q (w 0x132c0f986231c81 0x1ab2393c7850abe 0x31ea15fc2bf0586 0x29dc343481d8416) (w 0x214e5b08f409053 0x232e28485eb1d15 0x9147db8af904ed 0x23ee0788c6a919b))) (q (q (w 0xc2c4898e2d14e9 0x197c02482da9227 0x747cc404984c6 0x51a090c1230242) (w 0x140406341478426 0x13fe28d851d09fe 0x24ce0a5858d1e89 0x16240a2850f1231)) (q (w 0x26d620c84589233 0x133e2e585dd099d 0x19cc67a81990385 0x237c5a485c70b6e) (w 0x666310855f123e 0x19e20e1c6211711 0x9522dbc4cb03e6 0x1e248274255921e)))) (q (q (q (w 0x338c61f88a48b97 0xfe429845dd82f2 0x7d43148b5887f3 0x118c30548a58756) (w 0x7432d460b88be 0x2eea4fcc76b1d7a 0x140c5674a758ea2 0x5a446b45038c32)) (q (w 0x1c645f987f882d3 0x205409f87c68e33 0x3a5a559c7a90ee6 0x2b862628ad18bb6) (w 0x3892578c6f10881 0x2d863ba87830ade 0xae615c82bd0d59 0x175c338846d0f85))) (q (q (w 0x11b630b902e857b 0x1aca5c1cdab161d 0x10413346b3852e 0x2ece3c98e929753) (w 0x1cae3e282930e55 0x2eaa3e2c46316cd 0x12b481140f981f2 0x13bc2518192895b)) (q (w 0x19c06a80cd08fa 0x43c19640af815e 0x11f405341938636 0xa1c17c8d6101aa) (w 0x11f61c783dc85f3 0x128e1ee84d507bd 0x133226accd51385 0x13363c987030d1e))))) (q (q (q (q (w 0x270a5b3cc211385 0x139c1f44bb79f6e 0x11be2378bc087d3 0xeec5508c211a41) (w 0x242447f84648777 0x2eee3478e6891ff 0x2ef63c987b90fe5 0x2f0668b8f570665)) (q (w 0xa325e2c5d51431 0xc74683435386a6 0x2c3c2018c0697b3 0x100e52b87e50932) (w 0xb8658782e1180d 0x2f9c56387210fd9 0x1e6a3f6c5d30a3a 0x2bf25fdc7850ac6))) (q (q (w 0x1d445df4c218296 0x2b1c3bc837917b6 0x30a62e9867911b2 0xf82618c7910f3d) (w 0x2772626c38f1556 0x27844cb89df08d2 0x1dfc6a984a31542 0x258c62689e90f3e)) (q (w 0x1e942ce858b0b2e 0xda44e189e513b6 0x314632687c4989f 0xaa2634c5d30a39) (w 0x113c5bc8b45059e 0xf7c1f0834f0562 0x2794354830b0f4a 0xda44b189db189e)))) (q (q (q (w 0x4042ad8e848553 0xb3e167826696f3 0x277431081010cc9 0x5960f089df02ca) (w 0x1cda627c6210cc9 0x592085c73f0216 0x58a0b2ce871c2e 0xc2c39f810b089e)) (q (w 0x5944f48bdd0dbe 0x1aa43d282a90fba 0x2eaa085ccb513b6 0xddc1b282c3007a) (w 0x38ec07d810916b2 0x310c3d489d11ee2 0x1df43108c4f0f12 0x25da0b1c5d309fa))) (q (q (w 0x27a40b181659966 0x162c554896b16d2 0x385c3d289690aa6 0xaa40f089670f32) (w 0xcb2085c3690216 0x1de44e880f106be 0x78413f85d3189e 0x1e7c3b187a50aa6)) (q (w 0x27ac70b89dd13d2 0x270c70b86a31966 0x42c15489db0a66 0xaa66188a008217) (w 0x42c1548e8713bd 0xa52154c9e50217 0x193479d43778c8a 0x24cc00546a98f2a)))))) (q (q (q (q (q (w 0x2aa620c84509267 0x2eae2c682151c41 0x3242635c58d1c41 0x15ac72e4c839d32) (w 0x6941908612990b 0x117c23184150c86 0x1e143c18a1e834b 0x1ba618386e8943f)) (q (w 0x2272649c3791075 0x19cc15e84db037e 0x1ea43148d0920e2 0x247c46f8915151a) (w 0x245c5358815053e 0x15ac3c087750f36 0x37544e141bf8ba6 0xeb41d78b0e913b))) (q (q (w 0x328e3ba8c84992f 0x237c40a82bd09b5 0x247c0cc8a6b151a 0xdec1b38917122a) (w 0x1e042af8cf50f36 0x6662ed87a90ee6 0x33d2124c2491f51 0x261226dcd0915e6)) (q (w 0x25a2579c5d30bb6 0x2a65dc5790ad6 0x1c1450e4cbf8036 0x165c2c586a28e0b) (w 0x14462888464943b 0x15843bd810117d5 0x31ee3288c7a97d7 0x1192661ca8d0cc5)))) (q (q (q (w 0x19045de43fb87f6 0x2fc65f885368c83 0x188c4f58361132d 0x27a2663c6170c42) (w 0xe3e1af838f1bb2 0x330a664c1fd0799 0x2fac08088af0fda 0x188427e877d0aaa)) (q (w 0x1de455d47ed8f52 0x330e3a38bbe9577 0x25fa429c4e710a5 0x15546344ccb963e) (w 0x2344f4877909fa 0xa1614281b299a3 0x335618d81170661 0x33764e181291bd5))) (q (q (w 0xfe6232897d07f1 0x115c32f881708b1 0x270c1228bc0902f 0x33860a5800a848b) (w 0x320c4e14ce59bfa 0x33940a28dfc9907 0x339e0a48d9a99cb 0x2a4a4e0c5091381)) (q (w 0xcb44e14a939a46 0x22963d488a4865b 0x2da2615c1ff1855 0x76a2c5c5a30b16) (w 0xf420edc0b50786 0x6ce0ed81b3012e 0x37ca674c0410cbd 0x12c40b4cf19ef2))))) (q (q (q (q (w 0xa940534817807e 0x2e9a053c0d5019e 0x254a152c70f0ca6 0x382c232470f9fde) (w 0x144618e851092a7 0x36267cc2a913d9 0x3662ce83551902 0x1f2453b81cd12c1)) (q (w 0x19f20e6c64515ce 0x2d943f7845f094a 0x88c30943558f8a 0x118c22f867f0d0e) (w 0x11947bc89b48cfb 0x299c546828a936b 0x55c55d428b8f0e 0x1ea42e9856d09fa))) (q (q (w 0x15542e9851882af 0x32b44f4451989fa 0x181c7544b65811a 0x936153824c9903) (w 0x193e286864f15ed 0x40ba1c6c38d1385 0x1d446ff4af7979e 0x29942558ba6979f)) (q (w 0x3242532c7950ca6 0x187c3384cad87fa 0x52476244bb8976 0x343e3718af49a07) (w 0x14b2690c11d1cb5 0x6fc67a4d258ece 0x339a0dfc56b0ba6 0x28c41ee4ce7882a)))) (q (q (q (w 0x10547964a3187be 0x1a1634289c29a53 0x1fc2094c1291385 0x20aa39dc70b0e76) (w 0x171c281482b8cae 0x46e08d89c28a07 0x2b2a452c7871149 0x270a565c4630c9a)) (q (w 0x2a3c5bf431b8636 0xaec3964a8fa05e 0x7440dc42bb8df6 0x6e6550830518b6) (w 0x74623784c10889 0x3012237ca770f6d 0x13063bc88b91262 0x178426088390345))) (q (q (w 0xe5e1cb89c28347 0x270a11fc23f1385 0xcbc4e1432b8656 0x130652989c2865f) (w 0x270a1bfc37f1385 0x48c4e1438b8716 0xcc619889c28247 0x4b2199c3331385)) (q (w 0x4944e1412d863e 0x4c618f8130824b 0x270a087c10f1385 0x47c4e14117822e) (w 0x4ae09589c2823f 0xe8a121c2431385 0xc9c4e143a3863e 0xc6618c89c2864f))))))) (q (q (q (q (q (q (w 0x270a1c2c3851385 0x92c4e14387870e 0x93e12789c28497 0x270a128c31f04a1) (w 0x2dd44e1439b8736 0x22e65b689c29073 0x270a498cc231385 0x342c4e14a539aa6)) (q (w 0x226644c89c296db 0x270a5baccff1385 0x2bac4e1482f905e 0x2ed65da89c295d7) (w 0x270a602ccd31385 0x32944e14c239916 0x322e68b89c298b7 0x270a652ccf71385))) (q (q (w 0x34544e14cd39af6 0x1fde3fb89c299ef 0x270a473c8e71385 0x2a644e14b019602) (w 0x2ae655c89c29533 0x270a67fcda71385 0x32c44e14ceb99d6 0x342e71189c29963)) (q (w 0x270a68ace9b1385 0x3a644e14d179d5e 0x34d675c89c29a67 0x270a69dce911385) (w 0x3c1c4e14b219642 0x350e74e89c29a7b 0x270a545ca8b1385 0x3cd44e14d459e9e)))) (q (q (q (w 0x355618f8ebc9aa7 0x270a6abcdf11385 0x3cfc4e14b25964a 0x357e7d689c29ab7) (w 0x270a6b1cfa51385 0x2c644e14d699fb2 0x288651089c29633 0x270a6bad0071385)) (q (w 0x42544e14a6394c6 0x31fe63f89c29aef 0x270a418c8311385 0x8f44e143d187a2) (w 0x10de21b89c2847b 0x270a1a5c34b1385 0x222c4e145b58b6a 0xb9617289c29117))) (q (q (w 0x270a3adc75b1385 0x2c544e1448d891a 0x1f2e3e589c2962b 0x270a6bccdb31385) (w 0x30dc4e1487190e2 0x231646289c2986f 0x270a1bac31f06e9 0x2b4c4e1447588ea)) (q (w 0x1a0634089c295a7 0x270a6aec31f1ab9 0x26b44e148e191c2 0x2c5e58b89c2935b) (w 0x270a5a7cb4f1385 0xe7c4e14b35966a 0x35ee73489c2873f 0x270a4afc31f12bd))))) (q (q (q (q (w 0xc7c1d84d7da122 0x306e60d89c28763 0x270a38dc71b1385 0x37944e148cd919a) (w 0x27e618f89f89b17 0x270a6cccf991385 0x31ac4e141218242 0x313662689c298d7)) (q (w 0x270a5d5cbab1385 0xeec4e144a38946 0x11f623e89c28777 0x270a5e0cbc11385) (w 0x9244e14cd599aa 0x64e0c989c28493 0x270a18fc31f1059 0xe3c4e140a38146))) (q (q (w 0x20b65dd89c2871f 0x270a5ddccef1385 0x2f344e141b38366 0x285c5ee8a129387) (w 0x33be2c48aca979b 0x324a29cc68f0a71 0x18bc64b4c938bc2 0x2edc57c462f8c6e)) (q (w 0x12442498442992f 0x340608c8d008923 0x20fa6cdc5e11075 0x2bfc4da483f8f02) (w 0x7342e08645138e 0x161457384ab08be 0x1dc20e6c63b0f92 0xcc22e0c7bb0632)))) (q (q (q (w 0x64231dc319070a 0xbb455745bd8b7a 0x141c1c442ed8756 0x1dac5c043898afa) (w 0x116c0218b19166a 0x1a621d5c9ad08a2 0x16542fd4771994a 0x26d632b90048bf7)) (q (w 0x1e5c2a3876b1d59 0x76c49849c78836 0x29b45bf41b38366 0x1d4458f41db8bb6) (w 0x361473b4a6d8e8a 0x368e07181509b0b 0x5444dc8ded0a99 0x153a47fc58511fe))) (q (q (w 0x17dc2f58465144a 0x2bfc65f454f9d06 0x141c1f88b8108a6 0x11947bc8ded0c86) (w 0x3a0c2fb85eb0b0a 0x17f46f6454f8a9e 0x21cc19645eb8bda 0x285c55287a49373)) (q (w 0xacc5a780a4944b 0x3294110822b0716 0x1e41fa83330056 0x1352015c24f1a16) (w 0x19343f740a58456 0xcc2159c7950f72 0x177c23f87691b4a 0x21cc5848b3f1046)))))) (q (q (q (q (q (w 0x1dbc18d88fe8bbf 0xcfc4ba48ff8ec6 0x2d3e04689e8954b 0xcba65fc7151b6d) (w 0x1d8c1974d0b8d1a 0x369e2ab849e9b4b 0x336e3bc837919b5 0x89a414c6451051)) (q (w 0x8fc19942278f02 0x36be0f48f949b57 0x19143db84791df5 0x15440a481949b67) (w 0x1b8434a419586b2 0x1d7453c435987de 0x372e344869c9b93 0x116a6eac2fb07b5))) (q (q (w 0xe4c66f4dd79b9e 0x1a242464cdf9462 0x379611c87529bb7 0x1cda0edc1e903b5) (w 0xcb2164cc450592 0xcca6f4c39b0236 0x369453d4deb8496 0xc6465c4def9b16)) (q (w 0x28861fe8a209973 0x37c64bf837913d1 0x3d0c530859918c5 0x37ce23c861098c7) (w 0x1a5422b847b08c1 0x14243b5859907e2 0x11866318f4314c2 0x17dc7bc8d8d08c9)))) (q (q (q (w 0x1bc61e83f11196 0x11841f98f430016 0x16e46f945f78b32 0x34a42a48453192a) (w 0x1bc2cc814b083a 0x5e4065827a98c7 0x11e4026804f09ea 0xa3c6c884571396)) (q (w 0x17dc037889915da 0x16641f98f430016 0xfc42308d21187a 0x28fc4cf81da851f) (w 0x28ac4c78a3d134e 0x16e4726879d0f8a 0x325427a84650bd2 0x1bc77b88990942))) (q (q (w 0x3d0c00585f718c6 0xfc4690859907e6 0x30f423c84b5051e 0x2c037845708c2) (w 0x11842cc83f31e86 0x2c037845b07e2 0x16641f983f11e86 0x31d44f341db88c2)) (q (w 0x22646959052851f 0x76c22b804f08c2 0xa3c1f8859900de 0x118444c828f15da) (w 0xfcc00583f10b32 0x76e7a1859908c2 0x2f8a230c33f12d5 0x1ddc19f83791b6a))))) (q (q (q (q (w 0x17a619f895a89eb 0x157c2f484f51549 0x385c4f3842908c2 0x12d40ed86950da6) (w 0x10a61f884eb09ce 0x2752230c7a313cd 0x1d7c23084f583b6 0x6c6ae85490852)) (q (w 0x14242dc85f11702 0x114423c84d308ca 0x170c0ed83f108ae 0x2e0400d80848853) (w 0xfa434389f90462 0x139c0ed83f11c3a 0x27e45c040858b22 0xfa61f8807b0036))) (q (q (w 0x279a228c27304a1 0x10c2230c4f51d0e 0x1bfa2f4c45f0336 0x21621889cb010a) (w 0x76c4b984610852 0x2ecc4f545f189ea 0x7ec5c089d101ce 0x28ac28485bb0ac2)) (q (w 0x17c420b8b5108ca 0x170c51e877b06f2 0x76c4b984290bd2 0x118427a8a23131e) (w 0xe4228873881cf 0x373c01284ab1142 0x33cc36f8c9506ea 0x10a41f880e719f6)))) (q (q (q (w 0x21201cc46103b6 0x25cc01c8c7d20f6 0x13d421481db07e2 0x1b7c39a403988c2) (w 0x11242558c011396 0xe45ee88a10862 0xe61f8842908c2 0x1c41ac85910c21)) (q (w 0x2e04679831f0ed6 0xe400283b112be 0x4b201cc1db07e2 0x14c43b5850b1652) (w 0x76c1f880390a52 0x1c477884648073 0x14246aa800b06b2 0x14a463086a50ed6))) (q (q (w 0xc5a042c03907e2 0x11946aa800b09a6 0x2aa2073c3f10a16 0x2a096c46509a6) (w 0x4b40738b81022a 0xe404286050be6 0xfa46eb40e787e2 0xe404285f301ce)) (q (w 0x2314005403987e2 0x2e044e0876b025a 0xe44d6812915f6 0x26b4005408587e2) (w 0x10d2073c3f10072 0x2a62096c12d09ba 0x39a18bc8c50ed6 0xe418b83f1025a)))))))) (q (q (q (q (q (q (q (w 0x157c3b9861481cf 0x25b44ba81411b6a 0x279c82c812d92d6 0x33ec465808503b6) (w 0x10d427584b50b86 0x1d7c76c8fe90d1e 0x16e44d683170016 0x14241f880390a52)) (q (w 0x287c096414181ce 0x9ea18fd059025b 0x13c0a08dcb0e66 0x10d43af87a30086) (w 0xe44d683170016 0xd1c096414187e2 0x115c03889af13ce 0x1a3c76c87a30282))) (q (q (w 0x232c04281db0ebe 0x14a42dc85c319f6 0x10d427584b50a12 0x26b418b80e70016) (w 0x115a096c3f10072 0x3bda0a0c41d15fe 0x279c18f841f19d2 0x1a243988e170282)) (q (w 0x13ac096865b0d2a 0x170c2dc8435096a 0x142467d800b0a52 0x21418b80e71196) (w 0x76c1f88039135a 0x1ee41ac84648073 0x98c1b740858eca 0x4b63b987c281cf)))) (q (q (q (w 0x45c5b3825d0015 0x1a044188245119a 0xe41f890590b7e 0x76c4ea81db12c6) (w 0xe601c859713ce 0x2ed20a0c117065d 0x45477e4245904e 0x98e78f8332822b)) (q (w 0x3e7c6ab81170015 0x18843798f6e862f 0x1f1c3908cd8863f 0x328429a4359874e) (w 0x1bd42068a6711d6 0x18840cc43758c3e 0xce01988088763 0x19fa1f4c6291b29))) (q (q (w 0x1e3443b44179ef2 0x10c62b2849e8853 0xb1221ac4c51105 0x12e439442c5898a) (w 0x19c0a581708893 0x118645b8b4e88a3 0x183c011847f0509 0x1df43ed84fe850b)) (q (w 0x13766088330893f 0x13d66f687090b99 0x1614322818d082d 0x13fc2458464831b) (w 0x105e2e185fd0bda 0x15c21bbc7b306ed 0x27fa284c7990ade 0x26e210dc5090436))))) (q (q (q (q (w 0x90c19945098636 0x8741a58e6c8a63 0xd2e37884b2843b 0x39b216bc2d7078d) (w 0x2ddc0ba44b38f96 0x84c0574535980a 0x18343488b428ae3 0x2d7a2c8c60f090a)) (q (w 0x13f42e986230aaa 0x173635481908b77 0x21ea2f4c01b1921 0x2a6c58145ed8f56) (w 0x3c01942818502 0x2332007c445087a 0x22e4019cbb7182a 0xa541da886c888b))) (q (q (w 0x17ce6f389dc8be3 0x17f65798bc51321 0x1ad232dcc4913b9 0x27aa343c6b1115a) (w 0x30a2348c9e9102a 0xa140dd46a583fa 0x1bfe265908a850b 0x1c865638a6b14b5)) (q (w 0x2774398c05913bd 0xa4239ac9e10e67 0x8bc7e542918836 0x118c306479d8b12) (w 0x2f3c6fc47ab88be 0xdfc2de8d3c8fb7 0x2c94699800b071a 0x48c2c18d0316ea)))) (q (q (q (w 0x210443986108b7b 0x10c57f8e770b72 0x398c0bb901d045e 0x11fc2c181230296) (w 0x26ba413cb2516ea 0x93c199483184fa 0x378c1ef487b823e 0x27843ce8e6c9107)) (q (w 0x2a3cec9df023e 0x22b62c4822f1ad2 0x278245bc38d0665 0x1e764ef879d115a) (w 0x1e5457a8bbd0f89 0x73e03781ce8f8b 0x21cc55c848515c5 0x22e63b6832c915b))) (q (q (w 0x278411785891391 0x1e764ef879d0296 0x264a090c1210b79 0x232e5068959136e) (w 0x10040a2850f1acd 0x131460b800b0ce2 0xcba466c8df17ea 0x22da4afc10f0636)) (q (w 0x16f41ff48b78236 0x39bc34c86e1003e 0x344434787971a46 0x2a1ffc6c913ca) (w 0x257c00549c995aa 0x26bc1ff807900de 0xdfc2e6891a87ff 0x298c19681e1071e)))))) (q (q (q (q (q (w 0xc6c69e8d691346 0x174c5d58145021e 0x2724208800b0ad6 0x1dcc2c6806f0242) (w 0xffc00e89af0d86 0xffe36689da8243 0x27ac67a835f0659 0x17cc052810f0636)) (q (w 0x1efc2de80890016 0x276c2ba89af07fe 0x26dc0fe8cc28823 0x251c579897f098e) (w 0x1cc45b835f16ea 0x1dcc00e8b6d003e 0x1d1c71545cd8aea 0x2334497891f0f8e))) (q (q (w 0xd7c67a89eb0f2a 0x277408789e51836 0x16f400584110be6 0x1efc4ed85750b9a) (w 0x26bc1ff80530ee6 0x1736087800a8823 0x19c4420876f1acd 0x25fc46f811b14c6)) (q (w 0x1e0c5b089b7123e 0xe344bf48cd898e 0x278c3c188cd136e 0x17cc4ee89470342) (w 0x1040218a4513b6 0x10440a5882700ce 0x6863df89af07fe 0x6fc6428c5d13d5)))) (q (q (q (w 0x8844cb878312fe 0x35a468189e303c2 0x17340a2850f15aa 0x1dcc00589dd0242) (w 0x1bc03c85bd0b1a 0x1be3ce89df0342 0x321457e86c313c5 0x185c6fc874b09f6)) (q (w 0x2c2b5841d0a92 0x3c408f810f160e 0x922090c58d02ee 0x47c01541a18716) (w 0x4840a2814b0016 0x25fc4cb85db03d2 0x2b7441c8773135e 0x1bc3ce89df0b1a))) (q (q (w 0x4863c189e28057 0x281401684b709fd 0x1e6a124c00b1426 0x2d2428e874b07fe) (w 0x104646c88db158e 0x13ee27f802d0015 0x72c4bf81e91b79 0x12dc27d8ac7122e)) (q (w 0x19cc33883ff13b6 0x277c30b8b070822 0x47c0788773135e 0x2bcc0158a45021e) (w 0x17363ce811b0246 0x11ac14182df0581 0x21640f4849b0932 0x185433888f310ea))))) (q (q (q (q (w 0x1ff40018807025a 0x1d442808aef096e 0x147427f83e70e96 0x2b1c535890b0a36) (w 0x1dcc48b891d1692 0xe41d837b06ce 0xf643fc82dd15e1 0x1dbc4f289c314ba)) (q (w 0x154448584d50ece 0x37f421388b502d6 0x1d2c0908fe518d2 0x25fc001879b0efe) (w 0x277c1e4802d0296 0x20ec1af811f0ee6 0x46c0918af301e2 0xffc54589db0f3a))) (q (q (w 0x291408d8af30822 0x1e743b980f10246 0x26bc09185cd13ba 0x209c4ee40038056) (w 0x1fcc1c789ea8507 0x36946c589970aea 0x16f401483d313b6 0x160c5ba82831906)) (q (w 0x371452185b903c2 0x141c41c8add02f6 0x199c4ee8b250b06 0x22da014c7730f7e) (w 0x30d43874283849e 0x2bd41c58dea8583 0x13540f086730c2e 0x27921c7c91f11be)))) (q (q (q (w 0x25fa235c9db098a 0x265c00581e90506 0x5c40a481450296 0xe3c235867903c2) (w 0xa0e2e9891f11be 0x93c11e8d8b1fd9 0x2c4f181a114ba 0x5ec0a2814b0a82)) (q (w 0x32211ec79502e2 0x251c0cf82eb00c2 0x104440f89e512fe 0x8ac33c8bbf11c6) (w 0x11ac11e81e10442 0x276c2e9856b0ee6 0x1846868ba28193 0x2940f08947098e))) (q (q (w 0x276c4f180c909aa 0xa0c3cd87470f06 0xa42e9856b0ee6 0x3efa030c9af07fe) (w 0x6fc4cb40c9842a 0x6fc506419f93d6 0x3240cf423d9336 0xc01483ff00c2)) (q (w 0x1e744ef806f0056 0x88467b4003935e 0x196c33840298236 0x5c402185510c2e) (w 0x2c48f814b11be 0x1dbc18d824f0f36 0x26e419988411fca 0x1dd42b5851310e6))))))) (q (q (q (q (q (q (w 0x2562015c2c10052 0x185427f81fd15de 0x2b1c46f897f0baa 0x276c3cd8917123e) (w 0xb043ba856b1fca 0x47c087800b005a 0xc4f4802901e2 0x31944bf40618f3a)) (q (w 0x1840158fe503c2 0xa43ba856b0582 0x277c3ce800313d2 0x11e416b8a808057) (w 0x2c2440d83db042a 0x2aac36f8c4d1ba2 0x1e7433380290056 0x144c00189e910e6))) (q (q (w 0x131418882488053 0x16443cb89e50e5e 0xd5c19587d50da6 0x3c408f810f0632) (w 0x33dc2e182dd1ad6 0x199c09c8c5b07c2 0x245c563851310e6 0x31343cd891d1216)) (q (w 0x1dd47f2856b0456 0x18631489968057 0x1e72037c10f0a11 0x277c00189e90056) (w 0x2c417c402b8052 0x1403380af078e 0x358414640678456 0x2db40d0802107b2)))) (q (q (q (w 0x114418c800b1ad6 0xac08d8de9091a 0x21cc4ef80290456 0x8600189e900de) (w 0x48c2c188271905 0x27a443989dd0053 0x9aa015c9df0006 0x2be43989af0d92)) (q (w 0x16da058c8731045 0x25644d589930baa 0x29c45ea8940833f 0x250a0d0c22b0442) (w 0x175430a8daf0996 0x247c46f819f0342 0x2bc05889e50f36 0x88410a822b1fca))) (q (q (w 0x1dd42b58c6b03c2 0x35442258d10815f 0x1e7401580af0042 0x27a44398029135e) (w 0x17c2010c9df0006 0x8455c87b3115a 0xc4f488730052 0xe3ce866713be)) (q (w 0x1eac232886d1e75 0x2ae445683b502c2 0x358c2da886f1116 0x3a467040218f2a) (w 0xc643dd835d02e2 0x29741ec8af904e6 0x88445b8531047e 0x2772014c11b071a))))) (q (q (q (q (w 0x26ea015c74b0a3a 0xac1c586150066 0x19e446c8ac710e2 0x26ea015ca450582) (w 0x1d1c3f886150e22 0xd7c5b38bbf0f4e 0x3c468b81e10ee6 0x1dcc52282c10056)) (q (w 0xf4c6d540af83c2 0xac05780f114ba 0x8ac05181e10ee6 0x27a40148af3086e) (w 0x199c6b187950042 0xa63448b448043 0x1e7400189df0042 0xee43dd904a815f))) (q (q (w 0x1aa42548191085a 0x135406f816f10ce 0x2c0a2850f1a7a 0x2c8c3ca80af00da) (w 0x1e7401080a30616 0x2d12057c9df0006 0x84057824300ee 0x863ce800313be)) (q (w 0xc3448b450005 0x1b46ad800a815f 0x2be00180af00ee 0x354a058c23d13fd) (w 0x46c1c682211a76 0x3ee206fc5c30bfa 0x21cc298800b0296 0x17544c1419180de)))) (q (q (q (w 0x376c32d419f93fe 0x3b1a06fcd6301be 0x2a0d0c53119c2 0x21cc0d0811f039e) (w 0x1dd458341a180de 0x73e6b180f10056 0x37c0f0822b1a2e 0x73a11ec1a110e6)) (q (w 0x19a0e7c11b1fc2 0x73c18483d9176e 0x2c08d866710e6 0xad2033c06f023e) (w 0x8fc3768c8b16c6 0x5fa037c8731f6a 0x73e50d8a15150a 0x6440338c9700dd))) (q (q (w 0x37c6b181a1047a 0x8ac078802a80cf 0x358c1f08d1703c2 0x26ac47682808057) (w 0x1b5c6758a450162 0x28ec46587ad0daa 0x237c67a87c7074e 0x1e6c48b891f14d6)) (q (w 0xadc4dd8a450ee6 0xd7c1c58b670066 0x325c34488b70056 0x27a43b980df1ac6) (w 0x2bc0518fe500ce 0x1e744ef80030042 0xc3d089e68007 0x96c13e400393be)))))) (q (q (q (q (q (w 0x861858d5b0d12 0xf841ee83190cf5 0x88445b8a630057 0x1be58d854c80cf) (w 0x2e12057c76f0655 0x5dc00e80791b32 0x393a03cc11f000a 0x1d3c46b86d911d6)) (q (w 0x33ac4aa40b197c6 0x19e40f481fd134e 0x37e4c78a37098a 0x19ca0c8c22b2041) (w 0x2d3a0d0c49d0c7a 0x367c07c423d8a32 0x274207cc7791362 0xf72124c7790aaa))) (q (q (w 0xcb212dc2150776 0x349c1ed426b8ed2 0x92c139ca5d051a 0x9ac420832d0632) (w 0xfc4569427d8666 0x266c46f8ea48503 0x392448f81db1296 0x1e142af8fe10f36)) (q (w 0x1b2400089dd0ee6 0x265c2db89468507 0x344ee42d793c2 0x1adc51242eb8006) (w 0xbe60018bcd1422 0x210417c8c6d13cd 0x2d3c13e89eb05d6 0x285217cc9e90006)))) (q (q (q (w 0xbac17c8a3718da 0x210400189e9169e 0xbe64208c6c85d7 0x1adc188c88f13cd) (w 0x28121aec00306af 0xc7a1c7cbdd18de 0x7a42ed89ff0aaa 0x31bc4cd898305f2)) (q (w 0xc3c48841071e 0x27ac4f0835d13ce 0xbe6175827d13ca 0x27ac4f086210505) (w 0x26bc18c887d0456 0xbe44f28d17065a 0x9f4199800305d6 0x14cc39a406780ce))) (q (q (w 0xc4f382838cce 0x5d43fb832c85d7 0x8bc00185331cc6 0x168417542f980ce) (w 0x19e03382f90b2a 0x854015c02b0659 0xcca033c33300ce 0x13c419442eb8056)) (q (w 0x290c23186931bfe 0x1dbc6e2852d0cea 0x267c4ee87a90f7e 0x8840f0853313c2) (w 0x2cb4175822b042a 0xc646f180030076 0xccc13e89eb00ce 0x59e175816705f3))))) (q (q (q (q (w 0x4fc0248d110331 0x2d645f68a6f074a 0x12615b87730f52 0x1240ccc5db12fd) (w 0x92c005828d00a2 0x27844cf89e710f6 0x5dc2d28d63135e 0x14cc1e489eb02ce)) (q (w 0xbac10a822103c2 0xc01d827d165a 0xccc18c8de30636 0x39c146404980ce) (w 0x345c1258e610fee 0x279c2d2800102ee 0xc29980490a26 0x19c19988b91082))) (q (q (w 0x12618c82eb042a 0x124028cb3f13d1 0x126196806704d6 0xbe40008d231cc1) (w 0xc68b832d0112 0x5bc11588b91082 0xccc024801d05d6 0x19c135805113ce)) (q (w 0x240a00ec8410f3e 0xd2424a80010516 0x279c14f82c311ae 0x3dc480682491886) (w 0x13f40f08d811ece 0x41440040498ba6 0xd2409f803d10aa 0x38ec06d829f0586)))) (q (q (q (w 0x3d9c7b882491886 0x174c27e8d81189e 0xc645318fe081cf 0x2082082cde3061e) (w 0x36c00a819d007a 0x14643e38a59188e 0x2b1c5358b9919a2 0xe943f389371272)) (q (w 0x124073810507b2 0x5541e4890d0ba6 0x1ea463a871f0006 0x1240ed89dc8093) (w 0x96c4f0899f165a 0x9f4033801d18ea 0x9f44f580030a66 0x15541408a168093))) (q (q (w 0x278463a80030abe 0x9ac028801d0092 0x8bc015401d80ce 0x2d9a00ec333003a) (w 0x39b411786891e1a 0x212c0b9402b803a 0x14cc34488e70ee2 0x8541eb8b670006)) (q (w 0xac2d2801d086e 0x12628980030a66 0x326c39e8f1709e1 0x1b2c0528de30e16) (w 0x279c0008a5d16ce 0xdfc1c580030092 0x2652024c02b003a 0x1e9c30b89e10582))))))))) (q (q (q (q (q (q (q (q (w 0x35ac1668a7b0fea 0xdfc1af83d705f6 0x29745b3878d191a 0x188c71e40518716) (w 0x2784579899713c6 0x144c43989e9071a 0x2f745e18c8d09fa 0xf7c4ed81e10006)) (q (w 0x27a400180511646 0x12452e802b10e6 0x1243e5801d0716 0x1b244f340498a26) (w 0x279405189af0b56 0x279a028c003118e 0x2bcc5f14067918e 0x12d43dc8d7101fe))) (q (q (w 0x1cf432e80a30da6 0x2d9c3858ea10e6e 0x21cc4f4838d06be 0x2c8c0018533149e) (w 0x29741ef81e11e4e 0x19c0008de30716 0x144c3bc804900a2 0x21cc4f4837f0006)) (q (w 0x2772024c02b003a 0x1cf478b84f10072 0x2974052870b1936 0xac00e838b16ce) (w 0x741bf8de30092 0x3fac393897880a3 0x1dcc2af8e0f0bb6 0x2960ed803a80cf)))) (q (q (q (w 0x19e364806713c1 0x1bfa052c0350149 0x188c53889430bb6 0x1e6c48f88df13c2) (w 0x27943648067014a 0x27a41c6835f0ee6 0xd47f489af10e6 0x78411589dd1ac6)) (q (w 0x2c8c1c58a5d07be 0xac00e804900a2 0xd44f380030a66 0x2542052c04913ba) (w 0x3f844d0898903ca 0x279c03389e481b7 0xc06d89dd006a 0x21cc4f4838d06be))) (q (q (w 0x35ac02889af0056 0x1fd430b837f15f2 0x29745b380a5059a 0x19e00e838b0092) (w 0x176c1d384bb0db5 0x247c53588df12fe 0x27842af879b122e 0xc4f287730d92)) (q (w 0x21cc4f4838d06be 0x745b382b70056 0x14cc01a8fe913ce 0x2be402889af0006) (w 0x3fe00e80a506fe 0x2241f7844f0911 0x5c40ea8d350012 0x1b4c12780a116ee))))) (q (q (q (q (w 0x2b6446c8a6b074e 0x253429a8a1515e6 0x3fc50889850c1e 0x6f4328865908ca) (w 0x1fd4193861700ce 0x35ac16682cb1bde 0x14405283d715f2 0xd7c0248b6714ba)) (q (w 0x27a41bf838b071a 0x26015801d10e6 0x1f1c56187731799 0x236446b8a6b151a) (w 0x2bcc3d4862115b2 0x1264c28a1b129a 0x1dcc2af86c90c29 0x3fa426581fd13ce))) (q (q (w 0x27a42ed80030a66 0x26bc4bf894710e6 0xc0248d63006a 0x21cc4f4838d06be) (w 0x1b24000404993c2 0x19e01589e080a3 0x1ea43108c891329 0x12403389eb0aaa)) (q (w 0x21cc4f4835f0006 0x12600e80090056 0x27ac3d48e431ce9 0x1de429985d3133e) (w 0xd44ff406793c2 0x15740bd807f0076 0xd44ee403b8aa6 0x22668489e680ff)))) (q (q (q (w 0x264c4768fe7147d 0x277438d86cb0112 0x27a41c6835f00fe 0x8ac62d83a510e6) (w 0x14cc38f8ceb133e 0x358c4ee407f8006 0x19c4f0803b00fe 0x8ac6758c5b074a)) (q (w 0x27a41af80030092 0x24015801d10e6 0x22436689e68093 0xd438d89eb13b6) (w 0xec31689af13ba 0x27944f083a5133e 0x2d9c6758c5b0b92 0x21cc4f480030a66))) (q (q (w 0x124004802b003a 0xe94033403b8456 0xd7c4f2830f07be 0xac00e887313d2) (w 0xec11580490012 0x220a01dcceb0006 0xdfc1c589e51542 0x19e10a8049003a)) (q (w 0xe341af819913a1 0x157c43989e90ee6 0x244f089eb0006 0xac01d806701b6) (w 0x1fe4f3801d071a 0x14cc4cf80e713b9 0x2784044c55d13d6 0x2f740858bc3006a)))))) (q (q (q (q (q (w 0x19c4f280db00fe 0xf2400480490076 0x21cc4f4838d0006 0xa004c02b003a) (w 0x279c00481230506 0x2409184b2803b 0x7600e8c01003a 0x22015c6a313d1)) (q (w 0x1b0c000403b960e 0x27744d78003051e 0x12605180090246 0xecc3258c5b128d) (w 0x16ec619808b135e 0x1de466884c5116a 0x19e35e8407169e 0x26bc45a870112a1))) (q (q (w 0x28bc0458b651776 0x101c35e80671312 0x2d3c3bc811b01e2 0xc024803b191a) (w 0x1bfa033c009003a 0x2eec563894b11b2 0x2834501819f194e 0x46c07880670a86)) (q (w 0x2d3c0aa80090246 0x12401d8c8d09fa 0x100a033c01d0006 0x1b541ee8a8d074a) (w 0xdec1b388af0c56 0x2d946d38be706be 0x262450185e1117e 0x3c403387a91576)))) (q (q (q (w 0x13f43c580090236 0xec6468b4f0ef2 0x19e00e80030092 0x23ac54682bf0805) (w 0x22bc31586d51fee 0x1af45f3837b06ce 0x22fc5b284071b4e 0x2aec4c48a030bc2)) (q (w 0x1de427e878b0f52 0x2245178c8d169e 0x8540b58b5b13b6 0x3c41e4806703c2) (w 0x1e2c00481230236 0xec5a78049003a 0x2bcc40840678006 0x2a8203fcb4f0ef2))) (q (q (w 0x2ad4044c4a314a6 0x299c4d986351342 0x26245148b65115e 0x48c08d80f100fe) (w 0x2d3c3bc84fd0012 0x74024803b191a 0xc0338369080e 0x13540b58b5a8117)) (q (w 0x740048881145e 0x2d6c4cf40a180ce 0xc299821502d6 0x22451d40a58012) (w 0x188c0528cb31356 0x33444578a671366 0x24078808b0142 0x12401d8c8d09fa))))) (q (q (q (q (w 0x19c1b4801d0006 0x28fc05c800080cf 0xa2c0008a088113 0x2d3c03f8621080e) (w 0x1fe66888af09fa 0x3984014c06d0051 0x282400580011376 0x24087811f0006)) (q (w 0x19c01d80490d3e 0x26bc01080de8117 0x12464686c50d82 0x2b1c46c8067003a) (w 0x48c579808b19a2 0x3c408d803b169e 0x1352010c0030012 0x406f89a7042a))) (q (q (w 0x2244d986230042 0x2b1c53388d900fe 0x3c46688af3115e 0x1a7c00481230236) (w 0xec6468b4f09fa 0x19c00e80030092 0x23c51540218116 0xec033808b0042)) (q (w 0x26ea00ec003003a 0x2c4d78029073e 0x48c08f84330d9a 0x1112010c009021e) (w 0xc02889af00da 0xa405189ba8053 0x2c4f28051135e 0xc004810f023e)))) (q (q (q (w 0xee00e89e28053 0x406c3698dc31811 0x1a4462781fd0cc6 0x24bc4bf907313d6) (w 0x2b1c59e8a8d11b2 0x2346688af3115e 0x278438f8559169e 0x48c08d80f1083e)) (q (w 0xec00180590012 0x1b44d740298052 0x8401489da8077 0x24087811f0016) (w 0x277400185ab13ce 0x7444780090246 0x264548f188007 0x2f744f186b713d5))) (q (q (w 0x70c593401d9966 0x24ec1f487c3161a 0x230c4cb8a6b17fa 0x27945238a9d117a) (w 0x155427e877d13c6 0x18843d487890ba6 0x2f74001801d13d6 0x25fc4ed80c51966)) (q (w 0x2dfc4f5401d98ea 0x15545ed8b3d125e 0x13f4001801d018a 0x1e844ef401d9966) (w 0x35c25380c28043 0x8ac14383050512 0x74010402980e6 0x745a78020803b))))))) (q (q (q (q (q (q (w 0x860ed8a0a803b 0x7601a801d13b9 0x17ea024c1db13b5 0x2d6c4f54051823a) (w 0x279470189e880cf 0x1e0c3bb8e49136e 0x27844bf894713b6 0x2c6c4f3829b13c6)) (q (w 0x39dc25484650c2e 0xc3ca86a9150e 0x1b6005814b003a 0x2c2c4f48fcf13c9) (w 0x25fc4a389db136e 0x1ddc14d89e1132e 0x64480e80030422 0x19844f38179045e))) (q (q (w 0x3b6473b84a91636 0x64403689eb003a 0x5e40f0822f203a 0x2b7456f800b0296) (w 0x15d47228f8a80ff 0x18a40ed829b13b6 0x27844cb89470eee 0x27ac03f877f13ce)) (q (w 0x6440f0822f00da 0x2c0a5901d02f2 0x2b7456f801d0006 0x1b656f800b1842) (w 0x1cf203fc279135d 0x10ac68f80898942 0x1192045d0730e06 0x3ac2047c3811936)))) (q (q (q (w 0x28632985e70eca 0x23e38182b3011d 0x244c26640a39a3e 0x3ab404240a5877a) (w 0x1fc43b280a30116 0x2163818793014a 0x11ba051c3070569 0x3f46cd40a58b12)) (q (w 0x176c0fd8bbe8173 0x1b542eb89068187 0x26840f6896c818b 0x7e44b640db972e) (w 0xd1440940df990e 0x24fc102895081cf 0x804103896c81fb 0x277c00686a281ff))) (q (q (w 0x4dc45f83b2820b 0x25fc6f885e11562 0x4044f4877909fa 0x19603289ae8217) (w 0x32d209fc9970676 0x234c461893b1ab2 0xe94085813f026e 0x27a427e8bdd13c6)) (q (w 0x258c4ef86a313ba 0x16842c3827f0b26 0x2752085c6670aa6 0x42c4f387350b2a) (w 0x8fc737410b8cce 0x416436989e30066 0x185472f878313aa 0x15a4262877917d2))))) (q (q (q (q (w 0x371c4ec86c713ba 0xce3df85f302aa 0xe3409fc87120b1 0x27644ea81678866) (w 0x7ec4bf81551b8e 0x5544ea40338066 0x53c127800a82df 0x100434685490662)) (q (w 0x5ce078815b0886 0x31c0ae840b0885 0x146c2d98e4f0a02 0x1dd436387490a3a) (w 0x23ac48b8ac70f06 0x2d8448f8bf5122a 0x5bc669838d02e6 0x265c4bf86710c2e))) (q (q (w 0x7bc0fd8bf511be 0x1e0c5b08615123e 0x277c3ba8569098a 0x371c4ec86c70002) (w 0xcfc0b340c782aa 0x15a430a81fb12fe 0x5764ee89d90eea 0x3f945a389d5027d)) (q (w 0x278c01989e902ba 0x10cc6e389d9018e 0x5544ee86c7098a 0x279c84285be8067) (w 0x279c3c089d5018f 0x1743f1413f82aa 0x147c6b2875100ae 0x24545468917158e)))) (q (q (q (w 0x15a43cd891f17ea 0x2eb20aec6c70eea 0x278a0b3c7d90eca 0xb14379905918fe) (w 0x279c1f181670da6 0x381407941678b86 0x57402b805d02b6 0xe6c06381671aca)) (q (w 0x2fd446f890b02de 0x4fc3cd891f123a 0x174c2e885c50be6 0x16b401985c30cb6) (w 0x15a4219866702aa 0x27744f386c70eea 0x15e00189628067 0x339a02ec5970b15))) (q (q (w 0x1ef432740c78b1a 0x4fe32a8eda81e7 0x2d3a07ec0ff01f9 0x1e5462840ff8796) (w 0x5765f58b4e82b7 0xa92093c12707f1 0x1e5456541678f26 0x5ce32989c682df)) (q (w 0x34020c8c59907e5 0x1de46e6407380e6 0x6762c48db28333 0x17b20f2c3bd1ba9) (w 0x32645a741ed8ef2 0x7f61ad8b4e83f3 0x11d2100cd2d169d 0x19945a742118072)))))) (q (q (q (q (q (w 0x96e3d982948493 0x127213cc7891711 0x11a45a7427d8ad2 0x70e3c481c284ff) (w 0x31a2140c7ed169d 0x1e5467742838ef2 0xa3e3ca882a8513 0xa214ac773107d)) (q (w 0x1df45bc4029800a 0xad63c58374854b 0x1a1a15fc5690869 0x1de439042c38f26) (w 0xb3652e87c48597 0x133a175c7791099 0x58c5a742f98ba6 0x6ce10681b282c7))) (q (q (w 0x9120f8c1f105d9 0x1e2c3aa42458fa2 0xbee05e871685db 0x9aa14bc29705c1) (w 0xb863b48aeb06a6 0x26ba17fc2ff135d 0xc0c4d743018602 0x8fe11f89ae8607)) (q (w 0x26ba179c2f3135d 0xc2c4d743058612 0xc2618689ae860f 0x26ba136c26d135d) (w 0xbd44d742f785ee 0x9c613889ae85eb 0x26ba03ec07d135d 0x20c4d740818102)))) (q (q (q (w 0x1de03b89ae8107 0x26ba03ac075135d 0x1c44d7406980d2 0x90e12189ae80e3) (w 0x26ba12ec25d135d 0x9844d7425f84be 0x90612089ae84c3 0x26ba123c247135d)) (q (w 0x9bc4d7407b80f6 0x9de13b89ae84df 0x26ba13ac275135d 0x9a4128427b84f6) (w 0x94634c8695055a 0x9a62c6808308ad 0xe8a185c0811b7d 0x170c80d430d869e))) (q (q (w 0x19142178320861f 0x15f42a785070f2a 0xc9e20382ec863f 0xf42194c24104e9) (w 0x4942608d8b0ff6 0x25bc00e89f4824b 0xbdc146434997ba 0x12b40ca43538606)) (q (w 0x7740ec87650ece 0x1e5432b8c7b1162 0x2f1a0cac20b0292 0x20c22c41d98ba6) (w 0xd7637a844886b7 0x407a069c2f501a5 0x217c2f282ef0daa 0xbbe42d880511a2))))) (q (q (q (q (w 0xfaa1b3cc0b19b9 0x178c1d686f914d6 0x342414a89170b9e 0x158c3638b5d19ea) (w 0x1dc63943698c6a 0xd7c1b4897e86eb 0x8bc2ca83dd203a 0x4cc0e08e4913c2)) (q (w 0x44ee89d50f02 0x35641d2863504f2 0x2a34299810513d2 0x1ddc3638bfb122a) (w 0xde402d82ee8383 0x218c3e182bd03a2 0xce43bb8845161e 0x1ea45b586c7067a))) (q (q (w 0x27640e08cd680b7 0x2dac42a813b00b6 0x4144f487a904f2 0x2fd446f890b1b2a) (w 0x29ac5338a8d092e 0x245c48a891f123a 0x158c3638bfb0002 0xce429987810eee)) (q (w 0x265c02dc9db0c6a 0x70601d806c8277 0x1c542528a930751 0x106c3cb8db70d1e) (w 0x107c130865e83a3 0xbbe1fe8b74857b 0x116c64e848301a1 0x137c22f830904f6)))) (q (q (q (w 0xda6184883081a3 0x47c0b0876f00dd 0x1be0c983330656 0x314a0c9cee104cd) (w 0x114a1bfc68f048e 0x1d7c494438f9be6 0xe7e1f887a30756 0x7721d1c03b156d)) (q (w 0x7020eec549095a 0x26f20e0c0050a0e 0x47c61143a987de 0x94c16e827a8757) (w 0xee66058d5e876b 0xeee08f82430665 0x2c6a1e3cc0b065d 0x1dac12843cb8a1e))) (q (q (w 0xf4e0218e7684a3 0xf4a1f5c01f0bd1 0xc6c1e343d3807e 0x20c4480807e878f) (w 0xa604a802887e7 0x25636a80550259 0x233a1b4c07506d1 0x361a128c3f104a2)) (q (w 0x2d1c0b3825b026a 0xc1c5bd43f98e0a 0x100e3ca882487ff 0x1f4c5da84790e75) (w 0x10463d986e5026a 0x343a215c23f14b9 0xaf2217c4650c9a 0x8fc41842bd8e06)))))))) (q (q (q (q (q (q (q (w 0x10d612e8041051a 0x10de3848a770e79 0x11161ed842b0665 0x1b44584882316dd) (w 0x9d2224caab0dbe 0x227412e852507a6 0x1da418c800b0fae 0x35d4199832b0256)) (q (w 0xf4e183887319aa 0xdba225c7651dbd 0x323c541436f84be 0x96c64a864d089f) (w 0x3adc00544518eae 0x29dc287886914c2 0x1f2444a84b114ca 0x6342f585850c8a))) (q (q (w 0x114e69c8ede831b 0xc0e37183030e7d 0x1a72234c4d70cf9 0x1a84799446f9816) (w 0x2a23ac7950c8a 0xfca23cc8c9169a 0x20c20e8f4118ae 0x2464273858506b6)) (q (w 0x3164370846e8907 0x36c45f7837c8913 0x6c043437d8e06 0x56c0ce8464892b) (w 0x12661188bba892f 0x190416683bf0051 0x674672846509e6 0x191405285890f6e)))) (q (q (q (w 0x125e0528496859b 0x1fba194c0870651 0x12ac58c871305c2 0x15f419084750d42) (w 0xb8632287950a0e 0x119224dc22f07c1 0x2960ce80a50512 0x9da0cec25d010d)) (q (w 0x135c2324435886a 0x8241838db11936 0x1b8c737449d8e06 0x1ba421744a18482) (w 0x3c9c747864515ea 0x7fc30a442f860e 0x196c4bf8775098a 0x2e344ed89dd13ca))) (q (q (w 0x1a5a251c9e113b2 0x2a252c6ed0482 0x12c601d84a780ee 0xa9e15382ad1061) (w 0xaac49e8c9d0199 0x1f4180883104f6 0xaae52289e0819b 0x1e0c2518c0b0919)) (q (w 0xab682989bb13c6 0x276c4f2803312c5 0x3a8a019c79913c2 0x265c6de82e50292) (w 0x128c0f081f51816 0x17cc26287830c2a 0x27644ed89e513c6 0x344c4dd82ab0fba))))) (q (q (q (q (w 0xab64f09053055a 0x12ce4ee800113bd 0xab601989bb055a 0x3e07d8517001d) (w 0x9d2149c2932085 0x38442a344bb9816 0x1fcc3fa87671df2 0xe1c3e644c18f2a)) (q (w 0x1044232864d078a 0xf163ca84471602 0x302c184807d1061 0x185426384cd928e) (w 0xf144f485d30eea 0x48419c800113be 0x133e15682ab13b6 0x133c10383390999))) (q (q (w 0x1192156c29b055a 0x1e54223816f0822 0xd7c07882848823 0xf8c0118be50a36) (w 0x39a142c5d3158e 0x129c41842ad855a 0xb9431d82f7086a 0x1336605895f0236)) (q (w 0x189a156c2ad13b9 0xab44ec44cf896e 0x1f043a442ad93c2 0xd763c18e4f06ba) (w 0x258460581611a15 0x2b9c3e488290956 0x137e322858913d2 0xab402c89df01ce)))) (q (q (q (w 0x129c0bd44f1a0a6 0x162408d822310ca 0x329468c83a6894f 0x3c46058a6b07c6) (w 0x17846cd8917101a 0x278c6a5897f16c2 0x246425387bf0ade 0x191427890531376)) (q (w 0x1644ef80e7055a 0x329434d44f1855a 0xe9c07883e30da6 0x302c2f08d9b101a) (w 0x246426f84a71302 0x19142b789bb12ca 0x27d45b0891714d6 0x302c05744a78b7e))) (q (q (w 0x16241dd800b0d42 0x129c1af89651232 0x1e6427884d10b7e 0x27744ed9053055a) (w 0xf161e289e8815f 0x3032253c339015e 0x1dac2708f0908fe 0xa24234847508ca)) (q (w 0x191419c80af0b12 0x39c25387bf055a 0x2be156805913be 0x2772144c89510ed) (w 0x3962057c9d9015e 0xe5411082ad85fe 0x7a430a446994fe 0x265c262865b12fe)))))) (q (q (q (q (q (w 0x362423489e113ca 0x1dd44dd80af13d2 0x129e4ed81210556 0x1d3c3a483230f8d) (w 0x102c22180310d56 0x133c30e889f093e 0x174c26282bf05d6 0x29ac56389e113ca)) (q (w 0x2fd448a88eb122e 0x1e0c3cd891f11be 0x41c64940318eea 0xc60188002857f) (w 0x1f741d98195132d 0xc44f1419592fe 0xc15f819513b6 0xaac05784a71376))) (q (q (w 0xbcc1e840318066 0xefc10783d905fe 0xf6c36789e8832b 0xf4420189e887a3) (w 0xf460578031060e 0xc36082bf12fd 0x278c4ed830714fe 0xf4405780310556)) (q (w 0xcfc20889e88557 0x195c26043d192c6 0xc0c52e4403877e 0x274c30b84b50982) (w 0x7ec65844119bc2 0x10440f0820303de 0x2d8448f88df12c6 0x278c20189d50fba)))) (q (q (q (w 0xaac3cc85ad07a2 0x27844ed80af0062 0xaae1bb89e88063 0xf821bbc49713a9) (w 0xf46114838d055a 0xd743a48dad09fd 0x2e42f081f702be 0x251c4bf8b2b00be)) (q (w 0x2fdc3c1877513ca 0x23ac48b8ac71242 0x2d8448e890b122a 0xaac1e889e312c6) (w 0x125c4dd83770932 0x2bc01884970436 0x2944ea415f93b6 0x9d20fbc0af0062))) (q (q (w 0x11140f582cf092a 0xe2c11f849907b6 0x2bc183800307a2 0x19140af8af503ee) (w 0xc64ee80af0062 0x2057c2211721 0x277401889df0536 0xbcc52e86e68063)) (q (w 0x24ca0afca7f05fe 0x7de2c68ce3187e 0x334210dc56b13c1 0xb1c5da42ab8646) (w 0x302c418806f00fe 0x1e54635858d0106 0x27a4829803101ce 0xe9c00a8d4e80df))))) (q (q (q (q (w 0x25fc5f281ed1b36 0x132c4a3821f1a96 0x17cc3398679091e 0x237c48b8a6b13c2) (w 0x31ac0f087bf123e 0x1bc073821b0866 0x1dd43cd90530062 0x279200ac1210436)) (q (w 0x5600a9053078a 0x5141f982430015 0x352c41d406f8296 0x1bc0bb80f10236) (w 0x39c3df80830b1a 0x543df89e10be6 0x276410d90530062 0x2a2403c83ca802b))) (q (q (w 0x1e540638149136a 0x1bc0bc40798b1a 0x277a063c0830b1a 0x73200ac001002a) (w 0xfca0c6c031031a 0x7360418c0b169a 0x414c00a803112c6 0xf8c3b684dc8647)) (q (w 0xd76369869d0d2e 0x2a191c3450645 0x246408f816115d2 0x5860378176823f) (w 0x25940418c6b023e 0x16fc82980310b0a 0x63200ac0150646 0x47e82980310422)))) (q (q (q (w 0x17fc2f784f508c9 0x8463228ea70b0a 0xfbc22682a70ddd 0xc8e6058c0d0d2e) (w 0x56000801513bd 0x46c0b04377949a 0xc440980830b1a 0x37b41ad4161a0a6)) (q (w 0x1aa411b84eb01a2 0x163403c80c700de 0xddc0b088130106 0xa0a037d0530062) (w 0x174c5638a6b184a 0x1be2df806e80f3 0xcc2063c1cd01cd 0xac448486a91b46))) (q (q (w 0xa3c6a688ff0c26 0x1e54605830310a2 0x3a9c10884e70b0a 0x31a068c4830c8a) (w 0x31e037803120a6 0x47c06380d103c5 0x54829803100de 0x1be26680e6802b)) (q (w 0x1ba063c2f71061 0x265a037c37720a6 0x92430b862303be 0xcac078834f06a2) (w 0x12c12c8319065e 0xfcc023830906a6 0x27844ef807f1062 0x1bc0738c0b0106))))))) (q (q (w 0x54829803106ee 0x277400a873313b2 0x1fc02783f2802b 0x20c11081f6809f) (w 0x328c30b825a80df 0x265c15f81e913d2 0x1bc10d897f13c2 0x1aec041858d15ba)) (w 0x1e0c018801513ca 0x278c4f286bb0966 0x16424b89de80df 0x1664ea801500de)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,12953264180),(4,9408960995957830828192),(6,139102516093015),(7,67963434172373460693781134889156255765),(10,9408875422067284975656),(11,4686035998006323879967),(12,7464404635824395861757095815282751),(14,16711688345),(16,1135024214354395208),(17,116561655931021),(20,7121222422059109458053),(21,14363033724),(24,9408875422067821846568),(25,8855446078258771329145),(26,16711852185),(27,1139548158973821085),(28,16174981321),(29,84121834545192),(36,14295441480),(39,1035937326709145640),(40,123709353599129),(42,99135754550050072937701446),(43,12952436760),(44,631421964071177921502590181416),(45,60450976998723864119123999),(46,1139547609486663704),(48,86869942214751),(50,106113543675944),(51,16711876734),(52,79723788034088),(53,8892303531561723240583),(54,534855084593347402509719765124),(56,110510113611816),(57,7231862353554964619397),(58,79723788017704),(59,84121834528808),(60,1032479775975951629076266450964),(61,110510113595432),(62,84122371432488),(63,91270472073256),(64,110510650499112),(65,110511187370024),(66,140203907670209),(68,1085498365973160112),(69,9408924972110023557313),(70,16979255381),(71,1148550411634532528),(72,15089778950056423038980),(74,517283698603256940415338371092176792264774),(76,72845344589573134576918664),(78,6653432566578523140756518742859846),(80,1148550411634532559),(81,72846488364282292471103628),(82,77077507516134643362963609),(83,515044717463179285298995593348),(85,2140029502325107515398),(86,1013416030842953887),(87,7969862720892540354693),(88,2163977251044033984646576214705994504262269571654343835680),(89,1843241),(92,309521583664707542089382207513),(93,609136323133382041685091147919),(96,549707643026093256057979797638),(97,2535603292888472269315779217039385),(98,2576175539736601690325922725101645),(99,1085463728470687784),(100,7932969233844632977544),(102,6383294112315571576872),(105,62870599701049876713406504),(108,9408960997607634895005),(109,1008893188150665249),(110,16711852118),(111,1008892088639037473),(115,105563317805121),(117,85770296336469),(118,2292184663456931943283924251574304),(121,990912328974688415),(122,1842018978516606982),(123,1121517267991568585),(124,63140865380786217730234581425758191620),(126,1008889889078911009),(127,4685909891720541683777),(129,1148557009912447198),(130,16980295801),(133,8302012231949135372341),(135,84122639949876),(137,972861090852438040),(138,972894630990553235),(139,117107988783156),(141,86321931657268),(144,15436030071),(145,117108257234996),(146,631423776611140964169152503860),(147,8043753310768690602117),(148,117108525670452),(149,117107988668468),(150,14020088513051010891868),(152,7822122130718134927413),(154,140204712763580),(156,1139531664957341856),(157,60452120723882431667167285),(158,37480131907821365579317276),(159,972895730904850567),(160,959364588171845684),(163,716156463324733575),(171,314474553079777631738218061849),(172,17281931571694787265271481241279078423),(173,1148549861811642583),(174,12544222867120810532889),(175,9408852893621439111208),(177,38386973837479377619034144),(178,136899399237656),(179,1148557008704299215),(180,874017103607259134218628964361),(182,1013416031782568089),(183,9408875425917187055816),(185,9408879927867479810249),(190,9408852906269715513494),(191,111225344864159682557190192),(194,716158662683582613),(196,968376734893375635),(198,5172640919135090053105432797323304),(199,9076811512392852299977),(200,959382182840967301),(201,74357424381469331744473255),(202,77076142290409213431021608),(204,12544348970109601751108),(205,132506654974153),(206,495228912380657396922425835560),(207,7822320292946741272648),(208,3925102673373073479327319482048721845156577310),(209,309511609325593316669022961676),(210,76171403447234030657413276),(211,954846692007116853),(212,435803256654214220941869826184),(214,9371648620262064889941),(217,631416521285304317371212767284),(220,544756488549490769625015885969),(223,38388007003775639711555615),(224,65289927318514504312086568),(225,14093884498192760496175),(226,35062427847049946270531604),(229,13872523567109692366921),(231,61149640132426197591361095449895837744),(232,76775645023134608787054738),(236,114852565035850290759737397),(237,14295834777),(238,4665503919507254166315983365726358),(242,1148550409084174511),(245,954848893111279751),(246,1711436583985127484),(248,2576175540341064555076347834392593),(252,4501397413886855389213),(254,38387158345452511361024053),(256,4685864854623078293529),(260,1148550411634614491),(269,123153423212629),(270,1139534413736173620),(275,115457101795697490986917919),(278,1139534415212847257),(281,8191327264457342091428),(286,12544308441011423191108),(287,95118829191208),(288,11611185192),(289,90718635196456),(290,76473450416678704055296052),(291,11074052136),(293,11611185204),(294,107764019208325),(295,11074052148),(296,75263749797780328735481897),(298,487303126885849985666127102890798314111020),(299,131954818097257),(300,702640713217089569),(301,1148557008100319425),(302,96218475716648),(303,127005338427432),(304,127004801294376),(305,76171182140342291471171636),(306,900803494868099159),(308,7933005284085014405160),(309,138001326964788),(310,97317987590184),(311,91820295004200),(312,97317987360808),(313,77078245480461088486539436),(314,792724804889280552),(315,96768164659240),(316,14093884498192559169583),(317,96768164429864),(318,12986944723789791436832),(319,4353868498393769435161),(320,38387564173822132971020313),(322,4650048415742175479030548151321317002521018453),(324,9408979023552627589326),(325,8376949640860924514815124446044242),(328,9408879932815282159817),(329,13577312602188096708653),(330,38388007003778938716274776),(331,32946549349754469469339697),(333,126457259958377),(334,2292184664666116030829683314130976),(336,136905774579814),(338,314465183129840303072923033622),(339,130303738839080),(340,136902150586440),(341,12544222867120810598453),(342,9408708775685926420520),(343,549711874229559411913618800788),(345,140203706245335),(346,1022572628441514911766288195663),(348,108203214755541697383768111),(349,7748791630851748451635522590867503),(350,9408924972109150609448),(351,37783396443445744883900445),(352,1080973871396167761),(353,77077544414125840653402246),(354,111225640025578960065405001),(356,77078356160951922378768573),(357,126035128867282862048190532),(358,631421964108130008129930272921),(359,126456656355462),(362,999917878961823879),(363,106393736979080302799061080),(364,131402243891334),(368,631418941572175005576693555252),(369,2576175540340142186356811485421599),(370,783716505653289012),(371,959377231817392261),(373,940937193163751225972681711689),(374,8377363106487111451338147499655208),(375,968391028141760564),(376,136903762026520),(377,106114751782952),(378,97318524297256),(379,132503030849576),(380,37783064352511172675223568),(381,42207857213995476752897974104795373703),(382,72845455265533977341075592),(383,106114751766568),(384,97318390079528),(386,106114751537192),(387,132504104607784),(388,132503030603816),(389,8892235975917911023656),(390,9298019304593834606645),(391,106393626158978431892250704),(392,983142),(395,968391031362994228),(396,12550823988),(397,12013690932),(399,5172583969359257645680422563233926),(400,9076811516241478590662),(401,76171182090809844877918248),(403,8377363106487111451338147499679784),(404,4056917727916329240637715317293096),(405,103366039732276),(406,103366039601204),(407,97867541938228),(409,103365100077108),(420,136896043286552),(421,8191291231262276173935),(422,1148538315798208669),(425,132503634845736),(426,347129890012435997538920275168498919571612),(427,4686013488806427811913),(428,4237628892841830226480252541472067797706653756),(429,7969930299079226761256),(430,841856052278603473622173130804),(432,9408965514402811355295),(433,1819487788119474205),(435,959372834038513704),(436,1085457679881642024),(439,9076883578784056729640),(440,63473212974270073294717581424647970846),(442,8301994206003068969000),(446,1148555909863891152),(447,127007888285736),(448,132506655056079),(449,139103389196489),(450,103916399468596),(451,139100906020916),(452,8302025744948517314766),(453,106115557072948),(454,106115556941876),(455,41875225674211459761850737610986848392),(457,1139516821416157343),(459,103915459944500),(460,106694750809236017345388566),(461,139100905775156),(462,2271904729128305565936462770585606),(463,76171514195253017483747380),(465,534836343918515799165768106014),(467,1711436585126035516),(468,1085486271211053192),(469,97866803617844),(472,2576175541247426891916886722117661),(473,106115690905630),(474,74770079350823),(475,58337201659966613343051918),(476,1121513415471693864),(477,846760851511083048),(480,140200551743647),(483,81373725884456),(486,314474552489441284032781615133),(488,9408852893621438283816),(489,626470505592093525036348375080),(500,14093884494344469569567),(501,972895731307323525),(505,1035918083376594984),(508,77078356093388579098533984),(509,119860593467525),(511,9335137974920638832680),(516,106389051208817216156344337),(521,54504960150234700260387877024921362500),(523,56497321827628463581024879284966293510),(530,309521885637935051961304064025),(532,1148557009912316124),(533,9408708777334387671080),(535,77077913344504265040207912),(536,38387564200847579160322073),(538,6862981519123384008744),(539,9408924963863753515184),(544,111225344864155832655675433),(546,77076142290418558675877928),(547,1148557009375387855),(548,1139543212379766977),(549,139105067212964),(551,1148557007966126286),(552,1148557007630540993),(553,139104395690148),(558,224306412503116),(560,4685864854623413854237),(564,9408978994411005485096),(565,131954817900625),(566,14094316844858378952807),(567,129755525840936),(570,631418941572179510276503748808),(571,524947030216791854562606645380),(572,8892344071655152361618),(574,1139516821348810804),(580,72845824371577529225871400),(582,1139500876215558196),(584,63477289743554284053985877395667230728),(585,14093884498194371043399),(588,1148541612990799924),(589,1013416031648350361),(590,9408924972110761697320),(591,8052958439684968077836288243703814),(592,132506654711848),(593,4868332966094448754092223679610984),(594,139103388934184),(596,9076770979996205965462),(598,126457260597391),(600,84122438541352),(601,117661972242536),(605,792724803009544232),(606,16710795288),(608,77077507502624395243356350),(614,1085453832127152168),(618,1148550409083945012),(620,8302007728900203356305),(621,32071195498580538706124423652719689816),(625,14093884491595690663998),(626,85767611654165),(628,812122821726039217393512292420),(635,1080987069898621072),(636,314473344264638476052802560022),(637,56495151379512290357000186244283047956),(639,6896306495139223013308140112478214),(641,309520676712101926535529283616),(648,9076816011044274528403),(653,12544200349672429617172),(656,35062427820024499074736153),(657,9335174030110567899349),(667,12617996333166656798742),(668,127007083233413),(669,12618126937555850543126),(670,108313439240333),(671,77078245444445487419154622),(676,999917878962077846),(677,127008023060646),(679,123709488275657),(696,4868332962466785702914012541493383),(704,1013416030843027613),(711,1139543211641413806),(724,8191345248066774179987),(735,12885893145),(736,9408947487359112798260),(741,945889557857643573877366472783),(750,65289410746611903988179080),(751,9335137985368415305780),(755,1148544913740849359),(761,138552692973661),(762,1139531116677685405),(763,123709353959577),(766,1135023664799686749),(768,139103321989277),(772,139103053660317),(773,1135030266232471759),(775,1135030266232471708),(778,2454463750953809599533818548191264),(791,4685900878472496381983),(793,1117009262330716185),(796,29017724957496355706208286),(813,116558702321757),(815,130857387475110),(817,14093884498193632993367),(832,14295277620),(833,1085491219684565152),(834,1013428127953821748),(837,7121298999746992775313),(838,999917878962077875),(848,9408852906269715611783),(849,16980295892),(850,309514329519480530407497375761),(857,4575283464424686755886),(859,4685981958111478079561),(860,774709306331340932),(871,140204712665279),(878,68626567915889585532600269657413828630),(883,1013416031782551709),(885,103367843513966311968006217),(895,106389641527147773028442129),(905,1148541613930717359),(908,5172623587974540044265836049186988),(910,1017930077441392789),(913,63474551769297054193658676232479154225),(917,63145794036039534116643755205296193581),(920,123709420413013),(922,117661972242528),(928,2576165634402566604937207688192029),(929,69823399128566814393819289),(932,36573843412016810471006228),(934,1720444882952634419),(937,309512818362206001125912772628),(939,1148557007630491841),(941,1112505669616173108),(952,107763146588212),(967,279805582297442755326731616278),(976,16711868569),(983,66498779238544706425299091),(998,140204713058492),(1005,172883050861806457100675712488001159561236),(1007,8377635460247557398709697350615090),(1008,106389051217824415410790417),(1012,1720444884026638398),(1013,9408947495606255362220),(1021,9408965512752537133215),(1023,216055242866692),(1025,106390084249003342296588320),(1028,224851335888900),(1029,1035942826683719814),(1031,2393564521407059343750802237300767),(1033,105563317805080),(1034,14020097521899533074524),(1035,69823509836049005923197063),(1036,124255820685381),(1038,67103463518287554891948182),(1044,9408852906269715587232),(1046,132506654711860),(1047,139100100599860),(1048,96768030212136),(1049,76171182090801048517583012),(1050,139653412757623),(1051,3350811),(1054,3547423),(1056,135802303709236),(1057,3252517),(1058,37783101318059662709833774),(1060,3252519),(1063,1148557008704381135),(1064,132504910110884),(1065,72846082639502610860867720),(1067,216060075294796),(1070,139104396042404),(1072,4990022472863264961729953019347078),(1077,3547445),(1081,139101174472756),(1083,1148557009710989532),(1084,123709085523984),(1087,8117414155484079988869),(1090,3252549),(1091,106389936675054051691593757),(1092,3252551),(1094,57429843203459589640183950),(1095,2039910),(1098,139103322218702),(1099,7261516148468168042114743429423177),(1100,7969952822025031721012),(1101,1148557009375518913),(1103,217709342736460),(1104,69521204585161854402232454),(1105,9076838540038265684103),(1106,314474552710815725917550682143),(1107,36574286151890077655572502),(1109,111225861386504544165945392),(1110,1148557006959288372),(1113,9076816018191838306482),(1116,124807187431476),(1117,812122821762932697843678519313),(1121,3514711),(1122,124258303909940),(1127,9187469457737461080260),(1129,103366958002694580072947734),(1130,132507124900045),(1135,3514721),(1136,8855504620655411175476),(1138,140204712886445),(1140,959350843269857414),(1141,3383655),(1143,3481959),(1144,117108257235078),(1146,136897721409647),(1147,871543943390394558302225358921),(1148,1783478785128718412),(1149,720660062145798165),(1150,8892344072204908544136),(1155,2576175539736601708340871393149008),(1157,3481969),(1159,34156250045217882449068076),(1160,2353039319605706712966174352154692),(1164,1148541614467260563),(1169,9408974489714014150812),(1170,139642339319839),(1172,1135039062661013700),(1173,12618117933655130808342),(1176,103915527053364),(1178,9371905340287721914396),(1186,279805582297411222430007156758),(1193,9408812373322709434566),(1199,90170222338100),(1213,2576158208878172437911143644332064),(1214,121510330744989),(1231,1144031963700273247),(1238,972894630654926900),(1243,309521584181288440345229762577),(1245,1080990367828877417),(1247,139104396001349),(1248,986407079945412756),(1249,106114818875444),(1250,9187437903399185727636),(1252,8523364146484884848772),(1253,1135030266232430748),(1254,279805582297442758076450619465),(1255,1148557008704340161),(1256,2576175539736011340464121482543136),(1258,10201538613),(1259,8855446084306689687696),(1283,1080990367828746281),(1287,990909029500002437),(1294,139104932798665),(1295,126458199482487),(1296,990909030103818292),(1304,1139543209829449888),(1314,954873080286290009),(1315,103366958043230825345597513),(1316,1711436585125765173),(1317,1013428677710028948),(1318,131956831363177),(1319,1008923978503233625),(1320,103367843446410118131081241),(1321,1085473624679514164),(1322,12885336089),(1323,14093884498194169839678),(1326,140200686117036),(1327,1144019321397559454),(1330,9408979007059281985743),(1331,3383639),(1332,37782363340203724858834988),(1333,3416445),(1334,37782510954694210417598493),(1337,14093884498193834369086),(1338,15385147571205036466236),(1340,139105000104156),(1342,1040455223679312073),(1343,1148524019664003225),(1345,140204713017564),(1346,8855473099851636269140),(1350,3383679),(1351,314474553079777631738687561757),(1352,14056991008397483294782),(1354,8523395679932774604932),(1355,87421443301508),(1357,106389051190797869844267039),(1358,132504104460445),(1359,8302007698110253547656),(1360,106115691282591),(1361,7969862721992052097160),(1363,977347095474798616),(1366,140204712886460),(1367,2576175540340363448195508410384416),(1368,287233222348656069942127542292),(1369,63140905975324750946952262498361131036),(1373,314474553079750605192651513876),(1374,3137889),(1375,14130642861308324216864),(1376,963883583378350217),(1378,1769592),(1379,3416405),(1380,725165861937610782),(1382,9076798001594171441305),(1383,2393564522011669832017055712854048),(1384,106390084249003342497554457),(1387,3449173),(1389,1108016365720846471),(1390,7969961819875954598024),(1391,968391028141875336),(1392,871547570758171728896317431833),(1394,106390158035979637335777305),(1399,106390158035981836896297033),(1401,954848891298914397),(1403,2576175538829538359203331123642448),(1407,999917878961578119),(1410,72845455346594921403482248),(1413,314473344264683517546634403869),(1414,14020088513049064284205),(1415,3320765255823988736044),(1416,16711876823),(1417,972887478728573000),(1418,103364630306868),(1419,117110606028852),(1420,117107988676660),(1421,968384434159108228),(1422,12986944727638752878617),(1423,309521886338924840862033125405),(1424,1139548159443738676),(1425,1148524019664019609),(1426,990910129816936500),(1427,4132561606655657492524),(1429,85772108210197),(1431,1139531664621707438),(1432,9335025395928627650713),(1433,972890232944377992),(1434,1017930623573082164),(1435,14094388902452416749655),(1436,12885893161),(1437,29319661241973535297241117),(1438,3514709),(1440,106389641527147773028409361),(1443,1148557008704118973),(1444,3449209),(1445,56494725339962520523142921374530584580),(1446,1013428127148482695),(1447,8322211925),(1449,74357461301979076927676551),(1450,9335052421375286984858),(1451,139104396099760),(1453,17114800344),(1454,113643639274794003492175945),(1455,2352999702804366491168061698736148),(1456,1693419987257696329),(1459,106115557081140),(1460,1139528367697231896),(1462,103363288014900),(1464,968358042658717828),(1465,118207768879236),(1466,968391031027605556),(1470,37783396443447944108728380),(1471,14020097521897922011165),(1473,63140865388213858150558444841800679468),(1475,314474553374930035568724746310),(1477,15168315597),(1478,116561655111769),(1479,86321931657350),(1481,1711436585126027349),(1482,136905708183753),(1484,3449175),(1485,3137879),(1486,2576168111189302633407583976308806),(1487,3449161),(1488,2109610786955935926285395390889992),(1489,2109610786955935926285395525107720),(1490,2109610787560398836092710112460808),(1491,1148557009711120606),(1492,126455515504777),(1495,3320792278522472734724),(1496,1135039062660972740),(1498,139100905914420),(1500,14093884496543895789647),(1503,2535603292888472287334577115463712),(1504,977398229745565748),(1505,15436013655),(1508,139103389196452),(1509,9335160511064274591891),(1512,93093376058321316285399060),(1513,16710893592),(1514,106390158108042179712901137),(1515,15168208933),(1516,75564874335441878003196051),(1517,102762273731957281459183645),(1518,2040039),(1519,841867537073921337796724432978),(1520,14020097521899197399100),(1521,2535588435190149223542019976560672),(1524,106389641527147772021833753),(1526,2535603292888472296343975930331168),(1528,240188780772721991279255486486),(1529,140204578291884),(1530,3514697),(1532,106114684543133),(1533,13872496542763149090889),(1534,126035128930331057606770765),(1535,15348632374980956061728),(1536,16711950537),(1537,559598468327831592215935361044),(1539,4132561614353581309996),(1541,11073388584),(1542,124257967702056),(1543,7261830582517546880698291272876055),(1545,16644571177),(1548,99136086609449551411879961),(1549,103364026220596),(1550,16711753752),(1551,812122821762973238486863757380),(1552,8523368657784918974599),(1555,2292179711696774792755625400336416),(1557,2352999700990719471290941993885716),(1558,1139547609151111280),(1559,1040455223410417817),(1560,2040023),(1561,3481929),(1563,139098758209588),(1564,1139548159443697837),(1565,1139547611097366728),(1567,972865490711109768),(1568,106390084249006641569308697),(1569,314466089824209518745889587232),(1570,1148557009711120574),(1571,12618144956902162473030),(1572,85768417288277),(1573,86867257270295),(1578,16711868629),(1579,108312969494662),(1580,119861063303365),(1583,240188780625143531241661005846),(1587,9408947493956987871391),(1589,968384431541919796),(1590,136905708183705),(1592,4868332964281059952614886513688712),(1594,16711753881),(1595,7969709598505209872532),(1596,38388006895680449608409117),(1598,127007888842916),(1600,9335025395928023670917),(1601,65289927318511755197464628),(1605,124807187562548),(1608,972895731307806868),(1610,139103053717710),(1613,132507124736176),(1614,113260906135695),(1615,103367843513964111937658905),(1617,299617156656100326264434589725),(1618,124805576818740),(1620,8302007723402242588808),(1621,136905708282069),(1622,972895731307413637),(1623,66497856833787026402869393),(1625,2089209),(1626,2039934),(1627,16711950551),(1628,631419243840446817494164095028),(1629,954846692007223385),(1630,103064763441275221303656456),(1631,9372026980363044241609),(1632,954868682239672373),(1634,106115557081245),(1635,9224493539271373480023),(1636,314474552489441284032781590545),(1637,386275075690429627804764799041),(1638,1032312),(1639,972869339471618183),(1640,1531277205459083284),(1641,968361341596360756),(1642,959370085729984564),(1645,14020088513048594522141),(1646,959372834509135924),(1647,1139543209829204127),(1650,8523395679932774555780),(1653,106113543577652),(1654,106115489849489),(1656,8302016736648811298949),(1658,38388007003775639376035900),(1660,1121506265894813760),(1662,1085498367181136048),(1663,1139542110049198132),(1665,7969961819875954598036),(1666,76473782476075430529114247),(1667,75564874335441879278280861),(1668,38388007003775639510253630),(1673,138552693170293),(1674,66498779337639290651852852),(1677,10201538601),(1678,1139532216055480524),(1681,1108012517093875847),(1682,1130522268021588116),(1687,1013416030843011231),(1688,314470925933343368481358725158),(1691,139101174472878),(1695,9113664467040757555333),(1696,1139548158973976733),(1697,66498779337642040034902068),(1698,959364588171894836),(1699,1139516821416157327),(1700,16711950489),(1701,138548934615101),(1707,968391031362986036),(1718,85768416796697),(1719,1837530776884428881),(1721,106389051190796770332639261),(1722,135802303840308),(1723,5608481308422950846488),(1724,139102516387892),(1725,132506319167540),(1726,86321663098932),(1727,4575283472122610548780),(1728,2576175540340474259280834415018016),(1729,106390158035981287140532256),(1730,4990007617582904262690735348285575),(1732,1148557007630377119),(1733,137999716352052),(1735,9408812373322977894601),(1737,106389641527145573804253216),(1739,869283249304879120),(1740,116009483796532),(1742,14020088509750529458235),(1744,9408965508355497582782),(1746,135800693096500),(1748,14020088509750529368109),(1750,108203214755541699262603271),(1751,106390158035981836895903773),(1756,9408924972110828986569),(1757,990910129816895557),(1758,122609975935006),(1760,7748752016770491319457928652120096),(1763,10201538625),(1764,139104798777564),(1767,132505782591689),(1769,1837521980522930254),(1772,2576175539736011340464119670374431),(1774,1824027674583752780),(1775,1783495277937418316),(1778,408557995290635720941457809428),(1780,1139508572796952628),(1784,138548934582325),(1785,9298167940976811319452),(1793,1148557009375371469),(1795,62870636590033325060661384),(1797,1148538315999994054),(1801,106389641527148872808988745),(1802,13909281932424078098464),(1803,16711852233),(1813,13872496543862660702281),(1817,13154680941),(1818,1085491219885859022),(1819,140204444491929),(1820,1013431426824708302),(1821,2393564522011669832017055712542742),(1823,2535600813381616266737337235669021),(1828,299617157098894243277373513760),(1830,972864940955279495),(1832,14093884491596093440062),(1834,2292184663456931934276724996833312),(1839,106692315812004387575529560),(1842,16577495204),(1847,15839584420),(1853,106113543676049),(1854,1148557007496159389),(1859,16711868617),(1860,1148539963723473053),(1865,1126035162276708530),(1872,1148550411030347951),(1878,1148544913740783817),(1880,1148555360108077278),(1881,1148536116774953113),(1887,1139543211641413789),(1894,129756667912356),(1897,972894631594926228),(1898,9408879927867479834831),(1900,9076798002144061571207),(1903,139104396001444),(1908,1139528917520589001),(1909,74357129229057803783684231),(1910,1139528917520195737),(1914,12987449133546267705432),(1917,8302034753247350628505),(1933,1071983719337238694),(1935,1135039063399170237),(1936,9076798003793396162695),(1937,314470019017617729175188652064),(1938,9187487472685860585624),(1939,1148550410023805104),(1944,106389051208817217095589917),(1955,140204713058524),(1973,61147063979169079650284075099575926860),(1977,10201079861),(1978,1842018980395655174),(1980,123709689569481),(1981,1080990362527146057),(1989,106389051217824415410806801),(1990,131957436235919),(1993,2292169806060655839924442538180616),(2000,1148557009174192318),(2005,559598469213288835045818826837),(2010,7121289985950399848601),(2014,16711950549),(2029,8301994206003069091976),(2032,711654512695975969),(2034,17046642807),(2036,16644751479),(2040,7464233777429770646554098381996108),(2042,2576168111189302646921681460396064),(2052,1035941177416278183),(2060,2576168111189302646918382388240409),(2061,106390158035981836896362576),(2062,7969952812676565639318),(2071,14093884498193834369118),(2072,13577312605488242360365),(2075,933444573054567718107344601165),(2082,74357129229057799958372487),(2088,9408965504507206557855),(2089,12885893173),(2096,725163654659670032),(2107,139100905013276),(2112,12886147193),(2113,140203907670182),(2114,990898029350322228),(2119,869298092913967134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5c0ad813508c9 0x34652684b280df 0x1a2a08fc47f0d29 0x21cc0374161860a) (w 0x2c6c6c7895280df 0x2314191876f07de 0x322c58a832b181a 0x20c20e6cc0b071a)) (q (w 0x251a0f1c3050102 0x258c48f88df1682 0xd7c1ae41f78bfa 0x78c0fb89e08423) (w 0x2794605806f039a 0x5402c80030062 0x86c3ba81210f36 0x6561c68194839b))) (q (q (w 0x47a0e6ca4d0399 0x1d94232867f090a 0x56c1aa81a51ef2 0xf443228585031a) (w 0x1640188795039a 0x1664ee80d1002a 0x8a41ef82f30dcd 0x119432687ea81a3)) (q (w 0xc1c79383a90482 0x20c2c688310f2a 0x164183803112c6 0x37c46f2411f802a) (w 0x20c53f883109ca 0x56e4b189e10be6 0x47c4ef8b4f011a 0x5402c83070062)))) (q (q (q (w 0x1c4133411f8436 0xc1c0f2883104ee 0x47e19f811e831b 0xc408f842f0e61) (w 0x47e4ee801500b2 0x167c117885311f9 0x10ac0c641a58106 0x8d20c6c30707b6)) (q (w 0x33f423284eb0ca2 0x1c2c7508c9b0e7a 0x3c9c26a8b671246 0x6341c688730006) (w 0x5402c811f060e 0x109c16c40158062 0xc664e86b10d6a 0x272202cc2570965))) (q (q (w 0x98420d826907ea 0x91c29c411f8a96 0xa342868bcb0016 0x1a3c1c184a508ca) (w 0x6362a5825f04c2 0x382c0b98b3308c9 0x5ce20d80830b1a 0x33c428788170015)) (q (w 0x29f420d829102fa 0x382c6e7417d8b0a 0x1c0c78d858d0e86 0x7366dc876b0836) (w 0x1d941be85e71c69 0x79610486451d62 0x1bc416e81e91ca9 0xf6c4bf865b132e))))) (q (q (q (q (w 0x36243678b471f42 0xcc4f484c508d2 0x544f289db04ae 0x28b20fbc21b20a6) (w 0x414c00a81f707f2 0x33141568a7e83ef 0x8a611080150e22 0x1fe429f854502f1)) (q (w 0xf6417f827117e6 0x397c1428e328493 0x90406682d711b2 0x1efc10d8a5d077e) (w 0x922133c2210ba6 0x1ac4357825f198a 0x99c11482210f26 0xcc15f897f0d1e))) (q (q (w 0x414c00a89e504ae 0x7de4f081f70436 0x4d432686090c19 0x59c5a3825b139e) (w 0x7dc0b989d4826b 0x2d3c4ef4167802a 0x2b3a114c16703ef 0xc14200894703e6)) (q (w 0x926311827b0d6a 0x7cc5af88fb1c75 0x96e31184fd0996 0x251c0b080cd14b9) (w 0x92412f8cc504b6 0x13f43ba8793037a 0x2f6400540cd8442 0x107c5f9828d198a)))) (q (q (q (w 0x1ad417f82f3048e 0x1a3c3c9827b00fe 0xc7429c800a837b 0x9b45f9828d1a0e) (w 0x97c66283d905fe 0xecc4cb81bd04c2 0x20c3ee8221019a 0x78c4a340cd8d1e)) (q (w 0x1d4c46c82390dfe 0x13946f8897f00f2 0x279402c85d3019a 0x1e644f08fe913be) (w 0x86c8298775002a 0x275411487bf02ce 0x5ec0a184b0819b 0xacc05084648287))) (q (q (w 0x56c04540a18e06 0x326c05089e9067e 0x33418387031136 0x28610d9053002a) (w 0x275424e81730599 0x5482980a10e62 0xa343888ada8143 0x22e418c823f0016)) (q (w 0x37a461b848d0776 0x3363c9839b0236 0x2b1c3478c0b17bd 0x7fc3a5867911b2) (w 0x3344bf865b0946 0x278412b89db098a 0x1dd400a89e913b2 0xcc05089e50436)))))) (q (q (q (q (q (w 0x1a3c756818c819b 0x27a400a80cd0f26 0x1c742408262819b 0x1a3c60586970d32) (w 0x28400a87bf02b7 0x5cc84040cd819a 0xcba066c015019a 0xdbc38e828d0632)) (q (w 0x59e347882d1816 0x2840668793039a 0xcaa066d081002a 0x1a3c60641738632) (w 0x1c403d800a831b 0x25c18080d6837b 0xf8c1654097841a 0x1d9482841cd8da6))) (q (q (w 0x9ea106c79306de 0x8a617b821b84be 0xa9a124c0cd03ed 0x371c377825b8106) (w 0x302c34b86990902 0x2592131c7bf0d1e 0x12042df86ef04b6 0x1a3c60586970d32)) (q (w 0x9243df805904c6 0x33606680a1002a 0x54050879302cd 0xa34288800a8493) (w 0x66c29c836f1d5a 0x1e4c347882d1816 0x54124819b857a 0xcca066c0cd0142)))) (q (q (q (w 0x1a6438e848111c2 0x9263478c0b0d2e 0x96e00a80a1019a 0x33400a813513d1) (w 0x3ab42408952826b 0x302c34b86990646 0x4d43df841b0d1e 0xc1c047413584b6)) (q (w 0x2840668135011f 0x4144f44135802a 0xa9c18d81bc820b 0x1a6424086ef1386) (w 0x1efc3478c0b0d2e 0x284066825b020a 0x3340428135002a 0x213c1444085802a))) (q (q (w 0x56a066c6450f26 0x28404280cd02fa 0x1cc404240cd802a 0x66c0b34085819a) (w 0x28400a80850f26 0xbd416d408593ba 0x1c4412f83c3016a 0x3362408f1e8143)) (q (w 0x21209ac33d0109 0x4d609a80031672 0x346a0bec5c10519 0x304a042c085026a) (w 0x20645c941358006 0x6665358ac70332 0x306a0cdcc8b0e39 0xc64459425b9afa))))) (q (q (q (q (w 0x99e1c6825a84c7 0x6ce32881870365 0x2762134c0571825 0xd946ce426d80ae) (w 0x82446a846484e3 0x1dcc4f442098e06 0x170c232861514ca 0xce45ba8b2508fe)) (q (w 0x276c4cb84c503ea 0x141c4f289e113b2 0x5bc4dd8eb30242 0x2140ed80850b06) (w 0x53e0a78eea8507 0x39e4ec828301cd 0x1d603480750015 0x380c2238d1d10ed))) (q (q (w 0xfac0bd42838f2a 0x1844641800b035e 0x5bc76c83c708fe 0x160c5ba8b250246) (w 0x204c0b7c5070f2a 0x21407382830672 0x12c2a841af93b2 0x16fc0d74285a012)) (q (w 0x352c1ac843c8513 0x2fd44f289e313b6 0x245448f8a6b11d6 0x26ec090879b122e) (w 0x170c4f487730d0a 0x2c6464883e30a56 0x2142be85070d42 0x2464177800a851f)))) (q (q (q (w 0x414c14789650523 0xc842558401174e 0x39c2be84750d42 0x39e04285070f2a) (w 0x160c56681c10859 0x1e5404289d5051f 0x34943f742b181ce 0x12ac4788c1f07c6)) (q (w 0x160c56681c10802 0x27944f089db12c6 0x39c04282b10f2a 0x4843cd891f17ea) (w 0x258a158c9bb0eee 0xac607382b1014a 0xbfc1798a5d0e31 0x402402184ba8567))) (q (q (w 0xfc25d4043885a 0xaf60218551050a 0xc140bf84f70695 0x11401f84bb05ba) (w 0x1e5421185510096 0x1164dd80850a0e 0x39e07382b100ad 0x16fc073417f867e)) (q (w 0x5fc03789e88563 0x45c1e342cb8562 0x10c15e8860859b 0x21428387950566) (w 0xe2c52e8da085af 0x15441998d8b0956 0x2c0a8812b0486 0x1e5416682d7008a))))))) (q (q (q (q (q (q (w 0xb8407381550a0e 0x242c04282b102fe 0x4841658b5d123a 0xac40bf82e113c2) (w 0x7c34a40e7810a 0xb4c39482750da6 0x32945b387f90de2 0x4ac12183331b16)) (q (w 0xaf42a8814d0016 0x141c3ca82b30086 0x7e1df80851376 0x100458c8dbb183d) (w 0x362c3fd8b668087 0x2c09582431a2a 0x272c0218551029a 0x1e54262801f008a))) (q (q (w 0x1bc17089bb0a0e 0x5fc0738195010a 0x242c48f8bf50562 0x4841658b5d123a) (w 0x132467589508087 0x7e04282e1003e 0x53c4e58a210015 0x242c02182cd003e)) (q (w 0x6541658b5d123a 0x141c3ca812101ce 0xac40bf806f05c2 0x7e4ed89e5010a) (w 0x214021c1db12c5 0x2752022c01f067e 0x11418b406f9d66 0x1e5400f857f1db2)))) (q (q (q (w 0x276a00fc0850a0e 0x39e00f80458aea 0x64c5f983d50651 0x1fbc41484d9000e) (w 0x29418f87130982 0x10b4255833913b2 0x141c2a985471db2 0x39c4f08795010a)) (q (w 0x2e9c0b74007803e 0x27842bc857512ce 0x151c76c842d0956 0x1e5404285070aa6) (w 0xa441709080814b 0x154c76c8007014a 0x1e540428507003e 0x27842bc8042800f))) (q (q (w 0x7c04280070a9e 0x1ec1238830800f 0x160c1bf8ce4803f 0x10e4ea8085000e) (w 0x278203dc58319c9 0x14c13a40e78af2 0xd9c4bf414d85ba 0x53e0f78be90bb6)) (q (w 0x8fc19688b91971 0x54666e838d0252 0x397c3698c0b1cdd 0x5444bf85db02ff) (w 0x2141308427029e 0x5460bf8678829f 0x170c2ed8d4312fd 0x13140f7814f02a2))))) (q (q (q (q (w 0x276c4f089e9132e 0x39e04280e70a0e 0x2c0a7c2611145 0x31643dc8e930636) (w 0x302c34785e70d32 0x1e54003804306fe 0x6ba003c0850a0e 0xe44f08045067e)) (q (w 0x2752021c085000e 0x116003830714fe 0x1f41158029014d 0x251c256880b08be) (w 0x160c56681c1051e 0x276c4bf89d5136e 0x27a43ca87eb0242 0x2140038283008a))) (q (q (w 0x278401c808500de 0xa604280070086 0x10e003808f20a5 0x29414440298052) (w 0x21400380390052 0x1c241428274808b 0x1da400587ef00d2 0x337419582350256)) (q (w 0x8fc5298b17088a 0x11418387eb0716 0xe40b785070f2a 0x21401480070506) (w 0xefc1c583da80d3 0x1a402283070fd6 0x11601480070f2a 0x1dc1b4823702f5)))) (q (q (q (w 0x11940058c571382 0x48c76a8ed3078e 0x141c2c18c2116ea 0x23c4094069811e) (w 0x16fc042800700d2 0x1c0148045011e 0x319c416828c80d3 0x1143818069041a)) (q (w 0xa600387950052 0xa400380390535 0x10e0218029810a 0x1a3c416825f02f9) (w 0x1e5401480432106 0xa604280070a0e 0x1fbc3dd8353086d 0x153c28384750e12))) (q (q (w 0xa40f287950afa 0xcf4003c085000e 0x15c59c80068053 0x1e00383470052) (w 0xce44ec845113d1 0x23a40bd4029810a 0x2c94840404395be 0x193423288ad0c06)) (q (w 0x27a404280070ca6 0x87c04c40298052 0x40740938b70808b 0x185c71f897f00d3) (w 0x19144f0864d0ca6 0x1be0428583000e 0x25fc03e812700d9 0x1bc0f981e9128e)))))) (q (q (q (q (q (w 0x258c2ba85830382 0x1f744f08dbd04ae 0x194c32280850a0e 0xa421980070c9a) (w 0x160c034406fa0a6 0x3f8403e804280d3 0x1ba021c58303c2 0x38fc4bf406f867e)) (q (w 0x160c0e08a7f0086 0x195c30b808512c6 0xcfc003864513c2 0x19144f0829b0aea) (w 0xc1c0148433000e 0x1be829806f011e 0x141c2c181231da5 0x11940379081011f))) (q (q (w 0x21400386530c9a 0x26403780568133 0x39c0908e4880af 0x195c322861713ca) (w 0x1dcc3df8433000e 0x15c04c806f0052 0x15c21981ef04ae 0x122400387dd1b7a)) (q (w 0x1c329864d08ca 0x2782014c06f010a 0xa601480070c8a 0x23c4b14057867a) (w 0x194c326846500ae 0xa41a38085000e 0x25d477489668053 0x283c2a2838e80af)))) (q (q (q (w 0x1144010406f85ce 0x1934232808500ae 0x8601480070ca6 0x2a02bc02913b5) (w 0xfb40418adf00de 0x160c0e0806900ae 0x19342328645010a 0x27543df80070ca6)) (q (w 0x8619e90530042 0x2c6458d8df31b09 0x3b4c4d685290252 0x15fc6ab8ee907da) (w 0x84047896700d3 0x191404285070f2a 0x1c329864d08ca 0x15a010c33f0052))) (q (q (w 0x141c3ca802100d2 0x19342328645010a 0x3daa003c0070ca6 0x18944ce89a31b26) (w 0x16bc2fa89eb0c52 0x237c262891d1216 0x1e6c72489e9123e 0x29143bb8007106a)) (q (w 0x2fe44ce402193ca 0x286c0e7862905ba 0x131472486790ba6 0x2474485891f11be) (w 0x301a014c8350f36 0x2bbc02bc815161a 0x285451d85d30f52 0x237c01088030052))))) (q (q (q (q (w 0x1e6c48b891f14d6 0x29143bb8007106a 0x27aa010d0530b5e 0x6e40604069800e) (w 0x5240c38b53103a 0x185430b85c300c2 0x131403487811c92 0x88428684630eee)) (q (w 0x3840c0406f8f2e 0xe9405481c9038e 0x1f4182816118e2 0x19dc22e82c1106e) (w 0x18a41f48a9b04fa 0x269441e8a8d11be 0x1e044908915123e 0x28ec0e583950bea))) (q (q (w 0x1c0378a151472 0x16bc2318a450cce 0x848298221032e 0x2667f2861480df) (w 0x2960038a1b0ba6 0x61c5a98b8f055d 0x170c2e9899d0292 0x392430a86170c52)) (q (w 0x143426280a50f02 0x39ec16040a58f2e 0x6fc3c089a50c2a 0x29450a8a3b0ba6) (w 0x1c829802100de 0x2602010ca450eee 0x286a037c5d50672 0x3dac4c540a5835a)))) (q (q (q (w 0x247c46f827d0baa 0x29e262891d1216 0xb1481885d91afd 0x18940538a85130a) (w 0x13147248615014a 0x20d43cd891d1216 0x2bcc30a40a78eee 0x20d44f284c5014e)) (q (w 0x16bc5228777000e 0x1c0528098814f 0x1c7204cca450eee 0x1bc064868f048e) (w 0x1546ef8885013a 0x1544258800b0802 0x1840a48b530316 0x170c2fe8bf516aa))) (q (q (w 0x392430a891f0c2e 0x131404c87810f36 0x1e5c2868a450eee 0x8601089e5014e) (w 0x25744ba85f512b5 0x185431485d30baa 0x25c43c084c51c92 0x13bc010896912ee)) (q (w 0x1ddc333800708c6 0x3dac4fa4021948a 0x15648e890b098a 0x242c2d88f6b1345) (w 0x17442e98629123a 0x1e6c26286151c92 0x1be3bb8007106a 0x13dc1db81a903ad)))))))) (q (q (q (q (q (q (q (w 0x46400582fb017a 0x5242d484b10192 0xce4564805500de 0x122c33385d30ba2) (w 0x18a42e185b10c2e 0x131430a879b00d2 0x1c41a8e49148a 0xa44f740558eee)) (q (w 0xb142398339027a 0x242c0348055150a 0x392430a891d0b62 0x1ddc00388350f36) (w 0x13140cb848b148a 0x1dac37886ae8053 0x1840a485511fe2 0x1e5c26285d30ba2))) (q (q (w 0x247448585b10c2e 0x392430a806913ba 0xa42108fe50f36 0x122c5228777000e) (w 0x3dac4b74029898a 0x72c48e890b098a 0x156003897712d2 0x104c1f182470465)) (q (w 0x15434f8421152a 0x17444ae8ddf1112 0x185c2d886290ba6 0x247c724861517ea) (w 0x25dc2d681cb0f02 0x1e64262802912d2 0x1ddc33380070a66 0xa64f2848b148a)))) (q (q (q (w 0x1c51d84c50131 0x131432d861480df 0x35204cc7810eee 0x84c05b89f7060a) (w 0xb044d2833900fa 0x175430a8daf096a 0x26450a8971131a 0x1e043cd891f11be)) (q (w 0x84232802900de 0xcfc4ed8a450eee 0xa60038fe48043 0x1ddc3c080611c91) (w 0x24744858f6a80c3 0x119c26289e3013b 0x2963bb87810f36 0x5c4404802d171d))) (q (q (w 0x14547f887df062a 0x29434f841307ce 0x1840a485a90962 0x185c48a85331592) (w 0x247448585c30c52 0x377c4448ddd0672 0x117426286150ba6 0x392431284670c36)) (q (w 0x1e043cd891f17ea 0x1a3c5e440618eee 0x2a5404f81bb004a 0x25d41078055072a) (w 0x1842d6895d12ca 0x185c33387990ba6 0x170c314861b0c4a 0x291419c84c50c2a))))) (q (q (q (q (w 0x1a43bb87811c92 0x27944ee802108ce 0x3ed2012c9db067e 0x15604d80b51a6e) (w 0x27dc18280d701aa 0x269419c807d0426 0x36bc51c84b50582 0x26342ea82bf0c2a)) (q (w 0x237c04c8a1512e2 0x1bc3c0879b123e 0x940108a450eee 0x15406b4061867e) (w 0xce44f6830518e2 0xb044cd807d0426 0x18545058629096a 0x1e044b382bf1946))) (q (q (w 0x283419f8983033e 0x117c012806113fe 0x1ddc33380070042 0xffc4fe4021948a) (w 0x174c012ca410672 0xa400387770c2a 0xb45c7817080ab 0x18630e889f093e)) (q (w 0x68405b85af08c9 0x24c5b980611356 0xc2402280d701aa 0x19a44ac807d043e) (w 0x15425a84c7096e 0x245c56380070a66 0x1e6c48f88df04fa 0x92022c7770052)))) (q (q (q (w 0x19cc26384b705f2 0x247c46f80450cee 0x286c4bb80290f36 0x1c7c5228777000e) (w 0xffc4f440258042 0x174c19c89d90053 0x1163c087770c2a 0xbf4146810d0311)) (q (w 0x1f418480971c0e 0x65c83089991292 0x1d4402b802880ab 0x29ac563871f0a3a) (w 0x1ddc3c0879b122e 0x24c58240298c4a 0x3240b8894316e6 0x302030c19720c2))) (q (q (w 0x2dcc2d481830c16 0x1f403b84b11286 0xffc01480f100c2 0x127c016833900aa) (w 0x245c56386671bbe 0x247c46f827d1b06 0x185c3bb87810f36 0x418433484b50c4a)) (q (w 0x18a40cb8045098e 0x2914012802113aa 0x5c40d883e08053 0x1f4582809316e6) (w 0xc1c11083ff12ae 0x19dc25a89d9008b 0x1e043cd891f11be 0x3afc4ba40558eee)))))) (q (q (q (q (q (w 0xbe419c805512ca 0x19cc26384b70b86 0x8438f80290cee 0x1e043cd891f11be) (w 0x27745228777004a 0x19e2012c9db067e 0x72c48f88df1892 0x15610a8cde8053)) (q (w 0x15a030d053132e 0x72c48b8a6b0f52 0x27a202bc61b0c4a 0x15c4ea862900c2) (w 0x9f438f80290cd2 0x1a40e5891f11be 0xa65228021004a 0x3545188d4707c1))) (q (q (w 0x1f418480578456 0x256c4a089811322 0x12d426384b705f2 0x19dc44386730672) (w 0x72c48f88df0052 0x8438f8a4500d2 0x3302014c33f004a 0x2864314899d00aa)) (q (w 0x1e6c48b8a6b16fe 0x1c50d87770f02 0x15c4f74061930a 0x253403e83090672) (w 0x18433b84b5098e 0x2dfc50c891f11be 0x1e043cd891714d6 0x26140038a1b0eee)))) (q (q (q (w 0x845228029034e 0x13ea010c9db004a 0x1ddc078810d0232 0x1a641498bd0804b) (w 0x374c3478b0f001e 0x394427186fb13c6 0x11dc1d2874d0fd2 0x1f4182887f02c2)) (q (w 0x27945ea83e9128e 0x27644cb89e920ee 0x1e040cb8a450eee 0x2454546892110d6) (w 0x242c48f88df17ea 0x174c2e181cb123a 0x19bc0f085d10b8a 0x2b6a007c0210cd6))) (q (q (w 0x1e5c7f8868f0de2 0x2474485809d13c6 0x6dc0c184b08053 0x174c01440578192) (w 0x62014c5d10b8a 0x2e3c01484e30df2 0x27a483b89e500ae 0x2454546819713b2)) (q (w 0x170c0e5891d1216 0xce40f0800f0ba6 0x3e01080690cde 0x664ec83ff0be5) (w 0x1542007c00f0672 0x60c20080ef0ec6 0x14c25884430a1e 0x27644cb80c90292))))) (q (q (q (q (w 0xa630b866d0c52 0x276418384db0089 0x19c425a84c708d6 0x2b1c0f080250052) (w 0x237c5778bf5122e 0x3c03481cb123e 0x258c19c8a450042 0x3e4ee833f13b6)) (q (w 0x278c192868f17ad 0x3fc415d86f306c6 0xf9402a8ddd13ca 0x27a43ac875107c6) (w 0x276415f8bdb0a36 0x25fc2728963132e 0x2b1c490886b13b6 0x242c48a8a8d122e))) (q (q (w 0x1ddc3c0879b123a 0x19b4314861b0c4a 0x3c19c80690cd6 0x2792012ca450042) (w 0x27a44cb84c500aa 0x276415f81e90ce2 0x276c4bf89630cb6 0x247c46f8025148a)) (q (w 0x1ddc03487810f36 0x2914010800f0672 0x277400780211ada 0x3c00c8256801f) (w 0x28c011869c8033 0x867da86e30482 0xe946c08629132e 0x27a41b78cc507b2)))) (q (q (q (w 0xffc3cb868f0442 0x95c14d89d9060e 0x3c00c8781148a 0x8e034833912c6) (w 0x1f406a88df1de9 0x7cc52b89471276 0x1e044cb80310c52 0x95c1c0879703c2)) (q (w 0xe94010829b0d1e 0x27a41b78cc507b2 0xc1c1ff87970d1e 0x291412b829b13b2) (w 0x1a419c801903c2 0xcfc4b18023001e 0x276422489e88033 0x1f435289468043))) (q (q (w 0x2b5c28d88310876 0xde43a9892d0472 0x2764183802116fe 0x25fc27289630cb6) (w 0x29144ed82570536 0x3c00c833900d2 0x1e8a007c9dd067e 0x279a00cc9db143a)) (q (w 0x1da43ec40219862 0x1c345c584648047 0x9639f87370eca 0x25ba014c6df0e71) (w 0x25da018c98b023a 0x1b7c0124045926a 0xebc359402594f2 0x3c8c14e80ed0f62))))))) (q (q (q (q (q (q (w 0x18a437981ef2032 0x29e43da802480a7 0x2ee2012c58f060e 0xe2202ac4b7157e) (w 0x276202bc63f0c86 0x2b1c5a54061803a 0x1a7412686ee80df 0x444258401f803e)) (q (w 0x5245518d030127 0x5d408684b0812f 0x12c4057409982f2 0x26e04c814516e6) (w 0x2765dc8abd15dd 0x1634269841506b5 0x28e129814c813f 0x2963bd83790185))) (q (q (w 0x15a053ccbd0a35 0x12a202bc6431c72 0x772054c00b0296 0x2be0a48647042e) (w 0x2de13b8ba91061 0x2f620686311739 0x18d45288b9b205d 0x2cba060c55b09fa)) (q (w 0x2ea064c2f307ae 0x2ee3c990510eca 0x331206accaf14b9 0x35e18281610436) (w 0x14bc0da83910a79 0x3860c1850b0f5e 0x34da073c30714fd 0x3b61ee83df05e6)))) (q (q (q (w 0x2362077c4b102e1 0x131433889cd14ea 0x176c5368ace821b 0x23c40bd411183fe) (w 0x23c40ba41199c9a 0x32a400f41218746 0x1bba00fc3f5048e 0x49e418869705fe)) (q (w 0x1dec1bc85db177d 0x52635b89da827b 0x27dc4fa86b713d9 0x26ac09b878e829b) (w 0x28042bb896a82a3 0x267c0a8416f84ca 0x3b41c98cec82a3 0x3e4c3a7816881db))) (q (q (w 0x841ab89de82d3 0x27f20bec9eb13ca 0x5f44ed417f829a 0x5643c7417d93c2) (w 0x278c66384070d7a 0x13143d98bdd12c6 0x56452a896282b3 0x5bc4f389df13ca)) (q (w 0x113a0acc17d0042 0xd843288659192a 0x7a45b4896512ba 0x840ac81fb03fe) (w 0x25fc0be87b313ce 0x31b4351415993b6 0x5644f380210f1a 0x277a0acc9e102fa))))) (q (q (q (q (w 0x166c08c416f8042 0x5a4052411980fa 0x13142ae81fb15a2 0x2962ed86bd080e) (w 0xa5c485890f0e59 0x23743d686d70daa 0x7fc33c813d17c6 0x2944b1801d13b2)) (q (w 0x176c08686190c3e 0x37c426286bd0ef6 0x15744f289e313d2 0x5644f38bdd02de) (w 0x84c08c40a592fe 0x278405289da821b 0x27a450e8ac4814b 0x4344ac411993ce))) (q (q (w 0x43650d89771356 0x4f64fe801d12ed 0x27740acc04912c5 0x46608c80a482d3) (w 0x5f64ba801d13f5 0x27aa0c0c06112c5 0xde43bd856113a2 0x188454741838bb6)) (q (w 0x32cc0c18349027a 0xa64048418793ca 0x132c2618d6f0026 0x2cec0e281a30ea6) (w 0xde43bd8555020e 0x744f740138bb6 0x61c4f3409192d2 0x60e0c18c1c820f)))) (q (q (q (w 0x279c2198aa716b5 0x41c19b89e50026 0x5bc08c80a50306 0x7fc0c0401393ce) (w 0x25fc4f3801303f6 0x3ef44ee401393c2 0x4c0b78b4f014b 0x80465a410793ce)) (q (w 0x41c1bc8fbd13ba 0x41e009816f13ce 0x4664f3801d12c5 0x2d6c09e4181820e) (w 0x6060c089d88307 0x27a47de8d4916d1 0x5d20c3c02113ce 0x34fc54b8a9f0126))) (q (q (w 0x1f41da4189842e 0x79c4a38d31155e 0x265c31a81f1124a 0x1f744b18c6d0312) (w 0x223c5ee8bc306d6 0x38dc4f541898b26 0x6260c4818b92c6 0x62c3d481f913b9)) (q (w 0x279c0c380b30312 0x41c4ef81810026 0x41e4f289db0042 0x16744ee85f901ed) (w 0x27a401089df011a 0x3de083801313ce 0x4c19b85f712c5 0x2a7a0c3c181020e)))))) (q (q (q (q (q (w 0x7c2308997152e 0x27ac4b189dd0106 0xcdc3df859d16b6 0x4c4f3818702de) (w 0x2cc0c080f7020e 0xf6a009c97f0026 0x32409b8ae50732 0x19409c86211346)) (q (w 0xe543038e7d146a 0xd244fa84c50ac2 0x2f745138a051466 0x1adc4f040c993be) (w 0x3fd2083c9df01ef 0x78411287a70582 0xe5430381390fae 0x282c4b385610c42))) (q (q (w 0x744ef81071406 0x1940f08150820f 0x28341ca86070272 0x41c5178a41027a) (w 0x27ca064c0c913be 0x277c5ee80c902fe 0x844f380131966 0x41e3b08b308193)) (q (w 0x27744f38e170191 0x32601089df169e 0x279c064833b0691 0x54619d80c88273) (w 0x5f435b8e7d0279 0x4e40a889e112ce 0x279c4ef8013003a 0x94209cc9d90042)))) (q (q (q (w 0x165c00986071902 0x32409c89e913ce 0x3243518a188193 0x279401089df169e) (w 0xcdc01a896e8193 0x1dac494413997ba 0x165c1f8845b119e 0x5f619b80c882a3)) (q (w 0x16a410584b102f5 0x25dc02289ab0b36 0x5fe30381970852 0x1adc4a2878f0c2e) (w 0x31141e089968303 0x1b4c48287290de2 0x1ecc54186dd11ca 0x7d4103810d0f1a))) (q (q (w 0x1adc262855d0302 0x60630384070d7a 0x75407e81ab1389 0x11ec2438f8d01a6) (w 0x19641e08465188a 0x1e340f08bdd069a 0x181c4728a83155a 0x271201bc7b3006e)) (q (w 0xde01b80db023a 0x34e30b862302fd 0x13a428280110ffd 0xc9c5cf8a47108e) (w 0xbc46b88db14ce 0x1af42038ba50cee 0x43206dc55d098a 0x7d4103817f006e))))) (q (q (q (q (w 0x4cc06980db03c2 0x6201bc6b70302 0xdc5538963020e 0x4c4ef8139169e) (w 0x840be89e113ce 0x50c04c40198192 0x31d44ba40378416 0x282c06d894481a7)) (q (w 0x26a40fa862301a6 0x25d408e859b006e 0x4e40be89e10032 0x844f389df0026) (w 0x6606483350192 0xaa064cb4f13b9 0x2944f280190042 0x279c01089df169e))) (q (q (w 0xc440a489e08033 0x18145d8402b82de 0x1d843df83f1119e 0xac2cb87a30ebe) (w 0xae4f380190026 0x27aa069c2a10f3d 0x279c009820f0012 0x185c01583b3132e)) (q (w 0x264ec816f0c46 0x265a06dc0db0f1d 0x2406d81ef00ca 0x4c0b7802b01a6) (w 0x32cc506400993ce 0x27644f3802b0012 0x228420c897c8013 0x4540de815108ae)))) (q (q (q (w 0x34e2cb8bdd07e2 0x643df80210012 0x28ba004c9e70026 0x279c01580091966) (w 0x2e8a004c9e5066e 0x22015c5d7097e 0x166c01b40098676 0x2f744b780311346)) (q (w 0x3a244ae4031832e 0xbc44f3410792ca 0xdc4d5410d8012 0x2d6c0cb8977008a) (w 0x18844f3810d008b 0x844ef89e10c46 0x36a08ac0130012 0x1adc0c1413983ea))) (q (q (w 0x744f641438692 0x50e0a1801d92ce 0xc400b82a10f45 0x4e435b8044802f) (w 0x279c0a189db002e 0x278400c89df0026 0x43408a80210012 0x1efc00989e701a6)) (q (w 0x41a00bc0210032 0x258a018c6170c46 0xcd44f380610012 0x279c7de89e5002e) (w 0x5e07b888e8013 0x5c501815713fd 0x644f38067111e 0x2401081550b4e))))))))) (q (q (q (q (q (q (q (q (w 0x184018401782de 0x13f42e9813d139a 0x7404883490d6e 0x8400b89e113be) (w 0x2400c801313ce 0x24bc36b81d8802f 0x33443a98b3d0476 0x95200ec5d306da)) (q (w 0x1f1c13886d70e9e 0x230453588ef03b2 0xf9435e836d117a 0x18643bd84c51222) (w 0xc62e984fd139a 0x23ac3e3874f181d 0x110c449889114d6 0x3dd401888d3005e))) (q (q (w 0x11744218849003a 0xf9c30c861f11f2 0x174c48889cd07ca 0x13142ae89dd09fa) (w 0xdb43bd86bd080e 0x5c00489db0f16 0x844ef89e10032 0x5e00b83350622)) (q (w 0x1941ef83051285 0x2d044ec83b31b2e 0x174c13f8ac711b2 0x1e2c4ee828102ba) (w 0x2400989e7111e 0xcec0b785610032 0x103c037401d93c2 0x2bdc5ce89370986)))) (q (q (q (w 0x2f433180fb0212 0x1ea43798abb0c42 0xbe2e9855509fa 0x74018c11913b1) (w 0x2772022c337003b 0x31d44b740098012 0x3dcc00e406197ba 0x742d18066803b)) (q (w 0x244f38061005e 0x11401089e113be 0x279400c80170866 0xef417f8580802f) (w 0x42c033401d94ba 0x34403289970182 0x5c447802113b2 0x240b789e70026))) (q (q (w 0x61401b402f8032 0xbc01840378132 0xbc0598016805f 0xda018c337005f) (w 0x258c4cb85a10446 0x101c2ab82e3006f 0x223c4ed878b09fa 0xbc0b780310012)) (q (w 0x279c0098019002e 0x5c018818a8013 0x1162004c00913ce 0x18d42ee81f110f2) (w 0x258c01b82230106 0xc63c4859d06da 0x44c11180d913d5 0x242ce83370062))))) (q (q (q (q (w 0x5c00989e702de 0x5c0598019005e 0x4e00e80d08013 0x152004c00913c9) (w 0xa1c05b40178c4a 0x3b200cc0ad1a5e 0x26fc21f401d8432 0x131c3f088db173e)) (q (w 0x170c012402f80be 0x251c00e8c4b17e2 0x35044bf81fb005e 0x1d743af8621080e) (w 0x1e7c4f489e113c6 0x5bc2b28bdd14aa 0x3c9465a89e70012 0x279c0aa80210866))) (q (q (w 0x27b401c89ee803b 0x1c7c00e80258552 0x372200ec9e70012 0x27a44ee8cab0bf2) (w 0x764f38009003a 0x12d449d8b370e79 0x7bc64f8c5f1186 0x25fc54e89971896)) (q (w 0x278c3108407084a 0x159452a830713c2 0x279c004816f17ba 0x2438f80250f52) (w 0x76666801d13ce 0x7600e80a513cd 0x42c15280d101d5 0x644cb8c4b0c6a)))) (q (q (q (w 0x1e942d38b4f17ba 0x10cc010851302aa 0xc1c4f3871f0552 0x278a012c16f0012) (w 0x2d3c3be85e11562 0x4c4bf402f8202 0x64625802f13d6 0x10cc2d3802517ba)) (q (w 0x8415487a5060e 0x279c00481550e3e 0x7452a816f0a26 0x662258a788027) (w 0x347200ec56113c1 0x1e3408188770e12 0xcdc00940259c06 0x148c3d240138676))) (q (q (w 0x258a017c79f0ebe 0x4c4b14031806a 0x4c25e89e6806f 0x1567de89e0808b) (w 0x2c343e181c3164d 0x29ac5fe893b04e2 0x311c3d488bd1186 0x1c7c4f38cb3027a)) (q (w 0x174c27e877d0012 0x8400989df169e 0x279c1a48407008a 0x17e010801313be) (w 0x18620380ff13d5 0x11402f89df0622 0x2f4c4f38cb30042 0x8f202fc9e70026)))))) (q (q (q (q (q (w 0x24b41858ad707c6 0x58c5f0840101fa 0x1df44f085d301fe 0xaa44b2836d12ce) (w 0x279c004871f00be 0x4c4ef8045169e 0x17c4b38c010042 0x4c0b2801313ce)) (q (w 0xaa44b2833513ce 0x279c004871f00be 0xaa44ec40678026 0x244f3871f00be) (w 0x2f841e78a908013 0x1df43d4862102c6 0x1145a7836d0ba6 0x32cc4f5802113be))) (q (q (w 0x277c4f383110f16 0x264f080090042 0x244f38d4900cd 0x15742aa81688013) (w 0x279c01b8d4913c2 0x24010801313be 0x4e2ba89e08013 0x864b1833f0011)) (q (w 0x23da01bc3390011 0x445d740458b8e 0x278a02fc4430023 0x39bc4f140678f2e) (w 0x1a603489de80df 0x175c21e8471074d 0xc1c39e4091897e 0x744287818e8133)))) (q (q (q (w 0x2962c28797197e 0x1440b6830d0935 0x3ac2056c021060e 0x297c24d40bd86fa) (w 0x2764617830702da 0x240038021006e 0x3063cb868f06de 0xdfc03d863f00ad)) (q (w 0x278406089e480af 0x95a03dc9e313be 0x1ec38f89df023e 0x1ee4f180210012) (w 0x3064f4822d13b1 0x2f626b86490179 0x15bc15f809b12fd 0x3044ed89dd045e))) (q (q (w 0x842c4800913b2 0x26e04d802081a3 0x47c02b803701a1 0x278c01089df00f6) (w 0x2a5c090405793c2 0x27644cb822f06ea 0x126a03dc0210b2a 0x414a068c22f055a)) (q (w 0x2400684a1015a 0x2792069c05713c2 0x2784004807b00b6 0x76c02b803701a6) (w 0x2f4104405b8042 0x2f405689fc817b 0x24c0bc40ad8942 0x1ad2049c02102ea))))) (q (q (q (q (w 0x1ba026c261009a 0x292c7ed826f1e3e 0x24c02688f10586 0x27ac11780d10f26) (w 0x2b42ca868f13b2 0x24006805b006e 0x15c29981db13c2 0x1cd4004404d8042)) (q (w 0x15c299804d00b7 0xdc4ec404d93c6 0x8407389ea80af 0x84110908e80df) (w 0x170c06a8160815b 0x27947c58e13128e 0x884004855f13b6 0x1a7c02686230042))) (q (q (w 0x2d7448f80ad11be 0x1bc4f589db13ca 0x1342af8021023a 0x15c00487850d3e) (w 0x74c07080ee815b 0x28405f80bb12fa 0xb6c0108221023a 0x1c44179825f077a)) (q (w 0x251c03e80d68143 0x2844cb86231f16 0x27945ae891f11be 0x157c29983bd13b6) (w 0x243c2869f009a 0x2b466289eb0042 0x27aa037c05700de 0x5c2045c5330116)))) (q (q (q (w 0x15c4478837f152e 0x7a403e8305132e 0x26dc30a894703c2 0x276c4f28257098a) (w 0x157c01086670eee 0x1342ed80090f0a 0x1bc4bf808b0d3e 0x27a401081db00ae)) (q (w 0x240348009001a 0x10e418781b680df 0x4cc0a9853701d2 0x1f413d817104c2) (w 0x2a844cb8f8b128e 0x24ec5cc88df0942 0xe9452b8d091272 0x157c299878107b2))) (q (q (w 0x13403786210012 0x4744ed83070d3e 0x22e02b80210442 0x97c32f80891581) (w 0x22c66282290e0e 0x15c183853312fe 0x2794032813a8113 0x1bc044800912fe)) (q (w 0x984478406580ae 0x2a5c03e827b02e2 0x265c4a3837f060e 0xf3467a81e104ae) (w 0x31e42ed83791992 0x1884004855f00ca 0x8434f804d00de 0x27a401081db00ae))))))) (q (q (q (q (q (q (w 0x26a032c009001a 0x1944ef407d8442 0x31e403e897e80cb 0x25c4ed89970aea) (w 0x13400480650b06 0xdc4ec806f0d3e 0x315c41840898042 0x27940a283070962)) (q (w 0x25fc64a8b0b0952 0x265c776852d0a56 0x25c47889e913b6 0x160c28381c100ce) (w 0x243bb808900ca 0x2764037869f009a 0x840ed8021006e 0x19608f800e806f))) (q (q (w 0x22bc033c2ab0f8d 0x2144f5406f924e 0x2772044c009006e 0x29ac033408b806e) (w 0x174c0048777158e 0x406c21c89da80cf 0x1ea42e9806711b2 0xdc3338a4f13d2)) (q (w 0x1a7c026808903fa 0x234004808b0002 0x1c941ce40018116 0x198c13c85cb007a) (w 0x236449b892b2036 0x1ea42f98067117a 0x18843338a4f13d2 0x7f427e80090966)))) (q (q (q (w 0x421986a313ba 0x22401b869f009a 0x13401b806513be 0x601080090d3e) (w 0x25fc4cb85db1e61 0x8418380e71646 0x1aac6d680aa806f 0x36a43a7853b0572)) (q (w 0x175c04a8a490e5e 0xad460f805f08e2 0xdc4f28045098a 0x158c00089e3080e) (w 0x23ac533891714d6 0x247c46f8bf5122a 0x1ddc5fd891d1216 0x170c77d40378012))) (q (q (w 0x229c469861716fa 0x57c0498df10266 0xdc4f0822f0b2a 0x158c5fd891514ce) (w 0x278c14d89eb13b6 0x144c0008a1f0eee 0x8402b8009001a 0x840ed8009020a)) (q (w 0x1bac42b403793be 0x2e1c1768a67108e 0xa5420389150dfa 0x278c14d89db0f36) (w 0x243bb855f0c42 0x13e403d403d8002 0x1654049813313b6 0xf402689e1045e))))) (q (q (q (q (w 0xdc0008a1f0eee 0x8402b83c90012 0x840ed8009020a 0x544f5403793be) (w 0x560048001006e 0x1ba01ec00113c5 0x12cc2f984fd0516 0x157c310803d13ba)) (q (w 0x1efc01b80090eee 0xdc02d80150f52 0x564ef8009020a 0xde00a807d0041) (w 0x2774283819100d9 0x265c0f486291946 0x20c01b8add12fe 0x15c00088350b1a))) (q (q (w 0x5400389eb0042 0x170c70a403d8012 0x265c295879b0c52 0x3bb400988f10086) (w 0x160c28381c1012e 0x1ddc01e800f13b6 0x8402b8001106a 0x2400a800713d6)) (q (w 0x18a41e6404d8cce 0xdc021899712fe 0x160c0e080970026 0x27a401e800f13b6) (w 0x27ac0108057009a 0x199c0048015000e 0x27a43788b56801f 0x7a43148c790fb6)))) (q (q (q (w 0x13944bf865b132e 0x277401b8add0ad6 0x1242c68083060e 0x3c360829b149a) (w 0x8402b88350eee 0x2400a800713d6 0x4c2007c00113c6 0x153c0bd8c3f003e)) (q (w 0x8b41178083034a 0x3c4f08589006e 0x4e02b8021002a 0x7041ba8b710125) (w 0x27842c48057045e 0x7e0108015001e 0x2d245b0801313b5 0x7c4ee8cdb125a))) (q (q (w 0x30401b87a912fe 0x278c00789e10b12 0x8402b83c913d6 0x2400a80070002) (w 0x245454684908003 0x2003c91f17ea 0x2a2000c009067a 0x48c60583c71b4a)) (q (w 0x417785070b06 0x2c9464a81350013 0x3e4f480010f42 0x3c4f4800d13bd) (w 0x4e00083b8801f 0x3e007803513cd 0x3164146800104c5 0x20b41c0836f181a)))))) (q (q (q (q (q (w 0x5600087970d1e 0x49c58b8d230015 0xdfc60684811e3e 0x302c3cb868f1cde) (w 0x1c422b401f8002 0xfc418b857f083a 0x1f3c74940218002 0xd6000831b19aa)) (q (w 0x39bc01a814f1669 0x302c7bd87970d1e 0xa3201ac0010a0e 0x149409f403785e6) (w 0x45c095800b192a 0x41e9403d8002 0x12600789628087 0x9d430b803f2089))) (q (q (w 0x1b4c179825d053a 0x35d461c8023051a 0x21cc19583190ed2 0x265a011c0011816) (w 0x8c2e1803d0e82 0x25fc00680690a0e 0x4ac00580351af2 0x13144398b170666)) (q (w 0x10c4f2802113b6 0x278a011c0011816 0x8c37886f315b6 0x2c68289e103f6) (w 0xcac4f2812b0ed2 0x2c5c1998c8b1aea 0x25fc2bd88730086 0x844ed80690b7e)))) (q (q (q (w 0x3c02483471816 0x44f48d79001a 0x4ac656400d820a 0x460580188047) (w 0xb242578c948033 0x1b7c3e68f47004a 0x39945ca40258f1a 0xd60008c0b07e2)) (q (w 0x276a012c02513d5 0x344f3403d9c2e 0x21cc6ba879e801b 0x5344f9403f8002) (w 0x279431080da8087 0x10c4f080df13c6 0xfc65a8bdd13b6 0x3154017803513be))) (q (q (w 0x3ef46bc800f1816 0x3e000800d13d2 0x276c218802f13c9 0x31544ef8bdd13c6) (w 0x27a43d285970092 0x3ef44f08621001a 0xbe0068c5513be 0x101c0fd85c31f25)) (q (w 0x278c4bf89e5210a 0x281c03189d913c2 0xbc0128e17007a 0xd0462a89df003a) (w 0x35e47de8049001e 0x40068bdd13d2 0x2c2dc8f20801b 0xbbc6d2895f08ca))))) (q (q (q (q (w 0x48c0048583164a 0x404780011816 0x20c4118819c8013 0x1a0c3408277016e) (w 0x846058015060e 0xe82007c0010012 0x5600084cd1af6 0xec13a804b02ed)) (q (w 0xe841fe82a30016 0x1444af88990632 0x16541998d99065e 0x302c00687bf0246) (w 0x322c34b401d8002 0x39bc0668698804b 0x4605800d0f7e 0x9d41798b66805f))) (q (q (w 0x3b6457f82d51aea 0xc6c0a0403d8002 0x1260008cdc8087 0x12e23d804f08a9) (w 0x10a011c0010045 0x348c09340438002 0x303459a84811aea 0x1efc3478e6f005e)) (q (w 0x46058043001a 0x1460008498809b 0x42004c00912c5 0x101c22184e90122) (w 0x278c26282b5008a 0x5401789e504ae 0x32944f0831906be 0xc00e8d450666)))) (q (q (q (w 0x343df85130246 0x24542b184331816 0x237c5fa891714d6 0x5644b18001123e) (w 0x52008c00913be 0xccc65282570632 0x1efc09180031a8a 0x258c0008c0b001a)) (q (w 0x564219801117f6 0x343b9800913be 0x2a001c00104d2 0x20c413b86810082) (w 0x186c14f8c068013 0x35cc6e08cf5102a 0x176c6208ae103f6 0x2a3448b8a6b0f52))) (q (q (w 0x1e6c48f88df122a 0x463c087730af6 0x2c4f1846d0079 0x3c01189e5003e) (w 0x2a3400889e10afa 0x276c2bd879b122a 0x277c3c085070042 0x343b987bf00d2)) (q (w 0x302c024897f0086 0x12c377400f8002 0x3b3463e81bd054e 0x343df803907e2) (w 0x460008c0b0086 0x251c26a8219132d 0x26dc4f58b1d13ca 0x237c1d885db15c2)))))))) (q (q (q (q (w 0x1dcc2b3879b123e 0x2200ac0010f0a 0x46058043060e 0x27ac44b82748013) (w 0x251c182805100ea 0x1344f184071176 0x544f0800913ca 0x23ac5fa801113b6)) (q (w 0x159c3cd8915123e 0x1244bf800f0f0a 0xd1400687730b7e 0x41a38c0b0086) (w 0x2412b400f8006 0x3c1a385bf0022 0x2a341b840038006 0x1d1446b813717da))) (q (q (w 0x140c0158c4117e2 0x1ea43108c43002e 0x3e2ed81fb080e 0x1e94001c00313cd) (w 0xfdc78f86968023 0x343df8771194a 0xc6413940158002 0xe34125832d04d6)) (q (w 0x5e000812919ba 0x24c41c282f70869 0x2794088897f0002 0x7620386b70c42) (w 0xe7a00fc0310005 0xc00687bf0b2e 0x37400140218002 0x276c00e8cb48047)))) (q (q (w 0x1a04132800b13c6 0xd400880431782 0x2f0c0068c0b0026 0x40018bdd0046) (w 0x4c1a0801e8027 0x76000826d0027 0x26009800913b1 0x542938e650f3d)) (w 0x302c0088bc10012 0x4c0010006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,2031829),(3,7646782895130054679863682593792008),(4,14294982696),(6,1745020),(7,1416267480898377602190506487604933154293620744),(9,14294982721),(11,1148553159205462173),(12,139104395952168),(14,14294982680),(16,16107872457),(17,1744982),(18,129754989887540),(20,1139543212849496240),(25,8855446078258771329145),(27,869296994543566888),(28,16174981321),(29,84121834545192),(31,139104932602020),(39,1035937326709145640),(41,172884047721941213509653346375744685858841),(42,16711852128),(44,1080981572541808761),(46,1139547609486663704),(48,76770590011705135077072961),(52,8456708182),(53,8892303531561723240583),(56,110510113611816),(57,7231862353554964619397),(58,80274080735272),(59,84121834528808),(60,1032479775975951629076266450964),(63,91270472073256),(64,110510650499112),(65,110511187370024),(66,17114497145),(76,1085498366040219688),(78,314473646016451014945669767241),(79,8892299031260832145448),(81,738617279608315913),(82,9372026980363715403977),(83,2109598406346506572403574967533576),(87,569520428118590073071000084633),(88,2163977251044033984646576214705994504262269571654343835680),(89,1843241),(91,1035924682996744232),(92,309521583664707542089382207513),(97,2535603292888472269315779217039385),(98,2576175539736601690325922725101645),(99,1085463728470687784),(100,14228095063),(121,990912328974688415),(122,1842018978516606982),(124,63140865380786217730234581425758191620),(135,84122639949876),(141,86321931657268),(143,1040449724912705576),(146,631423776611140964169152503860),(148,117108525670452),(150,14020088513051010891868),(163,716156463324733575),(171,314474553079777631738218061849),(173,76171182113325094168592424),(179,74357830277391297825636392),(185,103366643712052),(198,127006746771496),(204,126038855361805472653574229),(205,7822320310543424069684),(217,77077101390495557019115572),(230,126039261338793882034045013),(231,61149640132426197591361095449895837744),(241,905329638980591656),(245,954848893111279751),(246,1711436583985127484),(251,14362312789),(264,841848796694467374346184138804),(270,1139534413736173620),(275,115457101795697490986917919),(290,76473450416678704055296052),(292,72544072527512889412976680),(295,11074052148),(299,131954818097257),(300,702640713217089569),(301,103364630200372),(302,96218475716648),(303,127005338427432),(307,106113409269812),(310,4295393304),(315,96768164659240),(333,126457259958377),(339,130303738839080),(340,136902150586440),(359,126456656355462),(362,999917878961823879),(370,783716505653289012),(373,940937193163751225972681711689),(378,97318524297256),(379,132503030849576),(387,132504104607784),(388,132503030603816),(396,12550823988),(397,12013690932),(405,103366039732276),(407,97867541938228),(409,103365100077108),(425,132503634845736),(450,103916399468596),(451,139100906020916),(454,106115556941876),(459,103915459944500),(469,97866803617844),(477,846760851511083048),(480,140200551743647),(505,1035918083376594984),(509,119860593467525),(516,106389051208817216156344337),(523,56497321827628463581024879284966293510),(538,6862981519123384008744),(544,111225344864155832655675433),(553,139104395690148),(558,224306412503116),(567,129755525840936),(572,8892344071655152361618),(574,1139516821348810804),(585,14093884498194371043399),(601,117661972242536),(614,1085453832127152168),(639,6896306495139223013308140112478214),(656,35062427820024499074736153),(676,999917878962077846),(735,12885893145),(751,9335137985368415305780),(761,138552692973661),(768,139103321989277),(775,1135030266232471708),(778,2454463750953809599533818548191264),(791,4685900878472496381983),(793,1117009262330716185),(796,29017724957496355706208286),(813,116558702321757),(838,999917878962077875),(849,16980295892),(859,4685981958111478079561),(860,774709306331340932),(910,1017930077441392789),(913,63474551769297054193658676232479154225),(917,63145794036039534116643755205296193581),(922,117661972242528),(932,36573843412016810471006228),(941,1112505669616173108),(952,107763146588212),(976,16711868569),(1005,172883050861806457100675712488001159561236),(1031,2393564521407059343750802237300767),(1034,14020097521899533074524),(1047,139100100599860),(1048,96768030212136),(1049,76171182090801048517583012),(1056,135802303709236),(1058,37783101318059662709833774),(1064,132504910110884),(1070,139104396042404),(1081,139101174472756),(1094,57429843203459589640183950),(1098,139103322218702),(1106,314474552710815725917550682143),(1109,111225861386504544165945392),(1122,124258303909940),(1141,3383655),(1146,136897721409647),(1155,2576175539736601708340871393149008),(1157,3481969),(1160,2353039319605706712966174352154692),(1170,139642339319839),(1176,103915527053364),(1199,90170222338100),(1213,2576158208878172437911143644332064),(1245,1080990367828877417),(1254,279805582297442758076450619465),(1256,2576175539736011340464121482543136),(1259,8855446084306689687696),(1314,954873080286290009),(1318,131956831363177),(1332,37782363340203724858834988),(1333,3416445),(1337,14093884498193834369086),(1350,3383679),(1355,87421443301508),(1360,106115691282591),(1369,63140905975324750946952262498361131036),(1379,3416405),(1392,871547570758171728896317431833),(1401,954848891298914397),(1403,2576175538829538359203331123642448),(1416,16711876823),(1417,972887478728573000),(1418,103364630306868),(1423,309521886338924840862033125405),(1424,1139548159443738676),(1429,85772108210197),(1433,972890232944377992),(1440,106389641527147773028409361),(1446,1013428127148482695),(1447,8322211925),(1462,103363288014900),(1473,63140865388213858150558444841800679468),(1478,116561655111769),(1488,2109610786955935926285395390889992),(1498,139100905914420),(1503,2535603292888472287334577115463712),(1505,15436013655),(1518,2040039),(1520,14020097521899197399100),(1524,106389641527147772021833753),(1526,2535603292888472296343975930331168),(1532,106114684543133),(1535,15348632374980956061728),(1536,16711950537),(1537,559598468327831592215935361044),(1541,11073388584),(1545,16644571177),(1548,99136086609449551411879961),(1555,2292179711696774792755625400336416),(1557,2352999700990719471290941993885716),(1558,1139547609151111280),(1561,3481929),(1565,1139547611097366728),(1589,968384431541919796),(1594,16711753881),(1595,7969709598505209872532),(1605,124807187562548),(1618,124805576818740),(1625,2089209),(1626,2039934),(1627,16711950551),(1629,954846692007223385),(1637,386275075690429627804764799041),(1639,972869339471618183),(1641,968361341596360756),(1658,38388007003775639376035900),(1660,1121506265894813760),(1663,1139542110049198132),(1673,138552693170293),(1701,138548934615101),(1722,135802303840308),(1723,5608481308422950846488),(1726,86321663098932),(1763,10201538625),(1772,2576175539736011340464119670374431),(1813,13872496543862660702281),(1832,14093884491596093440062),(1834,2292184663456931934276724996833312),(1842,16577495204),(1859,16711868617),(1903,139104396001444),(1938,9187487472685860585624),(1993,2292169806060655839924442538180616),(2005,559598469213288835045818826837),(2034,17046642807),(2040,7464233777429770646554098381996108),(2060,2576168111189302646918382388240409),(2071,14093884498193834369118),(2075,933444573054567718107344601165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598599 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x25fc094838d1081 0x27ac3628063001e 0xe4659879f19f2 0x15845e1800d0e3e) (w 0xc5ee89e30046 0x4c00e800913b2 0x2b844bf400f8002 0x30cc3c6801711ba)) (q (w 0x101c35b8c1913d6 0x3c01089e513b6 0x158400489e313b2 0x340098023003a) (w 0xa004c00317ba 0x2052001c00900aa 0x1dd461540098422 0x25a465d8d77096a))) (q (q (w 0x33fc087802912e6 0xbdc21a82770016 0x2ed41c380f1004e 0x11bc6458ca507c6) (w 0x302c00186df1dbe 0x2914589400d8002 0x8da007c5530006 0x1ac1a98ccf01e6)) (q (w 0x20c403f83f308ca 0x47c0418851009e 0x42668c0b013e 0x3c2b48a168023) (w 0x154c008800f948a 0x42009c6670006 0x344c4f340118b1a 0x1dac2a8861717da)))) (q (q (q (w 0xcac197835f0e3a 0xc241a982590632 0xec0a58831009e 0x302c3ad816715e6) (w 0xf24266860f0022 0x43d480030cce 0x2c03b83f2802b 0x540348a3e802f)) (q (w 0x443ad8167002e 0x13344af860f0026 0x199c1e48c0b0006 0x371c4b940138002) (w 0x344f48013002b 0x3c403c401393be 0xc64204832f11b2 0x20c4184835312aa))) (q (q (w 0x59c2b480170076 0x263c00883731412 0x174c266895f0c1e 0x1e5450b89730ef2) (w 0x344f48013010a 0x302c1e486670006 0x275a006c00113be 0x5cc14640118196)) (q (w 0x1fc417825d176a 0x4e000803b1062 0xeec03f825f1769 0x4c005801700ee) (w 0x27a4009c00112be 0x4200ec0011816 0x13c16a84591666 0x31ac00b883100fe))))) (q (q (q (q (w 0x302c4af811f0106 0x154c00780118002 0x42007c6670006 0x245f040118b1a) (w 0x73c03480010ee6 0x24745638a6b1216 0x1dcc4dd879b122e 0x260018af31fca)) (q (w 0x13141b981ff177d 0x28dc4c787790f52 0x276c0048a17147e 0xb7412e82e515e6) (w 0x5c01d883100fe 0x1efc0ad8c0b12be 0x7400780010006 0x199c4ef800d0022))) (q (q (w 0x2404289e68013 0xf2460980150006 0x3630b81de8013 0x26000800904d9) (w 0x322c01d80c71769 0x257c42e8edf002e 0x332a007c0011816 0x462af86210f52)) (q (w 0x3c4f48d1313d6 0x240018085099a 0x32200ac3430002 0x97c03f401d8006) (w 0x440418a4d05ca 0x743b980590966 0x460585330006 0xd0c001808513d6)))) (q (q (q (w 0x279c4b18009002a 0xa8c15380248013 0x460008c0b1062 0x26000800904d9) (w 0x5600481551b8d 0xe3458a8b6d0015 0x344cb401d8002 0x7ec3d48dd917da)) (q (w 0x4bc16880e501c6 0x2dc167835f0036 0x300c3478c8b194a 0x10400e897f1656) (w 0x302c18382771062 0x2774004863302aa 0x27a43d480030be6 0x27ac00483470002))) (q (q (w 0x1dd400a89d9010a 0x302a006c00313ba 0x276400685df068e 0x400a80030012) (w 0x20c40088036801b 0x99c19580710632 0x7e0008c0b071a 0x18541f1818d1499)) (q (w 0x7c4bf865b0a42 0x78c4a382030996 0x2147f286331816 0x240aa803313ca) (w 0x544ec8667001a 0x400189dd0eea 0x3eaa004c009068e 0x1c72006c3331916)))))) (q (q (q (q (q (w 0x322c418801d00e2 0xc1c683070666 0x3200ac0011816 0x3d427f400d8002) (w 0x1a640e68696803b 0x8e4bd87da8043 0x25a2004c00913cd 0x2c444ef402598ea)) (q (w 0xc02e8025169e 0xc4f48c2d13d2 0xc4ee40258012 0x25fc08d8c76804f) (w 0x18844cb8b1f152e 0x278c4f588a50f52 0x15543af88c504da 0x1e8465989df0f46))) (q (q (w 0x174c3bc8bdd0b46 0x40048025004e 0x1844ed402592c6 0x32cc013826d13c6) (w 0x945ee87a113be 0x964b180010012 0xc4f48e870d45 0xe140b940278012)) (q (w 0x66c19940298002 0x9c61d89e88057 0x32013c0090006 0x277c3d489d106be) (w 0x302c6598e8713d6 0x1de43df85f30012 0xd04000800313ba 0x27744ec856d040a)))) (q (q (q (w 0x9400184330552 0x3c92013c0270012 0x199c004879f0f22 0x940aa80270006) (w 0x4605800c804b 0x9601289e4801b 0x9e00080030055 0x1c42268d7d0ee1)) (q (w 0xe82015c0011816 0xc6434b844d054e 0xcbc1998ca50ee2 0x33a017c0011816) (w 0x3c40b5807917fe 0xc4c35c8319065e 0xb1c02382e5051a 0xec418801100fe))) (q (q (w 0x2f744af8017000a 0x1de401283c90e3e 0x154c0048c0b0ba6 0x3c465240058002) (w 0x19e446c802100f2 0x154c0028967098a 0x1d6c01387a306be 0x9400480031816)) (q (w 0x1600085d30ef2 0x860008c0b004d 0x93c039812507f5 0x9e000811b0366) (w 0x9c0058a971119 0xe5c49883c1016a 0x408d814704b6 0x334c03a8830804f))))) (q (q (q (q (w 0x1e8c49885a705ea 0xc60580210eb6 0x3e427f40318002 0x3e4c5d0840507ce) (w 0x23645358ac70ef2 0xce26285d30cf2 0xd64b18c750011 0xde4b187a10011)) (q (w 0x29ac37b86d71705 0xba446c8e55184e 0x1af45c680050cf2 0x13f44e686190c3e) (w 0x17cc48883e504da 0x1de45ee89e30d46 0x2401b89df169e 0xc4ee8025098a))) (q (q (w 0x16000803513b6 0x81c4bf8027128d 0x265c3c6800503fe 0x1adc2f9880f13d6) (w 0x1a8c5e184fd080e 0x2e344ed803713be 0x9b44b189e3006a 0x245ee800313ba)) (q (w 0xa32002c001004a 0x20c4008807f058e 0x460580290056 0x2044a340118f46) (w 0x7ac46c83f31682 0x2cac6a5802f00f2 0x27ac3c680110f46 0x7dc2f981570ef2)))) (q (q (q (w 0x302c74386a313be 0x278c01283c902aa 0xc4ee856d17ba 0xd040008009000a) (w 0x1d6c3cf4011800a 0x2400180111816 0x4600283410002 0x261c4a784cb0185)) (q (w 0x3400f81e306be 0x15b40ab87a913e2 0x7dc2e987791816 0x2efa013c0011d0e) (w 0xa62628be90162 0x7bc4a480311331 0x27b415b80290406 0x554333838d1262))) (q (q (w 0x86000802106be 0x11f45fc882f1541 0x25fa014c001041e 0x841af84c50186) (w 0x1de43d4800d13b6 0x27a42f98787004e 0x302c659803f13d6 0x15b45ee89e3004a)) (q (w 0x2764002800313ba 0x3600080090022 0x278c4ef815703ed 0x14c4cb402197ba) (w 0x17cc2e985d10052 0x278c00686bf0ada 0x3a1c4ed84c517ba 0x1400189dd0042))))))) (q (q (q (q (q (q (w 0x94004801113b2 0x14c1f28ba0804f 0x27a4014899703de 0x13142b68bdd13c6) (w 0x242c39184408053 0x83c45788b5151a 0x186c22e8997003a 0x2bdc483809d2032)) (q (w 0xa43bc87a9018a 0xe34133802d004e 0x1e1c47a86bf0ada 0x18c2628bdd13c6) (w 0x27740108e8713b6 0x444ec80250006 0x4002800d0012 0x242c0198ff08023))) (q (q (w 0x186c46e840b05be 0x3e4c72a83e50c4a 0x7ec053802317d2 0x444bf865b1656) (w 0x3a1c4ed84c500c6 0x55447a87870042 0x1400189dd0ada 0x278c012800d0d7e)) (q (w 0x2465a800917ba 0x26000832a800b 0xc6a006c0010665 0x443940118002) (w 0x860008c8a803b 0x2c82011c0011949 0x46ba40258002 0xa6000875a804f)))) (q (q (q (w 0x872015c0011189 0x4559402d8002 0xc60008244805f 0x257a019c0011815) (w 0x426640358002 0xe600083aa806f 0x92201dc00102b5 0x4136403d8002)) (q (w 0x60008166807f 0xcc01a8b4d002d 0x9c4198e64802f 0x60018000804f) (w 0xea009c0330025 0x135c018403b8006 0xcc00c8453112a 0xc6014879e8033))) (q (q (w 0x9da021c0330006 0xc1c04c80b705a6 0x10e6008042808b 0x15bc000829b19e9) (w 0x11e42f089db0052 0x27a401a897f1a96 0x2774019800f006e 0x279465b89e70006)) (q (w 0x2cc4b1800513c2 0xf242df800513c2 0x144f08cb713ce 0x139c27680868003) (w 0x1a3c01180450036 0x1ea402085e11806 0x20c413b897f1656 0x64183801513d2))))) (q (q (q (q (w 0x15cc0aa89d90066 0x32dc4f38001007e 0x277400289e113ca 0x144f080b30006) (w 0x279c05980428003 0xc0008735001f 0x3a000c00513c2 0x278400089eb010a)) (q (w 0x4ba000c0050006 0x3e001801f0056 0x1a340a580390015 0x1d3c35384010a92) (w 0x1bcc72887e50c2e 0x1a5a005c8eb151a 0x1f1c369835f0042 0xd7c0104015825a))) (q (q (w 0x6653581ed0332 0x1de453488450e55 0x8e25c88aa8037 0xcc3d1875f004d) (w 0x29400b40278b3a 0x279c04280010e3e 0xc00289e1196e 0x1c7c009803a802f)) (q (w 0x2bc4cb40138002 0x278c00583a5124a 0x15bc3cd89150026 0x1dd400b89db04ae) (w 0x279c0428fe500d2 0x1c7c0198cb7006a 0x14cc00189dd0002 0x27844b18589007e)))) (q (q (q (w 0x144f080b3000a 0x1ea42f080148017 0x4400740138eea 0x7400680090042) (w 0x7c4bf801313d2 0x16fc019800313ba 0x29343cd891714d6 0x554000871f014a)) (q (w 0x14cc03480851fca 0x32dc4f385730eea 0x2774005800513c2 0x6c017400d8006) (w 0x6411383ad0c6e 0x27a43d48a73205e 0xc4ee81970c02 0x2764535800513c2))) (q (q (w 0x18ba007c0010de6 0x40bc81b80b906f6 0x15cc3ba87a914e6 0x463798915151a) (w 0x105c3a4840b0d4d 0x243b480250b86 0x2cac00889e9003a 0x278c379800f12fe)) (q (w 0x27841a289d9007a 0x1dd40198155000a 0x23ac48b8ac70ae6 0x24744858915151a) (w 0x438f82571c56 0xc0428fe513ba 0xd144f3400993b6 0x2c00289e1196e)))))) (q (q (q (w 0x8c05186ac801f 0x1bcc31c8493000e 0x278c81782eb0032 0x2764016803d13d2) (w 0x242c0048997001e 0x2b1c53588eb151a 0x38ac48b8915123a 0x15cc00689db04ae)) (q (w 0x279c0428fe500d2 0x438f8033196e 0x144f0800313ba 0x2784059800b0a66) (w 0x9c0184007800a 0x2784000871f0066 0x1c39a89e70d46 0x278405980050006))) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h114 h116 h122 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z4104,Z794,Z794⟩,Z1765,Z2371⟩,⟨⟨Z186,Z3618,Z186,Z186⟩,(R u21 Z1046 21),(R u101 Z1937 101),Z2483⟩,⟨⟨Z475,Z3824,Z475,Z475⟩,Z1220,(R u57 Z2074 57),(R Z2829 u53 53)⟩,⟨⟨(R Z643 u5 5),Z3946,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1529,Z2252,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z815,Z4129,Z815,Z815⟩,Z1808,Z2388⟩,⟨⟨(R Z294 u69 69),Z3666,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2600⟩,⟨⟨Z500,Z3864,Z500,Z500⟩,Z1294,Z2143,Z2862⟩,⟨⟨Z694,Z3972,Z694,Z694⟩,Z1550,Z2268,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u114 Z922 114),Z4167,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1842,Z2411⟩,⟨⟨(R Z349 u69 69),Z3721,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),Z2023,Z2655⟩,⟨⟨(R Z536 u27 27),Z3896,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u28 Z1411 28),Z2203,(R u57 Z2915 57)⟩,⟨⟨Z730,Z4033,Z730,Z730⟩,Z1595,Z2325,Z3178⟩⟩,⟨⟨⟨Z160,Z3546,Z160,Z160⟩,Z972,(R u101 Z1891 101),Z2432⟩,⟨⟨(R u1 Z417 1),Z3763,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1191,Z2051,(R u114 Z2791 114)⟩,⟨⟨Z592,Z3923,Z592,Z592⟩,Z1504,Z2230,(R u121 Z2937 121)⟩,⟨⟨Z777,(R (R Z4056 u27 27) u91 91),Z777,Z777⟩,(R (R Z1658 u92 92) u128 128),Z2348,Z3228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z4111,Z798,Z798⟩,Z1774,Z2375⟩,⟨⟨Z190,Z3635,Z190,Z190⟩,(R u85 Z1062 85),Z1957,(R Z2487 u128 128)⟩,⟨⟨Z479,Z3828,Z479,Z479⟩,Z1225,(R u121 Z2096 121),Z2840⟩,⟨⟨Z656,Z3952,Z656,Z656⟩,Z1536,Z2256,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z819,Z4137,Z819,Z819⟩,(R Z1812 u97 97),Z2392⟩,⟨⟨Z300,Z3680,Z300,Z300⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2616⟩,⟨⟨Z504,Z3874,Z504,Z504⟩,Z1331,(R Z2164 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z702,Z3979,Z702,Z702⟩,Z1562,Z2272,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,Z1851,Z2416⟩,⟨⟨Z379,Z3735,Z379,Z379⟩,(R u85 Z1157 85),Z2030,Z2665⟩,⟨⟨Z545,Z3903,Z545,Z545⟩,(R u21 Z1449 21),Z2218,(R u57 Z2920 57)⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,Z1606,Z2333,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z173,Z3569,Z173,Z173⟩,Z989,(R u37 Z1906 37),Z2437⟩,⟨⟨(R u65 Z443 65),Z3774,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,Z2055,Z2795⟩,⟨⟨Z602,Z3929,Z602,Z602⟩,Z1511,Z2234,(R u121 Z2941 121)⟩,⟨⟨Z781,(R (R Z4063 u27 27) u91 91),Z781,Z781⟩,(R (R Z1735 u33 33) u50 50),Z2354,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3337,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z807,Z4115,Z807,Z807⟩,(R Z1788 u33 33),Z2379⟩,⟨⟨(R Z270 u5 5),Z3652,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u114 Z2574 114)⟩,⟨⟨Z489,Z3833,Z489,Z489⟩,Z1231,(R u121 Z2109 121),Z2850⟩,⟨⟨(R Z668 u69 69),Z3959,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1540,Z2260,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3445,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z823,Z4150,Z823,Z823⟩,(R Z1817 u97 97),Z2399⟩,⟨⟨Z332,Z3708,Z332,Z332⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R Z2642 u116 116)⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,(R Z1339 u122 122),(R Z2169 u122 122),Z2888⟩,⟨⟨Z714,Z4019,Z714,Z714⟩,(R Z1574 u27 27),(R u37 Z2278 37),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z139,Z3517,Z139,Z139⟩,(R Z930 u81 81),(R Z1865 u116 116),Z2424⟩,⟨⟨Z402,Z3749,Z402,Z402⟩,(R u85 Z1167 85),Z2042,(R Z2673 u50 50)⟩,⟨⟨(R Z559 u91 91),Z3909,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1481 85),Z2222,(R u57 Z2924 57)⟩,⟨⟨Z764,Z4046,Z764,Z764⟩,(R Z1630 u64 64),Z2340,Z3204⟩⟩,⟨⟨⟨Z177,Z3608,Z177,Z177⟩,Z1021,(R u37 Z1911 37),(R Z2456 u64 64)⟩,⟨⟨Z459,Z3797,Z459,Z459⟩,Z1205,Z2059,Z2806⟩,⟨⟨(R Z612 u92 92),Z3936,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1515,Z2238,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z785,Z4069,Z785,Z785⟩,(R u114 Z1752 114),Z2361,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z4122,Z811,Z811⟩,Z1798,Z2383⟩,⟨⟨Z288,Z3658,Z288,Z288⟩,(R u21 Z1082 21),(R u37 Z1972 37),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,(R u121 Z1268 121),Z2138,(R Z2855 u117 117)⟩,⟨⟨Z674,Z3966,Z674,Z674⟩,Z1544,Z2264,Z3052⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,Z4163,Z883,Z883⟩,Z1824,Z2404⟩,⟨⟨Z336,Z3715,Z336,Z336⟩,(R u21 Z1130 21),Z2017,Z2646⟩,⟨⟨Z521,Z3883,Z521,Z521⟩,(R u28 Z1407 28),Z2193,(R Z2908 u116 116)⟩,⟨⟨Z721,Z4027,Z721,Z721⟩,Z1583,(R u101 Z2304 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z151,Z3524,Z151,Z151⟩,(R (R Z957 u17 17) u27 27),(R Z1869 u116 116),Z2428⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,(R u85 Z1171 85),Z2046,Z2769⟩,⟨⟨(R u28 Z573 28),Z3917,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u85 Z1490 85),Z2226,(R u57 Z2928 57)⟩,⟨⟨Z773,(R (R Z4050 u27 27) u91 91),Z773,Z773⟩,(R Z1653 u92 92),Z2344,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z182,Z3612,Z182,Z182⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1933 101),(R Z2461 u64 64)⟩,⟨⟨Z466,Z3820,Z466,Z466⟩,Z1216,Z2063,Z2814⟩,⟨⟨(R Z616 u92 92),Z3940,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1519,Z2242,(R u57 Z2952 57)⟩,⟨⟨Z789,Z4076,Z789,Z789⟩,Z1756,Z2367,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3322,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z795,Z4105,Z795,Z795⟩,Z1770,Z2372⟩,⟨⟨Z187,Z3619,Z187,Z187⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R Z2484 u128 128)⟩,⟨⟨Z476,Z3825,Z476,Z476⟩,Z1221,(R u57 Z2076 57),Z2837⟩,⟨⟨Z645,Z3949,Z645,Z645⟩,Z1530,Z2253,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z816,Z4130,Z816,Z816⟩,Z1809,Z2389⟩,⟨⟨(R Z296 u69 69),Z3668,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z2601⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,(R u28 Z1300 28),Z2154,Z2863⟩,⟨⟨Z697,Z3974,Z697,Z697⟩,Z1551,Z2269,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,Z1843,Z2413⟩,⟨⟨(R Z352 u69 69),Z3722,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1144 21),Z2025,Z2656⟩,⟨⟨Z539,Z3897,Z539,Z539⟩,(R u28 Z1412 28),Z2204,(R u57 Z2916 57)⟩,⟨⟨Z736,(R (R Z4034 u27 27) u91 91),Z736,Z736⟩,Z1599,Z2329,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z161,Z3560,Z161,Z161⟩,Z981,(R u101 Z1895 101),Z2433⟩,⟨⟨(R u65 Z434 65),Z3764,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1192,Z2052,(R u114 Z2792 114)⟩,⟨⟨Z593,(R (R Z3924 u27 27) u91 91),Z593,Z593⟩,Z1506,Z2231,(R u121 Z2938 121)⟩,⟨⟨Z778,(R (R Z4058 u27 27) u91 91),Z778,Z778⟩,Z1712,Z2349,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3328,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z804,Z4112,Z804,Z804⟩,Z1775,Z2376⟩,⟨⟨Z258,Z3641,Z258,Z258⟩,(R u85 Z1066 85),Z1958,Z2488⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,Z1226,(R u121 Z2100 121),Z2841⟩,⟨⟨Z657,Z3954,Z657,Z657⟩,Z1537,Z2257,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z87,Z3430,Z87,Z87⟩,⟨Z820,Z4138,Z820,Z820⟩,(R Z1813 u97 97),Z2394⟩,⟨⟨(R Z323 u5 5),Z3689,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2618⟩,⟨⟨Z505,Z3875,Z505,Z505⟩,(R (R Z1336 u92 92) u122 122),(R Z2166 u122 122),(R Z2881 u64 64)⟩,⟨⟨Z703,Z3980,Z703,Z703⟩,Z1563,Z2273,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u114 Z927 114),Z1855,Z2418⟩,⟨⟨Z399,Z3737,Z399,Z399⟩,(R u85 Z1158 85),Z2031,Z2666⟩,⟨⟨Z547,Z3906,Z547,Z547⟩,(R u21 Z1456 21),Z2219,(R u57 Z2921 57)⟩,⟨⟨Z751,Z4040,Z751,Z751⟩,Z1609,Z2335,Z3183⟩⟩,⟨⟨⟨Z174,Z3570,Z174,Z174⟩,Z1012,(R u37 Z1907 37),Z2439⟩,⟨⟨(R u65 Z447 65),Z3784,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2056,(R u114 Z2796 114)⟩,⟨⟨Z604,Z3930,Z604,Z604⟩,Z1512,Z2235,(R u121 Z2942 121)⟩,⟨⟨Z782,(R (R Z4064 u27 27) u91 91),Z782,Z782⟩,(R (R Z1737 u33 33) u50 50),Z2356,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3339,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4117,Z808,Z808⟩,(R Z1791 u33 33),Z2380⟩,⟨⟨Z284,Z3653,Z284,Z284⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R u114 Z2586 114)⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,Z1232,Z2117,Z2852⟩,⟨⟨(R Z669 u69 69),Z3960,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1541,Z2261,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z824,Z4152,Z824,Z824⟩,Z1818,Z2400⟩,⟨⟨Z333,Z3710,Z333,Z333⟩,(R u85 Z1112 85),Z2009,(R Z2643 u116 116)⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2170,Z2901⟩,⟨⟨Z718,Z4022,Z718,Z718⟩,(R Z1576 u27 27),(R u37 Z2287 37),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,Z936,Z1866,Z2425⟩,⟨⟨Z403,Z3752,Z403,Z403⟩,(R u85 Z1168 85),Z2043,Z2753⟩,⟨⟨(R Z564 u91 91),Z3914,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u85 Z1482 85),Z2223,(R u57 Z2925 57)⟩,⟨⟨Z768,Z4047,Z768,Z768⟩,Z1635,Z2341,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z178,Z3609,Z178,Z178⟩,Z1027,(R u37 Z1913 37),(R Z2458 u64 64)⟩,⟨⟨Z460,Z3810,Z460,Z460⟩,Z1213,Z2060,Z2811⟩,⟨⟨Z613,Z3937,Z613,Z613⟩,Z1516,Z2239,(R u57 Z2947 57)⟩,⟨⟨Z786,Z4070,Z786,Z786⟩,Z1753,Z2362,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3385,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z812,Z4123,Z812,Z812⟩,Z1799,Z2385⟩,⟨⟨Z289,Z3661,Z289,Z289⟩,(R u21 Z1083 21),(R u37 Z1973 37),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,(R u121 Z1271 121),Z2139,(R Z2856 u117 117)⟩,⟨⟨Z678,Z3969,Z678,Z678⟩,Z1545,Z2265,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z4164,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z1830,Z2406⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,(R u21 Z1131 21),Z2019,Z2652⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,(R u28 Z1408 28),Z2194,(R Z2909 u128 128)⟩,⟨⟨Z723,Z4030,Z723,Z723⟩,Z1587,(R u101 Z2310 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z154,Z3525,Z154,Z154⟩,(R (R Z962 u17 17) u27 27),(R Z1870 u116 116),Z2429⟩,⟨⟨(R u1 Z408 1),Z3760,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,Z2048,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z576,Z3918,Z576,Z576⟩,(R u85 Z1493 85),Z2227,(R u57 Z2929 57)⟩,⟨⟨Z774,(R (R Z4053 u27 27) u91 91),Z774,Z774⟩,(R (R Z1654 u92 92) u128 128),Z2345,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z183,Z3613,Z183,Z183⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1934 101),Z2472⟩,⟨⟨Z469,Z3821,Z469,Z469⟩,Z1217,Z2064,Z2815⟩,⟨⟨(R Z617 u92 92),Z3943,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1520,Z2243,(R u57 Z2953 57)⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,(R u114 Z1757 114),Z2368,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4107,Z796,Z796⟩,Z1771,Z2373⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),(R Z2485 u128 128)⟩,⟨⟨Z477,Z3826,Z477,Z477⟩,Z1222,(R u57 Z2080 57),Z2838⟩,⟨⟨Z647,Z3950,Z647,Z647⟩,Z1532,Z2254,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z817,Z4132,Z817,Z817⟩,Z1810,Z2390⟩,⟨⟨(R Z297 u69 69),Z3670,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1987 101),Z2606⟩,⟨⟨Z502,Z3868,Z502,Z502⟩,Z1313,Z2156,Z2865⟩,⟨⟨Z698,Z3977,Z698,Z698⟩,Z1553,Z2270,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u114 Z924 114),Z1844,Z2414⟩,⟨⟨Z363,Z3724,Z363,Z363⟩,Z1154,Z2028,Z2657⟩,⟨⟨Z542,Z3901,Z542,Z542⟩,(R u28 Z1413 28),Z2214,(R u57 Z2917 57)⟩,⟨⟨Z747,Z4035,Z747,Z747⟩,(R Z1600 u91 91),Z2330,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z162,Z3564,Z162,Z162⟩,(R (R Z983 u81 81) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2434⟩,⟨⟨(R u65 Z437 65),Z3769,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1196,Z2053,Z2793⟩,⟨⟨Z595,Z3925,Z595,Z595⟩,Z1507,Z2232,(R u121 Z2939 121)⟩,⟨⟨Z779,(R (R Z4061 u27 27) u91 91),Z779,Z779⟩,Z1723,Z2351,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨Z805,Z4113,Z805,Z805⟩,Z1782,Z2377⟩,⟨⟨Z261,Z3645,Z261,Z261⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,Z1227,(R u121 Z2102 121),Z2842⟩,⟨⟨Z660,Z3957,Z660,Z660⟩,Z1538,Z2258,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨Z821,Z4139,Z821,Z821⟩,(R Z1814 u97 97),Z2395⟩,⟨⟨(R Z326 u5 5),Z3690,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2619⟩,⟨⟨Z506,Z3876,Z506,Z506⟩,(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),(R Z2884 u64 64)⟩,⟨⟨Z705,Z4017,Z705,Z705⟩,Z1569,Z2275,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u114 Z928 114),Z1859,Z2420⟩,⟨⟨Z400,Z3742,Z400,Z400⟩,(R u85 Z1159 85),Z2034,Z2667⟩,⟨⟨Z551,Z3907,Z551,Z551⟩,(R u21 Z1458 21),Z2220,(R u57 Z2922 57)⟩,⟨⟨Z756,Z4041,Z756,Z756⟩,(R u28 Z1611 28),Z2336,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z175,Z3598,Z175,Z175⟩,Z1016,(R u37 Z1908 37),Z2444⟩,⟨⟨(R u65 Z449 65),Z3787,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2057,(R u114 Z2797 114)⟩,⟨⟨Z606,Z3931,Z606,Z606⟩,Z1513,Z2236,(R u121 Z2943 121)⟩,⟨⟨Z783,Z4067,Z783,Z783⟩,Z1749,Z2358,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z809,Z4120,Z809,Z809⟩,Z1796,Z2381⟩,⟨⟨Z285,Z3654,Z285,Z285⟩,(R u21 Z1079 21),(R u37 Z1970 37),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z492,Z3858,Z492,Z492⟩,(R u57 Z1245 57),Z2122,(R Z2853 u117 117)⟩,⟨⟨(R Z670 u69 69),Z3964,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1542,Z2262,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3447,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z825,Z4153,Z825,Z825⟩,Z1819,Z2401⟩,⟨⟨Z334,Z3712,Z334,Z334⟩,Z1128,Z2011,(R Z2644 u116 116)⟩,⟨⟨Z516,Z3881,Z516,Z516⟩,(R u28 Z1405 28),Z2191,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z719,Z4023,Z719,Z719⟩,(R Z1578 u27 27),(R u37 Z2290 37),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z148,Z3521,Z148,Z148⟩,Z943,(R Z1867 u116 116),Z2426⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,(R u85 Z1169 85),Z2044,Z2767⟩,⟨⟨Z565,Z3915,Z565,Z565⟩,(R u85 Z1487 85),Z2224,(R u57 Z2926 57)⟩,⟨⟨Z771,Z4048,Z771,Z771⟩,Z1640,Z2342,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z179,Z3610,Z179,Z179⟩,(R Z1036 u92 92),Z1931,(R Z2459 u64 64)⟩,⟨⟨Z463,Z3816,Z463,Z463⟩,Z1214,Z2061,Z2812⟩,⟨⟨(R Z614 u92 92),Z3938,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1517,Z2240,(R u57 Z2949 57)⟩,⟨⟨Z787,Z4072,Z787,Z787⟩,(R u114 Z1754 114),Z2365,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z813,Z4124,Z813,Z813⟩,Z1800,Z2386⟩,⟨⟨Z290,Z3663,Z290,Z290⟩,(R u21 Z1084 21),(R u37 Z1974 37),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z498,Z3862,Z498,Z498⟩,(R u121 Z1280 121),Z2140,(R Z2858 u117 117)⟩,⟨⟨Z683,Z3970,Z683,Z683⟩,Z1546,Z2266,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z4165,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z1839,Z2408⟩,⟨⟨Z344,Z3718,Z344,Z344⟩,(R u21 Z1133 21),Z2020,Z2653⟩,⟨⟨Z530,Z3886,Z530,Z530⟩,(R u28 Z1409 28),Z2195,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z724,Z4031,Z724,Z724⟩,Z1588,(R u101 Z2311 101),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z156,Z3539,Z156,Z156⟩,Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2430⟩,⟨⟨(R u1 Z411 1),Z3761,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,Z2049,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u28 Z582 28),Z3919,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1496,Z2228,(R u121 Z2935 121)⟩,⟨⟨Z775,(R (R Z4054 u27 27) u91 91),Z775,Z775⟩,(R (R Z1655 u92 92) u128 128),Z2346,Z3211⟩⟩,⟨⟨⟨Z184,Z3614,Z184,Z184⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1935 101),Z2474⟩,⟨⟨Z472,Z3822,Z472,Z472⟩,Z1218,(R u57 Z2067 57),Z2823⟩,⟨⟨Z621,Z3944,Z621,Z621⟩,Z1521,Z2250,(R u57 Z2956 57)⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,(R u114 Z1758 114),Z2369,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4110,Z797,Z797⟩,Z1773,Z2374⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R Z2486 u128 128)⟩,⟨⟨Z478,Z3827,Z478,Z478⟩,Z1223,(R u121 Z2093 121),Z2839⟩,⟨⟨Z648,Z3951,Z648,Z648⟩,Z1533,Z2255,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3425,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z818,Z4134,Z818,Z818⟩,Z1811,Z2391⟩,⟨⟨(R Z298 u69 69),Z3672,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2615⟩,⟨⟨Z503,Z3873,Z503,Z503⟩,Z1319,Z2158,Z2869⟩,⟨⟨Z700,Z3978,Z700,Z700⟩,Z1557,Z2271,Z3105⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u114 Z925 114),Z1845,Z2415⟩,⟨⟨Z376,Z3733,Z376,Z376⟩,(R u85 Z1156 85),Z2029,Z2664⟩,⟨⟨Z543,(R (R Z3902 u27 27) u91 91),Z543,Z543⟩,(R u28 Z1414 28),Z2217,(R u57 Z2919 57)⟩,⟨⟨Z748,Z4038,Z748,Z748⟩,(R Z1605 u91 91),Z2332,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z172,Z3566,Z172,Z172⟩,(R (R Z988 u81 81) u91 91),Z1905,Z2435⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,Z2054,Z2794⟩,⟨⟨Z598,Z3928,Z598,Z598⟩,Z1510,Z2233,(R u121 Z2940 121)⟩,⟨⟨Z780,(R (R Z4062 u27 27) u91 91),Z780,Z780⟩,Z1727,Z2353,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3333,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z806,Z4114,Z806,Z806⟩,Z1785,Z2378⟩,⟨⟨Z262,Z3651,Z262,Z262⟩,Z1076,(R u37 Z1960 37),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z488,Z3831,Z488,Z488⟩,Z1228,(R u121 Z2106 121),Z2849⟩,⟨⟨(R Z665 u69 69),Z3958,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1539,Z2259,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z822,Z4140,Z822,Z822⟩,(R Z1815 u97 97),Z2398⟩,⟨⟨Z331,Z3707,Z331,Z331⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R Z2641 u116 116)⟩,⟨⟨Z507,Z3878,Z507,Z507⟩,(R (R Z1338 u92 92) u122 122),(R Z2168 u122 122),(R Z2885 u64 64)⟩,⟨⟨Z713,(R (R Z4018 u27 27) u91 91),Z713,Z713⟩,Z1573,Z2276,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3515,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u114 Z929 114),Z1862,Z2421⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,(R u85 Z1166 85),Z2035,(R Z2669 u50 50)⟩,⟨⟨Z556,Z3908,Z556,Z556⟩,(R u85 Z1475 85),Z2221,(R u57 Z2923 57)⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,(R u28 Z1612 28),Z2339,Z3193⟩⟩,⟨⟨⟨Z176,Z3604,Z176,Z176⟩,Z1018,(R u37 Z1910 37),Z2450⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,Z1203,Z2058,(R Z2803 u117 117)⟩,⟨⟨Z609,Z3933,Z609,Z609⟩,Z1514,Z2237,(R u121 Z2944 121)⟩,⟨⟨Z784,Z4068,Z784,Z784⟩,(R u114 Z1750 114),Z2359,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,Z4121,Z810,Z810⟩,Z1797,Z2382⟩,⟨⟨Z287,Z3656,Z287,Z287⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,(R (R Z1256 u17 17) u27 27),Z2135,(R Z2854 u117 117)⟩,⟨⟨Z671,(R (R Z3965 u27 27) u91 91),Z671,Z671⟩,Z1543,Z2263,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3449,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z827,Z4162,Z827,Z827⟩,Z1822,Z2402⟩,⟨⟨Z335,Z3713,Z335,Z335⟩,Z1129,Z2016,(R Z2645 u116 116)⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,(R u28 Z1406 28),Z2192,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z720,Z4025,Z720,Z720⟩,Z1582,Z2299,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z150,Z3522,Z150,Z150⟩,Z955,(R Z1868 u116 116),Z2427⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,(R u85 Z1170 85),Z2045,Z2768⟩,⟨⟨Z566,Z3916,Z566,Z566⟩,(R u85 Z1488 85),Z2225,(R u57 Z2927 57)⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1646,Z2343,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z181,Z3611,Z181,Z181⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1932 101),(R Z2460 u64 64)⟩,⟨⟨Z465,Z3817,Z465,Z465⟩,Z1215,Z2062,Z2813⟩,⟨⟨(R Z615 u92 92),Z3939,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1518,Z2241,(R u57 Z2950 57)⟩,⟨⟨Z788,Z4075,Z788,Z788⟩,(R u114 Z1755 114),Z2366,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z814,Z4126,Z814,Z814⟩,Z1801,Z2387⟩,⟨⟨Z291,Z3665,Z291,Z291⟩,(R u21 Z1085 21),Z1983,Z2594⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,Z1288,Z2141,Z2859⟩,⟨⟨Z688,Z3971,Z688,Z688⟩,Z1547,Z2267,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,Z4166,Z920,Z920⟩,Z1840,Z2409⟩,⟨⟨Z346,Z3719,Z346,Z346⟩,(R u21 Z1140 21),Z2022,Z2654⟩,⟨⟨(R Z533 u27 27),Z3895,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u28 Z1410 28),Z2201,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z727,Z4032,Z727,Z727⟩,Z1589,(R u101 Z2317 101),Z3158⟩⟩,⟨⟨⟨Z159,Z3545,Z159,Z159⟩,Z969,(R u101 Z1889 101),Z2431⟩,⟨⟨(R u1 Z414 1),Z3762,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1189,Z2050,(R u114 Z2790 114)⟩,⟨⟨Z587,Z3922,Z587,Z587⟩,Z1500,Z2229,(R u121 Z2936 121)⟩,⟨⟨Z776,(R (R Z4055 u27 27) u91 91),Z776,Z776⟩,(R (R Z1657 u92 92) u128 128),Z2347,Z3225⟩⟩,⟨⟨⟨Z185,Z3615,Z185,Z185⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R Z2482 u128 128)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,Z1219,(R u57 Z2070 57),Z2824⟩,⟨⟨Z622,(R (R Z3945 u27 27) u91 91),Z622,Z622⟩,Z1527,Z2251,Z2999⟩,⟨⟨Z793,Z4103,Z793,Z793⟩,(R Z1760 u97 97),Z2370,Z3319⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
