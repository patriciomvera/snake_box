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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1695823) (lf 13208400242012121219110)) (node (node (lf 95118293049477) (lf 131951059927056) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446957) (lf 102762089264516544363790356) (lf 1007735)) (node (node (lf 7822122132367603810436) (lf 1884262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570745373) (lf 136904298930329) (lf 139104127525053)) (node (lf 1302559) (lf 14295834821) (lf 69825364451415) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 13893165199) (lf 1646761)) (node (node (lf 927837190414786694) (lf 136349643374616) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030800529) (lf 103367511432038389123694614) (lf 1859795)) (node (node (lf 711652314142883974) (lf 123158724870216) (lf 711652314142883974) (lf 711652314142883974)) (lf 139100905971869) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 35736342749213) (lf 12027736546106405347334) (lf 140202833862863) (lf 3522857))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 101553901350691461298487312) (lf 1135039063399170220)) (node (node (lf 14161207443) (lf 98966650126366) (lf 14161207443) (lf 14161207443)) (lf 99517749035156) (lf 66526963769431) (lf 7986798679)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200686117039) (lf 68725718556701) (lf 141304224751809)) (node (lf 88521357631633) (lf 12101460473106039095364) (lf 53332689952801) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 8855446076609772716176) (lf 1080995317645164718)) (node (node (lf 86321931657363) (lf 138549740404776) (lf 86321931657363) (lf 86321931657363)) (lf 12685107355) (lf 119311441764553) (lf 8523833435)) (node (lf 33537319477275) (lf 141300197728433) (lf 9298167940976811344076) (lf 3252619)) (node (lf 123705863905425) (lf 5436448837) (lf 9445746397716005191840) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 6375989319) (lf 1974503)) (node (node (lf 918828892453732493) (lf 85772107743256) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446929) (lf 121510599237781) (lf 1007715)) (node (node (lf 47830836387863) (lf 2080894) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472891) (lf 9150562459341049888920) (lf 1139548160517701820)) (node (lf 86441664369572614550765582) (lf 117111747289221) (lf 52232641437727) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 8781650092566125265038) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 92369446043676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1378133375302656018) (lf 122609976533143) (lf 8389599349)) (node (node (lf 1677910037) (lf 138551887888456) (lf 1677910037) (lf 1677910037)) (lf 1564735) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 53328528793617) (lf 127008023060679) (lf 122610245099679) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 132506252353743) (lf 62129856897071)) (node (node (lf 1220629) (lf 116558836432926) (lf 1220629) (lf 1220629)) (lf 8120705077) (lf 66526426882073) (lf 17114783975)) (node (node (lf 972865490711117960) (lf 138553498501216) (lf 972865490711117960) (lf 972865490711117960)) (lf 864796144299262110) (lf 139103322218715) (lf 141303956250849)) (node (lf 106113677910169) (lf 14027399367) (lf 12986944728738600517664) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 5704933395) (lf 1657386792662171728)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 12550824091) (lf 136904298930391) (lf 16980598971)) (node (lf 103914654638235) (lf 1153027620231151792) (lf 9298154428528259072156) (lf 3350935)) (node (lf 1315075283132653572) (lf 7315497029) (lf 23757373539) (lf 3211601)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (lf 126455515504774) (lf 6375989263) (lf 16175128745)) (node (node (lf 87420906365063) (lf 1245208) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 990909030104334484) (lf 111830139851395718072385586)) (node (node (lf 10256524826167014998022) (lf 123158187999296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115557138605) (lf 6376087635) (lf 69826975227999)) (node (lf 7010483411371519295630) (lf 1630279) (lf 105785658228184424664121374) (lf 3326241))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 62128917192783) (lf 1639371844329504812)) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 9076770979996205891734) (lf 8389566517)) (node (node (lf 88520954929301) (lf 126458065109076) (lf 88520954929301) (lf 88520954929301)) (lf 69823216705567) (lf 53332555767885) (lf 141304359002337)) (node (lf 35736342732817) (lf 127008023044231) (lf 140202699579551) (lf 3178813))) (node (node (node (lf 40133852209159) (lf 3539321) (lf 40133852209159) (lf 40133852209159)) (lf 8707709976289488437388) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 131951999451166) (lf 46732801122323) (lf 46732801122323)) (lf 4362412057) (lf 66526426865737) (lf 1693419988264583256)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 4362592289) (lf 123709890928845) (lf 9482770506747171700960)) (node (lf 123708011454623) (lf 119311039013001) (lf 141302345490649) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 85771570872336) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 14698586323) (lf 1657386792527724592)) (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311931) (lf 123709622493385) (lf 68726792364093)) (node (lf 103914386137229) (lf 1613893) (lf 69825498701915) (lf 3547567)) (node (lf 99517145063557) (lf 15906513101) (lf 1941669) (lf 3473749)))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 14966989007) (lf 1974473)) (node (node (lf 113810124972175) (lf 117657945423896) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 103366625961301253300994070) (lf 2023603)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472877) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 8191210140627843072142) (lf 47833655336967) (lf 123710025195679) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 4094009357) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 103915996995749) (lf 53332287348821) (lf 8121147495)) (node (node (lf 119307817394325) (lf 139652204838996) (lf 119307817394325) (lf 119307817394325)) (lf 11732696719620923834398) (lf 53332555702301) (lf 141304358904001)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 9371954918371161129118) (lf 3277119))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 8855446076609906966728) (lf 140203773452463)) (node (node (lf 46731190509573) (lf 1376296) (lf 46731190509573) (lf 46731190509573)) (lf 4228358203) (lf 53332287234073) (lf 2056315)) (node (node (lf 981886983952629915) (lf 139654620758136) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691323553) (lf 139103322218653) (lf 3162371)) (node (lf 106113677893777) (lf 1794253) (lf 123709890961569) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688745) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 1638472) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311917) (lf 119311307448473) (lf 14020088513050138345532)) (node (lf 8117288054694580748428) (lf 1459212463857246212) (lf 53332690001951) (lf 3522833)) (node (lf 12148121765) (lf 15906611405) (lf 1892455) (lf 3408215))))) (node (node (node (node (node (lf 141838207991812) (lf 3391835) (lf 141838207991812) (lf 141838207991812)) (lf 56628003266567) (lf 5436465223) (lf 13208400238163494748198)) (node (node (lf 774704907479523460) (lf 136349106503696) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416572945) (lf 102762974726248130400632852) (lf 974947)) (node (node (lf 7822230220957683957892) (lf 1966192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 95507501207548606221221916) (lf 136903761928345) (lf 1153060609606910172)) (node (lf 34636831121435) (lf 117111478853765) (lf 52232909938719) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 16040845519) (lf 16712081609)) (node (node (lf 44533509398543) (lf 138548666662936) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607889) (lf 122610110882003) (lf 1859763)) (node (node (lf 963857191810515078) (lf 126457259802696) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100905906333) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 53328528793629) (lf 12027736550504854511622) (lf 123710025097375) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 123709085573321) (lf 1957999)) (node (node (lf 12013756563) (lf 1294366) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 53332287348761) (lf 17114800375)) (node (node (lf 972865490711134356) (lf 126458870415456) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200686117023) (lf 105181121531399715726917660) (lf 141304224686305)) (node (lf 106113677910173) (lf 12101460469257547055112) (lf 53332555735073) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 1728595) (lf 1974385)) (node (node (lf 99516071190675) (lf 1474612) (lf 99516071190675) (lf 99516071190675)) (lf 16845873339) (lf 136903762043093) (lf 8523833403)) (node (lf 33537319477269) (lf 141300197728417) (lf 8265136760400524181660) (lf 3260675)) (node (lf 123708011454617) (lf 6241787981) (lf 9445746397716005126304) (lf 3342667)))) (node (node (node (node (lf 9798992004) (lf 3318163) (lf 9798992004) (lf 9798992004)) (lf 127004935774343) (lf 7449731143) (lf 2040039)) (node (node (lf 918828892453707908) (lf 86871619387416) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 990910679573217476) (lf 1007699)) (node (node (lf 47830433718279) (lf 109964048269376) (lf 47830433718279) (lf 47830433718279)) (lf 103916399665309) (lf 9150593986187708924056) (lf 1153060608667254972)) (node (lf 88521357615255) (lf 13758931077) (lf 69825364418591) (lf 3522841))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1712209) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 98966515908636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 9076798002144061571270) (lf 8121131093)) (node (node (lf 18143619751945) (lf 139651399532616) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956091) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 53330676293663) (lf 118210990497927) (lf 140202699612319) (lf 3440943))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 123709085573265) (lf 69826572574799)) (node (node (lf 15944596496403) (lf 117658348077086) (lf 15944596496403) (lf 15944596496403)) (lf 3557105689) (lf 53332287332425) (lf 17114783959)) (node (node (lf 10404369013426366930962) (lf 139653010145376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1144019321196232862) (lf 139103053766869) (lf 141303956250817)) (node (lf 123705863954585) (lf 13490512009) (lf 12986944728738600452128) (lf 3342661))) (node (node (node (lf 92919001325701) (lf 3441023) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 6107619411) (lf 1657386792662171696)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 16845856923) (lf 123709622509721) (lf 17114816731)) (node (lf 86322065875085) (lf 1153027620231151776) (lf 9298167940976408625308) (lf 3416479)) (node (lf 1315079681447600132) (lf 7315628109) (lf 1892579) (lf 3375445)))) (node (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 7449731087) (lf 16711999689)) (node (node (lf 96216999387271) (lf 105563317338136) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 990910679573102740) (lf 2056439)) (node (node (lf 87421443301523) (lf 126456722931776) (lf 87421443301523) (lf 87421443301523)) (lf 106115557138589) (lf 8255168603) (lf 14093884496544902529118)) (node (lf 8191075032088930599054) (lf 47834058006599) (lf 105785658223678075989245982) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 53331750395977) (lf 1639378441399271468)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 9076798002144061472918) (lf 7852433461)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (lf 69823216607263) (lf 68725987057749) (lf 141304359002305)) (node (lf 53328528777233) (lf 963883583378350214) (lf 140202699514015) (lf 3326269))) (node (node (node (lf 40134925950983) (lf 3187075) (lf 40134925950983) (lf 40134925950983)) (lf 1433647) (lf 132506252353737) (lf 13503521126143398363182)) (node (node (lf 46731190542357) (lf 136350046027806) (lf 46731190542357) (lf 46731190542357)) (lf 8120705065) (lf 48933972287513) (lf 16712130777)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 11806208975238779502624) (lf 139103322218709) (lf 9482770506746634698944)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 141302345490593) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 86871082516496) (lf 110512261243017) (lf 110512261243017)) (lf 16040452239) (lf 14295916691) (lf 16175194349)) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (lf 68723570860085) (lf 136904298930389) (lf 14020088513050675347548)) (node (lf 121506572181645) (lf 46734412161093) (lf 53332690034719) (lf 3383707)) (node (lf 12148088997) (lf 14027432077) (lf 1613989) (lf 3490133)))) (node (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 16040730831) (lf 1974441)) (node (node (lf 96217938911367) (lf 123155503644696) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607917) (lf 103367511432038939215151126) (lf 2056419)) (node (node (lf 118207768879239) (lf 139650862661696) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472861) (lf 14967070931) (lf 14093884494345342271550)) (node (lf 1318945) (lf 56629748359175) (lf 123710025162959) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 48934106603593) (lf 8121147479)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 106115691405471) (lf 68725987057693) (lf 141304358772929)) (node (lf 53330676293649) (lf 1646665) (lf 1843297) (lf 3309887))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 8265082710607389065360) (lf 140203773255855)) (node (node (lf 46732801187861) (lf 105564391079976) (lf 46732801187861) (lf 46732801187861)) (lf 8254890043) (lf 66526963769369) (lf 8523849851)) (node (node (lf 981886983818403986) (lf 139654889193596) (lf 981886983818403986) (lf 981886983818403986)) (lf 141300197744817) (lf 139103053717709) (lf 3187075)) (node (lf 123705863938193) (lf 1794255) (lf 141302345474209) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 51132995625029) (lf 1007733)) (node (node (lf 117108525670533) (lf 1736788) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311901) (lf 136903762026649) (lf 14020088509751603462204)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 69825498701903) (lf 3178773)) (node (lf 11611185285) (lf 14832738445) (lf 61029808365639) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (lf 1324083581899038726) (lf 6376005711) (lf 13208400242012120989734)) (node (node (lf 918820095555379332) (lf 138548129792016) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446953) (lf 102762974708232082422267924) (lf 974931)) (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (lf 106115557187765) (lf 9150593986187843240136) (lf 1153060609606910140)) (node (lf 34636696870935) (lf 13490495621) (lf 69825364451359) (lf 3326231))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 14966972559) (lf 16174882985)) (node (node (lf 82209907429028706310520840) (lf 139648178307096) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8855234388183685070992) (lf 135804653084887) (lf 1728691)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (lf 7084401006900703232156) (lf 1810525) (lf 9445881521099733975230)) (node (lf 53328528793625) (lf 118211393167559) (lf 140202833862815) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 132505178595529) (lf 69826572574823)) (node (node (lf 14161240211) (lf 105563719991326) (lf 14161240211) (lf 14161240211)) (lf 103366241058964) (lf 66526426882121) (lf 16712130791)) (node (node (lf 972861642219094152) (lf 131956428636256) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 141304224686273)) (node (lf 123705863954589) (lf 12101460473106039095304) (lf 12986944728738600517712) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 5839167571) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (lf 12819325083) (lf 119311441764505) (lf 17114833147)) (node (lf 33537050976269) (lf 141300197630113) (lf 9298167940976811344028) (lf 3293443)) (node (lf 123708011454609) (lf 7315529805) (lf 9445746397715736690848) (lf 3359055)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 5302181903) (lf 1892553)) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 990910679573217428) (lf 1007667)) (node (node (lf 47830836371475) (lf 116561118134336) (lf 47830836371475) (lf 47830836371475)) (lf 139100906021045) (lf 1794139) (lf 2089087)) (node (lf 87421577519247) (lf 14295801989) (lf 69825364353055) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 53331750412361) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 1277980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 8191327264458147414166) (lf 8121131061)) (node (node (lf 2214797321) (lf 117661971955796) (lf 2214797321) (lf 2214797321)) (lf 69823350956079) (lf 68725718605909) (lf 141304359002361)) (node (lf 18143888220177) (lf 118211393151111) (lf 140202699579599) (lf 3309875))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 123709085556937) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 123155906297886) (lf 46730922074131) (lf 46730922074131)) (lf 8120606761) (lf 66526963769429) (lf 16577781975)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 1581121) (lf 121510733455517) (lf 141303956119745)) (node (lf 106113677910161) (lf 14027399365) (lf 12986944728738332016672) (lf 3227975))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 5839151123) (lf 13577312605488510795824)) (node (node (lf 86321931657349) (lf 126455917625396) (lf 86321931657349) (lf 86321931657349)) (lf 9224227824150620029082) (lf 119311441666201) (lf 17114816699)) (node (lf 103914386186381) (lf 1153027620231053472) (lf 1826911) (lf 3449251)) (node (lf 99517413531813) (lf 14027432133) (lf 15906660517) (lf 3391829)))) (node (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (lf 3288670247) (lf 100949364644900102929432590) (lf 15503794345)) (node (node (lf 113809185431687) (lf 109961363914776) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766697) (lf 1761367) (lf 2023651)) (node (node (lf 118207768879251) (lf 131954281152576) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472885) (lf 104576584825608357357961242) (lf 14093884496544902529086)) (node (lf 8191210140627843104918) (lf 56630151028807) (lf 123710025195735) (lf 3326245))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 62128917192781) (lf 16980517101)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 4094074901) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 119307280507029) (lf 136353669906516) (lf 119307280507029) (lf 119307280507029)) (lf 11732417495893935505438) (lf 53332555767837) (lf 141304358969569)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 9371954918371161194702) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 123709085524113) (lf 140203907735783)) (node (node (lf 46730922074117) (lf 138549069316126) (lf 46730922074117) (lf 46730922074117)) (lf 8120705049) (lf 66526426865689) (lf 17249018073)) (node (node (lf 837756402579759250) (lf 138554572243056) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691421857) (lf 123709890928797) (lf 9482770504547611443392)) (node (lf 106113677893785) (lf 181425459019852) (lf 123709890961617) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 98965710602256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8781505959783715618958) (lf 14698602707) (lf 132507192107185)) (node (node (lf 117108257235077) (lf 139650057355316) (lf 117108257235077) (lf 117108257235077)) (lf 68723570860061) (lf 123709622493337) (lf 14020088513050675347516)) (node (lf 121508719730837) (lf 46734143692805) (lf 53332690001999) (lf 3211529)) (node (lf 11342749829) (lf 14832738501) (lf 15906414757) (lf 3539285)))) (node (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (lf 11342749833) (lf 14966972615) (lf 2040009)) (node (node (lf 113810124955783) (lf 126454038577176) (lf 113810124955783) (lf 113810124955783)) (lf 106114751733905) (lf 103367511405016791359471638) (lf 2056403)) (node (node (lf 118208171532435) (lf 116561655005256) (lf 118208171532435) (lf 118208171532435)) (lf 103915996946589) (lf 16846151899) (lf 115457101795695841518534718)) (node (lf 18144022470681) (lf 56630687948871) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 62128917192721) (lf 16980484301)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 103366241173668) (lf 66526426882133) (lf 8523800679)) (node (node (lf 119307817394313) (lf 131955757547606) (lf 119307817394313) (lf 119307817394313)) (lf 140200686117051) (lf 68725718556749) (lf 141304224751857)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 53332690051153) (lf 3326271))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 8855378520966094717072) (lf 1144046262788341966)) (node (node (lf 46732801122309) (lf 123156577386536) (lf 46732801122309) (lf 46732801122309)) (lf 4228341811) (lf 66526426767385) (lf 8389615707)) (node (lf 981886983952621714) (lf 141300197744801) (lf 121510330736797) (lf 3195139)) (node (lf 123708011454621) (lf 14631420108) (lf 9445746397716005191888) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 51132995510293) (lf 958563)) (node (node (lf 117110136348821) (lf 1753174) (lf 117110136348821) (lf 117110136348821)) (lf 68723570810925) (lf 136904298930377) (lf 141304224768189)) (node (lf 8117414157133615939724) (lf 13758963909) (lf 53332689936415) (lf 3326229)) (node (lf 12148056197) (lf 15906480269) (lf 61029808136231) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 1324114368627269638) (lf 7449747535) (lf 9076870067985174806694)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 102762974726248130400518164) (lf 974899)) (node (node (lf 47830433718291) (lf 2064508) (lf 47830433718291) (lf 47830433718291)) (lf 106115557187741) (lf 8265118743802991411352) (lf 1153060609606779068)) (node (lf 86441664369572614550798350) (lf 14295867589) (lf 69825364418639) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 16040714383) (lf 1117024664419893416)) (node (node (lf 82209907429036952849055752) (lf 86871887822876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187603) (lf 122610110881943) (lf 1126035161941164210)) (node (node (lf 18143619768341) (lf 136352864600136) (lf 18143619768341) (lf 18143619768341)) (lf 9298023808194401632412) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 35736342749201) (lf 113812943986823) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 114912858284177) (lf 62129856897103)) (node (node (lf 7748434236364146507923) (lf 109961766567966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362510377) (lf 48934106505241) (lf 16712130775)) (node (node (lf 972865490711134344) (lf 136354475212896) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551768223) (lf 123709890978005) (lf 141304224555201)) (node (lf 88521357598865) (lf 12101460473106039078920) (lf 106389051217826615441096736) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 6107603027) (lf 62129856946225)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 16845889723) (lf 123709622509769) (lf 16980599003)) (node (lf 88521223397525) (lf 869299194305052832) (lf 9298167940976811278492) (lf 3326211)) (node (lf 1351717) (lf 6241755205) (lf 9445746396616225063072) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (lf 95668787273862) (lf 7449862223) (lf 1892521)) (node (node (lf 9961593105864873598982) (lf 98966247473176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 972894631594852500) (lf 811091)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 139100906021021) (lf 6376104027) (lf 69827243663455)) (node (lf 105014032031887) (lf 954875284611965060) (lf 105784551419033653416149022) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (lf 12483674284) (lf 62127843434569) (lf 62129722466349)) (node (node (lf 7674638256168252850312) (lf 105563585773596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 9076798002144061571222) (lf 8389566549)) (node (node (lf 84628054144109948558278664) (lf 123159530176596) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 69823350956063) (lf 51133398294557) (lf 141304359002353)) (node (lf 53328528777241) (lf 127007486173319) (lf 122609976598687) (lf 3522869))) (node (node (node (lf 40133315338247) (lf 3506553) (lf 40133315338247) (lf 40133315338247)) (lf 15906218125) (lf 123709085556881) (lf 69826438291535)) (node (node (lf 46731190509587) (lf 126454441230366) (lf 46731190509587) (lf 46731190509587)) (lf 8120606745) (lf 53332287332377) (lf 2039929)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 4362592305) (lf 139103053766813) (lf 141303419248833)) (node (lf 123705863954577) (lf 14564335817) (lf 12986944727638820388896) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 14430150867) (lf 1657386792661942320)) (node (node (lf 99516339658901) (lf 131953475846196) (lf 99516339658901) (lf 99516339658901)) (lf 1548349) (lf 136903762043033) (lf 2072701)) (node (lf 121508719763613) (lf 1153027620096835744) (lf 53332690034775) (lf 3514795)) (node (lf 11611218085) (lf 14832771277) (lf 1941701) (lf 3424597)))) (node (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 3288670217) (lf 14027448519) (lf 2040049)) (node (node (lf 96217938927759) (lf 116558433779736) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 103367511432038939215151174) (lf 2023635)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 106115557073053) (lf 14967087323) (lf 14093884496544902398014)) (node (lf 8191210140627843104910) (lf 56630687899719) (lf 140202833862875) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 62128917192777) (lf 16175177933)) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (lf 93091568025196665124454420) (lf 1777753) (lf 8523817079)) (node (node (lf 88520954912905) (lf 138552693194836) (lf 88520954912905) (lf 88520954912905)) (lf 11732696719620923932702) (lf 68725987057741) (lf 141304358969537)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 8265145767599913156766) (lf 3244351))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 46732801155093) (lf 139648580960286) (lf 46732801155093) (lf 46732801155093)) (lf 8120508441) (lf 66526963769417) (lf 140754200477912)) (node (node (lf 981871590655615122) (lf 139654083887216) (lf 981871590655615122) (lf 981871590655615122)) (lf 141300197744829) (lf 139103322218701) (lf 9482761497348356702400)) (node (lf 123705863938201) (lf 1695949) (lf 141302345474265) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 1179664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 14430134419) (lf 16175177937)) (node (node (lf 117110136316053) (lf 1572928) (lf 117110136316053) (lf 117110136316053)) (lf 35738221912093) (lf 136903762026697) (lf 14020088513050675216444)) (node (lf 6936696433977169445004) (lf 1459208065542299652) (lf 69825498701911) (lf 3326223)) (node (lf 99517413499013) (lf 13758931085) (lf 129757540286628) (lf 3359063)))) (node (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (lf 11879653513) (lf 16040714439) (lf 2039977)) (node (node (lf 113811198828687) (lf 131951596797976) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607913) (lf 103367511432038939215052822) (lf 2056371)) (node (node (lf 118208171532423) (lf 117661166649416) (lf 118208171532423) (lf 118208171532423)) (lf 139100905971885) (lf 14967070875) (lf 141304358756543)) (node (lf 18144022470673) (lf 56630687883271) (lf 123710025162911) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 101553901283135817486237712) (lf 16980484269)) (node (node (lf 10403111059) (lf 139648446742556) (lf 10403111059) (lf 10403111059)) (lf 103366241173652) (lf 53332287348809) (lf 8523800663)) (node (node (lf 720660063086346376) (lf 136353804124246) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691307167) (lf 51132995575837) (lf 141304224751841)) (node (lf 88521357631641) (lf 40136939708425) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (lf 91277957943850287122137102) (lf 8855446076609906933904) (lf 1144046262788341934)) (node (node (lf 83417800140907063963435012) (lf 136350717116456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819341499) (lf 123709622509781) (lf 8389615675)) (node (lf 1286173) (lf 106115557105825) (lf 139103053717661) (lf 3227907)) (node (lf 106113677861009) (lf 1679437) (lf 8302034753247350751392) (lf 3260747))) (node (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 102762974726248130400632900) (lf 958547)) (node (node (lf 117110136283269) (lf 1835104) (lf 117110136283269) (lf 117110136283269)) (lf 68723570810909) (lf 123709622395033) (lf 141304224522429)) (node (lf 8117414157133615890572) (lf 112713432342661) (lf 69825498701855) (lf 3211543)) (node (lf 1368103) (lf 8707854109071898083468) (lf 13208400242012121219142) (lf 3490135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24724aec2d311b1 0x125a4afc4d7099a 0x2a4b0c397097e 0xb124b1c05f00ce) (w 0x259607c81f7063a 0x259e07c81f10589 0x126a4b4c6db0e2d 0x91c0bb496b88ca)) (q (w 0x1a2c23f496d848a 0xd04117496f8de6 0x1a2c38b4971867a 0x1b400549738d0a) (w 0x1cec2f3497580ca 0x127c342849892ef 0x127e18982be8933 0x25e636585ad0955))) (q (q (w 0x1f3c4bdc8670fed 0x25f61cb83c30932 0x203c4bfc85b10b1 0x260e2e486f31303) (w 0x1c524c2c2730141 0x1a7439049878c8a 0x18d438149898d2e 0x2f40aa498b8dce)) (q (w 0x25ec3c340bd82ce 0x26362cb83dc82cf 0x1b94381498f8b42 0x119425d84829323) (w 0x265636584ae9327 0x3cc00549978232 0x219c432499981c6 0x1bdc38b88571337)))) (q (q (q (w 0x267636d86bf0b16 0x44c4cfc1170015 0x12b434b84b29343 0x12ce2cd83a5095b) (w 0x268e07f8383091d 0x19a4379897f106d 0x1d0439f8910934b 0x26a63498702934f)) (q (w 0x51a4d3c9a70dae 0xcfc11749ab8396 0x7240a349ad8676 0x13ec281891c935f) (w 0x249c27c89349363 0x219c42249b19362 0x1ccc38349b390ca 0x3dc24649b58dca))) (q (q (w 0x26e643387ea936f 0x21543ed49bb8fee 0x78c0e488cc937b 0x6424e0c147137f) (w 0x1b9438349c38686 0x271e18a89b4938b 0x21944e4c8671019 0x1a424e6c5cd1397)) (q (w 0x1782348c7731082 0x13042e647738e76 0x27064e089109083 0x27040f181cb1189) (w 0x20f43fe49c1828e 0x216c3f649cf904a 0x22824e9c80f13a3 0x1fda4eac8950c3a))))) (q (q (q (q (w 0x275e2e389c99392 0x20524ecc9c9092d 0xea42584815902e 0x276e42587ee8753) (w 0x277624b868b0e25 0x21b24e1c1c91385 0xdec245476f8ede 0x231c27f88cc93bf)) (q (w 0x278e372870493c3 0x279647c84f911f5 0x27124f3c8670f81 0x75445349e98e62) (w 0x1dfe3bf811093d7 0x8ba4f6c1bf0321 0x3dc45949ef83da 0x1a6415f49f19156))) (q (q (w 0x27d614a822e93e7 0x27de473850311e1 0x22d24fcc1bf0325 0x239a4fdc8b109fe) (w 0x20d24fec91d01ee 0x3dc47d49ff90ce 0x1c2a501c8e31403 0x3dc49c4a058c6a)) (q (w 0x202c3f04a0791ea 0x282611383d50f4e 0x247c505c6c70dad 0xab415f4a0d924e) (w 0x2a508c0eb141f 0x104c4ee4a1381d6 0xa7c1b4440d881a 0x27761d5800a8827)))) (q (q (q (w 0x121a50ac3150e0d 0xdb2240c4810cfe 0x1ea2243c1c90686 0x12323d4c2270ed2) (w 0xd0c0cc4a1788de 0x7b44b883689433 0xc843834a1b862a 0x287e35f8958943b)) (q (w 0x265a510c6e9045d 0x210c3c049978b62 0x3bc07888e88f03 0x157c24649f193e2) (w 0x1e163b487849447 0x1fc2512c23d045d 0xc8415f4a27907a 0x279e4f388649453))) (q (q (w 0x8ba515c8170fe5 0x78c4724a2d8c7e 0x7544884a2f91d6 0x212c4244a3183ae) (w 0x28d64e888469467 0x28de2a8854707b9 0x148a51cc8671041 0x1e9c1134a3b8dce)) (q (w 0x28f636186d68f4f 0x28724ffc9ff10c9 0xfd41ee4a3f8ab2 0x9c43304a418a2e) (w 0x291639087251487 0xf744c78a478dd6 0x1b42524c443089a 0x169450c4a4b946a)))))) (q (q (q (q (q (w 0x45400545a583a2 0x522526c11b1433 0x2322527c1d501de 0xc6c1b74a519342) (w 0x212c42e4a5383aa 0x284e07f8a1294ab 0x123a52bc53b0ded 0x6cc2e54a598702)) (q (w 0x123c520848c94b7 0x297634086f69483 0x297e47c84cb11f5 0x2986134826106cd) (w 0x298e07680e10015 0x2a2532c0ed0291 0x147c2da416b82d6 0x1bdc3b888628b6b))) (q (q (w 0x299e42587fa90c7 0x1f4a534c49710d6 0xf14535c8111096 0x1c82537c5cd14db) (w 0x210c3af4a718dca 0x29d600187a514e7 0x1f643ad87c906f1 0xc7c117437987aa)) (q (w 0x1a9437f849094ef 0x29da53cc2c1058a 0x29cc3ee4a77861a 0x1732539c3d50006) (w 0x216437b4a7b902a 0x260437b4a7d8ed6 0x125a53fc5cf1303 0x2a0e35f8a818aee)))) (q (q (q (w 0x2a163f6885b0fa1 0x153e0a8854f0a45 0x8ba543c1f90579 0x1c5a187c30f0646) (w 0x1da43b343239396 0x1da617d83528ecf 0x2a2643688150b89 0xdda545c8170ffd)) (q (w 0x1f643e4c75b0f92 0x39c5074a8d87aa 0xca436c8716941f 0x2a4636d86f2951f) (w 0x120a549c6e70d4d 0x2a56359853501b6 0x1bca4ecc9d90b91 0x120c3f7876d10ba))) (q (q (w 0x1fbe21b85ce8edb 0x172254bc9810b91 0x1bb41174a999392 0x2a7640b87d69537) (w 0x26b254fc7710f15 0x70c1b7836d062e 0x2a8e21e85cc9543 0x2172552c0d31155)) (q (w 0x1d7c00149db93b6 0x26ec540475f8ec2 0x1d8623286bf0906 0x1bca419c7a91065) (w 0x20a43184a8187d2 0x2a9e1ea87d90eb6 0x2aa647181f311b1 0x1e82555c0d711c5))))) (q (q (q (q (w 0xab400547a18ee2 0xd9c1948714955b 0xf12333c2770cce 0x2ac602d8aaf886e) (w 0x89a3d7c7710f5d 0x7f45564a7594ea 0x173a559c2c5057e 0x1cdc4844ab594d6)) (q (w 0x2ae621b83c0956f 0xf523d2c7a5044d 0xc1411747dd8fba 0xc74185822e9577) (w 0x11fc34586f68617 0x1dae3b587ed10b2 0x204c55ec83d1075 0x2b062e78671157f))) (q (q (w 0x23da122c245057d 0x2b1646c8ac385a2 0x2a92563c83d0fa9 0x10f443d4aa581ae) (w 0x18fc3844ac9886e 0x6e40d788ae9597 0x2b3e3468716959b 0x1d6e3ad87590005)) (q (w 0x1d6600187c90eb1 0x17223e4c5350b91 0x16ac3954ad1835e 0x15dc54c8a8295a7) (w 0x1dc63b887f49533 0x22b23fac6e50e45 0x4244614ad58a6a 0x2b6600d800a95af)))) (q (q (q (w 0x2a56dc4730015 0x218c3e24add804e 0x2b7e0a6817a90c7 0x2652570c07b0159) (w 0x10dc4954ae38ada 0x12644e485cc95cb 0x2ba61c0848a95cf 0x2a4057807d08b1)) (q (w 0xfcc22c4aeb83a6 0x2362576c0af0152 0x1d0447b4aef858e 0x20ce419865295e3) (w 0xba617582e90d4d 0x1a9e31682fd0de9 0x4fa579c9c90b89 0x202257ac105009a))) (q (q (w 0x164c4dec3d5137a 0x9ae13580a08b27 0x127257bc0730291 0x10f443b4af9820a) (w 0x217e41e885e95f7 0xb0255dc3111575 0x119447e4afd83fa 0x2c06237848e95ff)) (q (w 0x2c0e2c5832f0e2d 0x12624edc9db0ded 0x2c1626383970b16 0x1274583c68f0bfd) (w 0x20e4322866e9613 0x1f4c224884b1206 0x15442a383c507ba 0x13cc2f285e10856))))))) (q (q (q (q (q (q (w 0x230c2b688fb03a2 0x1274582849908ca 0xe5c26386c10e9a 0xdac1478aba9617) (w 0xca40f28b0d86da 0x191421d871510ee 0x34c4564b0f8db6 0x66c0ee812f1623)) (q (w 0x2c562a089929627 0x185c4814b1781a6 0x1d3458dcb0f1633 0x122a58ec8f90d82) (w 0x13cc2a986d70d2e 0x1c142f882bc963f 0x1b5c34986991643 0x26b42c588c29647))) (q (q (w 0x1a2414c871d164b 0x191421d85ff10ee 0xca430b89030e3b 0x23ec589836b06de) (w 0x2c744838315163e 0x209c1e183c506e2 0x205c3c387cf10d6 0x1fec3ff88671096)) (q (w 0x4143a68b0b0fee 0x23e41cb84c70d82 0xdac31f89709617 0x2c7637283150e0a) (w 0xdac1b7829912e1 0x1abc58b88ad0626 0x10ec43b8b1d120e 0x2c4c1e286171206)))) (q (q (q (w 0x219c3c387cf0fd6 0x23ec232849d0fee 0x242436186d709e6 0x1b0426383971616) (w 0x2c2e082874d11f2 0x17da274c4e91415 0x7e412182bd0d46 0x282e1b5836f12e2)) (q (w 0x2b5e0e88ad71625 0x15b44c985250bc5 0x127424b842b0252 0x1f3c3f587fb078a) (w 0x219443588671096 0x242436d86450e2a 0x1b041b58a0b0652 0x1abc2328397098e))) (q (q (w 0x1e2c3b88b169627 0x131c0ee8ad7115a 0x25c2d247718d5e 0x42443b89091186) (w 0xf1424e843b161e 0x216c3e887f910d2 0x2aec4568b170fda 0x185c4818b130626)) (q (w 0xe5c26386c106e2 0x23ec3b886af08ca 0x13a447e86d709e6 0x12722d2c8f90e9a) (w 0x1fc43fe84850252 0x16941e187d5107a 0xe5c26386c10d5e 0x13cc47d846511f2))))) (q (q (q (q (w 0x1d3427488fd0dae 0x240c38e89088253 0xdbc1948617163a 0x209c56b83c506d6) (w 0x205c3c387cf10d6 0x1fec3ff88671096 0xe5c26386c10fee 0x23e43a684e911fa)) (q (w 0x8f415e45a5862a 0x1c7612187050d3e 0x7441b5836f135a 0x169424e81091186) (w 0x11940948907062a 0x1b0436b84f311f6 0x13a447e8397098e 0x4ba094c8f90e9a))) (q (q (w 0x4240ce8b0502ce 0x17641b589ad1186 0x32412488ad1646 0x1c1c15f82bd0ab2) (w 0x23f426383150e0a 0x59e484874d09d2 0x1f3c4358b1b0789 0x1fdc3fd88671096)) (q (w 0xe5c26386c1093a 0x1d3427488fd08ca 0x7e44d6424991f2 0xf122d2c2bd06d6) (w 0x240c3e8878b8876 0xa3c148885b10ee 0xcfc58b836d0fda 0x16941898abb115a)))) (q (q (q (w 0x1dc412481091186 0x23f41cb84c70d5e 0x242447c874d09d2 0x56c0758a408493) (w 0x6640c885a30b32 0x166619f836d04ca 0x123c3c380c9025d 0x25f43fb837110ce)) (q (w 0x4240ce858b160a 0x16622d1c4c700b6 0x22b42d188c303a2 0x16661898abb060a) (w 0x168c46181d10b49 0x166415f80fd115a 0x241c12488fb09e6 0x1a64361890902ce))) (q (q (w 0x2c2c09486930d2e 0x1d3402d84e911fa 0x238c562890111f2 0x4a616582130c3a) (w 0x120a04fc09f032d 0x1abc36d854113b6 0x166604b80ae82cf 0x120a3b8c6450e25)) (q (w 0x27fc33747878a82 0x24123fbc7130f9f 0x21aa094c2d70252 0x13cc36b47ff9096) (w 0x1dbe3b78968904f 0x1e2642d8789025d 0xdac133823f0549 0x2a141e3497d86da)))))) (q (q (q (q (q (w 0x27fe3a684e893b7 0x2412520cac511fa 0x4a616b81290c16 0x2b5e1b7823d0589) (w 0x8ba582c6af162d 0x1272585c307062e 0x23ea587c605139e 0xeec02d85a30492)) (q (w 0x240434c86970e1a 0x23e2124c6d30d8a 0x194450445a38c3a 0x212c41c4b138c9e) (w 0x17fc34784a0962f 0x26ec24e4b1b872e 0x1b041cb84bb1326 0x6416049bb88ca))) (q (q (w 0x268458ec0f30292 0x185c48a4b278396 0x2cae148836c9653 0x1bda596c6890bfd) (w 0xc442d24b2f8a82 0x179a2d2c1d1135a 0x2c8a598c557089a 0x17cc1604b33862a)) (q (w 0xe5c2d14b35891e 0x208a59bc6c711fa 0x15b42f247ff8ffe 0xf1424b8b398856) (w 0x216c02687d10ff2 0x264c08287ed028e 0x119435980db1376 0x2ccc47147d18976)))) (q (q (q (w 0x156447d88ad0fa2 0x78c280874d0aa6 0x1fe457c47d18a4a 0x2164064885b0286) (w 0x119436d86f702ce 0x26e44324af98d5e 0xca406487151326 0x1ad434c836b057e)) (q (w 0xc4c57c88ac9373 0x1abc25d89b905de 0x2cd24dcc6db0d6a 0x238c4dc88fb1406) (w 0x1c4a4dcc6990d2e 0x20dc434866f1672 0x155447d48378db6 0xbfc15a88ad1326))) (q (q (w 0x216c3f688590dee 0x1b6c4dc86b1106e 0x1d3429287d1120e 0x23f435a81e30a02) (w 0x191430e88f90d8e 0x1b0c48486171206 0x1fde36d87f68fa3 0x119425d87fd092d)) (q (w 0x2c7c41d88fb107a 0x269c31485ef0cda 0x15b421587f7120e 0x19143e885e10bce) (w 0x187430b88f91206 0x1d342dd890911fa 0x4a444881e30a02 0x2cdc36386c30d6a))))) (q (q (q (q (w 0x1d34599466d91ee 0xdbc14d89ac8fa3 0x167c2f2483786d6 0x11242cd85e49077) (w 0xf4c25483b88893 0x40c1eb837f000a 0x145c05d81750ad2 0x17942f381470292)) (q (w 0x1b5a0bac45500e2 0x4a444885010cda 0x123a1bfc8f70e9a 0xdfc480466d8be6) (w 0x190c1c8860686ff 0x51c00b8142934f 0x2be607782c49373 0x51c0a180e312c5))) (q (q (w 0x182c1bf4b3783c2 0x1f4e58b87d286ff 0x26b459cc26106d9 0x26b259dc3111576) (w 0x2cf61b5836f0532 0x26b4147809704e9 0x2cf41888abb1676 0x2aec14c836e9677)) (q (w 0x2cfe586834112e2 0x1a7c15f4b4183ca 0x1bdc52a88489687 0x1aa436d8a558da2) (w 0x2d1e4bd8844968b 0x13141cb86d10932 0x12f42a08b449693 0x30456e4b4b8d6e)))) (q (q (q (w 0x1b425a6c48d0926 0x2d1c24d49b39366 0x12f42328b4f8da2 0x154c2ac810096a3) (w 0x1400487470e0e 0x2d560a782ec96a7 0x2d5e35b89b312d1 0x2d6600b80190589)) (q (w 0x120a094c1291121 0x2d6e3688a35946a 0x119435b86a9097a 0x23f44568b5d8a82) (w 0x241447d89071212 0x13d427580c901de 0x11401d8147027e 0xdac3a3873b041e))) (q (q (w 0x29860f1821314c2 0x51a5afc3131159 0x1adc5a2803b096e 0xbbc2a089091332) (w 0xc54500890716be 0x28060f1873b120a 0x28041b682611575 0x1144cc4a0183c6)) (q (w 0x24da500ca611402 0x23ea5afc6a90d56 0x12dc27a8b450a82 0x1b447c4b618d6e) (w 0x23f45a28a4d09a2 0x2d8e35b8b4b0a82 0x1a941568ad9091d 0x1e7c42f86f695b3)))))))) (q (q (q (q (q (q (q (w 0x79c5a682190a4a 0x2d8c47d8ad90582 0x50c0a48045009a 0x1cec48486db16c2) (w 0x2aec354826106da 0x7fc0f18907115a 0x79e189831505de 0x2412130c6290bed)) (q (w 0x79e5308a0103ce 0x1e7e09f803b041d 0x217e1348045041d 0x1cec4838b5d1211) (w 0x292c4c94a018e8e 0x1aec355854114c3 0x1c2c3748a2c96bb 0x23e44c985250e0e))) (q (q (w 0x2d9631a8704945b 0x2d744838a4b1459 0x23f447c86bb1402 0x13ac27f88ad0d56) (w 0x3240778a03096e 0x2aec01d879f028e 0x9a40f182b1041e 0x24c2107c21310be)) (q (w 0x2d5a3cfc9330c8a 0xe5c492485f8b16 0x83c482493d927a 0x2bfc47d41e783ce) (w 0x28b627a84eb041f 0x2d7411e80c90589 0x1cec4b8831106de 0x2d9e0fc82c495ff)))) (q (q (q (w 0x26b43f687870192 0x162c42388c310b6 0x2d845ab82ef0da2 0x12dc0f18aff1212) (w 0x13fc47c86bb0652 0x2da627a88fb0d56 0xa941ee80950155 0x18d42a485d50116)) (q (w 0x3cc09d89990c7a 0xb9c15f87050e0e 0x98c38e822f0556 0x241c3a3831506de) (w 0x2560f188ad16d2 0x28922eac747147d 0x91c5924b6984c6 0x175c484817f16ae))) (q (q (w 0x241c5b4836f0e76 0xb1434f82ab0baa 0x25418980ef057e 0x78c10988fb0d56) (w 0x25619484f5096e 0x2da22ebc31115ad 0xdbc15f82c50556 0x2c9604a890495af)) (q (w 0xecc01e8047027d 0x1ca434d85a10c0e 0x13fc27586c90e46 0x3bc50088ac96d7) (w 0xaac5124a018192 0xdac50082bf058a 0xf12512c1e31576 0x213c1c888170fae))))) (q (q (q (q (w 0x1a6435186d10c0e 0x2d2c4844b6d857e 0xd8448388ad16d6 0x2db417783150626) (w 0x23e435d84b703c6 0x13d447d86ab09fe 0x1f54513878696d7 0xe4418a83c5120e)) (q (w 0x2804456804b06d6 0x3bc09a813b1332 0x16421d8b6b0192 0x99414888771206) (w 0x78c512828f04ce 0x13d447d86ab096e 0x242209ac4ff11f2 0x1cec48388ad16c2))) (q (q (w 0xdb417783150626 0x241409a813b86ce 0x79c51681e3164a 0x4ee0f1813a826b) (w 0x1b420f3c315120d 0xf143eb8817109e 0x21dc48180590876 0x4ec512828f0522)) (q (w 0x23e448086ab072e 0x12dc35d809511f6 0x4d448284ff09ea 0x4d627588fd145a) (w 0x1f5625e8a4b0f0d 0x2d423ebcb470da1 0x3dc24748178d76 0x289e3558816944b)))) (q (q (q (w 0x18d4152844b0155 0x26641ee808b007e 0x152413182430266 0xdbc1b58ad70aae) (w 0xc542ea87070e0a 0x1dba2eac1e30e8e 0x1e1c48487f30b16 0x3bc11e88ad12e2)) (q (w 0x2b5c15e836f0192 0x119435a86990d56 0x24223b7c329097a 0x22b44b88541133a) (w 0x1aac17783130622 0x28043b747f38652 0x1a640f187f3057e 0xbbc5b188ac8edf))) (q (q (w 0x242415f849f0292 0x293447e873b1402 0x24223f9c1e3163a 0x205c5a5856d0e4e) (w 0xc4c55d8267115a 0x1fcc1b5836d05de 0x23f42ea89070ede 0x4144d08a4d1186)) (q (w 0x2c7434986ab0426 0x125a3b7c1e30d32 0x1c9c42d856d0ff2 0x264c1cb82670fda) (w 0x23f4107890106da 0x242436586c912e2 0xbbc1888abb168a 0x1ad434986ab08f2)))))) (q (q (q (q (q (w 0x15b45ab420f89a2 0x25c447e8909095a 0xdbc194823d16ba 0x1aac107836b057a) (w 0x83e2a084d10d32 0x24042b686450fed 0x23f421d86cd095a 0x1cec50089031212)) (q (w 0x32435a820f0e9e 0x3bc4568b3710ee 0x25d447c8999007a 0x1dbc0a180e3028e) (w 0x18d4152420f83c6 0xaf41b7823d04c6 0x1d1c18a870506d6 0x1dbc59b820f120e))) (q (q (w 0x78c10986930d32 0x18d459b82a4841f 0x8bc17385d50e0a 0xdbc07982630e3a) (w 0x241c18a836b15ae 0xdfc09a821303c6 0x1d1c48345d5869a 0x17ac30345d58baa)) (q (w 0xafc5ac8aac8fe7 0x3bc5278039145b 0xd842cc4aad8626 0xd341bf8904964b) (w 0x280452688fc968f 0x51c0a480f31406 0x4d25a8c1e30562 0x28b25aec34d06fe)))) (q (q (q (w 0x23e25b0c0390266 0x2d141c08b6b898a 0x23f40608525091e 0xb04526800b169a) (w 0x2d8c47d8ad9163a 0x2d841778313115a 0x2d8635b81330072 0x1914480820f0fe5)) (q (w 0x10ec2b687f70c86 0xf447e88f9095a 0x280443b89750076 0x2cdc0718a031332) (w 0x2d745a88b610286 0x2d1c48189090d6e 0x78c158874f0e76 0x181c34d8722841f))) (q (q (w 0xfd42b447f38d92 0x17942f383d30a2e 0x1a8c15e445388a6 0xf344c785e48fef) (w 0x1a5452443cd86fa 0x1a561e683d30bee 0x190422683f912ed 0xdb413387f30d2a)) (q (w 0xc4455d82bb12e2 0x1a541e68a0a8d2b 0x10ec1e343cd88a6 0x1a5635182c088a7) (w 0x1c8a3f9c46f1449 0x145c2b4497784ce 0x18dc33b85e50bce 0x263e1f885e68cef))))) (q (q (q (q (w 0x2b6433b864107f2 0x6c58e86950bee 0xff404546778032 0x1dc22b80ad0cf2) (w 0xdb413782710c32 0x1d9c00144578522 0x28062ce84ac8ecf 0x1dbc47c8aff0e49)) (q (w 0xfbc2b486eb079a 0x162c2f285e11212 0x216c3fc896b0ada 0x12f423287870fda) (w 0x11c47e88c30d76 0x266452689a1008a 0x32407980f71406 0x293c0a48105115a))) (q (q (w 0x1bbc0f182b1028e 0x15b439443cd8d52 0x15a6082876f102e 0x15a447d83811449) (w 0x25c403b836d04ce 0x3045b089091682 0x29340058abb11fa 0xe45568677145a)) (q (w 0x78c10981430bae 0x3061e686a90dde 0x2d5c177832906d5 0x15b448486b7168a) (w 0x15a635484ad1402 0x15a447e86bb14c1 0x150401e88f909a2 0x266409988ad12ea)))) (q (q (q (w 0x32407780e31406 0x78c15883cd0182 0x217c46140c18d52 0x1aa44b889ad1212) (w 0x4d406041338652 0xd341bf820f168e 0x258c0a441358baa 0xa1c443420f9332)) (q (w 0x2a1e6c96312ae 0x52401c81150cee 0x48c00384568ad3 0xc441898abb135a) (w 0xc541b685690072 0x5241b783110626 0xa1c441445783c6 0x2c4a980670ad3))) (q (q (w 0x175601c811509d2 0x1abc2a0899d11a5 0x256449f8935135a 0x22b233bc3291176) (w 0x219c42b86f70a82 0x240c322871510ca 0x1dbe47d86db0d5e 0x1ad436289011212)) (q (w 0x175419486770dae 0xdbc17783130622 0x84c13b845706da 0x175609a81e30292) (w 0x22c1ee844b0159 0x220c5a685510a8e 0xa1c1378b1d0582 0xdb44a98abb15b2))))))) (q (q (q (q (q (q (w 0x9dc1b783110626 0x2b60f181490072 0x1b5c34b86991669 0x25c42ea40ad815a) (w 0xdb41098457015a 0x9dc0f1836f0622 0x267449f40ad826a 0x1504357895911a6)) (q (w 0x24d44b889ad149a 0x1dba22bc3291176 0x185c48485d58d6a 0x1b5c36186c51202) (w 0x2b407980f708ae 0xdbc188831305de 0x9dc0f1836d0652 0x185c48240ad826a))) (q (q (w 0x254c59b856888af 0x240407b85d48ad3 0x1b5c36186c5079a 0x51c07184570ad2) (w 0xc4c17780ad0286 0x78c1b6832906de 0x1812056c13504ee 0x2b448343cd872e)) (q (w 0x9dc0f1836f062a 0x45410740ad826a 0x1d34482420f8236 0x140448240ad815a) (w 0x3040f340ad815a 0x21da060c1e306de 0x24245b08287166e 0x1cec5a889071206)))) (q (q (q (w 0x78c06087470e9e 0x119404a40c184ee 0x13ac09d88fb11fa 0x9dc05680c109ea) (w 0x1afc5814095826a 0x306197899c815b 0x19141a989e70e35 0x19bc3e983c4826b)) (q (w 0x79e21d86450277 0x12c1c887d7092d 0x1aac23287d48097 0x15a631b867888af) (w 0x2122122c2450581 0x16744ca45d5962e 0x19de16988f68c6f 0x1f4e04a876f920a))) (q (q (w 0x1f5600380050245 0x11944368a8b0941 0x19141cb88fb0e36 0x17cc48188f9144a) (w 0x128616086170c3a 0x241a3ebc2850269 0x205e1778b2305f6 0x68430b89030fae)) (q (w 0xcbc25080ef115a 0x240459388c30b16 0x41447b88fd1212 0x1a6434b84e9012a) (w 0x1b5c36286c30d6a 0xa1c59444a18fa6 0x2541bf8b3710f2 0x240a3ebc4a10fa6))))) (q (q (q (q (w 0x185c2c5832f026a 0x66c0e582ef1186 0x4d2424c143057e 0x4ea09ac58b065e) (w 0x23e41cb84bb0876 0x230c4d5804d12ea 0x240c3228817026a 0x280c45681b10c2e)) (q (w 0xa0c42480ef01c6 0x24244808b3710ee 0x1b1425087d711fa 0x1b5c34c86b50d86) (w 0x4d615887d309d2 0x115a09dc6450cd5 0x1abc06042838d76 0x23da22bc2fb0a82))) (q (q (w 0x2c6c47c44a1812a 0x52443b864500e2 0x182c0cd81a71202 0xa1415f82ef06a6) (w 0x1f4e197858b0d7e 0x3bc50184571159 0x1f043fd88230fa6 0x219443588671096)) (q (w 0xac459388c3015a 0x241c36d87491206 0x1cd425089090e7e 0x41409a80950ede) (w 0x24041cb81e688af 0x23e447d84bb0c16 0x258c4ba8ad910ee 0x1f540e58149009a)))) (q (q (q (w 0xab424a8903000a 0x22b43e087688fa7 0x21940cd81d710ce 0xe419780ad0292) (w 0x1f4c4d0800b1186 0x242439f89070db6 0x1d2448182850e6a 0x128409a80950ede)) (q (w 0x230a22bc457055a 0x1abc2a082fb0182 0x3cc50188ad1342 0x2424158845701de) (w 0x1cfc25089070e6a 0x30609a80950ede 0xbec2a0886306a5 0x1abc0cd81d7115a))) (q (q (w 0x216413086f488af 0x69c1a987c310b6 0x6400d887705de 0x115c0a4820f145a) (w 0x266457e86a30d5e 0x522107ca4d0236 0x23ec56c89b70bb6 0xcbc57e86a5041e)) (q (w 0x46452689991186 0x1b6c06088fd0236 0x1cd4484873f120e 0x1dbc3a48903050a) (w 0x3062508135012a 0xd4c107c7c70f89 0xcbc05682fb10de 0x72c0eb88c3115a)))))) (q (q (q (q (q (w 0x59a2edc6db0336 0x119417d88f90976 0x38c50188ad12ea 0x50c0a380c901de) (w 0x23ea2edc2b10bb6 0x12bc197846f08ae 0x1b6c0e585d31186 0x1f0c197835288af)) (q (w 0x21642cf885b1186 0xbec0d886f7095a 0x22b43578541007a 0x51c0778a031332) (w 0x23f436384570286 0x30459b88770bb6 0x241c48186db050a 0x1cfc3a484a11212))) (q (q (w 0xac409a876f0e6a 0x14043b740c1812a 0x222204ac0950182 0x30617783131696) (w 0x25409ac2d71121 0x19141cb8b0e8363 0xa1c43d44578d7e 0x2b1444944a1924a)) (q (w 0x7444d6836c8ba7 0x4240ce87888bb7 0x34c58288c30fda 0xc4448388ad0bb6) (w 0x2c620cec3150626 0xdbc0f28877050e 0x13f447d88f9033a 0x9dc36b84b709e6)))) (q (q (q (w 0x9242d1419d8e9a 0xc4445685db1186 0x241c484874d0626 0x13f636186d30fa2) (w 0x230c45682490941 0x7740f286170c3a 0x13f41b4836f0b4a 0x242436987d1120e)) (q (w 0x29040ce86990d86 0x174c482874d1122 0x4a413b82170362 0x402094c0950426) (w 0x208a080c009000a 0xb44448419d9096 0x25604a81290363 0x2a6a094c5530919))) (q (q (w 0x15b42f0421784ce 0xc64184822e8493 0x13f63548b568943 0x169635980db0f0d) (w 0x125a2e9c01b091d 0x1643c546d3872e 0x1da63e3878e8e93 0x238c3c4c2cd1209)) (q (w 0x1f0613784a08f1f 0x1c422a8175015e 0x1d341b7836d0c26 0x109451b41758a02) (w 0x11542f385e5015e 0x254471442580e2 0x25430b878e88ab 0x125c29282488c27))))) (q (q (q (q (w 0x3243f587fd1326 0x20940a18867107a 0x115c30281051042 0x24244808645072e) (w 0x1b5c35a86c30d8a 0x1acc0ba88f90976 0x854280847908ca 0x23dc0f1874d04ee)) (q (w 0x184c481828710ee 0x2543c782c706fe 0x17bc381417588aa 0x1c52124c553163e) (w 0x21ac12489070db6 0xe5c30288231096 0x1b1448489010c8a 0x23e434986b50d86))) (q (q (w 0x5d447d84250dae 0xdb41948501042a 0x23dc3a681e304ee 0x184c481828710ee) (w 0x2543c782c706fe 0x13a447e417588aa 0xb1c47b874d02ea 0x25604a878f08aa)) (q (w 0x115404a82cb1121 0x5d635d8a1e812b 0x22b210ac6db1605 0x2a6a124c90705f6) (w 0xdfe39487250cae 0xdba212c62b1519 0x17da22ac3110536 0xd1439244578d36)))) (q (q (q (w 0xdaa274ca9b045e 0x1ca2309c31515ae 0x48a393c7270d26 0x109c4c24729855a) (w 0x106020826a8f87 0x1fca135c4e70965 0x3bc24f44b389ca 0x1f163608960893f)) (q (w 0x1c5a3e8c6bd130d 0x136455847d38d6e 0x1e1e35787868faf 0x1c7210ac6bf0429) (w 0x1adc5a2471d863e 0x1d8625c87608fdb 0x10323f9c1cd1679 0x1abc3b6440d8b0e))) (q (q (w 0x1fee3608b488edb 0xa40bc1cd1675 0x1d7400147658eca 0xe3b180028ebb) (w 0x97a113c7a3044d 0x1eb4154425f8f56 0x1d8e3ec83d48553 0xf523d1c7db07a9)) (q (w 0x1f841ea47ab8fbe 0xf563f183d48f5b 0x145220ac7e50829 0x200c28a47d99002) (w 0x145640285148fb7 0x17a23efc81b0bd1 0x20742f447e1903e 0x105643384148bd3))))))))) (q (q (q (q (q (q (q (q (w 0x1f6a3ecc8670fb1 0x1f1c3bc47db90b6 0x89e42982268ef3 0x1d723b1c8530ec5) (w 0x21543d1475d90aa 0x1e6642187988f47 0x1f7a3e3c8430f99 0x20bc00147cd9086)) (q (w 0x1eae41787aa8007 0x1eb23b2c80b0ec9 0x1efc3de47ad9016 0x1dde3df87768f7b) (w 0x1e323cac7bf0f29 0x1efc3ce478d8f7e 0x1df63df877c8f3b 0x1e423d9c7bf0f65))) (q (q (w 0x1afc20647918f7e 0x1efe1268706881b 0x1f7e0f982ad0581 0x3943f1c0f50015) (w 0x200616488e28fcb 0x29c439282710691 0xe643af43498dca 0x11b624d849908da)) (q (w 0x19c2401c32f1211 0x201621d86d10baa 0xdb210bc23f042d 0xdc4248480b8682) (w 0x1fbe26c87ee9037 0x2076131826f0151 0x207e234846714e5 0xf1a410c437078d)))) (q (q (q (w 0x15b425a4823956a 0x1c1c1218a20904b 0x138c36b42438e16 0x1b94392482f8d8e) (w 0xa64147822e907b 0x212619483669087 0x212e218843507a9 0x153a429c2ab16a9)) (q (w 0x153e37385a908ea 0x16a623b811d018d 0x2156073814d055a 0x18ca42cc84310ed) (w 0x172242dc7ad1056 0x15c42e4485f9396 0x20f2432c52710c7 0x89419c48678d96))) (q (q (w 0xd0c4614225866e 0x169c1ee43379212 0x16c41a188668673 0x14ac431486f8e66) (w 0x25861fc870690c7 0x2a24b5c55b13bd 0x173a4c2c09100f6 0xcc438b4993886a)) (q (w 0x89c3d88302933b 0x1bec37982db044f 0x1ec636f86f685b7 0x1b2c39549ab85ea) (w 0x279e39989e293bf 0x10fc3f3c7630fcd 0x282e11986fa9403 0x180a178c2f10f61))))) (q (q (q (q (w 0x103c2ff47b1806a 0xc5418988bc943f 0x1ec601987b09443 0x241c47b87451205) (w 0x3340658544945b 0x1f743d5875f100e 0xcac37187d28197 0x1cbc3998914946f)) (q (w 0x246c3a289569483 0x1ce44ad4a419482 0x246652089551232 0x230a520c46f0921) (w 0x101c3894a498b62 0x2422530c57b0b9a 0x8d45054a499492 0x29061b88a409417))) (q (q (w 0x2ab624783f50acd 0xc7e18f863b13c5 0x25ba4e2c72f1389 0x29d2558c3e107ca) (w 0x29ac1e342f985f2 0x2ad60758a5894d7 0x11fa536ca6d0b9d 0x1a0438c4ad788ce)) (q (w 0x25c41bf47198e36 0x20c4329437f8e72 0x1c6e37487048ca7 0x1c12418c85f12d1) (w 0x18ee1178a770c76 0x15fc42fc6db152d 0x15ec2b887ac95b3 0x15ec2b887dc95ff)))) (q (q (q (w 0x2c1639689e29607 0x205c58682711575 0x8ba40bc1cd0fe6 0x25c214dc29b0522) (w 0x1a7c160431f863e 0x2c5e2998906961f 0x171258dc3b10961 0xc4c1624a6b94d6)) (q (w 0xe961d283dc963f 0x19c4593cabf0b95 0x268e23789a29653 0x120a59ac0eb091d) (w 0x29c259bc5c913a6 0x2c12433c8671486 0xe41e9496192c2 0x14d450e88ac9487))) (q (q (w 0x11dc0054b058a4a 0x17244e587129677 0x2d0636d8712967b 0x18e631c855b1321) (w 0x10b41e084090b99 0x287e1ca8a1e968b 0x2c404880790015 0x15f42e64b47815e)) (q (w 0x2d362d384aa9693 0x2956342868b14a9 0x1a045a8ca330da1 0x2d562e48a971022) (w 0x5725abc41f0769 0x13bc36b4b5d817e 0x10dc2e24b618d8e 0x15ac1ec856496c7)))))) (q (q (q (q (q (w 0x15ae40a884e8acb 0x3bc5144b6d8b92 0x13343e44a298d32 0x2dbe22185e48f93) (w 0x269632286db1349 0x6540c9826f0141 0x2dc639f86d68143 0x22a39ac7351479)) (q (w 0x90400e83fb02e6 0x2d6a00ec0ab015e 0x2a055c4bd08ca 0x51c071817380ca) (w 0x3cc0a442418286 0x90612083fb80da 0x175e39d85d712e1 0x1c0a5adc7470c25))) (q (q (w 0x125a5b9c6350e86 0x19a25bac97b0ada 0x218452e4b77957a 0x27444238a2b0da2) (w 0x2de626886d094bb 0x166c5bdc03d0769 0x28225bec4af0962 0x140439a4b7f8c5a)) (q (w 0x28f639b8a3c8e6b 0x126e2e489c90935 0x2d524e4c39713b1 0x2e06356853b05fe) (w 0x2e0e368856b0b99 0x12841b4867513cd 0x21a233ac7f50cae 0x15ac3684a7d94fa)))) (q (q (q (w 0x1fd639987f4970b 0x5225c3c4371705 0x2e2e0768b8980ce 0x9825c6c7410dad) (w 0x10741da4b8f86e2 0x1b1c23b84b1095e 0x2e4e08b81469723 0x17fa5cac05f038e)) (q (w 0x1c625cbc647072a 0xcbc2bf8b998c8a 0x19bc55f85ce9737 0x1bdc36e8a08973b) (w 0x29325cfc62d0c56 0xa92120c24107f6 0x25c41b54ba184ce 0x1f225d2c4551747))) (q (q (w 0x46c0a34ba7970a 0x1d045994ba980be 0x50c01c81489667 0x5241b182c49757) (w 0x121a5d6c01b004e 0x1b8c5044baf8e72 0x1c6438b840b0c9a 0x2ec64bd899b092e)) (q (w 0x1a9438485f50921 0x1c122fac2bf0d3e 0x6ac4ec4bb38be2 0x2ede35f8968976b) (w 0x124a5dcc46f0961 0x210c5504bbb8702 0xc8c2e44bbd860e 0x2efe3a0882e8647))))) (q (q (q (q (w 0x41e083810b0ecd 0x42e3ee83d508da 0x192c1c9840d0829 0x17fa206c99b12f6) (w 0x1af43b84415939e 0x273e237848a8ee3 0x2c2a3f9cbbd0fe5 0xd0c1b5872704ce)) (q (w 0x2a1a5decaa10386 0x210c1b34a878622 0x1cdc3924bc1839a 0x13c62788ae89787) (w 0x2c22574c4df142d 0x19ba584c97b1472 0x1e2a2efc5df0856 0x1444241478b80ae))) (q (q (w 0xb945b445118a1e 0x173a5e2c36f06d6 0xab456e4bc7835e 0x124456ec2c5057e) (w 0x14d40da85c89793 0x1c9a5e5c4b90aee 0x9cc0cc4bcd8cae 0x6a45514bcf8e4e)) (q (w 0x2f4627a89b69547 0xb125e9c1fd0585 0x13944cb4bd583e6 0x1684393499788de) (w 0xb84189815a97af 0x7540e4815697b3 0x2f6e36684b082af 0x50a5eec31b0e15)))) (q (q (q (w 0x1b341d44bdf8392 0x2f165e282c48753 0x18fc37283190e09 0x5fc00a814097c3) (w 0x112c2f24be381da 0x12bc20e84b08897 0x2f962f68708883b 0x4fa5f3c4fb1719)) (q (w 0x123a5f4c1c700de 0x12325f5c48d07ea 0x11c2574aad955a 0xeb42564bed8956) (w 0x2fb25f8c11f17df 0x2fce363846f09c6 0x12c25fac11f0969 0x7cc1604bf7808a))) (q (q (w 0x29125fdc69917f3 0x13844b54a458d86 0xeb425a496b88de 0x288e0788a2297fb) (w 0xd9a5ffc46f09ca 0xc545ea4c01935a 0x1a4c34e8bec9807 0x263e4c7870a980b)) (q (w 0x301e3a381e30bc1 0x5ea604c31317a9 0x2eea605c1dd0626 0x11dc0634bbb81ee) (w 0x303608a80e3055a 0x2fba38dc6350e35 0x93c3204bef8236 0x30462398a58981f))))))) (q (q (q (q (q (q (w 0x285251dc5951475 0xa741b74c138e8e 0x165c3758522982b 0x106420d87268b2f) (w 0x122c34e87028dd7 0x19ba1f6c3ed07e2 0x2fb260bc2890876 0x11dc1d44c1988ea)) (q (w 0x306e4e687188753 0x1f6228807d0161 0x68c228c5790b91 0x307e1da84aa983b) (w 0x30860ea80ef02f5 0x11fa5ddc4f91775 0x308e2998a4b9496 0x285e07b84e5142d))) (q (q (w 0x12ba4e7c381139d 0x38c3ef4c2588ea 0x30460728c10984f 0x1b5a614c6ab16f1) (w 0x154c2454c2b8e5a 0x154c3988990985b 0x30c607b82c0985f 0x51a619c3d90b71)) (q (w 0x214a61ac4ff00e6 0xec459d4853868a 0x2cee36684ad095e 0x30de0f982ab0579) (w 0x260a4fac28b13e9 0x30e635785330db6 0x81261dc321115d 0x30f62ff860304b6)))) (q (q (q (w 0x14cc61fc6db1679 0x6ec0d588729883 0xc6c3a2870a9887 0x34406e8766988b) (w 0x152423a8a3a988f 0x3126172815a9477 0x110e221844d07b9 0x1722226c2df045d)) (q (w 0x541104c4b8982 0x5c1104015803e 0x11d45a64c4d8046 0x31240c94b4d8d96) (w 0x1b6c17f8a569893 0xbf617e86f694af 0x313e21c81a90b99 0x9ce13984270cc1))) (q (q (w 0x1722213c43714d9 0x13ec5124c518afe 0x30c42f98a2498a7 0x268e27089a29863) (w 0x1aec395856d169d 0x315635282c0969f 0xdaa62bc1f30252 0x138452c4c598392)) (q (w 0x3dc5ea4c5b88de 0x317e1f483c098bb 0x1c4a630c0f30589 0x2ad2631c6db0aee) (w 0x7246004ab588e6 0x30de1828c3698cb 0x115455d89711655 0x18c09f4b2b974a))))) (q (q (q (q (w 0x319e3218668974b 0x2bda228c1a508a1 0x1cc2824af789fe 0x264a634c143027e) (w 0x1cc0a049938a62 0x31b620c85e698d7 0x522637c1df06dd 0x4541d44c7180d6)) (q (w 0x263e2ab898e8753 0x2f82607c3fd181d 0x1b0c6154be18e66 0x273e27089ce9857) (w 0xea2608c4f91821 0xfbc1f643a989da 0x2f0e3618bc287db 0x262a610c3131841))) (q (q (w 0x245c8498b8a96 0x258637289609723 0x286a52bc6b114ad 0x1abc3b54a1b8e66) (w 0x2ae35d80aa8ed7 0x295252ec6a914b9 0x1b2c4334a558cfe 0x960128bac90cf)) (q (w 0xc7a595c7391655 0x1b04584431f8e72 0x2ac63578ab09613 0x2d1a5c3c4d7170d) (w 0x161c2064b478382 0x2d563548b54881b 0x117a33ac7330ce9 0x258222fc46107ae)))) (q (q (q (w 0x1afc63144618e5a 0x2ae35580aa92c3 0x1032558c53d1561 0x14c41ea440d885e) (w 0x1cc45384bad8a4e 0x1a5c34c8c3098c7 0x1f7a618c4fb0dae 0xe5c2ff4c7381d6)) (q (w 0xf04231881a98eb 0x2a74422897b092e 0x28d4614481b909e 0x1a3c33e868309a2) (w 0x1b442b585ce8d07 0x1e8c40485908ad7 0x1b041cb849c8b23 0x14f4540847e9013))) (q (q (w 0xbe251ac97f13a2 0x120c23f86f70026 0x37a17cc97f13a2 0x2e223bdc75b0ef6) (w 0x38c0a14a8181e6 0x78c0a44b89822a 0x10e42b54c7789ea 0x31ee136822098f3)) (q (w 0x17dc014861b181d 0xb1434a8315071a 0x303e07b806b03e2 0x250263ec1a3170d) (w 0x235a63fc57f0af2 0x232e63f88cb0aee 0x2d5263fc6b71211 0x1aec47e4c818a76)))))) (q (q (q (q (q (w 0x21c429d88849907 0x321e32c872a990b 0x882641cc831209 0x309c0054c8983e6) (w 0x322a646c0631917 0x303c6468c890412 0x317418289f51576 0x21cc0d988a6981f)) (q (w 0x68c0d4887098bb 0x10e44924c5d98ba 0x31b42f04c89887a 0x95412d866e98db) (w 0x19bc11a885a84b7 0x27343b84c8b8cd2 0x27e1a3809e939b 0x5ec137824b0899))) (q (q (w 0x92e0ca89f902f2 0x9be02280490959 0x113601c803d0959 0x1c4a3e7c7cf0e31) (w 0x28224fcc6e10b02 0x1722647c5810b0e 0x16da648c5cd07c6 0x10b45044c938a2e)) (q (w 0x1a1e3438ace992b 0x2b3e45084e5127d 0x2b3c27184fb1131 0x325e30f8904959f) (w 0x24b649684ef112d 0xb1c64cc61f11b1 0x326e16482c7920a 0x282264ec7ab100d)))) (q (q (q (w 0x17346488a0104fe 0x1b3c567892c9403 0x2b3e3618908925b 0x1e663d287990409) (w 0x19ba3e7c4370f9d 0x18c0a34c9f886e 0x328e21b8a8c9943 0x3296408867f16a1)) (q (w 0x158a653cbe112e1 0x1c2e382870b0dce 0x125a654c6a304c1 0x134c49a4cab898a) (w 0x1ae44a844d389ba 0x13ac2f34cad8d6e 0x9340bf4caf83c6 0x14840ad424d849e))) (q (q (w 0x11340a040c5818a 0x194430241418236 0x311c3e683990406 0x80e50483d50fba) (w 0x1adc2c383931955 0xe6462387e08a43 0x1d743bf47e1872e 0x1dee05a877a8eff)) (q (w 0x32ae2ba856f0fb9 0x29ca658c24f0111 0x13e42494cb386e6 0x32de1c180f5196b) (w 0xeca65cc0ff0921 0x1f1c1d043b3807a 0x1f343ee4cbb8fba 0x2fd61d88bf4997b))))) (q (q (q (q (w 0x32fe0a380bb0291 0x15aa4c3c6db130d 0x3d463b4cc18a6a 0x33161cb83c09987) (w 0x2362663c6c90e45 0x3940a24cc9812a 0x46409f4ccb822a 0x1b7429686f2999b)) (q (w 0x334634c82bc999f 0xed25fbc04917ed 0x12e42e44cd38092 0x3dc15f4cd58a66) (w 0x1a2451c8c7499af 0x10dc2e689cd101a 0x33662bb86450d7a 0x6743e2868f18e9))) (q (q (w 0x15dc4b0886b14ce 0x6944e64a678d7a 0x15dc2e24cdb8afe 0x336625f8cd899bb) (w 0x1dc266fc0f10285 0x31d2534c6bd14d2 0x29a4435868f033a 0xe5c32286bd0ee2)) (q (w 0x21ae02f8146833b 0x1c4a670c0430769 0x2b5a671c57b0c9e 0x1f9c2204ad78a5a) (w 0x1f9e325866e8883 0x339651381270155 0x339e36f82f30de9 0x19a2674c6db0ee1)))) (q (q (q (w 0x2b42675c66f046a 0x14c42e74ad18a76 0x33be1f1867099db 0x18ac37983e30cd1) (w 0x213455e884712fe 0x33ce2328a3499e3 0x2f763a3855917b9 0x31a21e6c6450799)) (q (w 0x1a243004cf581de 0xf12300c6450ee2 0xbbc5ea4cf780b2 0x33ee07a814499f3) (w 0x12d266fc1d519bd 0x7241b34cfd807a 0x340606e875e99ff 0x19ba681c52f0f45))) (q (q (w 0x1dea682c40f080a 0x18ac3384d07806a 0x201c2a14ab19562 0x149c3ee45438f56) (w 0x125c6488c4b0806 0x12f423286bb1082 0x201e18a8c3a8f57 0x322a154c2dd0551)) (q (w 0x7744664c3b8c8a 0x319c3954d098386 0x241c4e3890898cf 0x9e450582da9a17) (w 0x53c0c84d0d8ce2 0x344616b88d89a1f 0x13f416c825d0669 0xf52689c7ed1682)))))))) (q (q (q (q (q (q (q (w 0x16042c386db19e6 0x1ef63de83349a2b 0x345e1ba839314e5 0x346618a874706dd) (w 0x2a343c280010221 0x629383e7175a 0x30c28281fd02e5 0x127c0a182c5027e)) (q (w 0x22b40778c2103aa 0x289c0828891092a 0x149468884790d9e 0x23dc29985351442) (w 0x30e04a895d11fe 0x5ce3838a8f06d5 0x30e36780c30f1d 0x14fc53947858156))) (q (q (w 0x28fa539c0d90a5e 0x1b9447f88ad0e62 0x72c0f08872947f 0x346e04a88fe951f) (w 0x1d9c3e58d1706ed 0x347e1b983d49a3b 0x224447f81e316b5 0x348e0f18d189a43)) (q (w 0xf524cec6e31339 0x1c6438b840b0dc2 0x1b8420585429a4b 0x1a423e9c7d30e32) (w 0xdcc68b87e10dc2 0x1dfa3f0c0d108ca 0x2d43e480d90346 0xaa420587ac9a4f)))) (q (q (q (w 0xaa634686870e26 0x1a1e37182d90e2d 0x1c5e1c983971979 0x23da65ec5e90d21) (w 0x1f72694c8ad0636 0x242a695c53d0a5a 0x11fa696c9150c32 0x4c6834d1f9a3e)) (q (w 0x27444bd847f092e 0x1b445138847108a 0x12f423286bb0d56 0x125c01a8d269a0f) (w 0x2114427897b102a 0x1aec35586d1144e 0x349e68384bd08ca 0x344416687850186))) (q (q (w 0x6ac3bf40c39a36 0xdcc1cc8d168f0b 0x12740878c469a2f 0x11941b98d1707aa) (w 0x18d46224d2f81a2 0x34c61f48670988b 0x143c2a183eb19dd 0x34c41ea45439a0a)) (q (w 0x1d1c4a54cef9096 0x1ccc39889109a0b 0x34c4682891a9a63 0x195632a8cc69a0b) (w 0x10242c481110939 0x311c00183d50f06 0x1e0e06880dd08ca 0x32f2663cd0b11c5))))) (q (q (q (q (w 0x29ca387c70f0c8a 0x1ccc1b54a73819e 0x242419b83150392 0x238c3b788911186) (w 0x346c2bc8577120e 0xb340618d110d9e 0x3e00783c6997b 0x252c48d81e30c25)) (q (w 0xdaa698cd05114a 0x23d2699c1e30bae 0xf8c0074d319a62 0x34d60d985ce801f) (w 0x23ba69bcb2b1205 0xcdc1b58d370e72 0x15dc2bc89090ede 0x66c0b18d0d05de))) (q (q (w 0xf841f485cf0df6 0x84c06182cd0d9e 0x2054423897f08fa 0x1b444268abd109e) (w 0x34e635d84bd0d56 0x282c11c808f0149 0x7aa047c3030446 0x282c31840a5846e)) (q (w 0x96c31841eb850e 0x7ac10c82070446 0x6f404786fb014a 0xef41df86df0b9e) (w 0x33c05b849d0d22 0xb342328767016a 0x21443bc87a10af2 0x213c40a884512f6)))) (q (q (q (w 0x4c546884d157a 0x1ecc3ce87950eee 0x32ac3e683d50f22 0x25fc69c87ad1056) (w 0x12f465e86d1108e 0x15bc355847d0d76 0x84c68880c30aea 0x21dc0ef8142811f)) (q (w 0x41421c876f1122 0xe64029849d078a 0x2a341dd8505011e 0x213c4bd8a9d1a72) (w 0x4c65e86d1108a 0x1b3c232849508f2 0x344425e86bb0d56 0x15bc2ba85bb0192))) (q (q (w 0x308a047c2130186 0x23c65e80b78d56 0x84c25e86bb08ca 0x7ae05a877e811f) (w 0x346a103cabb0589 0x44c005408f811e 0xdb41338aba8447 0x8de39d81e31a66)) (q (w 0x1bcc37b83010c61 0x20a43d88aaf0d12 0x1d9c404839700a6 0x14e1ea8a8d0ec6) (w 0xfa42e781630df5 0x15d4067805307c2 0x14cc10980c30ade 0x25fc23280b70026)))))) (q (q (q (q (q (w 0x211451c897b108e 0x1b444278815153a 0x14e35d84bd0d56 0x1df440480b501bd) (w 0x37e00983d5151a 0x1e3c3b78d371211 0xfa42e78d0d0336 0x2af402980df07c2)) (q (w 0x21344bf897b102a 0x1b444238845109e 0x119465e8533016e 0x12f435d86ab0d9e) (w 0x15d404782cd1a22 0x84c061856f0aee 0x78c45a40539a36 0x8dc393408f83aa))) (q (q (w 0x41440440b78bae 0x37e29980aa8187 0x84c664805311fe 0x8de13b836680a7) (w 0x32f211cc73b1779 0x84c4ae821300a6 0xc0e539848480a7 0x23621dfc1bf1185)) (q (w 0x195c55d45d780a6 0x1cec39c89448ec7 0x224455580aa8eef 0xa7c22a85da8efb) (w 0x1d8c1b4479d8e9e 0xdbc18889708ec7 0x2aec5d147b386da 0x1ece3d9828b052a)))) (q (q (q (w 0x20542b589931945 0x1f3635586d1109e 0x282c12b816305b5 0x109455886fb0cd2) (w 0x1bea0b1c013151a 0x7cc17782c11952 0x34c51042db97aa 0x229a415c8a317aa)) (q (w 0x288668488b503a2 0x25fc23f837105b5 0x2aae368884713a2 0x12f435d86ab08ca) (w 0xdfa5dec0c90bae 0x2f5416083110d32 0x2ef44154c2383e6 0x1df405585d70192))) (q (q (w 0xdbc14a89708efb 0x13c1e2482b86d6 0x1e446238d17037a 0x4c5588cef151a) (w 0x2a027c0d101b6 0x234408b8a8d80d6 0x9b42bc8c690442 0x1cac39d877706c6)) (q (w 0x1a6434f89710e4a 0x27d416083111576 0x309c61b81f317aa 0x319a3bbc56d092a) (w 0xd5c34c869f0c52 0x2f5434a82c10bee 0x66c2e087b303e6 0x11fc1b880130f9a))))) (q (q (q (q (w 0x211c42689d1157a 0x11942ba856f0da2 0x15b425e86bb0d56 0x78c05b43578192) (w 0x2aac4a440b78e76 0x1aec355846506ae 0x15b406480b7097a 0x2dc6118776816f)) (q (w 0x3242b686cf08f2 0x1a643e18b4e816f 0x65c1768105022e 0x27d454d814f032a) (w 0xd9c145829d052a 0x23a1abc34303aa 0x240a3bbca2f01b6 0x28be2eb87c38c36))) (q (q (w 0x5245d581131519 0x58c1dd85050286 0x32423c88f31182 0x9dc02741638336) (w 0xd0c1ab8367117a 0x25fc4e8812508ca 0x2af44278a9d108e 0x12f435586d1109a)) (q (w 0x23ce06d819b0d76 0x13c13b833706cd 0x25fc09288f311aa 0x213455e884f153a) (w 0x11fc00987cd0336 0x1194368884713a2 0x23ce35d84bd0d56 0x28243c8827b0379)))) (q (q (q (w 0x282c36f83e907aa 0x25fc02786f70df6 0x213455e884f153a 0x274423f80130f9a) (w 0x1aac23286d1108e 0x241c06d86bb097a 0x58c09288f305de 0x11fc00987cd0b82)) (q (w 0x21344e8897f157a 0x15d42b786d1108e 0x119424a85bb0af2 0x12f435d86ab0d9e) (w 0x1df42eb80b70ada 0xd5c45a404f945e 0x58e415873b119a 0x14144f0823913f5))) (q (q (w 0x4fc0268073078a 0x101424e81050286 0x144c1f485910812 0x2a7423f86f70df6) (w 0x213c4e8897f12f6 0x11e43688847108a 0xbbc35d86cf092a 0x1aac25e856d02c6)) (q (w 0x8e445e416388ca 0x15b40b1894911aa 0x109415a86fa82c7 0x25fc4bd847f1a5e) (w 0x1b44423884513a2 0x12f435d86ab08ca 0x241c2c1858901ba 0x1ddc47180db02c6))))))) (q (q (q (q (q (q (w 0x32405b8a2f009e 0x2ac484877d0bae 0x27d41b3404f91ee 0x238a0b1c9ad016f) (w 0x32444880d71806 0x6f602780ab0bae 0xafc50d82ab13e9 0x27d211cc315058a)) (q (w 0x724243882b0612 0x104a13dc7331182 0x27d41b6431f863e 0xc24209c97106af) (w 0x1096399882b0632 0xc7e18a8733063d 0x144e47f81e30849 0x8e42c1c0c90155))) (q (q (w 0x1dde0e489ea8b13 0x36c055477d884a 0x175c2c4827b0efa 0x162602781bd0af2) (w 0x13c2c485130bad 0x30dc4fa404f837a 0x13c48441bd9a32 0x29dc1a38bcc809f)) (q (w 0x16261a3822e8a27 0xd22027c04f11ed 0x1e465fc86990556 0x1e441a38bfb1079) (w 0x6623c8cbd514ee 0x23ce08b809d1892 0x23024a4c63f13c5 0x23624f0c88b01ae)))) (q (q (q (w 0x1ec461e49eb8c36 0x28be03c80289437 0xb544484aab83e2 0x240a5a7c04f1563) (w 0x4c02989eb0f9a 0x1b4442389d108fe 0x12f435584650d76 0x2aac00547cd8156)) (q (w 0x21dc089811700de 0x6d40dd8c69115a 0x11e446187cd0336 0x3242dd86cf092a) (w 0x274423f83710156 0x119435d86d1108e 0x15d42bc84bd0d56 0x2d3c2eb804f0ade))) (q (q (w 0xb6e16d89068f9b 0x2362555c1bb110d 0x2ac064805305b6 0x274423f837112fe) (w 0x119435d86d1108e 0x31aa16dc4bd0d56 0xb6c4004b4f89fe 0x35c4754bbd809e)) (q (w 0xc845ea4bf99136 0x300e1a3883c97f7 0x23fc39885830f21 0xd34029890911b2) (w 0x1c9c13981989847 0x13a411786c9068a 0x2f3e1a38bce8d93 0x13c2b687cd1845))))) (q (q (q (q (w 0x36c44747cd977a 0x2a552caa51112 0x53c0a6822f0102 0x1b22040c17f02f6) (w 0x200402746c9979e 0x71c438404f8f9a 0x74c43947cd837e 0x23da3e6c7cd114e)) (q (w 0x2ef64e388019562 0x13c2998525120e 0x31265ea88d89847 0x241c45680c90642) (w 0x13c29a853300a6 0x994020801498cf 0x1e41a3809f032e 0x259c014830b02da))) (q (q (w 0x45c005806b03e2 0x3bc0df8c690226 0x5646a88e1117a 0x10619080ef1891) (w 0x27e39785131389 0x308c00a80411159 0x11e4633848506e2 0x14c3678465092a)) (q (w 0x14cc2bc85bb0ada 0x1b4442389d10a6a 0x1aec25e86ab009e 0x1cec0ee87b2802b) (w 0x175c47f8ab111ee 0x5b655888928083 0x241a020c0411159 0x10602780410a82)))) (q (q (q (w 0x102289cb771099 0x540278525177a 0x127457a83c48083 0x2114427897b153a) (w 0x23e43688409080a 0x3bc29e8af70b22 0x119451f88ad120e 0x143c25e86bb0d56)) (q (w 0x72c02988d9009e 0x5402088ff1186 0x18a428986d091ab 0x101420787031206) (w 0x16443728731013e 0x23542a0853f120e 0x1aec35588ff1186 0x143c292856d097a))) (q (q (w 0x237204fc015009e 0x5447f451398d2 0x164630789008a7f 0x23e423281051012) (w 0x14c46c80ef15ee 0x75c368884512f6 0x235635d84bd0d56 0x4fc470c06b1919)) (q (w 0x22b407781d711aa 0x1eca46ac05311b2 0x150446a49678e76 0x235629f8041009e) (w 0x8841ee82630dd5 0x27162cb820907e2 0xaec05e800b0bba 0x38c07981370272)))))) (q (q (q (q (w 0x14c3c888d8826f 0x27123c8c7310ada 0x2c0aa85e300c6 0x38c07982bb026e) (w 0x29dc1a486970f22 0x27a40af8703061a 0x342c3728a3f0e62 0x15b402988d9120e)) (q (w 0x10400a804f0a4a 0x235429f809f0302 0x1cc27f8144802b 0xc1c18b84128083) (w 0x2a204fc73b1056 0x5fc0c6830f051a 0x238a09bc07902f2 0xb245184015802a))) (q (q (w 0x13c29988fe82f3 0xa361678890831b 0xc3c0404307802a 0x1ddc0df88c48103) (w 0x104e16488f6861f 0x241c02988d90efa 0x15e429a8307031a 0x150a0c6c015009e)) (q (w 0x63447f453f8512 0x178e0e888c2831b 0x2364456809f11ed 0x14c2dd88ad1462) (w 0xb24183818d013f 0x78c47b477d802a 0xb24183818d0f23 0x1094483418d802a)))) (q (q (q (w 0x14c46c830791ee 0x13c3be854111ab 0x242400a82c9031a 0x13e0a780b6802b) (w 0x1aec3558b8519a9 0x42451340b7897a 0x66c5c28c4a831b 0x1df625e86bb0d56)) (q (w 0x37c05b8ce51a4d 0x2dc3be88d4816f 0xd46728784816f 0x11fc24b8c4b0026) (w 0x2d44e8897b102a 0x2ac4238845109e 0x119405b86d1144e 0x2de25e86bb0d56))) (q (q (w 0x149448389c711ed 0x2ac405b88e30a66 0x7aa05bc28d002a 0x66c63440df81ba) (w 0x32440a85c903d7 0x11e436880ab109e 0x1aec35586cf092a 0x175c3bec5bb097a)) (q (w 0x22b23c2ca27020a 0x2364483842503aa 0x14cc29a88f700a6 0x4143be47858f0a) (w 0x1e1405b477d944e 0x785802a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16118775923458627952947131184775880710),(1,220453289377796),(7,812116776543489274743064010757),(10,567520079878217813),(14,66800826099900788803485832),(18,77681453790995008613195909),(32,8301940149613401129108),(37,1851166044494749950994280979664592602554622034),(39,477902286077325449020279333019),(41,66526292647977),(62,72845344589573134576918664),(64,626464157218668824716580651142),(71,869283249036984348),(74,1843241),(79,631417427758145933034125787164),(80,549707643026093256057979797638),(82,1315111018065862660),(85,544986138285875220),(86,14093884496542821785631),(91,77074629378151097603645525),(94,837758051981418645),(96,32071459221906423688003497983818244120),(97,103368728957680200691892297),(98,116010960257179),(101,2515249074903823188992562502352900),(111,25691629156803867679301638),(128,954848893111279751),(131,1842020078028251140),(133,465525885967551004076928298734546093023236),(148,9335065929974743187604),(153,58337718227329878233645143),(154,10201538601),(155,344402312521997222101737868195732145635461),(157,13577375657532561612848),(160,67103352950413652806238343),(171,8043649699386536173714),(177,58337607609941672504590495),(179,314474552157359355011298205716),(181,435803256654214220941869826184),(182,105563317805080),(185,63475829722052425678556518479567962206),(186,139654620700759),(188,5940558740996733272117),(198,4464535452037144633369),(206,314473646385412919117136715849),(216,10201079849),(222,9335065917328211648672),(243,2576145825245727450618361171550216),(245,5030592243528567645564446555930657),(257,267899006101330228823163046517267174023857346244345877),(259,869294245563105428),(263,3547457),(266,14093884498192089227295),(267,1148555909729329329),(273,716156463525970052),(274,1432213955031851038),(275,19345063877848428137775132),(283,869299194304921649),(284,9408978994412616229012),(288,7969961824275477561497),(289,9445872497403912134830),(290,99517749108884),(292,138548934615101),(293,4503239673990855957787666187206804),(294,8744747577974843482260),(301,1657386790648406055),(303,126941269622481847775969294),(304,124257968619629),(309,1013428127551529110),(311,999917878961823879),(313,131957436235919),(317,631425891714888518797667762206),(321,4612231001816760033300),(326,10201538613),(333,132504104681649),(340,63473212956931659042167562966651002898),(355,8053596213),(365,9297974231208796282965),(372,1108009767241474203),(376,14020088509750529499195),(380,38091780385588636199186320060911211887806214455302),(382,114852565098911131373051949),(385,56494542810656395003609061501729742854),(387,1148510824450457664),(389,103915996954781),(391,5940558740992907526172),(399,9408979020801700700329),(401,2576168112700238546999185020272672),(411,106115690905630),(412,1148540514956067020),(420,633902378470275642222282490014),(427,9445602264933461205152),(444,3320792278522472734724),(447,9408947495606255362220),(466,981902929958609095),(468,1040449724912705683),(473,963883583378350217),(479,88521223381022),(486,886403455877045606088104812582),(490,224306412503116),(502,9445872495206566863053),(509,7969898762884168753285),(518,124826276857160326758129737),(521,12885893173),(522,12654997919800834670662),(526,9076770979996205965462),(530,1148557006153785504),(531,279803768724218863351327096840),(544,33853465129440271045066768),(545,123709689569481),(548,77380144799408473029337248),(549,77379554490087314904318097),(550,999917878961578119),(552,106389051208817217095589913),(553,99136086568917154631131144),(554,9445818439364506919072),(555,138004548583588),(559,1080987069898621072),(560,1148557009912176828),(566,8052963399303364421297108674592772),(576,12544200349672429617172),(579,9445881489758954447001),(588,12617996333166656798742),(589,2393564522011669832017055712542742),(591,869294245831483545),(592,139101174472878),(598,999917878962077846),(601,968391031027835033),(617,1117009261793714201),(628,77380661402821424854696095),(632,1013430876733325513),(638,4686036011202409857086),(648,102762974739760578751537172),(649,41210611658986025820422552859412529192),(650,126941712488478997090025498),(656,103367843595028905834700873),(671,7464233777429254097189286128615441),(673,911161349783844494285801390108),(679,1139531116677685405),(690,1135030266232471708),(692,9445818464105330745520),(693,299617157098822182934153920544),(705,671102871106412629),(708,1148522920823586975),(712,1384550),(713,38084668604606074516504606),(715,9408852908469007302810),(716,62870636662092569238446216),(721,2039880),(722,102763306749625409194074141),(724,7932901679850289528979),(730,9371954918370892693659),(745,7969952822021810364549),(746,3088753),(747,92367097618517),(749,9445746381770133438623),(751,7464483874264993666006132504510512),(753,123708011454494),(756,27112816739),(762,76472675617387814373859476),(768,945894393560890520941642891302),(777,9445872482560035258516),(795,9408852906269715611798),(796,9445881522748665798861),(797,77380587633869974691815598),(809,14905473675745324285998),(810,9445881521099398504638),(819,63474551769297054193658676232479154225),(822,972894631594598548),(826,9408979023553701093566),(827,12885893161),(833,4464557972784060899348),(835,14093884494344268259387),(840,124826092412252981700476978),(842,124806717800596),(851,114852565098911132782338093),(868,633902377990552182424838856854),(873,846786653983331405525146026057),(885,1153061706366836926),(901,633901773380077451713015414940),(903,68629589690348594783829128449303920690),(907,3652860698394811244615),(908,1720444884026638398),(909,1153060609002537147),(910,1153060604975915181),(915,1153061708313116862),(916,7896021713497137275014),(922,140204444491929),(932,99136086568917154765545489),(940,2804229396311381688324),(941,213856219611140),(942,216055242866692),(943,218254266122244),(944,314471832406338143370275766292),(945,633902378027522243312808796336),(946,222652312633348),(947,224851335888900),(948,3547423),(949,126035128795223068785541180),(950,309521886043754414385807376404),(951,16644571177),(952,14093884496544566927454),(953,77077323035185857238147232),(955,869283249036443676),(956,3547409),(957,15717068780757343856017412),(958,418469979155607759166624161877),(959,1106912743459221716996),(960,3252503),(961,3813588058012331324871311365600783513331867654),(962,77073670124928071759470656),(963,102763306749625409193877524),(964,16643432489),(965,99136086568917154765414417),(966,3350811),(967,16644472873),(968,123705863905344),(970,3350821),(972,2140029502325107515398),(974,72846082535908822301802655),(975,8855473099851636269140),(976,3547433),(977,216060075294796),(978,217707194990636),(979,222105241501740),(980,224854020571180),(981,8032705816201340521614119382196256),(982,222657145061452),(983,3547445),(984,13208400238163494363143),(985,9445881489759290073248),(990,15089724917309073899550),(991,9445872513899875238061),(992,1139516821416157327),(993,1384560),(994,103366958043230825345597513),(995,3252551),(996,106389936675054051691593757),(998,725163654659670032),(999,314470926191611300160465256496),(1000,14093884496544566927422),(1001,519972560664945459071521020202317666304028),(1002,117658348609669),(1003,99136086609449551411879961),(1004,124826092304153396034289690),(1005,126035018123768025208995866),(1006,217709342736460),(1007,99517144924307),(1008,37726427271556591028104045687359086459100659359750),(1009,959350843269857414),(1010,117108257235078),(1011,13577375657530682368048),(1014,4686036011202275639356),(1015,106389641527147772021833753),(1017,1153027618150523025),(1018,9408979023553499766974),(1019,124807187701924),(1021,36574286151890077655572502),(1023,3137895),(1024,12886147193),(1025,139642339319839),(1026,2454463750954141690464541191045137),(1027,1139514621720789020),(1028,103366958002694580072947734),(1029,9445881489758954578080),(1034,3514721),(1035,1153027619626934417),(1037,513182367407178999585488098445418220298310),(1038,7047444454062500708488),(1039,3136320334185749331972),(1040,99136086609457797950636040),(1041,240188176162202194881257144328),(1042,9076766473646993752159),(1043,1153058410315129045),(1045,9445881489759759835296),(1047,140754200223957),(1048,2576175540340474259280834415018016),(1049,33854018585804027250196524),(1051,9445818439364976574623),(1053,77379554463065167451390111),(1054,9445881522749001416894),(1056,106389936675054051826204704),(1057,106115355779217),(1060,869298093987987519),(1061,1837530776884428881),(1065,77078245219249011094184093),(1066,968373436358566035),(1068,106115355779088),(1069,4575283472122610548780),(1071,2576175539736011349473519827648544),(1073,106390158035981287140098077),(1074,106390158035981287140532256),(1075,633902378470248625024578281678),(1077,7969714099905612619911),(1079,1148557007630377119),(1125,1144031963700273247),(1136,99517144965257),(1145,4503234736435614099234905578946695),(1164,1157494381789184064),(1174,1121515609998917656),(1182,8855401035659521876039),(1188,1153061709319471277),(1198,11275280449),(1199,954873080286290009),(1200,14093884498193632993367),(1201,84122438606985),(1202,99517413433477),(1203,9408852893623049855136),(1204,14093884498194169839678),(1205,1139528917520589001),(1206,6383316631413488566420),(1207,7708157486397560813708492415868996),(1208,140200686117036),(1209,1720444882952806462),(1210,110511187443849),(1211,77380661420849018577494191),(1212,9408812373322977894598),(1213,3383639),(1214,633897844481704544924962390160),(1215,3416445),(1216,13023964333070359429180),(1217,2535603292888878138225496202870816),(1218,435807185773826451725500874887),(1219,115457101809206640602046526),(1220,1153061708313116883),(1221,1153060609002791125),(1222,1148541615004565708),(1223,77380587521266241387331744),(1224,1153061709319864540),(1225,106389641527145573804253216),(1226,9408839395470833500310),(1227,1148536116774953113),(1228,99516071190662),(1229,3383679),(1230,14093884494344268242975),(1231,716156463526068356),(1232,87421443301508),(1233,968391031363379333),(1234,314474553190503138225136828496),(1235,9076838540034976899143),(1236,1153060609405583580),(1237,14020088509750529450013),(1238,106115691282591),(1239,7969862721992052097160),(1240,977365239832674376),(1241,1724945185656176728),(1242,1148557007965921468),(1243,8117540287063797440665),(1244,972865490711134341),(1245,287233222348656069942127542292),(1246,192970331111500),(1247,869283249036984350),(1248,65287639638491247896166430),(1249,77076142159802075190575246),(1251,1148557007965921461),(1252,19608202266205466020106811986078670880),(1253,3137889),(1254,2576168111189302646921681460396064),(1255,120960709206217),(1256,3416405),(1257,2892117),(1258,83570937364504),(1259,103668968123693699798007840),(1260,2393564522011669832017055712854048),(1261,12581075819022487420936),(1262,968384434159108228),(1263,9408965508355497582782),(1264,6641539518845151330325),(1265,1153061709319864508),(1266,119307279958088),(1267,1148557009039663292),(1268,1148557008301686972),(1269,1974312),(1270,57429843203460139597349006),(1271,837769048171552933),(1272,689132662241525788),(1273,135802303979668),(1274,106115355779241),(1275,8006697660043565269044),(1276,14093884494345342246999),(1277,8006589573650897764380),(1278,7379386762146062336052),(1279,136904298913985),(1280,32154284995056160535286354257552133638542059749408),(1281,84122639433780),(1282,1153060609002799292),(1283,9371635122109512581172),(1284,3320765255823988736044),(1285,14020088509750529368109),(1286,9445705853218019000392),(1287,103366241001619),(1288,117110606307475),(1289,117110136283270),(1290,9445872513898734166197),(1291,990910129817165977),(1292,968358042658717828),(1293,886453928529969478109954899991),(1294,9445872513898734067869),(1295,108203214751035350655295561),(1296,869283245211238428),(1297,9335025395928627650713),(1298,7969952822025031950489),(1299,544987237797502998),(1300,1139546507558756505),(1301,3514709),(1302,141295566585920),(1303,59243416400319521383055493),(1305,3449209),(1306,1032479776197398126353701290061),(1307,14093884495993535733819),(1308,3383655),(1309,1139534415481462938),(1310,140204444418241),(1312,990910129816895557),(1313,65289669010057028514799751),(1314,633902378359608698477062373582),(1315,633902378211994207992644591822),(1316,122609975935006),(1317,299617157098799662736792502340),(1318,118207768879236),(1319,7969862734086948462728),(1320,7822108621017824526366),(1321,9445872482559699689625),(1322,4612231004565740871740),(1323,14020097521897922011165),(1324,972894631594893460),(1325,106389051217826614903808017),(1326,12581242474749963731004),(1327,116561655111769),(1328,7748752016770491319457928652120096),(1329,86321931657350),(1330,7969714102104837128325),(1331,38388006954235494054682697),(1332,2576168111189302633407583976308806),(1333,240188780772721987431166410760),(1334,240188176162202194881391362056),(1335,240188780625112002195978715144),(1336,9445881522749001547998),(1337,3431477246561202905094),(1338,2140029502323630850052),(1339,139100905971886),(1340,77682818922115706425475220),(1341,15827743316089602965536),(1342,14130768977492932526140),(1343,2535603292888472287334577115463712),(1344,7969808679346279424133),(1345,103367843486943064869191750),(1346,2793801),(1347,106115020243117),(1348,14130642861308592717904),(1349,3514711),(1350,761192459464155270),(1351,1013398437112299536),(1352,14020097521899197530204),(1353,9335160511064878760114),(1354,102762273731957281459183645),(1355,2535603292888472296343975930331168),(1356,314466089824209518745889587232),(1357,140204578291884),(1358,3514697),(1359,3547417),(1360,1153027619291390109),(1361,106389641527148872540086289),(1362,810733705034899477),(1363,4132561614353581309996),(1364,11073388584),(1365,9371594577066536214561),(1366,623989487689483388551901184148),(1367,99136086609457797950652424),(1368,10201538625),(1369,103366240927878),(1370,972894630990749843),(1371,141303955857534),(1372,99136086609457797950652484),(1373,106115557138606),(1374,3481969),(1375,3023201),(1376,279807093454708266964170965024),(1377,12885237785),(1378,12886278169),(1379,3481929),(1380,900799097895395409),(1381,1139548159443697837),(1382,864776896871931929),(1383,16712130686),(1384,106390084249006641569308697),(1385,77078245480485829578571935),(1386,85768417288277),(1387,102763306875729497698246724),(1388,2576175539736011340464119670374431),(1389,117112149426308),(1390,887312492832915590),(1391,66497856775239681491239059),(1392,62870636653085369849487502),(1393,9408812373322977427551),(1394,9371846778646742966353),(1395,240188780625143531241661005846),(1396,1013430876867567764),(1397,39881383643390443131807643919503704200),(1398,4868332964281059952614886513688712),(1399,11274821685),(1400,141304224751680),(1401,12654903335411828588624),(1403,8301940149613870915732),(1404,846776246755106969),(1405,79172421296209),(1406,99517748904069),(1407,1824027674583752780),(1408,972895731307806868),(1409,1783495277937418316),(1410,77380587633836983369572437),(1411,13208400242012121096262),(1412,124825649622825824359596054),(1413,106115557081245),(1414,9445602264933125587089),(1415,138000857333908),(1416,85767611424789),(1417,38387490413869084560539692),(1418,841837009925958029095454613524),(1419,138544975421525),(1420,2039920),(1421,74357461274957479163379847),(1422,7969808689242353901701),(1423,869294244891959444),(1424,9445872513896586584242),(1425,9445872513348709875893),(1426,5213094309532466471032427897823368),(1427,13614134027244725207072),(1428,279807093454717276362448961568),(1429,1148550409084117152),(1430,13208422764408774385734),(1431,114852565098911130903347229),(1432,77380587521266241387438240),(1433,1139547609419489461),(1434,7969952822025031950483),(1435,2352999702804366491168061698342932),(1436,9445602264932722991264),(1437,8523395679932774531204),(1438,2576168112700718175857000131002400),(1439,9445881489759289999505),(1440,14093884498194169970782),(1441,138001327235220),(1442,871608923153180823623779778592),(1443,62870636590033325060661384),(1444,106389051190798420002734111),(1445,38388007003766293057208349),(1446,1148538315999994054),(1447,68009493705636830541693076),(1448,1896081971496255576),(1449,626473226044032464684051505287),(1450,309521583406480150505382707232),(1451,1076486768202145926),(1452,103366240837765),(1453,9335065917328211574932),(1454,981886983952621719),(1455,138552693170293),(1456,140754200223897),(1457,106389641527148872808988745),(1458,1153060609606951100),(1459,103366241132692),(1460,105015844151461),(1461,109959283679319),(1462,13909281932424078098464),(1463,77379554490087314904653984),(1464,1139547611433017560),(1465,1139548160853287132),(1466,124829818654540477128917062),(1468,13872496543863466008649),(1469,1035941177416278153),(1470,4990042282926429514369593045598345),(1471,309519165997544756920166334510),(1472,309521583406480148304010412061),(1473,299617157098822184033665548320),(1474,1589837196835061848),(1475,299617157098894243277373513760),(1476,7969961813278951940243),(1477,7969714102104837202053),(1478,1139547611432943809),(1479,124255820685381),(1480,75264118746180302954217619),(1481,7969714103204348756103),(1482,972864940955279495),(1483,108203214796074095909396553),(1484,14093884491596093440062),(1485,115457101755155197662339103),(1486,279807697917618074278758318112),(1487,63140865388220205712150747939890217006),(1488,8855513613009849483408),(1489,9445881489759759859872),(1490,6235720156976914792583),(1491,2454463750953551331603788507381789),(1492,7969961801733610020999),(1493,972865490711117959),(1494,1837521980522930254),(1495,9408924951216752156825),(1496,4605276766547374598339218445303158230772858924),(1497,1153060609606516901),(1498,19608080564319599263883720399700631583),(1499,14093884498192559169598),(1500,9076770979996407218326),(1501,990909029500231833),(1503,1139547609352544449),(1504,7121298999747663880337),(1505,9408965514402811355326),(1506,77378373745324965554774164),(1507,106389051208817216625811481),(1508,66498779337639292866560134),(1509,106390158035979087915786269),(1510,9445881516150320775343),(1511,77380661294709194334920854),(1512,8302025742199402438809),(1513,846776247694557317),(1514,103366241099924),(1515,9445881514501254799550),(1516,8043649714781443809426),(1517,8523368657784919343254),(1518,1139540463197888669),(1519,7969862721992052097172),(1520,140204712665261),(1521,544758906216522944908151144581),(1522,9335178526013210984613),(1523,9335174032858474356889),(1524,6235715653377287422097),(1525,972894631594926228),(1526,9076798002144061571207),(1527,8191327264457945718919),(1528,8191327264457945768071),(1529,1121518367436087431),(1530,74357461301979076927676551),(1531,9076770979996205637767),(1532,8264952076524132671509),(1533,1139510222869733524),(1534,74357129229057803783684231),(1535,1139528917520195737),(1536,7121289985950399856799),(1537,77380661434359819607072927),(1538,1130525566757953671),(1539,76472860125378542650794137),(1540,869294245227503764),(1541,68010194790009567702106260),(1542,968373436022988947),(1543,959372835650085017),(1544,117111478493331),(1545,9335178524913699397813),(1546,9445602263832808652945),(1547,13577312605486161862673),(1548,9076798003793396162695),(1549,314470019017617729175188652064),(1550,106389051208817217095589917),(1551,4990042282019735149658621567631494),(1552,8117436686676624883865),(1554,9076798003793396162710),(1555,99517144965267),(1556,1693419988264329289),(1557,140204713124056),(1558,9335065929974743187652),(1559,1148557009039925461),(1560,1153058408100176025),(1561,9371954918370355814558),(1562,8301940149613870915734),(1563,106115422920873),(1564,314474552895283167754157989920),(1565,7464241208394663038736820637122636),(1566,886453928529969478109954899974),(1567,2576175540340953888138649525747744),(1568,2576175540340953888138649257287712),(1569,711647912471830561),(1570,1139543211641413789),(1571,1842018980395655174),(1574,792726454291046533),(1575,106389051217824415410806801),(1576,106390158035981836895911967),(1577,9187437930889862357145),(1578,116010624778388),(1579,76472860098353094246867092),(1580,9445602264933595340953),(1581,118211795820692),(1582,711654512695975969),(1583,99135938994968413849854022),(1584,846776246755074181),(1585,9408979023553500029150),(1586,7121289985950399848601),(1588,5030592243528567645568295047970964),(1590,9445746396616225054880),(1591,9445602263833278357649),(1592,7969754636150751002757),(1593,117110136447123),(1594,108203214782563297027350601),(1595,8301994206003069091976),(1596,2454463750953551322596588447334417),(1597,8818336396986193051784),(1598,2454463750954141640928243824713757),(1599,17046642807),(1600,309521583406480148304480174109),(1601,16644751479),(1602,9297861653862831333392),(1603,77078245480481981489201327),(1604,1080973868241920017),(1605,911161349783907541930933338188),(1607,38386900045993434027507756),(1608,12986944728738331992096),(1609,8265145769249180598430),(1610,240187571441019956135555612716),(1611,1384568),(1612,2039848),(1613,532533),(1614,191870819483724),(1615,13577312605487772540976),(1616,7969754636150751019143),(1618,1589837196834832467),(1619,140204712665279),(1622,139653412757623),(1623,77379554481079565961142425),(1624,1067465272343003277),(1625,222854899623056136557652131844),(1626,8117526769666905809044),(1627,990909029500002437),(1628,8117526774614708363397),(1629,30830929165428868883472390),(1631,972865490711109768),(1632,2454463750953551304580541140172829),(1633,8301994206003068993669),(1634,99135717634043377827258436),(1635,990898029350322228),(1636,1843368),(1637,7969961830870668173448),(1638,7932820615056929751176),(1639,14020088509751603454037),(1640,135802303979684),(1641,1035941177416278183),(1643,959370086871089305),(1644,38387564200849228427763744),(1645,2576168111189302646918382388240409),(1646,106390158035981836896362576),(1647,7969952812676565639318),(1648,1035941177416278159),(1649,115457101795695841048797263),(1651,14020088509751603191861),(1652,14093884498193834369118),(1653,1657386792661942317),(1654,106389051190801168849281056),(1656,113945870734200160901775437),(1657,1032479776197398126353835532365),(1658,41210611658986026595257867047414210710),(1659,99135164195684672269000721),(1660,99517144924221),(1661,7969952790685863182469),(1662,74357129229057799958372487),(1663,7121298999746992791705),(1664,14647097629632178044934),(1665,14499559723435532320797),(1666,1157564200911634496),(1667,2454404322577741740229152429244437),(1671,57430876234641815261855886),(1672,11275280409),(1673,520004296044201963825927713729290068033566),(1674,8458775002182810418343014640050261),(1675,27204041057644087159070738),(1677,786473),(1678,1825632291587963886026666780180484),(1679,67797524091525848814907959157025521737),(1680,9334921795540850835480),(1681,9335065917328211706009),(1682,1010274529158647972564272996414),(1684,139100905013276),(1685,1783494178157273166),(1686,105560633049152),(1688,628950009975867557095984758808),(1689,633902377437019264621860823188),(1690,106389051208817216625811473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23562d585b307b9 0x4c1f083bd0eb1 0x2ac2e2847f016a 0x213c40a884713a2) (w 0x21144bd8497006a 0x1aec25e86ab0da2 0x2102009ca2708ca 0x66c0e9890315f6)) (q (w 0x125450e8cf50e5e 0x238c37285bb0d9e 0x2364456810508f2 0x213c40a8053120e) (w 0x1aec25e86ab0da2 0x14d42998525144e 0x2de00a80b70026 0x37c3af81ab0f55))) (q (q (w 0x125c01a80b501ba 0xf8623286bb097a 0x2de3c282c9016d 0x289a3accb111121) (w 0x4242f14785802a 0x224447b88e312ce 0x175c05b878511fe 0x238c0f189668f0b)) (q (w 0x289a4b3c8ff11ee 0x259c2eb49c5820a 0x28760a6824a92cf 0x1e1605b89670f09) (w 0x259e07380f90015 0x1f6a518cab10f09 0x1b7468e47db8dba 0xbec37d86f707d2)))) (q (q (q (w 0x11fc05a8d0701b2 0x25fc4e881250906 0x25ec24b8035108e 0x12f435586d1108a) (w 0xbee51384650d76 0x23e451fc3970b21 0x14c46c804115eb 0x2dde07788ac9623)) (q (w 0x23fc2a081051622 0x1b44422897b092e 0x119435d84bd0d56 0xbee47182fb144e) (w 0x21144bd8af5092d 0x1aec35584650da2 0x41457ac041097a 0x23fc51385d70b06))) (q (q (w 0x160e00a80b71462 0x289c0828af50bad 0x28c400a80b711fe 0x884132804a95eb) (w 0x29dc00580630412 0x3cc48389e90576 0x289c0828af501c6 0x1aec35584650bae)) (q (w 0x160c47f8525097a 0x2dc3c28a3105f6 0x345c1814015802a 0x12f435584650726) (w 0x54471404b8a5e 0x2de05b88fe802b 0x27a17dc28d0029 0x2dc17d801501b6))))) (q (q (q (q (w 0x2dc141809e8607 0xc1a04fc30305f6 0x27c02988d90f22 0x24a204fc2fb016e) (w 0xb2404f40b7986a 0x14d445f4015802a 0xbee324866e813f 0x1a4200ac0151211)) (q (w 0xf52181c52d0e2e 0x219464881070806 0x15dc09380d50b9a 0x20542bb8a271122) (w 0x21144bd8a83109e 0x5435d86ab0da2 0x23e2083c4bd08ca 0xe4e2eb81278c42))) (q (q (w 0x14841ba810b1121 0x21144bd85770726 0x120c293848507ce 0x211c4e88465020e) (w 0x12f435580150da2 0x30243ac41078d76 0x42e47b85d70192 0x30606080c917a9)) (q (w 0x13e4618133009d 0xa0c2eb8c091159 0x65c01f81948727 0x13e461804f0266) (w 0xebc30a83b30441 0x2404321820b0c0e 0xd9c19489870e2a 0x7b414a87f719a2)))) (q (q (q (w 0x2c3ce8903009e 0x1aec24a88ff1186 0xc4c36d858b0ada 0x266c2eb80e701f2) (w 0x12f435d86d1108a 0x542c58a210d56 0xa0c0838393115a 0x53c0b1404f8216)) (q (w 0x302c16281ed01cf 0x13c47b410b8626 0x178c47f404f91c6 0x53e5ad89068267) (w 0x6f4483416391fe 0x4cc1c9c8ff0417 0x542c5804f0267 0x238c47b85d7020e))) (q (q (w 0x1edc6958d12809f 0x2d406080d50ebe 0x1c4c2058a27006a 0x25ec24b86db1336) (w 0x1aac00a86d1108a 0x30623286bb097a 0x289c06081091121 0x23fc510814e8183)) (q (w 0x32444880d3031a 0x175c02781070182 0x1a442fd85e88183 0x1b6c4cd871305ba) (w 0x1a442fd8cba829f 0xcd408682a91a2e 0x1eec12e80350d56 0x266c389840b0f5a)))))) (q (q (q (q (q (w 0x1aec25e897b092e 0x102c3d6814f08ca 0x266c24284970e26 0x14f429689d112f6) (w 0x2ac5138847108a 0x119436d84fd0da2 0x5425e86bb0d56 0x175c08381328553)) (q (w 0x30602780c10552 0x41e18a8b431429 0x13c060818d1121 0x22b2027c8e311ee) (w 0x230c29285410216 0x1bbc4df82db11fe 0x30600a85770b16 0x42e53987671a3d))) (q (q (w 0x26fc06480c102c5 0x4ce00a85770b16 0x4cc1418b770181 0x4ce31085048183) (w 0x175c4df80c10725 0x542c58577009e 0x18c08b813e8183 0x6360898a1c82c7)) (q (w 0x42e06c80cf0215 0x30647180c111ed 0xdbc141c2951359 0x27d42ed42db98b2) (w 0x1d1c16d83190612 0x75456a877c85bb 0x13c2eb81e311fe 0x4cc0a343938182)))) (q (q (q (w 0x3cc00580630267 0x289c0828c6901c6 0x1b3c24a84790b76 0xb1410d8366875f) (w 0x1eb422986528767 0x21c4296847d072e 0xc4c5a587ed13f6 0x102c12e83b305de)) (q (w 0x125c5a0804d00de 0x266c54e813f0286 0x213c0828cf312f6 0x289c1948847108a) (w 0x1b6c27e82a90da2 0x12f435d86ab08ca 0x3041c983af002a 0x144a1d9c5d7009e))) (q (q (w 0x1b3c24a8479138a 0xebc1d9820b00a6 0x175c02780c10726 0x289c0828132875f) (w 0x18c367849508f2 0x882099c20b0016 0x4ca105c20900c6 0x32407180f30552)) (q (w 0x13c2eb8393075e 0x13e47188f70182 0x1d9a060c3751965 0x13a099c0cd01aa) (w 0x193438a42a99562 0x23fc57b88f88727 0x22b45fd8906875f 0x127401683c28767))))) (q (q (q (q (w 0x2a74422897b0732 0x72c1d7402d909e 0x24021ccc8ff1186 0x1ac307813f0186) (w 0x72c0b18c270016 0xe6423288ff1186 0x1aac368884512f6 0x162c2bb86bb097a)) (q (w 0x30e2eb82a9002a 0x8121ccc6890fa1 0x1a2430287d1065a 0x24041cb8c3d0c8a) (w 0xac30d89030c1e 0x266c51c80530016 0x1b4407980e3108a 0xf0e35584bd0d76))) (q (q (w 0x72c03984ff1725 0x23fc46188f90016 0xf9c3d6879b0786 0x38c07980ab090a) (w 0x274423280c30192 0x1aac02786d1108e 0x162c2bb86bb097a 0x175c00a85870b02)) (q (w 0x34ac17c40c38552 0x13f4088832d0f02 0x28dc42382150db6 0x119424b80351336) (w 0x1aac368884512f6 0x5451386bb097a 0x1dfc06c83b28553 0xaa424b80350bae)))) (q (q (q (w 0x11942908a27016a 0x1aac368884512f6 0x49400a86bb097a 0x1f4a17cc04f0186) (w 0x42c23f877b001e 0x2b419786e10182 0x266c42389d105f2 0x125c01a884f153a)) (q (w 0x148451380b50552 0x1b44422897b08ca 0x5435d84bd0d56 0x3e02780c3024a) (w 0x16ec28288e10289 0x1b3c24a8479001e 0x175c0618a27020a 0x1b6c181400f8776))) (q (q (w 0x42e35d86ab08ca 0x72c09f81631519 0x4143bf80b31186 0x12c3e942a9824a) (w 0xaa410a832f021a 0x2102154c03511fe 0xef415485bb03d6 0x2ac24283e706ea)) (q (w 0x1b3c24a8479001e 0x20544cd884713a2 0x25ec2328497109e 0x12f435586d1108a) (w 0x30c51381050d76 0x3e2eb8015009e 0xf0c4568d030f2d 0x3bc422897b0a42))))))) (q (q (q (q (q (q (w 0x32424280ab07ce 0x1b4442389d108ca 0x1aac25e86bb002a 0xaa65e588ac83d7) (w 0x175c02781eb001d 0x23fc02088f8801f 0x3c08285d70083 0xd4a0f5c0c3144e)) (q (w 0x61c05182f999f2 0x2e6c197814b087e 0x32ec088878d0fd2 0x100c3c08bad0f46) (w 0x31a40cd88410f56 0x2f2c00985310a4e 0x11e405a81eb0b76 0x1da410786cf092a))) (q (q (w 0x28dc427881510a2 0x125c01a81051336 0x1b44422897b08ca 0x289c35d84bd0d56) (w 0x49400a804f0186 0x102009c00f0bae 0x280417c4041820a 0x2e6c19787190ca2)) (q (w 0x21042018cbb0002 0x16ec2938c690336 0x2ac24283e70082 0x1b3c24a84790026) (w 0x211c4e88851041e 0x266c51b884f102a 0x119424b8035020a 0x1aac368884512f6)))) (q (q (q (w 0x30c51386bb097a 0x175c0928015009e 0x30d447c4001801e 0x23fc46181cb0027) (w 0x2dc5b9893c8083 0x2202051c14709fe 0x28c0f0887b0c4a 0xd4c13f88ff11c2)) (q (w 0x32ec5cc8b1305ee 0x1c643e9840b0342 0x2b419786d90dc2 0x83c24a8041042a) (w 0x4144cd8a3710a2 0x25ec2328497006a 0x12f435586d1108a 0x149400a8a270d76))) (q (q (w 0x2ac24282a907ce 0x3c00080c901de 0x213c40a884713a2 0x1b4423280c30bae) (w 0x12f43558015009e 0x238c0278ab10d76 0x224c29f889e8003 0xf1c02e87470e86)) (q (w 0xf8c3ba85e11146 0x1e0c3ae81c50a7a 0x3745528bf913c2 0x121406b80d101b6) (w 0x27444bd8a9d157a 0x2114427884d005a 0x1aac23286d1108e 0xac402984bd0d76))))) (q (q (q (q (w 0x162c2bb856d0002 0x142429280150b02 0x11e41dd86cf092a 0x1063088902801f) (w 0xa24027c2dd11ed 0x240402e80410a86 0x202448383c70eea 0x37c29e83e30eba)) (q (w 0x1e0c06880db01ba 0x25ec54e8abd090a 0x213c426802d13a2 0x11943688847108a) (w 0x14c25e86bb0d56 0x72c09285810002 0x3c461857711fe 0x119452580150b16))) (q (q (w 0x3e25e86bb0d56 0xeba016c2c90001 0x211c4e884850192 0x23fc0e586ab0da2) (w 0x119400788c3051a 0x15dc00084bd0d76 0x14c46c80150b16 0x345c153810a801f)) (q (w 0x1d3c14f8aa08083 0x4fc0c68a8c80bb 0x95464740a382c6 0xbcc378866b0c0a) (w 0x1a4415b870f0bd2 0x2c01580c1054e 0x7a405180ed01c2 0x41402e89030d4e)))) (q (q (q (w 0xb2447b8041093a 0x72c2b6805306ea 0x15dc47f858b1186 0x25ec4bf88510f5e) (w 0x213455e88451472 0x161c36d8cf30f5a 0x22b468a87950b02 0x1b4442389d10b4a)) (q (w 0x12f435d86ab002a 0x11f429284650002 0x3b44cf400f801e 0x23e41d78c350176) (w 0x162c46181cb001e 0x1694456857711fe 0x54368884713a2 0x425e86bb0d56))) (q (q (w 0x80c1d7400f88ca 0xacc17980c90d22 0x3c3f680ab05fa 0x21144bf8cf31472) (w 0x119436d86d1108e 0x425e86bb0d56 0x230c0e585870b02 0x542bb88ff0b16)) (q (w 0x13e0e5804e801f 0x23fc0078907005a 0x542c588c30aee 0x14c46c8001051a) (w 0x3743af8d2a801f 0x176242847f01a2 0x2244047801311fd 0xcd467481091a5a)))))) (q (q (q (q (q (w 0x1ed40a783a10592 0x1e8c3d680410f8e 0x4142968d2b0a66 0x9742d286db19e6) (w 0x266c5a0840b00ba 0x27444bd8497006a 0x119435584bd0d76 0x34406e8a748027)) (q (w 0x1fb424182fd0d0e 0x2d0401a825d0026 0x25fc4bd899b092e 0x289c423884513a2) (w 0x119436d84fd0da2 0x5425e86bb0d56 0x22d2009c00f0002 0x934043404182f2))) (q (q (w 0x34a45ee817f07fa 0xb24035806f11ee 0x22b40eb8525027e 0x274424280c901b6) (w 0x1b445138847020a 0x12f435d86ab08ca 0x4c483800f0002 0x23dc0ea8c6880bb)) (q (w 0x205424283e10192 0x213c08289d112f6 0x289c4568847108a 0x17447f85350da2) (w 0x119424a8479024a 0x12f435d86ab0d9e 0x4146800f0002 0x23e031800a80bb)))) (q (q (q (w 0x434087804b1a51 0x1d1c461849702e6 0x27444bd899b03c6 0x211c42288f7009e) (w 0x11943688a27005a 0x5425e86bb0d56 0x4c4838525001e 0x2f8c650800a8097)) (q (w 0x22b469480b303aa 0x149c29a84971a2e 0x23dc47f850512f6 0xb40258845020a) (w 0x11e41dd86d1144e 0x1aac3678465092a 0x149400784bd0d76 0x49c009890700ba))) (q (q (w 0x1f62009c001051a 0x304692868d030a 0x11fc1b985210fc2 0xd4623899b01a2) (w 0x120c35d897b092e 0xb623284bd0d56 0x32406d804118d1 0x289c055877d020a)) (q (w 0x4367849508f2 0x1040eb8b4e8083 0xd406f802d11f2 0x27444bd88ad092e) (w 0x211408280c901b6 0x1b4451380ab108e 0x224400780150d56 0x12f40008013059e))))) (q (q (q (q (w 0x8da000c4650d76 0x2362007c66f0652 0xf02000c0530002 0xa2c585401387c6) (w 0xb610e8148802b 0x2b62020cabf0cdd 0x8ec113404b8346 0x214a02ec25d00a7)) (q (w 0x1c9a051c22f1536 0x2ae39c829f0ec6 0x348a056c0611309 0x2be2059cc3713ea) (w 0x448240b78642 0x29dc34c8c028187 0xd9a06bc2c50582 0x187c06140df83b2))) (q (q (w 0x3bc18582c48217 0x43e2808b70821b 0xc3418a80d70691 0x35e1608699058a) (w 0x3243ac831313e5 0xb1415589ee8223 0xa5c056414f857e 0x5ce0d2849a815b)) (q (w 0x2f0a0bcc62b16fd 0x68646081858686 0x23920b9c57902e5 0x1caa0e2c8ab0636) (w 0x145c2b141e98cb6 0x251439a895683d7 0x83e0f98cd08407 0xc5411c81391055)))) (q (q (q (w 0x15b42bc81a0842b 0xdac31f89ac8343 0x9cc395421d8e0a 0x15e45da42278332) (w 0x9363058900846f 0x2822139c4b911fd 0x212213fc53d0a5a 0x2bcc3e2428985de)) (q (w 0x19943b642a9886e 0x14cc23286db12c2 0x27444cd880f0b8a 0x14cc23284830fd6) (w 0xace34484148563 0x15dc0ce83970f8a 0x15dc15842b78c8a 0x6dc21e85ce8563))) (q (q (w 0x120c4e985c485bb 0xbde360890085e7 0xdba17ccb0b1055 0xbe2181c1d51616) (w 0xa2c1b642f983aa 0xbe60ea82f90682 0xd5a197c54907b9 0xb6c18c8309135a)) (q (w 0xa2c12142db8392 0x4da184ca530636 0x4de03789a101da 0xe5c53482b3092d) (w 0x1732159c6bf0c8a 0xdaa19ac669157e 0xa0e0e18aa10506 0x90a1a9cc2b1211)))))))) (q (q (q (q (q (q (q (w 0x182c4a1424384c6 0xe8630588b686af 0xebe43b885918dd 0x2c621d9c50311f1) (w 0x1afc23285a3056e 0x346c46c43bd849a 0xef630f83bd0787 0x27521f0cca70e49)) (q (w 0x25428343e38d9e 0x22941f183bb147a 0x187c24a8479111a 0x7545d143e3877a) (w 0x10565f0831b0807 0x2e34281892b1162 0x1b0c30e892a887f 0x2b1c557443f887e))) (q (q (w 0x1964391445380b2 0xc6c45b84a112e2 0xe8223ec6e50632 0x11f44f1863f0806) (w 0x25c428b883c8743 0x26d45f084030ac6 0x2aba201c10f08c2 0x19cc522447d80b2)) (q (w 0x158c1ed85170e42 0x1b944f18461136a 0x13fe23c84bd8c16 0x15b41b6819b0b8d) (w 0x10dc391883d04ce 0x182c4a684a112e2 0x2a5429a89d1101e 0xc64372861706ae)))) (q (q (q (w 0x11941d0815f09fe 0x114c4384357821e 0xdb43e281df0ffa 0x20f445c82670ada) (w 0x12844b886170e46 0xe5c372810f116a 0x23fa1d0c31b0632 0x125c3fc89d1152a)) (q (w 0x11944b8883d0ada 0x11941d083190d82 0x11e42018397021e 0x20f45ba87ea8743) (w 0x23744548971152a 0x100c18c831b0742 0x24241ab86c1072e 0x168c2328479021e))) (q (q (w 0xef41f18acf0c3e 0x1c8c211883c86af 0xd5c47b43a18dca 0xafc34f8bb286af) (w 0x176428343bd858a 0x184c08389f3171a 0x23ba1f1c88f062a 0x114e47688eb056e)) (q (w 0x1afc30b860b077a 0x23d227fc10f08ca 0x23b227fc4ff077a 0x185c30588ef056e) (w 0xc5447a88eb0d7e 0x119408784ff0a13 0x144e4f988e289ff 0xc5447144ff89fe))))) (q (q (q (q (w 0x11e41f184ff0a43 0x114a1f1c3bb092a 0xaac59044538d7e 0x13fe38e822f0dd2) (w 0x182c27f845311e9 0xdac1b782630c2e 0x43c09c850908ca 0x23fa087c465171a)) (q (w 0x24244808903056e 0x2d944718b230a02 0x1b1435a869308ca 0xf8c4488521021e) (w 0x12f2087c3570b46 0x10fc4fb815f062a 0x2e34280870d0d9e 0x1b0c20142638d86))) (q (q (w 0x66c4eb42b788f2 0x23b41b684370f8a 0x19d432c826711de 0x25c40d085350e46) (w 0xc5447588ab0942 0x98c15b83190636 0x1b0c4488b8d0a02 0x119423c810f0dca)) (q (w 0x145c522410f86ae 0xef4077856307b6 0x182c37284610e0e 0x2bc408788f68343) (w 0x1b8c3de884a821f 0x2e644fc85c50402 0x266c40786010ee2 0x120c3f589d11472)))) (q (q (q (w 0x19142bb86bf08ca 0x98e16588d88403 0xade36b861d0a0d 0x43c092849508f2) (w 0xada1abc5bb0e82 0x125423c8cc90e82 0xade08781250c3e 0x98e30f8263021d)) (q (w 0x87433d819b1679 0x15dc35f88c30402 0x8065b289030c8a 0x1494100810902e5) (w 0x4444808315142a 0x43c092846511c6 0x1b1434986bf0e82 0x187c46c8263056e))) (q (q (w 0x44630f83c28213 0x2b3c1ab41098212 0x33244a541738212 0x42430f82b70d86) (w 0x2524274410982e6 0x5ce41e834714ee 0x424087861f1589 0x43e3608c748213)) (q (w 0x4fa084c1090185 0x2c4d0820180ca 0x98e3c488de843b 0xa6a15bc2cd11b1) (w 0x18f44f143578e36 0xf0e16788e2877b 0x27b2149c2930b31 0xd142c443e3829a)))))) (q (q (q (q (q (w 0x100e322824c868b 0x2cf221fcaef0211 0x10fc47144538cf6 0x118636086d2887f) (w 0x29ea16fc2df0649 0x327c3e7883f06a2 0x147c0ae4351886e 0xff61fe8cb0897b)) (q (w 0x27e2187c15f061d 0x139466544e98d7e 0x142635b8b4089ff 0xbf2297c6a91521) (w 0x130c22842fd8d62 0x14fe35486d088a3 0x338a2a1c6bd130d 0xc2c05145838d7a))) (q (q (w 0x161e2bf8aa28147 0x34ca2c4c6af1469 0x13c46c45998e76 0x169600488f2809f) (w 0x92a20ac7330829 0x70c073424b837e 0xaa625f82a881cf 0x4da2e3c7110e1d)) (q (w 0x1afc5d841378382 0x17661908a0e8baf 0x3f4162855f0be9 0x17bc24545db8642) (w 0x154c38184f30d2e 0x13ce39f88270d26 0x1692056c1c10159 0x3840c645a587b6)))) (q (q (q (w 0x8563998214831b 0xd262b681730691 0x4222f1c465166d 0x30aa0d8c8d90362) (w 0x6c648481b10766 0xaa21d9c2d10211 0x185c0d0830d0692 0x1cd447f8b051632)) (q (w 0x11e448083b31122 0x1b0c084834d08ca 0x2364484872d0dca 0x68621f860b0362) (w 0xd420d8c57711fd 0x240c14288ff0806 0x42466486170362 0x187c0d085a311b2))) (q (q (w 0x42466482728213 0x652084c9050c3e 0x12ec49041a182a2 0xd1c0f441b18972) (w 0x36c45641e98b66 0xc36563874884e7 0x4220a7ca77029d 0x1042e641098002)) (q (w 0x1b943df89908083 0x1e407d817e8693 0x66420c80ae86a3 0x90c1b743b38132) (w 0x156c1ee424386d6 0xb24486443f8a96 0x11ac37085148a97 0x3a456f45158b02))))) (q (q (q (q (w 0x96e12d825e81d3 0x90a12fc38707b9 0xe1e18d874703ba 0x16da2f4c6e716e5) (w 0xc922f7c3d707b2 0x269c24b432585c2 0x162c46245f58e26 0x17ee2b68c071236)) (q (w 0x662300c60f11b1 0x9a425045d18ba2 0xe8230ac36d06de 0x16d40cc43a1994e) (w 0xece04b83b30322 0x24822dac63d07b9 0x3dc6904625898a 0xd045eb464d9136))) (q (q (w 0x83e18a820e8683 0x154c27a898d180d 0xc92328cc2f0c7a 0x11c42cb8bd11446) (w 0xc9627a855313d2 0xb7a1a0c65b0681 0x106c375898917a2 0x13d463685dd03ae)) (q (w 0x271c1e142df8b42 0xf0e2a986511122 0x28540f9869f0579 0xd042504597862a) (w 0x12822d0c55313d2 0x130431246518522 0x194e0d788ac8c4b 0x196e21985390b9d)))) (q (q (q (w 0x1b3c339c3150f1d 0x1e3c46c467591b2 0x1a3466b88908d1b 0xb5c33a8b650d3e) (w 0x2762346c6cf11b2 0x130435d85c9194a 0x2364346876e8d23 0x2574488468d8d9e)) (q (w 0x71640381c48d27 0x2364367867311ed 0x1a9e34689028ce7 0x2b04116843d10b1) (w 0xda40ef8277054a 0xb5c4488ca706d6 0x278c31f86290982 0x1a9c37287070a4a))) (q (q (w 0x1dbc346867311b2 0xdaa353c8d90d9e 0x1a9c0cd8673194e 0x1a645e989a08d8b) (w 0x3dc46a81730d92 0x2b340d18891118a 0x66c36288e5115e 0x18f42af82b70d4e)) (q (w 0x1b944f187070c7e 0x5ce48486730d1a 0x2364339c6cf0f1d 0x1b160d18d288d4f) (w 0x6760ce868b0565 0xace46c86750ced 0x18a421e82871651 0xaac2928705075e))))))) (q (q (q (q (q (q (w 0x3dc66b81070d3e 0x224448185770ce6 0x5cc34688d905ae 0x280c30941078566) (w 0xb5c448819b0f1e 0x42408382b711b2 0x1dbc46d41078d9e 0x41e4ae86cf020e)) (q (w 0xb5c475864d1221 0x41c46e82b705a6 0x5ce64e8544820f 0x1712159c05f027d) (w 0x32d2169c4350a72 0x198c51643af8702 0x25742dd81070dde 0x242439988f68a8b))) (q (q (w 0x266c2fa464d8aee 0x19ec33f880d12f6 0x130435d8b870b9a 0x319446145f5886e) (w 0x17d40d981a310b2 0x8bc480800b041a 0xab40ce81f903fa 0xb144f986a30556)) (q (w 0xc5466b88ad1212 0x151426087331206 0x16ec083895d0c9a 0x2962083c5db01ee) (w 0x41c35288f913ca 0x3dc3b7831519ae 0x236436781090d4e 0x41e46c82d71122)))) (q (q (q (w 0x83645f81a311ad 0x242443b81df0849 0x17d625083668a8b 0x2bc1b787c106d9) (w 0x193614e806f03be 0xd3436282db1185 0x19cc60a8c5c8ce7 0x17d2339c19b05b6)) (q (w 0xece14e806f0766 0x19ca09bc13717d1 0x1d1414f8a530e8a 0x23bc3a282da8beb) (w 0x11b2339cc0f1182 0x3608289a1001a 0x26b44b982310bad 0x1f7400683b30652))) (q (q (w 0x21dc4618545081a 0x25ec24a86ef060e 0x4dc43a400d9336 0x4de2af85db1182) (w 0x20344bd84610b21 0x2e1c21b867f0b9a 0x130435d861b1206 0xf6c5754231820e)) (q (w 0xb94005815d007e 0x1d1409f8367017e 0x5ec1a8806f053a 0x22ac43a855f0612) (w 0x27c40e28bd511ca 0x16ec0c081a30352 0x19cc48a41c58336 0x67430788ec85cb))))) (q (q (q (q (w 0xb94472827b11ea 0x4241dd81c50c36 0x6ac2fa88f684f7 0xb9648181070462) (w 0x157c0788a3f1035 0x1b441728437115a 0x6ac0d181c50d5a 0x41c26086bb0212)) (q (w 0x240a0e2c2310776 0x14ac00642e58bea 0x66c2dd81b305a6 0x202006c4370b8a) (w 0x230c07381630452 0x22b4078831b02f6 0x10dc2e28525001a 0x213c40a88f705ca))) (q (q (w 0x1aec35686d1108a 0x8c40cd81070982 0x303c47b400d838a 0x41c260800d04f6) (w 0x4dc456400d8462 0x6d40dd82c913e2 0x42411881c5001a 0x49c083400d820e)) (q (w 0x1ccc16d400d801a 0x39e2bc88c28103 0x20447b4137801a 0x20608381370592) (w 0xe34133820b0015 0xd1c34c8a790e56 0x309c0a782c101ae 0x1b944718a0303e6)))) (q (q (q (w 0x41c08481370102 0x15dc484800d0ada 0xb3c006c891001a 0xe5c093408191c6) (w 0x41c4e385250d22 0xb5447b40d78102 0x35e00680d7026f 0x49a0a7c7c3020d)) (q (w 0x53c083890919b2 0x83c41e40d781ae 0x242447b8733066e 0x15dc2bc82d50ada) (w 0x34083808101ae 0x240430781068103 0x2b460040818102 0xd44074829d0016))) (q (q (w 0x34a446188770abe 0x66c08388f7115a 0x6dc0d281af0372 0x23fc006c00d0102) (w 0xdc42318c2c8103 0x10ac2b683c108c2 0x78c27a85e70bc2 0xf72056c3970aa6)) (q (w 0x18f406bc2df064a 0x154c61789e90692 0x41e09d892a81d3 0x224a093ccc90101) (w 0x281c45240e981d2 0x5ee2c587fa829f 0x3a607485a10785 0x154c4f4873101ad)))))) (q (q (q (q (q (w 0x35e617863f0c7a 0x25ec47b87470159 0x21144278a9d11f2 0x18845b586bb0da2) (w 0x2043568891024e 0x1e8c317813a815b 0x8143cc87970502 0x103458486050066)) (q (w 0x13a451c86bb072e 0xcb4195899b0c8a 0x2b616480ac8067 0x34c209dc399021d) (w 0x42468280e9029e 0x2cc48a400d801a 0x1ffc08740e991de 0x239c059890a8373))) (q (q (w 0x67402785fa8167 0x1c3407480b3098a 0x154c0568213001a 0x188404084f50c36) (w 0x315c47a400d824e 0x2f42027c4f5029e 0x239c4fe81f318aa 0x1b442ea80328167)) (q (w 0x1aec51c810f0cfa 0x177a019c645098a 0x20d460b8a8f069e 0x162c2b686450066) (w 0x4ea019c4c5033a 0x43e3228a391336 0x19ec33e81b90fa1 0xcc08788450da2)))) (q (q (q (w 0x2cc26289030c8a 0x341a680d7009e 0x1aec08484f50c42 0x186c2a980ad0426) (w 0x165a006c1270102 0x223c0b680338e8e 0x2b40408553001a 0xcc471400d824e)) (q (w 0xb3c040855311ee 0x3416a8127001a 0xe342fb400d9202 0x183c093403383fa) (w 0x12fc493400d801a 0x1b467d404f928e 0x11bc26f84aa8103 0x2ce2778c2a815b))) (q (q (w 0x18c206bc2ff152d 0xc1414d410f87d2 0x4ee1348b38824f 0x5520a7c73110cd) (w 0x62c05f82e102d2 0x11720e2c7070373 0x13c41ec83db1316 0xf2425642058a92)) (q (w 0x1b9c51d81c5041f 0x8c62a485dd0bc2 0x81649a84710409 0x8c413dcb7308b9) (w 0xf6c1028109127e 0x73c2ee86e707b2 0x9ea102c5490bc2 0x1b9c2a483d907b6))))) (q (q (q (q (w 0x73c2ee82050c3a 0x2432102c5490bc2 0x424006889705aa 0x243c16a88988463) (w 0x814118820f0503 0x7440c585dd0396 0xf6c13d85490bc2 0x17742f081cf07b2)) (q (w 0xa020c5c6e70a92 0x814118818b1476 0x15242f081d10396 0x73e3108cc88317) (w 0xed20b4c1690e0d 0x6e40aa84ad0012 0x9ea0aac70705c2 0x1b9c1ec83db03c2))) (q (q (w 0x73c2a485e10bba 0x17840b48a3a8373 0x22520b4c5490dce 0x17a20f0c4d509a2) (w 0x42414042058a92 0x1b340e28c24841f 0x83c51d815582aa 0x81422e81e503b6)) (q (w 0xf641ed81cf0372 0x15242f085dd0dce 0xf6c0aa41b98316 0x62c2a485e10dce) (w 0x42447e81691476 0x55430e890482ab 0xb3c44b41558372 0x148c17080bc82d3)))) (q (q (q (w 0x152437384710252 0x1784373870711f6 0x2f60aa818b0a92 0x2502094c6b71851) (w 0xccc1c941558d6e 0x139c2cd8b6e8317 0x7163658c628373 0x112a0e7c41707b9)) (q (w 0x313404541db8b36 0x193430a881d089e 0x294c0a483190942 0xa74037836f06da) (w 0x3322102c1e30e8e 0xcbc657420f8c36 0x13ac102820f08ba 0x2df2107c7471992))) (q (q (w 0x32fc23b89a90c1e 0xfb41f88103022a 0x6f41078557195e 0x1d1c1458a5309d6) (w 0x2862081c1e31992 0x13ac08181431756 0x3134638410383c6 0x1d1c145813b0206)) (q (w 0x40e66484eb03c6 0x263a05ec5950179 0x78c3a384eb0942 0x1d1c05e810307ba) (w 0x18a4382410389d6 0x21dc48184d1100a 0x23ec3568c7f11f2 0x1aac402420f920a))))))))) (q (q (q (q (q (q (q (q (w 0x3a443a88e909a2 0xd3410788f111ce 0x154c10281bd16c2 0x9dc20d81c518da) (w 0x18a42248cc906de 0x166c0f185e50e0a 0x3a63a384eb0206 0xb9c0748c7f1209)) (q (w 0x12841b7836b13ea 0x106c0e28cc916c2 0x166c0f187470bca 0x882074c4eb0206) (w 0x31c4011828b0276 0x45400580e900d6 0x179420b84ad0236 0x78c66481030b36))) (q (q (w 0xf72011c74709d6 0x6e427580bd1662 0x8e3a381e30046 0x2f637c867b0df5) (w 0x3a62bd864b0e31 0xa92081c3191359 0x2ba209dc22b045a 0x1a9425541b981fa)) (q (w 0x42447d42058d32 0x20b4319420f91fa 0x15dc0ce422d8f52 0x9ee36e81788463) (w 0xa0629d89ab173d 0x8c213dc6df04f5 0x2c2c1b54231897e 0x160423042d383ba)))) (q (q (q (w 0x16b419c42db88d6 0x10dc25f8ae685bf 0x13ac2f242e1872e 0x4e1f3801285cb) (w 0x712183c9bd0b1d 0x34468041c58b3a 0xc26234848281a3 0x120a18cc4170769)) (q (w 0x15f42e2432594aa 0xcb64d985088657 0xb9639d859d05c9 0xcbe1b9862b12dd) (w 0x2d4219cc1210969 0x172459e88110cf6 0x155424943498d6e 0xc640e8883a869f))) (q (q (w 0xc6625784ab0242 0x6e2192c6ab0649 0x1b2c18c41b98aaa 0x1bda18cc73b0b3a) (w 0x14f419743518a5a 0x33406a8764865f 0x356271848e819b 0xe661b58b6906dd)) (q (w 0x20ba1d9c5330b89 0x85c1b543c38e6e 0xf262818a3c842f 0x17121e6c1ff0799) (w 0xd3a1ecc4370ade 0x78c3b9434f89ea 0x1a04345849c87cf 0x11fc5428cc487db))))) (q (q (q (q (w 0x123a1f8c4650976 0x19b4162440d81ea 0x112e299895a8893 0x1bf415f444f8212) (w 0x14dc2e7445d8d3e 0x15e4170446b8866 0x2a8400a828285c3 0x35623780d4802b)) (q (w 0xa0e35a8b1b1959 0x17942a38551039d 0x108c25641cf8bc2 0x15341ee4423883e) (w 0x14640ae446d8aba 0x11ce2398b3482bb 0x1276180862d0179 0x13a6354853b18f1))) (q (q (w 0x13a20c6c1bf0319 0xe0c20644e98366 0xd3e078834e8707 0x3322206c4f3120d) (w 0x2b6a278c14700c6 0x2eac0a4848d0036 0xd3e0eb8555069e 0x159a291c1150961)) (q (w 0x217a295c3d707b6 0x2ec62d45458aee 0x14ec4f8848c8177 0x1c8a2a6c4790a4a) (w 0x1abc2f1455392fa 0x26042e245558a66 0xc0a2aec6af0a66 0x2c2a181c1d51016)))) (q (q (q (w 0x19c22bec8370522 0x12841ab427d84fa 0x135c27443578522 0x2d3460c83b489d3) (w 0x11bc27284aa8b1f 0x165e39c83028b2b 0x106c20b898912f1 0x138c23784aa882f)) (q (w 0x297419245a18d8e 0x175621e8a5a864b 0xe821abc74506ad 0x68c1a443a18d96) (w 0x4644d743498afe 0x1ccc36583e08baf 0xe8639983a087c3 0x17762bf81a50b99))) (q (q (w 0x30ca0a7c59d029d 0x102c1e045df87ae 0x17862bd842d0e26 0xf041e380310745) (w 0x15ec21685c48063 0x1bcc02e85088747 0x211416c897f1336 0x1b4427e87ed108e)) (q (w 0x207a02ec6b70db6 0x1b2c1bf43c78bc2 0x17861d88bda86ff 0x282207ac0f50ba5) (w 0xa8c05845d38ae6 0x15fc63e45e383be 0x54c2d445e78d6e 0x16a6397863882a7)))))) (q (q (q (q (q (w 0x35a2f4c42d1691 0x35e36d853b0d62 0xe3a2fac1c918d1 0x2252010c02107ee) (w 0xe3e47388b101de 0x2dea1fbc4d3112d 0xf2e20e84b10796 0x704421833b1a1d)) (q (w 0x5560ba81548677 0x126424b868f1435 0x2a4a24cca3912f6 0xe2c2fb44d388ea) (w 0x842fb45fb83fa 0x21fc0d388cc8043 0x119c29687da834f 0x20627c80808c1f))) (q (q (w 0x76a029c2d900a5 0x45c15941db83ca 0x17342948c948567 0x317a30acc910b92) (w 0x25fc009852f07ca 0x1b444278a9d108e 0x2d02317c6a90d6e 0x552319cbb704ba)) (q (w 0x1cec1a041558d9e 0x13e312804e8683 0x54a312c74116c1 0x7240b14153855e) (w 0xabe0f182e482c7 0x148a172c6b119cd 0x16b420b452388ee 0x18e63578cce882f)))) (q (q (q (w 0x5521c3c559070d 0x12e42aa41558506 0xc6618c83b68507 0x33b20f9c1f311c5) (w 0x448743b78866 0x31c22aac917121a 0x101c419455981e6 0x1714589825d0cca)) (q (w 0x5f2326c4fd0a12 0xcfc4d68b0b00f6 0x1b2c2ce8bec82fb 0x10a4138865e8cdb) (w 0x197e08f83ad0332 0x1026204840b0a11 0x101620384050a11 0x10f40d485791705))) (q (q (w 0x1812203c6bb0982 0x68212cc25904ba 0x105c2f2440b837e 0x17965d5800a8a13) (w 0x3dc07a801918a9 0xace0e382b281eb 0x120c23384690181 0x11dc31b44678902)) (q (w 0x110231bc4eb022a 0x172220c52d0a7a 0x14542e487ed02c2 0x213c40a8a330a52) (w 0x18ca02ec5770982 0x6a42e741618aee 0xe242494515887a 0xf5c1ed85608713))))) (q (q (q (q (w 0x198454d872a8a5b 0xf5431886388a7b 0x14c37b4561905a 0x18c636d86a90a5e) (w 0x18ce21b853b178d 0x2de2330c643193d 0x1812339c6ab0d72 0x1bca12ac25504ae)) (q (w 0x95e29b85c507ca 0x189a1f2c7a90ac1 0x33a20fac5f703ea 0xbc450445618ada) (w 0x9f6316827c8ceb 0xbe2116c2350459 0x8cc33542358e72 0xf6c52342338dea))) (q (q (w 0x33e0678a7485f3 0x2aea210c42119c1 0x10642d2466b964a 0x2bc05483f308b2) (w 0xafa054c09100be 0x22a2d2c2ad01c6 0xa3c40e80af07e6 0x1d041b5408b8452)) (q (w 0x49c1b64229862a 0x238a093c74b06d6 0x2aec47143f39656 0x19f661b88e28cf7) (w 0x2d9a346c6450081 0xcfe19f89ad1576 0x8ba347c535126d 0xe4c55342e385c6)))) (q (q (q (w 0x25a438a840f1412 0x1aec26286d08727 0x1a9e08d85e08d23 0xbfc54a868b14fd) (w 0x173c40789d10d5e 0x15f455046b18a66 0x1b1630b89248afb 0x88c364c0651725)) (q (w 0x1b1431189028da7 0xc541ab836e8d8b 0xbe62d382f88dc3 0x842373c5330905) (w 0x15dc141426984d2 0x1ba62ce83e08507 0x1bd636585a71849 0x7c42fa81630445))) (q (q (w 0x13b412045f5858a 0x1be656e8b008483 0x24ea37dc4cd174d 0xc9237ec6bb0d72) (w 0x60c307470385fe 0x1a1c2e482570c9a 0x266c36d857f09fa 0x8ec4278815108a)) (q (w 0x1b44423897f0a5e 0x14cc26686b70d56 0x12e29d804a8307 0x2822307c63b11c5) (w 0x1bea31dc3310666 0x95c326470f8d56 0x25fc4cd88150a5e 0x211c422884f00ba))))))) (q (q (q (q (q (q (w 0x1fb4368830105ea 0x1b6c35486b70982 0x7dc630405d8a76 0x13f414487ec83ef) (w 0x14cc29d88b284af 0x193600b800a8513 0xf720d0c5ab0341 0x47c2f0438b8716)) (q (w 0x61446145e18016 0x15b42bb85791212 0xc5456c8906830b 0x1abc158431585de) (w 0x1c463408a7e8563 0x1b9a0aec15d02ed 0x241c35784650972 0x3ac16147138212))) (q (q (w 0x944714717855a 0x238c07e8b1e804b 0xf7423683888e33 0x1cb611181428713) (w 0x2a397c11b0015 0x1be4471473f9752 0x2c01b81908df3 0x26e42eb8b8917b2)) (q (w 0x17923a1c1c90232 0x3bc1898b8916b2 0x238a3a3c1d5149e 0x2a0439642bf857e) (w 0x1792396c1c7172a 0x13bc5c480ef1502 0x65a2f2c1d311c6 0x28a0cbc097068e)))) (q (q (q (w 0xd1e0cb817700f6 0x22022d0c56d0b41 0x274423347499912 0x70c3a5857c8ebb) (w 0x12e4299847e8afb 0x2c54483447f88ca 0xc4c47147638212 0x1dce5448ce88627)) (q (w 0x1cdc24381c9042d 0x118c17942178686 0x1c45c8800a8eeb 0x2e542eb811900ce) (w 0x30c4471477b8c16 0x1dfe3458b3c8efb 0x16b44bc841f14e1 0xe3458047818d96))) (q (q (w 0x10c42ba85c48f07 0x1e1608c8bde8863 0x1fb2247c69d091d 0x60e26685330306) (w 0x19461b6865106d5 0x238a0dcc1b911c5 0x3bc47140fd81fa 0xf6c2d3858e81df)) (q (w 0xab615688e28b1f 0x123424985f318a9 0x2b840c7817c8927 0x105a0bec9ad0532) (w 0x238a0c7c2af0e76 0x7b44714299863a 0xaf615e88e283db 0x238a160c2c111c5))))) (q (q (q (q (w 0xc14471431d92ca 0xc4618888e2860b 0x238a07bc0f711c5 0xb1447142c38586) (w 0x3e607c88e2858b 0x238a071c0e311c5 0x3cc47140eb81d6 0x3fe07f88e281e7)) (q (w 0x238a0f8c1f111c5 0xaac47142b98572 0x7e60fc88e28557 0x238a0fec1fd11c5) (w 0xc8447142bb8576 0x105e4db88e28643 0x238a2f9ca4f11c5 0x2c8c471430b8616))) (q (q (w 0x115622a88e28f1f 0x238a3c8cb5911c5 0x12cc4714795944a 0x1c7638e88e28967) (w 0x238a122c24511c5 0x2bf4471479b963a 0x1eae58688e28f3b 0x238a3d6c7f711c5)) (q (w 0x215447146958d2a 0x184e30988e28f5f 0x238a394c72911c5 0x2ad447147b58fbe) (w 0x1eee4e388e28f6f 0x238a3dec81711c5 0x2eec47143fb87f6 0x1f0e5e488e28f7f)))) (q (q (q (w 0x238a3e2cbd511c5 0x2f6447147cf95ba 0x1f4e5e288e28fa3 0x238a3eccc1311c5) (w 0x266447147db981a 0x1f8661088e28fbf 0x238a3f4c9a311c5 0x303c47147f7942e)) (q (w 0x1ffe5c488e28ffb 0x238a402ca8111c5 0x284c471480798e6 0x205e65c88e29017) (w 0x238a40dccd111c5 0x2ac47145998b32 0x127e24f88e28157 0x238a051c0a311c5))) (q (q (w 0x1ecc4714207840e 0x6f60de88e28f67 0x238a11cc23911c5 0x854471431f863e) (w 0x43608688e2842b 0x238a05bc0b711c5 0x28a447145db8bb6 0x17662ec88e2903f)) (q (w 0x238a413ccd711c5 0x112447140338066 0x20ae62988e28893 0x238a22ec45d11c5) (w 0x2844471447388e6 0x17ee2fd88e2905b 0x238a419c96711c5 0x156447148359566)))))) (q (q (q (q (q (w 0x20ee58788e28ab3 0x238a41ecc5511c5 0x17d447140f581ea 0x90612088e28beb) (w 0x238a370c6e111c5 0x19ac4714127824e 0xcfe19f88e28cd7 0x238a114c22911c5)) (q (w 0x7dc47147178e2e 0x16962d288e283ef 0x238a18ac31511c5 0x1d0c471483f9666) (w 0x1d1e3a388e28e87 0x238a420cb3f11c5 0xd1c471472d8e5a 0x212654388e2868f))) (q (q (w 0x24c2249c49311c5 0x163a425c9350c16 0x1504381485389d6 0x16342c2863a8e07) (w 0x18ee33e89f48b0b 0x10241e2485586ce 0x3b45174405880a 0x217e2a0832490b3)) (q (w 0x562196c6b70659 0x13d41a745198a32 0xd1c0cb830a869f 0xd1e5218bb8832f) (w 0x151c1ee80bb04d5 0x193205dc9cf0aa2 0xe0452c83d3089a 0x110c1d2859b08de)))) (q (q (q (w 0x15442a384e707ba 0xafa05dc0bb139e 0x1f7c0a1426b8a42 0xe961fd86c90da6) (w 0x139e49a89b1107d 0x1caa1d2c1c90749 0x2222a3c72106ba 0x77c18883fd0bf6)) (q (w 0xb14014869503aa 0x7f41fd806d070a 0xe160ef83f28113 0xb021fec109120d) (w 0x1a641604551840a 0x17ee25d819c8b37 0x193635782ff165d 0x62a284c59d0a11))) (q (q (w 0x68c628418b8d6e 0xc5c0ae817e8da7 0xfbc1f3415d8456 0x2d72115c59d055e) (w 0xabe17484b50232 0x21a18bc7450ca1 0x77c1b34867803e 0x40c41b428f851e)) (q (w 0x1b5a081c7450ca2 0x7cc05b46518b36 0x1f563ea89b8906f 0x21d619080ef057d) (w 0x154a446c1f90589 0x205a447c83b0b36 0x1c043204817871a 0x17dc12780288e03))))) (q (q (q (q (w 0x1e2446c402983f6 0x93e310861d03f7 0x7f401987010585 0x2c1d78029049e) (w 0x1a941eb83a70fca 0x13e430c83d30d42 0xa61c08c1112ea 0xee402380f70289)) (q (w 0xf4c306846f0052 0x30444ba84f90702 0x22b417f89068053 0x18740fd80288067) (w 0x187413140298c42 0x7ee1f78566808f 0x19ba131c27905f5 0xbee3228577164e))) (q (q (w 0x220c45d81b3050e 0x237c4a38953129e 0x1ccc3b743a791fa 0x157c1d3895914e2) (w 0x25621d3c8df0a4a 0x1d5c0dd872105f6 0xe9c0fd849f122e 0x251c47e85250856)) (q (w 0x254c4418287129e 0x2aac48d42fb91be 0x15ac427881519ba 0x127c34984c10da2) (w 0x3448381fb0d52 0x1bf447e85250856 0x7ec24f8756874f 0xe9c39088fd001a)))) (q (q (q (w 0x111c20c860d05f6 0x18741ee84450836 0x188412787bf07de 0x11c423780290886) (w 0xa634b869d0d4a 0x13e43ca8621056d 0x1e52127c3810052 0xa427c824f008e)) (q (w 0x1bca014c6210702 0x3ac16040478d52 0x1fa4075800a849f 0x191461f42b798b6) (w 0x199459642fb8aee 0x125a1c0c0bd0dee 0xe744bd8a39160e 0x1721cec5750c8e))) (q (q (w 0x15fc4ce43a78aee 0x676263819c875f 0x19a21d9c4370765 0x10bc33443b9886e) (w 0x17c08d813e8833 0x1acc06884668837 0x119c20083dc81a3 0x110e29285570a92)) (q (w 0xfda222c6e50dd1 0x24721fbc6cf09a2 0x9aa0f0c3f703c2 0x7c416243f7855a) (w 0x7440de8cc8888f 0x7463218428837b 0x3322138c2710695 0x29440a144298c3e)))))))) (q (q (q (q (q (q (q (w 0x17b426944718f36 0x125e2b283f90ac6 0x14cc2bc84b905e5 0x5c58042f388ca) (w 0xd4636e8350898f 0x134e30a85e90ba5 0x15261f0841503d5 0x22f22abcb1711f5)) (q (w 0x23ea2afc2890d1e 0x10f469a45d395aa 0x183600088fc8bdb 0x78c638461591f6) (w 0xf6c2b1466589d6 0x1dfc59b456387ae 0xc1428c87da8cdf 0x1fdc3e7800b0626))) (q (q (w 0x3dc27287850966 0x144c29085668a33 0xf42268bb90a2e 0x2eac0a28cdf03c6) (w 0xfd427280f70236 0x2d82347c7f70966 0x7f416246938e6e 0xa6c1b6469781e6)) (q (w 0x23fc3328cc88d43 0x2a332c8fd01e6 0x1b7627581e30ffe 0xb12374c7450c25) (w 0x1b7447f47018626 0x279a332c8fd0cca 0xfe629087bb07f2 0x13c236ec83b0e45)))) (q (q (q (w 0x46c47f81e309d6 0x22fa278c8fd0cca 0x1996495888709d2 0x2092391c6a5057d) (w 0x17141c8811508ee 0x2a7421b8aaf0016 0x7e44b8477f902a 0x38c15682c08f13)) (q (w 0x1c0607787008f7f 0x24243f682ef057d 0x155c1c280e3055a 0x1bbc28c80770016) (w 0x1c423e7c8f909ae 0x22b421c84e90366 0xbbc25988770512 0x1e4400d80670e02))) (q (q (w 0x1c4626b86a90032 0x213c37b86811851 0x2424365877f10c2 0x240c41a82ef0fda) (w 0x1f3c2ab88fb01c6 0x135c38885190016 0x13435486ef11f2 0x1dfe071800a8e23)) (q (w 0x171428986a51049 0x22b440a80ef093e 0x1ae433984e9109e 0x29240cc47cf8872) (w 0x230c09480ef067e 0x6cc0d48a33115a 0x327c5ce88390336 0x181c4818643050e))))) (q (q (q (q (w 0x10e436685eb0c12 0x13a418988ac8bd7 0x17ac48086b90f9e 0x23e42ab88fb10ee) (w 0xec01b803d12be 0x1c4408d868f00be 0x242201dc6ef11b2 0x22b40c186fb15c6)) (q (w 0x66c0ea88c30d72 0xea43ff87851202 0x23ec3bf811508ee 0x146427686a90016) (w 0x23f401d806500da 0x1a1437d403b89e2 0xeac256856d166e 0x38c501800b099a))) (q (q (w 0x13b40a280c901e6 0x1b618881f680cb 0x46c00580f30111 0x14ec0d18065022a) (w 0x17cc35488ad1186 0x13c447e84ed0bae 0x1ae448040658076 0xac21684668113)) (q (w 0x7de00589311246 0x28cc24186850da1 0xea6407881113a2 0xeae233802b0015) (w 0x4a445681a31491 0x10b41d589d1108e 0xea42e485c511f2 0x1aa447e856d1406)))) (q (q (q (w 0x257c07180f30192 0x3bc07b828900ca 0x9e412d45eb89e2 0x1044207810f044a) (w 0x20a43dc87a70346 0x1d94023856b0b8a 0xe8c216875b0006 0xdd4342868b08d2)) (q (w 0x2af4240848308ce 0x213451989d112fe 0xc0417a86a9108e 0x9dc3304003864a) (w 0x21244b883670e56 0xfcc34e86a51206 0x1fc409c84b5157a 0x31fc3738b3b0762))) (q (q (w 0x1b4435a86850112 0xac08d88ad0006 0x3cc35488fd069a 0xa24064832505de) (w 0x23e427880ef01ee 0x3bc14483a90fbe 0x1aa406480f712be 0xd6c0cc400389e2)) (q (w 0x23ea087c0910152 0x236407b85eb0006 0x1a3c47d400380ca 0x1c9418a8908844b) (w 0x166c41d88c309ae 0x9c012835511f2 0x12cc11286f90a32 0x153428b819b09ca)))))) (q (q (q (q (q (w 0x17cc2eb8149155a 0x23ec3fb84e508de 0x9e35486ef0b76 0x1d22112c1fd0e01) (w 0xc44446425b9592 0x66c2e4856d06fe 0xc56427881507e6 0xc9647c84371205)) (q (w 0x2c0d182251159 0x46408a811b1186 0xc942e7819b027e 0x14cc4278815062a) (w 0x81c41d8c86844b 0x2404036897103fa 0x45408d84a70016 0x81e365813f0292))) (q (q (w 0x5941438059014d 0x1de448188ad10ee 0x173c53f88190752 0x81c0cd81d503be) (w 0x14cc26686a9064a 0x1ae4480860911f2 0x1aa411286d10d02 0x29e46c8027099a)) (q (w 0x230a0b2c1c91999 0x24aa103c9090306 0x81a112c8c70306 0xc01380a702ca) (w 0x13c447e803b00ca 0x5fc31e80868007 0x15b42e285250e12 0x4fc40a803d096a)))) (q (q (q (w 0x2c368811b109e 0x1a940fe81f904b6 0x31fc30986e908ba 0x176443a80b7103e) (w 0x133429080ef03aa 0x174c2e240278d56 0x4fc01e84b50ada 0x2c427811b102a)) (q (w 0x1a9415681fd0da2 0x9ac162851318fe 0x1aac26684790a42 0x221a01dc25b004e) (w 0x15ac23381b30746 0x274440a88ad0a6a 0x23e43688847109e 0x96c35584cd18fe))) (q (q (w 0x3cc071800b0056 0xc48380270192 0x22b2032c4f111fa 0xec63f819b1982) (w 0x1aac266825b00ca 0x13c40018907004e 0x9c42b4403b91fa 0x1c2c1b481c907de)) (q (w 0x18d4370871b140a 0x9c01d874506ae 0x148427885bb11fa 0x9e23c8003120e) (w 0x7da01dc7450dc1 0x240c3388437020e 0x1c1431484970d9a 0x38c15582e7057a))))) (q (q (q (q (w 0x9dc42180c901e6 0x1eac1b786130a4a 0x11e429085bb0486 0x213455e884713a2) (w 0x13340ef803b0da2 0x22c2032c6ab18fe 0x2342043c8c70da6 0x21c21b88b90da6)) (q (w 0x21c5728918810f 0x29e2bf88c2810f 0x21c2b585c5041a 0x1b444278815069a) (w 0x31fc26681df0076 0x241c01380650d56 0x21e47e84f10006 0xfda083c1df021d))) (q (q (w 0xfbc0f5410f81c6 0x4640488107003a 0x11e42dd8525010e 0x1a5c005841b00be) (w 0x77c01d810f0a42 0xc483802700ca 0xaf200ec8fd09e2 0xaac17582e917ca)) (q (w 0x210c0c884a3094a 0x2a4048810706b6 0x2c08d805f028e 0xec08785210d2e) (w 0x174c043409183be 0x16ec032801d0122 0xc48384f108f2 0x22a00ec02711fa)))) (q (q (q (w 0x17c054834b0126 0x8ba02fc1df000a 0x1b400f8367103a 0xaac00588430f22) (w 0x3bc43a80b70836 0x23f401381df003a 0xc483810f0a42 0x139434786f8803b)) (q (w 0x148447d801f81ee 0x9e47e8003120e 0x235c45f85350a29 0x161c4384065910e) (w 0x21e0ef81d50eee 0x15ac369843d10e5 0x205403280870a6a 0x186448186d1109e))) (q (q (w 0x7540e481df18fe 0x1aac26682410336 0x23f42788027003a 0x1b941fc8548803b) (w 0x148400f801d0f76 0x16ec47e8003120e 0x7ac612400389e2 0x1054098856307ba)) (q (w 0x109410a87bb07f2 0x7636587fd0472 0xbb409f80bf0e5d 0x27d410d82ab0dda) (w 0x111c0f6897106ce 0x3bc18981d50e02 0xd8463d872a803f 0x25c441d84a70cf6))))))) (q (q (q (q (w 0x7c40358c71088e 0x45408d800b00da 0x2d52013c7b30d96 0x1962b685b118ba) (w 0x18c03587b50015 0x2122013c027027e 0x88402484b50d4a 0x25c438f835b03da)) (q (w 0xd8410540498d96 0x12442a867b0576 0x38c005811b00c6 0x9e3d9802701e6) (w 0x1b44342848311f5 0x203c40889d11466 0x1264af825b0b9e 0xbbc53f86810ad5))) (q (q (w 0x3243e2819b0d52 0x1aa44af825b0092 0x9c0ef86210336 0x74483801f0512) (w 0x9ba00ec5bb0ffa 0xd5413482c50272 0x20542e4856d0156 0xfcc368819b109e)) (q (w 0x88430882890112 0x1aa414f81f30e02 0x18844af831f120e 0xc3fe88fd003a) (w 0x1bb432a401f89e2 0x10740ac83b5067a 0x8d409e85230dea 0x45423b87db07e6)))) (q (q (w 0x1b2c00f80630016 0x188439c829f090e 0x23f400184f1003a 0xbbc1448064803f) (w 0x111c1c2823506fe 0x257c00f80f300da 0x7418f89070c42 0x13c400187fd11fa)) (w 0x3b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,7121199901310045569076),(6,139102516093015),(7,911182206521532697968395288639),(9,12101482995502490918982),(10,1153027618821628061),(14,9408708756440714231860),(16,8707881132868349755533),(17,1139534415212847257),(18,77681453790995006733983796),(20,14295834777),(22,7969754638899999875220),(24,6653437517734217381477503140962372),(25,138548934582325),(29,1139543209829204020),(32,279807697917627081478013059104),(35,14020088513051010891868),(36,39881140239602991849536861962596778004),(37,314474553190431069633096441885),(39,1117015866312695895),(41,32945590051500394952376348),(46,2576175541247168623989055906283549),(47,2832521348508074081700924070665762927549751431),(54,869289846107054132),(62,72845344589573134576918664),(64,959377231817392261),(68,15436030071),(71,761192459464155268),(74,1843241),(79,9371648620262064889941),(80,549707643026093256057979797638),(81,9408623198495705374772),(82,1315111018065862660),(83,86869942214751),(86,9076811516241478590662),(89,1148557009912258713),(91,1139500876215558196),(93,123709488275657),(94,1711436585126035516),(96,27203967239142594794635270),(97,16643711061),(98,116010960257179),(101,2515249074903823188992562502352900),(102,1824004580007124998),(103,210467337800197687965095346180),(104,8052958439684968077836288243703814),(106,1121514519011033236),(107,314474552489441284032781615133),(111,7121298999746992775313),(113,84122639949876),(115,86867928932439),(116,14093884491595690663998),(117,117107988783156),(119,86321931657268),(121,84122639835188),(122,7969952790684990742580),(123,117108257234996),(124,86321663090740),(126,117108525670452),(127,117107988668468),(128,954848893111279751),(129,1139543209829204127),(131,2865972466306316246756272001514939850180141191),(132,16979255381),(133,11342110805),(134,783716505653289012),(135,1139516818865676340),(136,2039904),(147,9187564022333177069620),(148,1693423287000539209),(153,1842018978516606982),(154,10201538601),(155,12885893145),(157,1080966726785761424),(160,67103352950413652806238343),(167,77078356133924276428005582),(169,968376734893375635),(170,76774759484807189300715639),(171,8043649699386536173714),(174,477897147109524877472645136524),(176,115457101809206639528173615),(177,7121204408210355814535),(178,7932969233844632977544),(179,314474552157359355011298205716),(180,954846692007116853),(181,435803256654214220941869826184),(182,105563317805080),(185,37480131907821365579317276),(186,139654620700759),(188,37783101318059662709833774),(189,314473344264638476052802560022),(190,544756488549490769625015885969),(193,4686036011202611159071),(194,9224493539271373480023),(197,115457101795697490986917919),(198,8191345248066774179987),(199,77077323008161510090875033),(203,5172564142671518223299024740556852),(206,38387564200847579160322073),(208,77077101530108795473338518),(211,8264852992934283845665),(216,1008916273667170389),(220,1013428127953821748),(222,1139534413736173620),(226,1148557009174143191),(231,77379554490087315307290784),(232,8191291231262276173935),(237,77379554463065167384551569),(240,954873082366861401),(243,2576145825245727450618361171550216),(244,9408965512752537133215),(246,95119098552372),(248,92919806599220),(249,11342749748),(250,614090803742624649063888879749),(252,11611185204),(253,9298167940976811319452),(254,11074052148),(256,7416311777694326096007),(257,9187559496739021783136),(258,999917878962077875),(262,9371657643955940237345),(263,16980295892),(267,77078282387485323890516121),(270,60754426109895166410244228),(273,716156463525970052),(274,628933992077688054880093773896),(275,42374213577184149730500987348122329238),(276,9335174003719872446516),(277,77077323008161509956657305),(278,4575283464424686755886),(280,4685981958111478079561),(281,7708226811039982191973114649083949),(283,2393564521407059343750802237300767),(288,968384431541919796),(290,97868145918004),(292,138548934615101),(293,549711874229559411913618800788),(294,2039910),(295,959364588171845684),(298,13208400238161615527983),(299,3914940856760319666274953388064856),(300,13208400238161615642671),(301,1080973871396167761),(303,119861063303365),(304,124257968619629),(305,13577312601638340780073),(308,126456656355462),(311,999917878961823879),(313,85767611654165),(317,4612240023311276949550),(318,13577366650331427348521),(319,37782363340203724858834988),(320,63140865388220205712173265938026971165),(321,38388006895679902000087060),(324,954848891298914397),(326,10201538613),(327,7121298999746925633681),(329,72845455265533977341075592),(332,103915459944500),(333,132504104681649),(340,279805582297442758076450619465),(341,12550823988),(342,12013690932),(343,4990032378499494653592716675604633),(344,314474553079750605192651513876),(345,716156463324733575),(347,968391031362994228),(348,103915862663220),(350,103366039732276),(351,103366039601204),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(355,8053596213),(361,9445746381771072979101),(365,103367843513966311968006217),(366,106389641527147773028409361),(367,140202699579596),(368,279805582297411222430007156758),(369,138001394286764),(370,1711436585125765173),(376,14020088509750529499195),(377,309520072249174103172694925332),(379,15436013655),(380,77380661402831324217827543),(381,21104030026474001167370967570203729952),(382,14020088513049064284205),(385,9445881489758954430617),(386,106115557187636),(387,29017724957496355706208286),(388,102762974726248130400124947),(389,103915527053364),(390,128452537694571912252170257),(391,725165861937610782),(392,106115557072948),(393,106115556941876),(395,1139543209829449888),(396,347126234128313063458570337420229009883270),(398,95118292983860),(400,139100905775156),(401,2576168112700238546999185020272672),(402,131954817900625),(405,106389051208817216626221087),(406,38388007003782237653811288),(407,7708157486397560836224291328073801),(410,279807698323468965197577322528),(411,106115690905630),(412,4990022472863264961729953019347078),(413,58337201659966613343051918),(415,869299742114480180),(416,1148541613930717359),(418,140200551743647),(419,4990007617582904262690735348285575),(420,314473344043250528320309420061),(423,1013427024684064916),(424,14020088509750462554172),(425,139104932790398),(444,3320792278522472734724),(447,9408924967162288283820),(448,517288683208231228818390198306766846476348),(449,7969952822025367265413),(450,9408924951215208538164),(451,139103321989277),(452,65894427121817113412665477),(453,119860593467525),(455,7379368705414207340568),(457,519972560685230351204896658078686977146924),(460,9445602263833949544608),(462,1022574139930830823379528507471),(464,1148557007630491841),(465,106390158035981836896297033),(466,7969898769481171410996),(467,314474553374898509820704751645),(469,56495151379512290357000186244283047956),(471,14093884494344469569567),(473,871547570758171732195859406921),(475,106389051190801168647921696),(476,13577312605488510935113),(478,1153061709319610556),(479,88521223381022),(481,1148554808607285441),(483,285876298435555997373605206780943406797732734541283332),(484,1148554807667597465),(485,74357424381469331744276617),(486,886415545467305669203392651337),(490,224306412503116),(492,871543943390394558302225358921),(496,9408979025751449460929),(497,57429843203459589640183950),(498,7707625168250515353193384054734892),(499,77077323035185857238147225),(502,12618126937555850543126),(504,287233222348656069942597722180),(505,1148550409083945012),(508,1148557006959288372),(509,7969898751338826735668),(510,8322211925),(513,136897721409647),(514,7748692595648716315175026227224584),(515,36574286196927723196375057),(516,14093884498194371043399),(517,67103463518287554891948182),(518,136904298897532),(521,12885893173),(523,8117540287063797211188),(524,13577312605488510787657),(526,9076770979996205965462),(528,126457260597391),(529,1076479072627450006),(531,279803768724218863351327096840),(532,2040033),(536,106389641527147773028917327),(543,139103053717710),(544,309518863286488021993932832784),(545,56497321827628463581024879284966293510),(546,1148557008301646017),(547,846769648611401780),(548,7969952822024494809140),(549,9372080965826292457557),(550,999917878961578119),(551,9371513496330056687701),(552,12986944727638752878617),(553,2576158208878172437911143644332064),(554,9445818439363969941556),(555,138004548583588),(559,1080987069898621072),(560,103366958029716727928602697),(563,6896306495139223013308140112478214),(565,106390084249003342296588320),(566,121510330744989),(568,4381525414768520432895861323104286),(569,972894630654926900),(574,812122821504678280811744927761),(575,102763306875732796166021188),(576,12544200349672429617172),(579,9445881489758954447001),(583,1130522268021588116),(585,990910679572709428),(588,8377363110718351819989349611126824),(589,2393564522011669832017055712542742),(590,14020088508101261893661),(591,869292595154722868),(592,139101174472878),(598,999917878962077846),(601,968391031027605556),(606,1004404982089474194),(611,7969961830873553772677),(617,479138343779727127840355885847298164654111),(627,626461740067974323616426295348),(628,37783396506501086663909393),(632,869278847165186100),(633,139104932864213),(638,4686036011202409857086),(639,968391028141875336),(644,77380661308242536896782496),(648,102762974739760578751537172),(649,135802303709236),(652,64987621986540568125145140),(656,139101174472756),(661,1135030266232430748),(662,1135030266232471759),(663,14020097521899533074524),(670,5172623587974540044265836049186988),(671,1693422187489181784),(673,14093884498193834369086),(674,2576175539736011340464121482543136),(675,77078245480485829779923105),(677,954868682239672373),(679,1139531116677685405),(680,67103352950434544265363508),(681,42540468498610616544782824195403022480),(682,1117010369560707136),(683,138552692973661),(684,7969754636150750879796),(686,309521885637935051963451965500),(687,1135023664799686749),(688,14094316844858378952807),(690,1135030266232471708),(693,299617157098822182934153920544),(702,1121528811319713949),(705,14093884496543895789647),(706,4685900878472496381983),(708,126035128930331057606770765),(711,77078097834465200302645448),(712,1384550),(713,38084668604606074516504606),(714,9076798001594171441305),(715,9408924951216752140441),(716,77077322904563871630131252),(717,135800693096500),(720,1121514519011049567),(721,2039880),(722,103364361871412),(724,1148557009375371469),(730,139104127500494),(739,8377635460247557398709697350615090),(744,636369190276781484079974629518),(745,116558702321757),(746,106389641527148872808505361),(747,7969961819875954598024),(749,139102516387892),(750,106390158035979637335777305),(751,1144037465621373086),(752,69823436044574056642658436),(753,72845455346594921403482248),(754,9187446908949172985908),(755,314473344264683517546634403869),(756,106389051190797869844267039),(758,106389641527147773028442129),(759,1008928926440464542),(762,337597330710413533495830922504601859162164),(765,38387564200847579160420425),(768,1892392),(774,14362288213),(775,77380587633869974691758132),(778,14363033721),(786,1139547609352380569),(791,38388007003766842276257862),(792,63140905975324750946952262498361131036),(793,871547570758171728896317431833),(795,1148541614467260563),(796,1711436585126027349),(797,106114751733812),(806,14020088513048594522141),(808,9445854480804768546868),(809,85768416796697),(813,106389051190796770332639261),(815,345766766297050945559740203866483701432455),(818,5152227262496658634578608287301729),(819,63474551769297054193658676232479154225),(821,5213094309532466403477882791854132),(822,9408852906269715611783),(823,172883050861806457100675712488001159561236),(825,1693419987257696329),(826,63140865388213858150558444841800679468),(827,12885893161),(829,106115557081140),(830,106115422822452),(833,4464557972784060899348),(835,14093884494344268259387),(838,2576145825246059586597177870647328),(839,7933059324528877953076),(840,1693419988130127945),(841,1148554808607121561),(842,124805576818740),(843,103364361756724),(848,9445818439365111005344),(851,8523368657784918974599),(856,309514329519480530407497400349),(866,16711024712),(868,7969898751339229552775),(873,106390158035981836895903773),(878,633902378211985178799264399412),(885,1153061706366836926),(890,1148538315999994006),(892,65289927318511755197464628),(894,126458199482487),(896,869284898573328436),(897,37783396371386499430850580),(903,36574359911844774595002397),(905,1531277205459083284),(907,959370085729984564),(908,959372834509135924),(910,1153060604707446836),(913,116011094409268),(915,1153061708313116862),(916,7896012694752540540980),(918,7969709596305851031604),(922,140204444491929),(927,65289927079801733359214724),(929,4422100148679919539985870950178868),(931,7969961819875820380212),(940,85772108210197),(942,8458052034620401635952078461501446),(943,218254266122244),(944,314471832406338143370275766292),(945,102762974703728482190598164),(946,222652312633348),(947,224851335888900),(948,3547423),(949,126035128795223068785541180),(950,309521886043754414385807376404),(951,16644571177),(952,14093884496544566927454),(953,2576175538829538359203331123642448),(954,4279875657779536195596811435114516),(955,869283249036443676),(957,75263602232830542080057489),(958,1153058408099946548),(960,77380661434343326463181007),(961,972895731307413637),(962,7969961819875954598036),(963,102763306749625409193877524),(964,1148524020670701620),(965,99136086568917154765414417),(966,3350811),(967,9445872513348709875764),(970,7969952822025031721012),(972,2140029502325107515398),(973,7969795168547397214260),(974,97866468073524),(975,8855473099851636269140),(976,3547433),(977,216060075294796),(978,217707194990636),(980,224854020571180),(981,9445602264931716177972),(982,124807187562548),(983,968361341596360756),(984,13208400238163494363143),(985,9445881489758484693044),(987,972894630990471220),(990,1153027618150424628),(991,90170222338100),(992,1139516821416157327),(993,66498779337639290651852852),(994,103365435621428),(995,3252551),(996,106389936675054051691593757),(998,725163654659670032),(1000,8043649714779698905140),(1001,77378373745313420347080756),(1002,7969957298134318260357),(1003,99136086609449551411879961),(1004,9335178524913699397684),(1006,217709342736460),(1008,8117436673482284015668),(1009,959350843269857414),(1010,117108257235078),(1011,13577375657530682368048),(1012,968391031362986036),(1014,4686036011202275639356),(1015,106389641527147772021833753),(1017,1153027618150523025),(1018,9408979023553499766974),(1019,990910129816936500),(1021,36574286151890077655572502),(1022,959372834844647476),(1023,7969961801733610037300),(1024,12886147193),(1025,139642339319839),(1026,7969714099905276977204),(1027,117109330960436),(1028,103366958002694580072947734),(1029,117107988676660),(1034,3514721),(1035,990909030103818292),(1037,135802303840308),(1040,99136086609457797950636040),(1041,240188176162202194881257144328),(1043,959370086669557812),(1045,9187437930889862127668),(1046,117110606028852),(1047,140754200223957),(1048,2576175540340474259280834415018016),(1049,86321663098932),(1050,103364026220596),(1051,1139503624994627636),(1053,137999716352052),(1054,116009483796532),(1055,1139547609419489332),(1056,9445881489757880590388),(1057,106115355779217),(1060,106114818875444),(1061,116556286443604),(1065,631423777459965944126303174809),(1068,59243416400322270162124933),(1069,4575283472122610548780),(1071,37783396371386499900612628),(1073,106390158035981287140098077),(1074,106390158035981287140532256),(1075,918828893057712269),(1077,7969714099905612619911),(1079,1148557007630377119),(1095,348491517737662837941684741775590415269940),(1125,1144031963700273247),(1164,1157494381789184064),(1174,1121515609998917656),(1199,954873080286290009),(1201,84122438606985),(1205,1139528917520589001),(1206,6383316631413488566420),(1208,140200686117036),(1211,77380661420849018577494191),(1213,3383639),(1215,3416445),(1217,2535603292888878138225496202870816),(1221,1153060609002791125),(1224,1153061709319864540),(1225,106389641527145573804253216),(1226,9408839395470833500310),(1227,1148536116774953113),(1229,3383679),(1232,87421443301508),(1234,314474553190503138225136828496),(1237,14020088509750529450013),(1238,106115691282591),(1239,7969862721992052097160),(1244,972865490711134341),(1245,287233222348656069942127542292),(1247,869283249036984350),(1248,65287639638491247896166430),(1249,77076142159802075190575246),(1252,19608202266205466020106811986078670880),(1253,3137889),(1254,2576168111189302646921681460396064),(1256,3416405),(1261,12581075819022487420936),(1262,968384434159108228),(1263,9408965508355497582782),(1269,1974312),(1274,106115355779241),(1279,136904298913985),(1281,84122639433780),(1285,14020088509750529368109),(1286,9445705853218019000392),(1292,968358042658717828),(1295,108203214751035350655295561),(1301,3514709),(1302,141295566585920),(1305,3449209),(1308,3383655),(1310,140204444418241),(1312,990910129816895557),(1316,122609975935006),(1318,118207768879236),(1320,7822108621017824526366),(1321,9445872482559699689625),(1322,4612231004565740871740),(1323,14020097521897922011165),(1327,116561655111769),(1328,7748752016770491319457928652120096),(1329,86321931657350),(1330,7969714102104837128325),(1331,38388006954235494054682697),(1332,2576168111189302633407583976308806),(1333,240188780772721987431166410760),(1334,240188176162202194881391362056),(1335,240188780625112002195978715144),(1336,9445881522749001547998),(1342,14130768977492932526140),(1343,2535603292888472287334577115463712),(1345,103367843486943064869191750),(1349,3514711),(1355,2535603292888472296343975930331168),(1356,314466089824209518745889587232),(1357,140204578291884),(1358,3514697),(1359,3547417),(1360,1153027619291390109),(1361,106389641527148872540086289),(1363,4132561614353581309996),(1364,11073388584),(1368,10201538625),(1371,141303955857534),(1372,99136086609457797950652484),(1374,3481969),(1376,279807093454708266964170965024),(1377,12885237785),(1379,3481929),(1381,1139548159443697837),(1384,106390084249006641569308697),(1385,77078245480485829578571935),(1386,85768417288277),(1387,102763306875729497698246724),(1398,4868332964281059952614886513688712),(1405,79172421296209),(1407,1824027674583752780),(1408,972895731307806868),(1409,1783495277937418316),(1420,2039920),(1435,2352999702804366491168061698342932),(1442,871608923153180823623779778592),(1443,62870636590033325060661384),(1449,626473226044032464684051505287),(1450,309521583406480150505382707232),(1451,1076486768202145926),(1455,138552693170293),(1456,140754200223897),(1457,106389641527148872808988745),(1458,1153060609606951100),(1460,105015844151461),(1462,13909281932424078098464),(1472,309521583406480148304010412061),(1474,1589837196835061848),(1475,299617157098894243277373513760),(1477,7969714102104837202053),(1479,124255820685381),(1480,75264118746180302954217619),(1483,108203214796074095909396553),(1484,14093884491596093440062),(1486,279807697917618074278758318112),(1488,8855513613009849483408),(1489,9445881489759759859872),(1490,6235720156976914792583),(1493,972865490711117959),(1495,9408924951216752156825),(1499,14093884498192559169598),(1500,9076770979996407218326),(1503,1139547609352544449),(1504,7121298999747663880337),(1510,9445881516150320775343),(1511,77380661294709194334920854),(1519,7969862721992052097172),(1523,9335174032858474356889),(1525,972894631594926228),(1526,9076798002144061571207),(1527,8191327264457945718919),(1528,8191327264457945768071),(1529,1121518367436087431),(1530,74357461301979076927676551),(1531,9076770979996205637767),(1534,74357129229057803783684231),(1535,1139528917520195737),(1538,1130525566757953671),(1548,9076798003793396162695),(1549,314470019017617729175188652064),(1550,106389051208817217095589917),(1551,4990042282019735149658621567631494),(1556,1693419988264329289),(1564,314474552895283167754157989920),(1565,7464241208394663038736820637122636),(1568,2576175540340953888138649257287712),(1569,711647912471830561),(1570,1139543211641413789),(1571,1842018980395655174),(1575,106389051217824415410806801),(1582,711654512695975969),(1585,9408979023553500029150),(1586,7121289985950399848601),(1595,8301994206003069091976),(1599,17046642807),(1600,309521583406480148304480174109),(1601,16644751479),(1602,9297861653862831333392),(1605,911161349783907541930933338188),(1607,38386900045993434027507756),(1609,8265145769249180598430),(1611,1384568),(1612,2039848),(1613,532533),(1615,13577312605487772540976),(1619,140204712665279),(1622,139653412757623),(1627,990909029500002437),(1633,8301994206003068993669),(1634,99135717634043377827258436),(1635,990898029350322228),(1636,1843368),(1641,1035941177416278183),(1645,2576168111189302646918382388240409),(1647,7969952812676565639318),(1652,14093884498193834369118),(1653,1657386792661942317),(1656,113945870734200160901775437),(1659,99135164195684672269000721),(1662,74357129229057799958372487),(1663,7121298999746992791705),(1672,11275280409),(1677,786473),(1684,139100905013276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247200fc61b0005 0x1f4c3f04027844a 0x157c077831303aa 0x19629285bb0ea2) (w 0x111c005811b1749 0x22c2043c10f0a42 0x174a045c91d0a6a 0x1b3c3fe8065106e)) (q (w 0x1243558a0280cb 0x1f14048c7fd0192 0x1484032819b03be 0x317404840938c42) (w 0x19f402f409181de 0x1484048829d06ce 0x3cc00580ef0b76 0x84128405f821e))) (q (q (w 0x31940f6863f0f5a 0x1e7c64f40218a42 0x82048c9391266 0x24c043805f0c76) (w 0x8603287fd0c42 0x66c0ef80c90091 0x1263fe836f0f8a 0x9c46b820d09a5)) (q (w 0x18ac31687bd12be 0x2f44ab86650dbe 0x25fc40a87ed0dee 0x1d443688847109e) (w 0x257c35486cf0b76 0x124177867b04a6 0x1ff431d81f30e02 0x1b3c2dd875100ca)))) (q (q (q (w 0x31fc01089070d52 0xc00e801f0c42 0x325c001c4f111fa 0x7e08387bc803b) (w 0xdbc1b582ab16d1 0x754380849f0043 0x1263478518804f 0xaf202fc0031209)) (q (w 0x201439f40658d4a 0x21e27781df0ffe 0x23ec3578a5f166d 0x312049c55f18ba) (w 0x1d0c0c88c650276 0x15b44248093135a 0x1134352846308ea 0x51c06480370796))) (q (q (w 0x1ffc005811b1756 0x1243a389070482 0x2a615582ec806f 0x2a411781f904a1) (w 0x147c28e8275010a 0x10c2dc865d0bbe 0x12c420e84af0c52 0x1a2c23186f317ee)) (q (w 0x51435283ca810b 0x1b1c277860b057e 0x19fc4bf80848157 0x16ec2e58093101e) (w 0x8ba042c25b0abe 0x2a402182751092 0x12b432e81570d4a 0x30645f6826f180a))))) (q (q (q (q (w 0x1874042856d17de 0x1894483860b0d8e 0x66c02480870e8e 0xd741b284ef0392) (w 0x2c08d80ab0192 0x2d841b1874b0b4a 0x189436384ef006e 0x21c5b0874b0c16)) (q (w 0x177c1da8204806f 0xae42fb864107ae 0xd8c120879b0d46 0x1b401287850d2e) (w 0x1d2c01b800501e6 0x182c277862516c2 0x16ec47e801d00be 0x1a4c482401d89e2))) (q (q (w 0xe00188fd003a 0x6cc469801f1105 0xecc2e7856d0346 0x22ec4a984370b76) (w 0x7e0ef886a803b 0x2a012c6970015 0x1c8c25840378b4a 0x10e08d8145007a)) (q (w 0x1261db85930b91 0x1abc24e89ab019d 0x1b61fd800a80bf 0x21635784b90a89) (w 0x13f2043c1170401 0x17d2049c4c10aee 0x2a600184950ffa 0x2c00685051755)))) (q (q (q (w 0xdac155829b0ea2 0x7e419f82bf18ca 0xb1400184950392 0x1a5c2d281c9043a) (w 0x1a7c15f40ab920a 0x8bc4bb8368817f 0x33e0fc80c592e2 0xafc15589050e6e)) (q (w 0x41e16280bf0a26 0x2fc2898739019d 0x33e15f82ab058a 0x21ec46388151545) (w 0x1b445c3884f0052 0x1aa435d84c118ba 0x23fc087c00111f6 0x7e44b8822f051e))) (q (q (w 0xafc15580030b32 0x240c09dc2c5020e 0x7e44b8872b0ada 0x33c16280bf0a26) (w 0x25b44218866827b 0x17bc25e836702ee 0x5720abc3990e3e 0x55c3958971048e)) (q (w 0x144c001849503aa 0xaac1628599017e 0x1fd20abc2bf055a 0x1e241624159994e) (w 0x241c0ab813c82bb 0x9209ec51302b2 0xab40ad89c3022e 0x99405f851315a6)))))) (q (q (q (q (q (w 0x1664054823d054a 0xb145e080cf0d9e 0x33fc08382bf0556 0x1242012c15d027a) (w 0x2eac282846d04be 0x9434b800b010e 0x4f40e48ad30b66 0xc24a815d0e56)) (q (w 0x1b3c2cc80bf0a26 0x41c15f82ad0d4a 0x2f0411e8ba0804b 0x1664054834319fe) (w 0xafc15586cf058a 0x2a601280cf020e 0x4f636780290c4d 0x4f449785791191))) (q (q (w 0x1f1400089030276 0x1ccc1b3890703aa 0x8bc062865904ce 0xc2cc80bf0a26) (w 0x33c08382bf0556 0xb140fc80a9004a 0x23ea012c2c50f12 0x139a054c003001a)) (q (w 0xc425892f0462 0x33c5f38904819f 0x9448480a90a26 0x33e483800307fa) (w 0x33c4a98be71265 0xc48383fd0152 0x13ec22440a98a26 0x2412067c8270d4a)))) (q (q (q (w 0x41e0018231049a 0x4ee305861d1245 0x14ec48e84b905f5 0x231c45880cf0346) (w 0xc35f813b0c3a 0x242447f8107120a 0x33e05480251206 0x242447f8577021d)) (q (w 0xafc155839903be 0x33c36787511206 0xb1400180a90dde 0x1b545d540a9804a) (w 0x1d442d286970016 0x2a401381d5004a 0x4242ed88fa804f 0x9e00180a9004e))) (q (q (w 0x2414054c4950c29 0xafa083c003019f 0x12545d581430e52 0x42601381e30006) (w 0x42427a8501020d 0x17445d54027804e 0x2c11781170136 0xab434b81f9067e)) (q (w 0xb1415f82ab0732 0x1b204dc0270392 0x2a036c0870a06 0x21e5d581490032) (w 0xe6404d80ab0daa 0x72415f82ab055a 0x9e01282c5004e 0xca447f80931209))))) (q (q (q (q (w 0x2424155829b06ce 0x1254049c505104e 0x9c01d8907004a 0x2eac01b409b8006) (w 0x6616280190136 0x8615f874b0041 0x8400c80930291 0xc24a803b120e)) (q (w 0x660138025058a 0x2a5c4c1805d00a5 0x94c35486db0646 0xde29d88ac8043) (w 0x24140fc822f0042 0xd3448488ff1196 0x7240ea819b092a 0x13c01281750032))) (q (q (w 0x6616282ab0006 0x64483874516c9 0x185c15f8027017e 0x3643af4019804e) (w 0xb6402980350f4a 0x126c05a823b04ba 0x30e462080851532 0x14cc23288310506)) (q (w 0x9606180028043 0xa447d40358c46 0x660138019006a 0x1d3c1cc82ab057d) (w 0xb14013801903c6 0x201c07a808e8033 0x1d340678c7709ea 0x1942013ccc90006)))) (q (q (q (w 0xb60f18501005a 0x12540918807019d 0x87c1b689ad0006 0xc445d581490286) (w 0x3324013802d03c6 0x13d406740358032 0x9c0168003006a 0x96c2ae40279992)) (q (w 0x1c9c36c856d11fe 0xa4442182670aa6 0x6c418282ef06be 0xc444b8867b0d86) (w 0x24042bc89c8805b 0xc4c47f82891186 0x119423c8521120e 0xc30582f70362))) (q (q (w 0x121c1b688f90336 0x14844838003005a 0xc440128971004e 0xb6012861f0032) (w 0xb400183c90185 0xf3c20b88fa805b 0x324c2db845b0a36 0x1b7201ac5ef0dd6)) (q (w 0xd433c85f10b36 0x25c41c28657179a 0xc4400184950cf6 0x121c01680270032) (w 0xd600c83050536 0x14ec6428407114d 0xee35484c116aa 0x23fa029c029009d))))))) (q (q (q (q (q (q (w 0x1df4029403b8076 0x21cc29d85ec80a7 0x205447f85790eee 0xec02986d1109e) (w 0xc4c17786a91206 0x1df46418521120e 0xdb40cd81df11f6 0xd4243831112e2)) (q (w 0x12540138019005a 0x23ec3be89050006 0x67c43f4053805a 0x17662e88cd116a) (w 0x1df4482803b1205 0xbbc001805d11f6 0x9c29089070626 0x15b41828843006a))) (q (q (w 0x19ec02982670e4e 0x64188802d12e2 0x2f421882808077 0x205445680858a76) (w 0x1b44423884f12fe 0x1aa447f84c1011f 0xc4c17780031206 0x94c0138521120e)) (q (w 0x320c48280190cf6 0xd400184950efa 0xdf41e883fe8127 0x6443e8800900ee) (w 0x7f40418a51027e 0x203c4bf80bd0c52 0x11c449982890baa 0x24bc459856510fa)))) (q (q (q (w 0x16ac2d983dd0126 0xae42b6803b0302 0x99c132888f0e4e 0x14c1af89f51086) (w 0xb433d8971006a 0xc14188831305de 0x9c00c8521120e 0x1dc4354884a8013)) (q (w 0x20344bf899b0dee 0x1b6c2bb85d5101e 0x22cc49c887d0512 0x1aa4260856a805b) (w 0x320c21e81b3120a 0x241c29d8003092a 0x1df445688770a42 0xc4c1778003005a))) (q (q (w 0xd647f8521120e 0x157201dc02711fd 0x12e436d857715f6 0xc01a803b1212) (w 0x9c290890705de 0x2eda01ac0190012 0x232c48486db14fa 0x23fc35784950a66)) (q (w 0x13c3be891c80a7 0x12dc25f814900e2 0x1c63be88fa809f 0x2562041c4fd1209) (w 0x20c45f820d1902 0x241c18982ef00e2 0x77c3d583290a42 0xc24a87bd1196))))) (q (q (q (q (w 0xca402988ff009e 0xd40ef87bd0f56 0x148448382ef0006 0xd600480270032) (w 0x23ec3be80831211 0x23fc19488cb009e 0xc24a87bd0f56 0x9c00c8521120e)) (q (w 0x14a027c1df0012 0x240c151836d0652 0x64290890705de 0x77c01a8009004e) (w 0x13e3de8003009e 0x14e48189ad0d41 0x1c64d681271205 0x64182831100a5))) (q (q (w 0x1512029c1c9006a 0x1aa418982ef006e 0xc2608521120e 0x17400488ff1212) (w 0xc4c013804f00a6 0x23ea004c9050032 0x242424a88cb0042 0x185c0044021897e)) (q (w 0x23a004c0351206 0xbbc48184c10d52 0xec29089070626 0xc24a87371906) (w 0x2439c867b04a6 0x2439b89050032 0x10dc25f8a6a806b 0x1edc239837111f2)))) (q (q (q (w 0x124c005804d0a4a 0x13ec5d581490faa 0x125401d88cb06c6 0x9c33187510006) (w 0x6429080350012 0x266c3b88900809f 0x242436d86f710ae 0x13c14488fb0d5e)) (q (w 0xbbc33187510c16 0x9c29089070626 0xd446580190012 0x13e00184950076) (w 0x13c481874b1209 0x12c461404f8012 0x242426086a9115a 0xc01d8035009e))) (q (q (w 0x1484483831305de 0xbbc3f640358032 0x241c18980370982 0xde00180190a42) (w 0x2eac0a480f500ed 0xd8c27d83a50e5a 0xee00480350032 0x96c2ae802d1265)) (q (w 0x1cb40a1811300da 0x212c533891c805b 0x10dc47c404b8f3e 0x140c02580710aba) (w 0xd8c18882ef005a 0x182c00185770db6 0x148448380090e96 0xdc482803b0626)))))) (q (q (q (q (q (w 0xb600c870d006a 0x12fc25c83a51239 0xc01d802d096e 0xb601a8037120a) (w 0xd8c5ef85590445 0xd40b180190012 0xdc482802d0daa 0x2054042402d8012)) (q (w 0x1b44423884f12fe 0x240a01ac4c10d52 0x19ec12980350e72 0x241c00484951906) (w 0xc00c82ef0a42 0xc4c456802d1212 0xb455b89050032 0x2601388ff0012))) (q (q (w 0x2407b80a90005 0x9e2148019920a 0x22b450181a30505 0xb607780c911fe) (w 0x233446484b90561 0xde0e486c8806b 0x3dc064802d0069 0x20fc48380371212)) (q (w 0x9c00183c90a06 0x2407980e30016 0x2407b88fb004a 0xb65018008804b) (w 0x41dd86c51209 0x3dc47d80250006 0x1eac43b40258012 0x42c46c833708fa)))) (q (q (q (w 0x10dc3f882f3158e 0xe5c1fe86af0e26 0x1fc4186887e806b 0x42c3b1884111b2) (w 0xe5c01a88b51296 0xff435780ef0192 0xc012802d0362 0x17b201ac009004e)) (q (w 0x21044e8887b101e 0x24ac490808b0f0e 0x3bc0648035071e 0xff4092800901ee) (w 0x9401681b108ca 0xe4a01ac0270006 0x18ac1b5899b0652 0xc0417a87eb0b02))) (q (q (w 0x1d8c2fd876d05de 0x22d4490854102ce 0x32401a86db0562 0x1194360800901de) (w 0xb40d883fd0d5e 0xd60138003004a 0x28e44cd82590725 0x1fac2c0862b191e)) (q (w 0x17ec3b6830105ea 0x15040b38763072e 0x1b6c15888b51242 0xff435784650d82) (w 0x26ac3d440378362 0xf5446c827d04c6 0x42c55e886106e6 0x28ac1f8856f0aea))))) (q (q (q (q (w 0x1c4c21b82a90fe2 0x252c45f844f1256 0x1abc2328737006e 0xdc4a5403b87fa) (w 0x4e451e88f90042 0xec01a819b0392 0x3dc07780c9069a 0x9401386c10012)) (q (w 0x86001802d07fa 0x1abc01ac2890ec1 0x11544d6403787fa 0x23344df803b824e) (w 0x1fac4bd84610b16 0xdc45a89450ec6 0x2407b80ef0192 0x6c41fe86af08ca))) (q (q (w 0xe5c0138025005a 0x12e00180210d8a 0x252c1f981391479 0x8401380090406) (w 0x4e451e88ca809f 0x2400184950392 0x220412d8cf680a7 0x1ecc42083f311b2)) (q (w 0x14c3f88ac7072e 0x1c4c3f5897b08c2 0x8436280090192 0x9401681b108ca) (w 0x12c02780270006 0x235c01d895680bb 0x11842bc805300ba 0x13c38987eb12f6)))) (q (q (q (w 0x119400480c90096 0xc012802d0362 0xee01086c5004e 0x1cdc4a2803512ad) (w 0x1b141cb803b0e96 0x3dc07780c90042 0xff435780270012 0x2562010c003005a)) (q (w 0x449340358002 0xde01b83970077 0xb4012803b0005 0x7241f9403b8042) (w 0x4005801d11a6 0x26ec23081050af2 0x25ec4078037006a 0x1c4c14487eb13a2))) (q (q (w 0x3dc07780f30192 0x1abc232800901c6 0x9401681b107fa 0xec01080270006) (w 0x2400089468013 0xc013802d0042 0x2603188d88007 0xe001824d0031)) (q (w 0x230c19b82170e4d 0x15b439b870d030a 0x93423282a90af2 0x6658c85330b46) (w 0x6600c873511fd 0x2a2c4368ce91631 0x162c25d801d88c2 0x230c47c89011212)))))))) (q (q (q (q (q (q (q (w 0x64232860b1542 0x11942c5801c8043 0x7625d860b1202 0x240c012c05903cd) (w 0x1fcc2be88d910ee 0x12ec00e88c3002a 0x23e44808909072e 0x8413b80190c16)) (q (w 0x11fa00ac61d115a 0x311c4e887cb06ee 0x1dcc1cf8869086a 0x1acc1188a690ee2) (w 0x15dc36d853308ca 0x240425c82b101ba 0x6400189090c16 0x58434383e4803b))) (q (q (w 0x21b437b82fd0746 0x2a2c4bf8589101a 0x15dc54187f912f6 0x25341cb86bf0db6) (w 0x14cc00e86c512ae 0xc359860b0972 0x543a5801908ca 0x5600a874d11fe)) (q (w 0xbfc0b384bb0b45 0x5400180db08ca 0x1b5a00ac0191212 0x1b1c27789090e6e) (w 0x2a00cc01511fa 0x182c5c889b9003e 0x230a00ec1df09de 0x132c21b86b10346)))) (q (q (q (w 0x4545c840218232 0x1dd2013c4ef0c16 0x175c3c283cb0192 0x182c3b988cf0232) (w 0x1b1c27780030d66 0x132c00c801511fa 0x168c58c84370a66 0x26e42268076805b)) (q (w 0x9201ac1c90bae 0xd44678873050e 0x13bc30584ad0722 0x230a012c8d90776) (w 0x229a012c0250232 0x1dec0108a4d1716 0x187c01281df003a 0x13bc001802d0ada))) (q (q (w 0x2c641dd801511fa 0x762d184cb0032 0x742bf87731201 0x182c2658533086e) (w 0x6658c80190b46 0x23f400c89ff11fd 0x18944834015802a 0x541fe88fd0033)) (q (w 0x4641e585d6802b 0x7636384ef0c16 0x2402010c0291251 0x240c47f80258462) (w 0x182c30b88f91212 0x1b0c206801911fa 0x66014890717ce 0x6400ac01511f5))))) (q (q (q (q (w 0x3541c6800a8033 0x337c07880270236 0x25fc52b88ad0052 0x740538ce910d2) (w 0x13ec00c800308de 0x23e200cc111002a 0x23f4118801d8052 0x93400a81110032)) (q (w 0x3c41a740199632 0x13ec51e8908805b 0x241a00ac019002a 0x2e1c27489030b52) (w 0x21dc47c86b90d5a 0x241448088ff115a 0x10741ee856d13ba 0x1b2c37a89951772))) (q (q (w 0x2c08d80150006 0x28b44c589028033 0x23e427485e7120e 0x23fc46188ad10ee) (w 0xc1a681550d5a 0x51c0f1801f19be 0x10744ee85b9120a 0x242400a8bed1772)) (q (w 0x78c66f801f0032 0x2c08d81470336 0x313a01ac5d709fe 0xa447c84d7170a) (w 0x230c43b86ad0afe 0xd435a890511fe 0x66c0f180191212 0x46c66f8147003e)))) (q (q (q (w 0x13fc00a80030016 0x13fc00586a70bae 0x7e275818e8033 0x269201ac0d310bd) (w 0x229a01bc62b0a6e 0x69a01dc1b50356 0xb540b6404b9886 0x23f4006820e809f)) (q (w 0x22441658c9880a7 0x1762c88d1080b3 0x2a031c1250519 0x12b4161811f03fa) (w 0x4ac1e28391040a 0xe6c1e2406d8192 0x2e5c23480c1025a 0x1a0c24184810a22))) (q (q (w 0x211c4e886b90d56 0x213c54e88451472 0x1ebc189806d0ce6 0x22b42e2856d00c6) (w 0x6bc54e88151186 0x19cc2b5884f034a 0x1aac26584370d72 0x2ac447b800111fa)) (q (w 0x1b647d805d024a 0x1c64828cc7026d 0x49448286b7051a 0x14402a83c68107) (w 0x274424288210d16 0x2a74422899b108e 0x1aac26586d1109e 0x7f42f08626810b)))))) (q (q (q (q (q (w 0x1a741b8845703e6 0x191402e408f8e12 0x198c04786290772 0x241400088fd0776) (w 0x2d14065405d8a4a 0x21402880550256 0x230c3d7805d1042 0x18c19080710bba)) (q (w 0x213454e8815157a 0x155c04186d1109e 0x174c29985310a4e 0x494285806d0a4a) (w 0x132c21b83bb0b76 0x241400088fd0d56 0xc448405191f6 0x1762d78bf080ab))) (q (q (w 0xe22031c6cb05f1 0x1b2c2c7406d81f6 0x20e27c838280e3 0x2b5a033c06710b1) (w 0x13ac11540858d5e 0x24e3578350811f 0xeda04dc6e507c1 0x1b2c42940a98996)) (q (w 0x2d6354832c8157 0xeca060c6c10739 0x1abc19740c38996 0x33e29984408197) (w 0x65a069c3630cd5 0x1b0424c40d58382 0x37604e865e81b3 0x1a7c12282e3017d)))) (q (q (q (w 0x3d614a88d881e3 0x236207dc29711b1 0xa2c46c410783da 0x42e14e88d88213) (w 0x2362087c29f11b1 0xa8446c41118c42 0x1be03788d88227 0x2362039c07311b1)) (q (w 0x1a446c406b80d6 0x18603088d880d3 0x236208bc1f111b1 0x7bc46c41238412) (w 0x4ae11088d8824f 0x2b203bc21300ed 0x11bc365859d0632 0x4aa096c4df0176))) (q (q (w 0x7a40514127824e 0x3e607c831d1076 0x33606683090ec9 0x1a6c34e8421055d) (w 0x6841138199032a 0x6fc08c86cb0b62 0x4ee32384188273 0x6209ec06b1985)) (q (w 0x10c41a41558012 0x5661c684b282af 0xf4a0adcbf70421 0xe442d0415d83f6) (w 0x58e00489c082c3 0x59e25684210331 0x16002846f02a9 0xb120aac0f30f39))))) (q (q (q (q (w 0xb020b6c0f3022e 0xf45dc41759552 0x5fe00d84c682ef 0x5d20bbc03902ed) (w 0x4c0234175855a 0x43c52940138c56 0xb140838970808f 0x5dc095418186d2)) (q (w 0x1c1c30781230912 0x3fc34f82ab0016 0x1c5c40d82c5057a 0x26420bbc10f0a42) (w 0x26c21f85a70b6a 0x19b460f409b8742 0x1d20c2c6cb0b3a 0x23c1ee4017802e))) (q (q (w 0x794420418f80c6 0x63e00f818e8323 0x151a03ac075024d 0x202c0e7834101e2) (w 0x2b40c2866d083e 0x1674365846f09be 0x7c05583dc81e3 0x6d42b5401f811e)) (q (w 0x174c45686ab086e 0x297c47c88fb1206 0x2a047c8ff11ee 0x49e00480ab80d6) (w 0x2da0cac95f11fd 0x240435c808f1552 0x1b3c3ab81978826 0x240c02888908333)))) (q (q (q (w 0x14636788ff11f2 0x4645e741998332 0x2aa44618a49021a 0x15ac047819b0356) (w 0x24042ab84370d72 0x1c3447b88f91206 0x65c5af8199032a 0x14430a88ff0826)) (q (w 0x65e554812a811f 0x1a746028b570955 0x66636587250e4e 0xcaa047c9eb011d) (w 0x1bc4341419f885a 0x4ee35c8b970276 0x108c55481310aa1 0x53c0e28509083e))) (q (q (w 0x167427589070e62 0x447e804f0263 0x5220a7c413011e 0x3bc0eb81410156) (w 0x98405e40ab89d6 0x2aa44bf83710d2a 0x217c423876b0192 0x92445686730a82)) (q (w 0x2ac37784d11202 0x16740a784130c6e 0x447e804f011e 0x18a434a85f68003) (w 0x1dac05e80c906e2 0x22bc554854110be 0x224c31b81310156 0x211c4bf859d09a2))))))) (q (q (q (q (q (q (w 0x2ae09b89130ce6 0x2c3368aa900c9 0x224c31b84eb02da 0x155409b80ab05de) (w 0x104c04786cf0002 0x64f588fb11f2 0x754032c0f51745 0x23e39983030636)) (q (w 0x174c45681a30ad5 0x23fc48188c3086e 0x4483886f011e 0x23e404481950d56) (w 0x1a0c15a86f6811f 0xf1401786030d12 0x15cc3ee80d10736 0x10dc06180cb033e))) (q (q (w 0x274447f89030a66 0x211451c884712fe 0x1b444278815153a 0x1c0a017c6ab0d72) (w 0xbc00140ab81b6 0xcdc09c88c2805f 0x2402061c8ad0e1a 0x2ac06188f9005e)) (q (w 0x654000808f0006 0x424051402f80a2 0xd0c0e1836701ea 0xbe4f5802e811f) (w 0xa32051c445120d 0xdba061c73b031e 0x1cec0ee831300ca 0x1a0c3d8846680cb)))) (q (q (q (w 0x15040d6812f0276 0x22b43ac8057006a 0x1ae4355890310ee 0x211c4e88851153e) (w 0x213455e88451472 0x19448088910ce6 0x63c06181910146 0x1cec0c781e10e76)) (q (w 0x15e47c8001005e 0x4017801f0519 0x9a400b812a8147 0x6441b481810202) (w 0xc0328311020e 0x28c000810f0e76 0xbc2ce805706fe 0x2992000c8fb0002))) (q (q (w 0x4306401783aa 0x25c4169400191f6 0x1cec18180f50212 0x60888000805f) (w 0xe8403183bd07b9 0x42c06f40578e66 0x15e290805680c7 0x2032c313011d)) (q (w 0x3ec05840018c02 0x241a03dc1c100f6 0xb34000405380a6 0xc33b8000811f) (w 0x60008135011e 0x18e2047c0030edd 0x25fc4e88085171e 0x28e4198834810b))))) (q (q (q (q (w 0x54406a40c38626 0x1543b740d58b56 0x37e02a88f681b7 0x3dc37f80430df1) (w 0x104c021c4e50fee 0x436586cf0eae 0x1e04354890681f7 0xfd429283dd0ad6)) (q (w 0x6ac16484b30fee 0x23dc47c88c3086e 0x224237890311fe 0x42728071132e) (w 0x3ee000802901f6 0x13a080c11f17f9 0x2a027c8f701f6 0x522030c06100d2))) (q (q (w 0x1be4005816f02fe 0x2fb40ba83f50ace 0x12cc3fb80f700e2 0x1a623786cb09ca) (w 0x1c666980450969 0x23e412483810781 0x28e454e89031202 0x211c422884f12fe)) (q (w 0x1aa40dc80890da2 0xdc42468525120e 0x11bc336880b1602 0x2a07dc00109be) (w 0x224c083c63702b2 0xe44631841301f6 0x61433680ad083e 0x11bc365804f09be)))) (q (q (q (w 0x141da404f8002 0x414684e50b2a 0x151a056c04f0d96 0x49c1b88149091e) (w 0x107c3f281151572 0x165400284af0722 0x23fc47c889109ca 0x2b423786cb1206)) (q (w 0x213c54e804f0002 0x2b635680890da2 0x13c056801f1121 0x4244b8853c815b) (w 0xf40cb40f581ea 0x65a01ec3b519a6 0xf425a80710072 0x327c22f81d080e3))) (q (q (w 0xe40cb82770216 0xeb425a8045007e 0xfe000846f0d96 0x13e02780ad00a9) (w 0x13a056c73b01e1 0x4dc02740f1859e 0x3c402b890681f7 0x3ac0ba411f81f6)) (q (w 0xf40388338825f 0x423786cb01ea 0xc444b889de8263 0x12d4162883b083e) (w 0x2c09080ff022e 0x1b2c0978131007e 0x2b4027812508de 0x2af400080fb01e2)))))) (q (q (q (q (q (w 0x22408f853f109a 0x3ec07880ad11fe 0x6c0fa404f8002 0x9b4334812b0c52) (w 0x1a5433d872b0c86 0x3fc08b82c51076 0x1c425a811d0016 0x1b2c36780f5007a)) (q (w 0x6e1a1800108de 0xe444058a411571 0x20ec0f4867a807b 0x2c07f81170f86) (w 0x14ac01e84b5023a 0x1b2c21b801b007e 0x402b80ad08de 0x3ec078804f00ca))) (q (q (w 0x213455e884f153a 0xf6044811f0a7e 0xb143de806101a5 0x10ec07f811710fe) (w 0x1c400d800b0856 0x2b423786cb01ea 0x205c005401b8002 0x4bc00d81010a56)) (q (w 0x14fc4268abd007a 0x2240278065023e 0x15c056846f0d96 0x240c00080fb01e2) (w 0xa4448401b91f2 0x6c1678001007b 0x6c2708bed056e 0x6e000846f0d96)))) (q (q (q (w 0xfe00d84d711f1 0x56c54d835900e9 0x1c8428481db000e 0x7c09683410332) (w 0x107c16488f70e76 0x12dc2558bed076a 0x23fc365800108de 0x29c2003c01b007e)) (q (w 0x135c44a80690086 0xed420f88ff09b6 0x11bc25b84ab17da 0x200200fc6cb0002) (w 0x1c00f8107015a 0x11bc00d84b717da 0xf2003c6cb0002 0x1c05d88ff09b6))) (q (q (w 0x1e300801b0002 0x6e13b804d0255 0xb34003c9eb000d 0x15433b8006803f) (w 0x1e00382d7003e 0x241c00fc7330135 0xf600082c911ee 0xfe27f87e30291)) (q (w 0xfe42ad87f71001 0x1c2d685a707ba 0xf601e89070002 0x2862027c1d300f9) (w 0x22b4032ccdf00da 0x169c2d6856d1702 0x1394003859d11fe 0x1b400c40698002))))) (q (q (q (q (w 0x68c43b88ad00de 0x139400280690352 0x23fc524889109ae 0x1674000846f0e1a) (w 0xf400385a70b5a 0x139403240698826 0x3174037803e80cb 0x1a201fc4e50336)) (q (w 0x3dc5f54069859e 0x2004036c46f09ca 0x16b42d383dd00d2 0x152038c001000e) (w 0x2e1a02ac07100d2 0x15b448186010112 0x69401e86a9000e 0x1c3868a4900aa))) (q (q (w 0x167447f403d93d6 0xb3401ec03d000e 0x154036889080ab 0x1c2d685a707ba) (w 0xf601e82d70002 0x156451896b1129 0x20465b84a902b9 0x15400f802080d3)) (q (w 0x16b42d383dd0002 0x23e200fc03d000e 0x1a40054021807a 0x841bd807309fe) (w 0x4272800500ca 0x16b42d383dd0b3a 0x7c14686ef000e 0x231200fc2cd0826)))) (q (q (q (w 0xee01d88af0346 0x202c4ee81fb068d 0x2fac239848b01fa 0x13843f4896b06f6) (w 0x7c036889500ab 0x1674000846f0d96 0x1c2d685a707ba 0x8200fc2cf007a)) (q (w 0x11bc365801f00aa 0x169c1ee859d0002 0x30ea003c0070b5a 0x15ec46488cf1326) (w 0x14342a789090afe 0x205421b884d157a 0x1b445c38907109e 0x257c3568007195a))) (q (q (w 0x2a84464401f9206 0x24e4048857f04ee 0x10dc5c385cf0a66 0x213455e884f102a) (w 0x1bbc3a88cad0da2 0x2a9a010c5bb0d9e 0xe8c01ec52f05fa 0x24cc4ab85330db6)) (q (w 0x205400f846b0042 0x1b44423884f12fe 0x257c3568007195a 0x242200fc4130a1a) (w 0x5f40504055800e 0x4640a88bf50816 0x15ac2b68525014e 0x10dc02a86b7170e))))))))) (q (q (q (q (q (q (q (q (w 0x75423a83db0d5a 0x2e40a540658d9a 0xca40468189030e 0x1bc085806315da) (w 0x17341ea825b0f1a 0x15fc1d785e90152 0x23443b4899b102a 0x1adc4288845109e)) (q (w 0x255c094831b0a9e 0x1c032893312aa 0x14341ed895f0b76 0x7c20981d502be) (w 0x19663f856a80c7 0x1a600389390a66 0x5445fa8a630495 0x149429988c90232))) (q (q (w 0x2e1c2b5856d0afe 0x11d421b80690d6e 0x1fcc12d40698d9a 0x60c35b88d10ad6) (w 0x1a449989570a66 0x7c03186ef0ea2 0x16ec00386cf0826 0x24e200fc95f0d5a)) (q (w 0x30ec45b4063813e 0x213c40a80a90a6a 0x1a621b884d157a 0xee4675853910b5) (w 0x15ec034879f1166 0x10dc5c3856b00c6 0x32b4368884d157a 0xa242b540698d5a)))) (q (q (q (w 0x32b4481843700d2 0x14344af86ad000e 0x1c031806480d3 0x1a2031c95f0d5a) (w 0x222200fc01f0c02 0x14d444588a30a9e 0x2e1c2b5857f0a66 0x229444f86b7086e)) (q (w 0xf6c22c801f112e 0x257c35685bb000e 0x10dc61d8912803f 0x233a032c84d157a) (w 0x213455e850f1876 0x2e1c29885330afe 0x32b436884370ad6 0x64a034c6ad000e))) (q (q (w 0x27422f833b02d6 0x594076800b01ba 0x1a408c818d024e 0x14c4164830f00ca) (w 0x15b420085bb0a66 0x1542bf85250a1e 0x257c21b856b0da2 0x1ab40038cad170e)) (q (w 0x5cc010890c80cb 0x1e7c1dc83eb0592 0x143c55e805500ca 0x1b445c3856b109a) (w 0x257c3568007195a 0x180421b815f0802 0x10dc61d889c8043 0x225c094884d157a))))) (q (q (q (q (w 0x1963008007114a 0x15ac28785330a62 0x225c45286b7170e 0x1ab400384370042) (w 0x86481840112be 0x1c4ab843700c5 0x10dc2e9856a80c7 0x2ba034c6b70d5a)) (q (w 0x71c04c89150216 0x96c46882c900de 0x14d42b586d30856 0x1a4499889f1172) (w 0x1adc368884f102a 0x7c1ee802100c6 0xb3c47c895f0d5a 0x860038c7e803f))) (q (q (w 0x1ab435b80a7170d 0x213455e8c3a80e3 0xf7c21b890100eb 0x1f635686b70da2) (w 0x4fc3b3802b14c5 0x11ec64585c7054e 0x1f42fc803106ea 0x1c408c818d024e)) (q (w 0x15b44228495061e 0x213455e85250afe 0x2c0c3e38aff0592 0xf5421b856b0a66) (w 0x2e1c2bd83df0ae2 0x1adc368884f153a 0x15ec29980650d5a 0x257c21b856b0ae2)))) (q (q (q (w 0x15435686b7170e 0x240c47d801f07be 0x3192018c8f9059e 0x19603f80970942) (w 0x245408580b1015e 0x2344164806f038e 0x1b4c4aa842b04b6 0x22e429a80ab0ad6)) (q (w 0x20540348933113e 0x18c35b86d1109e 0xc400f895f0d5a 0x1940584063859e) (w 0xb24485810b15da 0x96c463806f038e 0x15ac494857f0856 0x1adc44a80ab0e1e))) (q (q (w 0x24ac16788b10116 0xf5c0188063123a 0x1ab42dd8007003e 0x2464023401f92be) (w 0x256c16480319236 0x198c356856b0a66 0x4fa031c021000e 0x1f74068802b14c6)) (q (w 0x14341ee40658ae6 0x19446b80490132 0x2c40578079149a 0x1bc0e98113009e) (w 0x10e421685bd110e 0x1c24a80630856 0x2054054884713a2 0x1ab401086d1109e)))))) (q (q (q (q (q (w 0x256c33180308093 0x10e421680cf0592 0x205402485cd0b92 0x229401086d1109e) (w 0x257c35680071272 0x11a010c01f0cc6 0x11e48380318e8a 0x15ac29982c911ee)) (q (w 0x54a024c6b70d5a 0x2d1c149822f01c2 0x21e4037811300f6 0x13e0af87cd118a) (w 0x120c345803d008d 0x211c4bf89d10cc6 0x15ec35686b70da2 0x293403c85e2808f))) (q (q (w 0x1f340b2813f10e6 0x14b4050406382be 0x21cc526818d029a 0x18c037806b024e) (w 0x13c01880470192 0x2c0c068802b0592 0x219442389d10b76 0x1b4442788150152)) (q (w 0x15ec2b686ad0d6e 0x10e43e685bd0856 0xa342bf815f0092 0x11e4af8021003e) (w 0x4fc0b88a2d06dd 0x1bc2f18079149a 0x43c0ea8031110a 0x10ac47b80498cc6)))) (q (q (q (w 0x1b4442788150b9a 0x228a027c6ad0d6e 0xb240278893188a 0x10e42168525019e) (w 0x198c02385cd0b92 0x1b444278815003e 0x257c35680210d6e 0x8647c82cf11f6)) (q (w 0x213c40a8ad50b9d 0x72408140478252 0x18e20988c3009f 0x211c4bf86db0079) (w 0xf62b8857b0252 0xa342bf8063120d 0x198c02385bd007a 0x4a442788150152))) (q (q (w 0x257c00f802100aa 0xc5c3e0836e807b 0x11e0ef8745015e 0x22bc45e806f0226) (w 0x10b4067888910e2 0x1724164842b0872 0x205401e85cd0f92 0x257c02a8129109e)) (q (w 0xb3c010801f0cc6 0x2324027854a807b 0x25fc52b89370afe 0x1ab435b86d1108e) (w 0x18e45980071272 0x44c16480471219 0x10ac21c887d00de 0x213c40a80630b9a))))) (q (q (q (q (w 0x211c4bf8a57126e 0x24e435686b70da2 0xf40b488b3000e 0x23e4010801f12be) (w 0x38407683aa803f 0x2402010c6ad0192 0x14cc03a803d8c02 0x3a023c5310a4e)) (q (w 0x240c02380e90c96 0x57c47b89071a52 0x213455e88451336 0xb240cd85330252) (w 0x3e00f80550b86 0xb2447b80310aad 0x1a6425a400f801e 0x11dc0a68391018e))) (q (q (w 0x4640268127078a 0x15fc47b88c302ca 0x122018c56d0b82 0xc9447b810f04ae) (w 0xc42e2842b0872 0x211c4e8819b0042 0x213c40a83a3153a 0x7c00780550252)) (q (w 0x23e444882c912be 0xf2007c8fb059e 0x240c64580218c8a 0x12044838373009e) (w 0x224446188f70156 0x274447c88ad04e6 0x1b444268abd108e 0x15c42bd86ad0d6e)))) (q (q (q (w 0x1542df85c10afe 0x257c00f800f0592 0x10dc02789028063 0x68c2e289071186) (w 0x22442e988f70156 0xc44af88f9115a 0x1adc368884f102a 0x3c16486ad00aa)) (q (w 0x7c329895f003e 0x2242007c8fb001e 0x7e48289090166 0x2412018c69f0e11) (w 0x10dc34640479932 0xccc1164049850a 0x306c19a80410dc6 0x15fc32281a519b6))) (q (q (w 0x13e22589388083 0x23da02cc0591209 0x16448282c7002a 0x1660728126802b) (w 0x18e08c89af0f0a 0x51c0a180e1024d 0x2934093801680cb 0xe8a00bc065022a)) (q (w 0x6a032c5831396 0x276c240401b83fe 0x2c08d841c80d3 0x167c0e5816680d7) (w 0x43c2cb406f8232 0x1d61cb8a6e80e3 0x1e60b187e50285 0x224203dc53b084d))))))) (q (q (q (q (q (q (w 0x130c47f407d803a 0x20626b88fe80ff 0x22644882cf0029 0xde2045c52907b1) (w 0x2361e280118022 0x24ea02ac05511f9 0x2f2048c951000e 0x10cc29b83c107d2)) (q (w 0x247c003892a8133 0x241c01188f68137 0x5e00b80888047 0x78c09e89a100f1) (w 0x22427a88f71186 0x50c02c814680f3 0x185400a40598112 0x27e64d88f6813b))) (q (q (w 0x307200bc1d5002d 0x2ebc45688c30a76 0x1c6044810f00e2 0x95430187b10f31) (w 0x19c4505868907da 0xfa429b801305ca 0x10dc0608ab9011a 0xe5c03889030116)) (q (w 0x25fc26286011202 0x211451c897b108e 0x2af44278815153a 0x543568691109a) (w 0x295429283e68027 0x4143fd88090ada 0x13d401780590066 0x25ec00988ff03c6)))) (q (q (q (w 0x23e42628691108a 0x1bf435689011212 0x5400684790c02 0x540298089013e) (w 0x4e47e80890052 0x25ec3cb82db0f45 0x2114327862f01b2 0x23e436880b5072e)) (q (w 0x1ab426085771202 0x1e2017c601002a 0x16408288f902f6 0xf447f81e309ea) (w 0x180437e86ad005e 0x27c1a680150026 0xa400a80530112 0x4e04e88fd0112))) (q (q (w 0x5e00980170111 0x23ec23780830031 0x230c0d1857f0e1e 0x1cc00b85d7115a) (w 0x27c3008cad09da 0x4c00389090112 0x14945b64019802a 0x230c24686d10afe)) (q (w 0x2ffc04087e5007e 0x1394237800500c6 0x1ab400c800f11f2 0x22404f8601195a) (w 0x5400980071212 0x15fc06b40298b76 0x5c01f88c3115a 0x139400280630102))))) (q (q (q (q (w 0x241c00c800f11f2 0x2424044809f0052 0x16ec00a8013000e 0x4f450c8058801f) (w 0x13ac04f81e3000a 0x224009800f11fe 0x19cc08888f8800b 0x23ec326885d1466)) (q (w 0x5c36d88ad000a 0x3c47f84eb0046 0x27c1a689091202 0x4c00386010112) (w 0x266c2024005802a 0x1e4278a9d108a 0x1600a82cd0009 0x2aa40ba859b00d5))) (q (q (w 0x56423784e501ee 0x10fc047800f800a 0x1b1c02140138fee 0x14009800516c2) (w 0x3447e4013920e 0x1df200ac013120e 0x5e48280050e7a 0x240a00cc08f008d)) (q (w 0x2414305801d004a 0x1400c4017802e 0x6427d83528033 0x11c68d88fd002e) (w 0x4e4838013002a 0x17200ac74502ed 0x3fc005843f0912 0x5200bc00501d6)))) (q (q (q (w 0x4c4484015800a 0x15b401c8cfc8033 0x42409183350256 0x2b2c018822f0c52) (w 0xaf4155869f1036 0x760028aa90a42 0x149400b83491185 0x3402a846f003a)) (q (w 0x3fc00585db115a 0x10dc290882d058a 0x54481811111f2 0x6bc01080051552) (w 0x1a7c0058b5311fe 0xb1415e890301fe 0x13742908015105a 0x23e402a8137115a))) (q (q (w 0x6416b8aa90222 0x241c2ed800d0026 0x1e0a006c053000a 0x34482401381fe) (w 0x23da00acc99001b 0x2b0c00c4017977e 0x67458c401d802a 0x23f4305890111f2)) (q (w 0x5400c82d1002e 0x14843a0878f09ee 0x140068907003a 0x23f427988ff0aee) (w 0x5400c82d1002e 0x109a00ec00d120e 0x331c1cb81af0a4a 0x23fc48088ad1206)))))) (q (q (q (q (q (w 0x185c2d1805b11ee 0x5c47e807f003a 0x13cc00c801505a2 0x3430589070bb6) (w 0x145c60c400d800a 0x166c3df83dd0016 0x3c27287f702b2 0x1b40028aa901ee)) (q (w 0x1140a2400f800a 0x8fc00580090256 0x1e541558327071a 0x20f4160802d0f7e) (w 0x1bbc07b84f5058a 0x260028aa9001a 0x206c09581090cf5 0x145f6844d04de))) (q (q (w 0x5e0d582e0802b 0x1c6200cc2ad049d 0x14009401d800a 0x6600280188027) (w 0x86002873b0321 0x42007c00f1121 0xe5c1e28cc50132 0x240421b80c10116)) (q (w 0xbbc4f586011206 0xc00482c511fe 0x2aa4006847901ee 0x211c4bf8845098a) (w 0x144278815153a 0x3c47e807d1122 0x3c47e807d0d22 0x1406d800d0d52)))) (q (q (q (w 0x15c411d8aa68007 0x196c53087ed0a5e 0x14ec5688633035e 0x266c423897f0db6) (w 0x1b444278815108a 0x2635b86a909ba 0x2c48085610029 0x27ac00989030c02)) (q (w 0x266c00488ff09be 0x23e426e86d1108a 0x23f435b846f0222 0x6400686a900aa) (w 0x14554801d115a 0xfcc0e688c28013 0x2424228890310ee 0xe9c29d863309d2))) (q (q (w 0x1324368884f102a 0x3e00286bb0d52 0x18448483cd0255 0x1e2c43b810b0042) (w 0x240c3008901072e 0x23e400788ff13d6 0x213c51c8a9d0222 0x1aec26486d1108a)) (q (w 0x4dc00e88ad0012 0x6416a800d0d52 0xc00282d71552 0xb7c5f94003920a) (w 0x14013806d0016 0x3e64c80028013 0xafc05f82ab0189 0x3f438c831303f2))))) (q (q (q (q (w 0x4600280030e6e 0x1d200ac6170005 0x1340cd81bf01ce 0x6625f81450286) (w 0x1d4a00ec61d0005 0x187441786170012 0x24b447e88910026 0x1bbc23c800f05a2)) (q (w 0x261a68003001a 0x4144d080171185 0x66c03d88ac8027 0x5140a18019009a) (w 0x5e21b8397097e 0x7f41c6883d1055 0x3dc27d80170026 0x240400a88911206))) (q (q (w 0x2400782d100fa 0x16ec001860b001a 0xc4c2244009800a 0x37a009c00501fa) (w 0x273200bc0050012 0x6bc29d8a6d02c2 0x136402d84370db6 0x23e458c8909115a)) (q (w 0x138c30e83c30026 0x240447e88f708de 0x182c006800f002e 0x22b2009c0090006) (w 0x1b0c00888130c66 0x8c43eb8909158e 0x7448188f9072e 0x3c48088f7002a)))) (q (q (q (w 0x2400980170986 0xe001860b001a 0xe0018d1b001d 0x12dc001895f1419) (w 0x3626589348013 0x2282004c95f0012 0x34493400f9562 0x36001811112be)) (q (w 0x218c32d84371915 0x240c1d18645036a 0x174c48088ad11f2 0x213c4268815157a) (w 0xc47d86ab0da2 0x18044828c7f00aa 0x241c05b800d0222 0x3600289eb1552))) (q (q (w 0x2600181110011 0x4637785570fd9 0x2d8c0bc8689143d 0x21417886f7017a) (w 0x13c04d809112ae 0x94c17780111272 0x3bc0868695058a 0x211c4bf86ef0006)) (q (w 0x213c40a88451472 0x1463f86a90da2 0x1bbc12487ec8023 0xc008828900aa) (w 0x340048601120a 0x444554834d0eaa 0x2600285bb13d6 0xc00480011209)))))))) (q (q (q (q (w 0x261a6876f001e 0x32407980e30755 0x2406f400d800a 0xc30a4009800a) (w 0x264828009092a 0x3e00482d713d5 0x24092811100a1 0xb5c00185bb001e)) (q (w 0x4cc23340098012 0x46229866e801f 0x185c004c0091209 0x6fc04340139206) (w 0x5600280b701de 0x12a00bcc990011 0xd342dd803b0bca 0x544564019800a))) (q (q (w 0x2427780270032 0x113403b4015836a 0x16c40a389b912c6 0x9c00c87530232) (w 0x198c2dd8b6109de 0xe2a00cc19b069a 0x3540fe806701f2 0xf8a00ec00501de)) (q (w 0x25c00e800b1342 0x28c14c830b068a 0x7600280ef0566 0x1405b80ef010d) (w 0x140ec88408043 0xdd402f84668047 0x1abc2138823072a 0x173c407897f13a2)))) (q (q (q (w 0x22012c4370a66 0xefc01040298c3a 0x1245ce857f0ba6 0x297c367801f0806) (w 0x240447c84370006 0xa401384ef0c16 0x22440048c99050a 0x7e00280df0026)) (q (w 0x3453f82ef02ad 0x1924323827b13a2 0x173c5ce8ac1101e 0x7c48385570d5e) (w 0x10dc0018a5f11f6 0x182c480802911f2 0x326414284ef0d8e 0x37c00988910012))) (w 0xd800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,213),(2,53),(3,933445177628180494116350140424),(4,2031713),(6,118204009807896),(7,67963677590998963225220444096945135622),(8,21103888029794898941769543500226101268),(9,917601),(10,76472491091381035031076897),(11,794664),(12,41875732719590828091312381573451816993),(13,738617279608315913),(14,9408947450521916219537),(17,1153061705292685457),(18,1393950399653790267896953194356277728633749510),(20,1646689),(26,37783396371386499900612633),(27,314474553190503135475955007565),(32,21104009731681974586896236421987950617),(35,983080),(42,8456708182),(43,77078356133924275756736564),(50,314473646016451014945669767241),(52,227807566732848313060833787912),(55,569520428118590073071000084633),(66,126038855361805472653574229),(73,1711436583985127484),(74,1843241),(82,1315111018065862660),(97,106113409269812),(101,940937193163751225972681711689),(102,8215217723767883946382874929840132),(111,4295393304),(136,1646632),(170,97866803617844),(188,37783101318059662709833774),(197,115457101795697490986917919),(222,1139534413736173620),(258,999917878962077875),(263,16980295892),(276,9335174003719872446516),(280,4685981958111478079561),(281,7708226811039982191973114649083949),(283,2393564521407059343750802237300767),(319,37782363340203724858834988),(340,279805582297442758076450619465),(350,103366039732276),(366,106389641527147773028409361),(379,15436013655),(387,29017724957496355706208286),(393,106115556941876),(451,139103321989277),(490,224306412503116),(504,287233222348656069942597722180),(510,8322211925),(513,136897721409647),(516,14093884498194371043399),(531,279803768724218863351327096840),(545,56497321827628463581024879284966293510),(598,999917878962077846),(656,139101174472756),(673,14093884498193834369086),(683,138552692973661),(706,4685900878472496381983),(721,2039880),(745,116558702321757),(768,1892392),(778,14363033721),(792,63140905975324750946952262498361131036),(793,871547570758171728896317431833),(819,63474551769297054193658676232479154225),(826,63140865388213858150558444841800679468),(833,4464557972784060899348),(910,1153060604707446836),(940,85772108210197),(942,8458052034620401635952078461501446),(953,2576175538829538359203331123642448),(976,3547433),(982,124807187562548),(991,90170222338100),(1004,9335178524913699397684),(1011,13577375657530682368048),(1015,106389641527147772021833753),(1025,139642339319839),(1041,240188176162202194881257144328),(1215,3416445),(1229,3383679),(1234,314474553190503138225136828496),(1238,106115691282591),(1256,3416405),(1269,1974312),(1308,3383655),(1310,140204444418241),(1327,116561655111769),(1360,1153027619291390109),(1364,11073388584),(1374,3481969),(1376,279807093454708266964170965024),(1484,14093884491596093440062),(1486,279807697917618074278758318112),(1556,1693419988264329289),(1599,17046642807),(1605,911161349783907541930933338188),(1612,2039848),(1615,13577312605487772540976),(1645,2576168111189302646918382388240409),(1652,14093884498193834369118),(1656,113945870734200160901775437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x326400680150031 0x224406f80130012 0x19d2006c0050052 0x2b044bf86490c5a) (w 0x173c142880f173a 0x15bc2ba8a5f002e 0xdcc06f84650552 0x2404107855707e2)) (q (w 0x23f41fe86af0c16 0x4c21b8009001a 0xa447c800311f6 0x7443b4015800a) (w 0x540da81bb115a 0x8dc48488c30d86 0x11941cb82310aae 0x3447e820f05ee))) (q (q (w 0x24040148a5f11f2 0xc47d80df1122 0x1400980090c16 0x341688016801b) (w 0x2a8438e89ac802b 0x140e187410452 0x6402088c28033 0x133c2ab85330a62)) (q (w 0x23e421b860b1202 0x3400188fb0c3a 0x4c004801511ee 0x1041b98822803b) (w 0x241c00c88c3034a 0x10dc267860b1202 0x2af43338c9e8033 0x70c3f587f11336)))) (q (q (q (w 0x15c41ea88c3001e 0x1dcc4d2806519b6 0x6435786db006e 0xc4c061802b003a) (w 0x240435e8403099e 0x23e402d84370c16 0x4c00188fb0c3a 0x5c004801511ee)) (q (w 0x322a007c005001a 0xe6c13c8abd004a 0xdcc2bd85711026 0x443f78427173a) (w 0x174c3ac81af00d2 0x10dc02d800f115a 0x100c35e861d11f2 0xc47d84cf024a))) (q (q (w 0x24040098017001a 0x292007c0090c16 0x274410c80cd0f26 0x203c1ba85fd0f42) (w 0x208c5608b9d1032 0x6dc14382dd084e 0x30c011802b10ee 0x10dc39b8901099e)) (q (w 0x155c00b85a300b6 0x141c02b89070d5e 0x18740068125147a 0x23dc004860b0b76) (w 0x198c0078909002a 0x1400188fb0026 0xe541cd875c8023 0x6bc3198427101e))))) (q (q (q (q (w 0x1abc00888ad0eb2 0x16c02b89070aae 0x28f430e85a30a0e 0x133c00b800f1212) (w 0x5447d890111ee 0x4c331800d024a 0xc2dd80090c16 0x1415e4009800a)) (q (w 0x3e0028520801b 0x1f62008c0050f59 0x140de4013800a 0x5e0028630802b) (w 0x1efa00cc0051551 0x140aa401d800a 0x1600280de803f 0x23fc04a89eb1205))) (q (q (w 0x7c00540218012 0xe4425682050236 0x1c542b686890bfe 0x28e44cd86451732) (w 0x21417780108017 0x8ca008c97f0126 0x7e357827f02f2 0x230a011c42f0fcd)) (q (w 0x2c194880300de 0x1b4442286011202 0x1aac08888f909a2 0x24140008c7f00aa) (w 0x8400c8c99003a 0x1424a800311f6 0x2447f889109d6 0x1600488ff012a)))) (q (q (q (w 0xcc42c6801f002d 0x150c67480110316 0x57c1c389070db6 0x2447f800311f6) (w 0x8432288f712fe 0xd418085848017 0x1b6c2a18ce919e2 0x21144cd84d50d56)) (q (w 0xe6c2ff40178c8a 0x4c29284430d06 0x241c007800d0d3e 0x2c4568759002e) (w 0x23dc30089010c8a 0x49400488ff05aa 0x274426a86ab0032 0x21144cd8a39108e))) (q (q (w 0x84614884d157a 0xc0008c7f11f6 0xb54482400b91f2 0x1812006c0051932) (w 0x102400380230036 0x32c0088645060e 0x1804483890119d2 0x230c00688f7002a)) (q (w 0x28e44cd8abd0016 0x211442689d112fe 0x44447c8c29108e 0x463f805509aa) (w 0x8400c8c99120a 0x2447f800311f6 0x23fc04a8005092a 0x185402340018012)))))) (w 0x23fc04a80030002 0x12 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h114 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,Z1958,(R Z2616 u52 52)⟩,⟨⟨Z290,Z3914,Z290,Z290⟩,Z1197,Z2139,(R u57 Z2919 57)⟩,⟨⟨Z507,(R (R Z4058 u27 27) u91 91),Z507,Z507⟩,Z1520,Z2268,Z3204⟩,⟨Z724,(R u114 Z1752 114),Z2394,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),(R u101 Z1997 101),(R u116 (R u114 Z2689 114) 116)⟩,⟨⟨(R Z349 u69 69),Z3937,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1227,Z2196,(R u121 Z2942 121)⟩,⟨⟨(R Z559 u91 91),Z4105,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1545,(R u101 Z2320 101),Z3258⟩,⟨Z780,(R Z1788 u33 33),Z2416,Z3515⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z2035,(R Z2803 u117 117)⟩,⟨⟨(R u65 Z447 65),Z3964,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1338 u92 92) u122 122),Z2229,(R u57 Z3013 57)⟩,⟨⟨Z613,Z4132,Z613,Z613⟩,Z1588,Z2348,Z3303⟩,⟨Z805,(R Z1839 u52 52),Z2444,Z3614⟩⟩,⟨⟨⟨Z173,Z3878,Z173,Z173⟩,(R u85 Z1156 85),Z2063,(R Z2855 u117 117)⟩,⟨⟨Z486,Z4032,Z486,Z486⟩,(R u85 Z1481 85),Z2251,(R u57 Z3117 57)⟩,⟨Z674,Z1647,Z2376,Z3322⟩,⟨Z821,(R u37 Z1906 37),Z2484,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R u37 Z1969 37),(R u116 (R u114 Z2674 114) 116)⟩,⟨⟨(R Z297 u69 69),Z3918,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1202,Z2156,(R u57 Z2923 57)⟩,⟨⟨Z519,(R (R Z4064 u27 27) u91 91),Z519,Z519⟩,Z1530,Z2273,(R Z3209 u122 122)⟩,⟨Z749,Z1756,Z2400,Z3433⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,(R u85 Z1060 85),Z2009,Z2753⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,(R (R Z1256 u17 17) u27 27),Z2214,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z568 28),Z4112,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1553,Z2332,Z3262⟩,⟨Z786,Z1799,Z2421,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z2045,Z2813⟩,⟨⟨Z459,Z3970,Z459,Z459⟩,(R u28 Z1407 28),Z2233,(R u121 Z3036 121)⟩,⟨⟨(R Z617 u92 92),Z4139,(R Z617 u92 92),(R Z617 u92 92)⟩,(R Z1600 u91 91),Z2358,Z3307⟩,⟨Z809,(R u116 Z1850 116),(R Z2458 u64 64),Z3632⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,(R u85 Z1490 85),Z2255,(R u121 Z3138 121)⟩,⟨Z700,(R Z1654 u92 92),Z2380,Z3328⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1911 37),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z988 u81 81) u91 91),(R u37 Z1973 37),(R u116 Z2680 116)⟩,⟨⟨Z331,(R (R Z3924 u27 27) u91 91),Z331,Z331⟩,Z1217,(R Z2168 u122 122),(R u57 Z2929 57)⟩,⟨⟨(R Z533 u27 27),Z4070,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1537,(R u37 Z2287 37),Z3228⟩,⟨Z771,Z1765,Z2406,Z3475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,Z2019,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z405,Z3949,Z405,Z405⟩,Z1288,Z2220,(R u57 Z2953 57)⟩,⟨⟨Z592,Z4117,Z592,Z592⟩,Z1569,Z2340,Z3293⟩,⟨Z791,Z1811,Z2427,Z3598⟩⟩,⟨⟨⟨Z150,Z3864,Z150,Z150⟩,Z1128,Z2053,Z2824⟩,⟨⟨Z469,Z3977,Z469,Z469⟩,(R u28 Z1411 28),Z2237,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨Z648,Z4153,Z648,Z648⟩,(R u28 Z1612 28),Z2366,Z3311⟩,⟨Z813,Z1862,Z2467,Z3653⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z498,Z4047,Z498,Z498⟩,Z1504,Z2260,Z3178⟩,⟨Z714,Z1712,Z2385,Z3339⟩,⟨Z923,(R u101 Z1934 101),(R u116 (R u114 Z2580 114) 116),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1012 u52 52),(R u101 Z1986 101),(R u116 (R u114 Z2685 114) 116)⟩,⟨⟨Z335,Z3930,Z335,Z335⟩,Z1222,Z2192,(R u121 Z2938 121)⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,Z1541,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨Z775,Z1774,Z2412,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1084 21),Z2029,Z2793⟩,⟨⟨(R u1 Z417 1),Z3957,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1319,Z2224,(R u57 Z3001 57)⟩,⟨⟨Z604,Z4123,Z604,Z604⟩,(R Z1578 u27 27),Z2344,Z3299⟩,⟨Z796,(R Z1817 u97 97),Z2432,Z3610⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,(R u21 Z1140 21),Z2058,Z2850⟩,⟨⟨Z477,(R (R Z4018 u27 27) u91 91),Z477,Z477⟩,(R u21 Z1449 21),Z2241,Z3105⟩,⟨⟨(R Z668 u69 69),Z4166,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1640,Z2371,Z3317⟩,⟨Z817,(R u101 Z1891 101),Z2474,Z3661⟩⟩,⟨⟨⟨Z284,Z3903,Z284,Z284⟩,Z1189,Z2117,Z2909⟩,⟨⟨Z502,(R (R Z4053 u27 27) u91 91),Z502,Z502⟩,Z1515,Z2264,(R Z3182 u64 64)⟩,⟨Z719,(R (R Z1737 u33 33) u50 50),Z2389,Z3399⟩,⟨(R u114 Z927 114),(R u101 Z1939 101),Z2594,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3735,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z955,(R u37 Z1959 37),(R Z2618 u52 52)⟩,⟨⟨(R Z294 u69 69),Z3915,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1199,Z2140,(R u57 Z2920 57)⟩,⟨⟨Z510,(R (R Z4061 u27 27) u91 91),Z510,Z510⟩,Z1521,Z2269,(R Z3205 u122 122)⟩,⟨Z727,Z1753,Z2395,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R u116 Z2690 116)⟩,⟨⟨Z363,Z3938,Z363,Z363⟩,Z1228,Z2197,(R u121 Z2943 121)⟩,⟨⟨(R Z564 u91 91),Z4107,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1546,Z2325,Z3259⟩,⟨Z781,(R Z1791 u33 33),Z2417,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),Z2042,Z2806⟩,⟨⟨(R u65 Z449 65),(R (R Z3965 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1339 u122 122),Z2230,(R u121 Z3026 121)⟩,⟨⟨(R Z614 u92 92),Z4134,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1589,Z2353,Z3304⟩,⟨Z806,(R Z1842 u52 52),Z2450,Z3615⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,(R u85 Z1157 85),Z2064,Z2859⟩,⟨⟨Z488,(R (R Z4034 u27 27) u91 91),Z488,Z488⟩,(R u85 Z1482 85),Z2252,(R u57 Z3118 57)⟩,⟨Z683,Z1648,Z2377,Z3323⟩,⟨Z822,(R u37 Z1907 37),Z2485,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3756,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z972,(R u37 Z1970 37),(R u116 (R u114 Z2675 114) 116)⟩,⟨⟨(R Z298 u69 69),Z3919,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z521,Z4067,Z521,Z521⟩,Z1532,Z2275,(R Z3210 u122 122)⟩,⟨Z751,(R u114 Z1757 114),Z2401,Z3439⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,(R u85 Z1062 85),Z2011,Z2767⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,(R u121 Z1268 121),Z2217,(R u57 Z2949 57)⟩,⟨⟨Z576,Z4113,Z576,Z576⟩,Z1557,Z2333,Z3263⟩,⟨Z787,Z1800,Z2424,Z3539⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,(R u85 Z1110 85),Z2046,Z2814⟩,⟨⟨Z460,Z3971,Z460,Z460⟩,(R u28 Z1408 28),Z2234,(R u121 Z3037 121)⟩,⟨⟨(R Z643 u5 5),Z4140,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1605 u91 91),Z2361,Z3308⟩,⟨Z810,(R u116 Z1854 116),(R Z2459 u64 64),Z3641⟩⟩,⟨⟨⟨Z181,Z3883,Z181,Z181⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z495,Z4041,Z495,Z495⟩,(R u85 Z1493 85),Z2256,(R u121 Z3143 121)⟩,⟨Z702,(R Z1655 u92 92),Z2381,Z3331⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1913 37),(R u121 (R u114 Z2516 114) 121),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R u37 Z1974 37),(R u116 Z2681 116)⟩,⟨⟨Z332,Z3925,Z332,Z332⟩,Z1218,(R Z2169 u122 122),(R u121 Z2935 121)⟩,⟨⟨Z539,Z4072,Z539,Z539⟩,Z1538,(R u37 Z2290 37),(R Z3232 u64 64)⟩,⟨Z772,Z1770,Z2408,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),Z2022,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z406,Z3950,Z406,Z406⟩,Z1294,Z2221,(R u57 Z2956 57)⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,Z1573,Z2341,Z3294⟩,⟨Z792,(R Z1813 u97 97),Z2428,Z3604⟩⟩,⟨⟨⟨Z151,Z3866,Z151,Z151⟩,Z1129,Z2054,(R Z2829 u53 53)⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,(R u28 Z1412 28),Z2238,(R u116 Z3086 116)⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,(R Z1630 u64 64),Z2367,Z3314⟩,⟨Z814,Z1866,Z2471,Z3654⟩⟩,⟨⟨⟨Z187,Z3897,Z187,Z187⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u116 Z2886 116)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,Z1507,Z2261,(R Z3179 u64 64)⟩,⟨Z715,Z1723,Z2386,Z3341⟩,⟨(R u114 Z924 114),(R u101 Z1935 101),(R u116 (R u114 Z2583 114) 116),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u101 Z1987 101),(R u116 (R u114 Z2686 114) 116)⟩,⟨⟨Z343,Z3931,Z343,Z343⟩,Z1223,Z2193,(R u121 Z2939 121)⟩,⟨⟨Z547,Z4078,Z547,Z547⟩,Z1542,(R u101 Z2313 101),(R Z3236 u64 64)⟩,⟨Z777,Z1775,Z2413,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),Z2030,Z2794⟩,⟨⟨(R u65 Z434 65),Z3958,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,Z2225,(R u57 Z3002 57)⟩,⟨⟨Z606,Z4126,Z606,Z606⟩,Z1582,Z2345,Z3300⟩,⟨Z797,Z1818,Z2435,Z3611⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,(R u21 Z1142 21),Z2059,Z2852⟩,⟨⟨Z478,Z4019,Z478,Z478⟩,(R u21 Z1456 21),Z2242,(R u57 Z3106 57)⟩,⟨⟨(R Z669 u69 69),Z4167,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1641,Z2372,Z3318⟩,⟨Z818,(R u101 Z1895 101),Z2477,Z3663⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,Z1192,Z2122,(R u57 Z2915 57)⟩,⟨⟨Z503,(R (R Z4054 u27 27) u91 91),Z503,Z503⟩,Z1516,Z2265,(R Z3184 u64 64)⟩,⟨Z720,Z1749,Z2390,Z3412⟩,⟨(R u114 Z928 114),(R u101 Z1940 101),Z2606,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z957 u17 17) u27 27),(R u37 Z1960 37),(R Z2619 u52 52)⟩,⟨⟨(R Z295 u69 69),Z3916,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1200,Z2141,(R u57 Z2921 57)⟩,⟨⟨Z512,(R (R Z4062 u27 27) u91 91),Z512,Z512⟩,Z1527,Z2270,(R Z3206 u122 122)⟩,⟨Z736,(R u114 Z1754 114),Z2398,Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u101 Z1999 101),(R u116 Z2692 116)⟩,⟨⟨Z376,Z3939,Z376,Z376⟩,Z1231,Z2202,(R u121 Z2944 121)⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,Z1547,Z2329,Z3260⟩,⟨Z784,Z1796,Z2418,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z2043,Z2811⟩,⟨⟨(R u65 Z450 65),Z3966,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1340 u92 92) u122 122),Z2231,(R u121 Z3027 121)⟩,⟨⟨(R Z615 u92 92),Z4137,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1595,Z2354,Z3305⟩,⟨Z807,(R Z1843 u52 52),(R Z2456 u64 64),Z3619⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,(R u85 Z1158 85),(R u57 Z2067 57),Z2862⟩,⟨⟨Z489,Z4035,Z489,Z489⟩,(R u85 Z1487 85),Z2253,(R u121 Z3132 121)⟩,⟨Z688,Z1652,Z2378,Z3325⟩,⟨Z823,(R u37 Z1908 37),Z2486,Z3680⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z981,(R u37 Z1971 37),(R u116 (R u114 Z2676 114) 116)⟩,⟨⟨Z300,Z3922,Z300,Z300⟩,Z1214,(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1533,Z2276,Z3211⟩,⟨Z761,(R u114 Z1758 114),Z2402,Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),Z2016,Z2768⟩,⟨⟨Z403,(R (R Z3945 u27 27) u91 91),Z403,Z403⟩,(R u121 Z1271 121),Z2218,(R u57 Z2950 57)⟩,⟨⟨(R u28 Z582 28),Z4114,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1562,Z2335,Z3291⟩,⟨Z788,Z1809,Z2425,Z3560⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,(R u85 Z1111 85),Z2048,Z2815⟩,⟨⟨Z463,Z3972,Z463,Z463⟩,(R u28 Z1409 28),Z2235,(R u121 Z3039 121)⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,Z1606,Z2362,Z3309⟩,⟨Z811,(R u116 Z1856 116),(R Z2460 u64 64),Z3645⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R Z2882 u52 52)⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,Z1496,Z2258,(R u121 Z3144 121)⟩,⟨Z705,(R Z1657 u92 92),Z2382,Z3333⟩,⟨Z920,(R u101 Z1932 101),(R u114 Z2574 114),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z994 28),Z1983,(R u116 Z2683 116)⟩,⟨⟨Z333,Z3928,Z333,Z333⟩,Z1219,Z2170,(R u121 Z2936 121)⟩,⟨⟨Z542,Z4075,Z542,Z542⟩,Z1539,Z2299,(R Z3233 u64 64)⟩,⟨Z773,Z1771,Z2409,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),Z2025,(R u114 Z2790 114)⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1300 28),Z2222,Z2999⟩,⟨⟨Z595,Z4121,Z595,Z595⟩,(R Z1574 u27 27),Z2342,Z3296⟩,⟨Z793,(R Z1814 u97 97),Z2429,Z3608⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,(R u21 Z1130 21),Z2055,Z2837⟩,⟨⟨Z474,Z3979,Z474,Z474⟩,(R u28 Z1413 28),Z2239,(R u116 Z3095 116)⟩,⟨⟨(R Z665 u69 69),Z4163,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1635,Z2368,Z3315⟩,⟨Z815,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2472,Z3656⟩⟩,⟨⟨⟨Z189,Z3901,Z189,Z189⟩,Z1180,(R u121 Z2102 121),Z2889⟩,⟨⟨Z500,Z4049,Z500,Z500⟩,Z1510,Z2262,(R Z3180 u64 64)⟩,⟨Z716,Z1727,Z2387,Z3352⟩,⟨(R u114 Z925 114),(R u101 Z1936 101),(R u114 Z2586 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 Z1031 116),(R u101 Z1995 101),(R u116 (R u114 Z2687 114) 116)⟩,⟨⟨Z344,Z3933,Z344,Z344⟩,Z1225,Z2194,(R u121 Z2940 121)⟩,⟨⟨Z551,Z4103,Z551,Z551⟩,Z1543,(R u101 Z2316 101),Z3237⟩,⟨Z778,Z1782,Z2414,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2031,(R u114 Z2796 114)⟩,⟨⟨(R u65 Z437 65),Z3959,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1336 u92 92) u122 122),Z2226,(R u57 Z3010 57)⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,Z1583,Z2346,Z3301⟩,⟨Z798,Z1819,Z2437,Z3612⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,(R u21 Z1144 21),Z2060,(R Z2853 u117 117)⟩,⟨⟨Z479,Z4025,Z479,Z479⟩,(R u21 Z1458 21),Z2243,(R u57 Z3111 57)⟩,⟨(R Z670 u69 69),Z1642,Z2373,Z3319⟩,⟨Z819,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2482,Z3665⟩⟩,⟨⟨⟨Z288,Z3907,Z288,Z288⟩,Z1195,Z2135,(R u57 Z2916 57)⟩,⟨⟨Z504,(R (R Z4055 u27 27) u91 91),Z504,Z504⟩,Z1518,Z2266,Z3188⟩,⟨Z721,(R u114 Z1750 114),Z2391,Z3420⟩,⟨(R u114 Z929 114),(R u101 Z1941 101),Z2613,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z962 u17 17) u27 27),(R u37 Z1961 37),Z2646⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,Z2143,(R u57 Z2922 57)⟩,⟨⟨Z516,(R (R Z4063 u27 27) u91 91),Z516,Z516⟩,Z1529,Z2271,(R Z3207 u122 122)⟩,⟨Z748,(R u114 Z1755 114),Z2399,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2000 101),(R u116 Z2698 116)⟩,⟨⟨Z379,Z3940,Z379,Z379⟩,(R u57 Z1245 57),Z2203,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z566,Z4111,Z566,Z566⟩,Z1550,Z2330,Z3261⟩,⟨Z785,Z1798,Z2420,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2044,Z2812⟩,⟨⟨Z455,Z3969,Z455,Z455⟩,(R u28 Z1405 28),Z2232,(R u121 Z3028 121)⟩,⟨⟨(R Z616 u92 92),Z4138,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1599,Z2356,Z3306⟩,⟨Z808,(R Z1844 u52 52),Z2457,Z3620⟩⟩,⟨⟨⟨Z178,Z3881,Z178,Z178⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z2863⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,(R u85 Z1488 85),Z2254,(R u121 Z3137 121)⟩,⟨Z698,(R Z1653 u92 92),Z2379,Z3327⟩,⟨Z883,(R u37 Z1910 37),Z2487,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z983 u81 81) u91 91),(R u37 Z1972 37),(R u116 (R u114 Z2677 114) 116)⟩,⟨⟨(R Z326 u5 5),Z3923,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z530,Z4069,Z530,Z530⟩,Z1536,(R u37 Z2278 37),Z3225⟩,⟨Z764,(R Z1760 u97 97),Z2404,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2017,Z2769⟩,⟨⟨Z404,Z3946,Z404,Z404⟩,(R u121 Z1280 121),Z2219,(R u57 Z2952 57)⟩,⟨⟨Z587,Z4115,Z587,Z587⟩,Z1563,Z2336,Z3292⟩,⟨Z790,Z1810,Z2426,Z3570⟩⟩,⟨⟨⟨Z148,Z3863,Z148,Z148⟩,(R u85 Z1112 85),Z2052,Z2823⟩,⟨⟨Z466,Z3974,Z466,Z466⟩,(R u28 Z1410 28),Z2236,Z3052⟩,⟨⟨Z647,Z4151,Z647,Z647⟩,(R u28 Z1611 28),Z2365,Z3310⟩,⟨Z812,(R u116 Z1861 116),(R Z2461 u64 64),Z3652⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z497,Z4046,Z497,Z497⟩,Z1500,Z2259,Z3158⟩,⟨Z713,(R Z1658 u92 92),Z2383,Z3337⟩,⟨(R u114 Z922 114),(R u101 Z1933 101),(R u116 (R u114 Z2579 114) 116),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1006 28),(R u101 Z1985 101),(R u116 (R u114 Z2684 114) 116)⟩,⟨⟨Z334,Z3929,Z334,Z334⟩,Z1220,Z2191,(R u121 Z2937 121)⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,Z1540,(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨Z774,Z1773,Z2411,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),Z2028,(R u114 Z2791 114)⟩,⟨⟨(R u1 Z414 1),Z3954,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1313,Z2223,(R u57 Z3000 57)⟩,⟨⟨Z602,Z4122,Z602,Z602⟩,(R Z1576 u27 27),Z2343,Z3297⟩,⟨Z795,(R Z1815 u97 97),Z2430,Z3609⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,(R u21 Z1133 21),Z2057,Z2841⟩,⟨⟨Z475,Z3980,Z475,Z475⟩,(R u28 Z1414 28),Z2240,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z666 u69 69),Z4164,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1636,Z2369,Z3316⟩,⟨Z816,(R u101 Z1889 101),Z2473,Z3658⟩⟩,⟨⟨⟨Z190,(R (R Z3902 u27 27) u91 91),Z190,Z190⟩,Z1182,(R u121 Z2106 121),(R u116 Z2897 116)⟩,⟨⟨Z501,(R (R Z4050 u27 27) u91 91),Z501,Z501⟩,Z1514,Z2263,(R Z3181 u64 64)⟩,⟨Z718,(R (R Z1735 u33 33) u50 50),Z2388,Z3390⟩,⟨Z926,(R u101 Z1938 101),(R (R u114 Z2592 114) u122 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 Z1034 116),(R u101 Z1996 101),(R u116 (R u114 Z2688 114) 116)⟩,⟨⟨Z346,Z3936,Z346,Z346⟩,Z1226,Z2195,(R u121 Z2941 121)⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,Z1544,(R u101 Z2317 101),Z3247⟩,⟨Z779,Z1785,Z2415,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),Z2034,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z443 65),Z3960,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u92 92) u122 122),Z2228,(R u57 Z3011 57)⟩,⟨⟨(R Z612 u92 92),Z4130,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1587,Z2347,Z3302⟩,⟨Z804,Z1822,Z2439,Z3613⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,Z1154,Z2062,(R Z2854 u117 117)⟩,⟨⟨Z480,Z4031,Z480,Z480⟩,(R u85 Z1475 85),Z2250,(R u57 Z3112 57)⟩,⟨Z671,Z1646,Z2374,Z3321⟩,⟨Z820,Z1905,Z2483,Z3666⟩⟩,⟨⟨⟨Z289,Z3909,Z289,Z289⟩,Z1196,Z2138,(R u57 Z2917 57)⟩,⟨⟨Z505,(R (R Z4056 u27 27) u91 91),Z505,Z505⟩,Z1519,Z2267,Z3200⟩,⟨Z723,Z1751,Z2392,Z3424⟩,⟨Z936,Z1957,(R Z2615 u52 52),Z3722⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
