import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2613905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 14362214486) (lf 106113677893777) (lf 106113677893777)) (lf 14295867589) (lf 8302034753247350751392)) (node (node (lf 110512261243017) (lf 9664225296) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826474012186542088) (lf 14027432133) (lf 1135037413930401964)) (node (node (lf 99516339626117) (lf 10604077086) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 1761367) (lf 1024123)) (node (node (lf 17044376608787) (lf 105565330604086) (lf 17044376608787) (lf 17044376608787)) (lf 2056379) (lf 14832853147) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 1859747) (lf 16643981419) (lf 1859747) (lf 1859747)) (lf 127008023060679) (lf 129757942939812)) (node (node (lf 96216999387271) (lf 92369177608216) (lf 96216999387271) (lf 96216999387271)) (lf 1433773) (lf 14027448463) (lf 1007715)) (node (node (lf 47832446984211) (lf 13422362659) (lf 47832446984211) (lf 47832446984211)) (lf 11363716797751741530132) (lf 9076798001593970114710) (lf 14093861976347205419070)) (node (node (lf 10477894764999764770828) (lf 116561118134336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16980123805) (lf 51132995575837) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 99135754527523827993837576) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 123709085556937) (lf 1126035161941164210)) (node (node (lf 100615985488007) (lf 16644333688) (lf 100615985488007) (lf 100615985488007)) (lf 100617327796375) (lf 53332287234073) (lf 8389402689)) (node (node (lf 8191075032088930599054) (lf 15033983072) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 96111964126363120197550110) (lf 139103053652125) (lf 3506485))) (node (node (node (lf 22541666164741) (lf 3359103) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 876635) (lf 16712016041)) (node (node (lf 46731190542357) (lf 10469900316) (lf 46731190542357) (lf 46731190542357)) (lf 26941189333009) (lf 1744981) (lf 7986798647)) (node (node (lf 84628054144109948558278664) (lf 136350717116456) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772715033) (lf 119311307448473) (lf 3482023)) (node (node (lf 35736342700049) (lf 15772221512) (lf 35736342700049) (lf 35736342700049)) (lf 680003) (lf 123710025162959) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 15033262176) (lf 123705863905425) (lf 123705863905425)) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 7379454317793767399558) (lf 117657408552976) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128104984289417) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 7822122132367603810436) (lf 138549069316126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 103366625961301253300994070) (lf 1135045110511911098)) (node (node (lf 10404369013426501148690) (lf 116560447045686) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845856923) (lf 14698569883) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 16643981424) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7896134315035445444742) (lf 108203214782563847118798918)) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (lf 1925295) (lf 14966972559) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 14362001443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148056213) (lf 66526426882133) (lf 1024065)) (node (node (lf 10805813403) (lf 12885778496) (lf 10805813403) (lf 10805813403)) (lf 16979959965) (lf 139103322218715) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3359091) (lf 9597689991) (lf 9597689991)) (lf 56627600613383) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 941365585509941392) (lf 8389566549)) (node (node (lf 6715326495144419672198) (lf 100066832859176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 119311441764553) (lf 7584096321)) (node (node (lf 1318945) (lf 1925315) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 1826911) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 1794253) (lf 893035)) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (lf 35737416572945) (lf 102762089264516544363790356) (lf 16712130743)) (node (node (lf 84628054252200188107194376) (lf 12080144436) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542169) (lf 136904298930329) (lf 3178761)) (node (node (lf 87046201075363972919787536) (lf 117661971955796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1728707) (lf 122609976598687) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 47833655336967) (lf 15906709701)) (node (node (lf 42333143965709) (lf 15771762704) (lf 42333143965709) (lf 42333143965709)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 7583965233)) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 103367511432038389123694614) (lf 139105000063196)) (node (node (lf 120407194820755) (lf 12214689846) (lf 120407194820755) (lf 120407194820755)) (lf 12550840477) (lf 53332555817045) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 1646665) (lf 108203214782563297027211302)) (node (node (lf 927837191354310790) (lf 117657945423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 3020201997) (lf 62127843434569) (lf 2023635)) (node (node (lf 87421443301511) (lf 15435874339) (lf 87421443301511) (lf 87421443301511)) (lf 30239992635415) (lf 53332287348761) (lf 925793)) (node (node (lf 8117288054694580748428) (lf 138551351017536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 139103322218709) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 128107132035269) (lf 66527500509225)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 5704933395) (lf 991351)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 136904298930391) (lf 3195139)) (node (node (lf 35736342749209) (lf 16644595832) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 6510338127) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 85771570872336) (lf 92919001325703) (lf 92919001325703)) (lf 31338833174537) (lf 1925327) (lf 1941739)) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (lf 97318524493969) (lf 102762974726248130400518164) (lf 2039929)) (node (node (lf 119307280507017) (lf 117659824472116) (lf 119307280507017) (lf 119307280507017)) (lf 35737953443865) (lf 9150562459341049888920) (lf 3358995)) (node (node (lf 88521357598865) (lf 15772319828) (lf 88521357598865) (lf 88521357598865)) (lf 46734143692805) (lf 6510321697) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 811043) (lf 136354877866086) (lf 811043) (lf 811043)) (lf 98531217785703672605851654) (lf 129757943185604)) (node (node (lf 918828892453707908) (lf 85772107743256) (lf 918828892453707908) (lf 918828892453707908)) (lf 483375) (lf 7449731143) (lf 958547)) (node (node (lf 47830836387863) (lf 12886237248) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 8191327264458147414166) (lf 778303)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953493661) (lf 68725987057749) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 57729259970569) (lf 9076843046387410583718)) (node (node (lf 6493974569610265067656) (lf 15771828248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417357) (lf 62127843385361) (lf 2056371)) (node (node (lf 118207768879239) (lf 1925283) (lf 118207768879239) (lf 118207768879239)) (lf 93696104730989123407855638) (lf 53332287332377) (lf 8389599329)) (node (node (lf 86441664369572614550798358) (lf 14228676692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341791) (lf 139103322218653) (lf 3309875))) (node (node (node (lf 13745036271623) (lf 3539321) (lf 13745036271623) (lf 13745036271623)) (lf 127005875314855) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 14295916691) (lf 974951)) (node (node (lf 18143619751945) (lf 126455112319016) (lf 18143619751945) (lf 18143619751945)) (lf 31339772813337) (lf 123709622493385) (lf 3293443)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 106115624206496) (lf 52232641437727) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 92368640737296) (lf 92919001325701) (lf 92919001325701)) (lf 31339370061833) (lf 5436448837) (lf 1941613)) (node (node (lf 117108525703317) (lf 116558836432926) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 990910679573217428) (lf 16712122600)) (node (node (lf 972861642219094152) (lf 15772057652) (lf 972861642219094152) (lf 972861642219094152)) (lf 11585104751532957909018) (lf 6376087635) (lf 3375385)) (node (node (lf 123705863954577) (lf 123159664394326) (lf 123705863954577) (lf 123705863954577)) (lf 112713432342661) (lf 123710025212065) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 136353804124246) (lf 123705863938193) (lf 123705863938193)) (lf 13758931077) (lf 1013431976714764448)) (node (node (lf 6198790635083801870468) (lf 13087408144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 89464347826477860678582280) (lf 14832771277) (lf 7584211047)) (node (node (lf 117108525670533) (lf 15771877406) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 48934106488855) (lf 1007707)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 14967070931) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 16644923512) (lf 1351717) (lf 1351717)) (lf 118210990497927) (lf 1892455)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 1925293) (lf 14966972615) (lf 1007667)) (node (node (lf 47830836371463) (lf 13423108168) (lf 47830836371463) (lf 47830836371463)) (lf 93091568007182266614972436) (lf 1777753) (lf 1024121)) (node (node (lf 10478164982626875818004) (lf 117660629778496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12148121757) (lf 68725718556701) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 82814444134824463330082835) (lf 10469269532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 123709085556881) (lf 8389599349)) (node (node (lf 118208171532423) (lf 16912449571) (lf 118208171532423) (lf 118208171532423)) (lf 105015642742935) (lf 66526963769369) (lf 8121098337)) (node (node (lf 8191210140627843104918) (lf 15435874371) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 8265136760400524181660) (lf 3522869))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 15638012073)) (node (node (lf 46730922074117) (lf 136349911810076) (lf 46730922074117) (lf 46730922074117)) (lf 62125695688745) (lf 51132995625029) (lf 7986667575)) (node (node (lf 84628054252200188107210772) (lf 138549740404776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136297) (lf 136903762026649) (lf 3514795)) (node (node (lf 53328528744465) (lf 13422690376) (lf 53328528744465) (lf 53328528744465)) (lf 811075) (lf 123710025162911) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 15772418144) (lf 123708011454617) (lf 123708011454617)) (lf 47834058006599) (lf 1859683)) (node (node (lf 7379454317793767399556) (lf 123154966773776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 792726454291169416) (lf 13758931085) (lf 131407344877774)) (node (node (lf 7822230220957885309074) (lf 11274616867) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 92484965266054652776169490) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 12953542837) (lf 16846119067) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 16912449648) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8486430125394151096454) (lf 108203214782563847118798886)) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (lf 1532067) (lf 8781650092566125265038) (lf 111830139851395718072385586)) (node (node (lf 87421443301523) (lf 14362632278) (lf 87421443301523) (lf 87421443301523)) (lf 99517749035156) (lf 48934106603545) (lf 991345)) (node (node (lf 10537361557) (lf 15772155968) (lf 10537361557) (lf 10537361557)) (lf 864793395117523100) (lf 123709890977949) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3391859) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1728595) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 105564391079976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220161190) (lf 136903762043093) (lf 14167657960940944228416)) (node (node (lf 18144022470681) (lf 917571) (lf 18144022470681) (lf 18144022470681)) (lf 106115691307167) (lf 6510338139) (lf 3473719))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241189) (lf 1925325) (lf 909419)) (node (node (lf 46732801122309) (lf 92369580261406) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446953) (lf 102762974726248130400632852) (lf 16577781975)) (node (node (lf 119307280507029) (lf 13087703092) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 136903761928345) (lf 3178765)) (node (node (lf 88521357631641) (lf 123159530176596) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 1004422578034032798) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 56629748359175) (lf 15906709669)) (node (node (lf 9887797121271134789636) (lf 9664593936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044931881915941000) (lf 1695823) (lf 111225344864161882050265136)) (node (node (lf 30238247673875) (lf 12214255651) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 119311441649815) (lf 1007711)) (node (node (lf 120409073901723) (lf 15772074038) (lf 120409073901723) (lf 120409073901723)) (lf 16980074677) (lf 68725718605909) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3506535) (lf 13221601413) (lf 13221601413)) (lf 12148088997) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 1450157) (lf 44535388905489) (lf 2023603)) (node (node (lf 100615985504407) (lf 15436374118) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 66526426882121) (lf 925761)) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 123709890928797) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 128107668971721) (lf 16712016103)) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 5839151123) (lf 8121147495)) (node (node (lf 18143619768341) (lf 116559507521576) (lf 18143619768341) (lf 18143619768341)) (lf 9076653868811560468630) (lf 123709622509721) (lf 3227907)) (node (node (lf 53328528793625) (lf 16912449603) (lf 53328528793625) (lf 53328528793625)) (lf 4362477601) (lf 6376087639) (lf 3211583))) (node (node (node (lf 110511187370119) (lf 86871082516496) (lf 110511187370119) (lf 110511187370119)) (lf 31338833158153) (lf 1794243) (lf 1958123)) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 121510599237829) (lf 113643491687329514818043960)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023593) (lf 1794139) (lf 3522835)) (node (node (lf 106113677910169) (lf 14227996756) (lf 106113677910169) (lf 106113677910169)) (lf 11953832472922519257092) (lf 106389051217826615441096736) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 138553901154406) (lf 1351843) (lf 1351843)) (lf 118211393167559) (lf 129757943185572)) (node (node (lf 17043571204103) (lf 86871619387416) (lf 17043571204103) (lf 17043571204103)) (lf 876591) (lf 14027448519) (lf 958515)) (node (node (lf 30238247673863) (lf 1597475) (lf 30238247673863) (lf 30238247673863)) (lf 31339638464533) (lf 9076798002144061571222) (lf 8255299679)) (node (node (lf 981886983952629915) (lf 12885450816) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980123829) (lf 53332555767837) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148056197) (lf 99135754527527676485877828) (lf 9076870067985174806694)) (node (node (lf 7674638247921714299016) (lf 10201464856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1941677) (lf 62128917192721) (lf 1859795)) (node (node (lf 118209782161559) (lf 917539) (lf 118209782161559) (lf 118209782161559)) (lf 93696104703966975552176150) (lf 66526426865737) (lf 8389599297)) (node (node (lf 86441664369572614550765582) (lf 14362001475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228309039) (lf 139103053717709) (lf 3375413))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (lf 100617059360903) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 126454307012636) (lf 46731190509587) (lf 46731190509587)) (lf 16040452239) (lf 14698602707) (lf 974935)) (node (node (lf 31337759285257) (lf 11275165736) (lf 31337759285257) (lf 31337759285257)) (lf 66524279136309) (lf 136904298930389) (lf 3326211)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 1597507) (lf 6376054815) (lf 3178821))) (node (node (node (lf 110511187370117) (lf 98965710602256) (lf 110511187370117) (lf 110511187370117)) (lf 57728186064937) (lf 6241787981) (lf 13429788191944845393964)) (node (node (lf 99516071190661) (lf 117658348077086) (lf 99516071190661) (lf 99516071190661)) (lf 864788446912544936) (lf 972894631594852500) (lf 16712122584)) (node (node (lf 972865490711134344) (lf 12080513076) (lf 972865490711134344) (lf 972865490711134344)) (lf 1564859) (lf 8255135771) (lf 3408153)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (lf 14295834821) (lf 123710025113761) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 138552827412566) (lf 123708011454621) (lf 123708011454621)) (lf 14295801989) (lf 1013431976714698912)) (node (node (lf 7379382255801213173892) (lf 109960827043856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 89464347826477860678565896) (lf 15906513101) (lf 62129856897071)) (node (node (lf 117110136283269) (lf 10604118046) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 52232641372183) (lf 1007675)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 16846151899) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 16912449643) (lf 29140078370853) (lf 29140078370853)) (lf 127008023109831) (lf 57731273252903)) (node (node (lf 113810124972175) (lf 100065759117336) (lf 113810124972175) (lf 113810124972175)) (lf 1433763) (lf 16040714439) (lf 811091)) (node (node (lf 47832447049751) (lf 14227767331) (lf 47832447049751) (lf 47832447049751)) (lf 11363716796102272647188) (lf 53332287348821) (lf 1024113)) (node (node (lf 10478164982626875768844) (lf 123158187999296) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16980025517) (lf 105181121531399715726917660) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3506545) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 99135754527527676485861384) (lf 66527500755017)) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 123709085524113) (lf 8121131093)) (node (node (lf 118209782210711) (lf 16912769148) (lf 118209782210711) (lf 118209782210711)) (lf 135802505322647) (lf 66526426767385) (lf 8121098305)) (node (node (lf 8191210140627843104910) (lf 15436636262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691405471) (lf 9298167940976811278492) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 1695949) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 51132995510293) (lf 16712130791)) (node (node (lf 84628054252196339615170568) (lf 100067638165556) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136281) (lf 136904298930377) (lf 3547567)) (node (node (lf 53330676293657) (lf 136352864600136) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 123710025097375) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 15033303136) (lf 123708011454609) (lf 123708011454609)) (lf 56630151028807) (lf 13060772241828601151522)) (node (node (lf 1155085) (lf 126453501706256) (lf 1155085) (lf 1155085)) (lf 1044931881915957412) (lf 15906611405) (lf 131407344681134)) (node (node (lf 7822230220957683957892) (lf 11275624488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 103367511405016791359471638) (lf 16980599021)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 12953542813) (lf 9224371956933029675162) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 8486466154191170060422) (lf 108203214755541699262988326)) (node (node (lf 113811198828687) (lf 109961363914776) (lf 113811198828687) (lf 113811198828687)) (lf 1053944579064430754) (lf 1712209) (lf 2056439)) (node (node (lf 100615582834835) (lf 15033172003) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 53332287348809) (lf 991329)) (node (node (lf 14832345243) (lf 12885819456) (lf 14832345243) (lf 14832345243)) (lf 1135012671697289372) (lf 139103053766869) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (lf 88858040197222780681601030) (lf 114912455614601) (lf 66528037642281)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (lf 11879702671) (lf 5839167571) (lf 7852433461)) (node (node (lf 7896026205551489900690) (lf 11274838056) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1107989974220161174) (lf 119311441764505) (lf 3162371)) (node (node (lf 18144022470673) (lf 1597552) (lf 18144022470673) (lf 18144022470673)) (lf 105015911309471) (lf 6510338135) (lf 3506487))) (node (node (node (lf 79791760533807327459983364) (lf 3342721) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 31339370061863) (lf 1695939) (lf 876643)) (node (node (lf 83417800140907063963435012) (lf 98966650126366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695639569) (lf 102762974708232082422267924) (lf 16577781943)) (node (node (lf 88520954929289) (lf 109963242962996) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119913) (lf 9150593986187843240136) (lf 3375377)) (node (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 1843297) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 56630687948871) (lf 15637979301)) (node (node (lf 112711552868493) (lf 136349106503696) (lf 112711552868493) (lf 112711552868493)) (lf 385069) (lf 6376005711) (lf 974965)) (node (node (lf 47830433718291) (lf 12215148598) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 122609976533143) (lf 909407)) (node (node (lf 120409073868947) (lf 12214730806) (lf 120409073868947) (lf 120409073868947)) (lf 16980074653) (lf 51133398294557) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 11342749829) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 82209907429028706310520840) (lf 126454038577176) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1417381) (lf 62128917192777) (lf 2056419)) (node (node (lf 118208171548823) (lf 1925155) (lf 118208171548823) (lf 118208171548823)) (lf 93694038668630720082395158) (lf 48934106505241) (lf 794689)) (node (node (lf 52229017165847) (lf 13423370312) (lf 52229017165847) (lf 52229017165847)) (lf 4362592311) (lf 139103322218701) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 14430150867) (lf 8121147479)) (node (node (lf 13745439023113) (lf 117659019165736) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558581) (lf 136903762043081) (lf 3252619)) (node (node (lf 53330676293663) (lf 16913031292) (lf 53330676293663) (lf 53330676293663)) (lf 12953575585) (lf 52232909938719) (lf 3244351))) (node (node (node (lf 110512261111943) (lf 9663963152) (lf 110512261111943) (lf 110512261111943)) (lf 57728185999397) (lf 1925339) (lf 1925347)) (node (node (lf 117110136283283) (lf 13087522846) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 119311307415701) (lf 136905775456473)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 6376104027) (lf 3178773)) (node (node (lf 123705863954585) (lf 136353669906516) (lf 123705863954585) (lf 123705863954585)) (lf 117111747322053) (lf 123710025212121) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 917611) (lf 1368227) (lf 1368227)) (lf 127007486189767) (lf 127558517031076)) (node (node (lf 25840603766799) (lf 10200834072) (lf 25840603766799) (lf 25840603766799)) (lf 876603) (lf 14966989007) (lf 974931)) (node (node (lf 47830433718279) (lf 1335363) (lf 47830433718279) (lf 47830433718279)) (lf 11363446580124630417428) (lf 9076770979996205891734) (lf 8255168575)) (node (node (lf 981886983818403986) (lf 13087801408) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953428125) (lf 68725987057693) (lf 3326245))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 99135164195684672269221896) (lf 1908841)) (node (node (lf 7674638256168252850316) (lf 136349643374616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 123709085573321) (lf 1859763)) (node (node (lf 100615985488019) (lf 1335408) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407757334) (lf 48933972287513) (lf 8389533793)) (node (node (lf 88521357615255) (lf 14362894422) (lf 88521357615255) (lf 88521357615255)) (lf 4228309023) (lf 121510330736797) (lf 3391797))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (lf 127005875364007) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 10469859356) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715618958) (lf 14430134419) (lf 974903)) (node (node (lf 31338296188937) (lf 15771959336) (lf 31338296188937) (lf 31338296188937)) (lf 35737953558569) (lf 123709622493337) (lf 3350935)) (node (node (lf 53328528777233) (lf 126457259802696) (lf 53328528777233) (lf 53328528777233)) (lf 565315) (lf 123710025195735) (lf 3260741))) (node (node (node (lf 92919001391241) (lf 100065222246416) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582308) (lf 6241755205) (lf 16980484301)) (node (node (lf 117108257235077) (lf 123155906297886) (lf 117108257235077) (lf 117108257235077)) (lf 797232803100295312) (lf 990909030104334484) (lf 136905708339416)) (node (node (lf 972865490711117960) (lf 136351522422836) (lf 972865490711117960) (lf 972865490711117960)) (lf 1532083) (lf 14967087323) (lf 3424537)) (node (node (lf 106113677893785) (lf 14362173526) (lf 106113677893785) (lf 106113677893785)) (lf 117111478853765) (lf 123709890961569) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 126458870415456) (lf 106113677861009) (lf 106113677861009)) (lf 7822338331541218279556) (lf 1013431976446263456)) (node (node (lf 7379454313395251101828) (lf 116557896908816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447385737) (lf 14832738501) (lf 7449927759)) (node (node (lf 6641530511650192507012) (lf 136350046027806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 103367511432038939215151174) (lf 16980599003)) (node (node (lf 10404368998033204142098) (lf 109963377180726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824091) (lf 14967070875) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 29139809902597) (lf 16913358972) (lf 29139809902597) (lf 29139809902597)) (lf 127008023044231) (lf 61029808365607)) (node (node (lf 113811198713999) (lf 105563317338136) (lf 113811198713999) (lf 113811198713999)) (lf 1532079) (lf 13893165199) (lf 811059)) (node (node (lf 47832446984199) (lf 14228414548) (lf 47832446984199) (lf 47832446984199)) (lf 11363716797751741415444) (lf 48934106603593) (lf 1024097)) (node (node (lf 88521223397525) (lf 126456722931776) (lf 88521223397525) (lf 88521223397525)) (lf 16980025501) (lf 123709890978005) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (lf 56628540153895) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 1008921229322191048) (lf 8121131061)) (node (node (lf 118209782145159) (lf 98967321215016) (lf 118209782145159) (lf 118209782145159)) (lf 135801968320663) (lf 123709622509781) (lf 8120967233)) (node (node (lf 8191210140627843072142) (lf 1925187) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372719) (lf 9298154428528259072156) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (lf 31338833174565) (lf 1679555) (lf 1117020816129196200)) (node (node (lf 46731190509573) (lf 10603487262) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672361) (lf 102762974726248130400632900) (lf 16712130775)) (node (node (lf 84628054252200188107210760) (lf 105565196386356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542185) (lf 123709622395033) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 138551887888456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1630403) (lf 122610245099679) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 7084274890716363292816) (lf 136354475212896) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 56630687899719) (lf 1892579)) (node (node (lf 24740957921293) (lf 9664552976) (lf 24740957921293) (lf 24740957921293)) (lf 1044928033423917192) (lf 15906480269) (lf 7584211025)) (node (node (lf 7822230220957885309060) (lf 12080021539) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170899) (lf 103367511432038939215052822) (lf 16980484317)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (lf 16980123835) (lf 1810525) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (lf 11611218085) (lf 8486466157489704943750) (lf 108203214782563847118569510)) (node (node (lf 927828394321764486) (lf 116558433779736) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288703013) (lf 53331750412361) (lf 2023651)) (node (node (lf 118207768879251) (lf 15033720928) (lf 118207768879251) (lf 118207768879251)) (lf 31339772698647) (lf 66526963769431) (lf 991297)) (node (node (lf 14832345237) (lf 136352327729216) (lf 14832345237) (lf 14832345237)) (lf 1135009372759752860) (lf 123709890928845) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 88859811120685952352403462) (lf 128106595147913) (lf 62129453998121)) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 6107603027) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107986125593821334) (lf 123709622509769) (lf 3187075)) (node (node (lf 18144022437905) (lf 16643981379) (lf 18144022437905) (lf 18144022437905)) (lf 105015642808479) (lf 53332690001951) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663433) (lf 1794255) (lf 1007723)) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 102762974726246480931749908) (lf 16577650871)) (node (node (lf 119307817394327) (lf 116560312827956) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119897) (lf 8265118743802991411352) (lf 3522833)) (node (node (lf 123705863954589) (lf 14227955796) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 53332690051105) (lf 3539273)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 15435956326) (lf 417827) (lf 417827)) (lf 56630687883271) (lf 15906414757)) (node (node (lf 918828892453732493) (lf 138548129792016) (lf 918828892453732493) (lf 918828892453732493)) (lf 483373) (lf 6375989319) (lf 958563)) (node (node (lf 30238650343447) (lf 12885426211) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 9076798002144061571270) (lf 909375)) (node (node (lf 837756402579759250) (lf 136351656640566) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953493677) (lf 53332555767885) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 57729259986953) (lf 9076870068535266394278)) (node (node (lf 82209907429036952849055752) (lf 10201423896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218149) (lf 53331750363153) (lf 2056403)) (node (node (lf 100615582834823) (lf 1335403) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730989123407855654) (lf 66526426882073) (lf 8389599345)) (node (node (lf 52231030448159) (lf 14227767363) (lf 52231030448159) (lf 52231030448159)) (lf 4228341815) (lf 123709890863261) (lf 3277107))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (lf 100616656707719) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 12819226767) (lf 14698586323) (lf 8121147447)) (node (node (lf 31337759301641) (lf 123156577386536) (lf 31337759301641) (lf 31337759301641)) (lf 31339772813353) (lf 136903762043033) (lf 3260675)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 12953460897) (lf 6376054863) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 10939924496) (lf 84122371432581) (lf 84122371432581)) (lf 57727112224777) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 99516339658901) (lf 109961766567966) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 990910679573217476) (lf 136905708339416)) (node (node (lf 972865490711134356) (lf 12080472116) (lf 972865490711134356) (lf 972865490711134356)) (lf 8254873627) (lf 8255152219) (lf 3211543)) (node (node (lf 106113677910161) (lf 138552693194836) (lf 106113677910161) (lf 106113677910161)) (lf 13758963909) (lf 123710025212113) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 1925232) (lf 1466531) (lf 1466531)) (lf 113812943986823) (lf 129757540286628)) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (lf 10994736881380318609442) (lf 16040730831) (lf 974899)) (node (node (lf 47832447000599) (lf 1597603) (lf 47832447000599) (lf 47832447000599)) (lf 11363716797751741530148) (lf 9076798002144061472918) (lf 7449862207)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 16980123821) (lf 68725718556749) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 99135754491495030974873608) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 138548666662936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 123709085573265) (lf 1728691)) (node (node (lf 118209782145171) (lf 16643981347) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730988573316399126) (lf 66526426865689) (lf 8389533761)) (node (node (lf 7010483411371519295630) (lf 15033172035) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228243487) (lf 139103053717661) (lf 3473717))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298439) (lf 745551) (lf 16712016073)) (node (node (lf 29139004497941) (lf 15771861020) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 8043744303020015894674) (lf 7986798679)) (node (node (lf 84626873552489231146975240) (lf 11275206696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558553) (lf 136903762026697) (lf 3416479)) (node (node (lf 53330676293661) (lf 13422649416) (lf 53330676293661) (lf 53330676293661)) (lf 581699) (lf 123710025195679) (lf 3293509))) (node (node (node (lf 110511187435657) (lf 105562780467216) (lf 110511187435657) (lf 110511187435657)) (lf 89464347790445215167578120) (lf 7315628109) (lf 16980484269)) (node (node (lf 117110136316053) (lf 126454441230366) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 990910679573102740) (lf 16712007896)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 1532059) (lf 16846135515) (lf 3473689)) (node (node (lf 123705863938201) (lf 15772336214) (lf 123705863938201) (lf 123705863938201)) (lf 13490495621) (lf 1013431976714764496) (lf 3391829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a229c453098d 0x2652263c40f0a5a 0x62517c98f0c7e 0xd42518c06f00ee) (w 0xd321a4c3490d66 0x13342854351861a 0x1cc03d80189467 0x143c34e8508946b)) (q (w 0x1de43b388070a13 0x173c298850f82ce 0x28de07283208d3b 0x201a51cc3010d9a) (w 0x28f63f38a3b90c6 0x103c32484410a12 0x18b4353833a947f 0x1d843b188310f9a))) (q (q (w 0x91c284880d101e 0x1d86371840f0c92 0x1de43b1c8630f89 0xc040b183391483) (w 0xcda522c0e51487 0x8a414f83bb0482 0x1d3c3aa87990f62 0x1b74002874d0ea6)) (q (w 0x47c2958162948f 0x69c06381969493 0x292e51d8778834f 0x14d40b38a4d8a16) (w 0x177c23b4a4f80ce 0x1aa42854a518bca 0x1adc27c4a538d3e 0xc0419c4a558e22)))) (q (q (q (w 0x149c2754a57824a 0x3ec00c4a59899a 0x218c4304a5b81de 0x4ac098801890c3) (w 0x297e092850c94bb 0x298626686e30a4e 0x146628c86b10a3d 0xc82531c5e10836)) (q (w 0xc440ce4a6581be 0x1c444bf4a678626 0x26841cd89f694d3 0x29b6356871094d7) (w 0x7ec4844a6f8df6 0x5ea538ca111362 0xf2c1564a7383ea 0x7cc0bd43c5878a))) (q (q (w 0x15ac2b489da94eb 0x283c2b389e494ef 0x15944594a7794ee 0x29e653b88bd115a) (w 0x13e23c3c85f0f0d 0x218c3fe4a7b81fe 0x7ec4d74a7d900e 0x23f253fca0f120e)) (q (w 0x5ec540c20b03e6 0x254c2ae89569507 0x141c53e84ec950b 0x2a1e26686c50a52) (w 0x21263b388490d55 0x1bda544c6650dfd 0x2a0c4d24a8b8cb2 0x82c0fa88f09507))))) (q (q (q (q (w 0x2032541c17b1506 0x2a3e4188a8d9086 0x1ffa548c7630f75 0x207640e8a9390be) (w 0x2a564a58661135d 0x22b454bc65f1179 0x2a6e33186189533 0x207a54ec35b0645)) (q (w 0xddc0c4481f9042 0x108428e41898af6 0x15ee2f1851a86ef 0x13da40ec81d0be5) (w 0x108c28c43f587ea 0x2a1e36a8a86953f 0x4a2550c1fd1181 0xbd415641298eee))) (q (q (w 0x2a8e0f581c08eef 0xc7254ec3011539 0x20fa18ec3270d36 0x27ca193c82b10c6) (w 0x1fe2552c97b01fe 0x118c553c7b31036 0x1b9c37d4aa9853e 0x2ab64f289d91557)) (q (w 0x62557c6e90df5 0x1a642784ab181ea 0x1d743da44e989d2 0x217c42944f1853e) (w 0x135427c47b58f7a 0x2ad6189834c9567 0x1ef255bc5bf09f1 0x274400c4ab990be)))) (q (q (q (w 0x20843e04abb9282 0xc8c55fc803157b 0x9441a44ac189da 0x200e41088029587) (w 0x2b164b9820b12cd 0x2b1e4fc820b1345 0x2b260ff81fd1349 0x23f2565c4bd08ed)) (q (w 0xa3a566c1ff03d6 0x11da567c21b043a 0x1462568c5af0b4e 0x218c4154ad38bc6) (w 0x2b5e383858c95ab 0x13b256cc7331451 0x1ecc14f4adb8d52 0x2b762c086028f67))) (q (q (w 0x2b7e0fe80f702f9 0x23d647488f50031 0x2b8609a8139025e 0x26e44938a5d11f1) (w 0x2454377834e95c7 0x62572c21d043e 0x2ac2573c137025a 0xfec27d4ab1820a)) (q (w 0x2bae242861895d3 0x1e92576c3b5066d 0x2042577c7bd10be 0x2bc63e785110eca) (w 0x1bf2579c3fb0c39 0x1aa41904af58abe 0x88c3de831c95ef 0x21543e4475f8ebe)))))) (q (q (q (q (q (w 0x2be639888ba8f93 0xee61dc83bf053d 0x1d4a57dc06910dd 0x2bf600287b1109e) (w 0x186430e82b70d01 0xe4c1d282ac95ff 0x8de11b832a9603 0x141a581c30d0655)) (q (w 0x2c1e36d8b058b9a 0x2c263ff885f0fd1 0xcda585c67d0c35 0x1b741aa8b0d8602) (w 0xe541d482ac961f 0xea63ae875a872b 0xab23adc30f01a5 0xd4419583cd056a))) (q (q (w 0x2084407475d861a 0xfca589c7cd1623 0x1fc458ac74f0fb6 0xc441564b1788c6) (w 0x2c3e1da8b0e9633 0x2c6e45283511145 0x1b0258ec2230c39 0x3a42754b1f8e0e)) (q (w 0x1be2590c6cd0b36 0x2c963198b238dca 0x141a593c73d1401 0x13aa594c4cd0dc6) (w 0x2c4c2844b2b899a 0x295e3718a56965b 0x2c4c19d4b2f86b2 0x47c18085091663)))) (q (q (q (w 0x1a7608c869c9667 0x1e0a3f6c8210fd9 0xe741e247838eca 0x232259ac1ed07b2) (w 0x1d4c0024b3781c2 0x29f458247538eaa 0x1d5626686db09d6 0x58a582c06502cd)) (q (w 0x2c641a64b398222 0x1eb258cc21d04ba 0x1d943e747ad8eca 0x2cee12a82ac8f9f) (w 0x2cf625a864f0885 0x3941ac83010645 0x1d963b287c2967f 0xa7a3e1cafd053d))) (q (q (w 0x1ac22047b18f62 0x1fd63fa846295fb 0xab25a0c38b0559 0x21021c8c3a30722) (w 0x217c3bd4b439086 0x39419147bd8f7a 0xef45224b458d9a 0x1faa5a3c6dd022e)) (q (w 0x2d263bf87eb9086 0xc5259bc0e5166d 0x2c242764315819e 0x1ac03388789697) (w 0x2d3e33f861a969b 0x2d4636e81170679 0x125a9ca930ef5 0x2d423a7c74f0e9a))))) (q (q (q (q (w 0x1cc45154b51877a 0x2d5e51d87ba96ab 0x1dfc5acc8430f51 0x1458a874c96b7) (w 0x2924525850c8e9b 0x2c5626686e3023e 0x58a5aecb310a19 0x2d125afc4eb16a6)) (q (w 0x25225b0c213042e 0x252a5b1c98106e2 0x2d8e5b1835f06c2 0x2c1a34ec1d30d39) (w 0x1a7c19a4b65899a 0x4644774335867a 0x2d9e398897a867b 0x26b25b4c7311401))) (q (q (w 0x2db639a8b6b8e62 0x1e625b7c3010675 0x1b8c5994b7190b6 0x2dce01780189667) (w 0x625bac4050c39 0xe041d64b778072 0x1f1419d43ad8576 0x2af419047678ece)) (q (w 0x2de634a8abd8f02 0x13fa5bdc2f70179 0xfec27b4b7d880a 0x2e060c580d296ff) (w 0x2e0e366859b0ea9 0x2e0a5c2c4df0d81 0x218c3d14b8381d2 0x1bda3e2c7c5170f)))) (q (q (q (w 0x1b8c5ae4b898ad6 0x2e2e3e7833e96bb 0xe261c483870d81 0x14325c6c08102f9) (w 0x2c4e371833f1626 0x71c0e2812b0339 0x2e461cb8b40971f 0x137a5c9c23b0655)) (q (w 0x7243024b95819a 0x2e665488320972f 0x1bf2599c3591665 0x76458a4b9b8ad2) (w 0x2c25cec52b01c2 0x8dc5a040b185a6 0xa0c5ad8168846f 0x2c525a0c06b0c9e))) (q (q (w 0x1ac1414b158a56 0x197c37f4b9f8c9e 0x23b25d1c5651743 0x44408c83490792) (w 0xbdc1be82ac974b 0xdf61ec834b05e6 0x1a8631486a10e41 0x2ea62ed8ba78d06)) (q (w 0xdf41d883c911da 0x110c25c887b041a 0x20843f388671066 0x202c407886310aa) (w 0x25ec5d2850d100e 0x25bc36f84cd081e 0x148c2a8855b12e2 0x25b4324806b0df6))))))) (q (q (q (q (q (q (w 0x24444bc896712ea 0x1b025d2c6e906d6 0x11d433a89c9172a 0x440a54b958cee) (w 0x2e545c88bab802a 0xf1c37d85510ab6 0x2eb618686e90792 0x58401581c90181)) (q (w 0xae406a80c50212 0x8e458183910566 0x23c2060c11102a2 0xec41e68ba99752) (w 0x3041564baf8dbe 0x3041e78ba88183 0x26b425c887f175e 0x219c4198443095a))) (q (q (w 0x215441087790fce 0x201c405880f10c6 0x1b7c266840f0a1a 0x15442ad89a31342) (w 0x44437486fb0a46 0x267c4d589190762 0x103c2ed85088183 0x1a943144ba98a6a)) (q (w 0x3025d8c50d175f 0x269c4cf864900d6 0xc341a7834b175a 0x2e8c0a886e9174a) (w 0x2ed639289949767 0x2ede1ec82f31721 0x3845dcc5a314b1 0x1bec35884f69777)))) (q (q (q (w 0x2aaa5dec55b0b62 0xe6c4cc4bbf8aa2 0x5825e1cbb51783 0x12e42214bc59496) (w 0x1de406a8160978f 0x201c1f6886309f6 0x72c2ed8ba9147e 0x2f2629a806b0232)) (q (w 0x2ecc4b28bc316c5 0x2ece1b0836b04ca 0x11dc0ce80ad0389 0x13f42d785a70bea) (w 0xe4153839909f6 0x7ec558832b046e 0x1c9451442378032 0xe6c5e6ca2d1797))) (q (q (w 0x2f462d184ea979f 0x26ba5e9c3c71721 0x6145544bd5979e 0x169c56541858306) (w 0xfec27b84570b5e 0xb3c2554acb8ab2 0x17f423b83d9059a 0x13f42d785a70bea)) (q (w 0x58422180d5095a 0xfb443187790fce 0x2ea45e48a3f100e 0x1ac3248535081e) (w 0x12ae2ed81cb0232 0x23c2318aa70771 0x2f544be43b98122 0x17d61ba8bb306d6))))) (q (q (q (q (w 0xd2a553cb5302c1 0xc343768bb397a6 0x25044d7897d132e 0x2eb41a54bc99446) (w 0x2f5e2ad86fa97ab 0x1b94329860f0c71 0xcac187814c97b3 0x1c0a5414d9606)) (q (w 0x2c242224bdb8012 0x38455384ec97bb 0x2efc4c54bdf8396 0xc345ea834e97c3) (w 0x17d45ec8bc897ab 0x17d61b0837506d6 0x5825e4cbbf12e1 0x72c07088430efe))) (q (q (w 0xe6413f88d70f52 0x52c062814d0446 0x2f8e088815111f6 0x7ec1ec82c91721) (w 0x8fc028834317c6 0x18f429189ff043a 0x1ac2ad89e90df2 0x1ba437d856513b2)) (q (w 0xb445c84be3977e 0x2f8c5f3c35117cb 0x1ba410e8bbf13fe 0x2f8c5df89a297c7) (w 0x2fa62fa836b1792 0x4fc5f5c23b1575 0x2e4412d82d1069a 0xc34511821d0656)))) (q (q (q (w 0x2dc43d74bed8dde 0x60c158829f0456 0x1eac0d281a304fe 0x1e0442a88210f12) (w 0x192429e81610efa 0x145a14fc1cb00d6 0x11dc158c4db0bba 0x153c22b84bd0982)) (q (w 0x514483829f13ca 0x168c1a68a190222 0x28b415f82d104ba 0x27d4471839b1722) (w 0x414080802b006e 0x288410e823f0036 0xc3449f89d11446 0x25f45f680d50dde))) (q (q (w 0x4fc26e851c853f 0x8745f3477d8dde 0x2aea3d7c6ef1446 0x1ebc0288b71827e) (w 0x26bc501897d053e 0x17d41ba836b17d2 0xdac5f2897c853f 0x1ebe1ba8a23043a)) (q (w 0x28cc1ec85db14fd 0x1b7c3ff885f1012 0x3842d18a1909d6 0x238c164825d0d92) (w 0xe6c1cc8b91145a 0x8742f684cd0a56 0xd3408889af1446 0x12ac4f24be5861a)))))) (q (q (q (q (q (w 0x20c26c8acb17cf 0x29fc1068bdb0296 0x54413285ed03f6 0x26bc4e88a230a02) (w 0xb2412e8a1907b2 0x27d41cc8b9111c6 0x8741a6805117ca 0x2b2e18689af1446)) (q (w 0x13ec483855917cd 0x288c0048039046e 0x2ac41cc88e30656 0x156427c423793a2) (w 0x66c25585a713ca 0xa9c4e88a23120e 0x7ec1ec44ab91c6 0x8dc55d80d30956))) (q (q (w 0x98c55882c90732 0x28644e8821d04ca 0x12ae5c38806846f 0x8dc558c25b1721) (w 0x8de1868a23043a 0x13aa558c21d1561 0x28ca5f2ca3314fa 0x29fc08c8be78bb6)) (q (w 0x1ffc42f880907b2 0x1b2407085a309d6 0xe6c1cc8a2d11c6 0x14ac55882630592) (w 0x1bb411b89f5099a 0x2b2c35886cf068e 0x288c4d7897d0f5e 0xdd41b582650bda)))) (q (q (q (w 0x8de14f85f5043a 0xd1e03580651109 0x28cc07085db1181 0x2ea44f647af8db6) (w 0x1ebe3d788f913ae 0x582558c6c91775 0x210c3bf880d0f5e 0x88c1a3827f0f52)) (q (w 0x4440a580c5029a 0xe640e481fb041a 0xb4412e83d9069a 0x140411f81510592) (w 0x148c37c863d061a 0x1ba437d85650ab6 0xe6c5138b90829b 0x53432982628f53))) (q (q (w 0x1ba437c821d04ca 0x11d433a8b84829b 0x4c12d8b910cee 0x1bec2ad814d001e) (w 0x1ba4280821d061a 0x18bc4108832829b 0x2ea434187af901e 0x1b7c1e488ed0232)) (q (w 0x4645ef4acb881e 0x7ec1f686c911da 0x23241ec861f12fe 0xe7415982bb073e) (w 0x1af418882ad056a 0x1ac4bd8acb069a 0x15944b7896d099a 0x1bec31e85230ab6))))) (q (q (q (q (w 0x1ba410e823f0df2 0x97c4ba805112f2 0x194c37c4b8586d6 0xe341ce82ac9753) (w 0x2eee3748ba8873b 0x2e1410e826504c6 0x2cdc5e24b85829a 0x156c2ed896f1466)) (q (w 0x46403286fb0a46 0x83436f88ed10f6 0x25d40e4820503f6 0xb24168825d07b2) (w 0x534374836b170a 0x25b4565897a970b 0x1be437d863d0aca 0x25ea565c6e906d6))) (q (q (w 0x1a0c3174bdf8e4a 0x2fb632f899e97d3 0x44413f84ab0a19 0xd444d3806b081e) (w 0x1594168825d133e 0x1be437d82ad0c7a 0x87411f8393074a 0x14ac26689ab0dd2)) (q (w 0x2fc639289b097df 0xdac5c2896717de 0x1c9458089b097df 0x2fce4d5821d04ba) (w 0x2fd63178a8f0a19 0x267c1a8840f0222 0x1bec156856505a2 0x87411f8393074a)))) (q (q (q (w 0x2fc41c9c9ab0dd2 0x9d45f989a70d06 0xdac5c2896717de 0x2e144d6852b099a) (w 0xe965d489a684eb 0x2e1437482750dbe 0x9d45eb89a084eb 0xa7c11b86e9170a)) (q (w 0x2f0c4b242378bea 0x9945b1836b04eb 0x1b945d4429f86c2 0x8de11b829e8beb) (w 0x2f8a14fc6e917a9 0x5360a8829f029a 0x2d262218b4902c1 0x9d61b5836104e9))) (q (q (w 0xd3a5eac65f130d 0x1a3202ac05300aa 0x1a943164be3894a 0x2fde3218a2897df) (w 0xdd413a814d1795 0x2fee1cd8a2c97f3 0xdd413a814d17f2 0x288c5e98348829b)) (q (w 0x2ff62b286fa97f3 0x2ff45e48b851749 0x5344be82750dd2 0x9d25c2c37506d6) (w 0xdac0a6897d1776 0x18da0a6cb8506ea 0x129432982758c1e 0x1541f384310852)))))))) (q (q (q (q (q (q (q (w 0x1ba41b58967061a 0x9945b18375135e 0x15945454b858a02 0x2a2c5c2899e9517) (w 0x2d8c1ba89af0dd2 0x154437e4b8584ca 0x2e144d18653174b 0x26bc1328b630dd2)) (q (w 0x18cc37c4b8586ea 0xdd44d786e9170a 0x8dc132814d16c6 0x15442b2842c97ff) (w 0x1545ff86fb07ce 0x259c5b186e9061a 0xdd411b814d135e 0x6720a6c26506d6))) (q (q (w 0x103c5f642378b02 0x296453e850c885b 0x133436f840f0a4e 0x2ffe2b486fa97db) (w 0x1c82600c14d114e 0x176c4d688670d06 0x23c43808855077a 0x9fc52e89b10f4e)) (q (w 0x15c111802d074e 0x3dc0be81770656 0x15a448c899d03fe 0xcaa3d3c2470c7a) (w 0x300e07d817d005a 0x1442602c1f514ba 0x1f2c406833f0d52 0x1c84351833e980f)))) (q (q (q (w 0x215442188670f96 0x18ba417c82f1062 0x26b4341882f085a 0x23c41de842d8bb6) (w 0x24644ce8111180a 0x10b2604c63d0ad2 0x10b631e83bd024a 0x1f9c22184b91359)) (q (w 0x8da605c99f0c7a 0x180c0e381c10706 0x218c40385070b92 0x1334293840f1816) (w 0x1244d0899f10fe 0x3bc07f807300de 0x29cc0bb805714b6 0x302421688f103ea))) (q (q (w 0x91c1ab89670f4e 0x1b9c37489a31302 0x267460086b30d9e 0x229c2b489a71232) (w 0x12452d41c1829a 0x15a40e086fe8093 0x22fa0e0c14d114e 0x18b211bc39b0e4a)) (q (w 0x203c35388211066 0x8de11b88ba885b 0x1ba445283571146 0x1bfc37c85690f4f) (w 0xf641e3839c9803 0x30360888bec9817 0x22641e385a306a2 0xe645c880d5117e))))) (q (q (q (q (w 0x22e444f8b030736 0x1a0c3d78506981f 0x1b7c1e4889b0bb6 0x21bc10686048f5f) (w 0x12b425c858f0b92 0x203422184eb0a0e 0x218c42187e70ffa 0x2fa4266882b1062)) (q (w 0x9cc60788a30636 0x103c291822304ce 0x1b7c2f686f114f2 0x156c4578bbf1162) (w 0xbdc15642678df6 0x21bc10683d90592 0x1e8c188827f00d2 0x444431834d0692))) (q (q (w 0x1a0c3178bf51056 0x148c45c889f0f5e 0xdf213fc6df081e 0x110c25c886f041a) (w 0x143440388630fce 0x22e444f83490222 0x219c4198ba68637 0x202c40788551042)) (q (w 0xf2444d85db0a0e 0xc6a1bec6df0762 0x2c6a18dc23f04e2 0x2fd413381110d9a) (w 0xdf4341831b04fe 0x300431e832d1176 0x1bc453c840f0a46 0x22c426686df0bda)))) (q (q (q (w 0x1bec2ad88af177e 0x2e4416681c684cf 0x7ec59483d90b92 0x494421889b101a) (w 0x18bc5fa88310222 0x133436f88b9113e 0xc6e39288ba84ff 0x1a0c45d437d917e)) (q (w 0x148c31e827f0f5f 0x17b43788a79081e 0x9fe123855b115e 0x1b7c286842d1625) (w 0x203e1cb83c4885b 0xec421681251136 0x91c1ab88a304fe 0x103c2668267114a))) (q (q (w 0x156c53c88b1115e 0x17b437d8bbf0a46 0x227c600863d0de2 0x1ebc31742679172) (w 0x176c603427f8c7a 0x99a3d7c3bd024a 0x197c4f342678f4e 0x6fc2ef819c8f4f)) (q (w 0xf6407782cd038e 0xe6c39287a6837f 0x16d4260860890cf 0xb345288b8e9627) (w 0xab410583c507b2 0x219c32f896c859b 0x2c6e32f89e290cf 0xcaa5c7c40f10ce)))))) (q (q (q (q (q (w 0x28125d3c4fb0c2a 0x25c450087250736 0x30041ab86e7171e 0x103c5ea4b8f829a) (w 0x5346008b8f1316 0x181a5c7c6e90dce 0x110c28384ad0b92 0x217c02b87e91012)) (q (w 0x296408887ff02f6 0x133436680e917da 0xe6c4b24c078a4e 0x16e44c488cb180e) (w 0x163c10585690b62 0x303e3928998980f 0x262c367863d180e 0x265432f89870dce))) (q (q (w 0x20342834c078dd2 0x262442184cd0a4e 0x18443498bbd1082 0x1c944cc8a6f0cf2) (w 0x180c30485c9095a 0x261c4ca8683180e 0x300431e898b0cbe 0x534133820b0ad2)) (q (w 0x2e3c37486e70d9e 0x149c5944c078382 0x2814535886790ce 0x15a45348a6f14f6) (w 0x203437386b10d5a 0x1a0c31788311086 0x71a534c63d0d9e 0x203c53a81770092)))) (q (q (q (w 0x27543d78909180a 0x28144bf8945144e 0x219c4b740498416 0x1242d8839b1792) (w 0x1acc2b48a690bee 0x20c4421880d0dce 0x20fc25686930cf2 0x1a0c317882b10c6)) (q (w 0x23b2433c63d0d9e 0x25e45e482cd0f5e 0xe7c1c7891112d6 0x120c2dc85a90736) (w 0x219c2e486030092 0x1b9c359820b0ad2 0x1a0c31788311086 0x23b2024c63d0d9e))) (q (q (w 0xe6c4b5897914a2 0x18bc41888430f5e 0xb3631e86cf0d06 0x16d4166839b12e1) (w 0xca430f42cd8dce 0x29440bb848d090e 0x27543d78909180a 0x28144bf8945144e)) (q (w 0x1243038609059a 0x1a0c31788311086 0x1abc10585690c7a 0x12637386cf0d66) (w 0x20c2166c39b12f5 0xb3451548679086 0x168c5f640498092 0x1a94578833e94a3))))) (q (q (q (q (w 0x210c418862d0d4e 0x4942ed87af077a 0x1b9c367863d1402 0x6fc5c8433f848e) (w 0x203c0bb83990716 0x287c4e68905180a 0x15a4359833f0416 0x1c9449e41bf8e4a)) (q (w 0x1245ef81bf067f 0x2e3c603824706ae 0x7040a682671802 0x6fe2f186068093) (w 0x180a407c13b15c9 0x20aa534c5dd0b56 0x14542174a6b970e 0x119c1fc800708ae))) (q (q (w 0x6bc2e3810d08ca 0x5ec0be857d018a 0x131403f86070c12 0x26c04e87c2835f) (w 0x6e40dd81830302 0x12437d409b839a 0x7040a682670ad2 0x2763928a168093)) (q (w 0xe6c4ba8357131d 0x27450d86fb0dd2 0x70402488b50ad2 0x176c4844049829a) (w 0x2afc2774183940a 0x70632986fe8377 0x99e0bd802b02ed 0x5ec0bb80ef1461)))) (q (q (q (w 0x15a40e043f98412 0xf622e3c0490a2b 0x2e441e28ae58592 0x28c16e4af1872e) (w 0x2bc41e282f3170f 0xd2a578c3971722 0x17d40244b8f84ba 0x30065f7850c8093)) (q (w 0x228c1cd8723117d 0x2142602c8bd06da 0x3345bb4c079476 0x625bbc4f909fe) (w 0x146c28f80c900aa 0x53460288a68193 0x1c8c511451f8092 0xf641648b910f52))) (q (q (w 0x2dcc27d4c058416 0x2e425b9c6bf061e 0x304e1688c119446 0x265260ac7371329) (w 0x1c8c3d44c178e56 0x280420789e29833 0xb4460c8c129837 0xf1c60c4c05980a)) (q (w 0x304c1e38c109827 0x2b9c39189d49823 0xe6c5f583490476 0x4dc0b5812d0656) (w 0x30141868c110692 0xd8c60a899897d7 0x30545e04c11979a 0xe6c6084c1986c6))))))) (q (q (q (q (q (q (w 0x28b25f5cbeb1823 0x3fc27d4c1d8e4a 0x1c8c1cd89d4983f 0x300c609834915ce) (w 0x2fea609c20b061a 0xf440248bc106c6 0x2fee25c84449783 0x30861e880491795)) (q (w 0xf62611c6bd0655 0x135460f4c25859e 0xea61d48004984f 0x68c0d2808f0309) (w 0xd8c60a408f839a 0xd2a0c2cbc11842 0x2fe25e0c3c715ca 0x296c573817b009a))) (q (q (w 0x296e4e8820b01f6 0x296c0bb8c0315cd 0x2fac4e8830d0416 0x296e0c283d10092) (w 0xf440248c051825 0x1245f58a5b030a 0x2abc511418587a2 0xe2c1cb83c7055a)) (q (w 0x296e16f820b07b2 0x288c5e9cbd307b1 0xb7c1058a5b0ad2 0x1c8c5134a5b830a) (w 0x2fae1058bd30736 0x28c45fcc2ed1111 0x2faa602c9bd1402 0x296e52d818505be)))) (q (q (q (w 0x1dc5f5c2ed1129 0x4bc5df8abb1452 0x149c2164c138096 0x280460d89e3099a) (w 0x27ca60ac725132a 0x305660a8c218e4a 0x3052614c40f0859 0x1b9404e8c158cbe)) (q (w 0x2f2c37f8c2b8df6 0xf6460981110762 0xb7c13d826d14b6 0x304e0c2820b02fa) (w 0x26423b84bf0179 0x22545bb85af0b4e 0xbb416b8c030656 0x27445148b9116e6))) (q (q (w 0xe5c1cc83d91446 0x82c0be804b05be 0x1ac43598ba696e7 0x304c5b986ff0df6) (w 0x2efc6154b73830a 0x2dcc07f8bcb0dfe 0x296c136827b0222 0xb7c10583d90762)) (q (w 0xfe45f54b73830a 0x220a5bbc9d11452 0x28d403f8b1b05da 0x4944824b1b8862) (w 0x30543928ba7932a 0x101c30f4beb81fe 0xf1423586711392 0x1b9404e8b1b17d6))))) (q (q (q (q (w 0x2efc37d8c050d5e 0x3fc1948b770dfe 0x5dc0bd826701de 0x296c136827b16e6) (w 0x82c1ec83b1072e 0x18ba194c18505be 0x1a0c3d3882f081e 0x60c50d81251456)) (q (w 0x281436786e51212 0x1bfc5df86fb078a 0xca44cc8a2d144e 0xf641cd83970762) (w 0x9b413d82df0416 0x30420c2ca5b030a 0x306452d81850ad2 0xb541a5418594b6))) (q (q (w 0xd44168834e8653 0x2b644d747a7861a 0xd424e4c185105f 0x1c8c4d84a5b8dda) (w 0x2dce39589ac9637 0x27264e4818506e6 0x302215ac2b50655 0x268c4d3898104da)) (q (w 0x1c0a74b778b8e 0x1ccc4ca4beb8012 0x2ddc604c35d180b 0x1acc5df86ff030a) (w 0x1bec37486e50d9e 0xbb44d64b779392 0xfe4609c87f1823 0x27240c2899d0b8e)))) (q (q (q (w 0x2d2c22043f996ee 0x1ba460483f896ef 0x224a1fcc9c90df6 0x2e4a4e4c2eb05d2) (w 0xb4c0e34c0981f6 0xd2260ac3cf0692 0x2dcc4d74c198592 0x6141fc85691857)) (q (w 0xdcc2b48ad8830b 0x22ea0c2c3f9030a 0x8341fcc86f05da 0x22e416f8bd3185b) (w 0xdd41b188a7114a 0x2f62617c1850a3e 0x2abc4d74b85970a 0x1a0c1c94c31985e))) (q (q (w 0x1b6c2668bf3134e 0x2e1406089a68727 0x1ba418683930696 0x1a0c2078bf48183) (w 0x3045f843938db6 0x147c13d8279135a 0x15942918185114e 0x15444d1855b1342)) (q (w 0x30661789af1862 0x176c4188a8d1465 0x103c44d88af04fe 0x148c2ad8a790db2) (w 0x1be445a81fb1162 0x9745e98bbf0df6 0x22f45c8829f0dd2 0x2f3a13fc5ed1172)))))) (q (q (q (q (q (w 0x2a3661780c1155e 0x2e1644b82ed1455 0x23844f180e114a1 0xe4c4424a518d92) (w 0x29462668a5105da 0x2f4e50b82ed1119 0x2fc644382ed13e5 0x2fc45288bf91401)) (q (w 0x2e4412e8b8517a6 0x2eb41ec8b95041a 0x1ba42a8855b0aca 0x2a342918bcf053e) (w 0xb7c1cd839904fe 0x61428f826d04f6 0x304088830d185e 0x9fe39289ac8183))) (q (q (w 0x1ba43d38b011362 0x30461789af1356 0x294629a89e4853f 0x72c0708119154d) (w 0x27c44f089031562 0x1ea445c88df13fe 0x15941e483991722 0xd443d385230ab6)) (q (w 0x2f3c3748aaf177e 0x147c13c80c1053e 0x229a060cc2f030a 0xf141ec427996c6) (w 0xd845e1429f83f6 0x9940608279046e 0x194c45a40c1830a 0x3c0038108846f)))) (q (q (q (w 0x9e6028834a8213 0xdc428fc7331175 0x28ca060c1850182 0x12e443741858a4e) (w 0x14a42668bd0951b 0xcb440746c38d86 0x2a9e3918944901f 0x2512558c569155d)) (q (w 0x30448c839b067e 0x227c5588914867f 0xdc41ae8b959282 0x306060833f06e6) (w 0x25ea19fc5b109f1 0x3041b683738e56 0x2f0e39b897a975b 0x17243014bcf92fe))) (q (q (w 0x2fe6026801897e7 0x30be1cf838f0559 0xc4c28e804f0031 0x2fe2618c6ef0d7e) (w 0x2dea5fcc17b04ce 0x108404380950986 0x1df413184770162 0x1342ee85e1055a)) (q (w 0xf241e183c717f2 0x30c41a6834f0192 0x4ec0bb817b04ce 0x286204ac6ef0aa6) (w 0x110c204840f0c76 0x12e440388630fce 0x1ec4f28527030a 0x1c5c34940b180ae))))) (q (q (q (q (w 0x1c443048679095a 0x13ac112858f0136 0x1ff441f878d064a 0x202c43188550f76) (w 0x13343668a33100e 0x32607485db0db6 0x89405b83b90135 0x1444192841504e6)) (q (w 0x20343c787bf0ede 0x211c2b988430fb2 0x127434985eb1082 0x1c3c3018609095a) (w 0x2864341861f0cf2 0x1b6c26686cd0a02 0x28a40e680e90bb6 0xd9c4d783a111c6))) (q (q (w 0x24fc060897d120e 0x26e5168a21139e 0x182430385a90bd5 0x18ec31b844b083a) (w 0x32429389e50136 0x28840be8035006e 0x1404105893f139e 0x28b41d088e30036)) (q (w 0x3044be8367135e 0x241c2ed8a290162 0xfb401d40c98db6 0xc94222808d0446) (w 0x1db43dd87e7016e 0x1a425c880710c6 0x148c53b816b1466 0x22540e680b10192)))) (q (q (q (w 0xb7c16782f31452 0xbfc35c86bd0682 0xf1c5e080e907b2 0x28b41d08c2f11c6) (w 0x26bc1058a230bda 0x2744573811106ce 0x1b6c060897d0d9a 0x2eb409989070bb6)) (q (w 0x2c60748bd0811b 0xa9c1d740c98d9a 0x29f406442738542 0x232150c4cd1466) (w 0x2862046cbad1796 0xb3c51486370c86 0x2f041ec86bd0682 0x1a02153c63d078e))) (q (q (w 0x188422e82bb090a 0x28d40be8035006e 0xa84291852713ca 0xe7461788e3145a) (w 0x288c046863d054e 0x25f41b389af0416 0x2b9c09681110182 0x241c2ed86db13a2)) (q (w 0x18d2046cbad0266 0x16c45e642a18c1e 0x3f40be802f09fe 0x2b9c04689f50aba) (w 0xd9c4d7820b13a2 0x2365d680c112fa 0xa9e1e38c1907b1 0xb3e1538c2f1799))))))))) (q (q (q (q (q (q (q (q (w 0x26bc511820b011a 0x2eb4060897d06ce 0xd062668be4811b 0x10541dc8271016d) (w 0x20ac28887210c56 0x218c40688690ede 0x20fc2b988430fb2 0x1a4c23b8841108e)) (q (w 0x180c30484ad093a 0x1a8c35386790e1e 0xd401b809b0c3e 0x288451a8b1302fa) (w 0x24fc4e789d11446 0x25f41b389af0416 0x13342ed801b0182 0x28a43418643145a))) (q (q (w 0x26e48381cd1432 0x12e40348a3d0885 0x2794293840f030a 0x28a444a86430136) (w 0x288c5168c2f05e6 0x3044be8367135e 0xb7c48385db1432 0xbf40d789e48137)) (q (w 0x1c2c2d1827317da 0x99447180e90136 0x1bb450c86cf0d5e 0x2b9c09681330222) (w 0x82c1ec82b313a2 0x2341a28367135e 0x2eb44be86cd09c2 0xe845e6409b8182)))) (q (q (q (w 0x25f41b389af0136 0x13ea04dcbad0182 0x3f40be80b7805e 0x26c4fa41cd8d62) (w 0x82c4e88ae7039a 0x3044be8367135e 0xb3a04dcbad011a 0x26bc105809b1446)) (q (w 0x2eb4060897d06ce 0x9c620785068137 0x28a444a8069178d 0x2c4516427385e6) (w 0x9cc1ce8c2f11c6 0x201c43187e70ffa 0x4441a2850d07b2 0x103c32486cf1446))) (q (q (w 0x133436686ed1432 0x9ce1e483488163 0x176c3178907047e 0x202441685070e2a) (w 0x28b406487ff10be 0x288c1ce8c2f11c6 0x2c415384cd081e 0x1bb450c86490d9e)) (q (w 0x148c2ae8a7713ea 0x82c2f6808d0136 0x3044be8367135e 0x254501408d975a) (w 0xd9c4d7820b011a 0x99451189d112fa 0x2365588bad0182 0x28c204ac7d90f25))))) (q (q (q (q (w 0x26e0bb817b01e2 0x2c64be836312c9 0x2c41b68357132d 0x2fc16b8c2e8163) (w 0x196403f84c5035e 0x6be2b486ff07b2 0x23b44ba81250725 0xe7c37d829f0dca)) (q (w 0x1c944bf42cf92f2 0x6bc4b68527059e 0xb7c4bc84e1099a 0x25ec176887b12ce) (w 0x17b4562827b04da 0x25941ae85c70ad2 0xb3e060808d0162 0x181c05f84a915a1))) (q (q (w 0x1fe03f84c50c12 0x1ebc4768a5d0135 0x103c31788311086 0x25d4341807f12da) (w 0x25bc37d86e5039a 0x25ec176887b059e 0x25e44b585690dc6 0x9ec16f85ed158a)) (q (w 0x25941ae85c704da 0x2f24060808d0162 0x1fe060808d0162 0x141c04dc58f17e5) (w 0x3543fe880d14b2 0x20c40bb88631086 0xe4c31781111056 0x1b944c78683081e)))) (q (q (q (w 0x261c29386fb0d9e 0x138426686cd035e 0x9b413d89930ad2 0x21f44c0820b05be) (w 0xd9c2e3899505da 0xd5c04680c10162 0x184438841af80fe 0xb3e2d88bbd04f7)) (q (w 0x262437d86ad181e 0x26542b486ff035e 0xd5c04680c10162 0x1fc1ab8be100fe) (w 0x1fe060808d0162 0x236451837512f9 0x2341b6836b1179 0x21ec176897a811b))) (q (q (w 0xdc44b3814d041a 0x2b2c4ba40b18182 0xd844b283d91776 0x259c0a6826d05be) (w 0x1fc04688a306e2 0x1fc45180b10182 0x1fc0468bc90182 0x30b402440b18182)) (q (w 0x3040468367114e 0x53603f80b106d6 0xf641e38c2f06f9 0x12416f88b9029a) (w 0xd9c4538357114a 0x1fc1b580c1011a 0xd5c5ca40498162 0x124488836d06d6)))))) (q (q (q (q (q (w 0x1d1451540498182 0x185c195407f8e76 0x29ec27f8a550d7e 0x2c607f855d0b62) (w 0x306328864d13c5 0x53648481251331 0x6be38886b50c3d 0x9b647f8125131d)) (q (w 0xbf6186830f029d 0x1a2a1a2c6770e11 0xf9c217437d8ce6 0xee61f3842a875f) (w 0x137a20ec3e70851 0xf94203442987d2 0x10ae2a78a62880f 0x98a130c21d04c1))) (q (q (w 0x19cc3464263843a 0x137e3388680885f 0xd4211ec21b0479 0xe1c18a45738dd2) (w 0xe1e37486f8862b 0x309a1d6c70d0759 0x19cc5f145c78a9a 0x1886334867a8c2f)) (q (w 0x93a126c2150499 0x85c185424f842a 0xfce1ee83f28617 0x1a2220cc3df0831) (w 0x19b4306467b8cd6 0x8a610982288c1b 0x28e2115c2130455 0x1b1c54e468186b2)))) (q (q (q (w 0x1a2e3668b3e8d13 0x2a2a346c52516c9 0x1b7c26346a38dca 0x1c2636e8aec898f) (w 0x1eba39dc6c917a1 0x14943aa476d8dba 0x1df61ac8b468eab 0x29123c6c6ed1631)) (q (w 0x1b7c5fa478f86b2 0x1a8636c86a08f27 0x2bc21c9c6410725 0x1e9c3ae47af83ee) (w 0x1ffe1098a468ebb 0x123acc7590009 0x1d5c00247518ea2 0x1d5e3b880c2800b))) (q (q (w 0xc2a061c7730185 0x1ee418547718f6e 0xde63e883788617 0x118a3b9c7f108c5) (w 0x1fdc23147b78fe6 0x1f463fc84628f73 0x1832231c7fb08c5 0x20a430647f1904a)) (q (w 0x1836413860c8fe7 0x1aaa3fbc84b0d55 0x218c3ab46ab909a 0xde643183788eaf) (w 0x1e023fbc85f0fed 0x20843c847819042 0x1e2e3ec878a8f23 0x30a3b7c7d90edd))))) (q (q (q (q (w 0x216c3b940c38fb2 0x1d4642e87508ee7 0x1f8a3dbc85d0f6d 0x213c3f847d9909e) (w 0x1f7641d87dc8fc7 0x1ee2002c83b0009 0x206c3ef47b99076 0x1d6640d87588fbf)) (q (w 0x1e723e8c81b0fa1 0x11b400c479d8fae 0xfa61f4801888db 0x621f2c3e50031) (w 0xf6c00c47d79236 0xf9e1f3801887b7 0x621f5c3eb0031 0x11cc00c446788ce))) (q (q (w 0x1fc64a7801888e7 0x623fcc9b50031 0x267400c47fb9372 0x202e4ea8018900f) (w 0x6240dc9cd0031 0x261400c4821937a 0x209e4e28018904b 0x62414c8ab0031)) (q (w 0x25ac00c482b9382 0x20ee44180189063 0x11da00cc8d10031 0x247c23b4017802e) (w 0x3600684769083 0x2102009c01308ed 0x87c18a44779272 0x1f5e10887d6862b)))) (q (q (q (w 0xfaa1edc91d07b5 0x8643f943eb8442 0x183610c860c8fe7 0x1fc23f1c2190fc5) (w 0x248c3fc47f1921a 0x1fee49387fa8ff3 0x202a403c919100d 0x24f440d480b928a)) (q (w 0x208649588209037 0x209a412c9151049 0x227c41448279266 0x20ae497882a9053) (w 0x20ea418c9111061 0x231400c483b90ee 0x1e363c683488033 0x1f0a420c5251705))) (q (q (w 0x89c421c3050606 0x2aea425c31d0642 0x288c0068013002e 0x4dc0968aba909b) (w 0xecc0928338909f 0x216e376863890ab 0x1f3c19c485d84b2 0xef41ad8a5690bf)) (q (w 0x1ed63da832090c7 0x21a6119830f0655 0x21de4b6840f12e9 0x142426984110ea5) (w 0x1a0c4ba48838a16 0x14a451948ab92f6 0x13641f248d18daa 0x247e27f8a7b1237))))))) (q (q (q (q (q (q (w 0x1d5e18281810ead 0x24e61808b9914ad 0xf624a7c3b306aa 0x30bc179896b878e) (w 0xb2c16b80b8930b 0x5a45a984e8933b 0x26e62cd80e1136b 0x2ae45498adb0641)) (q (w 0x1b9c2a586fa937b 0x90c12487c29383 0xbdc17982ac8f87 0x44e089875285ef) (w 0x9f24e2c6b70a39 0x22524e6c2150426 0x27464a08a2305ee 0x20e63e888390c41))) (q (q (w 0xd324eac3090671 0x28d60a28a318792 0x2ce251cc6ef061a 0x122c04c4a3d8392) (w 0x2916123862c8917 0x291e07a810507b5 0xfd252ec41f08ad 0x5c4034a638b76)) (q (w 0xcea53bc00d0026 0x1a0c3144a8b848a 0x44e08d8112953b 0x2a7a565c1170671) (w 0x2540dc41438286 0x2b460a38b70953f 0x2b6e1f083dd09cd 0x2b9e18383b7066d)))) (q (q (q (w 0x18b2576c3cf170d 0x84c1404af18d4e 0x38c0b44b19842a 0xe644724b3980c2) (w 0x1e0c42c4b3f8736 0x2d960358280968f 0x110a5b8c4d509f9 0xe41f24b7b80d6)) (q (w 0x2e1e12e83529707 0xa0a011c0230501 0x25143d44b9596b2 0x86c5c147a98736) (w 0x2eb608885189707 0x26c253bc9ab14ed 0x17125e4c7470e72 0xf9a5e8c4fb090e))) (q (q (w 0x4c4104be1802e 0x2f8e4ff8017001a 0x2f963778ad10a35 0x18b25fac0f515d1) (w 0x29ac1414bf98492 0x30661238280981f 0x45c0b38a4116a1 0x2d463e788349483)) (q (w 0x172e2e885cb0fe9 0x174626a854b09f1 0x13ea5adcb5b02cd 0xb645c84c279706) (w 0x1ebe0fb87af176e 0x2f8620d842317c1 0x206a616c6e11489 0x30c650f80170026))))) (q (q (q (q (w 0x1152619c0f507cd 0x304261ac45b005e 0x1d8c19a4c1185d2 0x30e607a84fa986f) (w 0x1d263a487411455 0x30ee21181470a31 0x68a61ec4dd07d1 0xf3c5c74c3f8f16)) (q (w 0x310608b88fa971f 0x26da621c0e10e75 0xecc19c4c4595b6 0x9441a54c47822e) (w 0x18d459286369893 0x10a60668428964b 0x1b9c625c5570df5 0x2fc0148098989b))) (q (q (w 0x12f43034029817a 0x2e82628c5e5189f 0x1ccc4af4c538ad2 0x315e5f5810c98ab) (w 0x316603d80fb02f9 0x258462dc72b12bd 0x252a629cc5318bb 0x31861058c5f98aa)) (q (w 0x21a631c5b109fd 0x5ec632c10d001e 0x30ba633c26702ee 0x3172634c133054e) (w 0x1a0c4af4c6b9562 0x1ff41978ad50c5e 0x256452c840f17da 0x1b94367863d12aa)))) (q (q (q (w 0x15a437d86ff177e 0xd6c36680e912c2 0x16e4463839b128e 0x252462989510b1e) (w 0xec4350432f98d6 0xbdc433886b07b2 0xe3c341880d1622 0x103c4af8b290992)) (q (w 0x25642e4849d0a4e 0x180c31e8955090a 0x2efc53786e50c12 0x25742b486fb0dfe) (w 0x251a636c951121a 0x25841ad8c6f8736 0x2524629832f18da 0x18445de432f98d6))) (q (q (w 0xd6c4b086ff14de 0x2a142d880b1128e 0x25242f6832f12a6 0x2c66308c5f18d6) (w 0x2c4197c72512c5 0x1c944af40b192be 0x2a16557894894df 0x14742f0804f0771)) (q (w 0x1cc44af4bbd8a36 0x318603b817c98a7 0x1bf2635c07307d1 0x128c1dc4c6d8cbe) (w 0x137428e8c718a36 0x4c40bd4c738dce 0x255a63ac06f03e2 0x2c60588c7798a6)))))) (q (q (q (q (q (w 0x31e60bb804b02f9 0x231a63dcc230c39 0x1abc30e4c7d8742 0x32065f784c698ff) (w 0x2562641c64b12bd 0x17d44ac4c858ca6 0x194c3078618990f 0xca616c83289913)) (q (w 0x1472645c1051725 0x1b7c5194c8d89aa 0x32461fd84fe991f 0xc3437482790ae5) (w 0x194c3078b2484f3 0x4741d44c938dca 0x1fd42318883022a 0x325654786289107))) (q (q (w 0x197c37c4c978a12 0x326e32f8af49933 0x13da547ca8f0c59 0x1b6c1a04c9d89aa) (w 0x197c2aa86fc993f 0x2dfe2ac8b7e9943 0x2ec2648c5591921 0xcba5d8ca3b15aa)) (q (w 0x110a197c95f0736 0x25746174ca38fce 0xd644a483c7121a 0x2c4450832f128e) (w 0x2a12537ca6f12c6 0x251c1b7896106b2 0x2a1605888a1065e 0x4441a4823f17d1)))) (q (q (q (w 0x1b7c51d8ad50a1a 0x21e40338bc697d3 0x8141ec838d05ee 0x1f9c3fe80c9118e) (w 0x194c4ac840f17d2 0x13344af86f90c7a 0x15942a8895112aa 0x24344ae8a850a46)) (q (w 0x25243748bd712a6 0x2584629895706b2 0x2284197894706de 0x26121c6ca6f0162) (w 0x2fa46514985841a 0x19c25c8c85081e 0x18f4266898510f2 0x1be44a8895512be))) (q (q (w 0x1bec29185650aa2 0x254c537838d12c6 0x25844a486e917ae 0xcbc4a3836f06b2) (w 0x2c4450890d12ba 0x2c662f8c5312ae 0x309a197c4cd0725 0xe362a5813f09aa)) (q (w 0x1784537c4bd0bfd 0x15d42bc84ea950b 0x85410b83368af3 0x2fa608f850c978f) (w 0x1b02613c76310a1 0x180c4df4c538c1e 0x13dc01b84f898bf 0x1fac59e89ca990b))))) (q (q (q (q (w 0x45c0e981670efe 0x260c1ef818d11e6 0x1ac2a889bf0a46 0x155c45485551366) (w 0x233c0ed89b8967b 0x22a44db806b167a 0x155c2a589b3137e 0xf7429185550aa2)) (q (w 0x2cf610586029373 0x1bea652c1ff0c05 0x22a24dcc6e71372 0x260c4dc83611896) (w 0x30fc40249b98dce 0x76c2cd84e9187f 0x5240c688cf01c2 0x22a40bf83dd0196))) (q (q (w 0xee432d86f89897 0x26fc4db8c4b0a42 0x15542a885570a96 0x16242378aab0a46) (w 0x26e44a686e70b0e 0x16643648ada9373 0x329e34089689897 0x544270856f0df5)) (q (w 0x114c05d4ca98bda 0x65c01982930146 0xbc443483db1706 0x24741d3837f1602) (w 0x2ee234846f138e 0xbc6467818d11e5 0x1b8c18080df10aa 0x2ec4b4445386be)))) (q (q (q (w 0x220427c84fd08a6 0x1ac03380d5129a 0x7940b3816300ae 0x47c2c0858906be) (w 0x2fa440887830f9e 0xf7c1f089b30a6a 0x58a05dc5ed0dc6 0xd640ed845381be)) (q (w 0xe6c1d08969119e 0x1e0c08f80bb1336 0x26cc29a8be91022 0x2ee37183df07c2) (w 0xc0436587010fed 0xf845f4880907c6 0xbc2655c6e307be 0xf6a178c1d303b6))) (q (q (w 0x1ac4a68869080a 0x20443c18a4702ce 0x1b8c1ef83e117d2 0x32b608f89b30a6a) (w 0xa4c0ad863d0881 0x2e0c2ce802f0346 0x21a446782ef07b6 0x266c4a683991722)) (q (w 0x13f4656835f06c2 0x32ac4b482f1148e 0x32a44db80bb13a6 0x5fc1ee89c7123a) (w 0x20443c585810b12 0x14d45f4880d0fd6 0x1b8c1ef83e11366 0x291c27c40bb9376)))))))) (q (q (q (q (q (q (q (w 0x12b421e41a38ab6 0xf7c0358ca98c0a 0xf7c6544cab87ba 0x19841474ca987ba) (w 0x2d7411f8233195b 0x5740ac84ed0d36 0x32ac4a68ca900ae 0x2a4c08f83dd0392)) (q (w 0x2fa440687eb1012 0x1b8c1ef83e10a6a 0xbfc623899a82b3 0xf6c118832b0732) (w 0x233c0c6818f11e6 0x274a0aec16301c2 0x13b43648c478736 0x5741af815b1336))) (q (q (w 0xf741f0806b129a 0x16242c081a3136e 0x57631e86f882b7 0x32a61ee83df0882) (w 0xd7c3648c471335 0x56c06a8b1509da 0x68c4db81591952 0x16042c3858907ba)) (q (w 0x20443c187cf023e 0x20343f588091526 0xf7c1f0853517d2 0x13e20acc9bf0dc6) (w 0x35407289b70ab6 0x26dc36684ec82b7 0x58c0e486030ab6 0x5644b4835902b6)))) (q (q (q (w 0x1e0c54980bb137e 0x14d45f488111012 0xf741f083df1366 0x1b8c2c085870b12) (w 0x180a05dc9bb023e 0x180a0acc5650392 0x56e2c385810aca 0x68e27b84510ded)) (q (w 0x25a41d3873f13a5 0x63447983b30f1e 0x14ac58a80e1119e 0xf7c4e581a3136e) (w 0x159408f86e30b12 0xd7c2c3858102b2 0x161c2c085650bfe 0xd84544894c88a3))) (q (q (w 0x233c4db80e1162a 0x266c10285ff0346 0x15940ac815b08a2 0x16042c3858907be) (w 0x56e2af8c8482b3 0x68e070859b09d1 0x13e4228c0c707b5 0x16042c4855f02b6)) (q (w 0x233c1d38ca682b7 0x26dc62581a313a6 0x20243b28a9302b6 0x26fc2988be91022) (w 0xf841ef80bb02b2 0x2ee4dd86e307ba 0x272a0acc56b18d9 0x18f425ac43b096a))))) (q (q (q (q (w 0x1be43f583dd07be 0x5644d9852d101a 0x5644d9852d160e 0x2ec45483e107be) (w 0x5664c189b91376 0x158c27c8c8508a1 0x26fa228c5810b12 0x2ec454856902b2)) (q (w 0x2ee37d89831372 0x2fa20acc1f50c05 0x1b8c1f083df0a56 0x5662b481588f1f) (w 0x1a344df878f1152 0x3845244ca787be 0x564454835f03b2 0x20443c18735137e))) (q (q (w 0x161c0c688cf194e 0x15a43014ca78b02 0x7540e889bf1152 0x204404a81b90392) (w 0x23cc09285db0a22 0x5fc1f083df194e 0xed437185810b0e 0xcac4348b82812b)) (q (w 0x25a44a68a4709fa 0xcd41808247148f 0x20443e78b838672 0x14d408f835f17d2) (w 0x56c22889b31152 0xf7c1da8095136e 0x1b8c2c0858907c2 0xd841ac8a46994f)))) (q (q (q (w 0x1ebc4b44a478d66 0x58c52780df1102 0x156c4df82f10b9a 0x64446783db190a) (w 0x2e0c1de88f3031a 0x20443e78783148e 0x22a429a811f17d2 0xf7c0ad84511366)) (q (w 0x16241f089c7123a 0x329c4cd86e30b02 0x56e35986e51386 0x274c366839b12d1) (w 0xf84070873b09da 0x25a2178c99b07ba 0x23cc1de8b2f0732 0x2a4c17888cf031a))) (q (q (w 0x1e3c40888090f9e 0x2b6a178c99b0a56 0x2cf2228c6c90b46 0x21044674a478ad2) (w 0x274c1cd83a112d2 0x2c1c4048a931896 0x22a452389bf0a4a 0x266c0ad89b705e2)) (q (w 0x1acc37289c3194e 0xf7c4dc89bb0176 0x16042c3898307c2 0x56e55f83208177) (w 0x180a178c7431395 0x2ca23a1c20b0a46 0xf7c51d88490e26 0x5ca4dcc3e307c2)))))) (q (q (q (q (q (w 0x233c0c6818f029e 0x13b402b80d501d2 0x26e43f387fd087a 0x26dc4d98605095a) (w 0x154c2ae85671376 0xf7c18086c70c06 0x82c36b83dd07c2 0x273c17889bf0e86)) (q (w 0x260c2c385810176 0x10ec32589ca831f 0x233a21ec3dd07be 0xe6c0c689d308a2) (w 0x2a4c51d8a6111e6 0x26cc21e87e90fce 0x15742b389bb136e 0x181430184ad0aa6))) (q (q (w 0x82c2c0858707be 0x10f62ae8a7a831b 0x1d0c0c7818d12d1 0x16042c382f1137e) (w 0x6364c180bb139e 0x311c0c7c7371395 0x2ec0c789ce8e87 0x26e63b28680831f)) (q (w 0x3942768a47900a 0xf741f0853f149f 0xdc0834a7b8d8e 0x162427c84f7018e) (w 0x2fa44dd45898b02 0x28ec2c485230a8e 0x233c06f83210f76 0x274c53d89b70742)))) (q (q (q (w 0x1b5c1f083df031e 0x25a4363830106ca 0x260c0c688a90e86 0x26fa0c6c0bb139e) (w 0x2ec4e7818d05e2 0x273c3a289ca831b 0x2ee0c6899b0176 0x6361f083df14bd)) (q (w 0x6620c7ca9f1021 0x1442178c1ff03ea 0x63e1f083df031e 0xf6e00b800d07b5) (w 0x162630384a1038d 0xc823a1c20b02ed 0xadc11e4a5f81d2 0x29ee0c588ce856f))) (q (q (w 0x29121bbc6eb06ed 0x272a522c3e307be 0x217c4084a9f8e56 0x29ee53d88f290bf) (w 0x63e09285cf031d 0x293a55fc735137d 0x1b341ee83e10a72 0x266c39989ca8a73)) (q (w 0x181a56dc3a1149f 0x198437f4b83897e 0x2fa45258162988f 0x2b6c1bf819c994f) (w 0x128c28e4adb8176 0x15a43a14ca98a36 0xf7c371850c9957 0x152c28d4caf87c2))))) (q (q (q (q (w 0x77c53d4cb18dce 0x1b8c0c741d583aa 0x22a45ce89b6831f 0x77e1ef85690ab6) (w 0x212453dc7bb0641 0x15ee2a8857a9967 0xce265ac5bb0ba1 0x32de180811706b2)) (q (w 0x1bea65cc5bf0ba1 0xbbc0434cbb8ac6 0xf640b9856b05ee 0x66c1e281f302ee) (w 0x24741d0839f185e 0x2afa65ec37f138e 0x7d455f4cbf8ad2 0x32c0638cbf02ee))) (q (q (w 0x3a40dd8320997f 0x6ee1ee83e10d9a 0x317a65fccbf1335 0x144429185c90b9e) (w 0x21543e68b11031a 0x6b44b4830106aa 0x66c09283a70352 0xf7c3718cbf11e6)) (q (w 0x6364cd837f07c2 0x1bdc227865318e5 0x147406381a902ea 0x32c06886e70aae) (w 0x66c2bd8abe889f 0x32c06888558dce 0x266c0c689bb089e 0x32c0638009197a)))) (q (q (q (w 0x1e443e0418d86fe 0x45c0e886810372 0xe9c47989690766 0x32d44db88550316) (w 0x14742e484a3002e 0x31c0bf89c70a36 0x1b9c1bf80cb01a2 0xe9c29c89688373)) (q (w 0x68c2cd8c3e889f 0x75422788cf01c2 0x15442a589bf136e 0x5fc1ee81b90a46) (w 0xe9c5ce88ce8373 0x20443b2868112d2 0x7561af83df0f1e 0x233c55f81df067d))) (q (q (w 0x77e0ea89b706be 0x7442ad818f137d 0x6b447984f90766 0x7544db81df0316) (w 0x31c0bf81b91376 0x14c4653417f81a2 0x1b8c1f083df03b6 0x156c19f418f823e)) (q (w 0x1b344de8808835b 0x6b44db878f0a56 0xd641ee818f137e 0x166c0dd418f81be) (w 0x32d42f480168373 0x26fc0dc89b71962 0x63c4dd86e70af6 0x66c4b4830106b2))))))) (q (q (q (q (w 0x266c1d0839b119e 0xdfc0c688a902fe 0x2b6c06380d10196 0x273c05d8983138e) (w 0x121c27d40bb953e 0x2f4427c40c789f2 0x5fe5ec89c281a3 0x63637086491489)) (q (w 0x272a0c7c7291335 0x15a437f41b98c82 0x274c39289ca8377 0x253205dc0bb03ab) (w 0x325465741df95fa 0x270c08f85350d06 0x1bec5df86e51376 0xece36e83e307be))) (q (q (w 0x270a227c3bd196d 0x1fb422045398ca6 0x17a65df89ba8af7 0x1e4628b80530a35) (w 0x26ca42ac7331335 0x155c2aa88a915fa 0x20cc3f68aab0a46 0xf741ef894d148a)) (q (w 0x194c4e186610c7a 0x1b9c37c4a459306 0x13542a58790957f 0x1b9c37e4adb8dce) (w 0x29165228abe973b 0x29125d2c6e71749 0x180a522c9830dba 0x3942764bd183de)))) (q (q (q (w 0x30fe1ee83e10d9a 0xf7c54ec6411539 0x15944d986e307c6 0x22a43c7880d10ce) (w 0x272c2ad89b70ad2 0x1ab41674c5f937e 0x266a167c6ff0df6 0xe9c1cd819d012a)) (q (w 0x3c16789b706fe 0x56204ac9bf18be 0x6740cb81070b0e 0x1c007837f0356) (w 0x26fc2d889c3012a 0x1ac430886f6859f 0xb3c0d68a5518c6 0x26fc2d889c318be))) (q (q (w 0x6ae0d5810c835b 0x1724454815911e5 0xf7c594878f14c2 0x7fc0be41598a4e) (w 0x3a44a688cf00e2 0x30fc276818d1152 0x20244068a9310ce 0xf741f081ab02b2)) (w 0x26fc62f8007001e 0x25a44db86cd0a4e 0x159812a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,732891937394475107831146151941),(20,515044718053547161499015979150),(36,15099961385),(42,1107994922022486151),(63,16912425025),(70,1116991673835397161),(71,3166850113202627131669032778891504861430579217),(74,42041886134870418824421010986534199351),(77,1013428674152357981),(78,15436062822),(88,11274756136),(91,7969952822021810364549),(93,100065961099331),(96,109959283810345),(97,130869245464505973024653331),(99,972894631594926228),(100,102763306749625409194074141),(104,623989487689483388551901184148),(132,954848893111279751),(137,119988322814686348131360772),(148,118476722705714804257079302),(161,8191327264457543114887),(166,9297978755151536250903),(172,2821383225409647220837255766925142282052591671),(173,12581201906616571936788),(174,16712122473),(191,1121505170007310403),(193,1135024764445753439),(194,103367511432038389325045782),(196,1270082716897075218),(198,13208332667674329276457),(199,12885925955),(209,102762273731957280519462937),(211,837758051981418645),(214,42041886256206072836786568186139533367),(215,1139540462862368932),(220,57731273269315),(221,136904768757913),(223,8302007728900270194847),(224,16711999704),(230,9113664467040757555333),(234,2064451),(239,6653046329286266052565656219967513),(276,1315075283132653572),(277,1315079681447600132),(283,1121524410521272344),(286,810742502202318980),(294,10846928735012546469894),(295,10847144912193109417990),(304,819750800968704134),(305,1035923583082487942),(307,972865490711134341),(310,8486322015906839584791),(312,846786653983331405525146026057),(313,869295344537821334),(314,1108016365787996326),(316,1121500773102297223),(317,1139548160316375237),(319,12885925952),(335,70730462351580472668340383),(336,1108016365787996358),(339,869295345141809302),(344,9076811514592278274246),(346,99517749108884),(347,1067452079008948356),(358,139101173841972),(376,8302016706409154158738),(379,8633945523490613641361),(382,7896021713497137275014),(389,14905230450026009223186),(394,100067639189659),(397,10201571352),(398,1387139475112755220),(403,3023207),(404,1108016912255041711),(407,279805581965369835703056515094),(410,11437260579666835849238),(414,6715326459403781218327),(415,9335065929974743187604),(416,2393611563733162676467502080507924),(418,138555311210682),(419,900799093062967305),(420,104465886920854),(424,1107989974220185750),(441,12080586804),(443,8523368657784919367830),(444,15237560078127449128986),(446,16040902862),(451,16712007863),(452,1108009767241474203),(454,616559127186060888069826052230),(456,1053941830285279389),(457,279805581965369834053789073430),(458,1139539360263454877),(462,1053948427355046045),(466,1121531560031207488),(468,15089733908562725355524),(470,138004615659676),(471,1035945575865442438),(473,5050877129613108048451701886607385),(476,1035941177416278150),(482,8633945526239057166495),(493,8634058124478225891395),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(505,1459208065542299652),(506,8117540287063797637321),(508,684626311486185496),(515,954875284611965060),(524,12027736546106405347334),(526,963883583378350214),(532,981902380739747991),(533,1013428127551529110),(534,17282053251296826546188019068156821526),(535,16040706222),(542,8302025742199402438809),(551,11437512780696078508057),(552,12544348968460132835357),(553,693273020434118520415205924886),(561,15053020595190753755202),(563,923326993851793540),(566,932334193106534532),(569,986377388634980484),(571,119860593524899),(581,887303695062114436),(597,2810153),(602,812120101421584147896102060099),(611,103366958043230825345597513),(623,138554371571884),(628,12544200349672429617172),(632,15089914065743839068194),(644,12617996333166656798742),(647,1906764406486890619787100750528520),(650,136904701649049),(652,999917878962077846),(655,10201079832),(668,136904834859075),(697,1121500773102297238),(700,102762974739760578751537172),(701,129661131472793214655168520),(708,557140121031335525053537443990),(739,968391031027835033),(741,14610298741271156064322),(744,1121517267924459668),(756,136904297857091),(762,2040039),(774,222108194725954),(779,16040648878),(784,1639378441399271468),(829,13503521126143398363182),(832,1387155418165714969),(836,11363739315200122454036),(837,11363577185613537116185),(838,1540284404713824326),(846,29319661174406345270697992),(848,945894392933638166542572634174),(849,136904701649097),(853,130568490055422470280331314),(865,102763306898245296610058260),(900,11437274090465718059046),(925,102763306749625409193877524),(929,8302007716801951219860),(932,16912228417),(934,188188649182078803550041849860),(935,14351864145614343290884),(936,14499438098204019703812),(937,14647012050793696116740),(938,35062427851553545898213396),(939,1022563257384520706310814203923),(940,14942159955973048942596),(941,7748447747163028619411),(942,609137228241178122638452768916),(943,1878091758081318932),(944,2089320948503085798942478038278166),(945,3383607),(946,3547445),(947,124825944559043676800860182),(950,15643230826159879274527),(951,3547409),(952,14757656497436332810258),(953,14352044320389790793794),(955,70729281728435107755532450),(958,26599504225741491178561561),(960,3514649),(961,3547417),(963,3416349),(965,3547421),(966,8634116662475879710870),(967,12617964806318655463449),(968,9076798002144061571207),(969,2231322579062941979623303044972566),(974,3350821),(979,1107986125795221654),(980,106115020210300),(982,3547433),(983,8633945520740827914385),(984,14610298719827390726178),(985,14905446625006743552034),(986,13909367479923659653140),(987,14499618272979467206722),(988,14794766178158820032578),(990,2531609),(993,17614360195764927671581866039235985412),(994,2548009),(996,3449143),(999,3547447),(1000,14942340130748496445506),(1003,80273342496803),(1004,3252551),(1006,3285317),(1007,3318085),(1009,218259904028738),(1013,3481929),(1014,3514697),(1016,756685010740740136),(1017,224307217981506),(1018,14610298737421724516418),(1019,126035018231867610875183154),(1020,900800198816596040),(1021,954843394345042004),(1023,3456759796463128548495021526289922327622762500),(1025,3514709),(1027,864771401797632064),(1029,1134987379439861884),(1031,118209782243481),(1037,80273342496880),(1038,103064505213886385210654752),(1039,3514721),(1040,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1044,684627416702812184),(1045,1008886589873487968),(1047,16644571256),(1048,810728206269186100),(1052,307042076882473917298936135724),(1053,657604719426961424),(1056,3579060210201176481821),(1057,2150098842092411620113824656441348),(1060,124826092412252981700476978),(1061,3434472669205577001092828310400240412090597382),(1062,1117012568181407864),(1063,9150409303414520447096),(1066,12885827651),(1069,8560329705973257527462),(1070,8560329705973257527465),(1071,103669742742809814099181590),(1072,3383679),(1073,11437526309087281061919),(1075,3481959),(1076,99517144924307),(1083,8486403092793753395252),(1089,255925562459833196645845100537817212301548029609189380),(1109,126455917699124),(1128,12618117933655130808342),(1146,711649014467035166),(1165,7859263343234412232836),(1167,4462664967282317123048100322132100),(1180,287228385538433338920390615060),(1191,35062058795057287434330132),(1205,869295345209041056),(1218,76473192180267822683013265),(1230,7047444454062500708488),(1242,1866199586675050582155596822380552),(1244,1950105371587026969),(1246,1032477054859785773840297533460),(1248,16711868629),(1250,9261373529272213880982),(1252,79169199677481),(1254,10920940896786848227363),(1256,9150454357554480742416),(1258,93696104730989123407626259),(1303,1035927977974374454),(1304,9076667379610442522774),(1305,103367511432038939215175702),(1306,9076766464300138512543),(1307,93091568137788305277599769),(1308,968380035039142047),(1309,3383639),(1310,84630747904707702707920916),(1311,2089320948503085798949074168365064),(1312,217894373905014535678849130504),(1313,19607897943394122334570776875350802452),(1314,136903627554883),(1315,1535774205868941337),(1316,693272719272588296476533399572),(1317,2810137),(1318,84931392682915844300881942),(1319,1572931),(1320,9150485846462082768921),(1321,12617996333166656643094),(1323,93694961032856553415680031),(1324,102762974726247580644745236),(1325,1040435979809628310),(1326,65289669037080275546341511),(1327,93091568137788305277599773),(1328,103366367693365725098336287),(1329,9335025395928628043977),(1330,93091568007182266614915097),(1331,981885336094474395),(1332,8302021240249377882269),(1333,2941225),(1334,139104798736604),(1335,8302034753247350743241),(1336,9297884160865784561694),(1337,8302007698110253547656),(1338,7969862721992052097160),(1339,981897982156210240),(1340,977347096280104984),(1341,15200639565083328266260),(1342,2810197),(1343,9150310206077084893214),(1344,869283249036984350),(1345,65287639638491247896166430),(1346,8302025743849005637833),(1347,36573474423088291454156820),(1348,136903694819497),(1349,767558489734897463723628347399),(1350,5608458778881888428056),(1351,103669742931986839857840166),(1352,2548021),(1353,3416405),(1354,1049444274347180072),(1355,1049449224297447448),(1356,1049422284114690072),(1357,1062973770363863209),(1358,108203214796074095909347398),(1359,991299),(1360,7121168378863580069916),(1361,67101249760377172994998414),(1362,689132664120836148),(1363,16912769145),(1364,2150158270771006118241827568320546),(1365,16711876823),(1366,972887478728573000),(1367,16711876791),(1368,136904298651801),(1369,990910679707459732),(1370,1107989974219931795),(1371,9335025395928627650708),(1372,3416373),(1373,1116972980930379896),(1374,10367592617771425742868),(1375,16712007895),(1376,19275591001400993670928681107156402196),(1377,855784546259771542),(1378,6641553030194527731764),(1379,7895931627206777421888),(1380,725165861937872960),(1381,767558489956262898957153460249),(1382,725165861937872926),(1383,127554691555464),(1384,9150553435095270719608),(1385,8302007728899599098006),(1386,3383655),(1387,9335052421375286984858),(1388,16643981377),(1389,1121518367436087431),(1390,8302034752697594544283),(1391,7969862734086948462728),(1392,968358042658701342),(1393,7822108621017824526366),(1394,869299193432563872),(1395,11437512782895303286822),(1396,972894631594893460),(1397,1044959372391325892),(1398,71937838568131166416920721),(1399,2531625),(1400,108203214755541697383784486),(1401,1044959372659728548),(1402,1121531562716471497),(1403,11363716812595349856276),(1404,10201341976),(1405,5608458756888971116553),(1406,812120101089475198925517692953),(1407,9298212983020935807172),(1408,1139539360733315234),(1409,100617461989524),(1410,693273020434064477219409018897),(1411,12618009843965539008582),(1412,2793801),(1413,1139538264241840292),(1414,93696104730989123407880230),(1415,1396151622304178214),(1416,3514711),(1417,9335065929974206242976),(1418,215427259092119380839597547540),(1419,262470492037476336092465086468),(1420,10920940896786378416136),(1421,138551350992960),(1422,127558517030949),(1423,9335160511064878760114),(1424,102762273731957281459183645),(1425,16712007911),(1426,9187586565073144701154),(1427,117656133574742),(1428,103366625961301253502320695),(1429,102762974726248130534875156),(1430,11474298200596664598550),(1431,93694961032856003525468185),(1432,103669742715787666243502102),(1433,232759326963731764562383650841),(1434,8633945517992048844957),(1435,810733700538114069),(1436,693273021504043192437245681669),(1437,70730683680981960566825122),(1438,8302034753247350628505),(1439,106115019800604),(1440,18777130473263230519975806581998821396),(1441,3481969),(1442,93090424309049696622772249),(1443,3088665),(1444,17281748995341499459303909360840900616),(1445,99438428704291852191825940),(1446,756683907134595081),(1447,1139538264241578148),(1448,2941239),(1449,2793753),(1450,16912449633),(1451,2810165),(1452,3481897),(1453,89765988985562362099712008),(1454,1785067471473744751977227037753366),(1455,19275672138467955724196192034754838548),(1456,11363577186163292921881),(1457,864791195288018969),(1458,732891938021731961982089986073),(1459,12080390196),(1460,14362091606),(1461,12885696576),(1462,1572961),(1463,93696104703966975753502742),(1464,990910129817288852),(1465,12885893184),(1466,1044959372659425413),(1467,19275915527383199544317861489042161672),(1468,10367606128570307854356),(1469,812120101089506725772310945817),(1470,990910679572709509),(1471,1013430876733325513),(1472,63475173286816934754680979),(1473,8302034751047723122833),(1474,1134986279256465449),(1475,74357461157846294518423702),(1476,1121531562716373145),(1477,130870573684138420438614038),(1478,7969898756287098986644),(1479,9076838516396282732703),(1480,1053948427824906402),(1481,99517748904069),(1482,128452205509049651562856456),(1483,1013431976714698785),(1484,11474397262193998839828),(1485,1121531562716569753),(1486,136904768684247),(1487,732894658104826098746225115161),(1488,16711876809),(1489,16711950537),(1490,136904768757975),(1491,819742001116930071),(1492,16712122599),(1493,963859941059395735),(1494,999917878962077719),(1495,108203214782563847118676038),(1496,8376927353406708660923870835425302),(1497,609137228610122021758534205602),(1498,12214837302),(1499,70729281746451704482889873),(1500,841837009925958029095454613524),(1501,16711999671),(1502,4990042282926429514369593045598345),(1503,16711950551),(1504,9076667379610442653856),(1505,98964436099124),(1506,103668635803040358059900936),(1507,11437512784544570728483),(1508,138551350992993),(1509,16644022392),(1510,16913465464),(1511,138550545686580),(1512,8302034753247350349981),(1513,1035907085977919529),(1514,1121524412534292534),(1515,136905708282069),(1516,136904701427878),(1517,963857191877664901),(1518,103064763441275221303656456),(1519,12080619572),(1520,579421832775745762476176982148),(1521,981902380337037398),(1522,614085362838499057492575682680),(1523,103367511405016791560478742),(1524,846786653429897554816791928857),(1525,963870386419851397),(1526,287233222348656069942127542292),(1527,108203214755541698256355366),(1528,954842291477291049),(1529,1013430876934242399),(1530,7969952822025367494803),(1531,1116958685332824105),(1532,886400735277397600362400391175),(1533,812122821762932697843544236040),(1534,136905708282057),(1535,136905708282009),(1536,59489889687644719326815724927050891286),(1537,7969808689242353901701),(1538,12214345782),(1539,3088727),(1540,99517748945029),(1541,70729281714923758312226973),(1542,373892954513397325449948373012),(1543,108504929485408270180204552),(1544,105556404936721),(1545,864770297587703849),(1546,8191178623676855869590),(1547,12214804534),(1548,732891939128536614101445804040),(1549,963880278937100359),(1550,138555109081201),(1551,7969952822025031950489),(1552,14228103252),(1553,124806717800596),(1554,1076466426565746848),(1555,3088695),(1556,17282053251296826546201529867038933014),(1557,16644571200),(1558,108202698242201285109932073),(1559,1139539361538621602),(1560,981897982155718768),(1561,64382642513860942950875268),(1562,8560262142083443769477),(1563,15237289858851003482134),(1564,7969952822025031950483),(1565,8191327264457543311495),(1566,968389929234120836),(1567,12544182333623444611097),(1568,7895918079571503816727),(1569,102763306749625409193877529),(1570,12544740797021346791491),(1571,16711876777),(1572,9076653868811560542377),(1573,12544348973408136634435),(1574,16711868569),(1575,8302034751047723458720),(1576,8302007724501753921695),(1577,1126035162276708530),(1578,11274821672),(1579,4340960596770880803947945057755282),(1580,7969898762884168753285),(1581,11275280424),(1582,16644374568),(1583,75263638621862200087175223),(1584,7969714099905478402181),(1585,9335065929974743072916),(1586,4300366066397728973297321344311428),(1587,35893456252259126297394106196317880464),(1588,626468389160117335160553463961),(1589,63778253305456582278062212),(1590,136905708208329),(1591,1139516819871531048),(1592,4990042280206309504225034221305990),(1594,972864940955279495),(1595,15033761832),(1596,972865490711117959),(1597,1044942877837525140),(1598,1139516819871432732),(1599,135805256892580),(1600,487341176321185540725606491530273262977062),(1601,756671264898752552),(1602,990910679573217413),(1603,136900472782888),(1604,136905037242564),(1605,117110136520837),(1606,9076770979996407218326),(1607,103366958029716727928627222),(1608,1013430876733251732),(1609,16712057063),(1611,19608344260406572436277187413438677014),(1612,16712122569),(1613,136905708183753),(1614,990910679707459780),(1615,287230502265566441726428758036),(1616,136905708200137),(1617,124523196739434889154707464),(1618,8302034753247350333593),(1620,9076770979996205965462),(1621,9187491964736656031892),(1622,1121489227089215624),(1624,9187478466036428849302),(1625,2474746160557239841455093315944468),(1628,9335174015816043831444),(1629,136905708183705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613905,get4 s2613905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44445482f1038d 0x179451d8bed0f1e 0x1ff4055838301d2 0x6640ce88cf0026) (w 0x16042dc85b5188a 0x149c36681590b1e 0x2544b481ad136e 0x26fc4e1800f138e)) (q (w 0x2ae0338166812b 0x2564dd809503a9 0x2b720acc7cf0e11 0x2e844d941998b0e) (w 0x17d44e18c5f012a 0x260c05d8a451376 0x2ee1fd8618812b 0x274c4b483a7119d))) (q (q (w 0x2a4c6258c3f0346 0x22a44db8be91012 0x2e84291856b0abe 0x1b8c1ee83e107be) (w 0x2544c18a451376 0xf841ef8b068347 0xf7c25a41ab8a5a 0x20343f581b907ba)) (q (w 0x6ae4d9852d0356 0x270c52289bb0346 0xa4204ac0950bea 0x152453141a380e2) (w 0x18f422a41ad89aa 0x75632886f28373 0x273a167c2ff0d81 0x25604a82f1953e)))) (q (q (q (w 0x1fda1c1c37f032d 0x178c0a144b58602 0x160618083208287 0xf6a2c3c3f708ad) (w 0xb441ec43db8026 0x271c1ed4709851a 0x25a615e84de87b7 0x1bca4e3c5a90b19)) (q (w 0x2ba2522c6c50a52 0x183c30e4a5589b2 0x2b5e2ee8ad694c7 0xf6a56ec15b09d9) (w 0xf6a622c5dd0bc2 0xf9a625c5e50bbe 0x1adc3884c5f8f22 0x120424284f718e7))) (q (q (w 0x1b9c03983ae992b 0x197c5cd845d08aa 0x82c0c74ca78d46 0x17fc2da89d30c0e) (w 0x141c53e8450831f 0x26cc4dd86cf0a4e 0x233c6538bbf0df6 0x16dc24389b713a6)) (q (w 0xf841ef85af0b6a 0x121e0c785c908ca 0x18245df81f50bd5 0x63c243846908ca) (w 0x121e33086f6831f 0x293c0fd8bbf0bd5 0x28ec3c785e8949f 0x1b2407084ef0ffa))))) (q (q (q (q (w 0x16dc4db89d3119e 0x13be2c785af0b6a 0xf741f08a4f0c12 0x63c454846908ca) (w 0x17a427785fe8bd3 0xf741f0818f1152 0x63e54f89cf1306 0x2122277c3b50671)) (q (w 0x1bfc4e745e98e02 0x312c3034701953e 0x266c3b688f303f6 0x1e3e1ef8733048e) (w 0x23ca42ac20b10a9 0x14441ed81250bca 0x181c30485c90afa 0x26cc1d988a910aa))) (q (q (w 0x26ec3c7894d1512 0x20cc4338b11177e 0xf7c37086830c52 0x273c4c183e307c2) (w 0x1c0431e818f153e 0x2a7c4e787010a72 0xaec26f418f9396 0x2a7c37d89ce8767)) (q (w 0x63411f817e8a73 0x1f9c3d68ad50506 0xbb4034843f0fde 0x272c4d988810c9e) (w 0xf6c25e84bf0936 0x12425683dd07be 0x20b4549845082ff 0x2e844d9818d0a4e)))) (q (q (q (w 0x169c2d589b7119e 0x1b942c689bb1386 0x260c35686b10dce 0x14e454f89cf012a) (w 0x2a7c4e7898302fe 0xc9c349417f831e 0x193c1768683031a 0x12fc4e589b31102)) (q (w 0x163433c83db097a 0x12b404a89830e22 0x6340348c0e812b 0x26cc440864f05da) (w 0xf6c25e84bf1396 0x270c12380950b52 0x14e435686b10dca 0x273c4c1817f13a6))) (q (q (w 0x256024818f153e 0xbfc4e186e518a5 0x1f3c19a8339048e 0x4941de85111022) (w 0x160c2c285df11e6 0x12744dd83db0dc6 0x12404a85c9188a 0x273c4c183e107be)) (q (w 0x253204ac18f153e 0x2a7c4e78095188e 0x63464489c2812b 0x1a421f87e715aa) (w 0x253432783dd07be 0x2a7c4e78983188e 0x26cc2428481095a 0x130c44089cb0982)))))) (q (q (q (q (q (w 0x270a04ac18f012a 0xf8c1ef86e5153a 0x18f433081de82ff 0x219c4e5817f0df2) (w 0x1b8c5f4880d0fd6 0x15944dd88a91366 0x25429185510ad2 0xf841ef8a9f139e)) (q (w 0x328204ac98307ba 0x1cc44df417f8dce 0x15ac37f4095812a 0x25604a89ca831b) (w 0x1464039849d08ad 0x1534559418f8272 0xfec64e41df81fe 0xf6e26d851a864f))) (q (q (w 0x1aec30e82b70c31 0xf8612c828e856f 0x5ea21fc0f114a9 0x252228c13700e6) (w 0x25229cc2f1155e 0xd4a178c2f11776 0x6ac4dd454d8dde 0x15a42ab856b137e)) (q (w 0xbc44e18a9f139e 0x16c427b41ab8a72 0x14e607f832a85e3 0x1bf22c2c6e91975) (w 0x3bc19547018dd2 0x2040bd478f8466 0x8cc58148558ace 0x281429389f69103)))) (q (q (q (w 0x1cfc4fb48cf93ce 0x1cfc51648f39342 0x29224c1ca29135e 0x294c19d49b381ca) (w 0x3400b87fa9387 0x30f2527c9f10026 0x1bac28c851b084e 0x1a3620a868c94ab)) (q (w 0xd2a3bbc2ef0eed 0x1b945c44a7d8dda 0x2a7e2ad86f6953b 0x2332559c0390479) (w 0xb1c1264b89874e 0x2172126c6290c5a 0x1a5419c4c0f8c1e 0x3ac1d446958d36))) (q (q (w 0x5c4144c3d81ba 0x311645c800d0026 0x1d6e26c80f50eb5 0x2b5e2d484db15ad) (w 0x312e25e84c10025 0x314e322864b142d 0x32261b786c70de5 0x47c3718a530671)) (q (w 0xab264eca3b0ec6 0x16fc4f94ca186f6 0x16fe06f80e511c2 0x30c650f800d1861) (w 0xa2a653c1cb08a5 0xc82657c0350056 0x195c60748439086 0xfd62d783f4981f))))) (q (q (q (q (w 0x28ec19d80470a19 0x49c42c88510f9e 0x18b453589cc996b 0x24c449d840f05d6) (w 0x86410a863d0ca6 0x1f345888184996f 0x6163718a57024a 0x1bca65ec6611215)) (q (w 0x326a65fc163168e 0x1ccc49d4c9b8dd2 0x1ccc48b4cc1922e 0x250a661c93b0736) (w 0x1be2662ccc30e52 0x33263748cc78cc2 0x2482665cbbf1259 0x14f437e8ccd8cbe))) (q (q (w 0x51c1c64ccf8a46 0x24a429a8ccc871b 0x1bf46678925071a 0x24c21c6c6e90a46) (w 0x2d6c58c4cd18ca6 0x18f432f892100d6 0x1ac207869c9633 0x72c58c86f88d3b)) (q (w 0x8ec3eb813d11ce 0x230c02881110dd2 0xe3466289170732 0x1c9c496438d9606) (w 0x250c1c680491633 0x17a43fe438d9986 0x85c36f84cd0e76 0x2aba2f4c6c90432)))) (q (q (q (w 0x17a44948b190aa2 0x1f5c0828925199e 0x24c41c680d5018a 0xe645c888c304ba) (w 0x250c37489350422 0x14466289171986 0xc3449a82111766 0xe3666289170dd2)) (q (w 0x242c5c883c71891 0x8446628917071a 0xe36374830d126a 0x24d45c88cc5122d) (w 0x844374838d0f4e 0x1bec2b48b18871b 0x227466189430dd2 0x103c316438d871a))) (q (q (w 0x17a610c82150dbe 0x147239dcad519a2 0x1a0c31547d78276 0x14e430a8c1e9633) (w 0x2d6e39b893a8c2b 0x24ea5d9c2ed1399 0xe3460fc93f0e56 0x2d1e5a38168871b)) (q (w 0x5a213ac25d04e9 0x2d6c4a14cc580ca 0x333e433862a96b7 0xcea668c6bf0655) (w 0x15245744cd3823e 0x1b3c5d44cd589aa 0xe3448986e11262 0x1226244840699af))))))) (q (q (q (q (q (q (w 0x336666187271285 0xcbc4904ccb9996 0x159408f8931124a 0x227437285230ab6) (w 0x8540dd86f90dfe 0x21d43d788e699b7 0x1eb419d8bb3024a 0x1242f488350f9e)) (q (w 0x197c48589311242 0x85c10a86610ca6 0x18f466b89350422 0x244c665892919b6) (w 0x245a108c93b071a 0x330c4a182110e52 0xe3639d87a28423 0x8461088cd91259))) (q (q (w 0x1cee10c82151631 0x2d6a473c5991655 0x846108893f1986 0x5a249ac4d917e9) (w 0x15845744b1983ae 0x2d6e392893a9657 0x2d96109821516c9 0x1bfa5fac55b0dfd)) (q (w 0x1cec4984cc38abe 0xdac5b2473b8dca 0x17a4498865b1216 0x334a665c211121e) (w 0x243c10b821506b2 0x158c37f4cd38422 0x33661ad86f299af 0x334a66dc6610375)))) (q (q (q (w 0x243c109868b1522 0x159437b4cdd8422 0x2e362b38b8c99bf 0x5dc0b980810ad9) (w 0x332e66589208adb 0x2ca2670c36b1979 0x1fdc5888bc70e3a 0x20d441688330f9e)) (q (w 0x242c20785e906ae 0x85c32986611262 0x243c366863d0432 0x8662668c1f0422) (w 0x84c10b8765063d 0x84e108890f06ae 0x85e60f82191999 0x103c42083a11185))) (q (q (w 0x15a42b5892d1242 0x1be437f86e51262 0x307c108890f042e 0x337444e8b5b1286) (w 0x86665b8920842f 0x242c39d82131069 0x1bfc544863d1276 0x248455889130df6)) (q (w 0x14ac293892d113a 0x243c36685230a4a 0x3302109cc1f0422 0x24ea109c213042e) (w 0x18f466542178e62 0x2d6437d86f90aca 0x2d843dd87bf15aa 0x24b45588049113a))))) (q (q (q (q (w 0x1ba4664890b042e 0x243c60f82131226 0x2fd449242138422 0x103c59942178426) (w 0x24c4490889d0b9a 0x148c2af85631226 0x1be437f86e90dca 0x2494108890f042a)) (q (w 0x85610b892d0426 0x32ec49242178cc2 0x86239dc6e90426 0x2d9210cc2150cbe) (w 0x1bec2af8921071a 0x84c49282171216 0x227437482150c7a 0x1cec44e8ce10e76))) (q (q (w 0x84e10a8211121e 0x84448783571979 0x21d410383d8871b 0x2ecc44e83b105be) (w 0x1eb46698bc7139a 0x245c2f488350f9e 0x86449d89311242 0x85c48586530cbe)) (q (w 0x18f41098913071a 0x2040ba4213842a 0x85e24e8608842b 0x1fda10cc20b167a) (w 0x84c60f438d8e06 0x9d637682748427 0x24c436a8653127d 0x1b3c37c82130dbe)))) (q (q (q (w 0x84e10986d5127e 0x17a61098abf1251 0x844487836b16c1 0x84c4e089288e77) (w 0x230e33085e890eb 0x24841b5864f16c9 0x243c2ab8555113a 0x24ec10989290422)) (q (w 0x230c48587bf16b2 0x84c55589288423 0x313449442118422 0x1cec65e42138426) (w 0x21d44928213113a 0x5f2108c5e90422 0xe4203421380f2 0x8461088c1e8073))) (q (q (w 0x17a626a8547067d 0x18320d5c1ab1151 0xf8c3f1460d87c6 0xf8e1f187f28e77) (w 0x32c23f1c48f12d1 0x153c0a147f389aa 0x21d661f81aa8287 0x10fa193c549064d)) (q (w 0x1b94592443f8ac2 0x22763768b8e8a93 0x3252454c6d51489 0x196454e48c38906) (w 0x36606c87569217 0x2a123abc6e317d1 0xd644d9490f8a9e 0x245e36689bc9227)))))) (q (q (q (q (q (w 0x20e248fc0ff123d 0xbbc38446698cd2 0xcbe293832e8e13 0x32d241cc6df1761) (w 0x1b8c4e149218dc6 0x224003808a924b 0x42c004810e8113 0x42e187878e8117)) (q (w 0x43e4b080751575 0x16462c8859708c5 0x1e3e1a38afb1159 0x32241b7891710a5) (w 0x32241b787b49253 0xf8c42447b58d8e 0x24c65ee84e6925b 0x23323a6c2110e99))) (q (q (w 0x1acc30a493b8b72 0x18562b186fb0d62 0x24963b18a3b1249 0x182249fc0f510d1) (w 0x292c5194943898a 0x103c314496982c6 0x26f608f81649367 0x1c8c51549c386ca)) (q (w 0x309c19c49cd8e56 0x3c003810c948b 0x1b7c207850c953b 0x2afe0828c329557) (w 0x2bee09083090675 0x8443a7877501d9 0x1dd6157822a81db 0x22a2592c0fb18c1)))) (q (q (q (w 0x5f2599c8d1180e 0xea5adc55d0416 0xe6c202861f0fc6 0x3fc03c82311846) (w 0xf942e284fc8463 0x288a3f1c46708e6 0x1ddc39cc7a90e72 0x1f8c028828b05de)) (q (w 0x8cc195821f0d7e 0x8c407f81710216 0xe641c5839b0ac6 0x94c39c8b9096c3) (w 0x1c40b983d70516 0xcac10f86bf0fc6 0x8c407f810b0466 0x2d841cc839b0ac6))) (q (q (w 0x1b5436b898a8e73 0x265c3718a0296c3 0x94c1454b6196c2 0x2e3e119828a96cb) (w 0x1c4085c10b1055 0x2e3c129810a9763 0x1ddc5c882311762 0x1ce44978a0b0716)) (q (w 0x1ddc5b282ac8217 0x3443f1847500e2 0xcac10f86bf061e 0xe6c1c583990466) (w 0x42c11880ff072e 0x12ec25b89e28217 0x3400b883a8463 0x180a25dc8910026))))) (q (q (q (q (w 0x151c1784217842e 0xb5c15c8ca08e73 0x6c60e18aa30362 0x1f8e025804f0a31) (w 0x108637584210561 0x2aa23f2c7e50831 0x224610885d30bae 0x3251bc303146d)) (q (w 0x1c42551c4c3097e 0x7440b34aa98cfe 0x8440474b658232 0x212e108884a811f) (w 0x1d3a3e1c2110f85 0x844002474f8422 0x1d461088750800b 0x1d4a1d4c2110751))) (q (q (w 0x8443ac47538422 0x1ece10887b28eb3 0x1ec2278c21109e1 0x84408947b18422) (w 0x220e10888828227 0x30f2421c2111085 0x198438042118422 0x22ec2b189f28e03)) (q (w 0xd9e1b380b0971f 0x18b25cec65f1739 0x306c50b4bb18826 0x18da5d9c65b0cca) (w 0x183c12c8bc78cae 0x2fd603e828a97d3 0x25a23b4c74f0ed1 0x2832603c6e3023e)))) (q (q (q (w 0x20aa60fc7330e6a 0x282c00b800d0026 0x30ce1d48462984f 0x146a0eac36d03a9) (w 0x30f626e86ef027e 0x336261fc72b1175 0xb41464c618dae 0x14cc2834c958522)) (q (w 0x1ae635c87109943 0x2a3645d8a8d1159 0x275c658c1cb0ef9 0x261c4b688f711a6) (w 0x73c0eb88c0996b 0x32f604680b0996f 0x33062a2853d13e9 0x332e07280df11a9))) (q (q (w 0x333610585530c11 0x28ca59dc21d1675 0xee428c4cd38a56 0x102c6504a5594aa) (w 0xf8a650c6d10bae 0x336620784110422 0x25a2094c7510251 0x25a66ec1d10232)) (q (w 0x1b3452f42bd857a 0x1d1439b89b099c3 0x33961f78c3299c7 0x101c017803702f9) (w 0x13fc0158456880f 0x47c19c4ce787fa 0x33a618086e306b2 0x1b6c2ed81190a15)))))))) (q (q (q (q (q (q (q (w 0x33a44c983c91206 0x20143fe87cf1476 0x19cc64949038762 0x186401c861a9927) (w 0xe633a867108d6 0x5f2675c73b0fe9 0xa0a676c17b018a 0x91c58647c58f8a)) (q (w 0x33c63958a1e99df 0x19c405d4cf39446 0x1c9451340bb8cea 0x33de0e7816699eb) (w 0x59267cc0e502c9 0x1c9450f4cfb8f06 0x33fe35389b299fb 0x1ff43b28ad50642))) (q (q (w 0x149c07484eb100a 0x27c44f086cd099a 0x1c442c785b11746 0x309a680c6770ce2) (w 0x11c42358d038e62 0x1246804d0588ea 0x1a0c36c86431a0a 0x27042e14d0791be)) (q (w 0x25e46838be3177e 0x289c1d0839b0e22 0x11c4235867719fa 0x287c4ae867108ea) (w 0xaa43d44cfd99e6 0x34263c08ca69a0f 0x16c44f84d0b8f82 0x27c42d88d049a1b)))) (q (q (q (w 0x30344f04d0f8d9a 0x15a4144866502f6 0x27c42e180e90376 0x163c1eb847508d6) (w 0x25e433b86710e22 0x27fc1d088df1a0e 0x289c6788a23189a 0x16c46814c0d99fa)) (q (w 0x11c42358d0f181a 0x19c43888a1f08ea 0x289c68389790cee 0x159405d85c2981b) (w 0x18f432086ff13c2 0x170a05dc47508d6 0x11d423585650abe 0x296458484429a1f))) (q (q (w 0x1b345df89ff081e 0x11d423589f10b86 0x156c6814d118b1e 0x278425c80671a22) (w 0x11c423585231a1e 0x2ec46f80df08ea 0x25e46068c45188e 0x288c3888d070742)) (q (w 0x19c433b8a2719e2 0x11d423882f90976 0x1c9467e8a1f08d6 0x2bbc18f4471943e) (w 0x11c43298a14981b 0x285433a86730a92 0x1422238ccf308e2 0xea43f24549823e))))) (q (q (q (q (w 0x186c55986188ce7 0x2ace6868a0a8fcb 0x2c2678c1210a15 0x1441304cfd8092) (w 0x98626a873880a3 0x1ce62d884d51909 0x11c44d58745143d 0x343629186fe9a07)) (q (w 0x288c2ad85650071 0x1cd450540399a06 0x1bfc23889ab0072 0x1f0a01ccd031446) (w 0x172a688c303060a 0x103c64045cb8ea6 0x1b63b4806c9903 0x1da620b81271801))) (q (q (w 0x2b54600caf1066d 0x198417d4d138f9e 0xaa41518d031446 0xa1201cc03908e2) (w 0x2b5464042a380d6 0x76c55942a99476 0x1de43dd81630d02 0x103c341811f1072)) (q (w 0x37c4f080bb13fe 0x237c6878a150dce 0xe844bc8b230df2 0x19dc5138d070e22) (w 0x1bfc2918671143e 0x287c0dd8d048177 0x22e439280ba85f7 0x26aa05dca1f05f6)))) (q (q (q (w 0x287c05d84718e66 0x2ec1c389928177 0xd6437489928177 0x2ec68389790df2) (w 0x287c17d88b90e4a 0x22e205dca1f08e2 0x3a406f89f11976 0x32ec2b485c285f7)) (q (w 0xc724d5c47508d6 0x1d7c30f4a238446 0x170c0b484f30ef6 0x11d423585ed03b6) (w 0x148c46f86750ce2 0x1b344818a5889e7 0x27c44ff83d9099a 0x282c2ad85510bfa))) (q (q (w 0x19844ae806b09e6 0x343c4d589e11172 0xe437d82fb0a46 0x19c4388858f0176) (w 0x25e41d088df0cee 0x340468240398736 0x2ec31e8a1f0d06 0xe436786e713fe)) (q (w 0x237c4bc8c93142a 0xcba01cc3a10736 0x33d217dc247023e 0x2ea01cca1f0072) (w 0x16144c940bb8cc2 0x170c1b583571172 0x341c38883a112f2 0x11d42358677144e)))))) (q (q (q (q (q (w 0x2ec67e895d0ce2 0x33f4505873d0072 0xe650f80390176 0x11c205dc2230509) (w 0x1ec201cca1f0072 0xd411e41138226 0x11c62e6854888d7 0x11d611f80570521)) (q (w 0x592279c7c30c59 0x1fd206bc11501ae 0x15263a985d30bae 0x33ca2e1c0e51251) (w 0x4741d440398072 0x13142b84671822a 0xf6233ac6050c06 0x89c3ff46778792))) (q (q (w 0x40e0818b7c8ebf 0x59245cc1270ea5 0xa0a46fc05b023a 0x240e20c8041008e) (w 0x19bc14e87711091 0x1ee440b85a4853b 0xa76336829c8ee3 0x2e22494cb3f1361)) (q (w 0xb04127495d8736 0x1812160c281050a 0x16c0b24979898a 0x11e02382809327) (w 0x212411582970615 0x1e7c3cd85770582 0xf8c035840b1106 0x19c43a687510eb2)))) (q (q (q (w 0xf7c08e8115023e 0xa7423e8a3b0a0e 0x47408a811f000a 0xc2e51d850707be) (w 0x8ac1418295049d 0x2dca115c2c10eea 0x103c3a6424f8e5e 0xf7c08e81150616)) (q (w 0xc2e23e8a3b0a0e 0xf44494c7231251 0x266413989089357 0x278436189aa93c3) (w 0x7c0138281047e 0x13ac276839b0616 0x21643d683170d8a 0x47c08888531526))) (q (q (w 0x1b542948b330232 0xdd44548851099a 0x3841cd89288d87 0x1b0e12783d10d86) (w 0xa745bd849508c5 0xf7433880050e9a 0xa762828115023e 0xf4c4d485d70ee5)) (q (w 0x17bc38585a51026 0x21fa494c3d31636 0x75c4d2899f12f2 0x163c2e4892903b2) (w 0x9c14283f107ba 0x17bc0e4801f0f5a 0x237c23e829d1672 0x215c3f684ed0af2))))) (q (q (q (q (w 0x1e0c36a831710a2 0x14a436284eb10b2 0x22a44298a93099a 0x2782494c6c306ea) (w 0xa0411f839b0e46 0x24a445488590f5a 0x46414e801f004e 0xc5c36a8111023e)) (q (w 0x15e442b87ed10a2 0x21643c188df0d86 0x1b1427584ed08fa 0x214c54984cd0a52) (w 0x223a494c3751152 0x2c5c4ef8a0912f2 0x18403281c90bde 0x59465f849700d6))) (q (q (w 0xf7423e89290a1a 0x13ac27685790b1e 0x14a426686d50d8a 0x214c54988590f06) (w 0xdd445488511476 0x26c22f7c6c30b92 0x1c8c39788cd074e 0x23f2361c5ef01c2)) (q (w 0x2cfa447c1ed040a 0x17bc07086c30e46 0x1b0e3958a1c8bdf 0xa0a300c6011411) (w 0x1d32494c2810eea 0x2c5a4bcc01f086a 0x59424b801f086a 0x334c2bc84358a1a)))) (q (q (q (w 0x133427584ed08fa 0x2786397894a9357 0xa0a2f7c5ef18b5 0x1cbc4b342c7858e) (w 0x5c41849f181ca 0xa0c16280b493ff 0x212418187b305c2 0x24c0f384610aee)) (q (w 0xf0439040938b4a 0x28dc337829b0cd6 0x89404985951106 0x10cc205860d0582) (w 0x25e43a68169081e 0x1d943d687830616 0x47c43088590ede 0x20643ac83d10232))) (q (q (w 0x1f4c3cf87950ce2 0x4543a7876b0ea2 0x28ec36a850707be 0x11f4599811d10a2) (w 0x14a436284eb09da 0x22a44298a93099a 0x3941b940938e46 0x177c4ff40938126)) (q (w 0xa430284a9013e 0x6bc43d867d098a 0xe7c464823d03ae 0x25cc4b6897f0742) (w 0x27e01c81c911da 0x2d616f858f063a 0xa1405a831d1785 0x13b41f683f1004e))))))) (q (q (q (q (q (q (w 0x38c0308b3909d6 0x46412780930036 0x14a426686c51666 0x21643b287ad0f06) (w 0x32f445488531526 0x24e37881510bde 0x28ec4bb829d0869 0x212205ac3dd11be)) (q (w 0x25e4337866d060a 0xa6e28681651356 0x12540e4860108c5 0x2dec2b88169095a) (w 0x19c43a6843100d6 0x54428081150a0a 0xa6c1ee88df0b92 0x237c51d84e1016a))) (q (q (w 0x11f41ee858f0af2 0x1b1426684eb09da 0x21643c185290daa 0x1fb442888531526) (w 0x17bc65e88a910ae 0x2d604986f102a2 0xa6e05a85ef13e1 0xa6c59b83a1179d)) (q (w 0x2d62f780b501ca 0x27a14dc3d312cd 0x6d400d829b0e46 0xfb42c780931672) (w 0x1e0c0b283f109d6 0x13b4013828505be 0x214c54984cd01c6 0x21643d686c50a52)))) (q (q (q (w 0x5442f78cbd1152 0xc7405a80610de2 0x2d407184ed004e 0x1d9429484cd0d8a) (w 0x22a44298a9310b2 0x1bc40a885ef197a 0x21643d6830a8127 0x13b459988510daa)) (q (w 0x133429486c509d6 0x27e45488531526 0x13ac04f85f11671 0x2a4c42c87830d8a) (w 0x22a4266852910a6 0x17cc23c874c813f 0x103c20a859109ce 0x1d643cf879b0456))) (q (q (w 0x54c0aa86710ea2 0x1b144bb809f01c6 0x214c54988590f5a 0x45408f8857103e) (w 0x141c1ef8b33023a 0x28ec26686d50a52 0x118a04fc8a910a2 0x454338874d0816)) (q (w 0x5a205ac3df023a 0x13b42cb89790be2 0xf7c04f80e509d6 0x2ccc2838115023a) (w 0x14a426686d50d8a 0x214c54988590f06 0x173445488511476 0x5442f78cbd0126))))) (q (q (q (q (w 0x27e4f080938de2 0x164c46383a112c5 0x11f44ad80b50b2a 0x38e013831c816b) (w 0x2ccc283809f016a 0x28ec42c87650daa 0x39427584ed10a2 0x133429486c5128e)) (q (w 0x32f445488531526 0x24c37881510bde 0x118c0718670813f 0x1e0c36a89ab0bae) (w 0x214451d88590eca 0x13b423e895b129a 0x27c2bc84cd09d6 0x2a4c049894701ca))) (q (q (w 0x17bc65e88a910a6 0x1b1429486f102a2 0x2d6039880a813f 0x91c3a680270501) (w 0x30ca071c979081e 0x27320a9c3f10816 0x93c0aac3730736 0x8ae3958a0c836b)) (q (w 0xf0c1e3821d0559 0xa6e01c834d069e 0x30ca14ec72d0455 0xb1607385950b42) (w 0x2122011c01d0045 0x6d2185c66f0cda 0x1cac33d43d3862e 0x117e22f87030e42)))) (q (q (q (w 0x30fa230c72f1635 0xb843d84479813e 0x12a63918a1085c3 0xc722f7c7231449) (w 0xedc22f4601844a 0x38c3ff81530532 0xea4112883d0e9a 0x1f3c18081210d12)) (q (w 0x218442c87650f5a 0x214451d8507008a 0x13b423e8b330daa 0x133429486c509d6) (w 0x117e45488531526 0x54c66c87031091 0x1dae06e84cd07de 0x1c8412384990cf5))) (q (q (w 0xedc1838705066e 0x89c22f42998532 0xb1a19bc689060f 0x1ec41df87210586) (w 0x15dc11288490606 0x103c0a982c107c6 0x21643d6874d12f2 0x13ac276847d10c2)) (q (w 0x1d4c4298a930d8a 0x1143a8879f0752 0x22a44288a3b0a0e 0x2ccc26686d50a52) (w 0x141c02281ab0252 0x14a445488511476 0x4a659984cd0daa 0x4a609483050641)))))) (q (q (q (q (q (w 0x1b0c36288590eca 0x89c18e42c39152 0x21643b282c3058f 0xc2c18342c39152) (w 0x1b1416183010d12 0x21440d584cd0daa 0xb0e45488590eca 0x1cac183c3a111c1)) (q (w 0x103c16043bf81d2 0xb0e1df82c28583 0x1ffa14cc72b0531 0xc7c1dfc301044a) (w 0x27c16142998532 0xf8a161c1b5049e 0xf4c5e7445f8752 0x1d9416344998586))) (q (q (w 0x1b1409488a910b2 0x22a42f788590eca 0x11ec38187f48253 0x336427384451092) (w 0x15c4f3840b0ed6 0x82c0bb81730ace 0x3542668a11117e 0x6ac07580dd0ea6)) (q (w 0x44436283190e46 0x17bc42b87ed1526 0x141c0948461008a 0x22a442988511476) (w 0x1b5426685291666 0x15c16089e6858f 0x82c0bb81730ace 0xb1c3918a11117e)))) (q (q (q (w 0x3743a8879f08c2 0x6ac09480d501d6 0x11442c87ad0222 0x13342948a3b0a0e) (w 0x1b5445488511666 0x21643b283368253 0x20f414c42c19152 0x48416080eb0422)) (q (w 0x12642f781290602 0x218428380450586 0x21443e787651476 0x1b144548b3310b2) (w 0x6ac29484cd0daa 0xdb44b94045813e 0x1161e980450092 0x112094c39b1145))) (q (q (w 0x102c1f940458e5a 0x204c40b87730fba 0x33aa14cc47d0b4a 0x2122160c40b081e) (w 0xe844c042c38c1a 0xb8c3d842c79196 0x11fc31042e385ce 0x167c2c987f48633)) (q (w 0xb8617282e0866f 0x1d321e9c93b1349 0x11fe27584ed08fa 0x1a2224cc70f0c3d) (w 0x26b22c9c0eb044e 0x288c0d7459f8736 0xfbc20881528bdf 0x143409182108c43))))) (q (q (q (q (w 0x13341f7862108c6 0x48e2ec85d501ba 0x11a33dc1f51181 0xfc14040478082) (w 0x11e023850d0086 0x26544828a8118d1 0xe445d893d135a 0x1cbc2e685db1456)) (q (w 0xd2a3b7c045013e 0xa0a3d8c21f043a 0x1cac3b747b380ae 0x1d9436285808edf) (w 0x1f4e1b688a910b2 0x143419d82470ce5 0x133409285d90246 0xde2091c0dd0602))) (q (q (w 0x8943ff83b70e0a 0x1c7c31743798602 0xc7a339c24719de 0x174c0c3c18706f2) (w 0xc041858a3b0246 0x143c280e9099a 0x24b2091c1ab01ba 0xcec19c82470e3a)) (q (w 0x15d42ed818686f3 0x2a4c3e7812309ce 0x1b54428830b10a6 0x143c280e90d8a) (w 0x164c02287d301ba 0xc0449088590eca 0xdb426685291152 0x1c8c04f81ab0ede)))) (q (q (q (w 0x104402e8440800b 0x48e123862e813f 0x61e38d86830585 0x24a41f987df0f35) (w 0x143401f80430886 0xb0e0008497092a 0x17449480430a19 0x1f4458b879b0822)) (q (w 0x1862000c0010586 0x36c162405d8d6a 0xb1638e88488587 0xc2428683390582) (w 0x175c23183a90242 0x2cf42b3896d07e2 0x25dc000872f12ce 0x6ac36a89731146))) (q (q (w 0x21643d687cf0b92 0x215c3f688511476 0x13b423e858f0af2 0x133429486c509d6) (w 0xd8c45488531526 0x164e09089d4892f 0x1432162c309058a 0x7c14084190662)) (q (w 0x21241d4802707e2 0x28ec266860d058a 0x7c14043098bae 0xcc657d83a9004e) (w 0x7c14282e70b3d 0x1c141d48891004e 0x91c3068309058a 0x118c3f083310482))))))))) (q (q (q (q (q (q (q (q (w 0x133400087d10f6e 0xb9e2eb8a3b0356 0x1cbc173839b1351 0x1eb43e786d5092e) (w 0x215c3f6885110b2 0x13ac276847d0af2 0x2a4c26685290d8a 0xb9e1b188a910a6)) (q (w 0xa1417281e90341 0x2244013801f0042 0x1c140c4872f0752 0x91c3068309058a) (w 0x1f843c283310482 0x1edc3dc84630f2a 0x42eb87710fa2 0x11f42ed82e7144a))) (q (q (w 0x1b1427584ed0af2 0x6ac29484cd0daa 0x21643c587ad0f9e 0x214451d88531526) (w 0xd8c45488570fda 0x62600e84448043 0xab20d0c67f0479 0xe41e241e98072)) (q (w 0xb9601c878c855b 0x2cd2173c0390eb9 0xe41ca43098072 0xe4601c83908663) (w 0x2e421cac03915fd 0xe41ce43c58072 0x106601c8c0a873b 0x30ba14fc039053d)))) (q (q (q (w 0xe458044978072 0x1c1601c8bb68c1b 0xbda006c0390019 0xe400942f78072) (w 0x5e01c80168027 0x2f8238dc0390f5d 0xe44c2471d8072 0x1dde01c87768ebb)) (q (w 0x2a8a3c2c0391895 0xe40d8478b8072 0xe601c8b3a8363 0x1dc4076847b0311) (w 0x27e0d5809f0586 0x1b41378ae705c1 0x167a036c1ab0ea6 0x1cbc00283730e56))) (q (q (w 0x173402240ed84ca 0xfc494418984ca 0x1dd4481850d0086 0x1c8c3b7403f808e) (w 0x1cec162404384ca 0x423187f50752 0x1c8c51285d30bae 0x14a436a86c5099a)) (q (w 0x11404981ab000a 0x1eb43e780ed04ca 0x1fb44288a3b10b2 0x10c1b188a910ae) (w 0x4ac4054001804a 0x316463c8177004b 0x284453889e70ace 0x1c8c0c1897f117e))))) (q (q (q (q (w 0x114280800107de 0x3b41328093000a 0x112000c18901aa 0x600082650bb6) (w 0x39c161809f007d 0x1dc43ce87d901b6 0x1436a84630fea 0x21643d680930356)) (q (w 0x215c3f688511476 0x214c54984e70aea 0x14a436284cd1152 0x25fa01fc265008a) (w 0x26c401f85a1167e 0x3b413280050e46 0x2a4c00084e70312 0x10c1b188a910a6))) (q (q (w 0x175c29486c5099a 0x237201fc265008a 0x28944d485a30732 0x4273803f12ee) (w 0xd8c45488531526 0x14a436284cd0086 0x60768265000a 0x2a0445981fb1135)) (q (w 0x7f410588d8807f 0x44455589e68087 0x15c0be81730ace 0x1da43a787991252) (w 0x28ec56a8afb0046 0x216442887cf0f5a 0x29c41b182471152 0x1dbc45f8a110bb6)))) (q (q (q (w 0x35400081890e46 0x11429486d5099a 0x99404981ab000a 0x34418400181da) (w 0x1c8c010876e8047 0x11404980010b9a 0x63978265000a 0x2092002c2c309d9)) (q (w 0x1e14010c00d002e 0x11e00b880a808b 0x130425e8785001a 0x5c00988268127) (w 0x7b4470409f801a 0x60406140db935a 0xc041ad89208187 0x2302076c21101cf))) (q (q (w 0x60644788d903f6 0x8e00b80130045 0x60e10f821b0655 0x10e56280e90085) (w 0x1fc20c4c38f0eed 0xf62137c00d002e 0x7cc55042c38eee 0x125c3bb896a85c3)) (q (w 0x13340764363871e 0x10428640ed8a52 0x8cc3318c7a8083 0x1da632b8a628e77) (w 0x11e0068013008d 0x25ca10ac5670429 0x14323b7c8b301ca 0x3944bd47758822)))))) (q (q (q (q (q (w 0x3a4451478d9176 0x1dd23cacb371132 0x19ec46c4775824e 0x2c47a467b959a) (w 0x2eac1a7479b802a 0x15c2bd479d843a 0x7ac478457b9066 0x7ec47741eb85c2)) (q (w 0x4640e58cbe8f5f 0x1d323dbc6d506de 0xf340f447b9804e 0x62433b43cd879e) (w 0x47c1b28b328313 0x1f4e013847e8cef 0x3400b80130031 0x1f7644089728fb3))) (q (q (w 0x20c20c5c18b0361 0x188400241b18626 0x14a436284cd0816 0xc1406140058b2a) (w 0x13b43e983228187 0x19f433f80968817 0x4c137467f8076 0x86009802084df)) (q (w 0x26323e9c3c303d1 0xe843ca47af8f5e 0x6260fd81888fbf 0xa7a0c5c12b0315) (w 0x1f861cf838f0eee 0x11423e9c3c70fa5 0x7422044518ace 0x339200ec3f109da)))) (q (q (q (w 0x2a4c00e47f187e2 0x7642b87ed10a6 0xe323eec7dd1319 0x185c5f4438d87c6) (w 0x8a1f1c6ed181e 0x22ea3fac5df0bca 0x1f844cc47ff81ca 0x263439787231302)) (q (w 0x5ca409c91511de 0x5ce06a80e90cf6 0x28ac49e81891359 0x205e391872f0e56) (w 0x176c40cc72b1209 0x1cac4f14817902e 0x173440b822a903f 0x204e2ed85cd1026))) (q (q (w 0x252c40bcc15092d 0x252409981f5121a 0x23ac39189630e5e 0x176c409847912ae) (w 0x11e600085c90b9a 0x2732409c38d0ee1 0x93c105893d06c6 0x9cc3cd483d8e56)) (q (w 0x2412139c011043a 0x28ac139879b8312 0x4444d688bb0232 0x2ccc1b788ba84e7) (w 0x20f4397872b04e6 0xa743918479036a 0x9ce0008c5b182e 0xfc43f883a90719))))) (q (q (q (q (w 0x11e633d856c871b 0x234c4cf83a113cd 0x85633d8479042a 0x85445387df117d) (w 0x118a10ac0d509c2 0x7421d83a908f6 0x7642b87ed0fe2 0x13b4191847d0f71)) (q (w 0x3a410a895e8753 0x140400e83a90877 0x39c18b80010de2 0x2a4c3b2832d012a) (w 0x1cac391872f10c6 0x13342eb85d30e5a 0x444674859310a6 0xd6c38c83390a0a))) (q (q (w 0x21643e786d50602 0x1b14294827318c2 0x1fc421d401d836a 0x44400e84e709d6) (w 0x1c642c9833919d2 0x1bc428085d30bae 0xd6c18b80010daa 0x25426680e70602)) (q (w 0x218c4298a93065a 0x14a463088590f9e 0x1cbc13981b50d8a 0x76396872b0e46) (w 0x15c222847b1025 0x1b5407684e502e6 0x1c8c42b87ed0602 0x142078ca10222)))) (q (q (q (w 0x28ec59488531526 0x48426680e710a2 0x2541ad801d1666 0x1f3c431872d065a) (w 0x1b142948c6110b2 0x13b445d8273036a 0x1b54650840f071a 0x25426680e70602)) (q (w 0x1cac4298a93065a 0x214451d8b290cee 0x48429486c518c2 0x6d41ad801d1666) (w 0x3a410a400584e6 0x14041d480ed862e 0xcb404a8301099a 0x1bc4002895f1526))) (q (q (w 0x214c26680e70002 0x21643e788630eca 0x1cb439587230e5e 0x14a43628c610cee) (w 0x7459981210222 0x1613981b506b6 0x13ac3b580ed12bd 0x2ccc088800509ce)) (q (w 0x1cb400e86771652 0x218c39787230e56 0x21443e78a931476 0x39c04a885910a6) (w 0xcb41ad830118c2 0x133428081b504e6 0x14a436a86c50de2 0xe72000c6c30002))))))) (q (q (q (q (q (q (w 0x5f2002c41905de 0x2c0c488401d850e 0x199466f40e78436 0x238c07088bc81db) (w 0x8562b28a88836b 0x9ce46080e11135 0x1dc2002c2050009 0x1fc4276428788fa)) (q (w 0x196c591438d9526 0x10ee1178b4e8753 0x11e625f84c31099 0x13342768b531491) (w 0x1396547875688f7 0x26aa2b6c5e51099 0x1f3454987811622 0xb2430646778f8e))) (q (q (w 0x198c3b5c28f0526 0x202a3b8c2330102 0x1daa3dcc07900e2 0xa3a3b5c233159e) (w 0x33ec4084813847e 0x186c01b8488907b 0x1acc19584898c3a 0x92c21648498d5e)) (q (w 0x76c4ae4857882e 0x204e111881290c3 0x2f4200fc01f09d9 0x105c3c948638b72) (w 0x219c43586a09103 0x1a1c283880d1622 0x2f2a343c4150bae 0x2ffc50648838002)))) (q (q (q (w 0x22464ca888f8dd2 0x2242454ccc91149 0x1e9c30649038e4a 0x26ba494c1111243) (w 0xe6c417492d8e66 0x44418a2d1277 0x8cc42486f89107 0x25ae10a894d8cc2)) (q (w 0x44bcc7311451 0x27563988994930b 0x2f9a4f0c00115b1 0x1ccc51549f19476) (w 0x13844b58c1e93ff 0x25ac4414a0b9106 0x19942b74a1589c2 0x288e270896a943f))) (q (q (w 0x289e4f3872513c5 0x2844538c7251419 0x2a2250aca15151f 0xe6c4d24aa18ad6) (w 0x285450588831446 0x282e3938a2a9107 0x288e4418a158e62 0x167e39a87310b3d)) (q (w 0x25fa441c8831446 0xce2511c88317be 0x20343e7886719fe 0x2a8e3718aab1022) (w 0x2ace2d485b50045 0x23b42ed83bd0d41 0x2c44433886b0fc2 0x21dc4518757101a))))) (q (q (q (q (w 0x1cc44b98ba30376 0x1bfc4ba85231156 0x259439989670752 0x288c4bd8661070e) (w 0x1334441897d1222 0x4c401248778002 0x117424d83ae804b 0x19dc67443af88b2)) (q (w 0x175c3f84883823e 0x1e0440189aa9447 0x26ae3dd87c11476 0x2b3608f8ac58d02) (w 0x8d41ff83e1075d 0x204331884f026e 0xc743de8162846b 0xf8602a83e6875f))) (q (q (w 0x328a573c23f0675 0x2bfe341840f1072 0x195c19d88130d15 0x273c36686771356) (w 0x195e180835901ca 0x204e07286cd1589 0x1102562cc0f1431 0x2aea580c0570fe2)) (q (w 0x1b3456e4b1b8626 0x2c8425b881c95bb 0x7f410388e3112a 0x45e6481d8392) (w 0x2cd639e8a0e9667 0x2cba59cc1cf1129 0x2d7c40281b70f9e 0x1b3426684eb0682)))) (q (q (q (w 0x204a0dbc11901ca 0x1a02409c11f0dc6 0x4b41a74b2f8f7a 0x1b7c371898e9677) (w 0x3943668acc967b 0x2d3e32d8a16959b 0x198418d81bb151d 0x29e4623431b9666)) (q (w 0xc6e393831a96a7 0x2ed45b9c3591025 0xc6c5998cc9012a 0x8544c3431b90ee) (w 0x2d545084b89931a 0x2ccc45f8cdb16ab 0x1a044cc4b918636 0x2eae40287651992))) (q (q (w 0xd6411189ab1689 0x266463f8301023e 0xfb43308cc90df2 0x1b342668bab09da) (w 0x1b6c18d89d31666 0xc6e43b8b9101ca 0x2e4620b84151865 0x1494599800116a5)) (q (w 0xc6e18d852b0a4e 0x2cce1aa830115b9 0x1b3455c8a930815 0x143401382988817) (w 0x338419184ed09d6 0x1f3455c8a931622 0x1b3426683390f8e 0x217c51942998602)))))) (q (q (q (q (q (w 0x2024020816490bf 0x2b12020c11d0ef6 0x16d44264ac58812 0x176c4834bab8b52) (w 0x2ede4a089af0fc2 0x180c62885a91099 0x2f0e4f28a791626 0x92e125841716b9)) (q (w 0x13be180835509dd 0x2c4a5e7c41d0c75 0x2f4650789e514f2 0x2f7e62885df1099) (w 0xe7c1c782ad0585 0xed414c42c383e6 0xa661aa86e30ba6 0x283c45e81f51785))) (q (q (w 0x2f0c5e88bde9787 0x22f40fa89e514f2 0x2e443504bc3941e 0x9c3b48a190d06) (w 0xfb451483250446 0x327c276847d0b2a 0xe8447180e90186 0xc044e786cd099a)) (q (w 0x20443b283bd10ee 0x203443388091526 0x4945198b1110d6 0x1f844838363132e) (w 0x250445e820b0db6 0x283c4f08bb7135e 0x44bc80010636 0x1b6c2ed8cdc97a3)))) (q (q (q (w 0x17542ec828697bf 0xfdc02e87108bab 0x26e4408405d8cfa 0x47c37185d999a6) (w 0x17c033874c9373 0x2a4c0b084ed00b2 0x204440487830186 0x1b6c64f8cd30b42)) (q (w 0x46407286cd099a 0x2f444e7887700b3 0x1d7444a83a111c6 0x241c2ed83630392) (w 0x27844d789410312 0x244a02fc0010636 0xe8447181d7165e 0x14042708675112a))) (q (q (w 0x283c0fd85c902a2 0x163c52384ea8e9b 0x39436684cd0e9a 0x19d459c847a8e9b) (w 0x13840cf82050baa 0x283c0a889cf0a02 0x329a23dc58f0b92 0x6dc23d88e3165e)) (q (w 0x1c2c366874d120e 0x6de1ac811f01ca 0x265c5b0811f0bb2 0xc6c2808a0f00be) (w 0x27844d7887717a2 0x17e00089790002 0xa6223dc58f1261 0x223c45d45d5823e))))) (q (q (q (q (w 0x1bfc2b48a068bb3 0x2ecc45d86758752 0x1f34588850d1556 0x1b6c266850109de) (w 0x1d3607285d9132a 0x23f4259847b0315 0x20ac445892f11b2 0x1e4038807d0ad2)) (q (w 0x19ec0b9817700ae 0x22ec07480d50d9a 0x444093821108c6 0x17240d584cd0e9a) (w 0x26542e985d70bb6 0x21dc07285cd0bb2 0x1f3c277407180be 0x1fc43ba81271022))) (q (q (w 0x37436d84cd00e2 0x26542e985d70356 0x21dc07285cd0bb2 0x218c44d407180be) (w 0x278a0b9c76f1132 0x1c453c81731542 0x17c18d83170002 0x172443b80e901ca)) (q (w 0x281a038c5db0b9a 0x181a0b9c98f1562 0x1ccc038418b8ad2 0x118e2b48a0c80e3) (w 0x3a406a867b02ee 0x217c08881251176 0x26541808355076a 0x39436d805f0bb2)))) (q (q (q (w 0x1c6399807110ee 0x11ee1d48cc9131d 0x2cca038c73500e1 0x484259c1ab0fe2) (w 0x175c2e98299024e 0xc6c3858877099a 0x19d2277c1ab00e2 0x189c587467b969e)) (q (w 0x1f3c43587f70e42 0x20444048b110e06 0x103c3438b290966 0x217c09381210cf6) (w 0xd541da89e309de 0x54455088910602 0x17c43b86cd099a 0x26521aac0710db6))) (q (q (w 0x12ce02f85d909de 0x2d3c277c3871329 0x76414345d980be 0x2a4c0b1887509da) (w 0x2fb440888090f06 0xda436684cd1556 0x189e3538320850f 0x18c3ac87a1049a)) (q (w 0x1d9456a87eb0882 0x13b440287fd1002 0x4741b486cd0fe2 0x17642078287022a) (w 0x1c2c43b8265099a 0xc6c4e580710db6 0x175425985d30bae 0x1c438588770966)))))))) (q (q (q (q (q (q (w 0x117a143c31b1396 0x1b3456e8cb307e2 0xd561aa88ba86d3 0x26e422fccc91329) (w 0x17c43b828706aa 0x283407689e2850f 0x26e2076c9950dd2 0xa1c1aa80ed0baa)) (q (w 0x272c038870b10ee 0x1c639a831b00be 0x1c2143c665070d 0x336c4c640718e66) (w 0xc6e4548cc70dd2 0xc6c1aaccc913a9 0x1cc41d089ac8637 0x21dc420873111c2))) (q (q (w 0x1cc450b44b3881e 0x12ce1d484b30bab 0x2a842ecc73113c5 0x12ce2598af90cf7) (w 0xe323a6c6f116a5 0x204440485950186 0x29845f688570d0e 0x226c1c6c125077a)) (q (w 0x133444c87950fc2 0x6ac43b86cd062e 0x22d4207889f0dc6 0x229c45983a10752) (w 0x1d6618d84b30e9a 0xb0c074838d11f9 0x19840dd892f11b2 0x6ac43b86cd099a)))) (q (q (q (w 0x1bfa1c6c40f0dc6 0xe344d28569152a 0x1d343ac86f104ca 0x269218dc31b0966) (w 0x12cc18d83a119b6 0x198433a431b8eb2 0xc6e3ac84b30636 0x8fc02b82231959)) (q (w 0x1d9419d81650d16 0x142c40887cf0f06 0x47c18080e5099a 0x1b7c1c6c5cd06b2) (w 0x1cc45d984ee8967 0x234a3acc5011082 0x1d641d088cb050e 0x2604143899e8eb3))) (q (q (w 0xd523acc4b30eb2 0x1b8c1c643558966 0xe1c50f8700871b 0xd541c6898e8967) (w 0x5442f684b30752 0xc6a1aac4e10a02 0xcb404a887716e6 0x1c066648b88871b)) (q (w 0x1d2a259c4b31319 0x110c1e086a10d1e 0x8a40ab8297052a 0x93435383250642) (w 0x21b43ea87990f3e 0x19c43a9874f0ea2 0x1b6c08e81150232 0x33244774157881e))))) (q (q (q (q (w 0x58423a83928453 0xb1c33081cb132a 0x1f843bb82291992 0x103c28388110f06) (w 0xe3c07284cd0db6 0xa566648914849b 0x1bc438581570499 0x5441aa84b304ca)) (q (w 0x20443b284e10a02 0x21ac40688670fd6 0x13b41f888751622 0xa5436680e51526) (w 0x1b6c20785071012 0xa543f04157899a 0x1c040ab85db0452 0x21dc1aa838d0966))) (q (q (w 0x1384280831b02a2 0x260454a838682af 0xe3413286f102ae 0x2e820abc38d08f6) (w 0x254445082298ad6 0x200c2cb84ea849b 0xc8456e87c101c6 0xd5c18086cd099a)) (q (w 0xa5611383be81c7 0x2c1a14bc2df04fa 0x102c3d2880901c6 0xc042668121024e) (w 0x2cc428540e386ae 0x15ac17081768637 0xe8406a879511a6 0x44409280e301d2)))) (q (q (q (w 0x93412383570636 0xc5c0d584cd0b9a 0x255a071c3010db6 0x38c126c9511746) (w 0xedc157875e85c3 0x15c67782830502 0x102c0bd87c70f4a 0x48409281271502)) (q (w 0xc0436d84cd0222 0x2c5a157c357048e 0x13ac276800308fa 0x10542e98a930816) (w 0xcec5ae831b0f8e 0x133454c82af0496 0xc0436d86cd0356 0xe1ab824714f2))) (q (q (w 0xa7a125c1270495 0x236446288c1073e 0x2d6414182df0742 0xcec18d87cb0bb6) (w 0x5dc0be811100ae 0x3540748a990086 0xb8412383570006 0x13340718a790dfe)) (q (w 0x1b6c18b81570de2 0x1c5c67740038602 0x219c4af83570246 0x2c1c408880d0f9e) (w 0x103c36d84cd0e62 0xa7c17b8c648087 0x38e1cf838f0742 0x2a0c655826711d6)))))) (q (q (q (q (q (w 0x82c4868111024a 0xc82157c9570ad2 0x3a463e42e18d9a 0xabc41c87bb05c2) (w 0x2c4450895f0d06 0x10c4180831709c2 0x19cc28342af881e 0x1b6c3b18a3b15aa)) (q (w 0xe8446c435586ae 0x3a406a8cab071b 0xefc1d08898877f 0xd543dd82e101d2) (w 0x91c1ab8b5d0222 0xc2078043055e 0xe1808157099a 0x2564450851512ad))) (q (q (w 0x24cc071826c8087 0x32ac372817b04ce 0x9b60888bff0ad2 0x13aa157c5f5140d) (w 0x28ec401850b0136 0x26e26687bb0f82 0x82c2b4826d0642 0xcb4366831709c2)) (q (w 0x10e02183570602 0x10c136c5f51169 0x236a021c431055e 0xabc5ff86e50742) (w 0x10e021826d01d2 0x1c0c51d8621160d 0xc8456e83690f76 0x49c36d86cd099a)))) (q (q (q (w 0x9b618083570242 0x28cc40887650641 0xc0436d86cd04da 0x236a136c3570b9a) (w 0x3a41d083bf8bea 0x105614a831e8783 0x10c64383c104d9 0xc36d81ab02ae)) (q (w 0x281c5d189dc8087 0x1bc453c86fb0dca 0x254448588a084db 0x200c59043c192b2) (w 0xe8419083bf0f82 0xefe1ab83010d9a 0x11d6469890b11b5 0x2c8a1dfc4cd077d))) (q (q (w 0x11ee45688b50cb2 0xefc07483a108e9 0x10c13683c108f6 0x2d72001c1570006) (w 0x1052021c2450822 0x1f3c3b28cef076e 0x200c00f426d8602 0x9f414087c100da)) (q (w 0x33bc1db82950646 0x6ac20587c70f4a 0x7e12383010d9a 0x2e02036c5f5134d) (w 0x1bdc40382b70d66 0x5d432f807300f6 0x267c273856b07da 0x204434684c70b22))))) (q (q (q (q (w 0x9b447881eb100a 0x173418d8111024a 0x229c36d86cd062e 0x233410880d5048e) (w 0xd5c12581ab01d2 0x37426683011296 0x103c260899e82eb 0x20442ef8b2914ee)) (q (w 0xc6c092826d11e2 0x180c10b86090b92 0x26941e98ac90ad2 0x3a406e88cd02ea) (w 0xd5c12586db0d9a 0x1b412384cd0602 0xc4a581ab114e 0x2ae419040dd82ae))) (q (q (w 0x1b345cc8afa82eb 0x29ea0f5c3010db6 0x7ac00f840f06aa 0x1b4125824701ba) (w 0xc04001894b06ae 0x1b6c3668157099a 0x1ba411b86f88007 0x17b454b856e80db)) (q (w 0xc5c3ef40dd89c2 0x1bec37880dc83d7 0x37628086e90df2 0xfbc2eb85d30cd1) (w 0x13b42838693044a 0x2a4c51d8845050a 0x1fa43f387ed0f5a 0x2a3434184430fde)))) (q (q (w 0x103c3c788bb07f2 0x29e402485650eba 0x1b40f580dd1166 0x228445286e90df6) (w 0x1bc438584cd113e 0x1b636d86cd0356 0x1be459186e9131d 0x7ae153849681bb)) (q (w 0x3743988653142d 0x84432981728423 0x55c001806d01ba 0x15ac374898682e7) (w 0x108c6ff0df2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,344407129695551466646305805583112005394456),(2,8301904128514037399709),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,70427898747191049426509972),(15,5926233894145802360671663796841261279390581606965796233428998),(16,981897982156128310),(17,981897982156111924),(18,9297875169613139968124),(20,515044718053547161499015979150),(28,1040433780048076967),(31,869283245211238424),(32,8437774575567944380423557481660423),(33,14623272726313823702562154865357930503),(34,557138911847256997492134690870),(35,1135026966690889852),(36,15099961385),(40,819750800968704151),(42,1107994922022486151),(44,127960793235006601610436158447578691870737),(46,1139538263839187145),(47,74959636293042663672438869),(54,2821383220922610301603594058118989040331431960),(56,51081027056884454653599809),(63,16912425025),(68,900812294652559497),(69,954862087519273109),(70,1116991673835397161),(71,386578382959305069783817477890380000296977),(73,9298172442926567202940),(74,1491011),(77,420626394433058042468580287241072830234644),(78,15436062822),(79,1035947774888738918),(85,693273021061321329719944331281),(88,11274756136),(90,76169742915970285777748092),(91,7969952822021810364549),(93,89466598545432033873960968),(96,109959283810345),(97,1072080858955935917306779172883),(99,972894631594926228),(100,102763306749625409194074141),(104,623989487689483388551901184148),(107,693273021577960781367145029640),(108,124824616379946375282081811),(109,725166958697775132),(110,136904767750198),(113,2821350556972951520141649389547506620725010564),(115,100616253898804),(118,9187239718623476514870),(129,990910679572783237),(132,954848893111279751),(133,8265100717857529208985),(135,74960817064825511073480744),(137,2150098843603716468584700197396484),(145,886400735498763035595321565225),(148,1139516818797789208),(161,1013428127148531847),(166,9297978755151536250903),(169,144294679154210597108698960016868626284550),(170,12953002036),(171,5132066174944463793520008992825408),(172,15975173132598267756582),(173,12581201906616571936788),(174,16712122473),(185,2821383220921352673365319420246390606519509016),(186,15385107005820423782420),(191,16711868617),(192,869283245211238428),(193,12148039828),(194,1906761930002459846718472539512863),(195,8377635457527474304576781707526194),(196,76472859994753809337565343),(197,9187491980683265704089),(198,136904768561305),(199,534855084371945943980223701127),(204,1013430327178428571),(208,9335119953376042066052),(209,8560081976655523029127),(211,837758051981418645),(213,548888),(214,1139528917520589001),(215,1139540462862368932),(216,6752319077325906935860),(218,9150287705672744869909),(219,189339731520859736210254970185001753166859323610406937),(220,7969930299079227113577),(221,136904768757913),(223,8302007728900270194847),(224,16711999704),(230,9113664467040757555333),(234,930967483902603376592316440617),(239,990910129817165977),(244,102266259734690),(245,9334921796641302511766),(264,1121523860832321590),(265,7969754636150751002757),(266,136904298799273),(267,1013430876934627488),(268,8302025743848468652185),(276,16711753881),(277,15033376864),(280,109957673000977),(282,5030572436487533314169617637367928),(286,810742502202318980),(293,255042247670922653255986462727),(294,1121488672635027496),(295,1572985),(304,1139534415213011140),(305,1035923583082487942),(307,972865490711134341),(311,981897982156013608),(312,846786653983331405525146026057),(313,5829873772402676318229),(314,1071984270166646959),(316,1121500773102297223),(317,1139548160316375237),(319,12885925952),(323,136902688039081),(330,421967748591690496642458695917587398803462),(331,231996579631211779956112978608272136035334740787740678),(332,11327819759494235004262847072837808996139206361108),(333,9076667379610442629270),(334,1835129),(335,8301904124665948029087),(336,1108016365787996358),(337,732891938021731965830582009881),(339,869295345141809302),(340,8376927351593283010995480424947750),(342,869299742987010207),(343,136904230879328),(344,9076811514592278274246),(346,99517749108884),(347,8560239617486827618436),(350,1067465272343003277),(352,262473212563341868572330221634),(353,9334921788944721109145),(354,562197980131838572073769046041090108874771),(355,1139510765578272796),(358,139101173841972),(359,1126035161941164083),(368,11363577186163293044756),(369,14610330271413866733609),(370,1040435979809554582),(371,74355690229871275607769236),(376,9335065929974743187652),(379,869296994543485073),(381,279805581928467333758104969241),(382,7896021713497137275014),(387,139101173841948),(388,869291495978688669),(389,15237542093418975084594),(394,100067639189659),(396,1639378441399410732),(397,19608019702233996458672811654976421910),(398,1387139475112755220),(403,120960709206217),(404,1108016912255041711),(407,34155954825252360077754390),(408,139099899183261),(410,11437260579666835849238),(411,119688268305299409180672066),(414,6715326459403781218327),(415,9335065929974743187604),(416,2393611563733162676467502080507924),(418,138555311210682),(419,900799093062967305),(420,104465886920854),(424,1107989974220185750),(426,68623504908037309383305790953674416169),(433,9334921796641772290208),(435,92363339276341),(436,91302017986270633934625465685317589434870283674730502),(441,12080586804),(443,8523368657784919367830),(444,4605659275829367098529023150736095785142001686),(446,16040902862),(449,86871888846994),(451,16712007863),(452,1108009767241474203),(454,1139533863979843612),(456,99517480583325),(457,279805581965369834053789073430),(458,1135034664614461636),(462,106114550349981),(466,1121531560031207488),(468,16711999657),(470,138004615659676),(471,217894373831218552184353505300),(473,16913375436),(476,1035941177416278150),(482,106115020210338),(486,860288145685758111),(489,9335047902374241239068),(493,9076798003793396162710),(496,74356280534697629862477956),(497,127005875355817),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(505,1459208065542299652),(506,8302007727800893153481),(515,65289816597521516652134553),(524,7121267467951591915677),(526,963883583378350214),(528,8523409192380991725769),(532,981902380739747991),(533,1013428127551529110),(534,17282053251296826546188019068156821526),(535,16040706222),(538,17175866831331494794115142354162369310669707175635740270968852),(541,1139538264241578153),(542,8302025742199402438809),(543,117111478493331),(551,11437512780696078508057),(552,8301940157310452310151),(553,693273020434118520415205924886),(559,136900539973686),(560,16913006713),(561,1121515614495440992),(563,923326993851793540),(565,810742502202318997),(566,932334193106534532),(568,103366736641765694752874521),(569,986377388634980484),(571,119860593524899),(572,9150598490336890331256),(575,462803294603477711304008013758753784512516),(579,136905708208297),(580,8560307180278673342613),(581,887303695062114436),(587,139101174349986),(588,1139534965371338916),(596,138553498476640),(597,2810153),(602,1032478869355459468289500438581),(605,981897982155816976),(623,138554371571884),(626,160630559239959010684460686724348699263001),(628,12544200349672429617172),(631,136904767832118),(632,1842030525603495980),(633,32702415023542671729326757736682564768141433520132),(644,12617996333166656798742),(647,1906764406486890619787100750528520),(652,999917878962077846),(655,10201079832),(668,959366238378950809),(676,262472003526792244403747471364),(678,7932955736241568268438),(694,74961702855362755492569208),(697,1121500773102297238),(700,102762974739760578751537172),(701,108506147186711909504696388),(704,11363716797751875772436),(706,136903493345433),(707,7969930301278451712136),(708,557140121031335525053537443990),(713,93696104843582412694151187),(719,16980025441),(735,9335047858390890127381),(737,299617156656059788918845251609),(739,968391031027835033),(741,262472608284849956897687650308),(744,1121517267924459668),(746,15435874401),(748,13422567496),(756,1139534415213011092),(759,762647537465738977097988612116),(762,2040039),(768,11363446580124294914068),(774,139100369043618),(778,1121524414615560345),(779,16040648878),(784,2150158273491421285300415744196626),(787,11363716821391442878484),(811,185596734216215796676968820579504261180734236495388694),(826,9187523476739907698784),(827,3467926510924654673666570325428976252306505748),(829,1121489226216251464),(831,5132036472545910283324878448820357),(832,1387155418165714969),(835,292185285143085369020371296318),(836,11363739315200122454036),(837,11363577185613537116185),(842,11437508280944943357974),(846,255044967753976253774043537433),(848,945894392933638166542572634174),(849,136904701649097),(853,130568490055422470280331314),(860,139104060407987),(865,991339),(898,7121298995897762578577),(900,8560158541147924627616),(909,869294244757758097),(910,65894390187793823386845316),(924,9335065929974877429893),(925,905331289389080724),(929,8302007716801951219860),(932,16912228417),(934,1121489222390841368),(937,1787965337157812228),(938,35062427851553545898213396),(939,103366404595866019574505497),(940,2821383216933607821446369019257220039725981721),(941,959366236768223379),(942,9335065917328345809041),(944,2089320948503085798942478038278166),(945,3383607),(946,3547445),(947,124825944559043676800860182),(948,127006747730084),(949,1139538261221646472),(950,15643230826159879274527),(951,8264952076524132671509),(952,9334957824339279626393),(953,14352044320389790793794),(955,869296994543542434),(958,26599504225741491178561561),(960,3514649),(961,3547417),(962,1013429776953188487),(963,3416349),(965,1013429776952729733),(966,810731503327289365),(967,900803498021822473),(968,9076798002144061571207),(969,2231322579062941979623303044972566),(970,810733705034899477),(973,626465669077023206093334904862),(974,74356833937019841216233624),(979,1107986125795221654),(980,106115020210300),(982,3547433),(983,7121262956101197283358),(984,135252682399907),(985,89465565527763906139070502),(986,299617156656059771325451018260),(987,20106926453279003920802055338839973908),(988,9297920205609078169724),(990,2531609),(993,2150190453584585897409895756611588),(994,93997819650032720083730440),(996,3449143),(999,3547447),(1000,14942340130748496445506),(1001,869299743725289634),(1003,74356907868128918665355417),(1004,981897982155915292),(1006,8264902534729208086580),(1008,9335065917327406284959),(1009,999917878961578119),(1010,8707908162161353261224),(1013,3481929),(1014,3514697),(1016,2150158272886700121074969509773318),(1017,1121518367436087446),(1018,8302039248048468779060),(1019,126035018231867610875183154),(1020,900800198816596040),(1021,954843394345042004),(1023,684608721716158485),(1025,3514709),(1027,864771401797632064),(1029,1134987379439861884),(1031,118209782243481),(1033,2150153321731264112245871479267353),(1035,626464762382658491273029345430),(1036,10604191774),(1037,80273342496880),(1038,22655427619707921653923371309371402731489575116853),(1039,13422764104),(1040,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1044,684627416702812184),(1045,1008886589873487968),(1047,16644571256),(1048,810728206269186100),(1052,1022571721747150195846537592854),(1053,657604719426961424),(1054,103668635911126749116792840),(1056,3579060210201176481821),(1057,419247152002633911266214393359402937663492),(1060,9113736524087724253348),(1061,419247152002633911266214393359404347064326),(1062,1117012568181407864),(1063,9150409303414520447096),(1066,8301940149613870915734),(1067,2109625641027444646747068654862343),(1069,8560329705973257527462),(1070,8560329705973257527465),(1071,19608019702233996569380298245089411094),(1072,9334867706160196362265),(1073,9335065933273478979741),(1075,3481959),(1076,99517144924307),(1082,1531272257522393141),(1083,761165517469425716),(1088,2231322579062941979623300897357831),(1089,10779868162831270645106032569952689972146994356244),(1102,1040432131183337631),(1109,126455917699124),(1116,119989097627488584571437060),(1121,1139529467276435661),(1127,9298122900031526633561),(1128,12618117933655130808342),(1135,693273021577830168731614085127),(1139,841837009926003066741935742996),(1145,1135023667215736916),(1146,711649014467035166),(1153,1121480428244172854),(1159,1013430876867518665),(1163,126033763704625419824570388),(1165,7859263343234412232836),(1167,544758907138954726934582444164),(1168,9335160487422828232854),(1170,1022566885453503851782761398294),(1172,9335160487422828232727),(1174,136352327729265),(1176,19275915537287626663686616996913905672),(1178,972894630990749843),(1180,287228385538433338920390615060),(1181,139104865394808),(1183,117110136447123),(1185,8302025743848065728657),(1190,1121512868871053481),(1191,35062058795057287434330132),(1198,139100368142364),(1204,19608019702233996569353263451172159508),(1205,1121520016501940393),(1212,16643981409),(1217,138555109671032),(1218,1116949888702799957),(1225,693273020434064473370916978695),(1230,7047444454062500708488),(1237,3445625765726124050525034607156327890800525332),(1241,886400735498763035597200875593),(1242,1866199586675050582155596822380552),(1244,3468379745757912539161),(1246,693273021577830176428195479560),(1248,16711868629),(1249,693282995252875096854754394120),(1250,9261373529272213880982),(1251,76473782476094126723580058),(1252,79169199677481),(1254,2064505),(1256,9150454357554480742416),(1258,12214607926),(1272,124825944703176459411513366),(1279,16912449601),(1285,16912351329),(1290,2064481),(1297,17614197995917986568886079444981268486),(1299,16913072200),(1303,1035927977974374454),(1304,9076667379610442522774),(1305,103367511432038939215175702),(1306,9076766464300138512543),(1307,93091568137789954746392601),(1308,968380035039142047),(1309,3383639),(1310,84630747904707702707920916),(1311,2089320948503085798949074168365064),(1312,217894373905014535678849130504),(1313,19607897943394122334570776875350802452),(1314,113945612209534162084184086),(1316,693272719272588296476533399572),(1317,2810137),(1318,84931392682915844300881942),(1319,981901280825409620),(1320,9150485846462082768921),(1321,12617996333166656643094),(1322,4503229787095005882048728666259588),(1323,93694961032856553415680031),(1324,102762974726247580644745236),(1325,1040435979809628310),(1326,65289669037080275546341511),(1327,93091568137788305277599773),(1329,127558852575396),(1330,93091568007182266614915097),(1331,981885336094474395),(1332,8302021240249377882269),(1333,2941225),(1334,139104798736604),(1335,8302034753247350743241),(1336,15033409632),(1337,8302007698110253547656),(1338,7969862721992052097160),(1339,981897982156210240),(1340,977347096280104984),(1342,1040435979809603750),(1343,9150310206077084893214),(1346,8302025743849005637833),(1347,36573474423088291454156820),(1348,136903694819497),(1349,767558489734897463723628347399),(1351,16913268832),(1352,2548021),(1353,3416405),(1357,1062973770363863209),(1358,954862087519248519),(1359,1121531562716569813),(1361,149741523498464220750431028799845119221782),(1362,689132664120836148),(1363,16912769145),(1364,139104999932077),(1365,103366958002694580072947734),(1366,972887478728573000),(1367,16711876791),(1368,136904298651801),(1369,9335065932723052249140),(1370,1107989974219931795),(1371,9335025395928627650708),(1372,3416373),(1373,1116972980930379896),(1374,10367592617771425742868),(1375,7859209291242790887558),(1376,19275591001400993670928681107156402196),(1377,855784546259771542),(1378,9150409312208532848711),(1379,7895931627206777421888),(1381,767558489956262898957153460249),(1382,19608263091149240389443400010614349849),(1383,127554691555464),(1384,9150553435095270719608),(1385,8302007728899599098006),(1386,3383655),(1387,1139534415481462938),(1388,16643981377),(1389,1121518367436087431),(1390,217903139613466042905118785556),(1391,7969862734086948462728),(1392,968358042658701342),(1393,7822108621017824526366),(1394,869299193432563872),(1395,93697912764109926076661782),(1396,972894631594893460),(1397,1044959372391325892),(1398,71937838568131166416920721),(1399,2531625),(1400,108203214755541697383784486),(1401,1044959372659728548),(1402,1121531562716471497),(1403,11363716812595349856276),(1404,10201341976),(1405,93696104843579114092019731),(1406,812120101089475198925517692953),(1407,2292169807873896990894045488398344),(1408,29962311310626614534918614150320314129826791440390),(1409,100617461989524),(1410,693273020434064477219409018897),(1412,2793801),(1413,1139538264241840292),(1414,93696104730989123407880230),(1415,1396151622304178214),(1416,3514711),(1417,9335065929974206242976),(1418,215427259092119380839597547540),(1420,693273020434010430175254290440),(1421,9150409317707030757496),(1422,127558517030949),(1423,9335160511064878760114),(1424,102762273731957281459183645),(1425,16712007911),(1426,7969808679346279424133),(1427,117656133574742),(1428,103366625961301253502320695),(1429,959382182840967316),(1430,11474298200596664598550),(1431,1265558228226711577),(1434,1117015861279785073),(1435,810733700538114069),(1437,9076622340864584392851),(1438,126456051982423),(1439,106115019800604),(1440,18777130473263230519975806581998821396),(1441,3481969),(1442,93090424309049696622772249),(1443,113944505377854945593819144),(1444,17281748995341499459303909360840900616),(1445,99438428704291852191825940),(1446,756683907134595081),(1448,2941239),(1449,9187239723021523025944),(1450,16913268860),(1451,2810165),(1452,3481897),(1453,8301994206003069091976),(1454,1785067471473744751977227037753366),(1455,19275672138467955724196192034754838548),(1456,136353804632183),(1457,864791195288018969),(1458,693273021577870709375000322056),(1459,12080390196),(1460,14362091606),(1461,12885696576),(1462,1572961),(1463,93696104703966975753502742),(1464,990910129817288852),(1465,262469887906648451201821483033),(1466,1044959372659425413),(1467,19275915527383199544317861489042161672),(1468,10367606128570307854356),(1469,812120101089506725772310945817),(1470,990910679572709509),(1471,1013430876733325513),(1473,8302034751047723122833),(1474,1134986279256465449),(1475,74357461157846294518423702),(1477,130870573684138420438614038),(1478,8301940149613870915732),(1479,1121515611743748120),(1480,2150190460839210870385628521054212),(1481,99517748904069),(1482,128452205509049651562856456),(1483,1013431976714698785),(1484,11474397262193998839828),(1485,1121531562716569753),(1486,136903694934217),(1487,732894658104826098746225115161),(1488,16711876809),(1489,16711950537),(1490,136904768757975),(1491,819742001116930071),(1492,16712122599),(1493,9335169517714511872120),(1494,999917878962077719),(1495,108203214782563847118676038),(1496,886400735277397600362601693191),(1498,12214837302),(1499,626472621581014533591186202688),(1500,841837009925958029095454613524),(1501,16711999671),(1502,4990042282926429514369593045598345),(1503,16711950551),(1504,9076667379610442653856),(1505,76473708391824173130383384),(1506,103668635803040358059900936),(1507,9076870067985174569126),(1508,138551350992993),(1509,16644022392),(1510,16913465464),(1511,4990062091780815740251610734182534),(1513,1035907085977919529),(1514,1121524412534292534),(1515,136905708282069),(1516,136904701427878),(1517,963857191877664901),(1518,103064763441275221303656456),(1519,217903744187042803861604737044),(1521,981902380337037398),(1522,614085362838499057492575682680),(1525,963870386419851397),(1526,287233222348656069942127542292),(1527,108203214755541698256355366),(1528,954842291477291049),(1529,1013430876934242399),(1530,6494015113553259995281),(1531,1116958685332824105),(1532,886400735277397600362400391175),(1533,812122821762932697843544236040),(1534,136905708282057),(1535,136905708282009),(1536,59489240650537402473281080076882337830),(1537,7969808689242353901701),(1538,12214345782),(1539,1906764406487444022121956890583060),(1540,99517748945029),(1542,10957888428130131394596),(1543,127006882062505),(1544,105556404936721),(1545,864770297587703849),(1546,8191178623676855869590),(1547,12214804534),(1548,732891939128536614101445804040),(1549,963880278937100359),(1550,138555109081201),(1551,1835073),(1552,14228103252),(1553,124806717800596),(1554,1076466426565746848),(1555,1008926177124515936),(1556,17282053251296826546201529867038933014),(1557,16644571200),(1558,108202698242201285109932073),(1560,119860593524848),(1562,8560262142083443769477),(1563,15237289858851003482134),(1564,7969952822025031950483),(1565,8191327264457543311495),(1566,999917878961954963),(1567,10201538584),(1568,7895918079571503816727),(1569,102763306749625409193877529),(1570,981897982155882520),(1571,16711876777),(1572,9076653868811560542377),(1574,16711868569),(1575,8302034751047723458720),(1576,8302007724501753921695),(1577,126451958227017),(1578,11274821672),(1579,4340960596770880803947945057755282),(1580,7969898762884168753285),(1581,11275280424),(1582,16644374568),(1583,4990022473165680938140083596443780),(1584,113643491678315717419524149),(1585,9335065929974743072916),(1586,4300366066397728973297321344311428),(1587,35893456252259126297394106196317880464),(1589,63778253305456582278062212),(1590,136905708208329),(1591,1139516819871531048),(1592,4990042280206309504225034221305990),(1593,139104060408019),(1594,972864940955279495),(1595,15033761832),(1596,972865490711117959),(1599,135805256892580),(1601,756671264898752552),(1602,990910679573217413),(1604,113643491687322916674248729),(1605,117110136520837),(1606,9076770979996407218326),(1607,103366958029716727928627222),(1608,1013430876733251732),(1610,1044931881915957381),(1611,19608344260406572436277187413438677014),(1612,16712122569),(1613,136903493492919),(1614,1022566885453503855081363529753),(1615,287230502265566441726428758036),(1618,8302034753247350333593),(1619,693273020434118519865450110998),(1620,9076770979996205965462),(1621,9187491964736656031892),(1623,792726454291046533),(1624,26599504225741491111436313),(1626,4300366067002634613973448747712537),(1627,711654505246302225),(1628,9335174015816043831444),(1629,136905708183705),(1630,1116991674909917241),(1631,20106967047813607907177487843408920596),(1632,1117009261793714201),(1633,136904768659657),(1634,693273020434064477219409002513),(1635,16712122537),(1636,16711606441),(1637,954848886466486293),(1638,8302025743298779947161),(1639,128452722261108885795127334),(1640,116010624778388),(1641,103367511432038389324652566),(1642,118211795820692),(1643,136904768659609),(1645,136904298537113),(1648,11363577186163293044765),(1649,138551350993009),(1651,66498890031625530464845957),(1652,11437373172956055117849),(1654,972865490711109768),(1655,767558491468922935149192454185),(1656,846786653651262990050518294547),(1659,693273020434019437374643249160),(1660,693273021504043199033845661704),(1662,15100870713),(1668,1062179152141161841785389129750),(1669,765073542712670575809599315990),(1670,16712007769),(1672,2150190453584401461496005454520324),(1673,71952842199210164903807937833893027878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de108865f0bb1 0xc1a136c6e91329 0xefe074827d8e62 0xe32163c6e9058d) (w 0x3a41df82c717fe 0xefe0ab800300da 0x1cc41e0c841060d 0xc0368237081e)) (q (w 0x2f5211bc17302ae 0x29e410886fb0dd2 0x1a9c31442118de2 0x20343b2886705c2) (w 0x38c47742e19022 0x176c655826702f6 0xb8455585070222 0x1242b489950d06))) (q (q (w 0x25244c689150416 0x1b6c18b84cd09c2 0xb86108840f0862 0xf6417b86130cfd) (w 0x5ac18886b91056 0x5c409b812d02de 0x8fc1d883490696 0x18bc350858f07da)) (q (w 0x219c43584eb09da 0x20244068b111526 0x24bc36d84cd0a0e 0xfc099881682d7) (w 0x5ac2e485db11fa 0x2834341838d033e 0x1ba449786fb0df2 0x84420782e11562)))) (q (q (q (w 0x1b40b983bf046e 0x1b600186cd02ae 0x2ac40b5cb6b1349 0xc03688a71302) (w 0xe6c114896c8007 0x25ca036c0030252 0x2ffc1cd816f96ce 0x25cc0888caa82e3)) (q (w 0x91c4bd87310726 0x5ce4a3897512ca 0x5ca108c1bb02dd 0x5c437286e90736) (w 0x10b20b9c4cd0252 0x257c4ca8ba7048e 0x5ec07188ec846f 0x82c088812504ce))) (q (q (w 0x1bd44bd816f0726 0x25d44b282470422 0x1ba41cd89471222 0x5cc09481710dca) (w 0x1334270806d0862 0x5aa001c00302ae 0x174c580406d97fe 0x23c42838a730bae)) (q (w 0x49c09087ed1622 0x15a44198111024a 0x91c4d281230f26 0x260420787310d06) (w 0x1b3c37286e9134e 0x26b4114899f00da 0x133400188a71296 0x327a001c1ab02ae))))) (q (q (q (q (w 0x173408f8c070be2 0x2c12036c0e50d9a 0x74c4b440e383c6 0x1b44ca416f8232) (w 0x1b20b8c73112f6 0x78c662406d86b2 0xdac18b817082e7 0xc03681571292)) (q (w 0x5c61b580b080db 0x1bec37c865f0add 0x54428084e103c7 0x2032108c5ed0006) (w 0xc6c51986a7199e 0x25944558247023e 0xb8636d84cd12ea 0xe4e07286cd1105))) (q (q (w 0x1a2c3c1826902c9 0x28cc4d5831b1022 0x1b34266811f0602 0x20f4519431b81ca) (w 0x102411f8bd8877f 0x28ec5ac85070502 0x133418e87bb0f7e 0x1de21fcc0e500d6)) (q (w 0x9a4278816506f2 0xeec19d868b044a 0xe4c33b89ab076e 0x1b6c266811f0602) (w 0x1d72134c0e50d9a 0xd1e03583471246 0x2634134c2690635 0xb8a18dc0950db6)))) (q (q (q (w 0x1d941428b450606 0x16a402242e38f5a 0x2c4c301860718a2 0xc6a022c7af11de) (w 0x9a21bcc17117fa 0x20f455542698db6 0x18bc51b87c28727 0xb8c4338683044a)) (q (w 0x204440689950eca 0xfc43a986db0a0e 0x474366840f16ee 0x261c0358393022a) (w 0x1334072809504d2 0x175c2e987f085c7 0x47408a8b7705c6 0x261c207806b0726))) (q (q (w 0xde4134898f05c7 0x5c407286cd099a 0x25221bcc0951752 0x5c404a83791026) (w 0xf641c782f686f3 0xefa205c3c903ee 0x104636d81190bb6 0x23fc0f5c1fb03d5)) (q (w 0x7ac47b44159266 0x1ec424b41eb9246 0x1a84341890488eb 0xa9c23a83b10792) (w 0x219c43581690392 0x20444068b110f06 0x10540f5840f0a0e 0x1b6c26683bf0222)))))) (q (q (q (q (q (w 0x61c34944158822 0x18842198bd3060a 0x24cc4ee8a170eba 0x174c36686db099a) (w 0x50400d87f8830f 0x23dc0f583f3027a 0x20dc18c81870726 0x1dcc3e886010fb6)) (q (w 0x13b4275850d08fa 0x2a4c51d8b4310ea 0x1dec3bc877f1572 0x1b6c38584cd02ca) (w 0x3941a384110d9a 0x1fc20a0c5d30bae 0x7ac5bb818787ba 0x44408e81150a0a))) (q (q (w 0x10542eb85d30282 0x32642b783470822 0x544266850109c2 0x2ea40b880e50d9a) (w 0x11d20a0c3790df6 0xf240fd81eb854e 0x104408888eb0633 0x21e44a880670726)) (q (w 0x24344ab875d0aca 0xde437d814112b2 0x133407281711752 0x25b417d897a8283) (w 0xde61cd897512ca 0xde21f9c06b0725 0x31bc0a08c991752 0xe8446444158282)))) (q (q (q (w 0x7aa23ac0e10736 0xe4c1e481fb0222 0xe6c4ba896d11da 0x13341a38ba90822) (w 0x33f423a86fb0aca 0x50420a81e318de 0x55c28084e10422 0x1b20a0c00302a2)) (q (w 0xb82036c1410dd2 0x1ba4372839b0b9a 0x7ac1b089d483d7 0x1b40a086e90006) (w 0x1b60ab806d18de 0x7ae3d78c5111dd 0x7ac02285df0041 0x72c4b4404591de))) (q (q (w 0x7ae36d81190bb6 0xb8a022cb130089 0x9a407286cd099a 0x15940224211812a) (w 0x263c0f582110f5e 0x1b9418d8269058e 0x1b40a086e9012a 0x55c001817101ca)) (q (w 0x1145668948808b 0x1b6c001815702e2 0x1160a086e9012a 0x1fd46288ab30c05) (w 0xe6c4b942119626 0x176c1de885e858f 0xb1c5d1837885c3 0x50400186e90dca))))) (q (q (q (q (w 0x114637804500da 0x173c0b7404582ae 0x506300884a80db 0xcea0b7ccfd03c5) (w 0x47c36683010cee 0xb1e0228b6a83c7 0x267c26285650c11 0x19403581c910fe)) (q (w 0x327c1df89690b1e 0xc145a242e38db6 0x14341f68621163a 0x28ec329860f09da) (w 0x1dec3bc89a71526 0xb8c2e981650726 0x1b344cd84cd1356 0xc6e03586db01ca))) (q (q (w 0x28ec283840f0749 0xde65fe899f0ffa 0x194c3078b1d07f1 0x267c1bc84ed07da) (w 0x269436d894b17fa 0x1140ab8171058e 0x1334366800301ca 0x219c313862886f3)) (q (w 0x141c408880d0eca 0xde44d38683081e 0x1b6c36684cd135a 0xb1c4d28bfd133e) (w 0xc072815702e2 0x1fc45bb4379808a 0xde42eb85d30a0a 0x1ac18d811d022a)))) (q (q (q (w 0x252c2668bfd133e 0x5c407286cd1336 0xb1c4d281570006 0x3844ae431b808a) (w 0x11418d89670006 0xb04162898086f3 0x14341c383ef0c42 0x2a4c51d865309da)) (q (w 0xe4c3bd8779134e 0x19dc4cf806b02ca 0x269417185d317fa 0x1b6c4cd84cd16d6) (w 0x26045738bd88583 0x194c28683870812 0x1de44d387631476 0x267c03581650726))) (q (q (w 0x1a6c39889a517fa 0xc26683790582 0x1144d681571296 0x24844c042c18db6) (w 0xc1608111023e 0x11418d89671232 0x54428084e102de 0x78a0b7c1570006)) (q (w 0x30445ca41e381ca 0x58c43f877f00ca 0x271a160c1c903f2 0x2c4c53b85df0332) (w 0x23c42b282c118a2 0xbec07081eb133e 0x259c1d389ad119a 0x47c16389a503c6))))))) (q (q (q (q (q (q (w 0x269c4c08b63048e 0x1ac436786e50dd2 0x252c4cd816f0d5a 0xe0ab8003008a) (w 0x11600187311439 0x194c4ad83f31425 0x1be42b289df198e 0x22dc07284cd0df6)) (q (w 0xc64480415797fe 0x44408f81191322 0x25da0b7cbff116e 0x28240b7839b02ae) (w 0x55e00189a9008a 0x1145048cc719f9 0x1c82022c00302ae 0x2194285862b0666))) (q (q (w 0x12d20abc809105a 0xe6c4bb416f8d9a 0x17340ab816f0333 0x19b4335866f099a) (w 0x26443728a130d9e 0x7ec30142c18dd2 0x277c480858f0aca 0x26cc2e485db09d6)) (q (w 0xc2c41681570ffa 0x1b34180816f01d2 0x19b4335866f099a 0x28241d088dd0332) (w 0x1ba450989910582 0x26a402286cf0dca 0xa5419140038006 0x55e0ae8002808b)))) (q (q (q (w 0x261a0aec6431359 0x1a2a0ccc98d0aca 0x47c0f189ab04d6 0x9ae07286cd0dc6) (w 0x2542160c6411359 0x22d2162c8a10ad6 0x1752163ca070376 0x15ac4f142e38dca)) (q (w 0x1bfc32186491176 0x19044af42fb8c7a 0xbe443742c5858a 0x7760e481dd07b2) (w 0x190420783c112f5 0x2be42b5894d0cf6 0xb8c37f82fb058a 0x55c001863d09c2))) (q (q (w 0x190423188ba858b 0xb1416386ff14f2 0x1b94001863d0de2 0x32c44ba42c582ae) (w 0x25643f0894d11fe 0x2e8c4ee8a170c9e 0xb8c50383a111b6 0x1b94270898f1266)) (q (w 0x9ac4ca42c78dd2 0xb34132809502e2 0x9ae16386e90c86 0xc041ac89ab0641) (w 0xb3607286cd023e 0x265432087590331 0x25436782cd1292 0x18f437f82c70dd2))))) (q (q (q (q (w 0xc0ab82c504d6 0x159439889728333 0x1bfc4bd864112da 0x9ae001839b0c7a) (w 0xc16282c70332 0xb044cf419982ae 0xc45382290583 0x55c0cc86e5134e)) (q (w 0x269c0ae8002858b 0x5760ab81990dca 0x15c06a886102c1 0x259c119876b0656) (w 0x28cc408878316e6 0xb0410a89a50b9a 0xb1408f815d1296 0x2540cc89a71302))) (q (q (w 0x1acc36786e50dd2 0x55e001863d02ae 0x15ac4ef86411439 0x18f459186ff1426) (w 0xcec312875682bb 0xd640b787c71012 0x47c36f84cd0602 0x1be4374899104d6)) (q (w 0x57445b8b231426 0x55c337866d1352 0xb82001c0030c7a 0x1c645194157824a) (w 0x166c471415d8672 0x26120ccc81d03fa 0xc040ab426b8006 0x1f4c61282748583)))) (q (q (q (w 0x25f2162c39f092e 0x265c16082c78736 0x2f0c32a8907058a 0x82c36d894113ca) (w 0x1882166c8bd141e 0x29642ca815d0242 0x28ec3f588030886 0x1eec3df87c10ec6)) (q (w 0x12e4074832115ba 0xa7c4e888e300d2 0x241c1cf838f0742 0x250426682c10602) (w 0x402f89610092 0x27c43dd415d8d9a 0x4cc17f8321120e 0xa9c5e080e90222))) (q (q (w 0x1bb41d0849711c6 0x1b34514815d132e 0x258402486db1282 0xb1c105800100be) (w 0x9ac5078049059a 0x258450c88bd0356 0x576001800100be 0x68630c81a10c39)) (q (w 0xb32135c00312f1 0x432166ca0f19fa 0xd8c6768beb0742 0xb340408b8d10aa) (w 0x283c53c820b1786 0x22f428084e104d6 0x279418b8a191282 0x193c514426b8006)))))) (q (q (q (q (q (w 0xb861118768859b 0x3a427683ed064a 0x1d9454983a111c6 0xc0451988111012) (w 0x2edc4838997024a 0x193c4b082c306c6 0x25e4507820b1452 0xc4a088bd099a)) (q (w 0x57413586db0d9a 0x1872135c0031432 0xb1a171c3ff0476 0xb02135c00304d6) (w 0x29f217dc6d506b6 0x9aa185c7d30626 0xdb4058431b987e 0xcce0608950864b))) (q (q (w 0xdb6463864d11c1 0x4840d0801b08fd 0x26c1f68803024e 0xc041908add0f82) (w 0x133450689950ace 0x283410582c5062e 0x1cb4395860f127a 0xccc1d0836d01d2)) (q (w 0x57431e81ab064a 0xc6c13586c50daa 0x2b3c3bb8290864b 0xbec162898686db) (w 0x1cb44ed88f70416 0xdb404089230586 0xc941cf838f0072 0xc6c135815d0c7a)))) (q (q (q (w 0xc963968a06858b 0x25641bcc64d142d 0xd8c1058324874b 0xb0c47f82fb131e) (w 0x5741628933074a 0x24f2162c31b04d6 0xc96486831b8c9a 0xf064918081159d)) (q (w 0xe6c4bd864d128d 0xfce162826b02ba 0x10ec3bb80390519 0xdcc307838b0466) (w 0xf0444f43f98c7a 0xb141fc826a882b 0x57431e83f3082a 0xde43b8895887e7))) (q (q (w 0x22d449989dd12ea 0xb14135815d07e6 0x1f4c09682e4858b 0xde417d899486f3) (w 0x325448281a31036 0x24f44bd82c30eee 0xe3c1cf80391176 0x192c4af8c530736)) (q (w 0x57431e82c50ca2 0xe41b6415d84d6 0x256c3268a1c8347 0x9ac04081a284d7) (w 0x22dc4ef839f071e 0x2884000863d1426 0x28720d1c00302ba 0x288400081a30c96))))) (q (q (q (q (w 0x2bea0aec00302ba 0xc8400f87bb0ec6 0x91c1ab83010496 0x7e36686df099a) (w 0x4ce0f98133054d 0xc0c3e18b910c61 0xc8406188670d4e 0x20342d085950c02)) (q (w 0x327c04d801b1022 0xa9c088884f1466 0x283c53c820b19fa 0x4cc48385db0e62) (w 0x28a4341801f132e 0x22f436f81ab099a 0x17c4b086cd01d2 0x250424b815d1442))) (q (q (w 0xe6c4be83a111c6 0x25e4507401f8006 0xb441ec820b0137 0x25843bb808106da) (w 0x27944a088bd17ee 0xe3c0ae801f0c7a 0x7e0018941092e 0x241412882fb145d)) (q (w 0x257c04082c306da 0x18f41c7849713c6 0xf0448640c38002 0x18f43118c3f0186) (w 0x7c000863f0c8e 0x24404740c382ba 0x30c4bd408f834a 0x7c000863f0736)))) (q (q (q (w 0x17340cc401f82ba 0x246266820b141e 0x241c4cb85db0309 0xec44a082ad0fa6) (w 0x17c3208a288187 0xd544cb418592c2 0x110c08887e7054e 0x28a403484b915fe)) (q (w 0x33f406183d913a2 0x103c2668841141e 0x25f4048864904ca 0xe6c24b88e3030a) (w 0x5741cf838f0742 0x250445e8a21003e 0x191400040918006 0x57400f80910187))) (q (q (w 0x283c0368906803f 0x5ca036c20503da 0x2c8444a88050f06 0x7ac4838a7f03ee) (w 0x394266806d11c6 0x1b6c0a88317011a 0x28842e681b680db 0x15c32b40918db6)) (q (w 0x47c1ac8091077e 0x24636d8a2101ca 0x176c47180591129 0x72453f8205041a) (w 0x265c4bc8363141e 0x265c17f889c80b3 0x1dec55c86810642 0x274403281d702d2)))))))) (q (q (q (q (q (q (q (w 0x7ac48382ad07b2 0xe3c1cf8a1900da 0x238c59b8941092e 0x2344be86cd0742) (w 0x7c0a880030736 0x265c185810e82bb 0x1ddc048836d192a 0x5744b0865d0072)) (q (w 0xe7c1c7839b12fa 0x28644f28941003e 0x91c0f140398006 0x44415340918dbe) (w 0x5041248880821f 0x1b3436f84cd1356 0x1b4514810f0d06 0x2345fb8091132e))) (q (q (w 0x250424b82bf02a2 0xe6c1d08b3712fa 0xe400f8a21139e 0x1f8404d40918006) (w 0x7c59b81eb120e 0x25041cd83a111c6 0x4444b4410f8006 0x5761b18ac30392)) (q (w 0x176c02b8bc5191d 0x72453f82910222 0xd8c3e982511586 0x43c1ac899712f2) (w 0x258402f87770c7a 0xe7c01c8a210122 0x2cdc4a08497071e 0xe6c4be801f0742)))) (q (q (q (w 0xc1423f40398006 0x1d945498b4510ea 0x2024030805b04ee 0x133446883bf1022) (w 0x41ba86c50daa 0xf74543405b81ca 0x8f4531405f87be 0x13b423f83ed0036)) (q (w 0x4540a087c11006 0x16c1d2826b023a 0x99431e86c5099a 0x4323805f057e) (w 0x4326897b06ea 0x180c22486388037 0x1c3c376825d0c0a 0x2b340fd87e5132a))) (q (q (w 0x272c4828a0d0c1e 0x18f436a83a504d6 0x2cdc0f58497073e 0x418383a10736) (w 0x6c2e485cd12f6 0xe6c24b80c1166e 0x191c18d839f0742 0x413283750c9a)) (q (w 0x16e02580848037 0x5c00680130ff1 0x23840f5890480c3 0x1eba048c3a10312) (w 0x25da0c2c11f0232 0xf243d8416f82de 0x68e395893c8333 0x1cac4bd8a1d1599))))) (q (q (q (q (w 0x6de36a8365034b 0x305c0aec7d302b9 0x6c453e41e38daa 0x25d464a82910096) (w 0x18fc3e982511586 0x78c1b7897b12ca 0x431e805f036e 0xd9404a81a480bf)) (q (w 0xc720d2c6d5065a 0x88c1d741b18f7a 0x2b0c14681c90222 0x305c3e9825106c6) (w 0x23b20dbc0010c7a 0x78e3ee89650312 0x6940f1836f036d 0x1ddc02f85db0b9a))) (q (q (w 0xe3c1cf849718b6 0x2cdc27081510116 0x24ca02fc39b0742 0x24f448a863f07c6) (w 0x2434488836f159a 0x17c152891d126e 0xe6c00d80010daa 0x25d431f897a8037)) (q (w 0xe400d801e80bf 0x1d9415f81408037 0x6962f285888073 0x29641f7857702a5) (w 0x200c56e83690a0e 0x1eec3e082ff1476 0xafc12e814106a6 0x273c51084cd092e)))) (q (q (q (w 0x286437686cd1282 0xefc088811d022a 0x9a44cb83c90db6 0x104448389cf1442) (w 0x2344be80e500d6 0x6c001801f02a2 0x28ec088843482a7 0x1ff40d283ef0f06)) (q (w 0x29644268931100a 0x163c2d485b5095a 0x174c50786030c0e 0x15c426685c90b9a) (w 0x54428084e10862 0x241c4e78a210db6 0xe440841a58822 0x4742078507092e))) (q (q (w 0x193c0d283bf02a6 0x9a44cb83c91452 0x1ac0368411120e 0x6c0a884cd011a) (w 0x25044e78a210db6 0xc4be80e50d9a 0xd640874039803e 0xe44b08059003e)) (q (w 0xc4e7894112fa 0x10dc5434039803e 0xd9400083bf0872 0x19b43fb4059823e) (w 0x1c4c67487c70cee 0x39418080590e32 0xd9436286db099a 0x1661968095023e)))))) (q (q (q (q (q (w 0x183c1f1843b02b9 0x24f436d8c53132a 0x192c31e865112be 0x244506406d8002) (w 0x24f403685cd132a 0x25ec1b780e500b2 0x4328864b12be 0xe6c00d801f0072)) (q (w 0x6c0018c2a8037 0x6e1ad85808007 0x13ca00fc94f120d 0x141a01cc3050606) (w 0x28ec02080d70a92 0x20143fe8a930f06 0x288a020c6db099a 0x13342868507023a))) (q (q (w 0xc8418286210db6 0x1dec3bc8ab91476 0x1b340ec859502d2 0x1b63748bfc80b3) (w 0x23633e85c10e21 0x24638886b50fc9 0x2ff206bc7350005 0x272c506826904da)) (q (w 0xc1b38733143a 0x1ccc4f1410f81ae 0x43e001810f02a7 0x43c53c8ba102a5) (w 0x35c12680d70006 0x5763998002821f 0x25ea0d2c73312f5 0x1eca087c10f02ba)))) (q (q (q (w 0x200c52c415d8f5a 0x1b7c13841b78f82 0x7ae60f800283c7 0x2a4c48b805914b1) (w 0x1ac0ec81690ef6 0x28744e588e11176 0x78a02cc7330d9a 0x16943dd85d31476)) (q (w 0x10440a8a590282 0x4541f783f10ea6 0xafc1c98b77023a 0xcc4324840f00d6) (w 0x28744e58a171176 0x1b3438584cd127a 0x17b40018733033e 0x91c0ac88108083))) (q (q (w 0x285c4ca81e30602 0x180c2e4873302b3 0x1042b48ab103fe 0x10626680030b72) (w 0x338202cc0590005 0x103c18083550f76 0x285c47089950c92 0x1645588733099a)) (q (w 0xd9c0f585f50082 0x1ccc3c640418006 0x7fc5f940598006 0x1ccc47081590b72) (w 0x17d402c85691562 0x133402080e903d6 0xc62a800306ce 0x5661f681a08083))))) (q (q (q (q (w 0xc08780410349 0x43e56c80028083 0x2f3a021c1270085 0x2a605680a905b6) (w 0xaf2019c0330915 0x153c210419f891e 0x92e1868c0883db 0x2bea126c5470e71)) (q (w 0x1b1c63042698dc6 0x9b6371859284d7 0x270a00dc6c70035 0x1b1c0ea42718a6e) (w 0x9de3708cee83ab 0x11c2091c6e10245 0x87c3ce42bd8a62 0xb160c182e68587))) (q (q (w 0xaa216dc53f0b85 0xf7c31042a98dbe 0xbee093885685cf 0x55a185c6d90d0d) (w 0x1b6c16041578dc6 0x2a616980a88583 0x25a2169c6df192d 0x37c3db431b8a56)) (q (w 0xd9e29a839286ab 0xa520eec1db03b9 0x184437f429586ae 0x1c442ad86b109ee) (w 0xda65eb86ad0b62 0xd5213bc35704ed 0x1ac4de43558a6e 0x1ac08f836686eb)))) (q (q (q (w 0x307c5fe815286f3 0xa1c9c6e90006 0x1a8c60f43a5980a 0x1ccc50b43af8006) (w 0x21c4262845a8783 0x7840ec80570812 0x2c4452481650eae 0x91c19a87cd0f02)) (q (w 0x7ac2b283a70782 0xd7426683af0cbe 0xe9408f8003076a 0xd760a9800283b3) (w 0x63428f41d983b2 0xe4c0ec865f0006 0xa0c6c35d0082 0xd9a0c6c18d18aa))) (q (q (w 0x1ba450b893d1252 0x1ac2668bbb0e66 0xc602800306e2 0xb9c5ec8a1283b3) (w 0x1d5c11f84ed0812 0x28ec19a826d0d2a 0x1de42e98a930ec6 0xdd41bc83bf0ef6)) (q (w 0x1ac0ec83b5023e 0x1b6c00184cd06e2 0xc558851e83b3 0xc60281eb03b2) (w 0x194c5cd851e84db 0x7ac00181d90dca 0x4440ae8a7285cf 0x78c3b082371022))))))) (q (q (q (q (q (q (w 0xcb450b8247081e 0x5761da84cd0e66 0x18bc0bd81870af5 0xbec0fa81110242) (w 0x24145518247081e 0x1ccc38a8a1d142e 0x5742ed85d30bae 0x5761da86db099a)) (q (w 0x31d40bb80ef1035 0x103c21682370222 0x285c1048b25048e 0x18f40ae82eb1392) (w 0xb9c28f85690dfe 0x9b419683b503d6 0x5760ec8003099a 0x7663278649142d))) (q (q (w 0xc0ae8cfd183d 0xc020818d18aa 0x19944ef807082bb 0x1ccc076418d8c7a) (w 0x3b60ae800301ae 0x1f3c337866d0d55 0x1b344dc8ce90532 0xed436d84cd0602)) (q (w 0x47c39a832d012a 0x1de43128c36846f 0x8440e48a49162a 0x1a8c2b2887712ea) (w 0x8dc4b9896d11da 0x47c1af873517be 0x84600183b50e16 0x63406b8a790dfd)))) (q (q (q (w 0x57407682110006 0xc10a8c1e81db 0x57407684e1129a 0x84632088ba81db) (w 0xe1c06e86411329 0x2642136c00300e2 0x692136c26d070e 0x1984385826d046e)) (q (w 0x1cc450441a58006 0xea445a4237943a 0x1c410885ed0cea 0x6940f581bb116e) (w 0xc0ae80ed0cc2 0x5740768431129a 0x2e6413b407189c2 0x5765d188ac81db))) (q (q (w 0x6964ed82291165 0x20b419d85030245 0x692108c2470f8e 0x149c295852502ba) (w 0x2f540dd426d80e2 0xb9e32f8d0c8533 0x278c34181750421 0xc040e0863d13ba)) (q (w 0x25444b681bb0d9a 0x9b4558829905ce 0x148c0d28cfd0db6 0x1c4292852b0a4e) (w 0x148c5d089da82eb 0x2e8c0d2c5250a4e 0x267a108c52702a6 0x6941088ba30736))))) (q (q (q (q (w 0x5d6038852702ea 0x149c45682151165 0x22120d2c5250a56 0x149c3a64211897e) (w 0x5d4038852b0a4a 0x5d62ef856c80e3 0x1ff2136c071021d 0x18b214cc8051a26)) (q (w 0x1d9c3bc42eb96a2 0xcd60388ad885f7 0xd7635786bd1781 0x28ec0a084170a21) (w 0x1a4c423883f0eca 0x182450c84ad0d06 0x126433c863d0caa 0xd41ae861f0c3a))) (q (q (w 0x213c03d83ff02fa 0x125c15f82a70222 0x13343ae889505da 0x148c4a089cf1442) (w 0x1b6c67e896113ca 0x241c2ed88bd0416 0x283c19a89af1786 0x9b4293852b0a4a)) (q (w 0xd760388a290d9a 0xd744cb83bd1271 0x2f0c4838cfd0d9a 0x149c2958525141e) (w 0x26bc163807104da 0x215219ac071066a 0x2f0c00f4235846a 0xcd411a89970d9a)))) (q (q (q (w 0x1494507852713ca 0x9b4291852b117a 0x7e038897d0a02 0x5f46768c5710a9) (w 0x7c4d787e10742 0x25042708501046a 0x2042928a0f0a46 0x22f429389e5066a)) (q (w 0x7e038826d0a56 0x283c00f820b105d 0x9b429588bd0a4a 0x22f44a0877100e2) (w 0x9b429389e50a56 0x2d7200fc33500e2 0x47c37184e50d4e 0x14ac29288b280e3))) (q (q (w 0x8d611481eb0103 0x7ac292852713b5 0x149406b4235846a 0x181206bc235141e) (w 0x1ccc4704235897e 0x91c3248c2884db 0xc070826c866b 0xc00f83a70a3e)) (q (w 0x2ac460240418082 0x7d43998ba684db 0xf021aec11102ee 0x354266835d066a) (w 0x9b40a98c55076a 0x15a455882290382 0xc06b801f0082 0x234c074896c8083)))))) (q (q (q (q (q (w 0x576114815c84db 0x278c39983a1133d 0x8a4136415d82ba 0x149c295815d0f2a) (w 0x35e02080d7003e 0x4a40aec51f114d 0x54c4cf4129862e 0x4a4114839b02a7)) (q (w 0x104295852701ae 0x1f3c4338c008083 0x20ba06bc811101a 0x25f407488e30742) (w 0x10449d8041003e 0x69402c801e8083 0x336c0f540598082 0x2d4a094c04100b2))) (q (q (w 0x54409485250a4e 0xf9202cc04100b2 0x21a43b583ff00ea 0x7c06a81830e76) (w 0x10402c8003031a 0x4a439a89da8253 0x10c44a641298006 0x10402c84e10252)) (q (w 0x10402c84e112d6 0x1642918c4680b3 0x43e08780598082 0x238c074877112f9) (w 0x283c4f28b8d03fe 0x14ac2928527117a 0x10402c8941021e 0xcca00fc01f01aa)))) (q (q (q (w 0xa020c0c11906 0xe00f85290e5e 0x1664f1863f13b9 0x2832060ca4d02c5) (w 0x43e51489f3153e 0x318a094c4d71099 0x2bcc2ac81a1006a 0x2794307865507f6)) (q (w 0x3cc26c8ab68307 0x222c20588fc81e7 0x63649781d70396 0x10145ba803509fd) (w 0x87c10e834e834b 0x9b612e81e883d7 0x71a199c5591285 0x293a052c5e5014a))) (q (q (w 0xe1a1aec5a90b6a 0xb2c0f4435f8cb6 0x32540258b1a8597 0xf5c1b68ac30696) (w 0x1bb41c7849707aa 0xd7c4a0836304b2 0x6660cc82c284b3 0x1f343c083750305)) (q (w 0x258400189f502e2 0x1a6426980448307 0x2542e683b70a16 0x1b8c19d8245065a) (w 0x1c0ac40458602 0x129420e864f0882 0x2f6408786370812 0x10c4372860f0ca6))))) (q (q (q (q (w 0x1b9432c8af4821f 0x91629b8a5082b3 0xf92161c4ad172d 0x100423b8013002e) (w 0x47c19e435f880a 0xd9e2698cf0867b 0x9061dd82411619 0x2e21b6c2ed0505)) (q (w 0x49c54540a18142 0x49e3e982e48173 0x3541428aef0639 0xb960bd817700ae) (w 0xdc61ec82d1092d 0x22ea1bcc52f12f1 0x14c41bc87310452 0x1bfa1bcc52d0bb2))) (q (q (w 0x135c27b43938c2a 0x1cb44bc43a58b5a 0xebe078881a874f 0x58a1dac2471249) (w 0x47c180824705f6 0x58c3de801a8777 0x1a6419043bf86b6 0x2ae451d850b14a6)) (q (w 0x329c1e0c77b0ef2 0x22f465e811901be 0xf040b143dd862e 0xdbc08c80df0783) (w 0xed609283b487bf 0x33a41ac8d090f99 0x76c1dd43e3824a 0x2cb452b43bb81be)))) (q (q (q (w 0x38a1f9c3bd024a 0x19c4f240e3823e 0xd5c05843f9912a 0x58c34f8b788163) (w 0x41c27e43c18782 0x5c006801307d2 0xffe33e835f08ee 0x32721f1c3bd07c5)) (q (w 0x2ae43b18a3b008a 0x2dea022c77b0ef2 0x6c40b444118fd6 0xcec35282ea8363) (w 0x31d444942eb96ba 0x110c078881b0462 0x7cc02b8177039a 0x4445d387e714ea))) (q (q (w 0x278c60d87610552 0x18f450b82470452 0x2e3c65d86ff0dca 0x173400185011176) (w 0xc1a0f9c32d135a 0x1141ba42318776 0xc1a022c11f0b9a 0x5644f1804501be)) (q (w 0x2c40f98231142e 0x257c4d68a1d0db6 0x12dc208877e808b 0x37c0ed889302d2) (w 0x1a7448283070816 0x1ac3298a171836 0x157c31e817113c6 0x32ec37d86f91176))))))))) (q (q (q (q (q (q (q (q (w 0x257c02289950dd2 0x1404398893d135a 0x17b460f83a706f2 0x7ce2af8a88808b) (w 0x8c60018b8f188d 0xec447081dd08a5 0x1f3c3c18ce90742 0x47c1ac82bd1022)) (q (w 0x285c28081f31836 0x26b411881510752 0x11439885ed183e 0x117c1bc83a716ce) (w 0xe9c5b380450e62 0x7762b18392808b 0x1c603886a905d5 0x502022c59f0089))) (q (q (w 0x21643c1876511be 0x176c0e583de8463 0x187c23584fc8553 0x176c0e580c086f3) (w 0x14dc36a82a88183 0x2ae0eb80aa8553 0x22b21c9c0df0035 0xfca1ddc5370a66)) (q (w 0x103c16943df8bb6 0x1c608f807085a7 0x1141f9c22b141d 0x91c20780708823) (w 0x28603780a080e3 0x3c417b841588e6 0xcc1c784970992 0x2aa45bf8c8509f2)))) (q (q (q (w 0x1c1c26b83a50742 0x1824461893d1862 0x1cac2ae85b10416 0x8c46444417849e) (w 0x10415f80df0d8e 0x2dfc24b88e112f6 0x16c426b83a10736 0x272c4af8cfd0daa)) (q (w 0x8c629b893d143a 0xe6c35a86b706f1 0x19f41bcc711073e 0x22ec1188c3106be) (w 0x93c20b872b0b62 0x157410c42318822 0x714065819c8433 0x179415680ad038e))) (q (q (w 0x25ec154890503f6 0xe6c1c7849711c2 0x24f4237839f0742 0x16c410c88bb015b) (w 0x1044118824f0e56 0x23841c9897a8463 0x26541aa879a8727 0xd5649e88e112f6)) (q (w 0xe4a02ccc5300b1 0x141aa44218742 0xc5c363872b132a 0x21643b2842086ab) (w 0x1cac4bd8c8906aa 0x105c61f85370daa 0x1044118839b0346 0x142421b89e286ab))))) (q (q (q (q (w 0x9c444987190666 0x1e040e481d719d2 0x1f041df87631476 0x23841c980df0f76) (w 0x1cac4bd85370742 0x47c2d8839b06aa 0x9c62088417187e 0x23844ca82a90f35)) (q (w 0x1cac4bd83a104e2 0x105c61f81a30736 0x2b2118c2310822 0x8c410c8c3f0e56) (w 0x29ba056c4110b62 0x2b412742318ab2 0x9c60628106815b 0xaa64f2824505a5))) (q (q (w 0x1b8c4f2824500e1 0x2dfc118812885a7 0xcce5cc8ce88253 0x3c417980a107c9) (w 0x13e464284970066 0x135c1d28aa90742 0x230c264884d0e0e 0x157410582190c12)) (q (w 0xa52050c9410b62 0x1c641db831d06ce 0x33a405c8ab91476 0xdd40c1877b0ef2) (w 0x28641d088e301be 0x28844e782d30602 0x22f412289e50db6 0x28a439989af0142)))) (q (q (q (w 0x25f44b0841119fa 0x2ec30e4183815a 0xfb430586910f46 0x28fc1548aff1072) (w 0x17240ba89070232 0x25840358cfd048a 0xaa64f2840f0d06 0xb4e24b80a30991)) (q (w 0x2bfc08881c70942 0x241c30283c9095a 0x26bc514894114fe 0xb0c287435593ca) (w 0xd542ed811915fe 0x188c20786670552 0x33f412285b1008a 0x26bc05088bd00d6))) (q (q (w 0x27942088a290e66 0x238a154c0ad12c2 0x5d448383a107ba 0xf720bac6db0b92) (w 0x1d7426442c38bb6 0x71c065819d08de 0x125c1c780a9038a 0x29fc48386050792)) (q (w 0x5d41d088e30586 0xaa450c860f0dda 0x14044be8183132e 0x1b6c4a085b1008a) (w 0x26bc05088bd048a 0x2b42088a290e66 0x28a439989af0736 0x10041bc40a9815a)))))) (q (q (q (q (q (w 0x10442d880a90cfa 0x2b45148733135e 0x5d63f089068153 0xf8c0c1c3a111c5) (w 0x9144a0817582ea 0xe6c4be80a1117a 0x2bfc562419d935e 0x37c03384b91692)) (q (w 0x29fc47188950232 0xd8c00281c9041a 0x265a0e2c9af1282 0xe6c4be81c5033a) (w 0x28445e82450152 0x26bc208804513ca 0x2a60568a290e66 0x128c10c8ce7020d))) (q (q (w 0x19f4094884d093a 0x136438883a10736 0x2dfc1fd83a50d6e 0x16c405485591922) (w 0x28a439989af0822 0x5d44cb40a9815a 0x9141cd825912fa 0x190445e89611432)) (q (w 0x25044f280a10c9e 0x28631e89af1452 0x6944268219020d 0x136426b83a10736) (w 0x32445bf805d0d76 0x2a431e80a10ab2 0x2b45148733135e 0xf62050c4110b62)))) (q (q (q (w 0x2a61d883b7052e 0x2e413b8269007e 0x219c3e787ad0eda 0x2c4180862f106a) (w 0x263420782470d06 0x32ec2c286cf055e 0x255c50489bf1166 0x91c0878a06807f)) (q (w 0x1d8c3f5833b047e 0xc28087790efe 0xc0437189570de2 0x37c1c640ad92e6) (w 0x14d408f80ad06ea 0x25cc0b8895700d6 0x102c08c88fc815b 0x12e4347888b1072))) (q (q (w 0x1de43bf87eb16f6 0x43e2078535125e 0xe3406f818d02d1 0x2b44c682af021e) (w 0x5c44ab806b0a6a 0x2844ed8a0d007e 0x26941cd804512e6 0xbe41ec403f808a)) (q (w 0x23f444582ad03ee 0xd641f187790156 0x25cc341883911b2 0x148c08f83a10876) (w 0x22cc357839b081e 0x1be415786ff131a 0xfc3308cc919ae 0x276c49780a1134a))))) (q (q (q (q (w 0xfe60f8045141a 0x28401f855f1741 0x283432082ae807f 0x2ae01f80a1008a) (w 0x18f40558cc313b5 0xfe0508045007e 0x116383827b0749 0xd7c1ff8c7305e1)) (q (w 0x11dc1f440ab8b62 0x1adc0468013015b 0x2ac17880f30206 0x2772046c5b106be) (w 0x2ae0ec89e30c86 0x257c4a8864112b1 0xda401f40f38156 0x1aa4555403f8142))) (q (q (w 0x14d437180708143 0x27ca081c64900e3 0xfc4f5810f8e62 0x1cac4f941298006) (w 0xfc00189f502eb 0xa5416f82e4831b 0xec41db811107b2 0xc0413b833b0172)) (q (w 0x82c3e7896f04d2 0x22bc41a85690736 0x91c03886830c5e 0x33f44f789b7081e) (w 0x4a40c689f30c9e 0xc36d895313ae 0x17d44f64071807e 0xc0c680710173)))) (q (q (q (w 0xc6447c4071807e 0x12e457f81110232 0x1d7403589ed110e 0x2abc45785230bea) (w 0x1c44c48ab10dd2 0x275c49389f30c9e 0xfc00189530252 0x1ccc4f94071831a)) (q (w 0xfc038818d9342 0xc0ba40718006 0x103c1ef419d807e 0xea43f089ed11f2) (w 0xd640c68003124e 0x6ec4c488af0a6a 0x25343308cc912de 0x4a4038819d13ea))) (q (q (w 0x1c601f800313ae 0x4a40ce8ba313e9 0xfe001803f00e2 0xa605e82b90051) (w 0x1c61fd856109ed 0x2fc1ec82d7092d 0x2fe17c807d040e 0x20ea094c0fd075d)) (q (w 0x4410d821d17ea 0x22e20c6c0150016 0x47c229419d8242 0x7163318af2834b) (w 0x766469864b11c1 0x2bf212cc00d07d1 0x3f415b427b881e 0xc6018823c852f))))))) (q (q (q (q (q (q (w 0x312211ec3ed035d 0x1afc358849707aa 0xdbc06f8cbe8553 0x8ec202861e855f) (w 0x13542a385168587 0xc663618a2085cb 0x1bca11bcbbf046d 0x8dc18c4355968e)) (q (w 0xc661af84f6846f 0x13aa11bc23713f9 0xa5c27b436795ee 0x1b74227429789fe) (w 0x7e00f8bcc86f3 0x1b24074815b0191 0x89c1f88ac08193 0xb461688ae482b7))) (q (q (w 0x65a1c6c6af0729 0x6f4065837f0352 0x112c1718aba8727 0x11bc26443a58286) (w 0x16a45bf83af88d2 0x2aa41d283aa87bb 0x64c1ed85190d5e 0x1c1c56b83930322)) (q (w 0x17fc30181fb03de 0x135c1ee43a58b52 0x13221efc9f507bb 0xf7c0018a03074a) (w 0x7e42ff846908de 0x28021d2c5a90c06 0x10464d183ff8e66 0xfc1d78bfd0dce)))) (q (q (q (w 0x7e40fd85ff074a 0x28021d2c5a90c06 0x8ec23943af8e8a 0x112c1ed8c7f0436) (w 0x105e0a18519088e 0x105c210c3af1345 0x6442ff83a5007e 0x7bc0c983ab037a)) (q (w 0x1c4415d860303f6 0x11bc26487070b52 0x17fc30181f908d2 0x2b5c21041918b52) (w 0x7ec1d2803f0322 0xeba0c8c5a90c06 0x83c00181a915ae 0x180c1e885ff098a))) (q (q (w 0x65a0dec1910b52 0x69c0bc41ef8556 0xe4c28c844d06fe 0x180c2ff819115ae) (w 0x6f41d781f98b52 0x7e456341bd8006 0xaae2d486030bda 0x28021d2c117197d)) (q (w 0xebe00183ab8e56 0x32240b18117145d 0x1e044298c3f0a7e 0x105e18e87c11572) (w 0x17c4b2853f0749 0x17e36284171146 0xe961b7835b1149 0xe94451836512c9))))) (q (q (q (q (w 0x1874111881900be 0x1b3c37784470896 0x146c28c87950d5e 0x72410783930736) (w 0x6a42ff84c50c06 0xebc26d8ad703da 0x64430181bd0556 0xee202fc5a90006)) (q (w 0xe4c0cb8519001e 0x1b441aa419786fe 0x14fc29d88ac837b 0xaae001842083db) (w 0x65c375839307b5 0x80c1558ad7032f 0x11bc02f84c9041a 0x16a430185ff08d2))) (q (q (w 0x11bc0cb405f8322 0x2b5c0c885a90c06 0x65c10184c8832f 0x17fc301846908de) (w 0x1ccc4d141978b52 0x65c2648a01041a 0x17fc301846908de 0x1a02155c0030b52)) (q (w 0x25f41d2c3791522 0x265c0d4820f0736 0x2b5c1c9851b0dde 0x22f44838a0309b6) (w 0x180c15584c51746 0xc0c885a90bfe 0x7e450141a980be 0x6a402f80031746)))) (q (q (q (w 0x11bc0d482090992 0x16a42ff860308d2 0x6a601f89a280bf 0x69a0fcc03f13d1) (w 0x135c19f858d06fe 0x65c0fc85a90e0e 0x17c0c885a90c06 0x13145d183de8323)) (q (w 0x13141ee89f30e56 0x16a42ff819100be 0x6463258a0080bf 0x1b020cbc3cf0699) (w 0x21ca0d3c21f0442 0x21fa0e8c1e103a2 0x7460e888f1039e 0x251c43d820d06c5))) (q (q (w 0x1b441aa806b00ce 0x23b448888c90396 0x540f741e192da 0x1f4c5c381e883df) (w 0x1b4403283548413 0xee41cf8208841f 0x32c0ca80cf0a42 0x8140f78383001e)) (q (w 0x1bbc56b846f03f6 0x177402f854f09b6 0x33c10483b88197 0xe0c237800f032a) (w 0x1c1c37785131552 0x16a456b805f0a9e 0x4fc1c140cf8bba 0x1bbc56b80cf0a42)))))) (q (q (q (q (q (w 0x71a067c5dd09b6 0x11bc1e4814505a6 0xe84067419588d2 0x181402f854f032a) (w 0x1c1c0d385dd0b52 0x32e06584db0dde 0x33e14886130515 0x2b0c5ed871100b6)) (q (w 0xf541eb849704a2 0x7ec06587070b52 0x16e67e820b041a 0x24441b786e91281) (w 0xb720cac89f0332 0x33c03a80af06fa 0xf541eb849704a2 0x16a423786ed0e22))) (q (q (w 0x2be10681fb0e0e 0xc4c06780750295 0x125c1288ac30696 0x1d638883d507ae) (w 0x33f40ca805b015e 0x32c38385a90736 0x2af202dc20b03f6 0xd2c0af819585fe)) (q (w 0x49e093825d0222 0x17c4f4858316fd 0x191c1aa85230a7e 0x19409389fb0da6) (w 0x280c4aa80df0d8e 0x25c446b88891162 0x16c10681c90736 0x7ec105807500da)))) (q (q (q (w 0x125c1ea839f0196 0x1d601f87070b52 0xd5429f8b7f13d1 0x1b1c06f80650c8e) (w 0x22c4501895513f6 0xfc4b888d71112 0x1ac436786ed015e 0x16a41cd806d00ea)) (q (w 0x82c10681c90196 0x6440de407580b6 0x2d02057c6c70a8a 0x28044aa823f05da) (w 0xc8417f86610696 0x1b340b4877b1572 0x1be44f4852307aa 0x280c1b48aaf0dd2))) (q (q (w 0x276406f8067015e 0x25c446b88891162 0x8340e480cb0736 0x30202dc05b0416) (w 0x16a057c6db0232 0xfc495405b807e 0x16e065805b00ea 0x5a203ac0cb0755)) (q (w 0x1e540eb8bc1032a 0x22c429184970d9a 0x2ac437d89e90f1e 0x280c1b4806d0dd2) (w 0x25543ae888900ea 0x25c446b836319fa 0x16c065839b1256 0x339a02dc3a1007e))))) (q (q (q (q (w 0x106c28b40758946 0x934083833e8183 0x249c1d084d50a8e 0xc2065c0151256) (w 0x19f424881af073e 0x27d2018c4c107ee 0xfc4f48175177e 0x2f942f0808c8323)) (q (w 0x280c26a8547049a 0xb9461e8c5e832b 0x151c126808d0bc2 0x6520ccc6ef09aa) (w 0x16c0cc83690756 0xfc1cd80cb0322 0x34c1e1819a8197 0xc4c26e813f069a))) (q (q (w 0x33044f240d38dde 0x2b0c24b41918a7e 0xaba0cac36307aa 0x2134011853f0da2) (w 0x129416e41998fb2 0x145c1f3800d094e 0x69e2da85f90bfa 0x17fc24d84850019)) (q (w 0x13840c841bd8a2e 0x71e36887b48323 0x71c4b641ef90f6 0x71e1fc81ef00ce) (w 0x6f42f0867d0019 0x17ec0dc8198837b 0x33c28b86c5010a 0xf9c23684671576)))) (q (q (q (w 0x7245df81bd07ca 0x16455d4199834e 0x6e631e885d192a 0xc82042c085019d) (w 0x33e362837306de 0x165427180d9030d 0x124c5a4808f0826 0x28a400684b917f6)) (q (w 0x27946078a190cfa 0x25f453f88e3112a 0x1fac04280cf139e 0x1de43bf87871572) (w 0x6e40e381610ef6 0x664291854f0a26 0xbfc35e81a70d72 0xaa415f82510696))) (q (q (w 0x51c1ea83d7092e 0x2cdc06981950222 0x1d740e4839b0116 0x17b4002818906c6) (w 0x8dc270805b07a2 0x2efc37780cb0006 0x192c0338354800b 0x140d18940810b)) (q (w 0x30fc45e4005977e 0x2762002c005177e 0x14fc29e8a0300da 0xeac50140cf8006) (w 0x32c0018cc901a7 0x1a7c5784005800a 0xc740138d110826 0x2b5430081410642)))))))) (q (q (q (q (q (w 0x1de44fd8ab9122e 0x1b340b481270ef6 0x25c459b82bf03ae 0xe6c24b87d311ae) (w 0x26ec495839f0742 0x18f43ae88890006 0x9e4ec83470df2 0x9a06cc3af0195)) (q (w 0x364501806d0dd2 0x24ac4588955019e 0x33f40658003046e 0x153c0604027800a) (w 0xf1c24b40c18bc2 0x3665498366819f 0xdb451441619572 0x49c0a08a190492))) (q (q (w 0x32c00182370d9a 0x9c5df89cf0dde 0x2d643bd8ab9019e 0x33f40eb81690efe) (w 0xb1c15f8065000a 0x238c0da839f092e 0x9c5df80cb0742 0x1d740138bbf112a)) (q (w 0x33e0138bbf1282 0x23e24b82bf011d 0x1940af877b0f0e 0x7241068a7f112a) (w 0x12f421586070222 0x238c0da84930bc2 0x17b42c785b91756 0x33f4001823707a2)))) (q (q (q (w 0x6442918941139e 0x2efc0028961019e 0xc2093c0cb004e 0x49c542884d062e) (w 0x148c065819100b6 0x2efc0028961019e 0x9c5df82c7004e 0x174542884c819f)) (q (w 0x28a432789e50a9e 0xfa2093c63d12c2 0x30461d8c3d186a 0x1bbc2a784bd0836) (w 0xb344f241898bc2 0x49c5d58189032b 0x33c4a0863d00b6 0x2efc0028961117a))) (q (q (w 0x329c43940cf804e 0x1e0c65f8cb710e2 0x1b4461f86f310b2 0x6662908111028a) (w 0x183c31d821d04d9 0xec15b81988347 0x245c18e83ed0446 0x1bcc42c88530eca)) (q (w 0x25c0d186670da2 0x126c044838f073e 0x181402084bf093e 0x1b145df86ef19fa) (w 0x138404580cf03da 0x141cd83a10f2a 0x9c2f084650196 0x2d343c78950812f))))) (q (q (q (w 0x1b440208c3f06aa 0x33f404b81c9041a 0x1e5406781ed0d8a 0x32c002839b0742) (w 0x245c111823c812f 0x21644298765063a 0x22b462281d50cfa 0x17ba0ccc1ed1142)) (q (w 0xb6c42c83ed0eca 0xe7c048863d0de6 0x1b4406740918d8a 0x1c3416787b4834f) (w 0x3402083e907d6 0x19f423b8013002e 0x25c0d381990122 0x9c3778cfd00b6))) (q (q (w 0xe843ca80cf03da 0x24606580050736 0x70c5338197092d 0x178c0fd83c9028a) (w 0x251c4b6865103c2 0x1e5404888a31222 0x1bbc67e805b0742 0x33c0f686c5004e)) (w 0x24606580050736 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,9335065917328345866392),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1387175209375014932),(14,70427898747191049426509972),(15,136347495620693),(16,981897982156128310),(17,981897982156111924),(18,9297875169613139968124),(19,9335065928873889161368),(20,62871669684264296399380622),(24,626465670073246482859719819432),(25,108313439338637),(28,32702415023542671729326757736682542253991788879876),(31,2072663),(32,109962438058089),(33,1785067471473855432441669295087623),(34,9335101960971188109525),(35,1135026966690889852),(36,15099961385),(40,819750800968704151),(42,1107994922022486151),(44,126457259958377),(45,1139534415481282743),(46,1139538263839187145),(47,1139534415682822360),(48,981897982156275784),(54,136904298799287),(56,990909030104375449),(58,552187756411311228135876927621),(63,16912425025),(64,1008889885388103765),(66,164716274055711358896932414646899735429137),(68,900812294652559497),(69,954862087519273109),(70,626465669999509052758724870296),(71,25944475369616047201985170920021184391140140548113),(72,76472860116360346736189592),(73,9298172442926567202940),(74,1491011),(77,16644833400),(78,15436062822),(79,1035947774888738918),(80,103366958002694579468787734),(82,68009715161141307633746065),(84,1900515981800990661580313696411565985683051305165111050246),(85,126457259827241),(86,65894242622850078675615876),(87,217903744076321793278671527956),(88,92362802389045),(90,76169742915970285777748092),(91,7969952822021810364549),(92,136903425572948),(93,89466598545432033873960968),(95,76472232805447606161580177),(96,9076811512392852299977),(97,544992185599828041),(99,972894631594926228),(100,309511609325692409056575504413),(101,9335065917328345727060),(103,9335065917328345727096),(104,623989487689483388551901184148),(105,16644751446),(107,6957158679337665959704388629356582),(108,8458527410849189727132650482081812),(109,725166958697775132),(110,136904767750198),(113,5679314875989667099701046549880849),(115,100616253898804),(118,2353014548412103044604637965787156),(121,126457260343401),(129,31133049917339089525612569),(132,954848893111279751),(133,8265100717857529208985),(135,14227873876),(137,2150098843603716468584700197396484),(145,108202919607636518030991401),(147,5132063715993553068493255362936937),(148,959350843269759088),(153,869295345141801113),(160,51177630859696522371364061689178914822),(161,1013428127148531847),(166,9297978755151536250903),(169,13423345736),(170,12953002036),(171,26599578147827425648984095),(172,136904701550793),(173,157905641483476941663405030148112050716677),(174,12886147096),(176,1032477055007373246574704893972),(181,15033958464),(183,8458210500013480715471594657038391),(184,92362802372633),(185,693275741697817789794676277265),(186,14228070484),(191,16711868617),(192,869283245211238428),(193,1139547058119573532),(194,58337386136381010359820311),(195,262470492295739760873408970758),(196,70125999540869394259697826),(197,9187491980683265704089),(198,792726454089752592),(199,534855084371945943980223701127),(200,1117002664724045849),(202,1117002666804584489),(206,14647106643980540108804),(207,130302598054029),(208,76473118397796776538341508),(209,74357719596919158048481452),(210,5679292592765584805315171336822809),(212,139102583783488),(213,548888),(214,1139528917520589001),(215,1139540462862368932),(216,217894373831218552184353488904),(218,9150287705672744869909),(219,93393799624234204540772372),(221,136904768757913),(223,8302007728900270194847),(224,16711999704),(226,1017930627264356516),(230,9113664467040757555333),(232,864777999537676313),(234,113643491687314119574593577),(236,900805695502098460),(238,136903493329049),(239,990910129817165977),(240,12706233308084820232924138370557276333920640912464086095306772),(241,103366958029716727928602697),(244,102266259734690),(245,135252212474006),(246,900803496478711893),(249,136903493492905),(252,139102583947348),(263,20106926453279002777049880122806665233),(264,8301976199304294498320),(265,7969754636150751002757),(266,136904298799273),(267,1013430876934627488),(268,8302025742199201210521),(276,16711753881),(277,15033376864),(280,8302034753247149416649),(282,8302034753246746378385),(283,876630),(288,93696104703966975753576489),(290,1117002664724062233),(293,100617461899397),(294,1139534415213011077),(295,1572985),(300,65894242622850079749456006),(304,1139534415213011140),(305,1035923583082487942),(307,972865490711134341),(308,11437373169657520111635),(309,13872496536165005320245),(311,981897982156013608),(312,6641530511650326749316),(313,5829873772402676318229),(314,1071984270166646959),(315,11437445230550093045801),(316,1121500773102297223),(317,6652887872659006132038855888805913),(318,139101173719068),(319,12885925952),(323,136902688039081),(330,51509734935509093791522631834990166022),(331,574470677118448066485179187353),(332,6916593860130362618856494126784550),(333,9076667379610442629270),(334,1835129),(335,8301904124665948029087),(336,1108016365787996358),(337,732891938021731965830582009881),(339,869295345141809302),(342,869299742987010207),(343,20106967047813607907163977044795269142),(344,9076811514592278274246),(346,99517749108884),(350,12618009843414642122777),(352,26599578147827425649008671),(353,1062973771169046661),(354,9076622342513382047892),(357,860289795288826018),(360,106114617499808),(368,127006747729957),(369,1044959371854258309),(371,16711753817),(373,160630559239934251580816217814850313961494),(376,9335065929974743187652),(379,869296994543485073),(381,84931392511760914035556374),(382,7896021713497137275014),(387,139101173841948),(388,869291495978688669),(389,31435871735624144177979454),(394,100067639189659),(396,8117549295912521187534),(397,2393557092255555536847344857432084),(398,1387139475112755220),(402,92369916469353),(403,120960709206217),(404,1108016912255041711),(407,34155954825252360077754390),(408,139099899183261),(409,2352974934330845912435841193680916),(410,2089306092920198452038083394478102),(411,119688268305299409180672066),(414,819741999438700567),(415,9335065929974743187604),(416,2393611563733162676467502080507924),(418,138555311210682),(420,104465886920854),(424,1107989974220185750),(426,20106967047813607907177487843408904200),(430,9335065932723455115348),(431,119861063303365),(433,9334921796641772290208),(436,139104932864213),(440,9334921792793347375264),(441,12080586804),(442,5679292592766211999118377204523028),(443,8523368657784919367830),(444,1396146124611641369),(451,16712007863),(452,1108009767241474203),(454,1135042911354323140),(456,99517480583325),(458,1135034664614461636),(462,106114550349981),(466,382836208453279769),(467,2031713),(468,16711999657),(469,14362288214),(470,138004615659676),(471,139102583201877),(473,16913375436),(474,8376890210369236453171560085528607),(476,1035941177416278150),(477,900803496478711895),(479,299608087904474104849596858388),(480,1906764406486374097442238000971796),(482,106115020210338),(486,860288145685758111),(489,9335047902374241239068),(493,9076798003793396162710),(496,74356280534697629862477956),(497,26599578012717785949642777),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(505,16644833376),(506,8302007727800893153481),(511,14362001473),(515,65289816597521516652134553),(517,9334921796641302503569),(520,14362869846),(522,36391186522030295863961056291794813060),(524,7121267467951591915677),(526,963883583378350214),(532,981902380739747991),(533,1013428127551529110),(535,16040706222),(542,8302025742199402438809),(543,117111478493331),(552,8301940157310452310151),(560,16913006713),(563,923326993851793540),(566,932334193106534532),(569,986377388634980484),(571,119860593524899),(572,9150598490336890331256),(579,136905708208297),(580,8560307180278673342613),(587,139101174349986),(596,138553498476640),(597,2810153),(605,981897982155816976),(623,138554371571884),(628,12544200349672429617172),(631,136904767832118),(652,999917878962077846),(668,959366238378950809),(678,7932955736241568268438),(697,1121500773102297238),(700,102762974739760578751537172),(704,11363716797751875772436),(707,7969930301278451712136),(735,9335047858390890127381),(739,968391031027835033),(741,262472608284849956897687650308),(744,1121517267924459668),(748,13422567496),(756,1139534415213011092),(762,2040039),(774,139100369043618),(779,16040648878),(827,3467926510924654673666570325428976252306505748),(832,1387155418165714969),(836,11363739315200122454036),(837,11363577185613537116185),(846,255044967753976253774043537433),(860,139104060407987),(898,7121298995897762578577),(900,8560158541147924627616),(909,869294244757758097),(910,65894390187793823386845316),(929,8302007716801951219860),(932,16912228417),(937,1787965337157812228),(938,35062427851553545898213396),(939,103366404595866019574505497),(941,959366236768223379),(942,9335065917328345809041),(945,3383607),(946,3547445),(950,15643230826159879274527),(951,8264952076524132671509),(958,26599504225741491178561561),(960,3514649),(961,3547417),(962,1013429776953188487),(965,1013429776952729733),(967,900803498021822473),(968,9076798002144061571207),(970,810733705034899477),(979,1107986125795221654),(980,106115020210300),(982,3547433),(986,299617156656059771325451018260),(988,9297920205609078169724),(990,2531609),(993,2150190453584585897409895756611588),(994,93997819650032720083730440),(996,3449143),(999,3547447),(1001,869299743725289634),(1003,74356907868128918665355417),(1004,981897982155915292),(1008,9335065917327406284959),(1009,999917878961578119),(1013,3481929),(1017,1121518367436087446),(1021,954843394345042004),(1023,684608721716158485),(1027,864771401797632064),(1029,1134987379439861884),(1031,118209782243481),(1036,10604191774),(1037,80273342496880),(1039,13422764104),(1040,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1044,684627416702812184),(1047,16644571256),(1048,810728206269186100),(1053,657604719426961424),(1057,419247152002633911266214393359402937663492),(1060,9113736524087724253348),(1061,419247152002633911266214393359404347064326),(1062,1117012568181407864),(1063,9150409303414520447096),(1069,8560329705973257527462),(1073,9335065933273478979741),(1075,3481959),(1083,761165517469425716),(1121,1139529467276435661),(1127,9298122900031526633561),(1139,841837009926003066741935742996),(1145,1135023667215736916),(1146,711649014467035166),(1153,1121480428244172854),(1159,1013430876867518665),(1165,7859263343234412232836),(1167,544758907138954726934582444164),(1174,136352327729265),(1178,972894630990749843),(1183,117110136447123),(1190,1121512868871053481),(1217,138555109671032),(1225,693273020434064473370916978695),(1230,7047444454062500708488),(1242,1866199586675050582155596822380552),(1248,16711868629),(1250,9261373529272213880982),(1252,79169199677481),(1254,2064505),(1279,16912449601),(1285,16912351329),(1290,2064481),(1299,16913072200),(1304,9076667379610442522774),(1306,9076766464300138512543),(1308,968380035039142047),(1309,3383639),(1310,84630747904707702707920916),(1311,2089320948503085798949074168365064),(1312,217894373905014535678849130504),(1313,19607897943394122334570776875350802452),(1314,113945612209534162084184086),(1317,2810137),(1319,981901280825409620),(1322,4503229787095005882048728666259588),(1324,102762974726247580644745236),(1325,1040435979809628310),(1326,65289669037080275546341511),(1327,93091568137788305277599773),(1330,93091568007182266614915097),(1332,8302021240249377882269),(1333,2941225),(1334,139104798736604),(1336,15033409632),(1337,8302007698110253547656),(1342,1040435979809603750),(1343,9150310206077084893214),(1346,8302025743849005637833),(1348,136903694819497),(1351,16913268832),(1352,2548021),(1353,3416405),(1357,1062973770363863209),(1358,954862087519248519),(1362,689132664120836148),(1363,16912769145),(1364,139104999932077),(1365,103366958002694580072947734),(1366,972887478728573000),(1367,16711876791),(1368,136904298651801),(1369,9335065932723052249140),(1370,1107989974219931795),(1372,3416373),(1373,1116972980930379896),(1375,7859209291242790887558),(1379,7895931627206777421888),(1381,767558489956262898957153460249),(1384,9150553435095270719608),(1385,8302007728899599098006),(1386,3383655),(1387,1139534415481462938),(1388,16643981377),(1389,1121518367436087431),(1391,7969862734086948462728),(1392,968358042658701342),(1393,7822108621017824526366),(1396,972894631594893460),(1397,1044959372391325892),(1398,71937838568131166416920721),(1401,1044959372659728548),(1404,10201341976),(1409,100617461989524),(1412,2793801),(1413,1139538264241840292),(1414,93696104730989123407880230),(1415,1396151622304178214),(1416,3514711),(1417,9335065929974206242976),(1420,693273020434010430175254290440),(1423,9335160511064878760114),(1426,7969808679346279424133),(1427,117656133574742),(1428,103366625961301253502320695),(1429,959382182840967316),(1431,1265558228226711577),(1434,1117015861279785073),(1437,9076622340864584392851),(1438,126456051982423),(1439,106115019800604),(1445,99438428704291852191825940),(1450,16913268860),(1451,2810165),(1452,3481897),(1453,8301994206003069091976),(1455,19275672138467955724196192034754838548),(1456,136353804632183),(1458,693273021577870709375000322056),(1459,12080390196),(1460,14362091606),(1461,12885696576),(1462,1572961),(1463,93696104703966975753502742),(1464,990910129817288852),(1466,1044959372659425413),(1469,812120101089506725772310945817),(1470,990910679572709509),(1471,1013430876733325513),(1473,8302034751047723122833),(1474,1134986279256465449),(1477,130870573684138420438614038),(1479,1121515611743748120),(1481,99517748904069),(1484,11474397262193998839828),(1486,136903694934217),(1487,732894658104826098746225115161),(1489,16711950537),(1490,136904768757975),(1493,9335169517714511872120),(1494,999917878962077719),(1495,108203214782563847118676038),(1496,886400735277397600362601693191),(1498,12214837302),(1500,841837009925958029095454613524),(1502,4990042282926429514369593045598345),(1503,16711950551),(1507,9076870067985174569126),(1508,138551350992993),(1509,16644022392),(1510,16913465464),(1515,136905708282069),(1518,103064763441275221303656456),(1521,981902380337037398),(1526,287233222348656069942127542292),(1527,108203214755541698256355366),(1528,954842291477291049),(1532,886400735277397600362400391175),(1534,136905708282057),(1537,7969808689242353901701),(1542,10957888428130131394596),(1545,864770297587703849),(1546,8191178623676855869590),(1547,12214804534),(1548,732891939128536614101445804040),(1549,963880278937100359),(1550,138555109081201),(1551,1835073),(1552,14228103252),(1553,124806717800596),(1555,1008926177124515936),(1558,108202698242201285109932073),(1560,119860593524848),(1564,7969952822025031950483),(1567,10201538584),(1568,7895918079571503816727),(1569,102763306749625409193877529),(1571,16711876777),(1574,16711868569),(1575,8302034751047723458720),(1580,7969898762884168753285),(1582,16644374568),(1586,4300366066397728973297321344311428),(1587,35893456252259126297394106196317880464),(1589,63778253305456582278062212),(1590,136905708208329),(1592,4990042280206309504225034221305990),(1594,972864940955279495),(1595,15033761832),(1596,972865490711117959),(1599,135805256892580),(1602,990910679573217413),(1605,117110136520837),(1606,9076770979996407218326),(1608,1013430876733251732),(1613,136903493492919),(1615,287230502265566441726428758036),(1618,8302034753247350333593),(1620,9076770979996205965462),(1621,9187491964736656031892),(1623,792726454291046533),(1624,26599504225741491111436313),(1626,4300366067002634613973448747712537),(1628,9335174015816043831444),(1631,20106967047813607907177487843408920596),(1632,1117009261793714201),(1635,16712122537),(1636,16711606441),(1637,954848886466486293),(1638,8302025743298779947161),(1640,116010624778388),(1641,103367511432038389324652566),(1642,118211795820692),(1645,136904298537113),(1649,138551350993009),(1654,972865490711109768),(1659,693273020434019437374643249160),(1660,693273021504043199033845661704),(1662,15100870713),(1669,765073542712670575809599315990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613905 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5140eb80a510f5 0x7841aa81fb0792 0x2324368865100d6 0x228c4a38ab312da) (w 0x7b4362802719fa 0x2442dc8795019e 0x25e06580050736 0x2164429876501b1)) (q (w 0x10436286d10de6 0x1e5404b8cfd03da 0xe6c048858f0b72 0x24606580cf000a) (w 0x12ea018c5b50061 0x132c5af4097841e 0x10ac060858f0222 0x9ba052c54f150a))) (q (q (w 0x1e5401880a5012e 0x1467e805b0736 0x24436280270dde 0x72406780cb0a7e) (w 0x313a018c205041a 0x33da04bc54f0bc2 0x1d7441d406580ca 0x4443c188f500ca)) (q (w 0x145c28e88590bc6 0x1b4438e83e90de6 0x11dc0098017001a 0xc4589809704de) (w 0x1bbc0028cfd00b6 0x9c048854f0d8a 0xc606780cb0a7e 0x30c402ec5b500b9)))) (q (q (q (w 0x9ba032c63d0c9a 0xc940c4806500ba 0x33c002805b0c7a 0x30fa002c0270122) (w 0x1606780050062 0x7e2013c80f1255 0x2c4c02d8a4f012e 0x16c400285670416)) (q (w 0xa9c09d80d28063 0x141058ab1092e 0xc400180270006 0x5c0864031800a) (w 0x24ac001892680bb 0x2f8c37787d680cb 0xfa41788a4f0006 0x5c00683e507ce))) (q (q (w 0x2c4c018821708ee 0x82c02d856708a2 0x4ec2f54031800a 0x85c24b8133054e) (w 0x14105805b0c06 0x24600180d280b7 0x2ac402d855303f2 0x203c03240a5800a)) (q (w 0x29600280a50197 0x157402d803f004d 0x242013c005014a 0xfc4f480051562) (w 0x319a02dc0270b62 0xe6c02d85530276 0x16e406583630eba 0x82c01880270b62))))) (q (q (q (q (w 0x21c0be4005800a 0xb440284027821a 0x145c35d863a8063 0x14ec40f40518dd6) (w 0x31fc35d851680b7 0x199c01a80918c3a 0x5f40168090814b 0xc40288667014a)) (q (w 0x1784303849b093e 0x4e40978027001a 0x145df840718ce 0x16e42da85530416) (w 0xef45c540278b52 0xc04570824710b2 0x84368853b03aa 0x184006826f013e))) (q (q (w 0x16a42da8bab1566 0x16c13540318222 0x16e60b899680a3 0x27d414286c71819) (w 0x193c0d78c4d0446 0x1a418089f317e2 0x25bc4c484850902 0x275c5278953110e)) (q (w 0x85c6668cfd000a 0x82c2a986030bba 0x121424081ae813f 0xc7c07482230fb2) (w 0xe8418086cd0036 0x33f402888590eca 0x49a052c041042e 0x180c2ee863d0376)))) (q (q (q (w 0x2ea065c20b0aa6 0xc843df81af16b2 0x28a447182ed01d2 0x121424080690742) (w 0x2584426889513ca 0x33f418080a50196 0x177410b8ccd189a 0x1b3410585530c06)) (q (w 0x3134002805b013e 0x2961b9897c80b7 0x9e626802700b6 0x85c66680230986) (w 0x82c2a986030bba 0x2ee3958c308047 0x8c02d84790986 0x333430182170bba))) (q (q (w 0x138462685530416 0x145c37580308047 0x11dc1f383e914aa 0x17dc3c58013002e) (w 0x16a42da8553097e 0x21643b2801a8063 0x14ec32880e904d6 0x18413780210fb2)) (q (w 0x1430385e11756 0x16d462685530416 0x9a010c5a90b72 0x138462680050062) (w 0x178455940318046 0x8c01886070042 0x9a010c5530416 0x16c41ae85e11706)))))) (q (q (q (q (q (w 0x8e01085530416 0x5c23b83e504c1 0x130c3c58a4f0026 0x27c46184c8804f) (w 0x180c10b85dd004e 0x82c0108023199a 0x17845c140218aa6 0x861cd80208047)) (q (w 0x26742618caf0131 0xe7c24b80bf06e2 0xf640c683a102fa 0x82c05982f900fa) (w 0x16c42d4805c804f 0x9c1cd84c9199a 0x9e01083a10aa6 0xb6416886b5178d))) (q (q (w 0x1c4410582ef07b2 0x33b426e8a6d177a 0x230c242810d025e 0xe6c01385b5199a) (w 0x82c01083a10aa6 0x3a455c801a804f 0xc0419c87fb0f8e 0x20c436e835b067e)) (q (w 0x209455d83e90032 0x5dc63c8111025e 0x31342a98005004e 0xec41d082a50736) (w 0x82c01082ef07b2 0x6465782128033 0x154c10582ef05a2 0x177402f40198042)))) (q (q (q (w 0x120410d81ae8037 0x16d46668497090a 0x9c05d884c804f 0x154c00d8c4d0032) (w 0x9e31e80908033 0xc041ad8a4500a1 0x249c3688027077a 0x2454488894111d2)) (q (w 0x9e28c81110436 0xd417782d10515 0x11b424b80790426 0x4d409c812f004e) (w 0x181c203849b0a32 0x119410b85e10b62 0x14010839b0032 0x6662685530416))) (q (q (w 0x6c589872b1099 0x82c00c80970aa6 0x6c5898c31189a 0x82c00c80970aa6) (w 0x75c31f82ae8033 0x1bac08884bb104e 0x14643ec84c51862 0x7ec43181bf0a2e)) (q (w 0x6c1bc88f50bc6 0x1b7400c88290a9e 0x522010c005104a 0xddc28b80278bc6) (w 0x20c2018c54f0dd6 0x30c2010c0210736 0x1d8c42886f30c7e 0x14fc1b286c50042))))) (q (q (q (q (w 0x293c41286dd1052 0x209c2a7801b05e2 0x8600280190062 0x1b9c28b80270a39) (w 0xf942368021109a 0x6c38e8019000a 0x1f243c440218a9e 0x22544be808f06f2)) (q (w 0x288448381b511c6 0x2544fa88bd132e 0x1b1c4b740278736 0x16c40ba40318d8a) (w 0x1e5429f8cbe80a3 0x16c401885b900a2 0x163c0028027187e 0xc61cd85b90b62))) (q (q (w 0x116c31e866319fa 0x1f8c08886cf0dce 0x10ac06081c9041a 0x124c54280970bc2) (w 0x840a187850026 0x153c00d80190e3a 0x10ac0fd81488043 0x1460088477012e)) (q (w 0x1401386d10061 0x198c67e85b90b1e 0x44422d863d0cbe 0x10ac0e4820d0fc6) (w 0x124c54280970bc2 0xfa40a187850026 0x14438e802109aa 0x153c00d8019000a)))) (q (q (q (w 0x130402585868043 0x2712013c4230a9e 0x9c33e87110d5a 0x9e2a785b50846) (w 0x23d41cd83a51061 0x9c41488250ff6 0x840d68b1303f6 0x862a78019000a)) (q (w 0x10aa013c017001a 0x522018c097147a 0x1c9c5164051800e 0x13da02ec03f00b7) (w 0x17e030835f0b5e 0x18611d8c2316e9 0x27aa03ec03f13ed 0x27cc55785690e62))) (q (q (w 0x27cc39e807c811f 0x246062814a80fb 0x2d7a04fc3010665 0x54404085a3099a) (w 0x2ee01f89708167 0x1961b48bbf00c9 0x5440387331279 0x14e205fc0110016)) (q (w 0x187a060c21b043e 0x1c944a240cb8cfa 0x33e49e806580ca 0x2082069c03f154d) (w 0x1c9c4a2803f189a 0x227c008800b002a 0x24ba06cc72d1282 0x2a9a067c0d9019e))))))) (q (q (q (q (q (q (w 0x2aec06988210032 0x5406c892f019e 0x2fc44f80110016 0x33e5ab8756817f) (w 0x6fa069c5b309fd 0x120c30140d983f6 0x1cc4032892e821b 0x49e2d3860280cb)) (q (w 0x194099c72b1575 0x2e00880150016 0x462a9813515a5 0x18e431a82d5085d) (w 0x4ee0358cf880cb 0x11b43988bbf184d 0x4cc005846708e6 0xfc392880a8267))) (q (q (w 0x119c236813317c6 0xe520a1c00b08e6 0xca40d141498cbe 0x4ee1b5813a8313) (w 0x1e42069c55d01a5 0x162c00b418d8bba 0x65e30784250d82 0xe220ccc3ad0c3d)) (q (w 0x28b20d1c75b09b2 0xfc4c141a7807e 0x6d65758394835f 0x3f427d41b988aa) (w 0x3bc07d8820837b 0x1dc037882081df 0x30c4006814280ef 0x13043c280170387)))) (q (q (q (w 0x13340678680838f 0x156c55740cf8a56 0x7861238b6e83ab 0xf6a0f7c2f30739) (w 0x103c17542098bce 0x7a2107c6e3048e 0x342a10dc29b0622 0x37c1b78689022e)) (q (w 0xd601a81a0843b 0x27320d0c06b1831 0x136461c421f807e 0x6f61fe81bc8443) (w 0x1442069c0f901a5 0x1db406b886717de 0x33f44b182470c92 0x103c09285db0db6))) (q (q (w 0x8f60e08a1a824b 0x26c4130c36913fd 0x48a135c3690416 0x1a0c136c28314d6) (w 0x103c1238a2b170a 0x1bec31e86e51436 0x33f44b189e70376 0x202c3dc807300de)) (q (w 0x5dc133805701e2 0xda42b4826b02f6 0x49411489e680df 0x24246238125877a) (w 0x1b940378a1b0262 0x15a462686fb140a 0xda407e80f11016 0x13e4017891a84d7))))) (q (q (q (q (w 0x16cc0698c7902fa 0x49448440d383fe 0x31e41f2812b0cc2 0x9ac03784fb1436) (w 0x26640e686b10dca 0x6ec10586fb140a 0x9844d88c4d155e 0x1be2b48369128a)) (q (w 0x9ea092c7951369 0x11bc2e241ff8a6a 0x106c006426188ca 0x31466a426b8e3a) (w 0xfd41fd814884df 0x41a0a4c6b10d5e 0x16e4092427b800e 0x2ec4bf41258b1e))) (q (q (w 0x2ee5b38973177e 0x327a148c97b0e4a 0xa6e2e686c90a4a 0x28d2152c5551511) (w 0x7bc20c42a98dd2 0xa8637582a083df 0xaae209840d030d 0x1b9c2ab813507b5)) (q (w 0x152c26a8516826b 0x28c01442af8dce 0x31aa051c2f303ee 0xae404c42b780f6) (w 0xc4c09f834e8133 0x3f405b42b98dde 0x1fcc06283e6816f 0x9ea157c2af15b6)))) (q (q (q (w 0x10145b8427b801e 0x321415785d0857f 0x1fea163c4d50a96 0xb36062802b0096) (w 0x4de09b812d0ff5 0xb2e1bd82b30595 0x235a167ccc1115d 0x1fa169c8b101be)) (q (w 0xb641a9407f807e 0x9d6376825d04ea 0xb561bd80cd14b5 0x1bb416a83810d81) (w 0x186a16ac30d0c1e 0x7a415dc2390576 0xb5400a860f04ba 0xaec19481e884bb))) (q (q (w 0x5416a825d0c6e 0x976186860f0dda 0x8ec17184891725 0x19412f846c8577) (w 0x1bb415d83e10c72 0x19612e830d0c1e 0x194005c00b1279 0x18745ba83e480cb)) (q (w 0x97c1f3823b0577 0x97430786370c6a 0xb5637680650016 0x8ec0a1c1431035) (w 0x9d430b42bb8576 0xaec12f885b00a6 0x2c12e830d0c1e 0xd12032c2d500ca)))))) (q (q (q (q (q (w 0x97623483850cfa 0x18cc00582b907cd 0x28a212fc065084e 0x9d60328653139a) (w 0x32a16ac4db163d 0xb54065c00d0806 0x1bb412f823b04ea 0x97e212830d0c1e)) (q (w 0x4ca065c23b0195 0x1bb416a80cb0572 0x194319830d0c1e 0x32e12f8425084e) (w 0x29f2099cce31305 0x9d60328633061a 0x32c03286530265 0xf1c1e240cb84be))) (q (q (w 0x2c13a80cb0267 0xd3c1e4814a8197 0xc343768a7d00aa 0x1f4c06282b48297) (w 0x26840a58a7d069e 0x97e18686ed0e8a 0x97c1258137069d 0x194c18686ed13ea)) (q (w 0x32c03286330016 0x92c59d83e0826f 0x93c501425f861a 0xad43e983450006) (w 0x9d61c2800b061a 0x8ec08080370331 0x9d4062814b07ce 0x107423784290d82)))) (q (q (q (w 0x183c53e8055069e 0x97c3298655061a 0x1bb4032800b0c66 0x1d144d140378196) (w 0xde01b813680ab 0x28a202ac0551405 0xdc4f98a010002 0x194329863d0196)) (q (w 0x14c09e83e6806f 0x8ec11c83cd06a6 0x1fc5144053861a 0x29f2062c0650ca6) (w 0x26b2065c30d0266 0x18cc0658a01018a 0x6ba062c0650016 0x18cc06586530e8a))) (q (q (w 0x15406280650016 0x2c31980cb0ca6 0x338a02ac0c500ca 0x31402a89af0352) (w 0x2c31986530196 0x1234006405580ca 0x31615f82c30afe 0x187c2de80530335)) (q (w 0x162c200825d09fa 0x1d6c0d1854d032e 0x1b0406283e7027e 0x109c21284d5157e) (w 0x1bb4319803700aa 0x194005830d0c1e 0xeec2a289d8806f 0x280a029c2451406))))) (q (q (q (q (w 0x93c4174055835e 0x194329839b018b 0xf141cb81888197 0x2c18686ed0716) (w 0x11844c14037806e 0x19432980cb0203 0xc4584037806e 0xc4aa4065915e)) (q (w 0x272460940cb92a6 0x12a209bc78f0506 0x2cd4516414b8e5a 0x133406441899452) (w 0x27cc51588e11402 0x1040ca8960832f 0x27d40018a028083 0x6661068022832b))) (q (q (w 0x38a0cdc0df1631 0x16c41ae40e386c2 0x4d62f381348347 0x40a029c15100a5) (w 0x414030410386c2 0x4163748a3080c3 0x9020c6c4db0319 0x16b402241a986ae)) (q (w 0x6be32481fe808b 0x38a09dc53d0275 0x1b8406b40e38a62 0x7fe370829881af) (w 0x69211cc36106e9 0xd6404f41a586b2 0x5262af8148813f 0x83a0d0c6490341)))) (q (q (q (w 0x3ac0ad420f8c92 0x2ce07080b281d7 0x492042c5450109 0x14ac33b412582a2) (w 0x8ee00189cc82b7 0x19bc336816f1321 0xc040ad833a82df 0x23dc325890482b7)) (q (w 0xd6436583208483 0x1f4c1a542458602 0x3ee07d821284bb 0x84e1058003151d) (w 0x329212fc6cb14c9 0xc4f342758b56 0x2ab40ee89d70e4a 0x25b44f185690de2))) (q (q (w 0x178c08681be8533 0xad639e8a16821b 0x281215cc03f12c5 0x15742a989f70476) (w 0x49e2ef8126857f 0x22fc08f83871331 0x22fa161ca050376 0xb66467853500de)) (q (w 0xb0e4b186610585 0x258a16dccdb12c5 0x88c34542e3842a 0x33246638c7f1332) (w 0x39427683ed0cc2 0x21dc3b28a930d9a 0x2aac32088111012 0x286a172c9e7099a)))))))) (q (q (q (q (q (q (q (w 0x22fc4b182e50752 0xb0c4fb82db05c6 0x311a161ca2b140a 0xb0e4b182c30ab6) (w 0xb0c10a82d913cd 0x121a161ca0512c6 0x258c16186e70aa2 0x133419a823c8587)) (q (w 0x16cc30142d98a4e 0xb8e2fa8a1a85b7 0x4340df849b008d 0x7d42b48011026a) (w 0x4d64ff89b08023 0x91c0f184ab0505 0x2ac44cc823d05cb 0x180c32780690b92))) (q (q (w 0x120c5158b85112e 0x15a416180490986 0x27dc26688cf03ea 0x4450289e700de) (w 0x1a0c207826c85d7 0x2ac450d8999048e 0x2e1444b80690382 0x18f402384bf1456)) (q (w 0x24c4f386ff05d6 0x28142b482c30092 0x6dc19040698022 0x25fc366830101d2) (w 0x27fc4d884c90e36 0xb0c024894513ce 0x11a42378011140a 0x49c4fb827511ca)))) (q (q (q (w 0x1a42ef86030b1e 0x1a611481f50ad2 0x15a40348aaf1331 0x29cc1338c6480d3) (w 0x233c1a0811102ee 0x25fc36680e90452 0x281436d82c304ca 0x27dc2c785c90022)) (q (w 0x11c2db88e50b5e 0x18240c585df0bca 0x24e2b481f500d2 0xb920dbc229010d) (w 0x1cc4f388cf170a 0x1241328057036e 0x27dc26685c90586 0x177c2f280470b5e))) (q (q (w 0x281403486090316 0x266437f863d0022 0x7d43598c031562 0x24c37d86e51436) (w 0x4c440541b78ad2 0x300c0db8ced14e6 0x15a404986fb0d66 0x78c11e409383ea)) (q (w 0x3a452c87fd1476 0x23942c785c90d9a 0x28144fb84cd0b6e 0x16bc00888cf13ce) (w 0x62c2ef85e5008e 0x15a40fa80690c12 0x2ec38d81348023 0x8a404989450022))))) (q (q (q (q (w 0x5341de82d88023 0x281455889091332 0x1bc4fb80110586 0x2efc11489e70ad2) (w 0x40c5df8a048023 0x11e1618011117e 0xb8c0238ba313cd 0xf341d18108808f)) (q (w 0xd3c4848263058a 0x44408c83510f4e 0xdc18688bf128a 0x225c576890880d3) (w 0xb7c174823f16ca 0xa1414089b10652 0x23941118b3f0722 0x59406a80e11606))) (q (q (w 0x2aac51d87790f46 0xdc50d864900d2 0x9944a280bb061a 0x11c4cc86e90092) (w 0x22fc16189e700d6 0x281426685230022 0x1a62ad89f70aa2 0x13345558a4b0275)) (q (w 0x15e424a81868127 0x1fac27681e316f6 0x1de43bf8a931476 0x103c32484cd0ef6) (w 0x13345a581ae8177 0x15d42eb81868213 0x2a4c51d8a5903c6 0x4c626687e90fce)))) (q (q (q (w 0x2a4c0f3859514b1 0x174c28388090e66 0x28ac25884b9030e 0x13342f6813116f6) (w 0x5a420786df0c92 0x1240358a250176 0x4241f887530f2e 0x274c1618011117e)) (q (w 0x24c08a811d0232 0x281429182c31436 0x4445f80e50aa2 0x462ad89f70d9a) (w 0x44311865301b9 0x2abc03489e7008e 0x2662008c0471332 0x46008804700da))) (q (q (w 0x11e26b85a716fd 0x28b2034c72d1421 0x56a036c0110476 0x1b3436f811f048e) (w 0x2d603d80b48177 0x376366836b16bd 0xc6a036c06d16a9 0x26c2084c0e50232)) (q (w 0x44508810b0e92 0x402085c06d13ee 0x27dc49f87b916b6 0x42c516806900da) (w 0x1a415f87428217 0x4c60ee8a2c822b 0x45603689f7022a 0x1b44fb872d0261)))))) (q (q (q (q (q (w 0x2f209ac20b1422 0x169c1af84bf014e 0x884179803300d2 0x300c4058087123e) (w 0x14044a281b305fa 0x1ea463c810b022a 0x5f403689f7072e 0x1afc6014033826a)) (q (w 0x242401280a7816e 0x1b44fb817d0066 0x1a2019c135022a 0x202a019c033057e) (w 0x158449a8c5918f2 0x1a4019813080d3 0xce03689f7026a 0x2f603681dd13ed))) (q (q (w 0x1fe05e807f1459 0x2f609c812f1015 0x42e26b85a70879 0x1fe019807f1361) (w 0x157407f894501a6 0x34e50881df140a 0x29c05e807f1409 0x157407f817702fa)) (q (w 0x1fe50880d30b66 0x28b403f820b08c1 0x1ee203fca110022 0x34e07f817d127e) (w 0x1d1c4d883990065 0x28fc50d81c1145a 0x24242e7852d07da 0x202c0128a050442)))) (q (q (q (w 0x15c05389e7017a 0x31e40be80690222 0x258c03f80ff02ee 0x24d405a402581a6) (w 0x1f8a034c0ff02f2 0xbc06880870afa 0x28140ef85c709aa 0x17b410381fd022a)) (q (w 0x3fc0bc802500fe 0x1fc5e48130805f 0xbe034802f014f 0x3fc49f87b902f1) (w 0x101405e402f805e 0x2b7c0198a050b8e 0xbc0b680ff014e 0xb46684025804a))) (q (q (w 0x1fa017c0ff016e 0x942b18a2d0e5a 0x133c2688186804b 0x28b2019c4e909d6) (w 0x1b450289cd189a 0x18aa012c02513ee 0x1112034c6850486 0xa44052406380c6)) (q (w 0x2963928a0080ff 0x1fa053c3c500fd 0x445aa40b58736 0x2f61e5839c816f) (w 0x278a01bc03700fd 0x4ac0a140d18452 0x4560bf8a0081a7 0x2412097c7271419))))) (q (q (q (q (w 0x4160888119020a 0x4c6502806d13ed 0x4d6001872700d9 0x28ac3938ba31419) (w 0x1fc0a6c9e30736 0x1ac41fd82f082b7 0x97c5fe89f30022 0xcec3e38ab90176)) (q (w 0x15944e58a1d048e 0x5b608f830101be 0xfc4f9852b032d 0xc040b68a1702b2) (w 0x5b647085011176 0x5b20bccba313c5 0xd40dc416d8dc6 0x27cc1fd8ae915e6))) (q (q (w 0x173415e8cd30812 0x197c63686af0d62 0x91c19d87cd1622 0xc040b8895f062e) (w 0x285a01ac11f0dc6 0x2abc4ca80350382 0x2a2445d8b9d1402 0x61e1ac8580806b)) (q (w 0x2ca0c5c66509de 0x65c0ed82ff020a 0x61c4ca81ef11c2 0x13ac40287650016) (w 0x2834001806d0b32 0x3943668a01099a 0x5c40b9889313e6 0x1e0c3b2818b12be)))) (q (q (q (w 0x13342cc84eb100a 0x1b34072800300da 0x15542af8a0113e6 0x283445d80350a46) (w 0x278c64d89f2806b 0x278c0bc80348167 0xa6a01ac15b01a2 0x4160728599023e)) (q (w 0x5e612f87bd0335 0x46444981f71209 0x257c0b880dd02e6 0x239c4028783050e) (w 0xc2668a2b0b32 0x14c40e486cd01ca 0x22ec4f180350166 0x2ce0a6807f01a2))) (q (q (w 0x168c266852b01b9 0x28ac4f980df0232 0x2f5c4af88e1120a 0x85410281fb000a) (w 0xd40e480b3141a 0x1fc06888bb13c6 0x278c08a86e9029a 0xc0828a2a8167)) (q (w 0xa9450081f313e6 0x5b206ec215141a 0x3744af8359040a 0xfc51541059176) (w 0x6943bd8ab904be 0x22ec03f830106b2 0xed40ac8a1682db 0x38c084877913e6))))))) (q (q (q (q (q (q (w 0x80448288930b9e 0x14c40b688e101b6 0xf443718105141a 0x3744af83590392) (w 0x53403f80b3132a 0xd44f180d11176 0x30c201ac9e3022a 0x6c2d881ad121e)) (q (w 0x28344f989cd0167 0x14dc2a1853f1402 0xc461840db8a46 0x153c00d81fb1626) (w 0x1d8c3c08379120a 0x39434087bb0f82 0x28042a780b313e6 0x27343968a0d007e))) (q (q (w 0x278c514835b01b6 0x81416d4031806a 0x36e01a83a68167 0x37650680191399) (w 0x36c06e821f1401 0xd451480311176 0xc601a8a2902aa 0x273206dc0db1419)) (q (w 0x28a44ca80dd800a 0x51c09f814281c7 0x4260968142820b 0xd401880e301b5) (w 0x13402583488063 0x12e01288be806b 0x36e2cc859d11a9 0x11b2071c03f0755)))) (q (q (q (w 0x2c2427441158056 0x23e04788ae825b 0x284209fc5510035 0x130c30441478022) (w 0x235400188d6829b 0x56629a823882ab 0x5b626a854b09ed 0x22c2069c0d302ed)) (q (w 0x6ec4fc4171807e 0x2e3c37d41739162 0x62e0888ca8830f 0x7c463a8b2501a5) (w 0x65e08f8c4081a7 0x130425e878504b1 0x3600680ac834b 0x70a056c72904fd))) (q (q (w 0x5320d6c0170026 0x8c0d6414d8406 0x8e101814d14d2 0x2692006c0130019) (w 0x1e040b24013983e 0x16ec0d6414d8f9a 0xd6452141af8b5a 0x4360fd810c836f)) (q (w 0xd640b187bd0489 0x70639280108373 0x15ac27d86b10df9 0x1b20e1c3fb0cbe) (w 0xac20efc0031772 0x1c940a341e78dce 0x7c61cc807e83df 0x25520f9c7250571))))) (q (q (q (q (w 0x7ce4af81f31382 0x7cc4b18bbf0195 0x1fa065c95f0e4a 0xd7c0b641dd83ba) (w 0x32c63b416d835e 0x7ce07c8b2a8197 0xa5a0c7c41b031d 0x16020fac56107f6)) (q (w 0x32c62e41f78d96 0x3de07b807e8197 0x1fa0fec57300fd 0x8b403f4201861e) (w 0x81e195807e8407 0x1fa114c38b00fd 0x3fc03f422d872e 0x41e18b810681ff))) (q (q (w 0x1fa07ac0f500fd 0x8cc03f4239861a 0x8f6581807e8467 0x1fa12cc3170629) (w 0x1e9c03f425f8c1a 0x9d6382807e84db 0x1fa13fcc2300fd 0x28e403f428586a2)) (q (w 0x9e613c807e850f 0x1fa148c93f00fd 0xc5c54e4297957e 0x22e18b808a8537) (w 0x1fa152c3171969 0xc5c3b7424b8496 0xae6424807e8563 0x23215ec94d00fd)))) (q (q (q (w 0x18403f408d862e 0x306060807e80c3 0x1fa138c31704e1 0xc5c09242218442) (w 0x4ce099807e824b 0x5ba15dc2bb00fd 0xc5c13d416f862e 0xafe645807e84f7)) (q (w 0x1fa085c10b00fd 0x9403f40fb81f6 0xbe017807e804b 0x1fa025c04b00fd) (w 0x34c03f40ef81de 0x34e18b81f480ff 0x280a05cc0b913e9 0xc0452f41f5803e))) (q (q (w 0xa6e14d8c788587 0xe7208dc11b1325 0x19c0cd42c5854e 0xcec0d4811285b3) (w 0x1a9431541138602 0xb6e39889f88353 0xa520d4c1a909d5 0x53419d4295876e)) (q (w 0x2c341db8112829b 0x44e113822506b2 0x1a5c1d082d30641 0x44c3e588670c56) (w 0x27f43418725140a 0xc0437081511376 0x27ec321824706b2 0x1c9450242e38bea)))))) (q (q (q (q (q (w 0xb8e1718a0085cb 0xda4175cb6913f1 0xb94171868b13d2 0x32c447d42e39402) (w 0x14f4623856f0fc2 0x27640a8892b13d2 0xb6e1b482da85e3 0x1d8c5ac81130341)) (q (w 0x91c17187bb0f7e 0x27ec37089bb13fa 0x15ba179c3590bea 0x28143f08c4705b6) (w 0xbcc4aa81511256 0xde447d872513b2 0xb6e50087bb0ec6 0x235c1b4821505e1))) (q (q (w 0x2e8c16d42f18742 0x2814178895505c6 0x2da44fc82db814a 0xeac5588a0285c7) (w 0xe8417242f193f2 0xb8c15e42f391ae 0x311c4c581730ab6 0x8542f68cc90cc2)) (q (w 0x23e400188fa82e7 0x2e400189fa842b 0x71e25e81c6857b 0xb8e29584cd1885) (w 0xbf62a384d50631 0xa5c15d86bb15d1 0x88422a845d009e 0x8863e2833a809f)))) (q (q (q (w 0x213a14bc27f0c39 0x3f45be42bb8496 0x5c137842a85ff 0x5e19385af0b4e) (w 0x2ba422b87e30229 0x26b208ac4d507f6 0x178408a426f8062 0x2c0d681c704d6)) (q (w 0xc9c2d785a70a9e 0x14fc2744017802e 0x2e208ac8f904e6 0xc03641c781c6) (w 0x9ae395803080db 0x7a139c6b3040d 0x1034019401f8476 0x5863668160861b))) (q (q (w 0x2c3c139c2730df5 0x91c14187a30ec6 0x27ec2b48ab11316 0x255402b82e90bea) (w 0xbb411042e999fa 0x91c3708a010602 0x32ac4c582730222 0x192417489a305e2)) (q (w 0x255467e89d91112 0xb403c807b00ee 0x27e42b480570056 0x1de00485f513f6) (w 0x25541238b990675 0x17d44fd86e1188e 0xbc44c585690602 0x2c203cc6cd0bda))))) (q (q (q (q (w 0x3bc4f4807902e6 0x5f408880d501fa 0x2b1c17882671316 0x1c2b485ed1346) (w 0x1e2f6807707fe 0xe3c1cf82f7053d 0x23ec1de80ec80ef 0x2084676808700ee)) (q (w 0xa6c18080e90d9a 0x2d41d089e905e6 0x28043928a0500de 0xbc4105898b1746) (w 0x17b42fa89fb1256 0x255450180070ad2 0x15a4623841119fa 0x1be17580079406))) (q (q (w 0x9cc016865f010d 0xb637f817d18f2 0x307203bc3ab00dd 0xfc5014079939a) (w 0xc403c80e300f7 0x117432f84d50862 0xfec21f82b70ac2 0x93c02a40318016)) (q (w 0xfec22e865f0062 0x158426a843f056e 0xfc13040318016 0x1e624185c480ab) (w 0x1e4069865f0311 0x10fc26b8031034a 0x121426f40d38016 0xfec0e28a9b045e)))) (q (q (q (w 0x622074c0310d76 0x69406980f90386 0x10fc26b800b0062 0x6940a540d381d2) (w 0xc421f84d70016 0x1a442140d381a6 0xc8411282270d4e 0xfc0374069863a)) (q (w 0x34c26a80e301d3 0x26c10f83aa81a7 0x69406980ff0386 0x2c26b84d50062) (w 0x29740d64031887e 0xfec02385af0f0a 0x10fc0a1807300e2 0x34e2b08031037a))) (q (q (w 0x115c0d7857d00f1 0x4e4211818f0a32 0x52a03cc0730ac2 0x34c03c83ab007e) (w 0x15840de843f0286 0xfec01881f300e2 0xe34636818881db 0x34c225849b035e)) (q (w 0x120c07683fb0ac2 0x28b2077c03100e2 0x28a450781af0e7a 0x116432f805501f3) (w 0x3b4037807301de 0x10fc0a180d300f2 0x7cc0388561037a 0x3e202ac3fb0062))))))))) (q (q (q (q (q (q (q (q (w 0x117422b865f083e 0x1cc06980ed00aa 0x6f41fd843f0286 0xc601880710ac2) (w 0x15619e81971315 0x3626c84d70019 0xbea038c11f0371 0xd22039c163047e)) (q (w 0x90c0a040798266 0x79c0c683b881a7 0x1b2076c6e70aa2 0x11bc07640ef8e52) (w 0x153c5ce40ed8bea 0x3f618087b481f3 0x1e00183af000d 0x5c4003803103f1))) (q (q (w 0x1cac07c88bc8063 0x10c413780310032 0x6c013403187a2 0x2402840278a9e) (w 0xde408a89068013 0x1dec3bc8a930ec6 0x116c1f6805702be 0x198c1ac8ccb08aa)) (q (w 0x116a028c151016a 0x14404184570c22 0x24010800f01f2 0x4440e482050b1e) (w 0x25c487819901b2 0x9c20d84bd0856 0xc40a8832d0cfa 0x2b2a004c54f002e)))) (q (q (q (w 0x29fc34083bd1522 0xc041ac86dd13ea 0x2efc137872b001f 0xf442f68097016a) (w 0x8600b80310862 0x2d437d826b001d 0x9c2da8b1314da 0x5c2a780090042)) (q (w 0xc421883d10bda 0xb6a007c0e30013 0x6540188017807e 0x2605a8009001e) (w 0x3e2ac80470119 0x8c41d08075020d 0x324400784d9034a 0x2d40058b7f008e))) (q (q (w 0x54400485b10ab2 0xf0450140098062 0x241b48053077e 0xcb402a81c906b2) (w 0x85c2e485e103f6 0x14c039400f8b62 0x125c1b482dd16c2 0xcb402a83d507ae)) (q (w 0x7241ac83010012 0x1462010c00b03f6 0x84126802784e2 0x17fc250849f0936) (w 0x85c1028219001e 0x29fa007c0d50b62 0xefc50188e3015e 0xb4a010c1c906b2))))) (q (q (q (q (w 0xda40298021007e 0x13e426584d500aa 0x85c10281fb001e 0x241e885ed065a) (w 0x1ea007c5b10432 0x38c007855b0a8e 0x9a007c00f0a8e 0x2cc2ff84f90936)) (q (w 0x178412684d50a8e 0x864007803f1162 0x64071400f8b62 0x2efc45e4021987e) (w 0x840078065004f 0xc400c80e88063 0x65400b80218042 0x44c3454017801e))) (q (q (w 0x22542dc82348063 0x7240e581cf11c6 0x2cbc16c40478efa 0x125a029c35900a3) (w 0x2254039c4bf0146 0x238c023890700a6 0x27944a081910742 0x5c2f08bbf13ea)) (q (w 0x8400784650012 0x11e0078175002f 0x1b5c180864b0f69 0x11c07280170a8a) (w 0xa8402c40538042 0x19c0eb83550c7a 0x12fc24f849b1126 0x17842a2860511c2)))) (q (q (q (w 0xfb4170868a80eb 0x2ae4328895f00b2 0x75c3bd8355024a 0x238444980670336) (w 0x1b1c36b83590012 0x11c07280170a8a 0x14c03a80730042 0xd6423280090742)) (q (w 0x8407286c70dae 0x206400b8047075e 0x2412029c0170016 0x8340fd8873010a) (w 0x1b5c1ac80530392 0x11c07280170d8e 0x95419840538042 0x183c0e5863903b2))) (q (q (w 0x1643be86eb084a 0x1944325895f0016 0x842a280090c7a 0x14c00b8047075e) (w 0x151402380e501fa 0x11e00b86d70042 0x5c29f86d701f9 0x2402389d701ca)) (q (w 0x102029c021001e 0x1ce49186f10fc2 0x8140e782110c09 0x23dc152877d0b72) (w 0x14fc2f0805300e6 0x5c02389d7075e 0x24196800f0042 0x5e004881e801f)))))) (q (q (q (q (q (w 0x2792010c63d1749 0xc4ec8021002e 0x6c02f40178012 0xfc4ec84d50a8e) (w 0x8400b89d68043 0xb5200bc00f0012 0x902010cad704b2 0x88c3f081d9043a)) (q (w 0x840d68b0b0742 0x2c02c860f0dd6 0x18f40078009065a 0x151400b86510196) (w 0x5c32580191176 0x841d781c68043 0x2802010c0170c8a 0x6c0464047807e))) (q (q (w 0x14e00c801b8a8e 0x3c3258021008e 0x32c44834021802e 0x33041d087e111c6) (w 0x644fa88bd0082 0x3c00b802100a6 0x5e5df800b0012 0x19410a83e302a9)) (q (w 0x148c2ad87e10742 0x6ec0798c4702e6 0x5c31e80090bea 0x8400b807b0016) (w 0x8602888e2802f 0x106378853b059d 0x10602081ed13ad 0x11e071800f0035)))) (q (q (q (w 0x11c01f83691405 0x1df200dc00f0036 0x11e4f289f51982 0x17b45df81c914fe) (w 0x60a028c00907a2 0x2448380470396 0x6b2023cbbf0036 0x14e2a8813f021a)) (q (w 0xbdc3838aa9053d 0x2eac30280090992 0x178c00d805100a6 0x3c0d68ad70326) (w 0x8202fc00b008e 0x17c26188950742 0x2eac4fa8cc10c0a 0x11c2f1805313ca))) (q (q (w 0x3c004835900a2 0x2262010c0270036 0x1d9445783a10586 0x6c02086f310b2) (w 0x1b1c36b835b0012 0x21643b28681002e 0x2400d80410de6 0x5c36386d706b6)) (q (w 0x6c01081750042 0xebc16d8a02802f 0x6c00b80650006 0xe00d801703f2) (w 0xc00c800703f1 0xcfc0788414802f 0x2640d6800d05ee 0x182417f88c30992))))) (q (q (q (q (w 0xe8424b80170aba 0x82c00381a3071e 0x3c00580030032 0x6da001c0b50012) (w 0x1b740e98117077a 0x1a43e18bb0800f 0x1a9c1818305044e 0x1924190831d0d3e)) (q (w 0x3611980ca8013 0x3e00180051315 0x1ccc39889a313f2 0xa4c06540179402) (w 0x9e39189f48043 0x10603b8c4d07e5 0x640128bbf1795 0x1dc0208019139a))) (q (q (w 0x10603b8c4d074e 0x121c065404780ba 0x14e392812e80a3 0x140439181f513e9) (w 0x92032c04100bf 0x9bc05a80698e4a 0x285a039c3d10862 0x149c3928995066a)) (q (w 0xec461085f5099a 0x2fc088802d04ea 0x15a4655829903ba 0x2d4012804102a2) (w 0xb606580730416 0x31c1af84bf0051 0x92014c10b09f6 0x7d2013c0b5004e)))) (q (q (q (w 0xa401380758476 0x29c17b827505ae 0x14040a78015019a 0xb411481f10082) (w 0x1fc105817718f2 0x7e00f8040802b 0x9400a855d00c9 0x9a00ac02d016a)) (q (w 0x31e40434027805a 0x82c5ad855d005e 0xb403a80268053 0x5401480410a02) (w 0x74139401580e6 0x7610581bb0ad2 0x9e0058709014d 0x14040a7829100bd))) (q (q (w 0xa605a80250082 0x6cc15680c115c5 0x9c14483d90052 0x5f40bb80fb0466) (w 0x7c105822d18f2 0x17a013c015003a 0x9402080270aba 0x5600a801d016a)) (q (w 0x9200ec73d04dd 0xa605a80278e46 0x2a3c05a873d0049 0x92016c015016a) (w 0xb400a80b5025e 0xb60238a0e802b 0xb40fe82790211 0x8b407387d30496))))))) (q (q (q (q (q (q (w 0xa9a014c029002a 0x82c07380a70576 0x273400a80291562 0xc0134015816a) (w 0x3fc11d80dd1312 0x7fa013c041002a 0x91c59481230e3e 0x32c67e8a3b15aa)) (q (w 0x149c0ef88770ffa 0x26544f988e10d92 0x440ad863d081e 0x10405a8ab10376) (w 0x5407f80f701aa 0x1a2008c0271452 0x3fc0208501032a 0x9e00a8011004e))) (q (q (w 0x4401380b50381 0x9e392806c8023 0x3fc020807d13d5 0x9c014c011002a) (w 0x36c3aa402d8082 0x354506806d0d92 0xa400a80ff01ee 0xb4068840f0022)) (q (w 0x164000402d8082 0x1cc311804113ca 0xa2000c02d0052 0x283a017c041026a) (w 0xb4000802f0186 0x602080110052 0x2e401f87370049 0x3fc00f80010082)))) (q (q (q (w 0x5400f8aa5002a 0xaf404e80248023 0x17d4378850101fe 0x10400080150022) (w 0x32c058820e8003 0x1c9c48140118602 0x1c2c66d8a8e802b 0xa5413b401f8e4e)) (q (w 0x2ae40b787630646 0x15c14187a50f46 0x484655817b01aa 0x6ac12380110222) (w 0x1b8c19686cd02a2 0x10c0dd863d0ad2 0x418080b1099a 0xb7c04e80258196))) (q (q (w 0x5442fa80bf0612 0x5402987270426 0xcdc52c4029803e 0x3541d8830b03fe) (w 0x67416f8cab07b2 0x4420780250222 0x236c46e8011848e 0x84c2fa81510356)) (q (w 0x6ec31e80c90e4e 0xc0406580eb00a6 0x1b3400a801f0162 0x42012c001099a) (w 0x9401488ff1202 0x17d40a881ab01d6 0x1c9c10984cd0d9a 0x7c05881570196))))) (q (q (q (q (w 0x18f400a80010602 0x342008c0530376 0x4600880158e4a 0x4600885270029) (w 0x4400acc4d00dd 0x1b400a40118de2 0x3a2008c0110de2 0x5605b86f1189a)) (q (w 0x5200fc01113e5 0x7e00f80258e4a 0x285a014c7270029 0x30b2016c0250bea) (w 0x35c43385110d4a 0x91c2ed83bd0eda 0x4ac0658cfd120a 0x5dc0a18111188e))) (q (q (w 0x1bc403786d918f2 0x10c40168bbf1836 0x158c10581cd01a2 0x18f40a88011030e) (w 0x28340ea89950376 0x46012801f0052 0x2d6413b82690151 0x7dc3dd87bf0ec6)) (q (w 0xb40d58049048e 0x2efc037820b143a 0x26540dd863d0de2 0x5440148a0d03aa) (w 0xf406a8001002a 0x9400f80110252 0x5633080ca8023 0xa450681bb0022)))) (q (q (q (w 0xa3c0654011804a 0x9601f8016803f 0x682014c2e300d9 0x8e412e402d86c2) (w 0xf60f5821a805f 0x24a01fc3610235 0xd5c05d40418a6a 0x11e17a80ca8087)) (q (w 0x32a029c2030195 0xbe4065405785de 0x17e33280ca80b3 0x32a032c2510195) (w 0x95c065406984a6 0x1ce14680ca80df 0x98a03ac28b0195 0x994044407b84ca))) (q (q (w 0x1fe099828480fb 0x3232041c52318d9 0x20c4ed408598e2 0x54404089f90dce) (w 0x20629f8a0f0a7a 0x31b402786af0369 0x283a027c3fb0cbe 0x20e291822b173a)) (q (w 0x27e429b82e7141d 0x27044fc40838106 0x276c2a28535141e 0x20604089eb0106) (w 0x204459801107e5 0x20e60f8081934a 0x21202fc05f0dfd 0x5437c408589aa)))))) (q (q (q (q (q (w 0x226006823c810f 0x8b40538065005d 0x7a40298020805f 0x2622010c069009a) (w 0x1364d08003000a 0x93c0018005182d 0x40c4ca4053853a 0x14e02989cc80d3)) (q (w 0x23fc446806719ed 0x1ca033c9dd116a 0x17940d640218042 0x16bc0d6408d824e) (w 0x130c25f81ac8127 0xd0c1658074812f 0x28e11d83aa8133 0x8141ec80570739))) (q (q (w 0x41455a81428153 0x9ec1938084815f 0x152c2e88c8504e2 0x21637385f509aa) (w 0x2b64058cbbf183d 0x2d64089802c8167 0x1b643dd87bf0ec6 0xe840b5402d848e)) (q (w 0x216059858f010a 0x5ac087859b04f9 0x2ba05cc0b3010a 0x1844309825b0076) (w 0x1ae41a4807d033e 0x155415481450816 0xf1c1d086f9155e 0xee00586e7092e)))) (q (q (q (w 0x1de455c8ad50011 0x6c40b482250ef6 0x236401d88fd0396 0x276c03583a10116) (w 0x26fc5048aaf0aaa 0x283415885f5140e 0x22cc1b589eb0d9a 0x276c01686808013)) (q (w 0x2824004898d02fe 0x17d450389eb137e 0x2e404080871166 0x2cc2c7808502d6) (w 0xb650a80098dce 0x240168a71028d 0x144cb40098136 0xee60e802d8006))) (q (q (w 0x1f600480b3135e 0x2062ee85e105f9 0x2f3203ec07d1451 0xfc40314085805a) (w 0x106402387d280c7 0x1b9c04340478016 0x245df807c8117 0x28a400c8c1c8013)) (q (w 0x2405989af0136 0x44059816a8033 0x645df80090032 0x134426782aa8013) (w 0x28a401d809a8033 0xfc409680628077 0xee01d89ae80c7 0xa7a03ec00b014d))))) (q (q (q (q (w 0x2c24b40a78016 0x2ce005825e815f 0x4ca05cc00b055d 0x2c16540bb8016) (w 0x30600582c6817f 0x1e205ec00b0179 0x2c16240798016 0x1fe005807e8187)) (q (w 0x262054c00b0151 0x2c02740998016 0x860058020809f 0xea005c00b005d) (w 0x6bc18c402f95b2 0xee26a8ca90412 0x172a045c08b005d 0x2dec2f984d10826))) (q (q (w 0x2a4c3f5882309d6 0xfbc3bd877f0f06 0x18c03589b502d2 0x31e0ed830680c7) (w 0x13ac01986a517f1 0x1de42578a9315aa 0x5a403184330ef6 0x18e36c806b136a)) (q (w 0x7944d680c71415 0x278c3ff836b00c6 0x22ec50b89cb143a 0x148c08786cd0e62) (w 0x31e2fa80ab0a96 0x13aa065cbdd09d1 0x1de45498ad5175e 0x26d40b484330ef6)))) (q (q (q (w 0x13ac00c8b7a819b 0x1dec3bf8a930fd6 0xc200cc06b0196 0x1d943e786d9048e) (w 0x2be15380ae8063 0x1fbc402830d16f5 0x2bc4c6803f0062 0x4ec0b481110392)) (q (w 0x281c50489bf0032 0x1ac1b580e50bea 0x29ac5cf403f8d9a 0xcc21982490c5e) (w 0x212a019c4b109d2 0xa8c1218249044a 0x20143d687650506 0x269401f86910066))) (q (q (w 0x26fc05585230e66 0x1ac1b580e51412 0x27ac36689db1166 0x1b6450686830a96) (w 0x17d42a880c7140e 0x22c2a880c7151e 0x62019c02f0012 0x16fc2e84019819a)) (q (w 0x1b9c028403f81aa 0xea045c033005e 0x91c482814d0222 0x1b641b58301000e) (w 0x1c5578994800f 0x285c03585410dce 0x26b2003c03f0bea 0x18c0ed81e5060e)))))))) (q (q (q (q (q (q (w 0x17d450b836b0a82 0x3943668a1d1396 0x17d4055800713e6 0x22c57c8a150e62) (w 0x1764019802f0012 0x81402380a8800f 0x37c65c88d88077 0x62c0b6403f81aa)) (q (w 0xc041238045029a 0x1b9c557898d0dee 0x281c041836b09aa 0x281c36c803f0bea) (w 0x20405c403f8bea 0xcfc022c24d0b62 0x1ac54784d5007e 0x17840498080807f))) (q (q (w 0xcc5df803e808f 0xfe045802f000e 0x11c06085b103dd 0x22cc07688b31176) (w 0xfe0178007007e 0x91c40288350351 0xc636686d90062 0xac40188aaf1319)) (q (w 0x281c50689eb0d06 0x2ac04189bf1412 0x640b440318bea 0xc200cc53d00d6) (w 0x1c0198009177e 0x2601f802f0116 0x2abc452800303dd 0x240ae88bb1166)))) (q (q (q (w 0x2601780070066 0x2abc4c38003144d 0xcc00489db02a6 0xbc626802f000e) (w 0x280a003c02f02fe 0x2a2004c00700ba 0x214507402f817a 0x28a439989af0012)) (q (w 0xc60d38a028013 0x89c1128ad50071 0x5e40d887790d4e 0x192403581d705b2) (w 0x34c316403381be 0x2014353882d0eca 0x168c01480c902c2 0x1b426680e50d9a))) (q (q (w 0x28ec05083208073 0x5943bd87791572 0x11e0038024807f 0x11e0238a15151d) (w 0x51a02ec6e9010d 0x1bfa031c007004a 0x5c1724081802a 0x18a041c0071402)) (q (w 0x2402380638bda 0x24e2ad80808117 0x1e040f0815913b9 0x9143dd87c10ec6) (w 0x16bc04640a1823e 0x49c04b86070c12 0x21f401c89890ab6 0xcc0c2811d00aa))))) (q (q (q (q (w 0x14d4035840f007e 0x26444c3898f1302 0x1c02480ab0142 0x2cf404a80df0bda) (w 0x1b2c00485f50106 0xf6402c88928067 0x1c41d881c903ae 0x26544d68535013e)) (q (w 0x1b2c019872504de 0x11c04180df0116 0x51c1b4804c8067 0x1c9401cc5ed00da) (w 0xf201fc0090106 0x305401ec3d90566 0x24142e481fb0792 0x28ec088811903c6))) (q (q (w 0xa42d187fd17da 0x14d40ea89f3099a 0xfc50b826f135a 0xcc37480390d96) (w 0x242fa80df0106 0x18c0044029808e 0xe602387250067 0xfe4d680111175)) (q (w 0xa600480290072 0xca02ac73f0115 0xa601480470e52 0x22019c56500bd) (w 0x52463640599746 0x164014405f8aca 0x144654029808e 0x234a002c1550036)))) (q (q (q (w 0x232c049810300be 0x22642fa88db03aa 0x103c067401b8022 0x16402e88ca80b3) (w 0x17d446d803311a6 0xf2019c0111132 0x23040c083c9054e 0x232c08881190dd2)) (q (w 0x17d446d81030082 0x234a01ec0111132 0x2354019803d1746 0x17b400880050036) (w 0x16004800711ae 0x238400280551199 0x2812002c0470052 0x1cc40a34017802e))) (q (q (w 0x22b4008899e8037 0x75403480928023 0x278c2fa8a17007e 0xe40038a010e52) (w 0xa60458009008e 0xa4218872904dd 0xb02014c08b0072 0xbc4ca890506b2)) (q (w 0x30a017c52b0076 0x10c02089950222 0x285c50e89cb005e 0x81413780e50bea) (w 0xa44f98729135a 0x11c01c80071402 0x1600480050116 0x27cc00280ef007d)))))) (q (q (q (q (q (w 0x1c01480391402 0x3c4d140058012 0x2602689f6800f 0x12003c0071409) (w 0x244f5400580a6 0x14c4e08a2c8013 0x4c02285e8801f 0x4e00780c516da)) (q (w 0x26a014c0050169 0x14c0078013005a 0x14c018400f9382 0x3c01280b7001e) (w 0x4e03b88b0801f 0xb610080f5040d 0x28a2017c741001d 0x2f2c007403180a6))) (q (q (w 0x14016403380a6 0x7c05f8034805b 0xca00fc06f00e6 0xecc30d40358102) (w 0x1c2c14b827f0802 0x8201cc005001e 0x86114807d00ae 0x3a01dc9c10065)) (q (w 0xec500803d8e4a 0x13d463f80868077 0x5401a800d0072 0x3a01cc0050066) (w 0x1cf401f40418e52 0x104021c033001e 0x3c081801c808b 0xe401d80450082)))) (q (q (q (w 0x1c2c2af804e8073 0x1160028033001e 0x17d400780390569 0x1c9401f40398066) (w 0x2692023c033001e 0x1842ad81430042 0x3400a8035005a 0x289a010c0050066)) (q (w 0x3c3858103008a 0xe4010803b008e 0x17d4007809d0082 0x860078bb50066) (w 0x34016801f0285 0x540028239057e 0x2abc019401f8066 0x152c593402d8042))) (q (q (w 0xb6019800f005a 0xd650b869d1209 0xd200ec01d001d 0x9e40a1813d0e7a) (w 0x10c5b580bb00fe 0x3c016802f003a 0x8e415f86e90bea 0x14010801f0066)) (q (w 0xf40ea8a0c803b 0x760198021003a 0x1245388727001d 0x3c00e8021003e) (w 0x26b200ec9f3001f 0x28ac39a8005016a 0x5a00fc7310e4e 0x1411c401780da))))) (q (q (q (q (w 0xb6002823c8043 0x2ca017c00500f9 0x141364033800a 0xe60028278806b) (w 0x2ea01dc0050571 0x1401b403d800a 0x10600281f0806f 0x8b2021c0050095)) (q (w 0x141434045800a 0x12e0028078808f 0x2006c0050019 0x1403f4001800a) (w 0x13e0028088809b 0x28a2002c0050015 0x2804005c053177e 0x74036801f141a))) (q (q (w 0x22ec00080ac80ab 0x7c506405580aa 0x1b9c2a8805080b3 0x2e005805880a3) (w 0x17e00780ef13e5 0x21c00680150075 0x285c13784310206 0x27cc11d8a290bea)) (q (w 0x2c500805f001e 0x1ccc005c99500aa 0x5401489a4802b 0x1c9400f8a11003e) (w 0xc496403b8016 0x2c0298725145a 0x26ba028c03b00a2 0x10c0018015177e)))) (q (q (w 0x28b2021c0530076 0x2eb40a64055828e 0x18ac31786a70812 0x72404b81be80bf) (w 0x1e0c3d68169026e 0x2334070805f106a 0x54402485e310c6 0x14f4123813f0aa2)) (w 0x17e001899f00d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581209),(1,139103321989175),(2,135252883726376),(3,1013427572224737344),(4,954831297166606400),(5,1491056),(6,1351720),(7,213),(8,1121506263210393624),(9,14362001432),(10,1491009),(11,14362312789),(12,88308680034539762677162811461139189253434963369598996),(13,138555176222833),(14,917588),(15,97),(16,1499315),(17,8302025743849005228177),(18,2072790),(19,7584014421),(20,2072769),(22,12282265748),(23,1581230),(24,2031728),(25,2072750),(26,135252212572310),(27,1892535),(28,136901949841543),(29,1835190),(30,12953575607),(31,136896714375192),(32,1581213),(33,968373983764733976),(34,1581229),(35,118210453495967),(36,15099961385),(37,106115154362518),(38,135252883726486),(39,12282134568),(40,118209714249768),(41,121),(42,138546787582048),(43,106114751782952),(44,1835120),(45,138555109081185),(46,16711606312),(47,1551071831831783944136861808838806726184078447641488597017),(50,100617059360808),(51,46527645301904669328316415624702525462),(54,8322211925),(58,792724804889280552),(61,1035923583015108649),(66,136354542919800),(71,1121512867729408024),(72,7895918115861831000198),(76,7047480485058945548328),(81,14362288213),(82,14362320982),(83,1013416030843011231),(85,126457259827241),(86,1572989),(88,16711868481),(124,136904298913993),(128,16913465536),(130,118209782145156),(152,138552828133500),(232,864777999537676313),(252,139102583947348),(283,876630),(340,9187446928742395822239),(358,954846144130785364),(360,106114617499808),(407,34155954825252360077754390),(489,9335047902374241239068),(762,2040039),(960,3514649),(967,900803498021822473),(1145,1135023667215736916),(1312,217894373905014535678849130504),(1367,16711876791),(1384,9150553435095270719608),(1462,1572961),(1498,12214837302),(1503,16711950551),(1534,136905708282057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613905 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x74446683d30045 0x17c4788a410396 0x190c4cf853d00d6 0x154407c82470d06) (w 0x15400189af134e 0x14c02180150012 0x1b74005801f001e 0x2601d80510092)) (q (w 0x14c02a8003135d 0x7c00485f5002a 0xe00587250076 0x3c39280250261) (w 0x62001c00b0006 0x2efc4cb40098b46 0xc00f898d00a6 0x26245da80168017))) (q (q (w 0xe001800f0016 0xc029805d1451 0x5601580988017 0x19401a834b15a2) (w 0x840298a2d0066 0xc377804f001a 0xc02e800b0e7e 0x23cc00781f90033)) (q (w 0x7e1e8800b001e 0x6600f8019002d 0x6600c873f0015 0xd41a580150209) (w 0x56377802100ca 0x54019805d0201 0x13c00686ef000a 0xb3402540058006)))) (q (q (q (w 0xbc02b806500ea 0x13c006800f1342 0x280a006c0190006 0x1400580a3004e) (w 0x16001805d001a 0x2e05887330061 0x2c00e8729002d 0xa402d400b8e66)) (q (w 0x2c02989af141e 0x14c04289ae801b 0x27a2006c00b001a 0xc00789a1008e) (w 0x72c00440158016 0x2db45df89a48013 0x66005800d1346 0x268400c80ad00d9))) (q (q (w 0x6a00cc00f0016 0x3400c80590052 0x2200dc0590e4a 0x1b2436c868301c2) (w 0x23ec46b89d90156 0x4c4f489fb1402 0x1245fe80070082 0xdc007801b177e)) (q (w 0x34374800b000a 0x1e00182370032 0xaa400a80a5002d 0x840068019000e) (w 0xcbc00840078006 0x59c033808f007e 0x1e3c14087ab0f02 0x148c16881c9041a))))) (q (q (w 0x1245fe8aaf0156 0x24401682230036 0x444000800b001e 0xd2c03d823f009a) (w 0x1401b80210dd2 0x3400c803d0072 0x600385010006 0x11400080a70035)) (q (w 0x1ba41a5807b0592 0xe400280370042 0xc0068019007a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h63 h64 h92 h94 h114 h120 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z817,(R Z4129 u120 120),Z817,Z817⟩,(R u114 Z1755 114),Z2483⟩,⟨⟨Z187,Z3904,Z187,Z187⟩,Z1013,(R u101 Z1932 101),(R Z2803 u120 120)⟩,⟨⟨Z502,Z3975,Z502,Z502⟩,(R u57 Z1239 57),Z2170,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,(R u94 (R u85 Z1482 85) 94),(R u101 Z2311 101),Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4156,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1799,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z332,Z3922,Z332,Z332⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,(R Z1311 u30 30),Z2222,(R u63 Z3237 63)⟩,⟨⟨(R Z692 u30 30),Z4068,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u94 Z1542 94),Z2347,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1842,Z2653⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,(R u21 Z1130 21),Z2048,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z555,Z4012,Z555,Z555⟩,Z1381,Z2241,(R u64 Z3280 64)⟩,⟨⟨Z772,Z4086,Z772,Z772⟩,Z1574,Z2375,Z3569⟩⟩,⟨⟨⟨Z155,Z3880,Z155,Z155⟩,Z983,(R u37 Z1885 37),(R u114 Z2688 114)⟩,⟨⟨Z472,(R Z3957 u120 120),Z472,Z472⟩,Z1188,Z2117,(R u57 Z3014 57)⟩,⟨⟨Z587,Z4031,Z587,Z587⟩,Z1402,Z2264,Z3335⟩,⟨⟨Z794,Z4109,Z794,Z794⟩,(R u37 (R u1 Z1677 1) 37),Z2413,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,Z4135,Z821,Z821⟩,Z1765,(R Z2487 u128 128)⟩,⟨⟨Z192,Z3908,Z192,Z192⟩,Z1034,(R u101 Z1937 101),Z2829⟩,⟨⟨Z507,Z3979,Z507,Z507⟩,(R u57 Z1251 57),Z2192,(R Z3155 u127 127)⟩,⟨⟨(R Z644 u5 5),Z4054,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1493 85),(R u101 Z2320 101),Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z906 u50 50),(R Z4162 u120 120),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1813,Z2615⟩,⟨⟨Z343,Z3926,Z343,Z343⟩,(R u85 Z1068 85),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨Z533,Z3997,Z533,Z533⟩,(R u94 Z1331 94),Z2226,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u94 Z700 94),Z4073,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u94 Z1546 94),Z2358,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3833,(R u65 Z115 65),(R u65 Z115 65)⟩,Z946,Z1849,Z2657⟩,⟨⟨(R u65 Z441 65),Z3944,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1156 85),(R Z2060 u120 120),(R u57 Z2952 57)⟩,⟨⟨Z559,Z4018,Z559,Z559⟩,(R Z1388 u92 92),Z2251,(R u64 Z3284 64)⟩,⟨⟨Z777,Z4094,Z777,Z777⟩,Z1585,Z2382,Z3575⟩⟩,⟨⟨⟨Z160,Z3884,Z160,Z160⟩,Z992,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,Z1199,Z2139,(R u121 Z3029 121)⟩,⟨⟨Z591,Z4036,Z591,Z591⟩,Z1406,Z2268,Z3351⟩,⟨⟨Z802,Z4114,Z802,Z802⟩,(R u101 (R u65 Z1703 65) 101),Z2426,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,Z4139,Z830,Z830⟩,Z1774,(R u114 Z2579 114)⟩,⟨⟨Z262,Z3913,Z262,Z262⟩,(R Z1040 u92 92),Z1957,(R u64 Z2879 64)⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,(R u121 Z1274 121),Z2196,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,(R u94 Z1532 94),Z2330,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1818,Z2620⟩,⟨⟨(R Z352 u69 69),Z3930,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1082 21),Z2017,(R u121 Z2937 121)⟩,⟨⟨Z543,Z4003,Z543,Z543⟩,Z1355,Z2230,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z719,Z4077,Z719,Z719⟩,Z1553,Z2367,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1856,Z2667⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z565,Z4022,Z565,Z565⟩,(R Z1392 u92 92),Z2255,Z3319⟩,⟨⟨Z783,Z4098,Z783,Z783⟩,Z1606,(R u63 Z2390 63),Z3589⟩⟩,⟨⟨⟨Z175,Z3896,Z175,Z175⟩,Z997,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z489,Z3966,Z489,Z489⟩,Z1214,Z2143,Z3052⟩,⟨⟨Z600,Z4040,Z600,Z600⟩,Z1411,Z2273,Z3401⟩,⟨⟨Z808,Z4119,Z808,Z808⟩,Z1727,(R u64 Z2451 64),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4151,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1788,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3918,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R u57 Z2917 57)⟩,⟨⟨Z519,Z3988,Z519,Z519⟩,Z1296,Z2218,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R Z666 u69 69),Z4063,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u94 Z1538 94),Z2341,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),Z1834,Z2644⟩,⟨⟨Z400,Z3935,Z400,Z400⟩,(R u94 (R u85 Z1110 85) 94),Z2030,(R u121 Z2941 121)⟩,⟨⟨Z547,Z4008,Z547,Z547⟩,Z1364,Z2236,(R u64 Z3276 64)⟩,⟨⟨Z747,Z4082,Z747,Z747⟩,(R u63 Z1569 63),Z2371,Z3560⟩⟩,⟨⟨⟨Z146,Z3864,Z146,Z146⟩,Z971,Z1868,Z2681⟩,⟨⟨Z465,Z3952,Z465,Z465⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,Z1397,Z2260,Z3325⟩,⟨⟨Z789,Z4104,Z789,Z789⟩,(R (R Z1657 u92 92) u128 128),Z2400,Z3620⟩⟩,⟨⟨⟨Z181,Z3900,Z181,Z181⟩,Z1006,(R u37 Z1906 37),Z2753⟩,⟨⟨Z498,Z3970,Z498,Z498⟩,Z1225,(R Z2166 u122 122),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z615 u92 92),Z4045,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1470 u30 30),(R u37 Z2287 37),Z3432⟩,⟨⟨Z812,Z4124,Z812,Z812⟩,Z1751,Z2465,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,Z4130,Z818,Z818⟩,(R u114 Z1757 114),(R Z2484 u128 128)⟩,⟨⟨Z188,Z3905,Z188,Z188⟩,Z1014,(R u101 Z1933 101),(R u63 Z2811 63)⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,(R u57 Z1242 57),Z2179,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z621,Z4051,Z621,Z621⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4157,Z883,Z883⟩,Z1800,Z2594⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨Z530,Z3994,Z530,Z530⟩,Z1312,Z2223,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z694 u30 30),Z4069,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u94 Z1543 94),Z2348,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,Z943,Z1843,Z2654⟩,⟨⟨Z429,Z3941,Z429,Z429⟩,(R u21 Z1133 21),Z2052,(R u57 Z2947 57)⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,Z1384,Z2242,(R u64 Z3281 64)⟩,⟨⟨Z773,Z4089,Z773,Z773⟩,Z1580,Z2377,Z3570⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,Z985,(R u37 (R Z1888 u5 5) 37),(R u114 Z2689 114)⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,Z1189,Z2122,(R u57 Z3015 57)⟩,⟨⟨Z588,Z4032,Z588,Z588⟩,Z1403,Z2265,Z3337⟩,⟨⟨Z795,(R Z4110 u120 120),Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),Z2415,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,Z4136,Z822,Z822⟩,Z1770,Z2488⟩,⟨⟨Z193,Z3909,Z193,Z193⟩,(R Z1036 u92 92),(R u101 Z1938 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z508,Z3981,Z508,Z508⟩,Z1256,Z2193,Z3158⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,(R u94 Z1527 94),(R u101 Z2322 101),Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z908 u50 50),(R Z4163 u120 120),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1814,Z2616⟩,⟨⟨Z344,Z3927,Z344,Z344⟩,(R u85 Z1069 85),Z2009,(R u57 Z2929 57)⟩,⟨⟨Z539,Z3998,Z539,Z539⟩,(R (R Z1338 u92 92) u122 122),Z2227,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u94 Z703 94),Z4074,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u94 Z1547 94),Z2359,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,(R u65 Z116 65),(R u65 Z116 65)⟩,Z956,Z1850,Z2664⟩,⟨⟨(R u65 Z443 65),Z3945,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),Z2064,(R u57 Z2953 57)⟩,⟨⟨Z560,Z4019,Z560,Z560⟩,(R Z1389 u92 92),Z2252,(R u64 Z3290 64)⟩,⟨⟨Z778,(R Z4095 u120 120),Z778,Z778⟩,Z1587,(R u63 Z2385 63),Z3577⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,Z993,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,Z1200,Z2140,(R u121 Z3039 121)⟩,⟨⟨Z595,Z4037,Z595,Z595⟩,Z1408,Z2269,Z3372⟩,⟨⟨Z804,Z4115,Z804,Z804⟩,(R u101 (R u65 Z1704 65) 101),(R Z2434 u127 127),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1775,(R u114 Z2580 114)⟩,⟨⟨(R Z272 u5 5),(R Z3914 u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1041 u92 92),Z1958,Z2882⟩,⟨⟨Z515,Z3985,Z515,Z515⟩,(R u121 Z1277 121),Z2205,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,(R u94 Z1533 94),Z2335,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3791,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z924 114),Z1819,Z2630⟩,⟨⟨Z353,Z3931,Z353,Z353⟩,(R u94 (R u85 Z1104 85) 94),Z2024,(R u121 Z2938 121)⟩,⟨⟨Z544,Z4004,Z544,Z544⟩,Z1358,Z2231,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z724,Z4079,Z724,Z724⟩,Z1559,Z2368,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,Z1861,(R u114 Z2675 114)⟩,⟨⟨Z455,Z3949,Z455,Z455⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u57 Z3001 57)⟩,⟨⟨Z566,Z4023,Z566,Z566⟩,Z1393,Z2256,Z3321⟩,⟨⟨Z784,Z4099,Z784,Z784⟩,(R u64 Z1626 64),(R u63 Z2394 63),Z3608⟩⟩,⟨⟨⟨Z176,Z3897,Z176,Z176⟩,Z1003,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,Z1216,Z2154,Z3076⟩,⟨⟨(R Z612 u92 92),Z4041,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1412,Z2276,Z3410⟩,⟨⟨Z809,(R Z4120 u120 120),Z809,Z809⟩,(R Z1735 u50 50),Z2457,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u85 (R u65 Z862 65) 85),Z4152,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1796,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z305,Z3919,Z305,Z305⟩,(R u21 Z1052 21),(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨Z520,Z3990,Z520,Z520⟩,Z1302,Z2219,(R u63 Z3225 63)⟩,⟨⟨(R Z668 u69 69),Z4065,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 Z1539 94),Z2342,Z3495⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,(R u114 Z929 114),Z1839,Z2646⟩,⟨⟨Z402,(R Z3936 u120 120),Z402,Z402⟩,(R u94 (R u85 Z1111 85) 94),Z2031,(R u121 Z2942 121)⟩,⟨⟨Z548,(R Z4009 u120 120),Z548,Z548⟩,Z1365,Z2237,(R u64 Z3277 64)⟩,⟨⟨Z749,Z4083,Z749,Z749⟩,(R u63 Z1571 63),Z2372,Z3563⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,Z979,Z1869,Z2682⟩,⟨⟨Z466,Z3954,Z466,Z466⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,Z1398,Z2261,Z3327⟩,⟨⟨Z790,Z4105,Z790,Z790⟩,Z1659,(R u63 Z2401 63),Z3632⟩⟩,⟨⟨⟨Z182,Z3901,Z182,Z182⟩,Z1007,(R u37 Z1907 37),(R Z2778 u50 50)⟩,⟨⟨Z499,Z3971,Z499,Z499⟩,(R Z1230 u120 120),(R Z2167 u122 122),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z616 u92 92),(R Z4046 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u94 (R u85 Z1475 85) 94),(R u37 Z2296 37),Z3433⟩,⟨⟨Z813,Z4126,Z813,Z813⟩,(R u114 Z1752 114),Z2470,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3715,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z819,Z4131,Z819,Z819⟩,(R u114 Z1758 114),(R Z2485 u128 128)⟩,⟨⟨Z189,Z3906,Z189,Z189⟩,Z1015,(R u101 Z1934 101),Z2813⟩,⟨⟨Z505,(R Z3977 u120 120),Z505,Z505⟩,(R u57 Z1245 57),Z2188,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,(R u85 Z1488 85),(R u101 Z2316 101),Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4158,Z894,Z894⟩,Z1808,Z2604⟩,⟨⟨Z335,Z3924,Z335,Z335⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨Z531,Z3995,Z531,Z531⟩,(R Z1313 u30 30),Z2224,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R Z697 u30 30),Z4070,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u94 Z1544 94),Z2353,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,Z1844,Z2655⟩,⟨⟨(R u65 Z434 65),Z3942,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1141 21),Z2055,(R u57 Z2949 57)⟩,⟨⟨Z557,Z4014,Z557,Z557⟩,Z1386,Z2243,(R u64 Z3282 64)⟩,⟨⟨Z774,Z4090,Z774,Z774⟩,Z1582,Z2379,Z3572⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,Z989,(R u101 Z1889 101),Z2693⟩,⟨⟨Z475,Z3959,Z475,Z475⟩,Z1194,Z2135,(R u121 Z3027 121)⟩,⟨⟨Z589,Z4034,Z589,Z589⟩,Z1404,Z2266,Z3339⟩,⟨⟨Z796,Z4111,Z796,Z796⟩,(R u101 (R u65 Z1692 65) 101),Z2417,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z823,(R Z4137 u120 120),Z823,Z823⟩,Z1771,(R Z2511 u50 50)⟩,⟨⟨Z247,Z3911,Z247,Z247⟩,(R Z1037 u92 92),(R u101 Z1939 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z510,Z3982,Z510,Z510⟩,(R u121 Z1265 121),Z2194,(R u94 Z3193 94)⟩,⟨⟨Z648,Z4056,Z648,Z648⟩,(R u94 Z1529 94),Z2325,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z4165,Z920,Z920⟩,Z1815,Z2618⟩,⟨⟨Z346,Z3928,Z346,Z346⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z541,Z3999,Z541,Z541⟩,Z1341,Z2228,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u94 Z707 94),(R Z4075 u120 120),(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1550 94),Z2361,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,Z957,Z1851,Z2665⟩,⟨⟨(R u65 Z447 65),Z3946,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u57 Z2956 57)⟩,⟨⟨Z561,Z4020,Z561,Z561⟩,(R Z1390 u92 92),Z2253,Z3317⟩,⟨⟨Z779,(R Z4096 u120 120),Z779,Z779⟩,Z1591,(R u63 Z2388 63),Z3578⟩⟩,⟨⟨⟨Z163,Z3892,Z163,Z163⟩,Z994,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z480,Z3964,Z480,Z480⟩,Z1201,Z2141,(R u121 Z3040 121)⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,Z1409,Z2270,Z3392⟩,⟨⟨Z806,Z4117,Z806,Z806⟩,Z1712,Z2435,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1782,(R u114 Z2583 114)⟩,⟨⟨Z289,Z3915,Z289,Z289⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R u57 Z2914 57)⟩,⟨⟨Z516,Z3986,Z516,Z516⟩,Z1282,Z2214,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z663,(R Z4061 u120 120),Z663,Z663⟩,(R u94 Z1536 94),Z2336,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z925 114),Z1822,Z2641⟩,⟨⟨Z376,Z3933,Z376,Z376⟩,(R u94 (R u85 Z1107 85) 94),Z2028,(R u121 Z2939 121)⟩,⟨⟨Z545,Z4006,Z545,Z545⟩,Z1362,Z2232,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z731,Z4080,Z731,Z731⟩,(R u63 Z1560 63),Z2369,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1865,(R u114 Z2676 114)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R u57 Z3002 57)⟩,⟨⟨Z567,Z4024,Z567,Z567⟩,Z1395,Z2257,Z3322⟩,⟨⟨Z787,Z4100,Z787,Z787⟩,(R u94 Z1635 94),Z2395,Z3609⟩⟩,⟨⟨⟨Z177,Z3898,Z177,Z177⟩,Z1004,(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,Z1219,Z2158,Z3086⟩,⟨⟨Z613,Z4043,Z613,Z613⟩,Z1414,(R u37 Z2278 37),Z3412⟩,⟨⟨Z810,Z4121,Z810,Z810⟩,Z1749,Z2462,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4154 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1797,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z308,Z3920,Z308,Z308⟩,(R u21 Z1057 21),(R u101 Z1986 101),(R u57 Z2921 57)⟩,⟨⟨Z521,Z3991,Z521,Z521⟩,(R Z1309 u30 30),Z2220,(R u63 Z3227 63)⟩,⟨⟨(R Z669 u69 69),Z4066,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 Z1540 94),Z2345,Z3496⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,Z930,Z1840,Z2647⟩,⟨⟨Z403,Z3937,Z403,Z403⟩,(R u85 Z1112 85),Z2042,(R u121 Z2943 121)⟩,⟨⟨Z550,(R Z4010 u120 120),Z550,Z550⟩,Z1366,Z2238,(R u64 Z3278 64)⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,(R u63 Z1572 63),Z2373,Z3564⟩⟩,⟨⟨⟨Z151,Z3868,Z151,Z151⟩,Z980,Z1870,Z2683⟩,⟨⟨Z469,Z3955,Z469,Z469⟩,Z1180,(R u121 Z2106 121),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z582,Z4029,Z582,Z582⟩,Z1399,Z2262,Z3328⟩,⟨⟨Z792,Z4107,Z792,Z792⟩,(R u37 (R u1 Z1666 1) 37),Z2409,Z3637⟩⟩,⟨⟨⟨Z184,Z3902,Z184,Z184⟩,Z1011,(R u37 Z1910 37),(R u114 Z2796 114)⟩,⟨⟨Z500,Z3972,Z500,Z500⟩,(R Z1231 u120 120),(R Z2168 u122 122),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z617 u92 92),Z4047,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u94 (R u85 Z1478 85) 94),(R u101 Z2304 101),Z3434⟩,⟨⟨Z815,Z4127,Z815,Z815⟩,Z1753,Z2474,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,Z4134,Z820,Z820⟩,Z1760,(R Z2486 u128 128)⟩,⟨⟨Z190,Z3907,Z190,Z190⟩,Z1031,(R u101 Z1936 101),(R u63 Z2823 63)⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,(R u57 Z1248 57),Z2191,(R u121 Z3137 121)⟩,⟨⟨(R Z640 u5 5),Z4053,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1490 85),(R u101 Z2317 101),Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,Z4159,Z897,Z897⟩,Z1811,Z2607⟩,⟨⟨Z336,Z3925,Z336,Z336⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,(R Z1314 u30 30),Z2225,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z698,Z4072,Z698,Z698⟩,(R u94 Z1545 94),Z2356,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,Z945,Z1845,Z2656⟩,⟨⟨(R u65 Z437 65),Z3943,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R Z2058 u120 120),(R u57 Z2950 57)⟩,⟨⟨Z558,Z4017,Z558,Z558⟩,Z1387,Z2250,(R u64 Z3283 64)⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,Z1584,Z2380,Z3574⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,Z991,(R u101 Z1890 101),(R Z2698 u120 120)⟩,⟨⟨Z477,Z3961,Z477,Z477⟩,Z1195,Z2138,(R u121 Z3028 121)⟩,⟨⟨Z590,Z4035,Z590,Z590⟩,Z1405,Z2267,Z3341⟩,⟨⟨Z801,Z4112,Z801,Z801⟩,(R u101 (R u65 Z1698 65) 101),Z2421,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z824,Z4138,Z824,Z824⟩,Z1773,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z261,Z3912,Z261,Z261⟩,(R Z1039 u92 92),(R u101 Z1941 101),(R u64 Z2867 64)⟩,⟨⟨Z511,Z3983,Z511,Z511⟩,(R u121 Z1271 121),Z2195,(R u94 Z3204 94)⟩,⟨⟨Z651,Z4058,Z651,Z651⟩,(R u94 Z1530 94),Z2329,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z922 114),Z1817,Z2619⟩,⟨⟨(R Z348 u69 69),Z3929,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1077 21),Z2016,(R u121 Z2936 121)⟩,⟨⟨Z542,Z4000,Z542,Z542⟩,Z1349,Z2229,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u94 Z716 94),Z4076,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u94 Z1551 94),Z2366,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1854,Z2666⟩,⟨⟨(R u65 Z449 65),Z3947,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z2999⟩,⟨⟨Z564,Z4021,Z564,Z564⟩,(R Z1391 u92 92),Z2254,Z3318⟩,⟨⟨Z782,Z4097,Z782,Z782⟩,Z1596,Z2389,Z3579⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,Z995,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z488,Z3965,Z488,Z488⟩,Z1213,Z2142,(R u121 Z3041 121)⟩,⟨⟨Z598,Z4039,Z598,Z598⟩,Z1410,Z2271,Z3399⟩,⟨⟨Z807,Z4118,Z807,Z807⟩,Z1723,Z2439,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4150 u120 120),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1785,(R u114 Z2586 114)⟩,⟨⟨(R Z297 u69 69),Z3916,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u57 Z2916 57)⟩,⟨⟨Z518,Z3987,Z518,Z518⟩,Z1288,Z2217,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R Z665 u69 69),Z4062,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u94 Z1537 94),Z2340,Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1828,Z2642⟩,⟨⟨Z379,Z3934,Z379,Z379⟩,(R u85 Z1109 85),Z2029,(R u121 Z2940 121)⟩,⟨⟨Z546,Z4007,Z546,Z546⟩,Z1363,Z2233,(R u64 Z3275 64)⟩,⟨⟨Z734,Z4081,Z734,Z734⟩,(R u63 Z1566 63),Z2370,Z3559⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,Z970,Z1866,(R u114 Z2677 114)⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R u57 Z3003 57)⟩,⟨⟨Z573,Z4025,Z573,Z573⟩,Z1396,Z2259,Z3323⟩,⟨⟨Z788,Z4103,Z788,Z788⟩,(R u94 Z1646 94),(R u63 Z2399 63),Z3613⟩⟩,⟨⟨⟨Z178,Z3899,Z178,Z178⟩,Z1005,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,Z1222,(R Z2164 u122 122),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4044,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u21 Z1467 21),(R u37 Z2284 37),Z3424⟩,⟨⟨Z811,Z4122,Z811,Z811⟩,(R u114 Z1750 114),Z2463,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4155 u120 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1798,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z331,Z3921,Z331,Z331⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u57 Z2922 57)⟩,⟨⟨Z522,Z3992,Z522,Z522⟩,(R Z1310 u30 30),Z2221,(R u63 Z3231 63)⟩,⟨⟨Z671,Z4067,Z671,Z671⟩,(R u94 Z1541 94),Z2346,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1841,Z2652⟩,⟨⟨Z404,Z3938,Z404,Z404⟩,Z1129,Z2046,(R u121 Z2944 121)⟩,⟨⟨Z554,Z4011,Z554,Z554⟩,Z1367,Z2239,(R u64 Z3279 64)⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,(R u63 Z1573 63),Z2374,Z3568⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,Z982,(R u37 Z1879 37),(R u114 Z2687 114)⟩,⟨⟨Z471,Z3956,Z471,Z471⟩,Z1182,Z2112,(R u57 Z3013 57)⟩,⟨⟨Z586,(R Z4030 u120 120),Z586,Z586⟩,Z1400,Z2263,Z3331⟩,⟨⟨Z793,Z4108,Z793,Z793⟩,(R u37 (R u1 Z1672 1) 37),Z2412,Z3639⟩⟩,⟨⟨⟨Z185,Z3903,Z185,Z185⟩,Z1012,(R u37 Z1913 37),(R u114 Z2797 114)⟩,⟨⟨Z501,Z3974,Z501,Z501⟩,Z1235,(R Z2169 u122 122),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u94 (R u85 Z1481 85) 94),(R u101 Z2310 101),Z3436⟩,⟨⟨Z816,Z4128,Z816,Z816⟩,(R u114 Z1754 114),(R Z2482 u128 128),Z3708⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
