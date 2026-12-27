import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2713732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 98531217785703672605851654) (lf 1612349146718330918)) (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (lf 8781505959783715618958) (lf 15906480269) (lf 2056403)) (node (node (lf 118208171532423) (lf 117659824472116) (lf 118208171532423) (lf 118208171532423)) (lf 136901614297269) (lf 1540282755446259734) (lf 2072801)) (node (node (lf 6509830161) (lf 136352864600136) (lf 6509830161) (lf 6509830161)) (lf 106115691405471) (lf 139103053717661) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 1646665) (lf 66527500754985)) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (lf 11879686313) (lf 13893165199) (lf 17114800375)) (node (node (lf 102815008792731) (lf 125356540198966) (lf 102815008792731) (lf 102815008792731)) (lf 12819325083) (lf 136903762043093) (lf 3416479)) (node (node (lf 319523) (lf 15772336214) (lf 319523) (lf 319523)) (lf 9371810785588751483038) (lf 69825364418639) (lf 3178821))) (node (node (node (lf 2617434119) (lf 15771762704) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 936859236700815496) (lf 15906676909)) (node (node (lf 1237139) (lf 876579) (lf 1237139) (lf 1237139)) (lf 169328817643556) (lf 123709085556937) (lf 16980599003)) (node (node (lf 103914386186381) (lf 15772155968) (lf 103914386186381) (lf 103914386186381)) (lf 106115557187765) (lf 14832853203) (lf 3244315)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 1630403) (lf 9371954918371161194702) (lf 3178833))) (node (node (node (lf 1140924421) (lf 125354795368476) (lf 1140924421) (lf 1140924421)) (lf 1433647) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 2080563219) (lf 116559507521576) (lf 2080563219) (lf 2080563219)) (lf 105015777091751) (lf 14698569875) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 1925187) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 53332555702301) (lf 3457321)) (node (lf 88859811084653856798556166) (lf 117111478853765) (lf 8634112179769926238370) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 113812943986823) (lf 127008828350631)) (node (node (lf 95118293082253) (lf 10604077086) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 6376005711) (lf 1728691)) (node (node (lf 963857191810515078) (lf 12080472116) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288703145) (lf 119311441649815) (lf 2040001)) (node (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 9298167940976811278492) (lf 3424567))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 57729259986953) (lf 57731139051561)) (node (node (lf 1187857) (lf 1597603) (lf 1187857) (lf 1187857)) (lf 12953460905) (lf 53331750412361) (lf 17114783975)) (node (node (lf 981886983818403986) (lf 136351656640566) (lf 981886983818403986) (lf 981886983818403986)) (lf 9224227824150620029082) (lf 123709622493385) (lf 3547567)) (node (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 1441187619047702576) (lf 123710025195735) (lf 3342663))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 647245) (lf 130307497500845)) (node (node (lf 14161207443) (lf 16643981347) (lf 14161207443) (lf 14161207443)) (lf 12148170917) (lf 123709085556881) (lf 16846119099)) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 14967070875) (lf 3440925)) (node (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412161093) (lf 53332689952801) (lf 3539285))) (node (node (node (lf 4899086345) (lf 136349911810076) (lf 4899086345) (lf 4899086345)) (lf 7449485359) (lf 7315529805) (lf 1958097)) (node (node (lf 3691241495) (lf 126455112319016) (lf 3691241495) (lf 3691241495)) (lf 105015642742935) (lf 121510330785989) (lf 9408965512754617893054)) (node (node (lf 2214846481) (lf 16644595832) (lf 2214846481) (lf 2214846481)) (lf 35738356211759) (lf 123709890978005) (lf 3195179)) (node (lf 127005338443943) (lf 125907840311429) (lf 130307497435301) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 918820095555379332) (lf 139648580960286) (lf 918820095555379332) (lf 918820095555379332)) (lf 11215908654132681342992) (lf 7449731143) (lf 991317)) (node (node (lf 18790744086) (lf 139650057355316) (lf 18790744086) (lf 18790744086)) (lf 864792845495992488) (lf 9076798002144061571270) (lf 3187075)) (node (node (lf 106113677893777) (lf 15772319828) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866551) (lf 53332690034719) (lf 3277117))) (node (node (node (lf 1351813) (lf 100065222246416) (lf 1351813) (lf 1351813)) (lf 1433773) (lf 12101532526851584983048) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 14362001443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 12396576851988690042896) (lf 16577781943)) (node (node (lf 10478020867438799962124) (lf 13087801408) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 68723839311931) (lf 1008925627905638600) (lf 3522833)) (node (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (lf 12953575609) (lf 123710025162911) (lf 3490121))) (node (node (node (lf 13355835527) (lf 98966515908636) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 1679555) (lf 69826438094895)) (node (node (lf 14295670931) (lf 17046683683) (lf 14295670931) (lf 14295670931)) (lf 846777897163571364) (lf 14027399313) (lf 16980484317)) (node (node (lf 122606352326799) (lf 14362894422) (lf 122606352326799) (lf 122606352326799)) (lf 103915996946589) (lf 53332555817045) (lf 3522847)) (node (node (lf 30239724216359) (lf 16912449643) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692805) (lf 1585320401457348640) (lf 3490135))) (node (node (node (lf 110512261111943) (lf 10940039198) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 14027432133) (lf 15906513073)) (node (node (lf 5838921751) (lf 138549740404776) (lf 5838921751) (lf 5838921751)) (lf 7010591510958326464662) (lf 14832804037) (lf 17114833089)) (node (node (lf 53330676293663) (lf 17047249022) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 139103053766813) (lf 3326251)) (node (lf 100617059360903) (lf 8412670172895966150788) (lf 1062975421309026468) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 8486466157489772093634) (lf 66527500755045)) (node (node (lf 9961593105863934074886) (lf 12080930868) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460911) (lf 16040730831) (lf 1024053)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 4094124059) (lf 9076798002144061472918) (lf 3260675)) (node (node (lf 1008911880453079184) (lf 123159664394326) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 140200551833759) (lf 69825498701903) (lf 3440961))) (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 119310502125705) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 15301640227) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 114912858284177) (lf 16712130777)) (node (node (lf 10478164998020239958028) (lf 123158187999296) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 35738221912093) (lf 1794139) (lf 3424537)) (node (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 140202699612319) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 109961632350236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 1794255) (lf 16040911055)) (node (node (lf 14295670917) (lf 105564391079976) (lf 14295670917) (lf 14295670917)) (lf 170427993604118) (lf 14698586323) (lf 69826438225983)) (node (node (lf 8191210140627843104918) (lf 15302418532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 53332555767885) (lf 3309863)) (node (node (lf 56627600613383) (lf 138555109113976) (lf 56627600613383) (lf 56627600613383)) (lf 117111747322053) (lf 15101321433) (lf 3293533))) (node (node (node (lf 110512261177481) (lf 10603749406) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 15906480325) (lf 2023651)) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651826838) (lf 188022797295686) (lf 2089153)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672815) (lf 123709890863261) (lf 3309873)) (node (lf 8486322024707362447522) (lf 56630687899719) (lf 61029942616103) (lf 3244399))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 57727649128487) (lf 98531217821735768159698950) (lf 1612345848116068390)) (node (node (lf 9887797121270329483268) (lf 123155906297886) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 119311441748167) (lf 2072769)) (node (node (lf 6510092321) (lf 138551887888456) (lf 6510092321) (lf 6510092321)) (lf 140200686117051) (lf 139103053652125) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 828755251310133384) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 96217938911367) (lf 548899) (lf 96217938911367) (lf 96217938911367)) (lf 12953460909) (lf 16040714383) (lf 16712130791)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 16845889723) (lf 123709622509769) (lf 3449251)) (node (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (lf 9371810785588483047582) (lf 69825364418591) (lf 3227973))) (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 972888033719779464) (lf 16980484301)) (node (node (lf 1269907) (lf 1925155) (lf 1269907) (lf 1269907)) (lf 101716973740197) (lf 14027432137) (lf 16980598971)) (node (node (lf 10805813389) (lf 136352327729216) (lf 10805813389) (lf 10805813389)) (lf 103916399665309) (lf 16846135515) (lf 3326235)) (node (node (lf 125905424130181) (lf 15435915366) (lf 125905424130181) (lf 125905424130181)) (lf 1728707) (lf 9371954918371161129118) (lf 3375445))) (node (node (node (lf 2751537157) (lf 126454307012636) (lf 2751537157) (lf 2751537157)) (lf 3288719399) (lf 1679437) (lf 131407143362735)) (node (node (lf 3691175955) (lf 117659019165736) (lf 3691175955) (lf 3691175955)) (lf 101717107859607) (lf 8043744303020015894674) (lf 17114816703)) (node (node (lf 2214846493) (lf 1597547) (lf 2214846493) (lf 2214846493)) (lf 35738356244535) (lf 68725987057693) (lf 3506473)) (node (lf 88859811120685952352403462) (lf 125907571875973) (lf 1876069) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 112710479126669) (lf 15771877406) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 7449747535) (lf 1126035161941164210)) (node (node (lf 963870385950048390) (lf 15772057652) (lf 963870385950048390) (lf 963870385950048390)) (lf 136902151184565) (lf 135804250415255) (lf 1843393)) (node (node (lf 106113677910161) (lf 125358553464916) (lf 106113677910161) (lf 106113677910161)) (lf 106115691307167) (lf 1826911) (lf 3473719))) (node (node (node (lf 1155205) (lf 9663963152) (lf 1155205) (lf 1155205)) (lf 385059) (lf 57729796874249) (lf 66527500509225)) (node (node (lf 44533509398537) (lf 13422362659) (lf 44533509398537) (lf 44533509398537)) (lf 11879653521) (lf 53331750395977) (lf 17114783959)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 136904298930389) (lf 3383707)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 1441187619047702560) (lf 123710025195679) (lf 3375433))) (node (node (node (lf 13355786375) (lf 10469269532) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 745551) (lf 1957999)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 14027432081) (lf 9372081034554964132026)) (node (node (lf 86441664369572614550798358) (lf 14227767363) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 14698569883) (lf 3522845)) (node (node (lf 8412490009117514285188) (lf 139653412798566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505183301) (lf 53332555735073) (lf 3359063))) (node (node (node (lf 4899282953) (lf 138548935098396) (lf 4899282953) (lf 4899282953)) (lf 4228243495) (lf 5436448781) (lf 1958065)) (node (node (lf 5838725143) (lf 11275165736) (lf 5838725143) (lf 5838725143)) (lf 135802505322663) (lf 121510599237829) (lf 17114833145)) (node (node (lf 4362346527) (lf 16912449603) (lf 4362346527) (lf 4362346527)) (lf 35738356211743) (lf 123709890977949) (lf 3244331)) (node (lf 100616656707719) (lf 125908377182341) (lf 129757741859012) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 118211393151111) (lf 1108012517094375590)) (node (node (lf 918828891648401540) (lf 11274616867) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 7449862223) (lf 991285)) (node (node (lf 18790662152) (lf 105565330604086) (lf 18790662152) (lf 18790662152)) (lf 1116998273120780456) (lf 8191327264458147414166) (lf 3195139)) (node (node (lf 123705863938193) (lf 136353669906516) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866527) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 1613957) (lf 105562780467216) (lf 1613957) (lf 1613957)) (lf 1417379) (lf 12101532530700077023240) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 14362632278) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 12396644407632502292496) (lf 16577650871)) (node (node (lf 10478164982626875817996) (lf 109964048269376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 35738221977645) (lf 1117015867454570708) (lf 3277079)) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 12953559217) (lf 123710025097375) (lf 3539273))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 12147990661) (lf 17046986878) (lf 12147990661) (lf 12147990661)) (lf 1499191) (lf 15101206673) (lf 16980484285)) (node (node (lf 105014032031887) (lf 15033172035) (lf 105014032031887) (lf 105014032031887)) (lf 139100905971885) (lf 68725987057755) (lf 3178789)) (node (node (lf 56628003282983) (lf 16913358972) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715013) (lf 12986944728738600452128) (lf 3539287))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 14832771277) (lf 1712305)) (node (node (lf 47832447049751) (lf 139649252048936) (lf 47832447049751) (lf 47832447049751)) (lf 9076653869361651925158) (lf 990910679573217476) (lf 2089209)) (node (node (lf 2214830097) (lf 116561655005256) (lf 2214830097) (lf 2214830097)) (lf 69823350956063) (lf 123709890928845) (lf 3178801)) (node (lf 127005875364007) (lf 1630279) (lf 129757741613220) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 87420906365063) (lf 12214255651) (lf 87420906365063) (lf 87420906365063)) (lf 11879702673) (lf 14027448463) (lf 827477)) (node (node (lf 10404369013426366930962) (lf 116560447045686) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 9076798001593970114710) (lf 3293443)) (node (node (lf 1008911880453062800) (lf 125358687682646) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 140200551768223) (lf 53332689936415) (lf 3506497))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 119311039013061) (lf 13429720636300764741676)) (node (node (lf 7674638256168252833928) (lf 15302156388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 15101206735) (lf 16712130745)) (node (node (lf 10805813403) (lf 125357211287616) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 6376104027) (lf 3473689)) (node (node (lf 95119098552453) (lf 15772450916) (lf 95119098552453) (lf 95119098552453)) (lf 565315) (lf 140202699579599) (lf 3260747))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 1925327) (lf 16040911023)) (node (node (lf 98966516678788) (lf 11274838056) (lf 98966516678788) (lf 98966516678788)) (lf 1396149973036613654) (lf 14295916691) (lf 210015244632158)) (node (node (lf 8191210140627843104910) (lf 15435874371) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401697948) (lf 68725987057749) (lf 3326247)) (node (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 125907840344261) (lf 15101272273) (lf 3342685))) (node (node (node (lf 756683911430455428) (lf 13087522846) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226767) (lf 13758931085) (lf 2023635)) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (lf 9076653868811560468630) (lf 188022797295638) (lf 2072825)) (node (node (lf 53328528777233) (lf 126457259802696) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672799) (lf 139103322218653) (lf 3326257)) (node (lf 8486285992611741450374) (lf 47833655336967) (lf 57731273252903) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112241161) (lf 118211393167559) (lf 13208364209916567142438)) (node (node (lf 86321394720901) (lf 125354929586206) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 1695823) (lf 1859795)) (node (node (lf 118209782145159) (lf 125356405981236) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184567) (lf 122610110881943) (lf 16980385985)) (node (node (lf 53330676293649) (lf 139651399532616) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 9298167940976811344076) (lf 3522869))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (lf 828759099802173576) (lf 57729796874311) (lf 66527500738633)) (node (node (lf 783713206245908614) (lf 1597475) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686289) (lf 8781650092566125265038) (lf 16712130775)) (node (node (lf 120409073901723) (lf 12214689846) (lf 120409073901723) (lf 120409073901723)) (lf 12550824091) (lf 136904298930391) (lf 3482023)) (node (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 1581121) (lf 105784551419033653416149022) (lf 3227975))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 972891882211819656) (lf 139104127590605)) (node (node (lf 1466515) (lf 1335403) (lf 1466515) (lf 1466515)) (lf 12416622771) (lf 114912724066449) (lf 17114816731)) (node (node (lf 14832345229) (lf 138551351017536) (lf 14832345229) (lf 14832345229)) (lf 139100906021045) (lf 14832853147) (lf 3375389)) (node (node (lf 125906229502117) (lf 15772467302) (lf 125906229502117) (lf 125906229502117)) (lf 1859779) (lf 1843297) (lf 3391829))) (node (node (node (lf 4899020805) (lf 10469859356) (lf 4899020805) (lf 4899020805)) (lf 4228259887) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 5838659603) (lf 123156577386536) (lf 5838659603) (lf 5838659603)) (lf 135802102669463) (lf 1744981) (lf 17114718431)) (node (node (lf 35736342749213) (lf 1925315) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 68725718491165) (lf 3522857)) (node (lf 100617059377319) (lf 125908377247941) (lf 130307497681061) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 118210990497927) (lf 1108016365720846534)) (node (node (lf 112711552868493) (lf 136350046027806) (lf 112711552868493) (lf 112711552868493)) (lf 35737416572945) (lf 5436465167) (lf 1024121)) (node (node (lf 153933775552520) (lf 136351522422836) (lf 153933775552520) (lf 153933775552520)) (lf 136901614280873) (lf 135804653068487) (lf 1144052860462039232)) (node (node (lf 123705863954577) (lf 126458065109076) (lf 123705863954577) (lf 123705863954577)) (lf 140200686117039) (lf 53332690034775) (lf 3506487))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 14227767331) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953460881) (lf 53331750395921) (lf 17114783927)) (node (node (lf 51131384569883) (lf 139650191573046) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026805) (lf 136903762026697) (lf 3244301)) (node (node (lf 29140078370853) (lf 15033262176) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047604256) (lf 123710025162959) (lf 3424585))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (lf 7315234829) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 12147990675) (lf 16912449571) (lf 12147990675) (lf 12147990675)) (lf 12416622757) (lf 15101206729) (lf 2072701)) (node (node (lf 86441664369572614550798350) (lf 14228676692) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 9224371956933029675162) (lf 3359007)) (node (node (lf 8412526037914533249156) (lf 16643981419) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 42336097181701) (lf 1585320401457348688) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 139648446742556) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 6241755205) (lf 1941713)) (node (node (lf 3691175943) (lf 15771959336) (lf 3691175943) (lf 3691175943)) (lf 135802505322647) (lf 14832836821) (lf 2089213)) (node (node (lf 6509830175) (lf 16913031292) (lf 6509830175) (lf 6509830175)) (lf 69823350956087) (lf 139103053766869) (lf 3260715)) (node (lf 127005875314855) (lf 7822338331541218279556) (lf 129757741858980) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 101716168335525) (lf 127007486173319) (lf 1108016365720617126)) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 14027448519) (lf 1024101)) (node (node (lf 153933775552520) (lf 12214362166) (lf 153933775552520) (lf 153933775552520)) (lf 1116998273120764072) (lf 9076798002144061571222) (lf 3227907)) (node (node (lf 864779649745649808) (lf 138552693194836) (lf 864779649745649808) (lf 864779649745649808)) (lf 105015642808479) (lf 69825498701911) (lf 3375425))) (node (node (node (lf 13221798021) (lf 109960827043856) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 12101532530700077006856) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 15033172003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 123709085573321) (lf 2039929)) (node (node (lf 10478164998020239958042) (lf 116561118134336) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 35738221977629) (lf 1117015867454570696) (lf 3375385)) (node (node (lf 55528088969221) (lf 139653010145376) (lf 55528088969221) (lf 55528088969221)) (lf 12953526433) (lf 140202699612375) (lf 3162443))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 14295474309) (lf 98967321215016) (lf 14295474309) (lf 14295474309)) (lf 170428463505446) (lf 8265082710607389065360) (lf 1139548160517701820)) (node (node (lf 7010483411371519295630) (lf 15033983072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971869) (lf 53332555816989) (lf 3211559)) (node (node (lf 30239321546759) (lf 17046683755) (lf 30239321546759) (lf 30239321546759)) (lf 55531042021381) (lf 1585320401457250336) (lf 3178845))) (node (node (node (lf 110510650499205) (lf 98966650126366) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 15906513101) (lf 130857723101360)) (node (node (lf 47832446984199) (lf 100067638165556) (lf 47832446984199) (lf 47832446984199)) (lf 9076653869361651925142) (lf 1761367) (lf 17114800321)) (node (node (lf 4362346525) (lf 117661166649416) (lf 4362346525) (lf 4362346525)) (lf 69823216705591) (lf 139103322218709) (lf 3211569)) (node (lf 127005875298439) (lf 47834058006599) (lf 1892455) (lf 3178861)))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 96216999387271) (lf 12215148598) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 14966972615) (lf 827445)) (node (node (lf 10404369013426501148690) (lf 117659958689846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819341499) (lf 123709622509781) (lf 3326211)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 69825498701855) (lf 3522881))) (node (node (node (lf 4764803079) (lf 125353990062096) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 972891882211819716) (lf 16980484325)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 123709085573265) (lf 16711884985)) (node (node (lf 121506840682651) (lf 126456722931776) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311901) (lf 6241869851) (lf 3490073)) (node (node (lf 125905692598437) (lf 136354743648356) (lf 125905692598437) (lf 125905692598437)) (lf 581699) (lf 122609976598687) (lf 3293515))) (node (node (node (lf 2751537159) (lf 117658213859356) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 1794243) (lf 17114718415)) (node (node (lf 116558702723204) (lf 13087604776) (lf 116558702723204) (lf 116558702723204)) (lf 1396149973036613654) (lf 14698602707) (lf 210015244632126)) (node (node (lf 8191210140627843072142) (lf 15436636262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298023808194401632412) (lf 53332555767837) (lf 3375401)) (node (node (lf 56628540137479) (lf 139654889193596) (lf 56628540137479) (lf 56628540137479)) (lf 112713432342661) (lf 8302034753247350751392) (lf 3211615))) (node (node (node (lf 900799099506311300) (lf 109961766567966) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040583343) (lf 15906611405) (lf 2023603)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 188022327394326) (lf 16980582625)) (node (node (lf 53330676293661) (lf 13422649416) (lf 53330676293661) (lf 53330676293661)) (lf 69823216607263) (lf 139103053717709) (lf 3375413)) (node (lf 8486322024707295297670) (lf 56630687883271) (lf 61029808136231) (lf 3309935))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 127007486189767) (lf 1612349146650951718)) (node (node (lf 112709673787525) (lf 126454441230366) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622097) (lf 5436465223) (lf 1859763)) (node (node (lf 819742003734659206) (lf 126455917625396) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297257) (lf 135804250415303) (lf 2040033)) (node (node (lf 88521357631633) (lf 117661971955796) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372703) (lf 8265136760400524181660) (lf 3359031))) (node (node (node (lf 11074084997) (lf 85771570872336) (lf 11074084997) (lf 11074084997)) (lf 828759099802157192) (lf 44535120453641) (lf 66527500738601)) (node (node (lf 927837190414786694) (lf 1335363) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751733905) (lf 1712209) (lf 16712130743)) (node (node (lf 837756402579759250) (lf 15772074038) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845856923) (lf 136903762043081) (lf 3514795)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (lf 35738356260913) (lf 105785658223678075989245982) (lf 3293511))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 972891882211803272) (lf 139104127590573)) (node (node (lf 1728659) (lf 1925283) (lf 1728659) (lf 1728659)) (lf 103915996995749) (lf 15101206733) (lf 17114816699)) (node (node (lf 8117414157133615939724) (lf 139650862661696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 16846151899) (lf 3391773)) (node (node (lf 125906229436549) (lf 136354877866086) (lf 125906229436549) (lf 125906229436549)) (lf 1613893) (lf 53332690051153) (lf 3424597))) (node (node (node (lf 2751602697) (lf 15771861020) (lf 2751602697) (lf 2751602697)) (lf 3288719375) (lf 6241787981) (lf 1958125)) (node (node (lf 2080563207) (lf 125355600674856) (lf 2080563207) (lf 2080563207)) (lf 105015642841255) (lf 186923151433796) (lf 17114587327)) (node (node (lf 53328528793629) (lf 16643981379) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956091) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 96218610196615) (lf 117111747289221) (lf 125909316706469) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 127007083520135) (lf 1108016365720846502)) (node (node (lf 112710479093893) (lf 138549069316126) (lf 112710479093893) (lf 112710479093893)) (lf 11215841098488869093392) (lf 6375989319) (lf 991333)) (node (node (lf 153933775552520) (lf 138550545711156) (lf 153933775552520) (lf 153933775552520)) (lf 136902151184553) (lf 135804653068439) (lf 3162371)) (node (node (lf 123708011454623) (lf 14227955796) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309471) (lf 69825498701915) (lf 3522871))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 12101424440460528091144) (lf 909419)) (node (node (lf 114909770817679) (lf 14228414548) (lf 114909770817679) (lf 114909770817679)) (lf 7084346957107568115856) (lf 53331750363153) (lf 16577781975)) (node (node (lf 51131384602653) (lf 12885450816) (lf 51131384602653) (lf 51131384602653)) (lf 35738222026781) (lf 136904298930377) (lf 3293455)) (node (node (lf 24741763391493) (lf 15772418144) (lf 24741763391493) (lf 24741763391493)) (lf 1441187618913386528) (lf 140202833862871) (lf 3457353))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 1695949) (lf 69826438291503)) (node (node (lf 14295474323) (lf 16912769148) (lf 14295474323) (lf 14295474323)) (lf 12685058213) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 86441664369572614550765582) (lf 14362001475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472861) (lf 1810525) (lf 3490079)) (node (node (lf 1368103) (lf 16644923512) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 12986944728738600452128) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 10603487262) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 7315496973) (lf 1941681)) (node (node (lf 5838659591) (lf 136350717116456) (lf 5838659591) (lf 5838659591)) (lf 135801968320663) (lf 14564368581) (lf 17114833121)) (node (node (lf 53328528793617) (lf 17046683715) (lf 53328528793617) (lf 53328528793617)) (lf 35738356146207) (lf 121510733455517) (lf 3309867)) (node (lf 127004935774343) (lf 8412634141899923931268) (lf 125909249589412) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 127008023044231) (lf 9076870067985174806694)) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (lf 11879702697) (lf 14966989007) (lf 1024085)) (node (node (lf 18790744072) (lf 13087719478) (lf 18790744072) (lf 18790744072)) (lf 4228358203) (lf 9076770979996205891734) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 139652204838996) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 140200551833775) (lf 53332690001951) (lf 3408193))) (node (node (node (lf 1105927) (lf 116557896908816) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 119310502125765) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 15033720928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 14027448521) (lf 25233924200)) (node (node (lf 85837127663781805736280076) (lf 117660629778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 1117015867454554312) (lf 3408153)) (node (node (lf 88255274414894044026257412) (lf 126459138850916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7121298999747529801888) (lf 122610245099679) (lf 3195211))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 1695939) (lf 17114718439)) (node (node (lf 14295670941) (lf 100066832859176) (lf 14295670941) (lf 14295670941)) (lf 170428463505430) (lf 14430150867) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 15301640259) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 68725718605853) (lf 3227943)) (node (node (lf 56628540153895) (lf 17047576702) (lf 56628540153895) (lf 56628540153895)) (lf 97926681115943859833552900) (lf 1585320401323032608) (lf 3277149))) (node (node (node (lf 110512261111941) (lf 105563719991326) (lf 110512261111941) (lf 110512261111941)) (lf 11745419407) (lf 14832738501) (lf 2056439)) (node (node (lf 84023517546408279781031942) (lf 105565196386356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076626847213796245654) (lf 52232641372183) (lf 2089185)) (node (node (lf 6509830173) (lf 123158724870216) (lf 6509830173) (lf 6509830173)) (lf 69823216705567) (lf 123709890928797) (lf 3244337)) (node (lf 6715398561535624495238) (lf 56630151028807) (lf 61029942616135) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 828759099802173604) (lf 8486466157489704943750) (lf 66527500755017)) (node (node (lf 96217938927759) (lf 12885426211) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 16040714439) (lf 696373)) (node (node (lf 87421711769747) (lf 123157516910646) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 119311441764553) (lf 3350935)) (node (node (lf 303139) (lf 14362173526) (lf 303139) (lf 303139)) (lf 9371810785588751548574) (lf 69825364451415) (lf 3547567))) (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 1925307) (lf 7969930299079227113608) (lf 15906676941)) (node (node (lf 1812127763) (lf 15436374118) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 14027448465) (lf 136905708208312)) (node (node (lf 10537361549) (lf 12885778496) (lf 10537361549) (lf 10537361549)) (lf 95509714816837451367415836) (lf 14967087323) (lf 3522841)) (node (node (lf 99517145063557) (lf 138553766936676) (lf 99517145063557) (lf 99517145063557)) (lf 1614019) (lf 140202699579551) (lf 3342667))) (node (node (node (lf 4899020807) (lf 123155772080156) (lf 4899020807) (lf 4899020807)) (lf 8707709976289488437388) (lf 1925339) (lf 16040714415)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 14430134419) (lf 210015244501054)) (node (node (lf 8191210140077751713934) (lf 876611) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808193998979228) (lf 68725987057741) (lf 3424553)) (node (lf 88858040197222780681601030) (lf 125908377215173) (lf 15504023779) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 116558836432926) (lf 900812293645844612) (lf 900812293645844612)) (lf 16040452239) (lf 14832738445) (lf 2056419)) (node (node (lf 100615985488007) (lf 116560312827956) (lf 100615985488007) (lf 100615985488007)) (lf 101717107974313) (lf 1540282755446259734) (lf 16980582593)) (node (node (lf 4362346513) (lf 15772221512) (lf 4362346513) (lf 4362346513)) (lf 106115691405495) (lf 121510330736797) (lf 3391797)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 1612349146718330950) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5960b2836b0755 0x21a24efc3f909f1 0xcac19a86d50b02 0xbc433e82f893c3) (w 0x1ce440487e485e3 0xbd24f1c5d105f3 0xdec36f49e58562 0xe0c1c6824093cf)) (q (w 0x1cac3e584fe8707 0x165c1c6c1150e6a 0x24e23d809293d3 0x14424f5c59709fd) (w 0x1f2a4f6c6ab0b76 0x1eae3d589ef903e 0x1f3c39287f10c05 0x27ce40f878693e3))) (q (q (w 0x27de16b89f58e6a 0x16744f349f98222 0x205640b881493f7 0x27f602e80630009) (w 0x183a4ffc27f014d 0x442500c67d0d0e 0x27bc39a4a0381e2 0x1c8c41086de940b)) (q (w 0x33c00c4a078f9a 0x282e27980331413 0x1452506c0f305ad 0x1abc20e4a0f8d56) (w 0x2072508c5130a2a 0x281c27d4a13903e 0x285e07985a3142b 0x144e289867b0a31)))) (q (q (q (w 0x27aa28cc5ad080a 0x18f448249eb81d6 0x18f44c54a19921e 0x63c4474a1b932a) (w 0x9020c7c9b3128a 0x23fa1c0c3810716 0x287648688fd0a5a 0x250c499852d1269)) (q (w 0xf7c0e085f2943f 0x1d1e40b87469443 0x288e37a86eb1289 0x288c4ee86ff128d) (w 0x1ede40987b69447 0x2074512c81f0fc1 0x1e02514c5d5144f 0x1bc44a147819012))) (q (q (w 0x288e51189d913b6 0x28ae356839905e9 0x17aa3e2c8170f89 0x28be1ef8a2d8c7a) (w 0x13e4512ca250f95 0x28ce3f487e69463 0x28de2ea8a358f36 0x208a51cc40b0a2d)) (q (w 0xf642794a3b8e4e 0x28fe1588a2a947b 0x6e40e089bb0481 0x10342894a418346) (w 0x29161b686de9487 0x26a2523c81f0f29 0x27cc3ca4a498c32 0xa7614e82409497))))) (q (q (q (q (w 0x293635086a5134d 0xeb2527c6a70d7d 0x1f7c3de4a519496 0x294e117844d0ede) (w 0x6252ac1eb05ed 0x103400c4a5781a2 0x1c8c3e384e694b3 0x1c8e2ae81330e92)) (q (w 0x1dc6117871f0ee1 0xbc23e3c6ad05e9 0x118252dc38703d6 0x111252ec56f0afe) (w 0x90252fc44308e2 0x205c3bf4a61849e 0x232c4b4801894c7 0x2996206851692d3))) (q (q (w 0x299e0f686b10c29 0x902534c1e505e1 0x291c40e43918722 0x29661e08a58903b) (w 0x1e64403c809100d 0x29b640f87ec94d7 0x29be33d868905ed 0x8ba538c6c10a99)) (q (w 0x7bc112476f8ede 0x1cac3e584fa94e7 0x6253bc7e114eb 0xbda43dc87110f6) (w 0x8e415e4a798d66 0x694187830b03ee 0x29f652583aa94f7 0x25e253fc69512f1)))) (q (q (q (w 0xc447e85ef0d3a 0x30400c803301b2 0x2a0626b81a51422 0x295a505ca5d1415) (w 0x17ac53f4a5781b2 0x15f423e84771306 0x29764bf853f08c2 0x1a54541c6fb1305)) (q (w 0x11841f28a8592f2 0x64062868b0a8e 0x2a0452e84f30066 0x25fc20d897309ae) (w 0x15c0d286a30782 0x1bcc4d34a5d8c12 0x2a1e1d5836d1503 0x282c26d80d50031))) (q (q (w 0x2a2e37989969513 0x24d2546c36d05a9 0x29f416a4a8f8e12 0x20243cc4a7d86da) (w 0x15242e04a918ebe 0x5740aa849d0a93 0x2a561ef85ee9527 0x6254bc6c90d15)) (q (w 0x13cc28a80330182 0x2a6626b85430a8e 0xb7c18880c514f5 0x1bd411c86ca94f7) (w 0x1bd60d2831103ee 0xf0420d84d71415 0x13e254dc057034a 0xb543c687270fa2)))))) (q (q (q (q (q (w 0x1f32393c36d0b2a 0x2a7e4108a9d9012 0x5c4550c3730759 0x1eb640487ac9547) (w 0x2a9e2198aa58fca 0x20243c44aa98baa 0x1b7c16a87899042 0x2ab61a982409557)) (q (w 0x2ab23afc8090ebd 0xc8c3654aad868a 0x2abe15c868b05ea 0x89a558c59509f1) (w 0x15c42a64ab380e6 0xdb41d64ab58246 0xaec361868a956f 0xd1c1ab82408577))) (q (q (w 0x2ae651386de868f 0x2aee1b9859d0baa 0x5740ab83210739 0x1c7638f871c957b) (w 0x7042f6866f044d 0x33400c471f861a 0x2b0615b868a957f 0x2b0e4118a330b99)) (q (w 0x1e34562c7e90fa1 0x2afe0698abe958f 0x2aaa564c2b70481 0x1b043454acb86da) (w 0x2b3e51a83aa959b 0x28c42e84ad18ba2 0x2b4e31f85ea9463 0x29f256aca250ba1)))) (q (q (q (w 0xb6256bc183066e 0x3c427f8ad9958e 0x3ac4f44adb8b2a 0x1ec63f487b093d3) (w 0x45c39fc7290e7d 0x2b7e34c88fe95bb 0x12570c4a70bad 0x45a571c7170e2a)) (q (w 0x18a421849e393c6 0x2b9e090815895cb 0x2a5a574c0670229 0x9042308aeb89ba) (w 0x2bb631886410c7e 0x1ffa577c06b15c9 0x37c0884af18ee2 0x2bd6253867495e7))) (q (q (w 0x6940f98ac905e9 0x2bdc1738aec95ef 0x18c432081a503e6 0x114c22a8aae85cf) (w 0x17b401a801907da 0xb42173c2e70bd6 0xc8c3454aaf8562 0x6941208af7056e)) (q (w 0x1ca43b24aed83e6 0x1e3e394878e8ecb 0x7a41204af785aa 0x2bee38488f695f3) (w 0x25e2394c7290f09 0x2aba1eac3d507a2 0x11e41f64785838a 0x1c7c2f685ef0052))))) (q (q (q (q (w 0x2a942eb4afd8382 0x6ac1e385ee95ff 0x2c0e37989109603 0x10c23b5c76b045d) (w 0x1ee42264b0580d6 0x2c261a08240960f 0x2c2e1a883430481 0x211a586c6f313ad)) (q (w 0x1a6c4df4847895e 0x2c4637d89dc961f 0x48c2a64b138de6 0x2c5e36285b9162b) (w 0x17b258cc05b022d 0x205c39b4b1b8c7a 0x1a6c49d48178efe 0x3a41bd89f8963b))) (q (q (w 0xdb45288a8c963f 0x1ebe40087ae94a3 0x22412f4b218e76 0x2c9659081169647) (w 0x1cac593c7871519 0x2c7e0b68b1e9653 0xeb2595c301155d 0x1a44164b2d8f32)) (q (w 0xbe42eb4b2f80d6 0x2792599c1171663 0x191c2f64b358602 0x2ce607482da966f) (w 0x2cee0c1817710a9 0x1cda59ec9f50229 0x73c5934b3f8f8a 0x1c3c0024b279256)))) (q (q (q (w 0x1ac08b470f8e22 0x243c57e88f10e23 0x13941e789bf0d3e 0x2afc4354afd9306) (w 0x6941e084e70aba 0x1a7c4874b4180ae 0xf0457e8b411687 0x1cac39a87c30306)) (q (w 0x2c4c2058609164e 0x2c9e1808b4295fb 0xb9e0d286a305cd 0xf3c577cb2515dd) (w 0x142428182e7137e 0x23c40358b270d7e 0xf040c18afd03da 0x182402b86a307e6))) (q (q (w 0x2c4c36b841109ca 0x251257ec40b1306 0x2bf657e8b278e12 0xeda5a0c37b1671) (w 0x1bec57e4b45870e 0x2b6427e4afd8d2e 0xfcc49580f1168f 0x7145874b49839e)) (q (w 0x6406380c115da 0xc043048b2b0062 0x69402b89d30d46 0x3243454aed8782) (w 0x90418e831f166a 0x17bc0e381c50032 0x10dc576869b137e 0xc0415886bf0a62))))))) (q (q (q (q (q (q (w 0x171435183c103e6 0x13943048057034a 0x26945a489d315fa 0x20043b040c995fa) (w 0x82457ec73b15db 0x28ec36d4b0f822e 0x17bc4df47d18fa2 0x2d0a5a4c1ab0366)) (q (w 0x15742e840c98192 0x2d2e0bb85d09687 0x23d457d87271605 0x2d362dc86e88e4f) (w 0x145a7c0ed0229 0x1c5e38b871513fa 0x27a2064c6970191 0x202439c49e982da))) (q (q (w 0x4444fec7990e73 0x2d4e1b582da96a3 0x2d562ca8ad51561 0x2bc2064c6fb0191) (w 0x1b7c137865306ce 0x19408b4af18db6 0xebc52387ca96af 0x2d663e58ab0948f)) (q (w 0x1afa3a9c8110ea5 0x207c5ac4b5b8a5a 0x2d763f085d096b3 0x17ba5afc6f311e5) (w 0x1f2c27e4b6187d6 0x2d96035811496c7 0x69452bc3c114ad 0x2d544cb4b6780ae)))) (q (q (q (w 0x2da62b181830de6 0xb9c5b5c6951315 0xc0435f85090a06 0x182402b86a30782) (w 0xb9e4ca84110816 0x265c1738a7d1235 0xfcc5b489870de6 0x265419e8183039e)) (q (w 0xb9e37d80c916ce 0xb9c42d81a5157d 0x2d9c06483c100ae 0x5dc2b18b5c85cf) (w 0x2d9c1738a8e8a07 0xe6437442e78192 0x26541738ade951f 0x83255fc6fb0192))) (q (q (w 0xb6256fc1b30c52 0x2c9a3c3c72b0f0e 0x2a6437a4b678d32 0xc3e1878a7b0d16) (w 0x21aa37ac6991255 0x29f44e983351416 0x2d9c0c186f515ae 0x15c0e781a50782)) (q (w 0x1bec20884d70a42 0x2b6c4954a0b957e 0x14b45444a7b934a 0x15c0d283c10836) (w 0x282c34c8a7a9513 0x282e37d81cf07e6 0x2a6a53dc089016d 0x2a26544840b0a42))))) (q (q (q (q (w 0x282c54dc6991625 0x289651285d49417 0x2c8408a4ad789fe 0x2c8615280b695b7) (w 0x2d9a5b4c38702b9 0x1cd408b4b6d8df6 0x2ac43e5872b16df 0x260c589806b07e6)) (q (w 0x23c45b68183080e 0x1bec4d28a0b03da 0x1f2e5ac87348e57 0xf7c5b8c69d137d) (w 0x19c42284d1088e 0x2c4c3e5811700b6 0x1cac20d852d0306 0x15c1f983c1134a))) (q (q (w 0x7b44788b6d157e 0x26fa395c6fb1416 0xb0456f8b4907ca 0x1c84392877f0ec2) (w 0x2a6439b873b08c2 0xb7c19a868b022e 0x2a2435f806b10d6 0x104429084d71306)) (q (w 0x274c478872b0816 0x73c0d286a30782 0x2afc37d860900ae 0x2db40c18a0b03da) (w 0x572392c6990e43 0x23ca09ec15f027a 0x2d52395c8e30b2a 0x6c50447618aa6)))) (q (q (q (w 0x1ee44018715000a 0x158c2af8851089a 0x394077876116aa 0x1bcc4888595071a) (w 0x242447e88d500d6 0x2404487889711f2 0xfcc0d281830e4a 0xb9c37d80570782)) (q (w 0x101c2088485157e 0x6c5b68afa8037 0xe4c374401b85ce 0x282c39389008e2b) (w 0xfcc0e7801b03da 0x1faa00dc41105ce 0x162c4f1472795ba 0xb8c46a8a1100d6))) (q (q (w 0x106c29084d7060e 0x2c0a171c0570782 0x5dc0e7833d14fa 0xc3c47b4761921e) (w 0x158c17188f50ec2 0x242c544885102ee 0x1afc52e8725121e 0x69420d84d70a42)) (q (w 0xb9c37d86090782 0x15c55f801b0192 0x165458140c98d46 0x158c3f085d105c7) (w 0x2d8c428881f02ee 0x243c48580f11512 0xfcc50588f51202 0x102c00d82e70df6)))))) (q (q (q (q (q (w 0x1b3a187cabf0192 0x20bc26886750c72 0x20641d78283051a 0x17443f387e90f36) (w 0x21442b1833d05c6 0x235447b8a890306 0xb9c30589011216 0xc14183840b0036)) (q (w 0x32429686bf061e 0x6e34c8abf0d46 0xb9c00d8721121d 0x1bec487401b8df6) (w 0xb8e37d89948193 0x285a173c81f0eb9 0x30c0ab430586f6 0x182626b8514861f))) (q (q (w 0xc9619383250d15 0x208440487cd1561 0x1c8634b891a864f 0x1c9622687b70fb9) (w 0x1b1c38a45a78b4e 0x1d8614683ae8e2b 0xb7616e8ac709f9 0xd7a3bfc3491611)) (q (w 0x17b21adc35b046a 0x17721afc5ef08f2 0x1c1c4da47b7892a 0xeba3e5c01b0f73) (w 0x1f2a3e6c33d02ea 0xdcc36f47cb8de6 0x148435f47dd8b46 0x3a459e8b388fcf)))) (q (q (q (w 0x83a504c36d1033 0x27c05c4a0b80d6 0x285e40488209423 0x28ee39e8a3b0dbd) (w 0x297611882350741 0x2a2635185df0c25 0x144254cc31d06b9 0xc45954abf8b5a)) (q (w 0x6dc3a98766958f 0x16a428841b7845e 0x137c28b475389ba 0x25a256fc6b301fa) (w 0x19c41a4afb81fa 0x274c3bf483580d6 0x72c1684b09869a 0xbda59cc2350566))) (q (q (w 0x25a25a4c05500ae 0x2d8e55780c10062 0x2db6326864f14a5 0x183a5b9c7ab0861) (w 0x285c3f74b758bbe 0x1fc640087f0942f 0x185a173c2e70fd9 0x1afa30bc64b07e6)) (q (w 0x27c14047ed8d46 0x2dde09083289003 0xbca54fca9f09f5 0x18225bcc6ad0712) (w 0x18844bd46098a3a 0x1a444ca4b7b8c56 0x29825bfc68d16fb 0x12c3094a6184e6))))) (q (q (q (q (w 0x2e0e34382d09703 0x12240c4810129 0x1aa4307471d8e3a 0x2e1e2d48512970b) (w 0x2e262ef86af0c25 0xbda5c5c04905ed 0x27c0ae4b8d83ea 0x2e4604d80b8971f)) (q (w 0xe425c9c31d0741 0x8e41ae4391872e 0x2e5e13c82f2972b 0xac44f2827505ed) (w 0x19dc36182411733 0x2e7635889e49737 0x2e4e4f28b991725 0x17c2507c5af141d))) (q (q (w 0x1e7c3ce4b9f8c7a 0x2e861c889e48f3b 0x2a7e2d18a9f0fb9 0x27925d0c6ad1741) (w 0x12921c4c3890d5a 0x13c0584ba38142 0x31c3454ba58092 0x3c00380dc974f)) (q (w 0x2eae02982f29753 0x18323f7c8090fdd 0xe1c17848098bbe 0x1d463cf8750870f) (w 0x2eb64e4833d10c5 0x2ebe4c1833d10b1 0x1b7a5d8c67f0be1 0x95c0e54bb38b46)))) (q (q (q (w 0x128c4ff4bb5805a 0x24e01780928947 0x7e24ffc1a31769 0x69c15e41f9834a) (w 0x1b2e31b86ca857b 0x107a332c6330cc9 0xf0420c441f8782 0x10761e0841c8833)) (q (w 0x106a2f0c3c50bc1 0xf0c271441b8782 0xfc61df83f089c7 0xfba1f6c3bf07d9) (w 0x148c28c43ef877e 0x7de0d281f68a33 0x7ea0fec1a503f9 0x68c0e541fb834a))) (q (q (w 0x7260d181c88397 0x2cd20e6c1a30399 0x1a943f34b358d4e 0xe2617e83888fcf) (w 0x18ea530c1a314c1 0x6840ef463b8c5a 0x78e0d081e283bf 0xf5a0f0c1a103c1)) (q (w 0xef41ff43d78776 0x100e1de840287ff 0x1952200c3bd0801 0x18bc32946558c5e) (w 0x296e07f8a5a8ca7 0x293a539c07114e5 0x8f459c4bb5860e 0x28260b58a089673)))))))) (q (q (q (q (q (q (q (w 0x125b6c62f16d9 0x1c4c002471b8e36 0x1638c80048e27 0x8ba38cc767045d) (w 0x1db411747678ed2 0x1da63da844c845f 0x11323b6c7bb0899 0x1efc22647b58f7a)) (q (w 0x1d3640f874c889b 0x1d3a39ec7e90e79 0x1e7c3a5474f8fd2 0x1cc63cf87308e97) (w 0x1da238cc8110e31 0x204c38947699022 0x1d9e40987668e27 0x1e8a3abc8030ead))) (q (q (w 0x200c3d2479f9006 0x163fd80048f47 0x1db2117c7fb045d 0x1f7c397476d8ff6) (w 0x1e963ef87a68e5f 0x1c6a3d3c7df0fb1 0x1f7c3da471b8fbe 0x1d0e3c987428f6b)) (q (w 0x1dea3adc7930eb5 0x259400c477b8f26 0x115e22b80188f27 0x621e1c3c30031) (w 0x229400c43bf877e 0x1ef64b180188f77 0x621dcc3b90031 0xf1400c43c18782)))) (q (q (q (w 0x11462288018878b 0x6222ec45d0031 0x256400c47bf91ba 0x1f7e4a680188fb3) (w 0x623f4c9310031 0x25c400c47fb92da 0x20464a880189007 0x62409c9170031)) (q (w 0x255400c481f92ba 0x237647d8018914b 0x118200cc8570031 0x22a42304017802e) (w 0x36006846090af 0x215a009c01308c1 0x231c3c94461918e 0x17860d485e08f27))) (q (q (w 0x1ef23ddc19d0f75 0x229c1dc47bd918a 0xf160d483c48773 0x1efa42bc30314b5) (w 0x22ec3ec47bf912a 0x1f7e45787de8fb3 0x1fea3f4c8a10fd1 0x234c40147fb919e)) (q (w 0x204645988109007 0x207a409c89d1025 0x22dc452481f917e 0x229e44c88dc914b) (w 0x2aea00cc84d0031 0xcdc435484d82e2 0x189c4bc48a9866a 0x5c4b448dd8c56))))) (q (q (q (q (w 0x23ee4e7800d0026 0x184a48bc36b1419 0x25360f689318d62 0x20944a8c78f05ad) (w 0x1f1e1c887c692ab 0x11124acca6b0755 0x1a3c4c5495d899a 0xfe448349638d22)) (q (w 0xcf4428496591fa 0x1a3c4df496d866e 0x2462506c68d12e3 0x241252dc87d06d6) (w 0x241255dc68f0d26 0xbda5dbc8fd0c4a 0x2ee63598105174a 0xacc5ddc03105a1))) (q (q (w 0x2cfc2734b399672 0x15745dec117167f 0x2bfe57f8434977f 0x1b7a5e0c0e315c5) (w 0x3343ef4bc38b1e 0x2f1e0eb8600978b 0x82a5e4c5910ba1 0x2ad25e5c1a1033e)) (q (w 0x2ad636085b709ba 0x1607b80050e65 0x1c7207bc0e30221 0x45c399c06300ba) (w 0x289c2e84bcd81ee 0x15442c78bc3179f 0x2f4e07182d697a3 0x83c0da81d50e3a)))) (q (q (q (w 0x1cce5e987330422 0x15445eac58f0ba1 0x2f262a88bc897af 0x2aba5ecc0e10221) (w 0x16d447d4bdb85fa 0xcfc117879097bb 0xcfe39c8116845f 0x2523c8c55517a9)) (q (w 0x3643f44bd588f6 0x2f860eb860297bf 0x2f8e1bd859d0dc1 0xee606880d90771) (w 0x27b25f2c7330899 0x15f451e49ed880a 0x16f42db88fa97cf 0x4c00b87e897d3))) (q (q (w 0x21405d4beb801a 0x2fbe2ac8a5297db 0xf3e03583cf0869 0x275c00680131005) (w 0x21403a80ba97e3 0x2e460378b9097e7 0x2fd604d80890161 0x1b7a5fbc2fd05e9)) (q (w 0x39c08a437786ee 0x3b45e04bf980ba 0x2fee07482d69783 0x25a4521c1011485) (w 0x147c27983e101a2 0x16744464bfd89ae 0x3006509873497ff 0x300e41287510295)))))) (q (q (q (q (q (w 0x2992602ca130dbd 0x1aac3744a658202 0x2fcc5c88968980f 0x2ffe5ff89da9813) (w 0x302e07d810112d1 0x1b7257dc10515f5 0x1b82606c26504d2 0x1dca607c26504d2)) (q (w 0x1da43e04c118e32 0x1442258c4b10f83 0x1452609c6af0816 0x200260ac4d70a3e) (w 0x80416c4801872a 0x305e39f878f022a 0x69431982791559 0x41407e87fa9833))) (q (q (w 0x1dee3bd844c9837 0x307643b85bf128d 0x307e13482630c01 0x17fa610c063022d) (w 0x203a249c48f0926 0x2b8c3bb4c238e7e 0x309608d814c8eef 0x2c1a613c06b0419)) (q (w 0xd345574c298952 0x1c0c4894c2b85fa 0x25ac381892e985b 0x30c631786da985f) (w 0x251a619c3670dbd 0x30de3768c358e06 0x30dc4a286f913b9 0x308e61186b69873)))) (q (q (q (w 0x183261dc4d10ce9 0x30fe32b8c3d8816 0x10ca620c32b0755 0x122c36d4c4380d6) (w 0xeaa622c5990baa 0xac45fb4c4786ce 0x123624685d497ef 0xeaa624c035077d)) (q (w 0x3092625c33106ca 0x12bc21a4c2584ce 0x313e06b8860989b 0x1a3c2ad85631316) (w 0x314e06887d898a3 0x147c28b80d9081a 0x1c444bc4c5589ae 0x1acc06f8c5518af))) (q (q (w 0x203c39f81111242 0x1c0c49d4c598d6e 0x1c6c197876e98b7 0x45c1b680630756) (w 0x26e462a86ab1382 0x38c06f89571172 0x218462b811101da 0x203c3ce873f01ae)) (q (w 0x316c14282890d6e 0x1745a74c5998b2 0x26fc62c8962969f 0x31640c18c5a98b3) (w 0x31463478c51137e 0x41407e80d90fb1 0x316460a8c5698b3 0x30564c5873f0d66))))) (q (q (q (q (w 0x22e40718c210e35 0x1dbc60b8b4f12ae 0x305e39f88b91372 0xd8c1d5832f189d) (w 0x262c60a8921182e 0x1e7414482850306 0x162c34886b7101e 0x1adc4068a330ba2)) (q (w 0x4c3ec4c158306 0x283260bc00d002e 0x314460a893b0e06 0x147c51c4c158d1e) (w 0x35c48d4c4f89ae 0x1acc5fb4c5190a6 0x2f7e5ef893498af 0x1ada62cc0d90ff5))) (q (q (w 0x203262ecaed1016 0x233c5844c5f8f62 0x68c6244b09869a 0xebc53586b69893) (w 0x318608182fa94d7 0x318e06f858b0a25 0x1b7a5f5c94117d5 0x12fc05b4c658b32)) (q (w 0x10442524c678142 0x16f405084bf0cb2 0x44406f8c5498d3 0x31b63768a0c98d7) (w 0x6da637c0170781 0x18c0e7820b0496 0xac40818add05f6 0xdc449088850d66)))) (q (q (q (w 0x31b44e0836d06e6 0x1d941d68361062e 0x29ac35b880f0f3a 0x305415f893b0306) (w 0x6de34788b91372 0x92e3da87f70c75 0x26fa3fbc7ff0ca5 0x1f6260ac68d0e06)) (q (w 0x2e462688bf31722 0x6da636c00d0fb1 0x11120dbc68f182a 0x162c02385d5094e) (w 0x144406083bf0fca 0x3154279873901b2 0x22ec26b8c6b0a3e 0x31563618b76982b))) (q (q (w 0x102c3578c1512c5 0x189c46e8621136e 0xbe408a4c15836e 0x162c06f85d118d7) (w 0x147c638c5110a2e 0x134441e4c7389ae 0x31cc02d8067088a 0x30542a789630a3e)) (q (w 0x18844db840b0d5e 0x30560db88dd0c4e 0x20f406682ad1721 0x604430893b110a) (w 0x5840bb818302da 0x6dc46e8627182a 0x2e461988c46836f 0x305614282890edd))))))) (q (q (q (q (q (q (w 0x311e32d81f30c1d 0x5c00680131021 0x1a3c4cd4c739342 0x10d20dbc1b718eb) (w 0x1e52552c5d5154a 0x61c6044c77980a 0xeb4548820e9813 0x31ee0358b3298f3)) (q (w 0x1ba263ecbcf1489 0xcf44344c7f8cfe 0x320e34a89bc9903 0x4045ff4c85836e) (w 0x103428885130d56 0x3642c580d112d2 0x41428b4bff89ae 0x25a2643c6b3081a))) (q (q (w 0x135c06c8c8701a2 0x322e3ce83aa9913 0x146a646c69b1325 0xfcc4c98c8f89ae) (w 0x2b743d98433079e 0x1ac4de86290b8e 0x175a648c58b1302 0xcfc3cc4aa7954e)) (q (w 0xcbc649c3ab067f 0xd9c06b8869192b 0xfcc55384ab14a6 0x273446484d70a36) (w 0x1ac4de862912ce 0x1dba64bc289050a 0xebc1b383710672 0x21a464cc33f075a)))) (q (q (q (w 0x31ec25587b501ae 0x40c6488c8d192e 0x16642c7859d111a 0x23242c586ed13b6) (w 0x27644a18967139a 0x260403589bd190a 0x6dc4d189290d66 0x324637689d898f7)) (q (w 0xcbc64bcc770755 0x1f541b385671937 0x21a264ec76914a6 0x32862aa8c9f81ae) (w 0x327623384a9193a 0x3274651c7270ba9 0x259c4e688c909ca 0x32444ed82850512))) (q (q (w 0x32344a1898100d6 0x32642b34c9d937a 0x1ac3b487b50faa 0x23242728ca10fab) (w 0x12a46468967139a 0x2b743f585d508ce 0x260403589bd193a 0x32664a18c9113b6)) (q (w 0x278a64ecc3314a5 0x1ac6428c7b1932 0xeaa63dc1b71302 0x294a64cc7390f32) (w 0xf3a650c561192a 0x21a406b8993164a 0x232414282891942 0x18a44a18967139a))))) (q (q (q (q (w 0x1f52650c06b137a 0x1ecc1e7843508da 0x23242e38ca115ba 0x26f43148967139a) (w 0x16644a1836d00d6 0x2f4c38b43cf8b1e 0xf2c3c7873f160e 0x175c57f87eb07a6)) (q (w 0x323238bc06b0c52 0x325443487d581ae 0x2324142828914a6 0x259c4e6806b137a) (w 0x27cc3af873295ff 0x2bfc1d687950f32 0xf3c38b84ab089a 0x273446485990b1e))) (q (q (w 0xdb44de862912ce 0x1cfc5e643cf9286 0xa1464e844d104a 0x327c4c947178512) (w 0x232438b85510aaa 0x32444ed8967139a 0x27cc3af8be48e2f 0x20943ca87991786)) (q (w 0x12a438b8add075a 0x27344648ca308ce 0x1ac4de862912ce 0x276c1e7894306da) (w 0x284c52247179922 0xf3c38b8c7c8e67 0x260463d8c9113b6 0xf3e0db8c851286)))) (q (q (q (w 0x1b8238bc51f1911 0x20743704aff9426 0x15c447d481d875a 0x1b0c36a4be58b06) (w 0x24a438b8c8c98f7 0xf3c0db89a3137a 0x323428f8bfe8e2f 0x2ff65f48bfc97ff)) (q (w 0x1e640a5812d0755 0x44439a87390e9a 0x153c5fe888d01d2 0x35c5f3886918fa) (w 0x32341b684d70a3e 0x26f41e7871717fe 0x321464889db13b2 0xf3e0db89431346))) (q (q (w 0x1c5e6058be90a25 0x83a5fec9f305ad 0x1ebc21a4bff85ce 0x1be44ed4c7d8e76) (w 0x32361e984309913 0x452173c2e70419 0x75c1064c9593ee 0x32863fe8652993f)) (q (w 0x32561bd80e91929 0x6dc642870313b1 0x1a544ec43cf879e 0x2cf659e82da990b) (w 0x6d4173c2e70c05 0x38c076871d07fe 0x1b645e34ca583ae 0x1cd44f98a6d05b6)))))) (q (q (q (q (q (w 0x3292653c1d7022a 0x3296583844d0f46 0x18745e384910c05 0x135c6094bc783ae) (w 0x192c36d4c138a3e 0x180c3d483fe9953 0x1cfc5368bcd178e 0x1ea60eb87eb0fc2)) (q (w 0x3a408a89f51681 0x1ea439f8b4e978f 0x102c2224cab8fd6 0x12dc26188fa995b) (w 0x2d043c489fa995f 0x21a43ea89bc93f7 0x6de0db83cf02ee 0x2d021e7c69b12e5))) (q (q (w 0x1e743c783ad0402 0x1f565e786de8403 0x2f345a0c9f517a5 0x2f36583844d15c6) (w 0x2a160358a85036d 0x2f3e2aa85610961 0xf3c658c3010fcd 0x26521e7c9791232)) (q (w 0x1e646204cb38d2a 0x4543ef8739158e 0x310606f810501fa 0x2e645c98b390741) (w 0xdcc6208b39966a 0x72a5c9c87f132e 0x31061808aaf158e 0x1bec65ac697137d)))) (q (q (q (w 0x32e619f83ac996f 0xeac0d5832b1655 0x1ce45768799041a 0x262c31481170e76) (w 0xbdc0e78b3506c2 0x83265dc2b10602 0x1540834afd95fa 0x148406885150a22)) (q (w 0x2b8a65ec6a509ae 0x2fe65fc8bd91842 0xf0265fc69b1235 0x1454288810101b2) (w 0x1a9426b852101a2 0xc043528b929983 0x2e4e65886f3126a 0x24d45c981031975))) (q (q (w 0x2e4e0ff8cb10d4a 0xf3c5c98cb70d36 0x2e4e00683ee879f 0x32c649086951255) (w 0x6dc1e78cbb8df6 0x234c66043cf950a 0x33161b682d69987 0x27cc1698cbd1986)) (q (w 0x145406f81150e6a 0x1bcc26b86a50a42 0x331e2ce86de9987 0x1ed2664c78f0fe5) (w 0xb6a665c5990b1e 0x163c5834ccd93ea 0x2f045558ccf8b32 0xdb459e83d30796))))) (q (q (q (q (w 0x2b8c5a081148797 0x1a5417143d39782 0x6dc6618b419316 0x24d46608cbc9987) (w 0x2a140db8cc31142 0x2f3265ec3cf05a6 0x12340a74cc188c6 0x1cd439c874d0fca)) (q (w 0x2fc2246c0e9022a 0x27025f8c9d7002e 0x1bec4df4cc38de6 0x4c6364cd18ab6) (w 0x2bfc3f04c6d9376 0x2aa42ea849119a7 0xf4c5e68ccf0952 0xf4e5e883d50792))) (q (q (w 0x26e41e98cd11779 0x6dc4bc89571172 0x1a6c65b43d386da 0x278a1eaccbd036e) (w 0x135c29084f30a9e 0x33461e38973197b 0x33564cb85bf10fd 0x162c1b6836b197a)) (q (w 0x263c1e58cd499af 0x3a465e83bb115a 0x162c6688cd7167a 0x16fc4c243cb878e) (w 0xfcc5724a5b94b6 0x40439d85170f5e 0x3642288ae5822e 0x22442db85bd1726)))) (q (q (q (w 0x296c37988d313ae 0x135c2908cbd01a2 0x1a941b6836b19aa 0x2bba52dc58b05a6) (w 0x1bcc28b898507e6 0x1a9466a84d70a42 0x2e4e5948b6e95df 0x2cf406f80e915de)) (q (w 0xf2e0db83cb14b6 0xdac4e085bf1109 0x2e4c4e04cd186da 0x2cf407488850b7e) (w 0x296a1e5c3cb19a2 0x33442c58cbd078e 0x296e1b6836b19aa 0x200a66ac6f31309))) (q (q (w 0x2bbc448810101b2 0x162c65e83c701a2 0x2643978c1495df 0x1e640a783ad1896) (w 0x45439a87390e9a 0x27545898aef01d2 0x2a9425784a90de6 0x32f41e38a5b0c52)) (q (w 0x2a2c6618cd50b16 0x1cbe41286e08133 0x162c04c8a3b022d 0x296c0ea81d10342) (w 0x251a04cc1b70796 0x2b945ef43cb8de6 0x32f41e38c9510ee 0x24cc49d858b0d4a))))))))) (q (q (q (q (q (q (q (q (w 0x24d426b852101a2 0x2a140db80990796 0x206204cc3d5079e 0x28d42e843cb86d6) (w 0xa2418c8bee9033 0xeb41d585d11792 0x1d343cc87e50296 0x2cf439a873903a2)) (q (w 0x2214074848d022a 0x255c66889c10b7e 0x162c34d89b91172 0x156425585ce83a3) (w 0x12342548bcc891b 0x1ce45198c210baa 0x80c1d687990f36 0x26e44ab897907a6))) (q (q (w 0x2e4c0d081d50d36 0x162c0e8836d17a2 0x16dc2de8bea83a3 0x2640e88b1c83ab) (w 0x26654283cf07aa 0x18740eb8bff0c05 0xf3e2ad85d083a3 0x1ea42ac84ad0bad)) (q (w 0x163c65380ed194a 0xf4e65585d10b32 0x9021eac5630ba1 0xb42151c2a30532) (w 0x262a246c1a70346 0x1a6c65a44ad9966 0x6dc38480988b9f 0x37c1f9851a8133)))) (q (q (q (w 0x146c34286128e9b 0x35c34d89348f53 0x28ee0c18b3b1276 0x296e06b80d90031) (w 0x2640db87091475 0x10142068c6e8133 0x1bec34a888e9477 0xa6c05b4a85910a)) (q (w 0x2bbe34a89c095cb 0x2e4e3798b1d9626 0x21125e6c4e518a1 0x262a5efc83d0d2a) (w 0x2ff43ca4bef996e 0x3a4100810c97ff 0x2094522410d86f6 0xdec5fe8735021a))) (q (q (w 0x2512086c59d01d2 0x32c4086893b0d2a 0x2a1418086fb1726 0xf74223410d836e) (w 0x1bcc0db4201898a 0x10142de8510950b 0x34453288129727 0x1112625c4d701b2)) (q (w 0xfc42214c6f80de 0x1fac2eb4ca594be 0x24846258cbe994f 0xc0404c85270d4a) (w 0x296a658c10d036e 0x1bec3fd4a5b81a2 0x2ff43ca83ab067a 0x3ec3f4880306da))))) (q (q (q (q (w 0x32ce352851701be 0x32de3ec86950ff5 0x299465ec0d901a2 0x32fe352852709ae) (w 0xf040d38acd08c1 0x2f9c0688cc3878a 0x299452d8cb3197e 0x1a9426b80d91726)) (q (w 0xdb45fe4cbf8a4e 0x134403a844497fb 0x183413c81f699a3 0x33445ef4cd58c26) (w 0x1a544e94cd7996e 0x2cb639c8b2c99b3 0x134403a8033088d 0x34c42a4bdf97be))) (q (q (w 0x3466c8c6c99b7 0x2f7e5ef8cb699bb 0x334430869510d5 0x1d41004bdf97be) (w 0x149c37d8bde8403 0x4c0378a5e97bf 0x111266fc991106e 0x338e0378ce189a2)) (q (w 0x338c41ec69b1079 0x144c26e85bd19be 0x1a94206810114ca 0x137c6594cdf8a4e) (w 0x337c2938cd70012 0x210400b4cb38df6 0xf1c22384d10986 0x1f1408b84e700b6)))) (q (q (q (w 0x17443f587e30e7e 0x3ec28a858b0b6e 0x137466e484189be 0x37c2c5851519af) (w 0x1cfc3f181110ba2 0xf1c27387c90f8a 0x134403a8201088e 0x15744208cb7107a)) (q (w 0x1bec6598405095a 0x2f7c66f85270d4a 0x2a146588cbf19be 0x4360db8099021a) (w 0x8060db83011975 0x117c2a385e10d15 0x19a42e18615058a 0x11c0298445096e))) (q (q (w 0x32f420685110a2e 0x149c35285c50df6 0x1782162c6f309ae 0x1ec65245e18c6a) (w 0x1114014843c9083 0x13742e184b7150b 0x2408385170a26 0x32544e54bdf9082)) (q (w 0x19c14681d1110e 0x24f40eb89fa992b 0x102c64a8877128e 0xfc421e4c9587e6) (w 0x170c22784b71967 0x11c28b851309ba 0x32545ef8007194a 0x7fc2e286f317de)))))) (q (q (q (q (q (w 0xb1405485270d4a 0x6dc18080990402 0x1bcc65f4201821a 0xb1629386a51896) (w 0xdb45fe87950759 0x265c2ad8c7097bf 0x145c06f8bdf13ba 0x75c30e8c7897df)) (q (w 0x312e4cb898d06da 0x19c1468cd717dd 0x13742884bef8012 0x130c5f781d517d6) (w 0x7fc4208a85096e 0x312c4c541d58152 0x187465585d09083 0x23444ee89cb0ab6))) (q (q (w 0x31dc1d64bef92de 0x2702638c36d1897 0xa344208c7117de 0x18741e94bef80ce) (w 0x251c49a893d0ab6 0x227c497893f128a 0x184c5f783d39276 0x144c34280490b16)) (q (w 0x1c0808a65194a 0x756033842103aa 0x7464e081d11395 0x22e44ab8cc118d9) (w 0x137c26e869b1372 0x2d3c61080df0a2a 0xeb43cc8739022a 0x7441b685990b1e)))) (q (q (q (w 0xa345f788410b16 0x102c20283d300ce 0x1bec37981d507e6 0x19c29384210d4a) (w 0x43410082c51962 0x1afc0db80990602 0x6dc04c85270d4a 0x746023843e821b)) (q (w 0x1b6a0eac4df0785 0x432100c5d1144e 0x1fa2086c1b70e12 0x3344198cd119c6) (w 0x103466d83c0858b 0x3344508527058a 0x6040c181771676 0x6dc04c810d0e12))) (q (q (w 0x266c34a89a48133 0x2da162c099021b 0x266a1e9c29b013e 0x269230ec0990d2a) (w 0x6dc30e88418df6 0x26c05841b78132 0x16741b9881c8c3b 0x2fbe0748880944f)) (q (w 0x1752626c0691899 0x123e254842d091e 0xb5a60fcc1f0759 0x1442636c0e906d6) (w 0x124c2ea4c7187e6 0x3046608828e8927 0x32561b481db05a9 0x329624584870bfd))))) (q (q (q (q (w 0x2143f444938926 0x32ae05c80bb0136 0x32c603680730fd1 0x8e05c8023016d) (w 0x175265dc28b075d 0x794179459b8b36 0x32fe2da8510997b 0x2d4a61fc6ab187d)) (q (w 0x1f2c3074b5381d2 0x1a8436b860d0f97 0x1b8c19186ca9983 0x3346519880c8dc7) (w 0x72a66bc7f50c75 0x12bc2ea41cb87be 0x5f45a14cdb8302 0x337e06f82f099bb))) (q (q (w 0x5640ab827b014d 0xe7c11c83a2814f 0x11fc0a28094873f 0x2cc05c82530056) (w 0x51624e841e8057 0x2e321d1c40b15bd 0x1245c04b8d8d62 0x339631f85f29703)) (q (w 0x1742673c56311e1 0x15c1784a7794ee 0x145424e841c99d3 0x33b62c58a4299d7) (w 0x33be46f861f11d1 0x2362678c54f14ed 0xf840e54cf38e06 0x33d634988d48397)))) (q (q (q (w 0x33de32081c50bd9 0x33e6306801b0c1d 0x17aa67dc5df0bd9 0x9f45cb4cfd8bbe) (w 0x3e407f87be972f 0x340626b851699ff 0x364681c0d10f7d 0x1a9c5d58b349a0b)) (q (w 0xfe427f4bab8562 0x342602981fa9a0f 0x342e35185df19f1 0x13ec07280ef0e39) (w 0x1340844d0d889a 0x149c205843c9a1f 0x344e26b84f29a23 0x13ca68ac5270d7d))) (q (q (w 0x13f268bc52907be 0xdfc5304d1993de 0x4b40a54d1b955e 0x347650b86dc825b) (w 0x34023c2c3510f09 0x163453b4d1f820a 0x3c427e4d218aa6 0x34962ef868a9a47)) (q (w 0x252a693c36d12dd 0xcc2794d298d2e 0x111c33685f29a57 0x34be34b896a9a5b) (w 0x4425dfc177177d 0x2cfe0bb855d167e 0x34be4a586fb1a5d 0x280a698c6f312dd))))))) (q (q (q (q (q (q (w 0x60c0884d338306 0x34de2ae84e69a6b 0x34e62ca836d140d 0x342a69dc69911f1) (w 0xef46914d3d8c96 0x33762ca8cdc9a7f 0x23e26a0c68d12d5 0x348c4a74d438d26)) (q (w 0x349c1d54d458a3e 0x349e36a832b0dda 0x18326a2c3bd1a89 0x1aa43308d47880e) (w 0x1a34376896a9a93 0x16b43db4d4b92de 0xef431584308f6f 0x1abc28b4d4d8776))) (q (q (w 0x354612c81c89a9f 0x2f8251cc6af1471 0x317c35b4d53877a 0x317e035862b1a9a) (w 0x110a102c2050d6d 0x160436a4d4d8816 0x32ce5428cb29aab 0x25246abc3df0be5)) (q (w 0x356e50281109ab3 0x357628a849d0a2d 0x357e35285210a29 0x1f526b0cd5b09f9) (w 0x14026b1c18306d6 0x1f1469b45019ab6 0xaac1124d378f2e 0x354e3118d529acb)))) (q (q (q (w 0x17426b3cbff0755 0xa341d64d6982e2 0x35b62058a5e9ad7 0x2fea6b7c70712cd) (w 0x34ec4b54bfb86f6 0x144402a85149a77 0x40420985129ae3 0x135c2908d709ae7)) (q (w 0x1d3c3c64d758d4a 0xf3a3a7c36b0296 0x35de0c18b290fc2 0x1d3e074874f18d9) (w 0x4a6bcc7e71a51 0x145c289849709ba 0x1a94293844514be 0x146a6bdc04900a6))) (q (q (w 0xfb42f74d7d8202 0x360602985169aff 0x33026c1ca45125d 0x1c246c14d858cae) (w 0x16545588ac51046 0x17aa698cd31077a 0x16545224d8387be 0x36263468c2e9b0f)) (q (w 0x2f9e26b851f17cd 0x146a6c5c69112cd 0x12dc2234d8d8826 0x364640286b69b1f) (w 0x27bc4028205168d 0xef40788d3f071a 0x135c28f84f2840b 0x17442a78205129e))))) (q (q (q (q (w 0x364e0b685d0840b 0x365633b86811ae1 0x290a3a7c16b0e9d 0x7bc5c44d978b62) (w 0x187c4ad8d99882e 0x367626085dc9b37 0x35026cfc16b0755 0x177c2f74d418e02)) (q (w 0x368e203843c9b43 0x25aa6d2c37b05ad 0x35046b74da78d32 0x35be26e8d709a83) (w 0x33526d4ca6d0c05 0x2642ef8a891af6 0x254c4b0830d11b6 0x253c20586a51a82))) (q (q (w 0x1cbe3c7872e8133 0x1a9466a8d7b0c25 0x28a437049618816 0x35ee2ef89609453) (w 0x34a426b8a650771 0x25ac0eb89fb10f2 0x1bec4b788db12b6 0x1afc379830d0132)) (q (w 0x13d46a08953122a 0x369a04cc5270d4a 0x26604c88f90df6 0x29144108a9d1a7d) (w 0x254c379896f0b2a 0x245404c894f1a82 0x264384892e8133 0x34a604580ba8133)))) (q (q (q (w 0x34c448a4da78996 0x35e2698cd4112a6 0x1c24698894f0622 0x256a6bcc6fb12d6) (w 0x20946a986dd1a7a 0xdb404c89490fe6 0x1bcc4b78709125e 0x254c0ff8d79036e)) (q (w 0x2b7448a8d311a82 0x254c384892f0306 0x2644a4806b1a82 0x1bec1868d3a8133) (w 0x236c698894f0fce 0x362c04ccd2f0132 0x2646c48966925f 0x257c4518c109a5f))) (q (q (w 0x24bc1dc894a92bf 0x256c6a28a388773 0x162c1024c119292 0x25246a283df1486) (w 0x24bc4a5891518be 0x34bc0c1809912ce 0x349a102cd4112a6 0x17b42f9867f09e2)) (q (w 0x18f410288db0382 0x31b44b5895710f2 0x1e74519868d0d1e 0x259c48a880f101a) (w 0x254c69781830132 0xee4497894b1a82 0x3562102c9ef13e6 0x3042693c1c11b36)))))) (q (q (q (q (q (w 0x349c46d8c5f0c42 0x255c43c863d0202 0x1a343478c6d12d6 0x27cc4f782050d6e) (w 0x2644b38d2f122a 0xee4497894b09ae 0x21e61ef8cfc840b 0x317c310894912b6)) (q (w 0x255c31e8d2711b6 0x1adc346868f12d6 0x259c1dc8205100a 0x816497894b0132) (w 0x253c69f8d391a95 0x2644b38915040a 0x350c6a089531a5e 0x10f204cc09912ce))) (q (q (w 0x101425b820587be 0x24560be83aa8773 0x1442497c5970ba1 0x7dc3074c11883a) (w 0x344e1ef8d129a4f 0x17aa697c4dd0a29 0x34c634285ef1aa2 0xbea69dc6410be5)) (q (w 0x15d42794d3d8d66 0x35060f682f69a7f 0x17b26a1c4530b85 0x153c36a4d458cce) (w 0x354632085ec9a97 0x17ba547c6ad151d 0x5c3ef4d5389de 0x35664c88013001a)))) (q (q (q (w 0x144c28a841703a9 0xacc16841d58d5e 0xa4c14e4d798382 0xa7635882f28527) (w 0x111c24f804b083d 0x1aa43064d89887a 0x313e3578c4e9b17 0x1852560c6b11581)) (q (w 0x7226cdc6570d52 0xd5442a4dab806a 0x180c13681de9b5b 0x177c4a641df8bfe) (w 0x12e625c8ba29b5f 0x31ea5d1c55b0401 0xc3a63dc241068e 0xc84094430f8182))) (q (q (w 0x12d426080129b63 0x36d607882d69b67 0x9410e4db793e6 0x137465f4db98062) (w 0x36c40ab4cbf8d56 0x12bc0b785d49b77 0x6ec14f82209b7b 0x19242f84dbf80e6)) (q (w 0x19262b98a3c8be3 0x13ea51ec4870801 0x1a6444b4dc18b2a 0x2b1441187dc9b87) (w 0x1f4c39f8d349b8b 0x2cd26e3c59509f6 0x1a5c4664dc986c2 0x373639f81109b97))))) (q (q (q (q (w 0x212a6adcd5b09f5 0xf3c19e88ad01ae 0x208c3ce8a330756 0x2cd41b086df104a) (w 0x1bec4668dc701be 0x1eea6e3c1830b2a 0x371c0db4dcf8182 0x17841918ba69b8f)) (q (w 0x7ac0f682410f76 0xac4461819d0372 0x34c3dd4ba78d4e 0x5d4437884b01fe) (w 0x22b26e8c0c102d6 0x233406b8dd38d2e 0x32640884dd58df6 0xcf46e880df1933))) (q (q (w 0x1bec4668dd51096 0x37561808bab06c2 0x374a6ebc2510439 0x37546ecc7bb01b2) (w 0x375637d88cd0182 0x27a26edc6951171 0x374a6eec06b07f2 0x3046ec4ddf8a42)) (q (w 0x376602986fb119a 0x90416881c51bb5 0xbcc1c2837f0efe 0xac4461819d1bb2) (w 0x1bec46683010d4e 0x374a6eacdd5113e 0x374e37d88cd01a2 0x374c3dd8025044d)))) (q (q (q (w 0x94415882f703d6 0x2cd418e824104aa 0x1a9c6ea8b99033a 0x372a6e9c8c30602) (w 0x36a43ca4dcb8df6 0x22c41d5862307f2 0x6845ad87e71156 0x3643dd81f5117a)) (q (w 0x224c6e588ad01a2 0x227c42581751ba6 0x674195877f1616 0xac417b8b991186) (w 0x2cd41b083010d4e 0x95c5d24dcb9baa 0x3341208a610f76 0x21bc425882b071e))) (q (q (w 0x5840b5817502fe 0x2e9a6e9c8c3033a 0x213445a4ba78382 0x32e22edc4a70bb6) (w 0x2d265cc067051a 0x331a0a1c0b90286 0x1c1c3ca88b51426 0x176c0a18283075a)) (q (w 0x3343dd8049009e 0x374c35f8cb91056 0xb4417b8ba71126 0xd841588dcb158e) (w 0xe3c4378ba111a2 0x1a9c5cc819d0482 0x375459a88c30602 0x158c2ce85d08bb7)))))))) (q (q (q (q (q (q (q (w 0x1c1c3cd88b51466 0x176c425833d0756 0x904468838f10de 0x230c0ce81c51742) (w 0x1bec46683611ba6 0x372c56382d105ee 0xc043538b990562 0x23422edcdd5166a)) (q (w 0x1c1c37988b51b8e 0xbdc5d388930bb6 0xac46e58ac705a2 0x2cd418086a71732) (w 0x1c2444f45db9baa 0x309a2edc5db174f 0x2952613c19f0342 0x1a344644a55820a))) (q (q (w 0x373a6e5c5db1b8f 0x1a3c45c4dcf9776 0x176c34888c89ba7 0x376634888ac9bab) (w 0x376e2ed88c901a2 0x1eec06c8dd51159 0xac417b81eb1bb6 0x941114dd585fe)) (q (w 0x2a7c4684ddb837e 0x6e468d8391113e 0x88c112886f059e 0x41402380ff1162) (w 0x6741748ddb0f76 0x30406f82ff1186 0x3786154889e9a37 0x378e3dd80d91bb1)))) (q (q (q (w 0x30468d82f300a6 0x176c46482b11baa 0x2a7c6f04d1b85fe 0x11c07f822510de) (w 0x3041778ddb0f76 0x1ab446882ff01be 0xbbe68d86b31162 0x233268dc1c11ba5)) (q (w 0x6745568dd58d1a 0xb442ed88c91186 0x87a6f0c2ff0562 0x37840f282f104e6) (w 0x2a7a177c2ef05fe 0x346c1774a9f81d6 0x27fa177c5db1192 0x2d433a84410bd2))) (q (q (w 0x22ac1f9882b09a2 0x309c301828d00b6 0x1d945368bcb041a 0x68435b880f100a) (w 0x2dd22f4c893033e 0x9ec2f449ff83e6 0x27fc6e945e984e6 0xac43588b9716eb)) (q (w 0x378a68dc5db1192 0x176c46480c103e2 0xcac64c4de19732 0x227c6e885e905a2) (w 0x37841798361070a 0xac45cb8b9901be 0x232468d88bd0c42 0x17a617788930bb6))))) (q (q (q (q (w 0x343a6e8cc230221 0x192c41582811002 0x2f2c30080670506 0x1cfc3b28a6d0226) (w 0x30435b880f100a 0x18840d080df05da 0xbbc4498d1b117a 0x176c46485e90d66)) (q (w 0x227c54f886e85db 0xbb41788385072a 0x1acc45886ad11a2 0xfcc02c42ed8bd2) (w 0x1eea2f4c60300b6 0x1a4445680d901a2 0x176c46482ed03e2 0x29b42f4811685db))) (q (q (w 0x203c40280a30e7e 0x374435b886f01be 0x37422f4c1a1153e 0x1ab41cb82fb01be) (w 0x5d40f885e911a2 0x35c068884b0f76 0xbf444f82b101b2 0x176c464862105da)) (q (w 0x23246ec82ef1126 0x196c5ba43978bb6 0x23241cb88bd0d62 0x102c5c443978bb6) (w 0x22c43598b748bd3 0x200632d85db1192 0x19541ff87a30ff1 0x309c30186010922)))) (q (q (q (w 0x203c402876514da 0xc0d086d70d6e 0x176c46486210456 0xfc2001c2ef1126) (w 0xcc23c870d0c7a 0x1114220851f0a46 0x192c41584d10cea 0xa3402d88ab07e6)) (q (w 0x309c30186010506 0x1d945368bcb041a 0x67c0d0880f100a 0x1adc4648621113e) (w 0x232431082fd0006 0x22c417788930bb6 0xbb41cb8801117a 0x8ae62e8c268007))) (q (q (w 0x1a3c45c863d1ba9 0x20ac268867505db 0x1804141828d0c96 0x20143b28a6d1796) (w 0xe5e46481a1101e 0x1a444668a2f1159 0x2b3400b43f18d1a 0x17ac62483db09be)) (q (w 0xfc2400c63d0bda 0x189c1f8c8b90bbe 0x2dd64558621117a 0x232417788930c56) (w 0x5b44374c278bb6 0x373c45a80ff0222 0x1dfc6e588cd0e0a 0xac4461819d05fa)))))) (q (q (q (q (q (w 0x1adc407873f0006 0x37c61385db1192 0x346e3808dd49a1f 0x234427d8595116a) (w 0x22f426886750cae 0x37c687889f072e 0x2f2c141880513de 0x19c415822b1156)) (q (w 0x1adc4078765041a 0x224c613819f0342 0x343e2ed88c905de 0x22d46e5c5950db5) (w 0x234432588051426 0x20ac26886750cae 0x67c0d0820d00ce 0x203c3b28bcb0506))) (q (q (w 0x1adc44f8397117a 0x2324613822b1156 0x346c2ed82ef1126 0x37521cbc5db1192) (w 0x2f3c4254d1b8e0a 0x22f424985d50ba2 0xedc35881610322 0x228c36f836113ca)) (q (w 0x20145098a6d1182 0x2f2c141880d1466 0x834033882b0456 0x232435b880f0eca) (w 0x309c0cf81a10bb6 0x1dfc17e82ef1126 0x23440ce80031186 0x346c45a85950712)))) (q (q (q (w 0x343c1cb838911a2 0x232417685db1192 0x4146e743978bb6 0x228e120837f17ee) (w 0x23062ed82ed1191 0x148c0fa88010e19 0x32b461f86591712 0x2006359840b0bbe)) (q (w 0x192c40086011179 0x230c0d084d10cea 0x71445148018506 0x200417e877f17b6) (w 0x176c15888c3033a 0x374c3598c270006 0x20ac1cb88b11182 0x16c11580671156))) (q (q (w 0x1d945368bcb041a 0x68435b880f100a 0x224c2ed88c9033e 0x45a001cc2705de) (w 0x18f467d419d80ce 0x22f4177c1c10457 0xe5e312861f1172 0xe5e1cb862b1125)) (q (w 0x2cda2edcad909f5 0x1a1454a4801838a 0x1adc1cb8b749147 0x22e451088ac9183) (w 0x1a4417688931156 0x1adc46083970c32 0x1a3c1f888aa85db 0x30f21cbc6b7072e))))) (q (q (q (q (w 0xe5c45e43f18bbe 0x201437d88c905da 0x226c0d08a8d13e6 0x227c37688d10006) (w 0x338445542ed8e06 0x180c02d806b07e6 0x2bb43f8882b041a 0x2a34528878b051a)) (q (w 0x67c0d086f311a2 0x227c38388b50306 0x226c18688930616 0x1eea0cfc6bd0006) (w 0x61c26880cd17e6 0x162c415884b1486 0x2aac141828d067a 0xdb45288a7d10de))) (q (q (w 0x149c37988d113f6 0x6840cf86231156 0xc3444980031136 0x22d40c182ed119a) (w 0x67e185889f0e0e 0xe5e1b687890db9 0xc44d81a1151a 0x1e2432b88d08f13)) (q (w 0x67c45e8d0b0c96 0x227c38388b5058a 0xbb4186830b1126 0x11e41f6419f89ea) (w 0x67c35286be858b 0x67e17688cd1bbe 0x1bcc46885951595 0x22c4001889b0342)))) (q (q (q (w 0x2e9c38388b5033e 0x67e2b185d68007 0x35e20d0c0df0a35 0x371a3c4c3090682) (w 0xe17688cd0006 0x183c176c49f0835 0x1eee0b6892e8f17 0x2332415c0031b85)) (q (w 0x2842415c82b0df6 0xdcc1d5484b852a 0x224e233856690df 0x226e2ca81830ba1) (w 0x2dda44fc6b113fd 0x1a4c46448ab856e 0xe00188971056 0x2bd2415c03507d9))) (q (q (w 0xc045d548978c96 0x22c626b8d5e915b 0x344a45ac5231b2d 0x186430148b98a3e) (w 0x23063518cf8917b 0x35b2461c6a31a29 0x1a8c69248c98a4e 0x23463598d1e919b)) (q (w 0xee24ffc6b314a9 0x5c451343b98a3e 0x289e0bf8cb89443 0x2ce252ac1871955) (w 0x19e430a4acb8602 0x1a9c56546118c22 0x188431389b68c2b 0x23bc03889689597))))))) (q (q (q (q (q (q (w 0x11dc23d814695b3 0x2ce60dc8c2a95eb 0x2dd62a885590899 0x8325d3cb7b19dd) (w 0xb625d5c1d900ba 0x28146914bcb83ae 0xfe407284fc940b 0xa3c4af8776979f)) (q (w 0x9a430047778006 0x2fce1fc85fe92bf 0x305a613c0f10225 0x39427d4c179376) (w 0x32ae34789c0987b 0x276227ec3f909f9 0x1a344e74cad941a 0x16742cb89a69973))) (q (q (w 0x22042ca889099c3 0x320c4ec4ce199c2 0x197c20c805899df 0x158c422441984fe) (w 0x1a3c4e74cf9904e 0x344e34789a89a1f 0x1a344d94d1b9362 0x357e34689a49a3f)) (q (w 0x5ee414817b1091 0x5ec0b3816f104d 0x5ee28e8d3e82df 0xea265dc17f1975) (w 0x144a1d4c36d17fe 0x144a5ffc05300ae 0x1b6a69fc0470096 0x5ac08a4d6d8b3e)))) (q (q (q (w 0x119c2e84d7981d6 0xc5784d978baa 0x2db60018b6c95e3 0x1c4a387c0030e1d) (w 0xc38e47138006 0x2b8e0018ae28e3b 0x1dba38dc0030e35 0xc3b8476f8006)) (q (w 0x1dae001876a8ee3 0x1d9a38cc0030e31 0xc00247678006 0x32760018c9c800b) (w 0x3052529c00314a5 0xc1174c158006 0x2fe60018bf8845f 0x34325e0c0031781))) (q (q (w 0x12a452940038006 0x367e1b98d9e9a1b 0x248a663c373198d 0x1f5a6e1c9210c32) (w 0x1f5e449876d8eda 0xfe0a5803f0299 0xfec3298ae30ff1 0x52e4ef8ab10922)) (q (w 0xa2e258828b14a5 0x1fe62ef81ed0c1d 0x224e4c184af1089 0x20926e3c6650ce9) (w 0xdcc6638c8b9916 0x9026e7c171198f 0x1a0c36182f703ca 0x93c33a4dd38cee))))) (q (q (q (q (w 0x1d046124dd584b2 0x309638d8ae30ede 0x376635086a31395 0x5c00680131149) (w 0x1c742264ddf935e 0xebc1b18c149bc3 0x5f41ea4de38756 0x1acc07e851487ab)) (q (w 0x5cc4244de589be 0x69457c4de782d2 0x8c411c835895f3 0x37a617f8aae86b3) (w 0x1abc0f784170c25 0x37b613486529bd7 0xbc417a81e51591 0x1ba2564c3070d4e))) (q (q (w 0x292c0b24def8722 0x37861e48de09497 0x17b26a0c6b11a81 0x18c422a85eb1056) (w 0x1ac43fc482b8c6a 0x37c6025841a8ff3 0x18326f9c68d13a5 0x26426fac60f00ae)) (q (w 0x105c6be4df78d22 0x37e634b89909afb 0x360a6fdc6931215 0x37ca6c1c6350c62) (w 0x1c244e78dfd8e06 0x38063528d149bff 0x1a946ba84d71821 0xbcc68482f49823)))) (q (q (q (w 0x2fdc68482f29c07 0x1acc3454d098562 0xac431a863709ae 0x381e07887869c0b) (w 0x219a3fbc7710fed 0xfb2433c9d31aaa 0x1a3c60b4e098066 0x115434889911b06)) (q (w 0x377a22ac45f08b6 0x36ac2f54c179182 0x18c411b8dab8bda 0x161c36a4e0b8c6a) (w 0x383638389ae8b0f 0x383e31a86331182 0x273c708c7011be5 0x1d945054e139c1e))) (q (q (w 0x25fc31586b7101e 0x1bb46f94e158816 0x37166e284fe9be7 0x3ce079817117bd) (w 0x5740af81870251 0x14c02780f31116 0x7dc4d085c1001e 0x1abc4eb8927073a)) (q (w 0x18343088d8b0d62 0x117c22d823f0c66 0x384c4d782830c6a 0x250411d8237055e) (w 0x3c45ef40f39bfe 0xcc06183c088b7 0x116e0c1845a97bf 0x385e2ca8d3909fd)))))) (q (q (q (q (q (w 0x384c4d7828308b5 0x37fc49389d71282 0x1abc20b8d269c33 0x8ec3198e191342) (w 0x3852693c0f30c6a 0x383c4e788ed0506 0x1ac430781cf01e6 0x349e31986351a4e)) (q (w 0x18c431b8d4b1461 0x13e26a5c9410306 0x60c6a5832b148e 0x16541f989410506) (w 0x349c4d0870d1bfe 0x383c70989af13ae 0x273a079c0f31bfe 0x3ce0798e0f1be6))) (q (q (w 0x17b2693c68f1375 0x8fc11d89bb1482 0x242c520c6350c62 0x3cc6a5c6930d1e) (w 0x18cc46089cf01e7 0x348a707c635135e 0x273a709c80513de 0x383c0798e158e0e)) (q (w 0x5ee26b817a81e7 0x383e2ba84d71a55 0xcac19a833710cd 0x1ba2433c6310c6e) (w 0x1ba270cc9d70b7e 0x386e31986370b5e 0xdac1b68e191115 0x3866319863706c2)))) (q (q (q (w 0x38641b686ab13ad 0x387637989ce9c33 0x352c70a4e1f9a96 0x388e37d89d29c43) (w 0x273c712c9910d2e 0xccc3b84e279a96 0x1a7c4854e29865a 0x13fc4338a469c57)) (q (w 0xbc415880df1216 0x37fc4a0828305e6 0x38b64f789de948f 0x291c1b083ad0f2a) (w 0x116c49383070d4e 0x25fc2ca83f90306 0x389c290852d1342 0x25041418e21135e))) (q (q (w 0x273c07989c51bfe 0x388670f89d71a96 0x389e4d0845b1c19 0x250414186bf0d4a) (w 0xc347154e2f9bfe 0x31415e4e2b9c5e 0x268435284d70d16 0x242c43383a901e2)) (q (w 0xa0c31a823f0c6e 0xea66ff8941124e 0xea418687e71c4d 0x2ed44938e2b1322) (w 0x275c71089410506 0x37fc6a589cf1c3e 0x242c34c8e228753 0x26bc22d81b69a97))))) (q (q (q (q (w 0xb4c14183110e0e 0x38bc4768dff1282 0x38862068ce29c3f 0x137c26b83c31056) (w 0x1c1c4d7845b1342 0xd416186bb0d16 0x17ac2f68e0b1c5e 0x18c446386371c3e)) (q (w 0xabc4a082830c6a 0xabe11d8dff046e 0x249c463c3011a95 0x249c35386bf055e) (w 0x26ea157c3a9055e 0x1ac63c4e0b8d3a 0x14846fc4c798306 0xd846254df99342))) (q (q (w 0xfe42988927148e 0x37e427a845b0b2a 0x25fc35c86fb13a6 0x1af407989c50506) (w 0x250415781830b8a 0x14b471246b99bfe 0xabe70682af0d72 0x1ae6198833b14a5)) (q (w 0xabc4e78e11135d 0x273c6c18d26948f 0xabc4e78df7055e 0x1cfc0c187109a4f) (w 0x349c4bf86b7101e 0xea44768621148e 0x37fc4a082af139e 0x275a157c0f3138a)))) (q (q (q (w 0xb521d4c2af1be6 0x32942584a4786c2 0x275c1d48e1c9a4f 0x60c1d642af855e) (w 0x5ac075838c8753 0x37ce33e82d09b07 0x1a444858e051321 0xd8466f4e058d26)) (q (w 0x12410b81fa99bf 0x360602b8d80842f 0x283c5ff82e903f9 0x8ec2d78e1b0a3a) (w 0x135c35582af01e6 0x1a2c158892685d3 0x1e7448583ad1c32 0x1adc535880f10ce))) (q (q (w 0x135c17489af0306 0xa0c31a86370d56 0x25fc30f8dff1282 0x17b2174c0f3138a) (w 0x36a440248678426 0x187c15781cf0d6e 0x18c44334a0f87f2 0x36a2433c2af0c6a)) (q (w 0xfe430f82af039e 0x26846c880f3138a 0x27144bf861f05d2 0x283c4bf42e981e6) (w 0x249a507c0f3138a 0x250415781cf151a 0x3814407878f1bfe 0x27144bf861f0d6e)))))))))) (q (q (w 0x268417489d701e6 0x1072174c455141e 0xba46fb4a0f80ae 0x34c37d835c85d3) (w 0x2cac34580c70f26 0x8dc0fe86a70562 0x18d411f823b0c6e 0x273c10980f31bfe)) (w 0x109c2af05d2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6936846556150277352341345514569732),(2,212945636025492529259076435972),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(13,1121523314164293729),(17,7674638256168252850309),(21,8154397717272777048200),(31,86441664369572614550798343),(73,108313439240333),(76,1491011),(83,549707643026093256057979797638),(100,136901278269492),(121,15772475569),(123,153935319138323),(134,138553767673942),(150,5801001907481576369783034735730710),(158,67103537305263849730130062),(161,7674638254518985408648),(162,1035950524204638342),(165,465527381693864558343302414946887023083524),(178,11806208974138932191261),(183,711654512695975969),(189,1139534415213011140),(199,9297884160865784561694),(206,153934379614225),(207,12987070831176628568093),(208,9076798001593970114583),(219,1026920227353051177),(228,810742502202318980),(229,7859218307238809895077),(230,1026919682362613892),(232,65289669010057028514799751),(234,69823657410009289765077124),(239,886453928013460628651850924038),(240,10847144907794660253702),(241,10847144912193109417990),(251,819750800968704134),(252,1035927981531660455),(253,1035923583082487942),(254,1035927981531652230),(256,4685968444013859799072),(258,8449581680390435315910),(265,1058445430114033798),(267,1035925232752582793),(277,139103724937380),(279,307041168527758110209454997532),(293,269902968788186869195566759980),(325,144294679032498808326202026140991415001134),(329,8633945523490613698722),(334,8523251547150365376678),(337,1053948428160475298),(343,15772033190),(349,9335160511064274591891),(350,837769598330101906),(354,1067469673342738564),(366,3210048754887929675798),(369,136903425753172),(371,31435871654534059164729352),(372,15772033145),(374,1076477972109123718),(375,1139537714687156393),(376,855785096552431766),(380,2892057),(386,69824827285535),(391,999887088877985934),(402,1108009767241474203),(403,1724948482781536326),(415,21542207496),(419,9335106447525364908189),(428,864795044384989340),(429,1135012671898681500),(431,125909249663140),(443,1720444882952609823),(448,8633945526239057166495),(449,9408893426020367302818),(451,7121271975399778410646),(452,1148524020133961878),(454,3468379737510031573000),(456,9408893424920318804130),(459,1400689310483095607),(463,1144019871287656606),(465,8523368657784315240595),(468,1441205211435089968),(476,1031442526463713481),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,2398324448454615752712),(487,12987070831177568526368),(489,7674633752569565028492),(490,12987070831177568362525),(491,11953940565911115702276),(502,954875284611965060),(503,1026932878649892996),(504,9076870067985376272585),(511,12027664488512367419398),(512,12027736546106405347334),(513,12027736550504854511622),(524,4848065412375731341483195644313735),(525,963883583378350214),(526,1035941177416278150),(527,1035945575865442438),(550,15053020595190753755202),(552,923326993851793540),(554,15772229753),(555,932334193106534532),(557,4685909891719199383600),(558,986377388634980484),(560,119860593524899),(576,1067447680156934276),(582,103366442524835),(583,871608923411475773052359835680),(585,108211847831768195266109472),(593,131401304367238),(598,138553767657556),(600,262470492148165809933201719312),(604,71939277553794800009076881),(625,981902380739747986),(638,1540287703248609302),(640,423386198426517526),(641,1855551772463710237),(649,999917878962077846),(652,1013428127551529110),(676,9371954918370892693659),(707,5132068671078403787905528015323292),(717,12986944721041146249247),(723,2555846082063747991168796903096350),(743,16913301589),(749,423386197419933718),(752,15436906723),(756,1040457422434017446),(760,8449626711987856973988),(772,9076811516241478590614),(776,130857387475110),(778,5152348602382944499075917903282326),(779,9076838540034976899143),(782,53198639737299335484866695),(797,1639370194458083372),(804,8302007727800893153481),(809,1648378493358686254),(810,1648386740299874350),(818,1144045712428351662),(860,2535563670948496279326200072478766),(869,1144052860663316666),(881,138555311210687),(890,138550679355445),(903,1751936540138848260),(904,153936527171616),(905,1769950938648330244),(906,9408947493956987871391),(907,614083549412826601206813065336),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,9187509997278986576008),(912,116560447381558),(913,29319587378409656904007692),(914,12950091770787864870978),(915,23689691144),(916,3547445),(917,9371909852130196578344),(919,1400689310483333182),(920,3547409),(921,1860056471401144375),(924,3449113),(926,3514649),(927,3547417),(929,3350811),(931,3416349),(933,3547421),(934,9076798001593969074199),(935,423374102791970842),(936,3547423),(937,9076811514592278274246),(939,3252519),(941,3350823),(943,3449129),(944,11806208974137992675345),(946,3547433),(947,1769972931565568044),(948,14352044320389790793794),(949,1783483730447679532),(950,12876304794493026664514),(951,1819512527466643500),(952,1842030525603495980),(955,1176501089039917271056484411686916),(957,11252991316006586122306),(959,8633945525140149616802),(960,3449141),(962,8449437548707872874653),(963,227052842434582),(964,1031430430090764457),(965,609136323133382041686701817990),(967,3547447),(968,12987079838376621506589),(974,3547457),(975,3252549),(977,3252551),(978,3318087),(979,3318109),(980,74357461301979076122427542),(981,2810185),(982,3449161),(983,3481929),(984,3514697),(986,14942340130748496445506),(987,68010194893611054185111712),(988,139654687866976),(989,1585320401323089951),(990,80273342496875),(991,756685010740740136),(992,12433582936723997425730),(994,3416405),(995,631420148985217471730276384918),(997,75264709141078651300274302),(998,1441220604597764125),(1000,188574767890526),(1002,4685909895569302077472),(1003,20605184100368234344513846969725632540),(1004,1026900988382969956),(1006,1720444882482896927),(1007,954843394345042004),(1011,136903627808952),(1012,864771401797632064),(1014,136904701575352),(1015,3449191),(1016,3481959),(1019,33551602663459632861003820),(1020,1071983720276615337),(1021,1134987379439861884),(1024,1139536614974202029),(1025,1143994578694602878),(1027,3449209),(1028,1108016365720871110),(1032,963850593599782998),(1033,819735405523927094),(1034,3416445),(1035,2531609),(1036,1445708813008863264),(1038,38387453479834795660148768),(1039,1035908187637710950),(1045,129207985930440),(1050,109960826789897),(1054,125353989939216),(1056,136903559970902),(1059,9371594577066536345673),(1061,62870599741582824055120008),(1062,572010484359241759),(1067,869295344739147911),(1075,129207985643689),(1079,11806488200064943783967),(1084,1062976521022120137),(1085,711649014467035166),(1097,9298059812248247607377),(1099,129754184147025),(1101,12987079838376689066049),(1103,1071983720276615343),(1105,1031441426817818788),(1106,1008886589873487968),(1107,810728206269186100),(1108,1134992872366907445),(1109,75564874335441879613825181),(1110,1121500773102297223),(1112,1121518367436087446),(1114,1013428127148531847),(1116,1031445275377049801),(1118,13208413748962578186278),(1120,1121527164602957921),(1121,1121523315238314168),(1123,136904969756855),(1124,9187518998432538239112),(1126,9224493560170953719986),(1128,7969961830873688367239),(1134,1026930674324283433),(1149,1117012568181407864),(1162,11806353092076257116189),(1163,1396163717603188767),(1175,12986944727638752886815),(1176,1040455772025577638),(1190,1040455772025577641),(1192,238048428613654),(1194,210560637919254),(1196,1697892797807820832),(1198,1013428676904665224),(1199,13208337187765423038502),(1200,616564870247980526487073112232),(1201,15302557817),(1202,8486403092793753395252),(1204,1116972980930379896),(1206,810733703222796349),(1208,138553766936697),(1263,1540287703718486089),(1264,5132068674705623946038599567777845),(1265,436900847075721224),(1266,9076653869361651949718),(1267,1720444882952577055),(1268,436896997308620808),(1269,1540284404713701407),(1270,9408812373322977894601),(1271,3383639),(1272,1544791853705510950),(1273,3383607),(1274,2547993),(1275,154485544902678),(1276,34088551710742),(1277,572010482681298975),(1278,2629913),(1279,7932928714643804070023),(1280,130857387319462),(1281,153937466810400),(1282,154487222747191),(1283,188574767759422),(1284,4685765758937125347336),(1285,10920940906132697063462),(1286,16913301625),(1287,1035941177416278183),(1288,62870636662092569238446216),(1289,3383679),(1290,572008835561537558),(1291,3137895),(1292,1067452076055625780),(1293,1067469668241670228),(1294,8006697641899207491636),(1295,8006751685094735937600),(1296,4685968444011913281567),(1297,69277555032128),(1298,1544788004810915872),(1299,35738288988177),(1300,38387453493361538668937248),(1301,9408668240540568117398),(1302,139103590695108),(1303,1139536614974464201),(1304,3579091739247999762464),(1305,3514721),(1306,2892097),(1307,1445708813008764960),(1308,8523368657784919367830),(1309,579421832775745762476176982148),(1310,12027736547755672788998),(1311,9408668240540769443990),(1312,129204764352612),(1313,8191327264457543114887),(1314,1720444882952658999),(1315,170437120548902),(1316,8412724170455587283040),(1317,11474167580812160262173),(1318,136905774579798),(1319,136903694680247),(1320,4685765758937796493344),(1321,262470492037476332793191841836),(1322,4219216619733235869011128433573952),(1323,959376134184910982),(1324,7933005284632488460420),(1325,117110136160284),(1326,1144019871287582878),(1327,972890232944377992),(1328,1053947328648847525),(1329,3416373),(1330,74356907868128918866485383),(1331,1071983718196240553),(1332,7010591510958125162646),(1333,4464580475937112850464),(1334,3383655),(1335,950360688727212182),(1336,9335052421375286984858),(1337,8523301086745796616327),(1338,227055460081686),(1339,3579091739247999451158),(1340,7932928714643804045462),(1341,62870636653085369849487502),(1342,4685765761687045324832),(1343,125357748363336),(1344,136903559987286),(1345,136902620446792),(1346,972891882211819653),(1347,792356888670508195455361802272),(1348,1121523316177813670),(1349,136903425769556),(1350,1396185707835744294),(1351,9408965508355497320607),(1352,2629929),(1353,5152286701149998147341654684778638),(1354,1031448573777617060),(1355,9076816018191502762162),(1356,9298023809294114586780),(1357,16711139381),(1358,3449175),(1359,69824827367455),(1360,11806488200064138477599),(1361,11806488217657465503775),(1362,257520848090832965900827885576),(1363,257520848017045989606123896840),(1364,257520848090832965900962103304),(1365,572008833883758630),(1366,9335106447525834768546),(1367,846777897297813668),(1368,1540300898059345990),(1369,6789194545579271790725),(1370,1139531116677685405),(1371,11806488200064608370720),(1372,194072325898302),(1373,15302295673),(1374,5152281742740121736583994464714894),(1375,74357239914028594649227462),(1376,9224412492627606724791),(1377,1724931989905834064),(1378,3514711),(1379,1121499673590669445),(1380,616564868735153834017265303702),(1381,1035953266741813289),(1382,9335160511064878760114),(1383,1589806406750928928),(1384,29319919527907518889558048),(1385,125909249663172),(1386,1544788004811014176),(1387,29319919505397767626555414),(1388,74960817064825511073480744),(1389,180871810433032),(1390,29058400264),(1391,972895730301067411),(1392,1585381974309830688),(1393,1787965337157812228),(1394,7674633752568625479820),(1395,67102393593621030745907350),(1396,1261030437799772177),(1397,9076816018191838306482),(1398,3481897),(1399,139653278580861),(1400,945824577319972456969926090796),(1401,18791718944),(1402,7564052382712339865754),(1403,238048428613670),(1404,8634116660276118233255),(1405,9150553435095270719608),(1406,10367538566328553340936),(1407,1860056472475123774),(1408,125909248548901),(1409,136901278285876),(1410,12101532526851584983081),(1411,14610298737421724516418),(1412,869298644079460476),(1413,8633927506343123763357),(1414,16712032382),(1415,1771072099553976254472),(1416,139654687867004),(1417,16711139452),(1418,75566055071195379098968221),(1419,9408830389920510238877),(1420,18791604256),(1421,139103590695076),(1422,139654688702590),(1423,69825498374175),(1424,7674624745369370738828),(1425,71333560125763489279221905),(1426,22079078408),(1427,138555176222784),(1428,1860056469454905382),(1429,1121499673590669476),(1430,1265547233580154912),(1431,92368641007625),(1432,1265564827779727392),(1433,436899746758787080),(1434,1121500773102297238),(1435,1139536614974136484),(1436,9334921796642577686697),(1437,105563586043937),(1438,2287643984012358369288),(1439,436895897662758934),(1440,136904500215892),(1441,12986944728738130296861),(1442,58337607600940521033564319),(1443,391851654179504150),(1444,9076694401758298259591),(1445,1585320401457348637),(1446,77078245480485829578571935),(1447,1261038134985228295),(1448,21542207510),(1449,1396151622304055327),(1450,4685909894469454970912),(1451,153936527097861),(1452,1860056471602651206),(1453,1121531561441304760),(1454,1855536379099578400),(1455,136900472979496),(1456,1031448573777313925),(1457,614075085788296581294037450872),(1458,1261048030589878294),(1459,138555175731253),(1460,67102504256071074493677710),(1461,125358553669716),(1462,314470321470415540720478142508),(1463,27649114120),(1464,138553766936629),(1465,12654934849062871531528),(1466,123314344747336099095494722),(1467,75564874335441879278280861),(1468,9408708773487305965734),(1469,1035937873579024425),(1470,138552693194873),(1471,16913170553),(1472,1108012517093875847),(1473,1022420481855627428),(1474,1148548762367180966),(1475,8302021240249378193558),(1476,1040457422433992870),(1477,74355727132375417770549383),(1478,8523224525002509566087),(1479,67102393539577835217404049),(1480,11806488233050628382752),(1481,74356907868128919269482655),(1482,9298023808193663434908),(1483,9076874545743393079471),(1484,9076626847213997645974),(1485,5132071146352543551689834926194838),(1486,8523251547150365401238),(1487,1139536614974324900),(1488,631420148985217473379543826582),(1489,38388006954232195318456352),(1490,6494006103054195196039),(1491,1035937876733272169),(1492,14228357255),(1493,10920940922624901677063),(1494,9298194926832661831741),(1495,9298059818841827450941),(1496,1130533264211607716),(1497,1720444882482872351),(1498,136903694672041),(1499,8412616116501197168692),(1500,4361173682034490242070852326752391),(1501,846777897163571333),(1502,414377899525931016),(1503,436895897662758920),(1504,1787965339640979460),(1505,1720444883154198590),(1506,7822234725106060394580),(1507,4685720713594600153096),(1508,12986944727088862855199),(1509,1396172513025007638),(1510,959366788335190044),(1511,1540287703248609299),(1512,4685909893919564873760),(1513,170428463505427),(1514,887303695062114436),(1515,12987079838376621940768),(1516,153933775626259),(1517,869298094457921700),(1518,77078171589914098054824056),(1519,896324638614970502),(1520,13208337187766832390185),(1521,14093884489946423025695),(1522,9335169515514481582200),(1523,1139528917520589001),(1524,9150589481488032718968),(1525,981897982156210240),(1526,62870636594536924620849285),(1527,963857187447693335),(1528,1144034165945630846),(1529,13208364209916567281737),(1530,435807185773826451725500874887),(1531,9076667383459068944534),(1532,14647975838707683164191),(1533,170432825581599),(1534,1860056469454905366),(1536,3137817),(1537,115758115495227372037423126),(1538,227057674731582),(1539,9408965508355497582782),(1540,5030552625516973389041000359534712),(1541,9150553421901131186296),(1542,210015244132399),(1543,1720444882952527919),(1544,616563660990074482535658275016),(1545,1040453574143418569),(1546,14905446628855839596585),(1547,616566079173800146065191190732),(1548,1139542110049312935),(1549,9298127387684947132540),(1550,8228216236355917185054),(1551,886461786031288120993244373024),(1552,153934379614213),(1553,18858582120),(1554,1753254225954763819422961832527388271059811970501207703556),(1555,153937466810376),(1556,980480551227314684194674253890),(1557,1139516820879220900),(1558,139100435251254),(1559,8322048064),(1560,210015244607582),(1561,1720444882952659003),(1562,139654956302400),(1563,16979574848),(1564,8456732736),(1565,1071986467176579217),(1566,188022797295635),(1567,1148544913740849353),(1568,75264044833085625088704680),(1569,12101532530700077023273),(1570,14094897809208430420000),(1571,1108012517094252719),(1572,108312969494662),(1573,4685896368825487982624),(1574,12101532540045925842961),(1575,1040449725718405270),(1576,819754643621330972),(1577,8412674663846981435492),(1578,76471568700152851159310493),(1579,7932969250889076744342),(1580,9298118379385845235836),(1581,139103522553920),(1582,19932323944),(1583,66525352976425),(1584,74356870862035935812698271),(1585,972895730300346391),(1586,1720444883154100286),(1587,7637744768021773295756),(1588,1040449725315408017),(1589,194065949966344),(1590,170428664832031),(1591,7969930299079226695815),(1592,9076798002144061571143),(1593,981902380337037398),(1594,125358687854678),(1595,176480139853886),(1596,257520847316002154761960103974),(1597,626468995135826796303411855517),(1598,10367538587771379154952),(1599,9408947493957323702462),(1600,9150287690829337731133),(1601,136354743689336),(1602,138555109081189),(1603,7969961829224622252167),(1604,136352394887288),(1605,1724914395572043808),(1606,99135754586070623149162501),(1607,9076798001594171441302),(1608,140204376555640),(1609,292768064666337288),(1610,1396172513696210991),(1611,4685896368825488080928),(1612,292768064666337302),(1613,38386863053418398291853341),(1614,519972560299795235629690440237428496515116),(1615,89464348038150891455676424),(1616,1819515279198765102),(1617,436900846270414856),(1618,1612345848116158543),(1619,1945608371512672288),(1620,210022760964190),(1621,139653278580857),(1622,138555109965948),(1623,1117012568382709880),(1624,7084310912915574169664),(1625,68916741666351189388239046),(1626,138553766740053),(1627,1135032460221923460),(1628,16644923517),(1629,1441187618913361937),(1630,74355948497810652570968233),(1631,1148538315999994054),(1632,1148554810150936802),(1633,5132058759699407531524040141357188),(1634,1396185707835744278),(1635,4685909879624235745311),(1636,2941239),(1637,122408425186410819356295234),(1638,1265545583842869270),(1639,119688342092277903713206338),(1640,3088737),(1641,1589840494832894014),(1642,74357461319984127709347974),(1643,1747456585514975276),(1644,16913358949),(1645,1585320401457192977),(1646,106390158035979087915786269),(1647,828762947890700311),(1648,1144031963700273247),(1649,972888033719361671),(1650,125907840303268),(1651,9297915671219567656989),(1652,7342659926432953843847),(1653,4990042280206309504225034221305990),(1654,7969961824274000961631),(1655,138555109965944),(1656,8153897781426361991190),(1657,139099495727144),(1658,98967321780264),(1659,125909249466541),(1660,9297861653862831333392),(1661,129757876101284),(1662,129757876101316),(1663,6752265023136403062824),(1664,9076770979996407218326),(1665,7859128219300793450536),(1666,959366237707616296),(1667,12618036868861838041110),(1668,4990042273254063587134293620932776),(1669,1121527164602982497),(1670,17614238560735380151456110419145769004),(1671,16644923493),(1672,9187518998432739565764),(1673,125359358943328),(1674,1121531561575522488),(1675,8449622216635707965641),(1676,227054990180374),(1677,136354744500320),(1678,197370860912702),(1679,138553498476640),(1680,4612122917624860639254),(1681,188022327394359),(1682,9224480049372071608498),(1683,59485103004315633721503244860258795536),(1684,62871706577752443885592712),(1685,990910679573217413),(1686,8449581673792559939720),(1687,9076798003793396162710),(1688,8449559153044570308740),(1689,1261061227816689719),(1690,153938137980950),(1691,1445708812404686877),(1692,12655038445049581412407),(1693,125907236135076),(1694,7932955736241568268438),(1695,999917878961578119),(1696,8523224525002509721750),(1697,9371954918370355814558),(1698,131407009300644),(1699,9076870067985174880457),(1700,1148544913740783817),(1701,16712032436),(1702,8523368657784315347080),(1703,8523368657784919343254),(1704,125909249400996),(1705,1031448574046150820),(1706,9335178530960543547549),(1707,1062975420436652196),(1708,981901280825409620),(1709,51682885238806),(1710,9076770979996205965462),(1711,138552827387990),(1712,47833453690902),(1713,38386973864503722820165663),(1714,828755251309977736),(1715,2398355985748178763798),(1716,12986944728738600329247),(1717,11806208975237504303121),(1718,1720444884026613847),(1719,9076798003793396162695),(1720,9076798002144061571207),(1721,8191327264457945768071),(1722,1121518367436087431),(1723,314474552489441282384319668262),(1724,1261055728781877256),(1725,616564870247994037285955223720),(1726,74357461301979076927676551),(1727,69219342056134121580953732),(1728,9076770979996205637767),(1729,3468379737512246239240),(1730,140204444541154),(1731,14093884482798926438455),(1732,72241804197143180798927044),(1733,1148548762367180998),(1734,74357129229057803783684231),(1735,972891332455989384),(1736,27649843304),(1737,1585320401457348639),(1738,1130525566757953671),(1739,1585320401457225760),(1740,1040457422433755271),(1741,140203236311206),(1742,68010268698602297154412704),(1743,1441221704109490207),(1744,127008962543780),(1745,8523368653936427344068),(1746,1396185707164459030),(1747,7563957791726800871560),(1749,8707894651362471149736),(1750,9334917296341484306460),(1751,1040457421293019305),(1752,981889732597473426),(1753,8634089656273023344775),(1754,170430141284407),(1755,227054990114871),(1756,828759099802173573),(1757,4503234731599910820776388678795406),(1758,12986944728737324982289),(1759,779215655408902277),(1760,1540300898059345942),(1761,8486529194685113376822),(1762,38386863152501988543160342),(1763,76775497444674020832575662),(1764,1121496924677128255),(1765,1720444884026662999),(1766,29058400278),(1767,572010483352567839),(1768,66527433064470),(1769,5132071146352543551684886922543254),(1770,130855843766437),(1771,57128534157826009028919432),(1772,136905774579814),(1773,828761848581243013),(1774,3800466176181677662239),(1775,1008926177124515936),(1776,17614096571487847391846150224063021060),(1777,1000352269719158943043713048608),(1778,999917878961954963),(1779,86871887847441),(1780,846777347407683748),(1781,1040455773166313607),(1782,1648378493358686257),(1783,5172633493308538258687149508755618),(1784,963883583378350217),(1785,1112492474403037348),(1786,1108016365720846471),(1788,1121525514395164758),(1789,15772057721),(1790,15772164217),(1791,1925313),(1792,136903627710648),(1793,609136019573626447386241253544),(1795,227054990057510),(1796,116561924391109),(1797,15772450869),(1798,16712032352),(1799,9335065929974877429893),(1801,207263780880439),(1802,15772426360),(1803,38386973832966430800666646),(1808,972895730502082695),(1812,15089914069593136472110),(1814,1860043277261791305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713732,get4 s2713732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294211bc2e91c29 0x7ac49381cf0506 0x37fc4a081830426 0x2c341578237135e) (w 0x382a109c2e9139e 0x84e109890b10ce 0x1bec35f8df913a5 0xac434584e309ea)) (q (w 0x139434f890b0602 0x3c31a845f0c6e 0x84c0fc86a703f6 0x273c07982af0476) (w 0x38b43ae423785d2 0x188c0358595041e 0x2d6c35f897f1bf2 0x26bc35381cf0506))) (q (q (w 0x275c37d89d30e0e 0x8dc4c889c50de6 0x3cc157823b03f2 0x84c47682e9139e) (w 0x7e417489cf118e 0x3cc157823b0426 0x18d431885ec81e7 0xdb44aa86e083f3)) (q (w 0x242a109c59501e2 0x27bc27e42378d32 0x77c38d87588477 0xabe37d8cd8847f) (w 0x271425386231549 0x60c33a859500d6 0x26bc4d0897f1182 0x18cc29587e716b6)))) (q (q (q (w 0x250407986350c62 0x19d2174c9d70e12 0xf1c174882b0876 0x26ec52085eb11da) (w 0x18d43188633055e 0x352c35f86f301e6 0x385c2fe8aaa81e7 0x3c41b682130b2a)) (q (w 0x249c4d08e0d05d3 0x1a8c35386a5138a 0x250437989d701e6 0x33b46bb40f38e12) (w 0x222c4c8882b1892 0x26844fd84d709be 0x23b434582e903ae 0xc0418682c3124e))) (q (q (w 0x1aec38489410c6e 0x1bec4e980f30d7a 0x275c31988c1138a 0x18c431a85eb0de6) (w 0x8dc15789bb03f2 0x3ce70686fb13a6 0x372c4108a9d13bd 0x20641d741f98b2a)) (q (w 0xabe5a7871a846f 0x291219fc33f075d 0x10ee1b680f112aa 0x117e1d78a910421) (w 0x342227ec0510839 0x37f44a0463185fa 0x2f0a319c0f3139e 0x3cc65c463586c2))))) (q (q (q (q (w 0x166432686da8c6f 0x16c428e85dc8d77 0x1fd240cc5770f27 0xa2410847f58e32) (w 0x1f0425941b18362 0x7641fe88bc8967 0x273c22a897e87fb 0x11b42eb445581e6)) (q (w 0x203a3e0c4ab086a 0x18ac415c6b715ba 0x60c22a886780d6 0x273c3198701135e) (w 0x23b431b89d301e6 0x18ce0798d0e88ab 0x3cc4e78a411bf5 0x17c389877481e7))) (q (q (w 0x3ca31bc28f00ca 0x1b72079c4550c66 0x18c38d445586ce 0x1c4e03584348c67) (w 0x1dd607280ef0e39 0x2d2a445c2ff13c9 0x15642eb48c78ac6 0x3c401d82d891db)) (q (w 0x7843b387548077 0xdc41b3876e9217 0x25060e782da924f 0x18024bfc48b14a5) (w 0x1ada135c26b04de 0xa41f6495992b2 0x2686253843e9323 0x55a4d7c1851ad5)))) (q (q (q (w 0xce449349bb80a2 0x13e424886da938b 0x128404d841e939f 0x36b24e9c4410172) (w 0x98c0f149d7869a 0xe1a0f1c20d0422 0xe1e495888f05fa 0x3282520c5fd05b5)) (q (w 0xbea200c4010f4a 0x3cc5cd4a518d0e 0x2b760fa86129523 0xdfc1c281a50481) (w 0x2c3607982f505ee 0x6b60d683330581 0x1b7a5a5c09b00b1 0x177c6c54317862e))) (q (q (w 0x18f42f94b9b8cae 0x4de18d813697ff 0xc6e48886ed121d 0x328638087031271) (w 0x32e60d381a505e5 0x1aa42ef86570c1d 0x1bb438089b499b3 0x3426380890299db)) (q (w 0x2442687c67f0bd5 0x1bc447b4d4b8dda 0x33644834d6b9222 0x7226bbc9051222) (w 0x286467e4d8b8c8e 0xe0a6d4c905120e 0x3cc120438381e6 0xe0607983808483)))))) (q (q (q (q (q (w 0x2c2a1a3c0f3068d 0x3cc3bf4b0b81e6 0x29860798a608eff 0x2ab21c8c0f30721) (w 0x3cc5d04aad81e6 0x1f1e07987c69743 0x4a006c0f30019 0x3cc00b401381e6)) (q (w 0xa8e07982a2802f 0x258251dc0f31475 0x3cc149496181e6 0x35ee0798d7a8527) (w 0x31ea6d6c0f31b65 0x3cc5644c7b81e6 0x36ce0798dee9593 0x374a57cc0f315f1))) (q (q (w 0xa0c1db40f381e6 0x374e00688a6876f 0x1dba6f7c0ff05e1 0x5c3fd4df786d2) (w 0x12d46d6800d1bf3 0x12d45f84dad8982 0x4c40f44b58982 0x1dfa260c00d002e)) (q (w 0x4c6e94dfb83ca 0x6f46a84dd3802e 0x34ee0de8d3a9bfb 0x37fe00680170f7d) (w 0x5721cdc39b0481 0x4c6fc4dbb9b76 0xccc3b74df9801a 0xcf44274e05865a)))) (q (q (q (w 0x3fc07c87d89c17 0x38460bf88269c1b 0x32f270ac1c11b41 0xa841204cbd8722) (w 0x4841204e19852e 0x38760e08de89c37 0x387e1ca838f0481 0x45c2ea805b1341)) (q (w 0x79c05180589343 0x5c009801880b3 0x4c6ff4019801a 0xdfe1bf82409bff) (w 0x388e6a086871299 0x233a712c2b11a81 0x37ba713c1a31856 0xca41204def83d6))) (q (q (w 0xbc43f481e50186 0x6e470f80f31bde 0xac44508de91776 0x2ab470f8a6881e7) (w 0x892079c0f306a6 0xa4c1134e2b9c32 0xdfa717c1c10f12 0xf446f0437f870a)) (q (w 0x3e407f88a49bc3 0x37a40dc8e1e9c63 0x38ce1ca8a689bd3 0x194a6f4caad1bd1) (w 0x60c08b426f84de 0x10e415b8e2a9c6b 0x388e0f68e231a82 0x2b9e70f8ae70481))))) (q (q (q (q (w 0x38ae0d38d41117d 0x38de07f80f912d1 0x281a3c5c78b0c25 0x37ca71cc4fb06c2) (w 0x1a2a6ebc1b91bae 0x89271dc3c50786 0x9041508e231be2 0x253435f827d093e)) (q (w 0xadc34382f11402 0xbc2500c6a705ee 0x88c1398ad90182 0x7040ff8ddb043e) (w 0x260470e8aad03ca 0x37c646589d9137a 0x359259bc1bd166d 0x196c3074e2380f2))) (q (q (w 0x38fe2b588fa9c7b 0x8924f8c9f11a45 0x23ea720c29703ce 0x1c044ec4e438b66) (w 0x165469c84fa9c8b 0x391e02489689a73 0xfb25fac06d17e9 0x1bbc4ed4e4988ee)) (q (w 0x392e1fc8b548ddf 0x5d4726c36d1931 0x394616285ec9c9f 0x17bc2f680330589) (w 0x394e3838530858b 0x26ca72ac6971255 0xa7c5fa4e578d2e 0x34c06687fa97eb)))) (q (q (q (w 0x396e0b68a769cb3 0x277272ec0f11a71 0x165c72d4e5f8de6 0x398637d890c9cb7) (w 0x398e428834f11ed 0x26f24ddc0551375 0x2cb408a4e658d36 0x399e37689da965b)) (q (w 0x2cf25b9cb731a45 0x134c4174e6980b6 0x31f663e81149cd7 0x1cd2736c7af0865) (w 0x389c450423b8476 0x271c2ef82c49c4f 0x38fa737c98107f2 0xf6c2f94e3f8af2))) (q (q (w 0x70458d4e718c7e 0x111c24a841e9ce7 0x7b45004e758886 0x70c1f185f29cef) (w 0x39ee34b89d89cf3 0x1e2a73ec11f12d1 0x387c5644e7f83da 0x3a0633c85ee9593)) (q (w 0x28d62eb8a35075d 0xf02300cd1d0c01 0x73c16c4d1d9692 0x3e407f87fa9d07) (w 0x18ee3fa863a9d0b 0x39fa3fac39505f5 0x5ac0884e7f8d4e 0x16c1f984409d0f))))))) (q (q (q (q (q (q (w 0x68c0d2821e9d13 0x3a36351878a9d17 0x7b44a684390449 0x3a4638089b09d1f) (w 0x902749c7031285 0x2d1214ac29f052a 0x11144c0429f854e 0x16c1f984a7084e)) (q (w 0x1f8c08b8ab10baa 0x1f0c3e2873f13de 0x13d42e285330f92 0xd8c6fb47c389ca) (w 0x4b6097812c8f93 0x1a1c15b8e3d0481 0x4be3588e1f05f6 0x39da5a2c4af0865))) (q (q (w 0x1e44e94df7860e 0x39de0758e8693a7 0x2302743c1a31635 0xa0c1084ca99952) (w 0x73c1f98b469d2b 0x33525a3c60f0c1a 0x60457442ed85da 0x6760c0819c95d3)) (q (w 0x3a5e1f981cf1511 0x378274cc32b0581 0x58c6ad4de18776 0x184274dc0eb0b46) (w 0x2ddc1204e9d8cb2 0x3a8612b80b69d3f 0x240a425c0791095 0x9540e44ea38e0e)))) (q (q (q (w 0x3a9634f890c84ab 0x17ba753c55d10d1 0x17ba6c5c5eb1b16 0x184a754c3e3038e) (w 0x2c6c45d4eab80a6 0x68c0d488950c4e 0xa4c57c821e9d5b 0x177c3c481c1166e)) (q (w 0xf8c0e18da095f3 0x2ce41bf829c9d5f 0x2ce618482b103da 0x1ac417d81f31d3d) (w 0x28560788a149d3f 0x250a40bc8170581 0x3ac637d87030d22 0x19d274ec4071d39))) (q (q (w 0x387c74f4eb3852e 0x284614d8a109d3f 0x9026a3c6591a8d 0x5d442f4eb59156) (w 0x36ac12785ec9d6f 0x1b042b886d49b57 0x3aee13886749d73 0x9021c9c3930735)) (q (w 0x19fc361839b988e 0x3afe70f815c9d7b 0x32a2752c6fb1d49 0x387c75a4ca98cfe) (w 0x249a75ac6d50c8e 0x17408a4ec18f6a 0x3b0e0358ca280bb 0x7cc3fa4ec58306))))) (q (q (q (q (w 0x1ac0ba833e8feb 0x3b1e6db8734867f 0x160c262808b0905 0x1fd2322c64507b6) (w 0x152c27147f58d62 0xadc56083290196 0x152e0178bd48197 0xfc210bc271042d)) (q (w 0x147470743f18d5e 0x2f5617f8e249583 0x3a1a0c4c1891031 0x1ac462348198352) (w 0x36ce3568db2988f 0x1ea2608c5211821 0x1b346d447a98d5e 0x383e1848e2e9b53))) (q (q (w 0x10626f8c2ff1be1 0x76c4af44198cb6 0x257e6188af083b7 0x2be2578c18717e9) (w 0x9e420c4af98612 0x2fd60758e5a8833 0x309a712c3471d69 0xfcc21e4e2f80d6)) (q (w 0x1e1c39a4e5b878e 0x3ad60d28aac9d0f 0x1b52764c9f71c5d 0x2cdc1204ecb955a) (w 0x3896712867f0d86 0x45a766c4090881 0xbea767c17f00d2 0x390a768c6770d06)))) (q (q (q (w 0x19fc36a4e438b56 0x387c06582409da7 0x1fd44008aad1d7a 0x32e15885df0d62) (w 0x2d523facd0f0da9 0x3aea687c4e71cb6 0x387c1208ed104f2 0x1b5433f86c31002)) (q (w 0x3ae46578d0f0a9e 0x3a9437d88cb06aa 0x6744214e5b8c7a 0x343c3f584d10e7e) (w 0x396c434855d19ba 0x24a434d89bd0f86 0x2a7c44681830b2a 0x271a3e1c6fb1d62))) (q (q (w 0x1a6c4ef89bd0196 0x1ac08b873513de 0x139427a87c31302 0x16544948ea51196) (w 0x3ac454f888d0306 0x60c6ad80df0df6 0x165427284f50a66 0x3ac437d89db1362)) (q (w 0x108434d8df08197 0x1bec4778ea50d9a 0xd547538b548a67 0x26f40e08e1d1cde) (w 0x60c4ed84e50d36 0x14cc7528eb10df6 0x24a44d880cb11de 0x2b9a065c7010df6)))))) (q (q (q (q (q (w 0x3a42299ce1f171e 0x3ac44ed80f11a72 0x180a065c6fb0196 0x1f0e0eb82d51992) (w 0x442065c6ed0195 0x5fc5964ae782ea 0xc5c1174b2d80ce 0x45402d8440971f)) (q (w 0x177c3308cc09993 0x193c3978c948cc3 0x1344425472f86da 0x330646e88de9097) (w 0x2b2c473861911d1 0x239431089aa9597 0x343e34880ca99bb 0x2374660862511cd))) (q (q (w 0x23cc31089ca9983 0x189431588e69be3 0x19e434382f49cb7 0x3a9620783c09cdf) (w 0x3a9e4e086191395 0x1a4c4828619120d 0x292652489aa9d63 0x192c17d83610dc1)) (q (w 0x37c30986110d0e 0x284c55884fb07e6 0x3aee2ca86b113de 0x200a2fbc5f709f1) (w 0x186445f4ed581fe 0x18644bd48bf9176 0x187c4db4ed78c4a 0x2e1276bced712f2)))) (q (q (q (w 0x6940d488d30cae 0x5c00683c4970b 0x1b4c2f94ed98026 0x276a369ce1d0382) (w 0x1a744de4edb9626 0x3b7e37d890d1dbb 0x10a42158a251561 0x10942ea4a258b2a)) (q (w 0x1cfc4f787eb1562 0x165451281170e6a 0x3b86509895e944b 0x356a771c6fb1251) (w 0xf42804ee581ca 0x28f427c403d81de 0x3bc27d4a3d8f4a 0x1c044d44a3d947a))) (q (q (w 0x3fc07c88a69dcf 0x2a540188d8a9dd3 0x12a47604d8b87be 0x35b476286e11b2e) (w 0x1fac39a8a130b2a 0x60c03581170e7e 0x28be2ef8a2e9d83 0x3b12775cd0f1326)) (q (w 0x276c2ca8ec1112e 0x177c31e86ed1b56 0x298c0d68967139a 0x260403581170e6e) (w 0x362a44bc1831dd6 0x225c7484d8b8bbe 0x37fa44bcedf0df6 0x23ba6d5c56d0afa))))) (q (q (q (q (w 0x398444b8ec18df6 0x35ae2ca8d6a912f 0x3ac2ea82f90221 0xc45b04edf8b2e) (w 0x1bec44b8e929dd7 0x3bb634988f4912f 0x23f2777c69311ed 0x2aec6d488ff07be)) (q (w 0x343c778c68f0d26 0x3bce44b88670bea 0x33d277ac4271561 0x23fa67ac8971de6) (w 0x69417b4ef38d26 0x60c7774ef7834e 0x33d667a88970e06 0x33d46848693112d))) (q (q (w 0x16cc050815c912f 0x3be62ef8a9499eb 0x2840ae84970171 0x3bf634989029df7) (w 0x17d41838e2b1401 0x1544a64a0183da 0x15f447d4e2b9cfe 0x4bc4464e7f8ada)) (q (w 0x232c0f680df01d6 0x36bc59b83f31ac2 0x250c4de81830bbe 0x2cde44b869d0df6) (w 0x26c2139c2730481 0x398459b8d618df6 0x3bfe2548002966f 0x2c259bcb371dc5)))) (q (q (q (w 0x39b439d40b180e6 0x1c0c3808b369cdb 0x217c44d886c966f 0x3bc2771c54f0b02) (w 0x3bc668786b7144a 0x60c7788ebb1009 0x1bb434989031222 0x2d82778c1ed0bea)) (q (w 0x2cda780c5df0386 0x2cdc77788971de2 0x15d42bd885a9de3 0xf141e0894c8af7) (w 0x3bc63808ef09e07 0x3c1619783390edd 0xfcc32587d11561 0x244455d8daf0ff2))) (q (q (w 0xe9434989031ad6 0x225c77886f10e0a 0x1bc659b8eed166e 0x36dc39a8d351a11) (w 0x3c434988f706da 0x1f463498d4a8e0b 0x1c1638186f10e0a 0x35623fcc0cf114d)) (q (w 0x177c5a34897897a 0x1a7436e8ee70c96 0x1e3c4d888250d46 0x3c46628d3506da) (w 0x2d1e0788a74966f 0x3a3402a80511525 0x73c2ef8a8906c2 0x13ec2ed893b140e)))))))) (q (q (q (q (q (q (q (w 0x16540b688770d3a 0x13d459b89431272 0x3c408881610dae 0x370449c4a938842) (w 0x1cd44f989ef198a 0x1c1407887011526 0x1bac4da4a938de2 0x3c469a89b11a13)) (q (w 0x1c145498e669ad7 0xfec236842e9b5f 0x1d5c25581e10bae 0x16342c9876b14a6) (w 0xb0412283ae9d1b 0x3a3427d4ee78666 0x1dac3ab81e10076 0xee07882d30132))) (q (q (w 0x3b9c01d86ed13a9 0x3c416c85f50306 0x34246da836906c6 0x1ebc3cd87eb1b5e) (w 0x1cfc53189f313de 0x1cdc39a873b0e7a 0x2a4c38081ff1ad6 0x2a4c51186f10e0a)) (q (w 0x390a01dc7050d9a 0x133c2ee844707b2 0x22344c088430a52 0x2cdc37e857b1326) (w 0x39dc01d87051a1e 0x584089805b15ce 0x1bc4078811102fe 0x133c3808d6a899f)))) (q (q (q (w 0x399a267c6f10e0a 0x15ee39a89f3198a 0x1bc438280f1099e 0x33143668eda9527) (w 0x27cc54986eb01e2 0x1bc438284cf0e6a 0x3abc7528a88899f 0x1a742ed893b039e)) (q (w 0x16545a345db9142 0x2cec06785da9527 0x165454987350222 0x1c0449989391446) (w 0xec2678943126a 0x343c38280f10d9a 0x2a4c39a403b8de2 0xee381803a899f))) (q (q (w 0x34d439a8a931a95 0x1bfc38088f71206 0x1bc4078803b121a 0x362c76e403b8e0a) (w 0x1e3439e8e2f1302 0x176e4778d0f1326 0x3c42ed8cc50ddd 0x26c42bd8d348bb7)) (q (w 0x1bec07889430bb6 0x1c0c01d87050de2 0x15ee4f78dc08077 0x1c1473045db8e6a) (w 0x5c1df403b8076 0xfac1f284610026 0x1bc60f68eba8ddf 0x3c0a382c18312b1))))) (q (q (q (q (w 0xef427c4b3781f2 0x17c1fd838c9a13 0x35ae33386d487f7 0x35b45e183710295) (w 0xe2ca84a90006 0xfea02ec0ef00b9 0x3c46e0414b81de 0x36be5fe88049b17)) (q (w 0x17525aec59516b9 0x1ec451987c10006 0x2ac2001c5951862 0xd9c60a43bd877a) (w 0x374a3e0c3af0756 0x13ea6dac56d0afa 0x1e446144e618b3e 0x13e2614cd970baa))) (q (q (w 0x2ca30bc6e10c2e 0x12640094e8d8136 0x13642794ea588e2 0x1f8276dc56d1d5f) (w 0x38b439a4eed9c5a 0x572783c1171de3 0x27c77d81550a92 0x3bee34789208a93)) (q (w 0x2212784c68f1175 0x1a3c49d4f0b8d1e 0x3c3e0788ae89e1b 0x260248bc9f3122d) (w 0x45a788c84300d2 0x205c08b4e6d9cda 0x10ca789c335102f 0x1a4c4884adb95b6)))) (q (q (q (w 0x3c5e34788e69e2b 0x27c278cc1d713e1 0x36a4f8c1d707f2 0xfcc6914f1b8182) (w 0x5d40d98f129e3b 0x3c8623083c29e3f 0x3b1e1b58ec71ced 0x3c72791c9631325)) (q (w 0x73c39a861113de 0x3c760788b3d022a 0x27c26c1c5a31b05 0x5dc43149f18c46) (w 0x378e7828de29e4b 0x3c9e25585610bad 0xda4794c2850759 0x18438e4de39bc6))) (q (q (w 0x3b9401e844d0962 0x17546cb8791022e 0x5c4497403d8b2a 0x29ac1358f04925f) (w 0x1ed4258828d135e 0x2014536880f0f3a 0x12442004f2b82fa 0xb5455885fd04da)) (q (w 0x37041b680f50dc2 0xce465d40f58b2a 0x3114200c4b114a6 0x27bc50980f48923) (w 0x80c55540f593e6 0x312c07a88050d6e 0x124207ac59506da 0x28cc2ea8d970f22)))))) (q (q (q (q (q (w 0x30cc407880d0f3a 0x3ca2248c5951426 0xd8455c45fd86e2 0xa6c1204aab8ba2) (w 0x32ee0bb8a029563 0x3a524ebc9d71cc5 0x123444c4e6380b6 0x1e4462287b49d2b)) (q (w 0x20345098a331b2e 0x1adc1448927100a 0x3ca62ca8a6b12b2 0xea2796c6ed0e55) (w 0x27160be8a6b138a 0xea2535cef5022d 0x29ac2488371181e 0x1bb4479872b0baa))) (q (q (w 0x1e7447588db09ea 0x284c4f7880f0e7e 0x5f44068a33100a 0x45c00e81309deb) (w 0x159a00ec74b0e7e 0x674258476d8eda 0x365c2ea8c4514d6 0x3cbe2ca81770f22)) (q (w 0x3112798c7031e19 0x28cc4028f339426 0x165461c4f35901a 0x3ce661889d49e6f) (w 0x28cc2fe87911939 0x3cd419c879d1426 0x3ca44078805101a 0x3ca60be85950d6e)))) (q (q (q (w 0x27bc50987391e5d 0xdc420087950f32 0x12c41468c4b06ce 0x60c2ca87910baa) (w 0x194c3ba87fe8803 0x17f461086db09f6 0x1e7439f89ef1426 0x165420087eb0fc2)) (q (w 0x100679486210306 0x17546228487064d 0x284c4e743278b2a 0x165419387e113de) (w 0x3ca472d8400864f 0x24124e7c183064e 0x273c430869301ae 0x26e44ab86ed1382))) (q (q (w 0x273e3478f171e62 0xeba79dc0d70075 0x257c79ec3390512 0x284c40386b70c42) (w 0x1fac3f087e50f3a 0x11242ca817d1b2e 0x3d0604283ee9e7f 0x1ac41588ebd1d3d)) (q (w 0x2484442824301be 0x3d43ee895f09f6 0x2b2c72d862106aa 0x201c34986b7120a) (w 0x1f843f289ef1426 0x3cfc43081831b2e 0x27042ca89cf0892 0x22ec7988f170dda))))) (q (q (q (q (w 0x1c0c77740f58d1e 0x22ee2ca8e2c900f 0x19d422081ab1cc5 0x219c49983df17fe) (w 0x35b427c864b07e6 0x17542538f2f0fae 0x24fc2ca8f350ba2 0x1c0c31e8c2f1872)) (q (w 0x33cc07a8d0f0d9a 0x27bc40787650e7e 0x203451988051426 0x9bc36d49cf8d6e) (w 0x30843ba811084df 0x30be407873f1597 0x3cdc6cb4c39889a 0x1adc4068a33139e))) (q (q (w 0x21e449e49cf8d9a 0x18ac381863d1266 0x3d467989cf0c42 0x1c3e38787a090f3) (w 0x1c0c59d80d71ddd 0x74c32a487990f2 0x273e0d58cfa8cab 0x33ce2c685550ba1)) (q (w 0x365c79486ed1309 0x25f435b880d1466 0x3ce477a8c211dfe 0x284c407873f0dda) (w 0x28cc6cb85d519e6 0x20144f78d09101a 0x124c7954e5b8d6e 0x17ac79485df1396)))) (q (q (q (w 0x1bb431e8ef51e72 0x342472d842107be 0x27bc07a85d51b2e 0x33cc4028a1314da) (w 0x21e435b880d1466 0x11343ba81149cb7 0x2754793806b1842 0x1bb477a898512de)) (q (w 0x28cc679880f0e7e 0x398e2c98595101a 0x332261cc5931871 0x180a27bc3f309ee) (w 0x1ffc27b85ff0caa 0x15842eb84a7185e 0x17ac2ef89cb1872 0x18f477a896f13aa))) (q (q (w 0x29b4407873f0dda 0x20345198cf3100a 0x1adc73185930b2a 0x3d472d8e6307be) (w 0x184227bc8790d6e 0x277c3df88e903ea 0xbea32ac8df01aa 0x19e434385df042e)) (q (w 0xf7c2f586750882 0x37c1f980cf0caa 0x13ec27c83610c96 0x1f5c46b8bc31ada) (w 0x18f447983271b16 0x1b34475884f0dda 0x342450980f51a1e 0x23f210bc4a713de))))))) (q (q (q (q (q (q (w 0x219c42c869301ae 0xf7c58c84408cab 0x1cfc27c83f30caa 0x129c40289ef101e) (w 0x1adc4068a330baa 0x365c27b80f5042e 0x28cc2ea85d1100a 0x3cb210bc6b7101a)) (q (w 0x261227cc21709ea 0xc6a32ac59510ce 0x355406b832b0582 0x2ffc2f581ab0cfe) (w 0x18f4436865507be 0x203c39486cd0dda 0x85c27c85950d6e 0x152210bc0f509ee))) (q (q (w 0x60c10b431b8536 0x60c512421790f2 0x387c1668e6e89ef 0x23a417488d719fe) (w 0x17ac0e381c50bbe 0x13dc46f83df17fe 0x2a7c349887311aa 0x85c756887911e6)) (q (w 0x13de07a863d0dda 0x100679f83270801 0x252442c897d130a 0x218c4e1840089f3) (w 0x17ac2ef8df112b6 0x18ac31084f907be 0x85c43c84f70306 0x100607a863d0dda)))) (q (q (q (w 0x72227bcf3b174d 0x355406a80d706ae 0xf7c5ff85eb0cfe 0x3d431e840109ee) (w 0xdf437040f5842e 0xdf66078f04842f 0xf5a200c70311ed 0x13de219842d003e)) (q (w 0x216227cccd10d6d 0x13ea2a4c8fd01ae 0x1adc40289ef1e6e 0x201232ac6cd01e2) (w 0x34ca394c6b7168e 0x195435b880f0e7e 0x21e61ef84408cab 0xbfc1a98cbd1559))) (q (q (w 0x241a4adc6ad0562 0x303c4e24a258d26 0x1e7467984910f6a 0x27bc6848a13101e) (w 0x20345198d97100a 0x3892248c3270d6e 0x1b344828a191d66 0x35b4325868f1132)) (q (w 0x129c24888510fae 0x23d42e8854f0baa 0x1b346878a13064e 0x365c7168a9f10ea) (w 0x27bc684880d1466 0x1a4c48886b7100a 0x195407a86ed1e72 0x201c35b88051426))))) (q (q (q (q (w 0x203c39f8a6a938b 0x28cc2ea880513de 0x194a50cc6b7101a 0x1f5c5e18d6d06e2) (w 0x286451e803d0ffa 0x270c37689cb064e 0x17542e88d97138a 0x27bc5098a331a12)) (q (w 0x203c402880d0e7e 0x343c36688070d6e 0x16543e8403d8076 0x1954616403d807a) (w 0x3ac07988768ca7 0x1b3471382ff01be 0x1adc53a880481e7 0x24ec0e0821e8fa3))) (q (q (w 0x2ab470c81e50d1e 0x389c38182ff068a 0x387478649c58d9a 0x3d401e8703138a) (w 0x1c0c07949c58ca6 0x38b42488bcc81e7 0x284c79c8655125a 0x1bb44e286b7100a)) (q (w 0x3ad41784a19807a 0xcac382836114d2 0x38743ec4a3d85fe 0x19bc347822503d6) (w 0x2a4408b86d500b6 0x2abc24680d10372 0x1cfc17f80d9147a 0x28645a3c6b7101e)))) (q (q (q (w 0x17443e8854f01be 0x271435b880d1466 0x200a4e2c03d01ea 0x251c06c885701a2) (w 0x28663768ce1125a 0x256c38283611971 0x256e17f86ad0656 0x12340dc8af30f8d)) (q (w 0xbfc158895b155e 0x1f1e07c8ed4891b 0x6e422b8e1f1bdd 0x15f45578bf101a2) (w 0x1f1c5a38a3d0ada 0x234c49682ff01b2 0x165450c86ed19c2 0x195407a84f5138a))) (q (q (w 0x2be477d495b807a 0x248c44e803d01ea 0x12424e2c95b0caa 0x27bc407873f14d6) (w 0x203451985d5100a 0xf45e684918d6e 0x24b44e28913124a 0x24b24e2c6550dda)) (q (w 0x19544e285950dda 0x28f6381893c938b 0x2ce414e8e39128d 0x1bb40798a3d03da) (w 0xac407a82ff12b6 0x3ce01e86cd1c4e 0x2f5443184911395 0x1bb479c87d101be)))))) (q (q (q (q (q (w 0x124635b88051426 0x1adc407873f0919 0x256c24880f2891b 0x3d401e89c501ae) (w 0x272c3e38bd481e7 0x165450c848d19c2 0x13d44e280d901e6 0x256c01e865501ea)) (q (w 0xf40c18652807b 0x212c4ef893281e7 0x19b463d448d82c2 0x1fa46588a5515e2) (w 0x27bc24680d5019e 0x1adc2c082ab100a 0x228442a88771066 0x5dc0c180f50e06))) (q (q (w 0x123601e818102da 0xa7a248c595186d 0x20fc443834f0606 0x12442468f25127a) (w 0x60c0b080f50076 0x3cc01e818102da 0x212442b8a5a853f 0x3cc14f80d71676)) (q (w 0x3d401e817702da 0x23d41748910807b 0x289440386ed0d26 0xf7c5ff40f38076) (w 0xd3e3818932853f 0x316c0e08bff07be 0x187c30c848d81ea 0x34e44e04491807a)))) (q (q (q (w 0x2612329c0f10c32 0x7045ff83df05d2 0xf430f80f50ca6 0x194e07986ed0922) (w 0x370c48c81c1053d 0x3d42fa861f0ca6 0x1232329c0f3007a 0x4542ea868f0856)) (q (w 0x165454987350fc2 0x30b461a80f1007a 0x272a215c0f30dda 0x123607886ed1a72) (w 0x397434782ef1381 0x123607a848d0dda 0x248c34782ef1241 0x3d4329842b091a))) (q (q (w 0x17ec27f40f381e6 0x24ea215c9ef0f0e 0xf2246c93d0c32 0x13444e946539d62) (w 0x1c0c43b88330556 0x28f430f834f07be 0x13d4329816d0302 0x194e0b0803d01ea)) (q (w 0x3cc32984911479 0xec1778f308923 0x2182248c0f50922 0x60c24846538c4a) (w 0x1c0c24640f381e6 0x187c499448d807a 0x19563818491927a 0x19541ef86d3100d))))) (q (q (q (q (w 0x3cc01e80f5091a 0x29cc0688108891b 0x3b2a32acbd505fe 0x3af432a82970cde) (w 0xbcc38186ed14ba 0x1ac417f81ed0562 0x195407f8b368cab 0x1f8449985d10a9e)) (q (w 0x5dc2ca86f10c4a 0x2f5442a89471276 0x36406b8e270e06 0xf427a86cd0076) (w 0x3d4079848d0dda 0x1b4e177803a8cab 0x123607a848d0caa 0x37bc0388dd71c3d))) (q (q (w 0x36417f80d10fb2 0x3640f58c528cab 0x195470682f6900f 0x36417f8885100e) (w 0x3a9c54f868f0562 0x3b5c45f8abb0dda 0x1234079803d01ea 0x272c30f89848cab)) (q (w 0x241c30f88fc900f 0xf601e8693107f 0x19e4737821505f5 0x387c77482158d0e) (w 0x3c543498a9f10ea 0x19fc74c86d49097 0x17ac376884a90af 0xf7c73c8d3b17fe)))) (q (q (q (w 0x18f424680f3007a 0xf607a86551032 0x2ab470c81e5043d 0xbfc0e08e1d068a) (w 0x3d432a8819007a 0x123601d803d81e6 0x11c308866b0449 0xbfc5ea8f0300aa)) (q (w 0x3c2406c80d103da 0x3d4079803d091a 0xf607a803d0da6 0x3ce0d181a91529) (w 0x1c0407ac03d1a25 0x19561fc8b04891b 0x219a369c03d1df9 0x23944bb80d71d6e))) (q (q (w 0x212e369803d1942 0x203c39f8175022d 0x35c42f48858d6e 0xf46508885117f) (w 0x1c6c0728110910b 0xebc1b38c1512b7 0x1cfc3ce817512b2 0x22fc4e2c6b7101e)) (q (w 0x26b44a9888500c6 0xf46768ca111ca 0x18f41ef87f4910b 0x3d6442832b01ea) (w 0x2eac4d481ab053d 0x203c3b2803d07fa 0xa7e35b880514da 0x3d601e88e501ea))))))))) (q (q (q (q (q (q (q (q (w 0x17f44e2895b1e09 0x3d477181751842 0x1e7439f8a33053e 0x212c35b880f101a) (w 0x1bb46508ced0da6 0x26b44d588e519ba 0x3d6380803d12a6 0x2c5a14fc4a10171)) (q (w 0x12c21e43fd89b2 0xf465047f5888e 0x384c52086dc910b 0x203c3c780f106da) (w 0x229245fc8051426 0xbfc06c8def01a2 0x12dc261800c92a7 0x254c1ca8de892b7))) (q (q (w 0x1946464953916e 0xfe45e7823e938b 0x274e50b8bf2847f 0x22fc4418953123d) (w 0x240c37689b5153e 0xf444286b70d26 0x2ffc0e08efc910b 0x221430f897707be)) (q (w 0x384c35b4885807a 0x12343808884917f 0x86c22340f581ea 0xf438089aa910b) (w 0x58c08a403d81ea 0xdb46db495381d6 0x28665ab871a942f 0x1f62512c4790da9)))) (q (q (q (w 0xbbc3694a3d8d1e 0x1c0401e848d1096 0xf6246803d145e 0x3b72246c6fb1d25) (w 0x29b411f46d3807a 0x1943f0823f93de 0xfe455485d500be 0xa3c38c87729097)) (q (w 0x29060788e16945f 0x60c52ac06b1e0d 0x26c447789db0b2a 0xf424686fb0dda) (w 0x29ce2548c9c94d7 0xf453586fb138d 0x2bce1b38a5294d7 0x29ac57cc6fb1301))) (q (q (w 0x452535c701007a 0xfd47704b058bb6 0x18a42ea8aa90fc2 0x3b843f04b178b2a) (w 0x17f478283aa966f 0x1e441428a729673 0x8440d88f270baa 0x1e6c509875f1466)) (q (w 0x5f431487950f32 0x1ed44938b388363 0x12a42558b370f22 0x3cf40be8595162e) (w 0x284c0da800294e7 0x1e543cd81b113de 0x1ac0be85950c52 0x1ac58280e514e6))))) (q (q (q (q (w 0x17d406b886902fa 0x26044e6896714d6 0xf44ed88ef137a 0x1bb424686d3121a) (w 0xe37d803d1362 0x6c6479836d11ad 0x1b7a0dac7010005 0x1a344e846d386ea)) (q (w 0x29ce349890894d7 0x27543798a6b1399 0x2732582c9d50dda 0x14742884b178d1a) (w 0x1a5c4c74b3789ae 0x2d1e32c88089673 0x242459b8d7514ad 0x273434b8699131e))) (q (q (w 0x231438089d114d6 0x29ae492899f0d66 0x5ea37ec6fd1399 0x1a3c4c789b90dde) (w 0x2c5a37ec6fd0d22 0x16a437e89d10e0e 0x1bf64cf8a6b0b5a 0x1ef607e81050f79)) (q (w 0xd84444810305e9 0x29ae79c86dd0b3a 0x1bec4e887e71671 0x18bc5354b178602) (w 0x267a535c6d70d66 0xbbc4e14b17962e 0xbbe315861f11d6 0x15b43de8a3b0a2d)))) (q (q (q (w 0x22e406c8be70a3e 0x1ef626b86b3118a 0x17fc10689cf1385 0x146c17d83f3039e) (w 0x2224475810300d6 0x16741b082ff0c7a 0x3ce436e8a6b0b16 0x20143b28a6d1426)) (q (w 0x25f417786b7101e 0x263c4dc84d70f7a 0x1a34348868f13a2 0x1acc3178b17139a) (w 0x26b415886d7133e 0x2c1437e8a730f7b 0x1a644e848c5924a 0x23144e689090df6))) (q (q (w 0x249458286fd0f7a 0x11746f2841e8dfb 0x12c01284590a7e 0x13cc21e84470b12) (w 0x17cc0d486850cda 0xf7c77c8a951ce2 0x130c3328dd48f7b 0x29a462c231089e)) (q (w 0x19946ea84d10336 0x23142c484590a7e 0x33f40fd82fb14ba 0x30c27982310c82) (w 0x72400782b90182 0x1ef401880db1a62 0xf7c37986bf0622 0xc432081c8814f)))))) (q (q (q (q (q (w 0x29c33c8e810bd6 0x233420f40a787be 0x116429f85431162 0x30406284f30b12) (w 0x1dc02583c109b6 0x19b431f843d088e 0x150e079870707be 0x5c20f853f0a29)) (q (w 0x110c22384950986 0x36c10d800f0182 0x1a140e086bf09e6 0x33f42f585f30cf2) (w 0x150e1ef85431cf2 0x19e435f82cd014d 0xf7c38485eb0be6 0x26ca053c5430e0e))) (q (q (w 0x1ef634c85438e0e 0x902041c46f0105 0x1a644ca446f854a 0x6160c285d4935b) (w 0x145428b85bd0839 0x14245a4841a939f 0x183c30982f70cb2 0x183402b81f694d7)) (q (w 0x19f45bb4a738c1e 0x32c73d4b058cee 0x49e11e81268197 0x2c5e49a803d126d) (w 0x1ec408a874d0865 0x1d36407880d0e7e 0x1a2a1cec27d0739 0x20a20d3c1a70352)))) (q (q (q (w 0x20ca59cc17f02d6 0x5a659c887702d2 0xbea093c015024d 0x343c4804b4980ae) (w 0x1a744cd4b5791fe 0x2fce2028510979b 0x2fca616c6911345 0x237a5f9c5ad0a46)) (q (w 0x107241acb2f106a 0x374a617c4950026 0x1a447794c35898e 0x30e60358c6a986f) (w 0x1cfc08b801f09cd 0x7e3f187c50fd6 0xefa1fec56f07f9 0x117a273c10501fa))) (q (q (w 0x117e0c182890676 0x1f1626882a50175 0x3362629c6a31011 0x13ca62dcb9b00ae) (w 0x1132635c6ef0ae6 0xa1c2584c8d8aa6 0x32c613182d4850f 0x32e61e083c30a21)) (q (w 0x32f648e8d0f1235 0x2622668c691162d 0xcd46e74ced8e0e 0x33fe19b8dce99e7) (w 0x2aa2684c5971b89 0x1a641714d13895e 0x35b618086be9a73 0x14c4353869d11fe))))) (q (q (q (q (w 0x262c27a84210b8a 0x1d860bf87609b17 0x277a6c5cd8b19d9 0xa8470f4db78b3e) (w 0x11c46e34dc39b72 0x8ec5734dc5889e 0x343c01e89888477 0x375e0db88e29b8f)) (q (w 0x37960d281a90c25 0x37a645986af0816 0x37c62dd85b51ba5 0x3836480803d16ad) (w 0x233a70cc69d0fb1 0x443c54e258df6 0x22ba3c5c1a9034a 0x1a344674e278d22))) (q (q (w 0x396e0b889589c73 0x1692731c2471939 0xdb436e45a58e4a 0x6a40d185ec8e4b) (w 0x32941fb842c9cf3 0x6a40d18b9e9d27 0x15e62bc8d9c973f 0x1072638c58b18e1)) (q (w 0x151c6084d9d892a 0x1f6274cc6cb08b2 0x68c1af4e9f8d36 0x332c49341a98352) (w 0xdd61ba86dc86bf 0xd72753c5af0c11 0x8f41198e9501ae 0x40c29942339132)))) (q (q (q (w 0x3a5619b8d6686bb 0x3352756c51d09e5 0x14b42794eb18d46 0x3ad62d68d709d67) (w 0x3232765c5a91ae1 0x27ac3dd8d9707ea 0x131422047bb8b2e 0x19fc23b8a249dab)) (q (w 0xe240298b7888ef 0x307a029c2b105fa 0x1bc746426b84d6 0x307e40a86ce944b) (w 0x1a544ee4ee18f2e 0x2c760e08b1c9dc7 0x8fe032805f047d 0x2c764ed8b1d1221))) (q (q (w 0x43a774c6a316b5 0x33840758e2d0e6a 0x3b8a087c9a71122 0x714001c9c10006) (w 0x22b40bb810f1c3e 0x34406b880310da 0xfe478c892d158e 0x14ac4da88d30c46)) (q (w 0x26140358521134e 0x32ea087c8f30a5a 0x73c0fa892d15fa 0x3b8e3e382f695fb) (w 0x348c1f98a890005 0x24b465d873513de 0x1ac4da8afd1dc6 0x33f2001c8f3130a))))))) (q (q (q (q (q (q (w 0x18a44e08d0b0cce 0xb2443688030006 0x34406c84ef059a 0x261447981ab01ae) (w 0x269c29589b50a5a 0x157c2eb40038a42 0xc4e542c98956 0x78a001c10f1bb2)) (q (w 0x1eec2ea875b084a 0x27bc48b8aed0fd6 0xfec39a873b0e7e 0x1c244a38d7913d2) (w 0x25bc4ea86fb13ba 0x26d40b688f300d6 0xc4488ce101d6 0x26144da89a7021e))) (q (q (w 0x6ac296852b0a42 0x43e2088b468007 0x26121fdc2cd1221 0x376435f442593e2) (w 0x44439a89f31796 0x1d6e47989db01e2 0x24b23ddc7e7134d 0xc3dd875b149e)) (q (w 0x244458e82cf07f6 0x21b2001c99713b6 0x2444001817701ae 0xe4ed87b9132e) (w 0x7321fdc1751e25 0x2a6c4ed475b87be 0x13cc695875a8f77 0x1d6c1ef8d308eb7)))) (q (q (q (w 0x34ba3adc031039a 0x256c223496f8b6e 0x164c2548ad6949f 0x774743811495fb) (w 0x40440141dd80be 0x1eec0014b1d81f6 0x1acc02381068007 0x2fcc21f8b1d0182)) (q (w 0x28ec5f884b50a32 0x135c46986490ad2 0x37ac47944b58a3e 0x2614403862b0bbe) (w 0x23cc0e188029797 0x2f2e4c2862b1796 0x3c52743c68d13b9 0x261431588f30382))) (q (q (w 0x15f41dc8bf09dc7 0x22e434689dd1db6 0x1adc771851f07be 0x4425f8c003132e) (w 0x26860bb89a118c6 0x3444368803081a 0x26d4349891101ae 0x203439f8a33096a)) (q (w 0x147c0018bf1101e 0x265c01888b907be 0x8441c083b6896b 0x5d43b28891128e) (w 0x219c407816102c6 0xc0d588d317e2 0x2f2c25a898500d6 0xb3416788f310da))))) (q (q (q (q (w 0x7040e280d701a2 0x3c5400184b5132e 0x1ac64f43b78006 0x19405e8ae2896b) (w 0x10408a48d380be 0x3aac66a4bcb80be 0x1abc2088abe97e3 0xc1db8caa957f)) (q (w 0x2d40a880ba876f 0x103c037844082a3 0xf47434c6389a2 0xc4cb83b7134e) (w 0xede23283d68007 0x5e619e8179075d 0x1bba1ebc5a91a5d 0x19dc2a64c9f8b6e))) (q (q (w 0x135c1eb85a90186 0x37643e58c529957 0x17142a147cb8bbe 0x3c6c65580da9bb3) (w 0x13742b4851d1a56 0x3aae346890c9957 0x1dbe2fe8ccb0edd 0x3b8e22784590b11)) (q (w 0x28ee51d84050019 0x14fc24b84731ba5 0x30e661c85d4892f 0x12f626484bd1ba5) (w 0x174a777c6951209 0x132c1e94ef39572 0x12bc5988ece9deb 0x3bfe06f8c7c9dfb)))) (q (q (q (w 0x75408080fb1971 0x3c1e00380da83ab 0x30d2784c1d714f9 0x1a5c47f44bb8976) (w 0x2a860b58aa0986b 0x2342786c68d121d 0x40c47a4f13882e 0x3c962908c349e2b)) (q (w 0x322794c7091219 0x1a5c50e4f2b8d2a 0x25564aa86de943b 0x2852796c1231ba5) (w 0x38347864a158b2a 0x14542a3868a9e5f 0x1abc26b80c1018a 0x1abc08740c58bbe))) (q (q (w 0x151e31f8cfc821f 0x43c6e98f318dde 0x37ac78088a7018a 0x20fc31585df11aa) (w 0x125c21e4f3591fa 0x3c3279bcc130816 0x22e41dc8f3b9b6a 0x3c3279acabb1e6a)) (q (w 0x3cfe2778da99b52 0x147c47e861f0c4a 0x178c79f46259e6a 0x1bbc6d44f358bea) (w 0x17d42f18f35018a 0x3c044538f35821e 0x294a79fc5df1bd6 0x2c042184f43981e)))))) (q (q (q (q (q (w 0x20343b287b1041a 0xfcc03586b7101e 0x30fc5cd81cf11fa 0x17d42f189111aee) (w 0x178c6d44b018bbe 0x30343b54c3f8bea 0x23d41ba87a3048a 0x192c201820f041a)) (q (w 0x183424381cf03ea 0x1ac21887131712 0x229c47e8037082e 0x30fc1e383eb07be) (w 0x20343b28a130f62 0x242435b880f100a 0x177c35785f509ea 0x3cfc46a8b011e6a))) (q (q (w 0x35bc20e44038c4a 0x1c0c7864487997e 0x40c359851a8f47 0x19402f8ae29603) (w 0x30fe27c85d69713 0x20fc5db86af1011 0x240c0bb8c3e9013 0x30dc2c0857510a2)) (q (w 0x126424a84b71012 0x1266706854f094e 0x126624c8db5186d 0x20265cd8c5b0835) (w 0x30d224cc4991e19 0x243448180c90ad2 0x12ee48184bb0932 0x35be2ce83731de5)))) (q (q (q (w 0x33c62ca818319e1 0x1a9429084d70a21 0x36a63208cfc9aef 0x1fac39f871111a9) (w 0x3bce47e81830bae 0x175c3f0823f154d 0x70c1e2423f8306 0x17ac2f98def01f2)) (q (w 0x34ec3368e1f1592 0x21d411f861b120a 0x23e4483896513d6 0x1f844f788f51132) (w 0x7fc47e81830bae 0x13d429884eb1de6 0x23dc25d86bd0b8a 0x153c24c890d1e52))) (q (q (w 0x1bc4581423f894e 0x1f8447a8ef3047e 0x60c253854f0bae 0x243479488f70976) (w 0x108450e423f8932 0x2434064823f0d7b 0x25c0af423f8932 0x21d406f8361015a)) (q (w 0x26bc14680670a8a 0x20bc6e987dd19e2 0x1bcc26884b71222 0x1fac398879d092e) (w 0x2ed446a87e11426 0x175c23988f5047e 0x12ec0c184a70a9e 0x126479488f7121a))))) (q (q (q (q (w 0x126c09e8ee2812f 0x57c0578158815b 0x2b46e984d50a8a 0x24442ca86df06c2) (w 0x35e406f88750de6 0x11cc24b806b16ca 0x1fac39f85c50d9a 0x153c2eb87e11426)) (q (w 0x32425d8183094e 0x126479488f7121a 0x2ed448640ad91fa 0x25c05688d50932) (w 0x361a04bc8f5047e 0x2c0c2a785951586 0x23dc48684bb094e 0x25e04b84991e52))) (q (q (w 0x116424a8d770b09 0x3c5443a40ad88e6 0x5f46b78e4d015f 0x22c4428896d01be) (w 0x30d4064854f0ade 0x2b46e986f31222 0x23dc04b890108e6 0x1b3425384971e52)) (q (w 0x171424c890d0192 0xdcc37040978976 0x16f46e940ad8b3a 0x3ec453413d8b6e) (w 0x22e41dc8db4847f 0x1b34064890d1c1a 0x1b34064890d186e 0x16740b685d4892f)))) (q (q (q (w 0x126e2278d428933 0x23e1ee808f0905 0x32448684971575 0x9bc36f44978d9a) (w 0xd760c3835c84df 0x12ee2cc84a90b99 0x353a26ac07317d9 0x366446a4585882e)) (q (w 0x108441f8bb70c56 0x1cc65718c288b9b 0x284c1bb8bc31e85 0x1adc3828805048e) (w 0x16740b683731896 0x1adc6028804907f 0x7ac181822493d7 0x45c02d806b11aa))) (q (q (w 0x1cfc4f5837b11ea 0x243a4f5c6b7101e 0x5b44f54a1d8e06 0x20fc47b82ad0b3a) (w 0x173447c89090952 0x36f4417816d1b2e 0xbda2e6c4990b3a 0x27ae35982b901fa)) (q (w 0x2b0e4f58db9114d 0x2fd250ec5631439 0x1a947554bb78ab6 0x125c487851717db) (w 0x301626b851f081a 0x2fb624b8bed121d 0x33c65fe87350221 0x1a3479488f702d6)))))))) (q (q (q (q (q (q (q (w 0x321c47a8497121e 0x3014080887501be 0x350e26b88fd0a3e 0xf6421f809709e5) (w 0x35c46a189111be2 0x1034602804717da 0x2fb626b88fd0a3e 0x1fe22c8c59114a5)) (q (w 0x3bbc06447f981aa 0x3c6c29f8d2e980b 0x111c23e80250b12 0x2fb43fc8097014e) (w 0x1a9421088b907be 0x29e38380c90d9a 0x35d445880c10781 0x2ed446a447d9aee))) (q (q (w 0x45c522806b11ea 0x1fac3f0873f1426 0x3ca447b81830ba2 0x1fe47714d438d6a) (w 0x350c2c58d751822 0x1c1c48180c90d9a 0x153c60280a711fa 0x167455c8d689a9f)) (q (w 0x3840328c249ad3 0x367c0888117048e 0x1cfc3a88b911542 0x1fe441280370f3a) (w 0x154c1b988510dbe 0x4f46a188750ac6 0x13cc23e83e50b16 0x29c47e8d4f1a56)))) (q (q (q (w 0x226448488f9180a 0x240c0c180c909ae 0x1ad479488f70e0e 0x2a2424d83ee814f) (w 0x105c6c084210202 0x34ac3528bed0b0a 0x23f25c8c4d709e6 0x3c6c2b18c4f1a86)) (q (w 0x34ac5c887f910a2 0x240c06486d709ae 0x2e462c580a70e0e 0x13c46a18f3711f9) (w 0x240c2c58b910a9e 0x2ba053c0a70e0e 0x25b464c8e4d06e6 0x35d445887f901be))) (q (q (w 0x240c0c180c9014e 0x1ad479488f70e0e 0x2be080823e814f 0x3c3211fc59d1b25) (w 0x25b6053890d0afa 0x135c27983e51575 0x25b64b680a7121a 0x374c5c8c56f1629)) (q (w 0x4042898d950826 0x2fb42e68875027a 0x28cc4b684d70ff2 0x243431286b7101a) (w 0x3c7834c25814e 0x350e5e08b069933 0x121447e8f2700ca 0x242447c8dd31476))))) (q (q (q (q (w 0x3cea6a7c1771132 0x1acc47a8d4f08b2 0x37c28984d70a2a 0x3744407873f022e) (w 0x309442881770f22 0x189435b880d1466 0x35be4b680a7121a 0x35d62798bdf0a99)) (q (w 0x1acc47a8d4f1ade 0x226428985150cee 0x28cc3c8896d09ae 0x203c39f8117101a) (w 0x5dc6e880df0d6e 0x29c486862510a2 0x1cc26a7cc251932 0x38424b88fd00ca))) (q (q (w 0x4f43468875121e 0x45c01c8d4f0b16 0x309442881771ba2 0x203c406873f1466) (w 0x189448488f90d6e 0x125e4b680a7121a 0x1cc62d485ad1ba5 0x1824612c6b311e9)) (q (w 0x353e6e880df01d2 0x35be486862502c6 0x12f4050802b0f25 0x5840b9805b105e) (w 0x203c39f8dd10226 0x1eda25ec6250d6e 0x1a4417818d0056 0xae250849500b6)))) (q (q (q (w 0x45c0b0830f1b75 0x146425088fd0056 0x1cfc25e80df0a26 0x35bc43a86b7101e) (w 0x374c095890d0c4a 0x125c4818731014e 0x240c0958cab12da 0x5846a7402b892e)) (q (w 0x18940c485dd10ea 0x1a473541898aee 0x1adc40687b1086a 0x13cc1e38189094e) (w 0x21442bb87f917da 0x125c48187310056 0x29c486862512da 0x386c0ab402b89ae))) (q (q (w 0x40404d8af100b2 0xdb43824059830e 0x226402c87f8814f 0x28cc24c887500b3) (w 0x10d402d8c4d105e 0x1c4c46a842d07e6 0x240c35b880d0f62 0x148448686250a3a)) (q (w 0x626015851f11fa 0x3744793848f1a85 0x62442881770f22 0x1941f98b0111ea) (w 0x242447c8435085a 0x1ec428f88fd09ae 0x2034519849910ea 0x148448686250d6e)))))) (q (q (q (q (q (w 0x626015851d1206 0xa54187c1ed0441 0x10446e98a71024a 0x36c01881df120e) (w 0x243c05e88f51602 0x1d5c571882f1782 0x194211854f0ac6 0xe4667805b00d2)) (q (w 0x45c61f85d511aa 0x5dc4338dd11e4e 0x226448488f90256 0x1cfc28f88fd09ae) (w 0x21d44028a6d101e 0x1adc4068a330932 0x240c290890d0c4a 0x4960c4802b0a3a))) (q (q (w 0x26c2098f2d02ad 0x61c3fc80590202 0x23f402d8069105e 0x28cc24c88750a3e) (w 0x243431286b7101a 0xac28e89030a42 0x229a02cc12510a2 0xe0457880890162)) (q (w 0x2840ab815d023e 0xa9c33b8b911ba6 0xfcc47b882f0a36 0x5840c1818101be) (w 0x16408b81130866 0x147c47e84d71132 0x21d43d8880f0e7e 0x1adc4068a330932)))) (q (q (q (w 0x240c290890d0c4a 0x494428802b0a3a 0x284523815c80b3 0x2e444838dd303ae) (w 0x146c47a86770d5e 0x20bc0b080df1602 0x674433811307e6 0x16446a806b1886)) (q (w 0x126443a812510a2 0x1e3c28f88fd09ae 0x28cc3d8880f0e7e 0x147448186b7101a) (w 0xac290890d0c4a 0xe040448c6680b3 0x1294090839d0546 0x142c283815702ba))) (q (q (w 0x2c605081870d66 0x44c042805b0165 0x2be0c380df015e 0x8c092c3d308dd) (w 0x48420988a7010a 0x2bc0ab851b023e 0x135c44c80a10162 0x1adc407873f0dae)) (q (w 0xac290890d0c4a 0x2bc0ab40b1830e 0x26c3fc40af830e 0x2c46e98123015e) (w 0x189435b880f0e7e 0x20bc2538521121a 0x14744818059095e 0x2be015851f11fa))))) (q (q (q (q (w 0x229c20e802d061d 0x2ec05c809b0142 0x36fc097402d8556 0x229c20e80b183da) (w 0x62644c809b0142 0x3c144938c0f0759 0x4cc09885c70672 0x23dc0c480b50102)) (q (w 0x23d4580802d0316 0x2b8c5e080bd017e 0xe402d80650556 0x2c1c3da88d501be) (w 0x1e444338dd1022e 0x23e4057885102ee 0x1cfc3ce84d71212 0x2014509880f0e96))) (q (q (w 0x189435b880d1466 0x12ac2538521121a 0x164257882f0952 0x147c47e851d1206) (w 0x64414f402d8056 0x2b0c42881ed141e 0x1acc1818c290a36 0x19415388f515c6)) (q (w 0x3a401c80e100b6 0x45c47b88d501be 0x173441f88671ba2 0xb443a859d02da) (w 0x12ac25784a9105e 0x1cfc5198059094e 0x23e435b880f101a 0x147c47e84d71212)))) (q (q (q (w 0x243428e89030c4a 0x1352016c02b0a42 0x229c50e88510322 0x23d202cc2ab01fa) (w 0x235447b80591b4a 0x129c254883f105e 0x8fc6cb8cdb16ca 0x16740b685cd0932)) (q (w 0x1cfc3c7890911f2 0x1adc4068a33101e 0x36bc35b405981be 0x4c66678c28815f) (w 0x148448686251055 0x333c5c481338056 0x147c47e890911f2 0x118c015851d1206))) (q (q (w 0x189427c4189805a 0xa560158521121a 0x3845198b890261 0x21d435b8dd1101a) (w 0x147c47e890911f2 0x118c290890d0c4a 0x240c0bb8133005a 0x30a214fc02b0a3a)) (q (w 0x23e40c48b89052a 0x4cc28f88fd1212 0xac28e890302ee 0x23e414a81308313) (w 0x118c28f88fd1212 0x14744818177005a 0x77c48342a38056 0xac290890d0c4a))))))) (q (q (q (q (w 0x2c445342a787e6 0x23d458082a7082e 0x201406f80e314da 0xa8c3ab86b71ba2) (w 0x17c14f8189017a 0x5dc43388d50266 0x147c47e84d71132 0x243428e89030c4a)) (q (w 0x2aea058c02b0a42 0xac290890d0806 0x21d427c85cc8313 0x240c312851f11fa) (w 0xac290890d0a3a 0x61c2658e8c853f 0x62420e804b053e 0x22c227802b0a3e))) (q (q (w 0x62601680b110a2 0x4842658125016d 0x2264080809b02ae 0x21443fc81870116) (w 0x3092016c02d0162 0x1646e8851b01d2 0x23f426b887502da 0x147448186250a3e)) (q (w 0x6240158521121a 0x1a4099402d805a 0x23f4016882f0302 0xac28e89030a3e) (w 0x242441f8400805b 0x5b46cb84a911f2 0x162c14a8f0d0932 0x240c4868625005a)))) (w 0x148428f88fd0a3a 0x598056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139649050722388),(2,212945636025492529259076435972),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(13,1121523314164293729),(14,15975150601404246343685),(15,1589821251701178373),(17,7674638256168252850309),(21,7969961830872479948852),(22,8191322759756994568244),(29,139103724535895),(30,139102516093015),(31,86441664369572614550798343),(41,1148524020133961863),(44,7933059317380306862111),(46,1261055727171272711),(65,9887945740058032709636),(71,71334740861516989435453573),(73,108313439240333),(75,121510062096436),(76,1491011),(83,38387859353258005931458615),(86,14093884489946423107615),(87,4686017987456105111574),(98,69823915677937673894011027),(100,136901278269492),(101,136347495620693),(121,125908377215139),(122,9335088446317437706327),(123,153935319138323),(134,138553767673942),(135,127008962699471),(147,89620802142363),(150,708130115659372115451963482134),(151,69822218365786218780942486),(152,65803925514002631188444720421774032925),(155,703177749932507134316507275276),(158,8228216242956611608628),(161,7674638254518985408648),(162,1035950524204638342),(165,423386198627844103),(168,67405289081771194986889352),(178,11806208974138932191261),(180,105563720646689),(183,711654512695975969),(188,11806479192864883712017),(189,1139534415213011140),(194,12986944728737795022865),(199,9297884160865784561694),(206,153938137784337),(207,12987070831176628568093),(208,9076798001593970114583),(211,137455463973027),(212,15369609379),(214,1387144422915153961),(216,9371765736939972976680),(218,9335079439123485098071),(219,1026920227353051177),(228,810742502202318980),(229,7859218307238809895077),(230,1026919682362613892),(232,65289669010057028514799751),(234,609136322985817104540134269060),(237,13208337187765825708079),(238,3800358072195683106823),(239,886453928013460628651850924038),(240,10847144907794660253702),(241,6004321182859828938078344638955526),(251,819750800968704134),(252,4685968447312595968073),(253,1035923583082487942),(254,1035927981531652230),(256,4685968444013859799072),(258,8449581680390435315910),(265,4685968444013389815863),(266,8375677594009993519254),(267,14093884489946221633567),(277,139103724937380),(279,307041168527758110209454997532),(281,9298118385435709562932),(283,29319919527907518755242016),(285,3800421132488285593622),(287,1585336894333091871),(288,102266259734690),(293,269902968788186869195566759980),(298,851279296895164548),(309,108210667240147475707060256),(311,14094960859603549274190),(313,860289795288826018),(323,17614096561584327188257083269163917359),(325,144294679032498808326202026140991415001134),(329,869296994543542434),(330,13024369707068897091636),(334,8523251547150365376678),(343,1002816059063748984961822244868),(349,9335160511064274591891),(350,837769598330101906),(354,1031448573710500004),(356,12987070831176427577376),(366,3210048754887929675798),(369,136903425753172),(371,31435871654534059164729352),(372,4685936918815998222391),(374,4990064567660894311008860789604486),(375,76473007514629114463854665),(376,855785096552431766),(380,2892057),(386,69824827285535),(395,1720444882952626235),(397,42207532655818064186526380050776989832),(402,1108009767241474203),(403,572010484829118496),(415,2693517401725944012829),(419,1139514621251829917),(423,139101643276352),(428,864795044384989340),(429,1135012671898681500),(430,549710363957796167558068674705),(431,2576128492272046993798201755557932),(442,1720444884026351671),(443,1720444882952609823),(446,8195039304452594787686918367092765),(447,869299743725289634),(448,869299742987010207),(449,1148524020670759074),(451,623980117149097099099533393950),(452,1148524020133961878),(454,3468379737510031573000),(456,1148522920622260386),(457,1148522919883980959),(459,1400689310483095607),(461,74357461319977530706722978),(462,9372022455321329352886),(463,1144019871287656606),(465,8523368657784315240595),(468,1441205211435089968),(475,11953940565911451246596),(476,1031442526463713481),(478,1540300898059345987),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,2398324448454615752712),(487,12987070831177568526368),(489,7674633752569565028492),(490,12987070831177568362525),(491,9076811514592278274198),(502,954875284611965060),(503,1026932878649892996),(504,1071983720276877513),(509,292763115253374984),(510,1148538315798208669),(511,12027664488512367419398),(512,139100301033524),(524,72241213829253783685759111),(525,963883583378350214),(526,1035941177416278150),(527,1035945575865442438),(530,76774168810668620150923305),(533,124825465155388385798840342),(541,572008835561562167),(550,15053020595190753755202),(552,923326993851793540),(554,1720444884026400827),(555,932334193106534532),(557,4685909891719199383600),(558,986377388634980484),(559,309516445471616158100518895624),(560,119860593524899),(571,1139535514053419196),(574,9187478466036428456068),(576,1067447680156934276),(579,5172623584951930333818784113606856),(582,16979525696),(584,8486403099393105141824),(585,108211847831768195266109472),(588,1585336894332993567),(589,1144037465621373086),(593,131401304367238),(598,138553767657556),(600,262470492148165809933201719312),(601,262472305868950137102397882384),(602,89464348038160787999891492),(604,71939277553794800009076881),(605,12987079838376689000521),(608,1035947774888738918),(615,1265581320789745719),(625,981902380739747986),(627,7932987261437885997188),(635,6653432566578965862614287772098630),(638,1035941177416278159),(640,423386198426517526),(641,1855551772463710237),(649,999917878962077846),(652,1013428127551529110),(665,4503148070054836992469201363058833),(673,138555176222816),(675,127008962617540),(676,959376676624957468),(677,108313439338637),(700,68010268680581851062206621),(701,1860056471602651158),(706,8523368657784918950023),(707,5132068671078403787905528015323292),(712,17614238573113873849913672600012554271),(717,12986944721041146249247),(722,2150173131189928875084353894891550),(723,2555846082063747991168796903096350),(743,16913301589),(749,1265581320789745686),(752,15436906723),(756,1040457422434017446),(760,8449626711987856973988),(763,12618072903707244871767),(766,11806488200064071442464),(768,4685968447862754230310),(772,9076811516241478590614),(776,130857387475110),(778,5152348602382944499075917903282326),(779,63477573991950504935607605853692813374),(782,53198639737299335484866695),(786,7933059317379904643124),(792,609136019684333933426464112808),(793,14942159959821339664390),(794,1720480069539602523),(795,1480779323962796200058799742124041),(797,32947139744644019507281964),(802,9335083938325132976273),(804,8302007727800893153481),(809,8412417925680925843484),(810,99135754595085519187116073),(816,1148554809681158351),(818,1144045712428351662),(860,2535563670948496279326200072478766),(861,1720444883556900943),(862,8006792250479482961972),(869,1144052860663316666),(873,1720444882952609847),(881,138555311210687),(887,1031444175731146949),(888,124830114095224165166227543),(890,138550679355445),(894,7181353014),(898,4464580493529634553916),(903,1463706163987136516),(904,153936527171616),(905,12101532530700077006889),(906,9408947493956987871391),(907,614083549412826601206813065336),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,9187509997278986576008),(912,116560447381558),(913,29319587378409656904007692),(914,1720444884026400823),(915,23689691144),(916,544992735825420343),(917,9371909852130196578344),(919,4685936917165254303791),(921,1860056471401144375),(924,3449113),(926,3514649),(927,3547417),(929,3350811),(931,3416349),(933,3547421),(934,62644859323837023775130256417501741064),(935,423374102791970842),(936,3547423),(937,9076811514592278274246),(941,66498890031621680764616869),(943,3449129),(944,1441187618913329169),(946,3547433),(947,1769972931565568044),(948,14352044320389790793794),(949,1783483730447679532),(950,2515281262251981731506388558430236),(951,3568292112821534112498423335988793390680842272),(952,1842030525603495980),(954,1842020080779714564),(955,1176501089039917271056484411686916),(957,11252991316006586122306),(959,869298644079460514),(960,3449141),(962,8449437548707872874653),(963,227052842434582),(964,1031430430090764457),(965,1108012516289085603),(967,3547447),(968,12987079838376621506589),(974,3547457),(975,3252549),(977,106114952667188),(978,3318087),(979,3318109),(980,8523395679381877997718),(981,2810185),(982,3449161),(983,3481929),(984,3514697),(986,14942340130748496445506),(988,139654687866976),(989,139646433427509),(990,138555175993397),(991,756685010740740136),(992,1000352270494106844473351020576),(993,3837386676580274069545),(994,7416370328337436999816),(995,9371770235597569949822),(996,14905446628856175190060),(997,9187550532427632853094),(998,1441220604597764125),(1000,544992735825420310),(1002,4685909895569302077472),(1003,20605184100368234344513846969725632540),(1004,1026900988382969956),(1006,1720444882482896927),(1007,954843394345042004),(1011,136903627808952),(1012,864771401797632064),(1014,136904701575352),(1015,3449191),(1016,3481959),(1018,972891882211803271),(1019,33551602663459632861003820),(1020,959365687213604916),(1021,1134987379439861884),(1024,1139536614974202029),(1025,1143994578694602878),(1027,9371981927318366920809),(1028,9408879935014238273736),(1032,963850593599782998),(1033,819735405523927094),(1034,3416445),(1035,270245117116547080),(1036,16980418723),(1038,38387453479834795660148768),(1039,1035908187637710950),(1045,66527433064456),(1050,109962438246409),(1054,125353989939216),(1056,136903559970902),(1059,9371594577066536345673),(1061,141574580417182622171313540291119479586848),(1062,572010484359241759),(1067,93096623225802064879067172),(1075,66525352763424),(1079,11806488200064943783967),(1084,8449568166842304348296),(1085,711649014467035166),(1090,65289669010055928265121957),(1093,9076653868811761819798),(1097,9298059812248247607377),(1099,68010121088617062100770900),(1101,12987079838376689066049),(1103,1071983720276615343),(1105,1031441426817818788),(1106,1008886589873487968),(1107,810728206269186100),(1108,1134992872366907445),(1109,75564874335441879613825181),(1110,1121500773102297223),(1112,1121518367436087446),(1114,1013428127148531847),(1116,1031445275377049801),(1117,15237582618668124790857),(1118,13208413748962578186278),(1119,544992735355519031),(1120,1121527164602957921),(1121,1121523315238314168),(1122,9371981930072179581093),(1123,1585335794821480477),(1124,9187518998432538239112),(1126,9224493560170953719986),(1128,7969961830873688367239),(1129,1788009871070216201),(1134,1026930674324283433),(1142,12986944723789992796192),(1149,1117012568181407864),(1157,262474118076930293647676858374),(1162,11806353092076257116189),(1163,1860034479222349855),(1171,14905541226988472623148),(1175,12986944727638753157151),(1176,1040455772025577638),(1184,1396207697866973206),(1190,1040455772025577641),(1192,238048428613654),(1193,1261055726500159496),(1194,572008833883758614),(1196,4464580475937247166496),(1197,119860794826885),(1198,1013428676904665224),(1199,115457101705610652683870252),(1200,75264155684704446714396840),(1201,15302557817),(1202,8486403092793753395252),(1204,1116972980930379896),(1207,9076784491345179041942),(1208,138553766936697),(1215,2251609936497483573855380341899308),(1224,954875284611965065),(1232,7140101492197315066657436410322973),(1238,138552692867125),(1239,11806353092076256960529),(1245,8191250673024489439367),(1250,12101532542244949114885),(1255,4990042280206309504225031536951430),(1257,14130701413602044862537),(1259,1139514613868953628),(1263,1540287703718486089),(1264,5132068674705623946038599567777845),(1265,436900847075721224),(1266,9076653869361651949718),(1267,1720444882952577055),(1268,436896997308620808),(1269,968375087236694163),(1270,9408812373322977894601),(1271,3383639),(1272,463918595274367017),(1273,3383607),(1274,2547993),(1275,154485544902678),(1276,34088551710742),(1277,572010482681298975),(1278,2629913),(1279,7932928714643804070023),(1280,9187518997881305768086),(1281,153937466810400),(1282,154487222747191),(1283,188574767759422),(1284,4685765758937125347336),(1285,10920940906132697063462),(1286,16913301625),(1287,1035941177416278183),(1288,7674633752569565028488),(1289,3383679),(1290,572010484828979255),(1291,1860056470931382327),(1292,122414069741461540117299206),(1293,1067469668241670228),(1294,7121253913717369110557),(1295,8006751685094735937600),(1296,4685968444011913281567),(1297,69277555032128),(1298,62871558931741709610090631),(1299,35738288988177),(1300,38387453493361538668937248),(1301,9408668240540568117398),(1302,139103590695108),(1303,32038674262801896899411984),(1304,3579091739247999762464),(1305,3514721),(1306,29319845686888028388589600),(1307,1445708813008764960),(1308,8523368657784919367830),(1309,8043748802220925706402),(1310,1026900988382969977),(1311,9408668240540769443990),(1312,4685909891719535009847),(1313,8191327264457543114887),(1314,1720444882952658999),(1316,8486529217774857560160),(1317,11474167580812160262173),(1318,136905774579798),(1319,8043753304170949574789),(1320,9076820505846399418518),(1321,262470492037476332793191841836),(1322,3800452665382795550752),(1323,959376134184910982),(1324,7933005284632488460420),(1325,117110136160284),(1326,1144019871287582878),(1327,972890232944377992),(1328,105015844151461),(1329,3416373),(1330,74356907868128918866485383),(1331,1071983718196240553),(1332,7010591510958125162646),(1333,4990044759108776365953658354286758),(1334,3383655),(1335,950360688727212182),(1337,74357719596934550942761128),(1338,227055460081686),(1339,3579091739247999451158),(1340,7932928714643804045462),(1341,62870636653085369849487502),(1342,4685765761687045324832),(1343,125357748363336),(1344,136903559987286),(1345,136902620446792),(1346,972891882211819653),(1347,792356888670508195455361802272),(1348,1121523316177813670),(1349,136903425769556),(1350,1396185707835744294),(1351,9408965508355497320607),(1352,626473526762809314453939830934),(1353,1860056471602651191),(1354,1031448573777617060),(1355,9076816018191502762162),(1356,9298023809294114586780),(1357,16711139381),(1358,3449175),(1359,69824827367455),(1360,1441221704109391903),(1361,11806488217657465503775),(1362,257520848090832965900827885576),(1363,257520848017045989606123896840),(1364,257520848090832965900962103304),(1365,7047228246642347704352),(1366,1139514621721690274),(1367,846777897297813668),(1368,837766849014022289),(1369,6789194545579271790725),(1370,1139531116677685405),(1371,11806488200064608370720),(1372,194072325898302),(1373,15302295673),(1374,5152281742740121736583994464714894),(1375,8523409190731657134287),(1376,1139534415213011077),(1378,3514711),(1379,1121499673590669445),(1380,75262384554053699334561942),(1381,15090697708023262289952),(1382,9335160511064878760114),(1383,1589806406750928928),(1384,29319919527907518889558048),(1385,125909249663172),(1386,1544788004811014176),(1387,29319919505397767626555414),(1388,74960817064825511073480744),(1389,31435023117833409923301384),(1390,9076838540037124972679),(1391,972895730301067411),(1392,1585381974309830688),(1393,1787965337157812228),(1394,7674633752568625479820),(1395,153935990202390),(1396,1261061224729329681),(1397,9076816018191838306482),(1398,3481897),(1399,139653278580861),(1401,21103644591356310488466182758950354988),(1402,7564052382712339865754),(1403,238048428613670),(1404,139101643669576),(1405,9150553435095270719608),(1406,29319661214948090383171606),(1407,1860056472475123774),(1408,8191322758108935544991),(1409,136901278285876),(1410,9113547359708362563741),(1411,14610298737421724516418),(1412,869298644079460476),(1413,851279847053607069),(1414,74356059178275094828253334),(1415,1771072099553976254472),(1416,139654687867004),(1417,16711139452),(1418,75566055071195379098968221),(1419,9335016377178527531072),(1420,18791604256),(1421,139103590695076),(1422,9371914350785645805694),(1423,69825498374175),(1424,7674624745369370738828),(1425,71333560125763489279221905),(1426,22079078408),(1427,138555176222784),(1428,1860056469454905382),(1429,1121499673590669476),(1430,2398355979150169391121),(1431,92368641007625),(1432,1265564827779727392),(1433,436899746758787080),(1434,1121500773102297238),(1435,9076811516241478590662),(1436,86871082803233),(1437,105563586043937),(1438,2287643984012358369288),(1439,436895897662758934),(1440,136904500215892),(1441,12986944728738130296861),(1442,99135754568056224639754248),(1443,1108012517295775942),(1444,74356280566225577106915463),(1445,59847953106111429574983815),(1446,77078245480485829578571935),(1447,1261038134985228295),(1448,21542207510),(1449,1396151622304055327),(1450,4685909894469454970912),(1451,1139528367697461300),(1452,1860056471602651206),(1453,1121531561441304760),(1454,15200689127221835259936),(1455,136900472979496),(1456,1031448573777313925),(1457,614075085788296581294037450872),(1458,1261048030589878294),(1459,138555175731253),(1460,67102504256071074493677710),(1461,125358553669716),(1462,314470321470415540720478142508),(1463,27649114120),(1464,138553766936629),(1465,31435281372250444273213448),(1466,123314344747336099095494722),(1467,75564874335441879278280861),(1468,9408708773487305965734),(1469,1035937873579024425),(1470,138552693194873),(1471,16913170553),(1472,1108012517093875847),(1473,1022420481855627428),(1474,15503483006),(1475,8302021240249378193558),(1476,1787969188669833225),(1477,74355727132375417770549383),(1478,8523224525002509566087),(1479,63473212971790566438557358302467293212),(1481,74356907868128919269482655),(1482,9298023808193663434908),(1483,9076874545743393079471),(1484,9076626847213997645974),(1485,140203236565190),(1486,8523251547150365401238),(1487,139103590449315),(1488,77075810226509984157679766),(1489,38388006954232195318456352),(1490,6494006103054195196039),(1491,1035937876733272169),(1492,14228357255),(1493,10920940922624901677063),(1494,9298194926832661831741),(1495,9298059818841827450941),(1496,1130533264211607716),(1497,1720444882482872351),(1498,136903694672041),(1499,563003285574426655),(1500,4361173682034490242070852326752391),(1501,846777897163571333),(1502,414377899525931016),(1503,436895897662758920),(1504,1787965339640979460),(1505,1720444883154198590),(1506,7822234725106060394580),(1507,4685720713594600153096),(1508,12986944727088862855199),(1509,1261048030455660551),(1510,125358687567925),(1511,1540287703248609299),(1512,4685909893919564873760),(1513,170428463505427),(1514,1040432131384615062),(1515,12987079838376621940768),(1516,153933775626259),(1517,869298094457921700),(1518,77078171589914098054824056),(1519,896324638614970502),(1520,13208337187766832390185),(1521,14093884489946423025695),(1522,9335169515514481582200),(1523,1139528917520589001),(1524,9150589481488032718968),(1525,981897982156210240),(1527,963857187447693335),(1528,74357461319984127709347991),(1529,9076811512392852299977),(1530,53332488675359),(1531,9076667383459068944534),(1532,14647975838707683164191),(1533,170432825581599),(1534,1860056469454905366),(1535,139103590449316),(1536,3137817),(1537,115758115495227372037423126),(1538,136904499953716),(1539,9408965508355497582782),(1540,5030552625516973389041000359534712),(1541,9150553421901131186296),(1542,210015244132399),(1543,1720444882952527919),(1544,75264118773201901591314632),(1545,1040453574143418569),(1546,14905446628855839596585),(1547,616566079173800146065191190732),(1548,1139542110049312935),(1549,9298127387684947132540),(1550,8228216236355917185054),(1551,1878069771338743868),(1552,153934379614213),(1553,18858582120),(1555,153937466810376),(1556,65803925514002631188525785215066701853),(1557,1139516820879220900),(1558,136353803845717),(1559,8486484173537817460935),(1560,210015244607582),(1561,1720444882952659003),(1562,116560313163828),(1563,14228553849),(1564,29319919473868719998107670),(1565,1071986467176579217),(1566,188022797295635),(1567,4464580493531446640672),(1568,75264044833085625088704680),(1570,14094897809208430420000),(1571,127008761110703),(1572,108312969494662),(1573,4685896368825487982624),(1574,12101532540045925842961),(1575,1040449725718405270),(1576,819754643621330972),(1577,1121527164602982598),(1578,76471568700152851159310493),(1579,7932969250889076744342),(1580,9298118379385845235836),(1581,140203236565127),(1582,19932323944),(1583,66525352976425),(1584,74356870862035935812698271),(1585,1040442027995701383),(1586,1720444883154100286),(1587,7637744768021773295756),(1588,1040449725315408017),(1589,567044548113810799563835556045),(1590,170428664832031),(1591,7969930299079226695815),(1592,9076770979996205047879),(1593,981902380337037398),(1594,125358687854678),(1595,176480139853886),(1596,257520847316002154761960103974),(1597,76473265944715673285705885),(1598,31435023117832310411673608),(1599,9408947493957323702462),(1600,9150287690829337731133),(1601,136354743689336),(1602,138555109081189),(1603,7969961829224622252167),(1604,136352394887288),(1605,1724914395572043808),(1606,1010196854899879905402200621122),(1607,9076798001594171441302),(1608,140204376555640),(1609,292768064666337288),(1610,1396172513696210991),(1611,4685896368825488080928),(1612,12080873607),(1613,38386863053418398291853341),(1614,519972560299795235629690440237428496515116),(1615,69219231389185426411004063),(1616,16979329088),(1617,436900846270414856),(1618,1612345848116158543),(1619,1945608371512672288),(1620,115461677160245397711233118),(1622,138555109965948),(1623,1117012568382709880),(1624,1396149973036703791),(1625,68916741666351189388239046),(1626,138553766740053),(1627,1135032460221923460),(1628,609133602681357510002217107588),(1629,1261061227816607773),(1630,1139528367697477686),(1631,1148538315999994054),(1632,1026930677478531177),(1633,5132058759699407531524040141357188),(1634,1396185707835744278),(1635,4685909879624235745311),(1636,84632482123891095309123606),(1637,122408425186410819356295234),(1638,1265545583842869270),(1639,119688342092277903713206338),(1640,1139528366354800704),(1641,1589840494832894014),(1642,74357461319984127709347974),(1643,1747456585514975276),(1644,140203236565158),(1645,1585320401457192977),(1646,8486511172590022500448),(1647,828762947890700311),(1648,1144031963700273247),(1649,972888033719361671),(1650,125907840303268),(1651,9297915671219567656989),(1652,7342659926432953843847),(1653,4990042280206309504225034221305990),(1654,136903425523796),(1655,138555109965944),(1656,571992890495205398),(1657,4685909879623765975069),(1658,68009715161141307633746065),(1659,125909249466541),(1660,9297861653862831333392),(1661,129757876101284),(1662,129757876101316),(1663,4686035998006323879967),(1664,9076770979996407218326),(1665,7859128219300793450536),(1666,959366237707616296),(1667,12618036868861838041110),(1668,38386973832966430800470038),(1669,1121527164602982497),(1670,17614238560735380151456110419145769004),(1671,16979255381),(1672,9187518998432739565764),(1673,257520848090801439051752808456),(1674,1121531561575522488),(1675,8449622216635707965641),(1676,227054990180374),(1677,136354744500320),(1678,609126650177158998776142250116),(1679,138553498476640),(1680,4612122917624860639254),(1681,188022327394359),(1682,9224480049372071608498),(1683,59485103004315633721503244860258795536),(1684,62871706577752443885592712),(1685,990910679573217413),(1686,8449581673792559939720),(1687,9076798003793396162710),(1688,8449559153044570308740),(1689,1261061227816689719),(1690,153938137980950),(1691,1445708812404686877),(1692,136903425425461),(1693,125907236135081),(1694,7932955736241568268438),(1695,999917878961578119),(1696,8523224525002509721750),(1698,131407009300644),(1699,1108012517094449353),(1700,1148544913740783817),(1701,139100301541428),(1702,8523368657784315347080),(1704,125909249400996),(1705,1031448574046150820),(1706,9335178530960543547549),(1707,1062975420436652196),(1708,981901280825409620),(1709,51682885238806),(1710,9076770979996205965462),(1711,138552827387990),(1712,139103254282336),(1713,38386973864503722820165663),(1714,828755251309977736),(1715,2398355985748178763798),(1716,4685909894467978510367),(1717,1139548160719028412),(1718,1121531561642483893),(1720,9076798002144061571207),(1721,8191327264457945768071),(1722,41542878107970445643222130851709206662),(1723,1121518367436087494),(1725,75264155698215245596508328),(1726,74357461301979076927676551),(1727,69219342056134121580953732),(1728,9076770979996205637767),(1729,4685864846377076645896),(1730,140204444541154),(1732,72241804197143180798927044),(1733,75264044941172009836642377),(1734,74357129229057803783684231),(1735,972891332455989384),(1736,27649843304),(1738,1130525566757953671),(1739,1585320401457225760),(1740,1040457422433755271),(1741,140203236311206),(1742,1035942826683719814),(1743,1441221704109490207),(1744,127008962543780),(1745,8523368653936427344068),(1747,7563957791726800871560),(1748,127008962543789),(1749,9335047913926496157736),(1750,9298172442926567202940),(1752,981889732597473426),(1753,77078245444448234050519202),(1755,12618144960200965808201),(1756,828759099802173573),(1760,1540300898059345942),(1761,472948712346987068538561486981),(1762,76775497444672370961154222),(1763,1139533859148005463),(1764,1121496924677128255),(1765,1720444884026662999),(1766,29058400278),(1767,572010483352567839),(1768,66527433064470),(1769,981897982156111924),(1770,130855843766437),(1771,8412679167448890220630),(1772,138555177050236),(1773,828761848581243013),(1774,3800466176181677662239),(1775,1008926177124515936),(1776,262470492295739760873408970758),(1777,1000352269719158940293994381341),(1778,135255433986211),(1779,86871887847441),(1780,127007083225174),(1781,1040455773166313607),(1782,1648378493358686257),(1783,7010591510957722427527),(1785,1112492474403037348),(1786,1108016365720846471),(1787,75264155630643656852258966),(1788,1135026966690889852),(1789,58337644489923968843964578),(1790,125909249401001),(1791,981897982156013608),(1792,136903627710648),(1793,609136019573626447386241253544),(1794,14905446628856040955950),(1795,227054990057510),(1796,116561924391109),(1797,6198808639032118452264),(1799,8449478080004202184840),(1800,702640711069343772),(1801,207263780880439),(1802,1040457421158785193),(1803,38386973832966430800666646),(1804,1026900988382969909),(1806,1031427681043259561),(1807,860288145685758111),(1808,972895730502082695),(1809,905324691513983121),(1810,16711442556),(1811,14228414585),(1812,15089914069593136472110),(1813,616563963369094323335022846103),(1814,1860043277261791305),(1815,1261055729318944809),(1816,8264965591174996852832),(1817,6789226074075533926550),(1818,153938137980936),(1819,9150409306713055330424),(1820,16912769145),(1821,75566940325728392431321220),(1822,1108012517094187174),(1823,9150598491985956544632),(1824,828758550046113927),(1825,9150598493085333971064),(1826,136354542354552),(1827,9150337241971252297848),(1828,995412079304810628),(1829,38387195238943407693439008),(1830,4685765761687045275670),(1831,4685765761687045251094),(1832,69219342056131922356371588),(1833,1121515618589901000),(1834,138550679609398),(1835,138553498271829),(1836,1135006622436868220),(1837,36573843402994766265679903),(1838,572010484829003831),(1839,138555176239228),(1840,1540300897656692758),(1841,4259615213975922570278424086425014244458504238),(1842,136354743648341),(1843,139104864944248),(1844,5054687129612434276374),(1846,3837283095438648672264),(1847,1022421581367271574),(1848,125907840344228),(1849,1139536614974202025),(1850,69521204585161854402232454),(1851,153937466892319),(1852,15839568035),(1853,138555109081173),(1854,74959267587872811111186552),(1855,9335169515514951745656),(1856,135805055565988),(1857,170435509936150),(1858,9297983259302731743356),(1859,139654889193593),(1860,936859236565573641),(1861,101166882300067),(1862,62870046294216368882516103),(1863,571996610465446166234165280937),(1864,139104864895072),(1865,108210962388052655999623236),(1866,37781330218940160975044630),(1867,1121523316176773159),(1868,5152356036976606814653965145800890),(1869,69824827088925),(1870,127007486189734),(1871,1026900988382969941),(1872,62870636653088118829883534),(1873,136901278040116),(1874,1076480171736342663),(1875,9408947486809692741782),(1876,1031448572972146821),(1878,8302025743299115630788),(1879,990912329042010308),(1880,75264155684695099590377606),(1881,9187469457737461080260),(1882,74357239914028594649227399),(1883,1008892084880941089),(1884,1139540462795194525),(1885,124830114095222515898785879),(1886,76473819464162811703558306),(1887,549700692145365843807275499662),(1888,139099496185896),(1889,3579091732649990234144),(1890,3579091732649990430761),(1891,47833118335007),(1892,3210062265686811811862),(1893,74357239927539943622721671),(1894,7674777890300112208007),(1895,153936527368209),(1896,1130507972356915350),(1897,1139540463332327612),(1898,7564070402610823307400),(1899,1035953272043544681),(1900,124809201172684),(1901,1139531116745236676),(1902,136354743648309),(1903,436896997979717663),(1904,1445724207111176252),(1905,1135030266232430748),(1906,51682885238803),(1907,11807303351597028188192),(1908,1121523315104096440),(1909,125909249728645),(1910,1589827299619561545),(1912,1265568126448885833),(1914,7563953288127307718796),(1915,1107986675685154966),(1916,1040457422299799716),(1917,125356540370998),(1918,3579082721601907851281),(1919,45640786973547689859612680),(1920,1040457422299537541),(1921,69822218352273219801628804),(1922,14905446628856040898589),(1924,38387195094810625283792928),(1925,125354929758238),(1926,138550545686580),(1927,10330613578273650974737),(1928,1117002668415320073),(1929,8523368657785120546951),(1931,125355600846888),(1932,3837386685926659776553),(1933,98966516719748),(1934,71939609054679745840807944),(1935,3726535066004918345736),(1936,65894242622850078675615876),(1937,136354744402004),(1938,9187455948036076707892),(1939,12986944719391476154397),(1940,106114952658996),(1941,136901278081076),(1943,117659824758836),(1944,8523427206229543993549),(1945,15238595941778422620192),(1948,210023767433310),(1950,11806208965891655467037),(1952,68916298890444174362026125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe4058c09b016d 0x2874428808b024b 0x398a099c2ad0316 0xea45e186e104da) (w 0x23dc1b680a71652 0x242447c88f50266 0x284c407879d0b16 0x118c48686b7100a)) (q (w 0x1f5c3da837c8267 0x2f0c625868d0e0a 0x172c35b88051426 0xcec78287d68313) (w 0x8542f5429f8f6a 0x190c55d86ef0be6 0x305446a868d121e 0x1ed464e829f075e))) (q (q (w 0x16f42db880f0f3a 0x20bc25381330b96 0x20145098c3319b6 0x6241b883610d6e) (w 0x21d409e84630952 0x23f4282829500b2 0x1894016858b0a3e 0x1484486851d1206)) (q (w 0x23e448484e50056 0x13bc241413391ee 0x2144487808b0c86 0x6262a787910aa6) (w 0x172c0c487a30265 0x162c14a8cdb105e 0x21d409e8521121a 0x240c253802d00b2)))) (q (q (q (w 0xac28f88fd0a3a 0x60c200890e8267 0x240c09985d10d1a 0xac290890d0a3a) (w 0x4ce01682950b16 0x22c26582ad0249 0x60c0bb88f710a2 0x4f409985d502c2)) (q (w 0x336c417805910ea 0x240c016858b052a 0xac28f851d11fa 0x1adc4a8880e8057) (w 0x1484695847c805b 0x64c2ee405989ae 0x4ce254859a824b 0x313a09ec36d135d))) (q (q (w 0xfb20c4c3e109ce 0x9ca017c02f08f6 0x8740c9c31d04a2 0x7b417f8dda843b) (w 0xa562628a2484e7 0x44a14fc62b0d6d 0x40c6a042a3906a 0xc0e3808988854f)) (q (w 0x21e1f380870905 0xc3e358840f15b9 0xbea1bec4e1152d 0x1ac40f9889f04fa) (w 0x11e46a3801687cf 0xb3416285ef0bda 0xc8c06880c1173a 0x1ac4063868b0d92))))) (q (q (q (q (w 0x216a063c2b10bbe 0x902200c935067a 0x542ef81f319ee 0xb346a84403818e) (w 0x3041f382f70482 0x100c06380150562 0x264a063c6b10bbe 0x1a5c3fd44038d2e)) (q (w 0x100a21ac7df0847 0x3aa4162446f8d1a 0x39242f5447b838e 0x2ab431e8ebd1ad6) (w 0x24c4307805507ce 0xac4358830f03ea 0x2042247c5df1002 0x31c24787df1a1e))) (q (q (w 0x125e0d1822a891f 0x1f7a25ec68d12d1 0x125c46744d58d2e 0x177c23d848e892f) (w 0x7d423d83c0891f 0x1ac4307860d034a 0xefa23dc0c70bbe 0x17bc01982c5061e)) (q (w 0x138606385df038a 0xfb427cc6670bd5 0xc8c34584e308a6 0x7d4498805505f6) (w 0xac42ef86b1061e 0x31c21a847b018e 0x10d62708241091e 0x177c21a81c71a89)))) (q (q (q (w 0x3aa420d443588f6 0xf9c49880550782 0x177c21a81f30cc6 0xf9e23d80c70562) (w 0x11ec1f381a31a89 0x3cc3c543e78bbe 0x1bbc5698012886b 0xbec191868b09b2)) (q (w 0xac4305841b00aa 0x177c6238cf70482 0x196435883e7086a 0x17bc5b083be88f7) (w 0x123c62484f8891f 0x177c23d861303ea 0x1ac41f38435018e 0xf040e3848e88f7))) (q (q (w 0x177c307860d03ea 0x1ac41f38435018e 0x11ec1ef84f8886b 0xf9e2ef83e7086a) (w 0xf042f586670c19 0x31c24781c71892 0x183a21ac6b10bbe 0x10d40d28e790cce)) (q (w 0x2b7221ac6b10bbe 0x3223dc6b1082e 0x123e1df83e90cb2 0x71c3ef863d0845) (w 0x2bac24785ef0bd6 0x37940f984e10482 0xac435886130c1a 0xf9c23d8435018e)))))) (q (q (q (q (q (w 0x2bac1cd44238bbe 0x71c2f783e9001a 0xac435884e10782 0x177c23d8435018e) (w 0x31e1f384230822 0x2c0d181a91afd 0x10d4211840b018e 0x31e2ef83e708f6)) (q (w 0x17c21cdc4dd1599 0x7145ed43e7838a 0x2122211c37f0efe 0x4145c6443582d6) (w 0x138637785ea891f 0x260a271c6991349 0x1a644ec44f98d32 0x141e348890c8a0b))) (q (q (w 0x142e4c98d0f1345 0x1364279856f1931 0xbc415883148b37 0x15cc6ff431585f6) (w 0x1a3447845cb8ad2 0x17c615b8a608b9b 0x110c268802500f5 0x5e2305c52d087a)) (q (w 0xf7c6d44179851a 0x308402e8ae28c1b 0x198e3558ea68c4b 0x17442ea85531a19) (w 0x15cc47d47319b2e 0x3c416e47578ad2 0x1e4e090815a85bb 0x3d2065c6910195)))) (q (q (q (w 0x93404140f58bea 0x9362fa87ca8107 0x19223d1c18d19e9 0x137476546498a52) (w 0x81629682048f6f 0x108a3e5c6b318c1 0x14b43ad4423870a 0x75635781d48eb7)) (q (w 0x1fda32ac6230ca9 0x19dc75e47f78c5e 0x14ce0c385328ff3 0x2bf223cc4791b89) (w 0x188c25a480187ea 0x20d61468b2c896b 0x1f5a41fc16d1dbd 0xde4658446788ce))) (q (q (w 0x8b6116828686f3 0x29aa143c1811df9 0x3b40ee47d78d62 0x8b6116828a83bb) (w 0xa2e4c1861f1391 0x18664e48619137d 0x227e48c861f1245 0x1b6a498c3db0a8d)) (q (w 0x189c47845f78bee 0x187c4314627937e 0x704728495190b2 0x23c24b6c5df1c2a) (w 0x23f24d7c9830c56 0x9ba50ec919018e 0x9be3ff844d0b3e 0x34523ffc2311729))))) (q (q (q (q (w 0x262a523c6a5061a 0x29ae4cd898b9a1e 0x333c538cb89022d 0x23b625588ec952f) (w 0x1c7255dcbc11a69 0x45c032805f01ee 0x60c0788a7681ef 0xbf41bf82f28e3b)) (q (w 0x250c34889349587 0x4c20a8b46959b 0x2b7635185df15a6 0x35c214ac08b0529) (w 0x1c92578c6ab0b5e 0x2bf60ba836d1916 0x2b92594c30d0fd9 0xf44c64ae589a6))) (q (q (w 0x37f41204b2d9a1e 0x29a67378a69168f 0x2d1e34382b7168d 0x29a25c8c3471aa9) (w 0x21aa534c2f5056e 0x238207ac85b01ea 0x10c25cac8f1007a 0x37e21dbc433076e)) (q (w 0x26525cec6c51262 0x19844044bed8d3e 0x387c3c28ba88cc3 0x2e6417b888f03f6) (w 0x233c06f80eb13ca 0xeda612c0c70562 0x2d44550470f8e1e 0x37c081888f02d6)))) (q (q (q (w 0x30ce033884496a3 0x48e091856b0a99 0x15ae26c85691a2d 0x3642621c693121d) (w 0x87a630c2d913e6 0x199c37442938526 0xd842c5859513ba 0x1e3c4f782d709f6)) (q (w 0x19fc35b880f100a 0x7046ab8a951d02 0xf7c63081d711e2 0x26cc3498a0d121e) (w 0xa4a630c691132a 0xa4e18481c10f12 0x233c3498a0d121e 0x25140c18dd08f13))) (q (q (w 0x5b4447490f81e2 0x16c03981151d0a 0x3a3c3eb4c8b81be 0x1fac79947d783da) (w 0x1f12655c7350e7e 0x27640c38ac90112 0x260c4788691108a 0x1dd45c4806300c2)) (q (w 0x21ac1938b75160e 0x27442a8855d0ab2 0x24ac02d88cf12d6 0x223c07280df1406) (w 0xc9e4ee811101d6 0x32c3ea8dc90191 0x24ac2ca83270d3e 0x277408880df1406))))))) (q (q (q (q (q (q (w 0x376434889d8864f 0x13446198ca28aa3 0x106c66a47c5894e 0x1c2472e89448837) (w 0x32c2a889b31626 0x30ce1ed8ed49407 0x32a593cb270195 0x14c435f4cb18e12)) (q (w 0xc0435384e509ea 0x32c501892b0192 0xc9c08b4cf58aa2 0x60c2e887eb0e7e) (w 0xc9e2a889b3164e 0x211412b81871449 0x289c3e287fb1656 0x3341b08e1f1616))) (q (q (w 0x2cd45cc861501a6 0x139446780df184a 0x2c9c0c188f1074a 0xc04193855d10d6) (w 0x280c49586a70192 0x1bcc589859519ea 0x356c2a889b30196 0x26cc58985950306)) (q (w 0x1a7c59380cb0aa2 0x27942ae8aaa84af 0x1fec06680c110d6 0x14c40c1807700e2) (w 0x280c49586a7176a 0x32c44a284e509ea 0xc3437989dd0b2a 0x32c34f82570192)))) (q (q (q (w 0x1f52193c5511366 0x396443546158b2a 0xd840f586150aba 0x15444d989e505ee) (w 0x95c18686f313ba 0x1a7c06482b10d4e 0x6640a346158196 0x388c58583210126)) (q (w 0x390452e83a10882 0x347425388ad03d6 0x34c2ea87fb1d0a 0x15744f7886b0fc2) (w 0x30453b84fb0a9e 0x1654467861501be 0xc9c18686f313ba 0x60c06482b10d4e))) (q (q (w 0x14c44d98cb1128a 0x2ed427284f50aa2 0x24e12b80cb0d3e 0x27740498e5d1255) (w 0x15444d980cb0de6 0x2762049ccb1128a 0x3440e441998e12 0x183477c80750ff6)) (q (w 0x26bc31383df18c6 0x95e47886211392 0x722193c8cf14ad 0x95c22083270062) (w 0x3be41ef860d18c6 0x134431089c90c4e 0x95e5be88f1135e 0x26541ef866d19f9))))) (q (q (q (q (w 0x23c431089c90126 0xaf22a8c627135e 0x242dc8715151e 0x27a40e48d25111e) (w 0x37e41f9832709b2 0x316c5cd8657173a 0x3be42ef8d490d52 0x211403389310c1a)) (q (w 0x2724049899504ae 0x189c4d788f10c42 0xaf62678f0e8013 0xadc36484d91a49) (w 0x311c6a382411bf2 0x18342ef88cf0d62 0xaf44ee44cf9262 0x24ac12b88450012))) (q (q (w 0x27240498995099e 0x189c4d788f10c42 0x14a46d18df88013 0x154400489b30ad6) (w 0x24c4ca83df1262 0x18844e489af0c4e 0x133c5f8400991e2 0x1abc20585df189e)) (q (w 0x244d2825796fa 0x23c431089c90c4e 0x133c61b4009935e 0x1d7410642bd818e) (w 0x73c220805b0f0e 0x36422a8ce9d096e 0x37e42b589b31526 0x24c40d580f10aa2)))) (q (q (q (w 0x24c4ca8ef907be 0xaf44958257134a 0x244788b9b13ba 0x26541938c4284af) (w 0x102c20789a50126 0x2c245ed425784ae 0xc9e37b89b2857b 0x29e22a8c36b1cb5)) (q (w 0xf941f345b98562 0x1c6c0718dd087cf 0x1cfc610879d1bc6 0x18360ba86b7101e) (w 0x1dcc4158061051d 0xde478287190e36 0x38c3ce878f156e 0x203c197833901da))) (q (q (w 0x60c35b80a7015e 0x26405780ed0c1a 0x1a3412b406185a6 0x183603589e2815f) (w 0x2d5c30ac6970125 0x31ba313c90111fe 0x13943134715881e 0x10ec2ca8ea28c4f)) (q (w 0x23d447b86f31222 0x359a21dc6b51e52 0x2e5c701475d8662 0x1e1e2ef8c048ee7) (w 0x30d23e2c2a51561 0x162c3ea49af8056 0x2c0c4d780c893c7 0x27a61b98d68935f)))))) (q (q (q (q (q (w 0x23dc3838e351205 0x280e03586b51e52 0x12542628eaf1ba5 0x111c221882f012e) (w 0x189c47f805b00ce 0x1d6c45144c5935e 0x10ec480475b9d66 0x3cca21dcbb5135e)) (q (w 0x228e3ca879b1466 0x24020d7c1af08bd 0x26bc379891116b2 0x1d6a22fc7071206) (w 0x259410283df012e 0x192c685845f07e6 0x24442ca8a130db6 0x23fc79589050de6))) (q (q (w 0x1c1c481843b0c4e 0x60c5b789af1202 0x240c35a8f2911ee 0xf7c26240978e0e) (w 0x241404b806b11fa 0x235431388ff1e56 0x28d204bc9af0876 0x10ee0be833d0ac6)) (q (w 0x2b2a22fc36d1229 0x38ac6fb44c58306 0x12a422684c511aa 0x157c39f8a330baa) (w 0x80441288230aa6 0x23d4460864b1b96 0x36144888e5d0b2a 0x23e448488991202)))) (q (q (q (w 0x240c0c188fd0192 0x1ad479488f70e0e 0x189e07b844c898b 0x2aa2262c9af0989) (w 0x13121fac4a907ea 0x163451844c58f0e 0x38b439a8a028f0f 0x1c1c481859511aa)) (q (w 0x229c067885091ab 0xfac3ea81eb0ac6 0x2d1c69d836105ee 0x22647198ac914d2) (w 0xc1c06487071206 0x20bc1558ab290a3 0x2b5c45384af0386 0x214406f80ff01f2))) (q (q (w 0xc1c38389030b2a 0x21d40758d08905f 0xba447a88d5105e 0x259429886f31222) (w 0x60c47e809709ea 0x3ca447b87071206 0x301426289070d6a 0x13147928900898b)) (q (w 0x2402262c0c9012e 0x23d4488890705d2 0x1a9c35086a30d4a 0x1ad479488f7098a) (w 0x25c35e87071206 0x2c8204bc0c90d6a 0x134c2ee40c98112 0x25c797890c898b))))) (q (q (q (q (w 0x141e04b85068d43 0x1af65ec8a71160d 0x1af2417c4a90ba9 0x1af65e488ed0266) (w 0x141c47f802b0d41 0x98c13486048057 0x5b407581108a0f 0x134403c88788d43)) (q (w 0x1af60b686bc80f3 0x214625583c90e25 0x2a5a38cc3690e31 0xac6a5487597a6) (w 0xae04b890d1e1a 0x7f204bc25d0901 0x15dc092425d8092 0x12067038804824b))) (q (q (w 0x28ea27ec4a109f9 0x1b24194487988c2 0x229e34889869133 0x25fa46ac58f12bd) (w 0xddc6cb85d5048e 0x21bc0568c0f1786 0x20343ce8a131466 0x5c4625880f100a)) (q (w 0x1254639486f86e6 0xaa23ac47511eb 0x1dfc01548f78d26 0xd361a6802a91f3) (w 0x18061b681d70c01 0x1e2247ec0d118b1 0xf45064789807a 0x23fc0248e0e91ff)))) (q (q (q (w 0x1e2401e88cf11fa 0x1ac1fc82e68f13 0x15ac6d6843e85cf 0x1fc469348ff8a52) (w 0x28cc2ea87911b2e 0x20ac406880b00ce 0x26cc2ca81770d6e 0xb9c4c181cb11fe)) (q (w 0x21ac4b589d1038a 0x6ac478800901ae 0x73c02989dd057a 0x7d44e4804900ae) (w 0x3441588bbb0ff6 0x283417e88cf0efe 0x223c74283868397 0x72c74d82bd9256))) (q (q (w 0x2eec3fd805313ba 0xbf4467877f01a2 0x24ac06b886b0562 0xaf42d187d080a7) (w 0xbc44ee80df01b2 0x24ac15882fd16f2 0x72c0f888fc8397 0x24ac0048053070a)) (q (w 0x41447e40538332 0x14744d941cb934a 0x108c47e81b71b02 0x1acc0e58c5705ee) (w 0xac402989a509ae 0x23c4467892b05fa 0x72e0bb886680a7 0x147428f89b31306)))))))) (q (q (q (q (q (q (q (w 0x32ea15ec0d710d6 0x260a173c0f113ee 0xb9c4d985291d92 0x21ac15e89a501e2) (w 0x22d444742bd81ae 0x5dc0b189831366 0x44e089811100d6 0x1dfc16881c512e1)) (q (w 0xb9e467838b0702 0x223c074816313f1 0x35c435836105ce 0xe164fb811285cf) (w 0x6da173c2e700a5 0x25bc4d9801307ce 0x357444783810b62 0x35c41c280df01d2))) (q (q (w 0x13d41b088cf057a 0xe1e06b886a857b 0x3c401642bd857a 0x23f41b082bd134a) (w 0xb9c33e86870d12 0xb6029800911e2 0x4a15ecc5d0969 0xe12173c7b71d6a)) (q (w 0xe1644780e906f6 0x277406b886b116a 0x23c428e84d715e2 0x44e611811287cf) (w 0x63c05185b102b9 0x44c06f80e9111e 0xaf40d582d11612 0x1abc4e483e71306)))) (q (q (q (w 0x14c47883a50cfa 0x21ac2e2802d0012 0xe12016c8fd01ae 0x27740168d710b62) (w 0x147406b8af110d6 0x135c47e805311e2 0x1cfc51989a0805b 0x2034206851f07be)) (q (w 0x219c35b8983101e 0x6dc06b886b02ee 0xb4089c4f51366 0xb647e800911e2) (w 0x37040e78cd913b9 0x28344f989ef05b2 0x27c45b289c90e6a 0x3c4630418f81e2))) (q (q (w 0x26cc0bb818f1306 0x272412b8a0c857b 0x5dc0c78983057a 0x1c2c00488f11366) (w 0x14c016818f934a 0x177c67b402d870e 0x58c0748dd084af 0xaf638589b282c7)) (q (w 0x14c0048163111d 0x63c0294163870e 0x44c47e418f870e 0xe1602888fc8227) (w 0x144c1c283b102b9 0x23f21c2c5b10a3a 0x63c08983850202 0xb400488f102c6))))) (q (q (q (q (w 0x44e0cc802d076a 0x26520b1cb831aa5 0x5041e9418f8aba 0x56e04f818702b6) (w 0xe16506803d1315 0x32d21c3c1831acd 0x1fda1d8c99b1a1e 0x1a7c015426d84da)) (q (w 0x132c3218482876b 0x168e2dd8bdc87cf 0x185233ec69d0055 0x1e941ff46159a1e) (w 0x2694049899487ff 0x1dfe34b89968d13 0x3c416c89f51e1d 0x1e9632b824c85b3))) (q (q (w 0x26223e8c69f12e5 0x9d40fe480b8d3e 0x23fe34b898883fb 0x20aa480c59514ed) (w 0x16ac091490380ce 0x1026204843c8247 0x2c02149cdfb0525 0xbf401549058b7a)) (q (w 0x241e2058a8485fb 0xaa484c68d0d11 0x1a4442d490d8d32 0x257e3468df89223) (w 0x2596024804705e1 0x3f456f83d71475 0xaa4bfc6b30a46 0xa4c70e498b81ae)))) (q (q (q (w 0x1a243c4802c8527 0xa4c506402d934a 0x14c5be4293919e 0xac34682d30526) (w 0x156c2b1885a80a7 0x1e2634889888527 0x146a029c70300a5 0x1a4c02949a19476)) (q (w 0x280e0128456935f 0x2662512cb2d1339 0x1bec37a4a359b8e 0x24344954a698056) (w 0x1fb41668ef894e3 0x199c16685ec94f3 0x1c1c48f88c1150b 0x1bec3f685df14e2))) (q (q (w 0x246c37d8e5494e3 0x2a3e538891f0a56 0x24ac53885210e41 0x16541004a718df6) (w 0x244c0c18d85125a 0x177c54788c10c96 0x29c63848a71123a 0x29c42ad856318a1)) (q (w 0x29a454786fb1256 0x11542fe877094d3 0x284c3cd826f035a 0x1cf465584ab14c6) (w 0x45c76287370e6a 0x6b62ca806b0306 0x9be2fe8e050f81 0x1a241df85270745)))))) (q (q (q (q (q (w 0x125c2ef84cf061e 0x6b423d89a4861f 0x21ac4ca80cf1892 0x17d403583fb0d3e) (w 0x27744e8896b0c96 0xc3c4c181ab1b0a 0x199c2f585ed006a 0x31c01585df1182)) (q (w 0x2d1c3eb41ad91e2 0x19ac0d68307176a 0x177c62388c1092e 0xc3e063890c835b) (w 0x6b21bec37d002d 0x38ac50041ad861e 0xe8e2938d4c861f 0x6b653486fb0359))) (q (q (w 0xfee37d86991289 0x1c240d680c70056 0xfa400641ad94d2 0x125e34b88e087d3) (w 0x133e36485411199 0xac2a0c6fb0f79 0x6b60d68a69018e 0x1a1c4a68509061d)) (q (w 0xc1c35182f305e2 0x25ca187cbb503da 0x2b5427f45099b16 0x1b2661e862489ff) (w 0x1dc22c2c1010b09 0x2a6462047c18676 0x22b45c680ff14ba 0x2aa2500c2b10602)))) (q (q (q (w 0x145c28a83f30b16 0x30e46388ada94d3 0x29a60358a6901be 0x28de2ce8a371545) (w 0x28e2538c1b70055 0x1a542a14a8f8d0a 0x183c33587d69533 0x30468e47d783da)) (q (w 0x2f54158866b14ce 0x26a437d8a9894cf 0x261a558c1ad1547 0x1a5c5b545098a12) (w 0x2ac63838ab09567 0x6b4490c6951241 0x2b5637d892a9593 0x1a46514ac99592))) (q (q (w 0x15c42c18d5895af 0x2c0e34a88e68ae3 0x1842584c6951275 0xf02590c6590822) (w 0x253423d866b1b72 0xc1c4f58ab11182 0xf74688494d9592 0x25140d68b0887bb)) (q (w 0x1f5a593c7090df6 0x9cc5da848f078a 0x7b44f586a30562 0x2532247cac9060e) (w 0x2432153c2a70d0e 0x2c0c55881ad036e 0x34478147d7835a 0x14245338225008e))))) (q (q (q (q (w 0x9cc5ea848f1166 0xc1c0d686a30056 0x3c0a139cac903da 0x3e407f830f1b86) (w 0xc1c4598df71102 0x21fa187cac903da 0xc3c3f388af054e 0xc1c0f6827319fe)) (q (w 0x1a5c5938ac91562 0x6dc33e42738fae 0x2ac437d81ad137e 0x2d441418db8854f) (w 0x1a1c4ff8d411e06 0xc1c0f6894d13d6 0x233c4d282a711e2 0x2c9c37d8ac904e6))) (q (q (w 0x21146458d6484e7 0x37dc39a87e119b6 0x165418381ed0de2 0x13d44c186a30f16) (w 0x2ac437d8ac904e6 0x35c50088fc854f 0xa9c3798709035a 0x2b2413984f50d12)) (q (w 0x6b44df867d0df6 0xc3e34c82a78df6 0x1714247c0d70a61 0x2b2418086bf1562) (w 0x1a5443045098d46 0x29dc06f8b348de3 0x1bc42b187d506c2 0xc3c01585090306)))) (q (q (q (w 0x9cc27a8595054e 0x2c9c5648ab1035a 0x216c0698bc484e7 0xc3e5598688854f) (w 0x6b418088c31dd2 0x142613986fb1592 0xf741e143b5876a 0x230423d8d590cd2)) (q (w 0x25bc28986850b7a 0x33fc43f81031472 0x37a456f83b5132a 0xc3c27a85270816) (w 0x2b2455881ad0d46 0xac1398b270df6 0x624305430f8a12 0x13d42058f131bd2))) (q (q (w 0x1a8c5ad83070a5a 0x6b45e641899592 0xc3c0c485090056 0x2c64222418984e6) (w 0x184439a8669076b 0x2b240fa840f1d76 0x60c139830f0a5a 0xf765588189164e)) (q (w 0x26e4473863304dd 0x44401c867d12ae 0x1e5439a81171dca 0x142401581ad1d76) (w 0x9cc1878b5b060e 0x60c2ca8ac90d46 0x11ee5588189164e 0x1f842ea84a70769))))))) (q (q (q (q (q (q (w 0xed62968ab10e6a 0x244194825f0481 0x19b406780c306b6 0x8b2048c4d10ce6) (w 0xebc6cb88d506ce 0x1e6c3f582430756 0x1cf439f8cab0482 0x328c1ad88a90652)) (q (w 0x16c06780c3022e 0x3ce46548091088a 0xed44f78a13077a 0xf841ec81cd077e) (w 0x6c17082df0c16 0xf7423d81a503e6 0x1bec0d685f50306 0x108459386f30e12))) (q (q (w 0xc1c29685090056 0x1a8c139830f16b6 0x62455885951592 0x62634b8b128123) (w 0x24458981ad15dd 0x19a422240918de6 0xb4c5448eb10092 0x1c7a0d2c5df0122)) (q (w 0x177c4b68e150052 0x6b6333824c8053 0x17b20f9c0d90621 0x62400185df035a) (w 0x13ca0c4cb1315de 0x2b9a0d6c4d70a42 0x1bcc0c4422d81e2 0x1b3c12483ae849b)))) (q (q (q (w 0x1cdc39e88150f36 0xd8c3ae42498676 0xb7e752844484e7 0x177c68581c11a89) (w 0xc3e37d868885c3 0x5721adca130e49 0x343c4c443b58316 0x1bec2a141b5836a)) (q (w 0xf8634b894487bb 0x16741bd81670fa9 0xdee2968a7882cf 0x145c30880df1281) (w 0x149c547896088f7 0x1b52284c09105a6 0x15b426c8d25058e 0x5c451b42c78d82))) (q (q (w 0x4f609e883682e3 0x24d2305c58110b9 0x19ce72e86338d2e 0x1afc1858091049a) (w 0x90233ec02b0d46 0x95c498865b06fa 0x204475882b5093e 0x22cc04882d30d46)) (q (w 0x69215ac5df1d52 0x6dc68582b5081e 0x1a24594867d11c6 0x314a15ac02b0df6) (w 0x19f665981a5834a 0x1bec344870711fd 0x256c48342b5856a 0x40407d85b7114a))))) (q (q (q (q (w 0x19a43c7847a8de3 0x126c522867d104a 0x220c1b5858b0312 0x258434285110de2) (w 0x1424351840b05a6 0xdae37980911272 0x27b465f88c91bfd 0x2ff408a818900b6)) (q (w 0xf3c3f587e10e7e 0x236447888e10306 0x1bec35f830b036e 0x142406f8d7b09ea) (w 0x258434285110b16 0x102c594809105a6 0x1c1c1b5447b8d46 0xc2c59482b508f6))) (q (q (w 0xad601586a30d7e 0x2bf21b5c0f117dd 0x2e04221447b867a 0x19a460b467d881e) (w 0x3479046f18986 0x2af467082008e3f 0xb4c03a819b0946 0x2cec32580910312)) (q (w 0x1fa472e881080eb 0x42c460865b00ea 0x1d60c4809105a6 0x217c078833d1c9d) (w 0x1d42a189991272 0x1bc4223871f0afe 0x1bec37981890b82 0x13a433e8eb1080e)))) (q (q (q (w 0x1a1426c84d709b6 0xc2c594809105a6 0x1d62a786a30d7e 0x22944088a411709) (w 0x34452b810b8fd2 0x42c1e0420187e6 0x1a544d4410b87e6 0x802251c543080f)) (q (w 0xc2c048840b081e 0x80606c86a30d7e 0x3b8a274c56d1531 0x382c47845c18df6) (w 0x1bc65498b5c8cfb 0x1d762a78091049a 0x14fc30882df0745 0x14246098d81008e))) (q (q (w 0x6940db88e30f7e 0x69635180d91652 0x1d7416fc0d71675 0x1a8c35f830b034a) (w 0x1c1c068820100ea 0x4a03ac02b056a 0xe8e23981a5896e 0x1243aece9d0025)) (q (w 0xe8c21e844507b2 0x13a41bd89a88747 0x34403a88a50746 0xad401580d90402) (w 0xdb451340758e0e 0x24441d86f30312 0xefc20788e519c6 0x22dc0688eaf01b2)))))) (q (q (q (q (q (w 0x1a8c35f830b1272 0xf643ae42019652 0x1a8c309868509e6 0x297c0d2437b8402) (w 0x8041bd8049088a 0x69406c88a4834b 0x344452840f01a2 0x1a8c35f830b03e6)) (q (w 0x69604882d31652 0x1a8c35f830b05bd 0x1fac0cf8a228403 0x32ec39a873f1526) (w 0x21541668ef9036e 0x24435a88d901ae 0x1a8c35f830b1652 0x9320cfc4a70402))) (q (q (w 0xdee39a82df9526 0x13a607883a39a6a 0x339a309c1b70122 0x1fac0c485d70dd6) (w 0x32ec39a873f1526 0x1d4409646eb8122 0x1b842e98165104a 0x2ff43258ab90f2a)) (q (w 0x21cc30881890362 0x360437980df0b16 0x135c2848c1314ca 0x184c42786eb11c6) (w 0x67c16680d71df2 0x2ca404882d3094e 0x4b635182010d7e 0x238c0b2c2130499)))) (q (q (q (w 0x5940db419f8122 0x192c5948091033e 0x24dc1bd8f0e82cb 0x18440b288d91066) (w 0x111402380490a12 0x24409682050e2a 0x1a8c35f830b1652 0xf14758412d834a)) (q (w 0xc2c0f980d1025a 0xb4c59486a30d7e 0x103c085412d8122 0x3440f9812d0816) (w 0xc2c15a870700ea 0x24416986a30d7e 0x6da03ac02b1652 0x183c27a86671cf2))) (q (q (w 0xf141e0801b0f16 0x2ca435188a50f7e 0x1ac3148b728037 0x23944bb89991352) (w 0x34406c801a825b 0x3641e28cd48037 0x24416986a30036 0x126a00dc0d11652)) (q (w 0x2bf20b2c3ef0dca 0x5d419e8f1d0c96 0x6241b680d710be 0x1ac0da85430de6) (w 0x23944bb89991272 0x1afc1858b290122 0x3974499419f8d46 0x3c4549873516ca))))) (q (q (q (q (w 0x2446eb824d034b 0x1afc1858b3b1652 0x13a446c41b58d46 0x1a8c35f830b036a) (w 0x6d659480911bae 0x18420cfc19f01ae 0x36042c281ad02ca 0x1a8c0cf84d71aee)) (q (w 0x1afa0b2c01b000e 0x67e2ef86a3150a 0x7ce32c86ef15b9 0x314a100c2cd1b41) (w 0x8020b2c165033e 0x38ba100c7ed0dde 0x23944bb8999140a 0x136410080d7036a))) (q (q (w 0x10541f98b290122 0x80600d8165082e 0x2ca404881b50259 0x6c0b2841707e6) (w 0x80406b84f3078e 0x177c0cf860e825b 0x6c0b28057025a 0x11ec49b401b8d46)) (q (w 0x105c308412d90ba 0x67e33e88d882cb 0x6d649b833d10b9 0x1d401587070035) (w 0x2cc12980948037 0x375c4cc40758172 0x90416184ce812b 0x199c73c8cfb09c2)))) (q (q (q (w 0x80612b85df0cb6 0x8160ba833d14f9 0x217c49c8543039e 0x177c1008d0b0c1e) (w 0x62477180910d46 0x1a5447842018de6 0x2cec37881b711ce 0x1bcc0c482010946)) (q (w 0x1c1c2a787ed0df6 0xac594801b0e12 0x60c480401b8122 0x35c00d420181e2) (w 0x6dc473401b8056 0xfa46d042539352 0x12a451442b5838e 0x26407b8a97089a))) (q (q (w 0x1dba161cbd105a6 0xdd437083a90512 0x1cd439e8a130f36 0x60c1b682d30132) (w 0x2d9407182c287df 0xb0e0c1836d07de 0xfbe4d4869b1311 0xac34480950ce6)) (q (w 0x103e5598542812b 0x238420ac69711e1 0x13d420781b7088b 0x1bec383801b012a) (w 0x1bcc0c48b290e12 0xb0a04ac0910056 0x21dc439887f1112 0x1c1c47f8542881f))))))))) (q (q (q (q (q (q (q (q (w 0xb3467d447b8df6 0x1afc23d8d0b0cce 0xac00d80950d46 0xb6c74b8d228037) (w 0x2094410878f153a 0x244078836d0e4a 0x11ee729801a812b 0x183c1f981cf05b9)) (q (w 0xdb404a864b18a6 0x24e44cc8d850312 0x244351847b0a5e 0x23fa16ec5df0036) (w 0x1bec2a1801b0a4a 0x14941f782dd85ba 0x68459e43ef8036 0x11ee0e78d9a8343))) (q (q (w 0xfbc16e869b0761 0x25420342dd99da 0x1fc24a8a10812b 0x314c6fa8a730836) (w 0x1a544d485df01b2 0x2543258f1d02c2 0xdb444188351076 0x1ac3798189060a)) (q (w 0xac16986a311ca 0x3c449c852d12ee 0x14ac04885211332 0x385204ac01b05ba) (w 0x1b34251430589de 0xc1400d82dd0a56 0x254015801b05ba 0x24204ac70907ba)))) (q (q (q (w 0x123a16ec09505be 0x6c21085c509ea 0x226216fc0950056 0x90426c82b3064a) (w 0xbb432d81f31616 0x375c2ef82571a16 0xb4c35185211166 0x25400d802b0122)) (q (w 0x45c60086da83e7 0x170c0b08187165e 0xc9428d8af50b16 0x2b74585864b0dae) (w 0xacc575810f0026 0x196c01582570482 0x14c420b8bf11a16 0x108404a85c50036))) (q (q (w 0x177c351809105a6 0x5a45e3840e85db 0x1c2409d80b3165e 0x254685864b0122) (w 0xbb43408b770652 0x11c423181cf009e 0x2e040098a89005e 0x2c2c087841715ba)) (q (w 0x7cc29882b315d6 0x10842e2801b05be 0x196c01582570482 0x1a8c2ef80951a16) (w 0x335406683c0805f 0xacc57582b5005e 0x24416986a30482 0x43c01582570bbe))))) (q (q (q (q (w 0x6c16f81f30a62 0x342c32d84210b8a 0xfb46d0402f812a 0xbc00581a30352) (w 0xbe21082df03e6 0x6dc473869b11c1 0x7cc04a802b005e 0xbe126842105be)) (q (w 0x251429080291565 0x1c24210801b126e 0xa601586fb05be 0x7bc0b24169805e) (w 0x2bfa0b2c8c1078a 0x45c3d487350b16 0x105c112805b008e 0x19ac65b81a383de))) (q (q (w 0x33429881650c96 0x171400d80d701a6 0xac18686fb0842 0x2440b4836d0306) (w 0x25401786f30312 0xac170809482d3 0xbe01781690353 0x34c06681650a61)) (q (w 0x171400d802b01ae 0x68c71d4165812a 0x35c06980cd0a62 0xe7474582b30646) (w 0x6240b2864b0cd6 0x171400d82d30de6 0xbc1b087090842 0x244351802b061a)))) (q (q (q (w 0xa604a80290306 0x2bac5f58af515a5 0xe7458582b30642 0x177c685810f0cb6) (w 0x236450a81b7126e 0x1a8c0b081831142 0xb4c1b080950056 0x21d20b2c1890122)) (q (w 0x2fac3c7873f08c6 0x1b741598aeb104a 0x24d4325839d1746 0x148408785df1a16) (w 0x1bec49b81b7128a 0x264351893f11b2 0xd8404a801b0056 0x594048818905a6))) (q (q (w 0x1c2401780290de6 0x136426e853082d3 0xdf4009871e8347 0x61c597811683df) (w 0x68c0f78ad315ea 0x6c35185df119a 0xe7c21080950b8a 0x1bcc0b2809105a6)) (q (w 0xac15987090052 0xbc1908323063a 0x68e34a825282cb 0x1c94412873f02ca) (w 0xac3258659073a 0xa404882d30b8a 0x2540b48709005e 0x68a0b2c6f30312)))))) (q (q (q (q (q (w 0x171401581651a16 0x23320b2c0950052 0xc8c575846303de 0x192c1ce82c30566) (w 0x43c2ef8d0b132a 0x27444d281b70a42 0x6c01586a311e2 0xb4c3848029005e)) (q (w 0x1bcc0c481690122 0x285437d8165012a 0xbc1b086f30312 0x2d92014c0950122) (w 0x1c240148b3b06f6 0xbe04880f1012a 0x24416e87350459 0xa4427870911b2))) (q (q (w 0x16342aa8a7682cb 0xbe017816482d3 0x1bec0c4812d1349 0x375c685864b0cc2) (w 0x2540158091005e 0xbe01487090842 0x100425588650585 0x28cc1d585d7067a)) (q (w 0x1c9441288230f3a 0x4b61b68b3b0526 0x26545df83c90585 0x1ac096886b13a2) (w 0x4b43d28188825b 0x192c38480290122 0x148437d80951a16 0xbc27a81b70036)))) (q (q (q (w 0x2baa096c0950056 0x151c5f582410566 0x36840e286590cb6 0x215449a8bbf078e) (w 0x177c685812d1142 0xac351806b036e 0x13d404a87090052 0x4b600d802f0a42)) (q (w 0x192c0cf8afd0311 0x177c68586fb1b0a 0x59642788d90122 0xac0b2869b04a5) (w 0xa427a87090b8a 0x148409688e1012a 0x2512017c01b005e 0x109c70b88550ac6))) (q (q (w 0x1cd43f081150baa 0x3c454985950de2 0x173c5a08521021a 0x6a437986fb0312) (w 0xa459d801b0122 0xa601780950e12 0xbe78280ed1431 0x14b42908e5d12e9)) (q (w 0xa404a801b0122 0x4b672e8986821b 0x6240868973148e 0x25401580910de6) (w 0x13a404a410d8052 0x25cc29389870122 0x1c2450f801b0052 0x59600d86b50052))))) (q (q (q (q (w 0x260c0c4866114fd 0x237c4ba86fb034a 0x2440b2852d0a42 0x287c08680950306) (w 0x6c35a80290e12 0x1a242938982812b 0x139437d8697021b 0x6e04a801b0052)) (q (w 0xa6296852112e9 0xa44b98527130d 0x59666985d0812b 0x436086852d1305) (w 0x12620c4c6511451 0x1e3c5fd41a39572 0x1a6400d41a5904a 0x1c241d189448353))) (q (q (w 0x7be3848932836f 0x7ce37d81a90a85 0x6a637d81a91349 0x1fec33380c509c1) (w 0x3c04685810f1b32 0x1c2418886fb0bbe 0x6c15f809105a6 0x31635185210d7e)) (q (w 0x31437d8b710035 0x6c37d8bec818b 0x7cc00d8699018a 0x6dc2a140c58352) (w 0x24406280f10df6 0xaa00dc01b0d32 0x3ec28a4091861a 0xdb474a40c589be)))) (q (q (q (w 0x6a60ba8e1081f7 0x130c1ed88851ce1 0x27bc50985f6836f 0x8b61b1871883e7) (w 0x936439816b11b1 0x94e360856d1ae9 0x2d12011c7c50045 0x23c215ac82d165e)) (q (w 0xd2c01542c38d32 0xb7e185802a85bb 0x13ca170c31f0d95 0xc162e582ed8dde) (w 0xb42185c9bb083d 0x2f8a186c1c50692 0x1a4447041a5834a 0x238c3468b94863f))) (q (q (w 0x1c2434688ee8643 0x6441568d288647 0xca63488b94864b 0x2eec015434b8d1a) (w 0xdf61a588e286f7 0x23c21cec31f11dd 0xc8e191839f8e06 0xe8e5d3810f1981)) (q (w 0x8a1d8c0d711ed 0x61c1ae87bf046a 0x3c12011c895019e 0x8d648a83ad0a0e) (w 0x8e41db88d30251 0x7ec08c801d117a 0xc540af8f05039e 0x1e8411a836106e2))))))) (q (q (q (q (q (q (w 0x1e443b487b5160e 0x236c46c81831e4e 0x121422c86b511d6 0x2014536880f0f3a) (w 0x1adc4068a330f62 0x2da2094c84f11d2 0xad401181290316 0x104420984950942)) (q (w 0x1acc0818b0107e6 0x16f435b880d0f62 0x21ba011c4d709ca 0x295c47b41298b3a) (w 0x6c47788950317 0x6c477831f082e 0x6c47786910642 0xc8637685cc863f))) (q (q (w 0x236435b812911e6 0xede46d88eb0646 0x1ed42d386d90469 0x35c42743c99e4e) (w 0xac4708b950792 0x1a4c34885ff0926 0x1e741f988eb11b6 0x28cc4028a6d101e)) (q (w 0x163c46c86b7101a 0x23a40c186ed11e6 0xedc19188d9063e 0x8c50743c991e2) (w 0x6c406f86b3062a 0x8d46e888f306c2 0x155447087b50dda 0xfcc47588db1686)))) (q (q (q (w 0xc7c47486b50842 0x2014536880f0f3a 0x238c47883b710e6 0x12a42e88d970652) (w 0x28cc0c183c90baa 0xc8c46c86b7101a 0xd8424e8792862b 0x1f1404583a91bfe)) (q (w 0x2ad405c80b30506 0x16c18a884f030e 0x108418f84fd112a 0x1ec415a880f0f3a) (w 0x23c41db887307e6 0x1754253832911c6 0x203451981830792 0x45c19188d90d6e))) (q (q (w 0x1adc407873f0306 0x2ce346832311b2 0x1b340cf83371315 0x1bbc67e42b591b2) (w 0x2cd40d843158c7a 0x4042b187d506c2 0x162c06b8d05109e 0x6c22784971822)) (q (w 0xac0c186f311e6 0x340a0d8c70911b2 0x125c26b80d914ca 0x6c601586a50362) (w 0x67c470857f00b1 0x1e745198d9f079e 0x167436f88251046 0x225443985c306e6))))) (q (q (q (q (w 0x23cc229844f0b8a 0x236447881830de6 0x148424b419f8e12 0xb0c0cf81b1063f) (w 0xc0451f419f91e2 0x21cc46b80df0e56 0x39dc65d8111118e 0x1e643cd87391466)) (q (w 0x6c6471870911b2 0x294c3f58593118d 0x32ec0b4873f0492 0x22b446b80f106c6) (w 0xeac1d7836104ca 0x213c0c185630362 0x236c15a80d71a0a 0x238c38488d911d6))) (q (q (w 0x118c47881698056 0x154c3c3419f833e 0x23c434c819e8363 0x1854471419f888a) (w 0x367c1b98c7684cb 0x162c6ff85b710e6 0x1c2446c88b11aba 0xaa161c4d70d4a)) (q (w 0x40c68288d701f6 0x37c6e788730202 0xad446c81830586 0x23840cf8b5f0e12) (w 0xaa07dc8f1082a 0x4ec0ae419f966a 0x11ac0b4413b82be 0x158c34c81390bae)))) (q (q (q (w 0x238415a88d90306 0x1cdc3a3870904ca 0x35c427873f0fd6 0x99447086990056) (w 0x2cd42af8aaa81af 0x1cac34c802b02d2 0x3c437988d711e6 0x238406b811101be)) (q (w 0x23640c188e304ca 0xc7c07d40d78e12 0x121a06bc8f101ae 0x37fa07dc4590b6a) (w 0x2b1c01541698b7a 0x274401e898e84cb 0x75c24086b6856b 0xfe430f88be8587))) (q (q (w 0xca60ba8ee6863f 0x216c153809b14f5 0xede26488968753 0xf2611082cd0449) (w 0xaa1e7cb3b1ba1 0x6e4015435186a2 0xb46168802a8373 0xaa069c0d30055)) (q (w 0xc0401543dd93ca 0xd061a0802a8603 0xaa1a4c3490055 0xafc06d40cd819a) (w 0x346068802a81b7 0xaa06cc0d90055 0xc2401542cd859a 0x6fe0df802a8613)))))) (q (q (q (q (q (w 0xaa17fc2ff0055 0xacc01542b18562 0xd0e1a1802a8567 0xaa1a2c3450055) (w 0x71401541c18382 0x71e0e3802a838b 0x722188c2bf0621 0xafc0e641c9857e)) (q (w 0xb2e165802a839b 0xaa167c2cf0055 0xd4c015435586aa 0xfb6557802a86a7) (w 0xaa1f7cb2b0055 0xe2401544079616 0x103e556802a8713 0xaa209cb630055))) (q (q (w 0x2e6401544179742 0x11165c1802a8837 0xaa238cbf70055 0x306401544819856) (w 0x121e52d802a890b 0xaa247c8ad0055 0xafc69844978f0a 0x126e52b802a8933)) (q (w 0xaa250c6310055 0xafc1ac44a39be6 0x133e445802a86b3 0xaa26eca910055) (w 0x2f5401544e99c1e 0x142670a802a8a0f 0xaa297ce1d0055 0x39cc01545319d52)))) (q (q (q (w 0xee15f803a8a8f 0x3c6a177c2ef0055 0xafc12a458d857e 0x31e063802a84ab) (w 0x166a211c4230055 0xafc64c459b857e 0x170e561802a8b4f 0x1d6a2dcc5b90055)) (q (w 0x35b401542bf857e 0xb6016802a8b9f 0xaa0b1c1630055 0xa9c01545d391fa) (w 0x44e089802a854f 0xaa12bc2570055 0xc3401542c7858e 0xea61d4802a861b))) (q (q (w 0x2632015c3c90055 0x138a1e4c9930036 0x21fa16fc2df0dfe 0x1a2a2fbc03d1a1e) (w 0xbb2308c6c70566 0x2f82176c51d09ae 0x39dc4a1461394da 0x19663558c8e8c63)) (q (w 0x1f02330c7111301 0x147c4f646738662 0x64c10f467d89ae 0x7040f5852f1bde) (w 0x1ce436446a385fe 0x1b1e3ca879913de 0x1b1c48a8f3d124d 0x16540be87b5160e))))) (q (q (q (q (w 0x2b8a364c5610aaa 0xd9c3b5805d1dca 0x245479e85fd1842 0x5f436488a31956) (w 0x365c64e46c98b2a 0x32ac50987eb0f22 0x17f479e87350e7e 0x276c1ea8c908db3)) (q (w 0x189439f86d90fd6 0x3b944b389cd0d8e 0x20c09b876a8d8f 0x5e461082850e5a) (w 0x8dc56886c71e7a 0x5d44e684cf11de 0x1fac3a5873f0f3a 0xcf43f188150d9e))) (q (q (w 0x1f844f784fb01be 0x24a41cc86ad07aa 0x3244041c6990e3a 0x223209bcbf5111a) (w 0xf565098e370fba 0x25fc267c4d70c91 0x148c69544fb802a 0x1c043fd464989ae)) (q (w 0x22e432487d90d2a 0x13ec29184d7190e 0x7460e88d0089f7 0x1824324cd2b0b19) (w 0x5a36cc4d70a46 0x146428980151aea 0x19dc695858d01b6 0x1b9626784d70a46)))) (q (q (q (w 0x145a375c5231c41 0xb9c08383d710f2 0x1532173c52317e6 0x146409384610b52) (w 0xb9c33b8107077e 0x14645c38012820f 0x652093c40d0a46 0x13342ee870b0dd6)) (q (w 0x41c093850f0a46 0x148c1738d2b09e6 0x41e26784fb09ae 0x5c2d486e51a5d) (w 0x3c06880c10a32 0x174a0cac4cf0a46 0x34ac4b487010d1a 0x135c29186a50dca))) (q (q (w 0x65408385b1116a 0x1f6434a85d285cf 0x133c45c80d91986 0x2cdc26b8bf3116a) (w 0x16c417386d90b62 0x2572083c195020e 0x148c2068127008e 0x35445c8e19099e)) (q (w 0x41e08380cf1316 0x1462093c6930a09 0x15cc2b480170182 0x34fc5014195820e) (w 0xb9e20284f1087e 0x16b417385751c71 0x148c0838195099a 0x41c29182e71196)))))))) (q (q (q (q (q (q (w 0x16b438384cd032a 0x6544af8756832b 0x15d42b485730e0e 0x14ec2d24107820e) (w 0x1a344ca41958aca 0x101630f86b685cf 0x44a230cd97160d 0xaf44a241138d26)) (q (w 0x24e6878092857b 0x5ec6ae83d70ddd 0x2b4a267c4d70a3a 0x182c4d244fb87b6) (w 0x3752287c337066a 0x1d8441c84d11b12 0x7241608a630f2e 0x138a29dc8e30356))) (q (q (w 0xf7c2f985698da2 0xc429d45a5930e 0x108404a801b0b4a 0x261c1ef82bf0a1e) (w 0x26940da8f088a1f 0x17ac279891d0da2 0x19e433d86a7149a 0x25400d899d16b6)) (q (w 0x5d41ef83a50842 0x14ee4c3898b10ba 0x26940da8ee1150d 0x18e4279854f0da2) (w 0x247454a85f30d0a 0x5d429d8301059a 0x108404a898b10ba 0x6d64c383df074a)))) (q (q (q (w 0x2a54342856909e5 0xf7c2f98421012a 0x11cc47a453b930e 0x39d422384430b36) (w 0x143c35f801b0436 0xf7c35f82df126e 0x17aa287c53b130e 0x1a14223844308ea)) (q (w 0xafc7578eb30436 0xf7c35f853b0a1e 0x6d447142bf930e 0xb7c49b82bf0122) (w 0x1bec27141b58d7e 0xb7e0e085f2857f 0x2bca23ac7071331 0x5f448a85fd1e7a))) (q (q (w 0x1a3437689a489c7 0x14ee37689a68a1f 0x16222b4cc751345 0xc2c0b7459b88e6) (w 0x18f4270430b82c2 0x17aa2d2c5891db2 0x1b461ef860b8cda 0x355c10d86bf0a09)) (q (w 0x6d44d146d98cda 0x1a4c36c41b589ca 0x9403d86d10cf2 0x134425b85a50ada) (w 0x110c21e8473099a 0x3b6c2d2407b87be 0xee61dc83df17ce 0x34b210cc2190391))))) (q (q (q (q (w 0x11ce1ef80250062 0x3cc239847d0a09 0x23140db81c888e7 0x141473886f30d7e) (w 0x166c7388447004e 0x11cc29f850d0b12 0xf7c083840b0772 0x19d2013c69300f6)) (q (w 0x127c73a8dd50432 0x39fc01d8caf0062 0xf7c0938edb0c7a 0x9c34989a300f6) (w 0x6de5ff8504824f 0x49e34983df024e 0x6c20f87070b81 0x169c03d8027024e))) (q (q (w 0x136c77580da804f 0xf7c01384f30d0a 0x1c46c78012804f 0x136424c83c309f6) (w 0x13cc06a80cf0d0a 0x1ee01383df01e6 0x49e00984b70811 0xf041e2860b0879)) (q (w 0x15bc09380f3019e 0xf7c013807b0afe 0x8640128a4e8433 0xf7c013807b0ade) (w 0x169203dc98b004f 0xf0c21e84f3099a 0x3cc1e0845108ae 0x1ec1ef802701a2)))) (q (q (q (w 0x49c26187f48433 0x9c06c83df0432 0x8663468008824f 0x1a3449543b9987e) (w 0xc2e18583b88783 0x239466e81731205 0x129c185885f1076 0x175c17c8cba82e7)) (q (w 0x21a44d8892902ee 0xb3468e8173036a 0x116403d866d0be6 0x15142a78edb0ad6) (w 0x1a1c3fa84d1094e 0x117433c8d710bbe 0x14fc06880f301b2 0x13641ef802709e6))) (q (q (w 0xb342f94173824e 0xaa0dac6bf0cda 0x15c0b982df0ce2 0x1fd433c81b50096) (w 0x34407980d908ba 0xae1ef8027024e 0x20ea0b9c2191055 0x5840ab8de702de)) (q (w 0x1cfc6538cdc82df 0x129c0b781171056 0x5bc598819c8433 0x86456c89b11086) (w 0x16c0388047008a 0x177c0da802b0886 0x153c2b5807b0cf2 0x136427985450a7e)))))) (q (q (q (q (q (w 0x11743fa84d1094e 0x34407980d9024e 0x1fd430583df004e 0x34406c812708ba) (w 0x9e1ef80f3004e 0x604015c68d1089 0x262c413407b8772 0x134434981770302)) (q (w 0x213c0338172824f 0x2448188f082df 0x262c67c816f0ac6 0x129c03d81270d26) (w 0x604415407b89a2 0x238c41c862100ce 0x147c03d803d144a 0x2ba03dc4d1004e))) (q (q (w 0xf7c03d8cfd0c7a 0x2be34982de80f7 0x1ec349866d05bd 0x10ac39a407b87be) (w 0x5be51a8d1e824f 0x14a403d819d8a3e 0x14a40ce407b804e 0x1c4766419d804e)) (q (w 0x2d3210cc457036b 0x11c17d42f98cce 0x2d22185c4410092 0x7142f9405580aa) (w 0x2439443b98c82 0x6742ca863d0d1a 0x147c31e8d5e8813 0x10246af440b804e)))) (q (q (q (w 0x102631e80270a3e 0xba44a283090059 0x1a3434985091392 0xf7c31e84090816) (w 0xb60ce80270a3e 0x180a057c3df015e 0x1d94536820d1d12 0x75c35b880f100a)) (q (w 0x1026471899d0c42 0x2722161c6210585 0x2362161c2c30d1a 0xb0c19188e905d2) (w 0x6ac0578409007a 0xf7c0168cfd0be6 0x67403d80270a3e 0x24089890e805b))) (q (q (w 0x2601e819d0d1a 0x269a057c67918fd 0x9c28f802d0a1e 0x223a004c0090227) (w 0x1a4c06842c38d1a 0x514220807708ae 0x9c28f80f3015e 0x1ec00481b50bbe)) (q (w 0x29203bc65d07be 0x6d403c84a504f6 0x9c21c86e707be 0x3cc1c9865d00f6) (w 0x1e61ef80091a76 0x7f403c866f0441 0xb4c03d81b500ee 0xf7c2f985df0012))))) (q (q (q (w 0x1e60b6811080ef 0xe4c1b589f70586 0x3742052c03d06c2 0x1a344e48111024e) (w 0xdac2ef803d02da 0x2469d80a505f2 0x17cc33c867f01e6 0x39c403b8ed907be)) (q (w 0x44c2cb80270a3e 0x3b6417c82c3033a 0xf473885f300ee 0x44c052867f0cf2) (w 0x147c0ce80091a76 0x1de07983df004e 0x1dc052c6930381 0xf40168e870012))) (w 0x29454a40778226 0xf02004c0770012 0x2428f891d007a 0x9804e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139649050722388),(2,212945636025492529259076435972),(4,1031441426146574457),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(13,2040039),(14,15975150601404246343685),(15,1589821251701178373),(17,2397620063816145115174039663784262094201364520),(19,125908578640073),(20,1121515618521759816),(21,138548129767440),(22,8449568162989046964279),(23,3122248619648405979245350634697131741044465682),(29,139103723774005),(30,139102516093015),(31,86441664369572614550798343),(41,106115153993780),(42,9076694405056833142919),(44,9187478468785342161058),(46,1261055727171272711),(48,314473343895708103675260362781),(58,515044717463179285298995593348),(60,153938137702422),(61,1031441426683601017),(65,347129223552439213386492740253733242806301),(67,71334740884036637108084869),(71,71334740861516989435453573),(72,136901614182452),(73,8322211925),(74,1121515609998917704),(75,130302598029444),(76,1491011),(83,38387859353258005931458615),(86,14093884489946423107615),(87,1148548762098712766),(88,62870636594538024132509831),(89,60150258176829303877607464),(98,9076798002144061153427),(99,127008962437172),(100,7674624745370176069774),(101,16643711061),(102,10537295924),(104,14295392308),(105,10537181236),(107,1135044006570106920),(108,14295277620),(109,85771705942069),(121,125908377215139),(122,47152682302493003382161436),(123,15090697700326681010208),(125,77078097834465200302645448),(131,123709488275657),(133,4685791280266009736590368900677687),(134,1135044009858662472),(135,127008962699471),(145,9224385467181551575197),(146,68010268680586249578455185),(148,113945944449108413187104799),(150,64685353340880398324342839),(151,69822218365786218780942486),(152,65803925514002631188444720421774032925),(153,12986944720490987782175),(155,5172628503462015186901022284455965),(157,8191210140077953040526),(158,6490896003271206952916397861560361),(161,7674638254518985408648),(165,423386198627844103),(168,67405289081771194986889352),(173,549708248595942827329437540497),(177,69219010019235597269631028),(178,38387453493361539474243616),(179,4685909894467307167773),(180,67405658192317795200655400),(183,123159664599136),(184,4685909887870908629023),(185,1134999473194532872),(188,11806479192864413949969),(189,1139534415213011140),(194,12986944728737795022865),(196,314466089897960461844319952928),(197,959376132909613177),(199,9298113844446847803421),(201,105016045478050),(202,20771337607270500553677534112361201693),(204,138551418126456),(206,1031441426146074720),(207,1121500773102043188),(208,40878264097695866566059376236701155336),(209,4685909895568496771103),(210,572017632325591071),(211,137455463973027),(212,85771571175457),(214,1121517267924459716),(215,309516445471616158100518666245),(216,4612122917624860950560),(219,9150616492637751803957),(220,95119098552372),(223,92919806599220),(224,125905424130100),(226,125905692565556),(227,125905155432500),(228,774711505958502453),(229,544988886125060125),(230,1026913085091250229),(232,4990007617582904262690735348285575),(234,69823657410009289765150852),(237,13208337187765825708079),(238,463910897484824583),(239,886453928013460628651850924038),(240,10847144907794660253702),(241,6004321182859828938078344638955526),(247,136902620020800),(249,15237582619768039129175),(251,819750800968704134),(252,4685968447312595968073),(253,1035923583082487942),(256,4685909894469454929975),(258,4686035980413466624029),(265,4685968444013389815863),(266,8375677594009993519254),(267,14093884489946221633567),(268,515045625670357167495636467844),(270,472950223541155074972583215240),(277,139103724937380),(278,14352044306644888641580),(279,307041168527758110209454997532),(281,9298118385435709562932),(282,4505237867623886682807178226927844028261335069),(283,29319919527907518755242016),(285,3800421132488285593622),(287,1585336894333091871),(288,102266259734690),(292,10367633169960086642720),(293,269902968788186869195566759980),(294,864783498035396641),(297,5131999341297973902823682334802054),(298,851272699623800885),(299,127008962355252),(302,1035927981531652233),(306,1121499673590276148),(309,108210667240147475707060256),(310,4095636594410358407207),(311,1000352270494106844472881258528),(313,4611978784842451255318),(323,436899746289295377),(325,9298194951023394496617),(329,954848891298914397),(330,61964864567030738534408327),(334,8523251547150365376678),(335,206716306792489),(337,1261117858101985302),(339,954836793919176732),(343,1002816059063748984961822244868),(344,12282388532),(345,12550823988),(346,558512881428783188),(349,9335160511064274591891),(350,138546787385408),(351,136903559659573),(354,1031448573710500004),(355,5132058767558347808823805551616052),(356,12987070831176427577376),(357,103916265316404),(358,12416491572),(359,12684927028),(360,846777896962129972),(364,3579060193706555785233),(366,106115556941876),(367,1062975419295539252),(368,1144052860663316669),(369,136903425753172),(371,138552693170260),(372,4685936918815998222391),(374,69219305198682468769243342),(375,76473007244405440105750580),(376,855785096552431766),(380,77078245480485279822758047),(382,106115288719412),(383,101717107875892),(384,136901614297140),(385,139102448779348),(386,4645228938148338070026940874817576),(388,106115288604724),(389,4989987806310481871583679715098759),(390,8449478081654073696308),(391,136903560691836),(392,864792845495894069),(394,9335092958719668560078),(395,1720444882952626235),(397,42207532655818064186526380050776989832),(399,544992185599729719),(400,140199007821864),(402,7674768878700193783944),(403,140204644991072),(404,11807303351597028188189),(415,2693517401725944012829),(416,106115557187636),(417,103916399468596),(418,139100906020916),(419,1139514621251829917),(420,106115557072948),(421,92367097618472),(422,139101174472756),(423,139101643276352),(424,103915459944500),(425,139100905906228),(426,139100905775156),(428,864795044049289269),(429,1860056472474886199),(430,549710363957796167558068674705),(431,2576128492272046993798201755557932),(442,1720444884026351671),(443,1720444882952609823),(444,1396185707164606511),(445,846777896961876020),(446,117659019452456),(447,869299743725289634),(448,869299742987010207),(449,1148524020670759074),(450,125352446558295),(451,3578961118364319539222),(452,1148524020133707828),(454,3468379737510031573000),(456,1148522920622260386),(457,1148522919883980959),(459,1400689310483095607),(461,9335160511064878801074),(462,136353670299688),(463,106114147385384),(465,7933032306780410945641),(468,35228761065305015953225513250033401884),(472,14295474297),(474,67102504287595721525436558),(475,8302016734450324480084),(476,125907236134964),(478,1540300898059345987),(479,887298196832829572),(481,950348591616016516),(482,124804368744580),(484,116556286443604),(485,2398324448454615752712),(487,7084252352373771214870),(489,7674633752569565028492),(490,8377249239881553192331087629180993),(491,9076811514592278274198),(494,9076653869361651695668),(496,138551350698048),(499,9335043405928150999180),(500,1031444175261311109),(502,846777897297674292),(503,1121499673590530100),(504,1071983720276877513),(506,257520848090864494397089906696),(509,136902083084341),(510,1148538315798208669),(511,14942250052158476574726),(512,7822284264151601283133),(513,136353669947512),(514,206716307038281),(515,851275997957562420),(519,1139514621251829812),(521,614075085788296564800222068788),(522,138549740085288),(523,77075810226505035684167732),(524,72241213829253783685759111),(525,9076626847213594787892),(526,1035941177416278150),(529,8449478085502699847732),(530,76774168810668620150923305),(538,711654507393851420),(541,4612122911576070422557),(546,1022420481855488052),(550,15053020595190753755202),(552,923326993851793540),(554,1720444884026400827),(555,932334193106534532),(557,4685909891719199383600),(558,986377388634980484),(559,96718751479049958212427805),(560,8032705744873831707122461506551840),(563,2515281262251981731508037960089628),(567,16644735101),(568,9076667383459068690484),(570,136903559741526),(571,1139535514053419196),(572,9371981930071911170222),(573,140203236311079),(576,1139516820879081524),(578,1139542110049198132),(579,117106981371932),(582,16979525696),(583,1121500773101920308),(584,8486403099393105141824),(585,108211847831768195266109472),(587,8449437548707335872564),(589,959376132909613108),(592,609136019684333933425994301492),(593,1112492474402897972),(598,138553767657556),(600,262470492148165809933201719312),(601,262472305868950137102397882384),(602,10920936402533539455012),(604,71939277553794800009076881),(605,12987079838376689000521),(606,1116972980930379901),(608,1035947774888738918),(610,8302034753247350358161),(615,76473634920157584555679894),(618,954843394345042045),(622,626473526762809309505466318900),(624,8707894651365021622478),(625,3568292112821534100119627774984186879459794973),(627,7932987261437885997188),(628,8449478073406662443060),(635,6653432566578965862614287772098630),(636,138551887462453),(637,125909249663177),(638,126457260597391),(639,29319919527919614054105110),(640,423386198426517526),(641,1855551772463710237),(642,138555109081141),(643,1040432130579152948),(645,1139547059529613432),(649,999917878962077846),(652,1013428127551529110),(663,1031427681043161140),(664,1031448572971753524),(665,549700692145365843257385468049),(669,139102583242838),(672,16710893621),(673,138555176222816),(675,1139536614974103604),(676,959376676624957468),(677,108313439338637),(680,36573843402994766131421215),(692,136354744418390),(696,9335047913376740253780),(700,68010268680581851062206621),(701,1860056471602651158),(706,8523368657784919023751),(707,5132068671078403787905528015323292),(710,85772041486389),(712,17614238573113873849913672600012554271),(717,9298167940976811319452),(721,9408956492909435781240),(723,10470088757),(732,7932928714642998607924),(737,609124836751513567388557918260),(741,8302030245798761267240),(742,138549740380200),(743,1121531561642483764),(745,1135024213079326772),(749,1265581320789745686),(752,15436906723),(756,1040457422434017446),(760,860288146155643045),(763,1139497575264215070),(766,11806488200064071442464),(768,38387453524891682856165417),(772,9076811516241478590614),(773,125909249695940),(774,3579091739247060000800),(776,9408947487359112798260),(777,15237479035874883067945),(778,712789),(779,63477573991950504935607605853692813374),(780,9298194966416557285481),(782,53198639737299335484866695),(786,119996218165282677155168274),(787,5679337159514505195041872379568160),(792,10331293679546106830879),(793,116561118470208),(794,1720480069539602523),(795,1480779323962796200058799742124041),(797,32947139744644019507281964),(802,9335083938325132976273),(804,66498890031626626956189749),(809,8412417925680925843484),(810,12101528030948740333609),(812,9408839394920943370390),(816,10331293683944152965152),(817,1148541614467752086),(818,1144045712428351662),(825,15089999660526313381934),(830,1148536116775346377),(836,138552828133500),(848,153938138161183),(849,69217755442465906086699060),(860,2535563670948496279326200072478766),(861,1720444883556900943),(862,871594416375427377095636434975),(867,65967969625543085155113219779864035357),(868,21103644608692004916113431088352010269),(869,1144052860663316666),(873,1720444882952609847),(881,138555311210687),(887,1031444175731146949),(888,4685909894469454848032),(890,138550679355445),(894,7181353014),(898,4464580493529634553916),(903,446467747392665424327541270107945043017732),(904,153936527171616),(905,12101532530700077006889),(907,614083549412826601206813065336),(909,1823994134176776196),(911,8043730788922128744582),(912,116560447381558),(913,29319587378409656904007692),(914,1720444884026400823),(915,23689691144),(919,4685936917165254303791),(920,479138343962291102634094280808997119688736),(921,1860056471401144375),(924,3449113),(926,3514649),(927,3547417),(929,3350811),(931,3416349),(934,62644859323837023775130256417501741064),(935,423374102791970842),(936,3547423),(937,9076811514592278274246),(943,3449129),(944,1441187618913329169),(946,3547433),(947,1769972931565568044),(949,1783483730447679532),(950,2515281262251981731506388558430236),(952,1842030525603495980),(953,609138741132487128346504085672),(954,1842020080779714564),(955,1176501089039917271056484411686916),(957,11252991316006586122306),(959,139652204839037),(960,3449141),(964,123159530381408),(967,3547447),(968,12987079838376621506589),(974,3547457),(975,3252549),(977,8301967182756440096913),(979,3318109),(981,2810185),(982,3449161),(983,3481929),(984,3514697),(986,14942340130748496445506),(987,9076811514592278274183),(988,139654687866976),(989,139646433427509),(990,138555175993397),(991,756685010740740136),(993,3837386676580274069545),(994,102266460979345),(995,9371770235597569949822),(996,14905446628856175190060),(997,7932955736241568268447),(998,1441220604597764125),(1000,116561654906933),(1002,4685909895569302077472),(1004,1026900988382969956),(1007,954843394345042004),(1011,136903627808952),(1012,864771401797632064),(1015,3449191),(1016,3481959),(1019,4095636594410358423596),(1020,9335183031809378451618),(1021,1134987379439861884),(1023,1135012671898640540),(1024,3579060206902842753046),(1025,1143994578694602878),(1027,9371981927318366920809),(1028,9408879935014238273736),(1029,123159530176565),(1032,963850593599782998),(1033,819735405523927094),(1034,3416445),(1035,270245117116547080),(1036,16980418723),(1038,38387453479834795660148768),(1039,1035908187637710950),(1045,66527433064456),(1047,12986944728737727979552),(1054,125353989939216),(1055,53332153073695),(1056,136903559970902),(1059,9371594577066536345673),(1061,141574580417182622171313540291119479586848),(1062,572010484359241759),(1064,99135754568062822179741737),(1067,93096623225802064879067172),(1075,66525352763424),(1085,711649014467035166),(1097,9298059812248247607377),(1101,12987079838376689066049),(1103,8486403093895547002934),(1105,1445725305884500000),(1106,1008886589873487968),(1107,117661972242518),(1109,75564874335441879613825181),(1112,1121518367436087446),(1114,1013428127148531847),(1116,1031445275377049801),(1117,15237582618668124790857),(1123,1585335794821480477),(1128,7969961830873688367239),(1134,1026930674324283433),(1142,12986944723789791436832),(1148,869298643609600052),(1149,1117012568181407864),(1152,4685909894469454659606),(1154,7933045821429597528223),(1156,138552828133497),(1157,262474118076930293647676858374),(1160,116558702518300),(1162,11806353092076257116189),(1163,1860034479222349855),(1168,125356540403766),(1171,14905541226988472623148),(1175,12986944727638753157151),(1176,127008962617545),(1192,8486403079601895841820),(1193,1261055726500159496),(1194,572008833883758614),(1196,4464580475937247166496),(1201,15302557817),(1202,855785096552194183),(1204,1116972980930379896),(1207,9076784491345179041942),(1208,138553766936697),(1221,14295474228),(1224,954875284611965065),(1232,4990022473770143847950149580243094),(1238,138552692867125),(1239,12953510009),(1250,12101532542244949114885),(1255,4990042280206309504225031536951430),(1257,14130701413602044862537),(1259,1139514613868953628),(1263,1540287703718486089),(1264,5132068674705623946038599567777845),(1265,8227819867359624544288),(1267,1720444882952577055),(1268,572010485164548127),(1269,968375087236694163),(1271,3383639),(1272,463918595274367017),(1273,3383607),(1274,2547993),(1275,154485544902678),(1276,34088551710742),(1277,572010482681298975),(1278,2629913),(1279,7932928714643804070023),(1283,188574767759422),(1284,4685765758937125347336),(1285,10920940906132697063462),(1286,16913301625),(1289,3383679),(1290,572010484828979255),(1291,1860056470931382327),(1292,122414069741461540117299206),(1293,1067469668241670228),(1294,8523427196324475748404),(1295,8006751685094735937600),(1296,4685968444011913281567),(1298,1139537163924217958),(1299,35738288988177),(1300,38387453493361538668937248),(1301,9408668240540568117398),(1302,139103590695108),(1303,32038674262801896899411984),(1304,3579091739247999762464),(1305,3514721),(1309,8043748802220925706402),(1310,1026900988382969977),(1313,8191327264457543114887),(1316,8486529217774857560160),(1317,11474167580812160262173),(1320,9076820505846399418518),(1321,262470492037476332793191841836),(1322,3800452665382795550752),(1324,7933005284632488460420),(1326,1144019871287582878),(1328,105015844151461),(1329,3416373),(1330,74356907868128918866485383),(1332,40878142403238241188206586428999933984),(1333,1139536064413335652),(1334,3383655),(1335,950360688727212182),(1336,1026874047126208553),(1338,227055460081686),(1339,3579091739247999451158),(1342,4685765761687045324832),(1344,136903559987286),(1345,136902620446792),(1349,136903425769556),(1350,1396185707835744294),(1354,1031448573777617060),(1357,16711139381),(1358,3449175),(1359,69824827367455),(1360,1441221704109391903),(1361,136904500314208),(1362,257520848090832965900827885576),(1363,257520848017045989606123896840),(1364,257520848090832965900962103304),(1369,15302557821),(1370,1139531116677685405),(1371,11806488200064608370720),(1372,194072325898302),(1373,119996218210318675039674372),(1375,8523409190731657134287),(1376,1139534415213011077),(1378,3514711),(1381,15090697708023262289952),(1382,136353670496320),(1383,1589806406750928928),(1384,29319919527907518889558048),(1386,136901412487222),(1387,3579091732649990160401),(1389,31435023117833409923301384),(1392,1585381974309830688),(1393,1787965337157812228),(1394,8301823051074750234764),(1395,153935990202390),(1396,1261061224729329681),(1397,9076816018191838306482),(1398,3481897),(1400,9408852906269715611783),(1403,238048428613670),(1404,139101643669576),(1405,9150553435095270719608),(1406,4685968426419391750173),(1408,8191322758108935544991),(1410,9113547359708362563741),(1411,14610298737421724516418),(1412,125357211492416),(1414,74356059178275094828253334),(1415,1771072099553976254472),(1416,139654687867004),(1417,16711139452),(1418,75566055071195379098968221),(1419,9335016377178527531072),(1421,139103590695076),(1422,9371914350785645805694),(1423,69825498374175),(1424,127008023109798),(1425,71333560125763489279221905),(1426,22079078408),(1431,92368641007625),(1433,436899746758787080),(1435,9076811516241478590662),(1436,86871082803233),(1437,105563586043937),(1438,2287643984012358369288),(1439,436895897662758934),(1445,59847953106111429574983815),(1447,1261038134985228295),(1449,1396151622304055327),(1450,4685909894469454970912),(1453,1121531561441304760),(1456,1031448573777313925),(1458,1261048030589878294),(1459,138555175731253),(1462,314470321470415540720478142508),(1464,138553766936629),(1466,123314344747336099095494722),(1469,1035937873579024425),(1471,16913170553),(1476,1787969188669833225),(1477,74355727132375417770549383),(1478,8523224525002509566087),(1479,63473212971790566438557358302467293212),(1480,76473782525628771802038429),(1481,74356907868128919269482655),(1485,140203236565190),(1487,139103590449315),(1490,6494006103054195196039),(1491,1035937876733272169),(1492,14228357255),(1493,10920940922624901677063),(1494,9298194926832661831741),(1495,9298059818841827450941),(1496,1130533264211607716),(1497,1720444882482872351),(1499,563003285574426655),(1500,4361173682034490242070852326752391),(1502,414377899525931016),(1503,436895897662758920),(1504,1787965339640979460),(1505,1720444883154198590),(1509,1261048030455660551),(1511,1540287703248609299),(1512,4685909893919564873760),(1513,170428463505427),(1515,12987079838376621940768),(1519,896324638614970502),(1522,9335169515514481582200),(1523,1139528917520589001),(1524,9150589481488032718968),(1526,138552693194805),(1532,14647975838707683164191),(1534,1860056469454905366),(1535,139103590449316),(1537,115758115495227372037423126),(1539,9408965508355497582782),(1540,5030552625516973389041000359534712),(1541,9150553421901131186296),(1542,210015244132399),(1543,1720444882952527919),(1545,1040453574143418569),(1546,14905446628855839596585),(1549,9298127387684947132540),(1550,8228216236355917185054),(1551,1878069771338743868),(1552,153934379614213),(1555,153937466810376),(1556,65803925514002631188525785215066701853),(1558,136353803845717),(1559,8486484173537817460935),(1560,210015244607582),(1561,8449532134196792926344),(1565,1071986467176579217),(1566,188022797295635),(1570,14094897809208430420000),(1572,108312969494662),(1574,12101532540045925842961),(1575,1040449725718405270),(1578,76471568700152851159310493),(1581,140203236565127),(1583,66525352976425),(1586,1720444883154100286),(1587,7637744768021773295756),(1588,1040449725315408017),(1589,567044548113810799563835556045),(1590,170428664832031),(1596,257520847316002154761960103974),(1597,76473265944715673285705885),(1598,31435023117832310411673608),(1600,9150287690829337731133),(1601,136354743689336),(1602,138555109081189),(1604,136352394887288),(1606,1010196854899879905402200621122),(1608,140204376555640),(1609,292768064666337288),(1610,1396172513696210991),(1611,4685896368825488080928),(1613,38386863053418398291853341),(1615,69219231389185426411004063),(1616,16979329088),(1617,436900846270414856),(1618,1612345848116158543),(1621,1265581320789680160),(1622,138555109965948),(1623,1117012568382709880),(1626,138553766740053),(1628,609133602681357510002217107588),(1630,1139528367697477686),(1631,1148538315999994054),(1632,1026930677478531177),(1634,1396185707835744278),(1635,4685909879624235745311),(1636,84632482123891095309123606),(1637,122408425186410819356295234),(1638,1265545583842869270),(1639,119688342092277903713206338),(1640,1139528366354800704),(1643,1747456585514975276),(1644,140203236565158),(1645,1585320401457192977),(1647,828762947890700311),(1648,1144031963700273247),(1650,125907840303268),(1652,7342659926432953843847),(1653,4990042280206309504225034221305990),(1655,138555109965944),(1656,571992890495205398),(1657,4685909879623765975069),(1661,129757876101284),(1664,9076770979996407218326),(1667,12618036868861838041110),(1671,16979255381),(1673,257520848090801439051752808456),(1676,227054990180374),(1677,136354744500320),(1678,609126650177158998776142250116),(1679,138553498476640),(1680,4612122917624860639254),(1681,188022327394359),(1685,990910679573217413),(1689,1261061227816689719),(1690,153938137980950),(1691,1445708812404686877),(1692,136903425425461),(1694,7932955736241568268438),(1706,9335178530960543547549),(1710,9076770979996205965462),(1712,139103254282336),(1713,38386973864503722820165663),(1715,2398355985748178763798),(1717,1139548160719028412),(1720,9076798002144061571207),(1721,8191327264457945768071),(1726,74357461301979076927676551),(1729,4685864846377076645896),(1734,74357129229057803783684231),(1738,1130525566757953671),(1739,1585320401457225760),(1742,1035942826683719814),(1743,1441221704109490207),(1747,7563957791726800871560),(1749,9335047913926496157736),(1752,981889732597473426),(1753,77078245444448234050519202),(1755,12618144960200965808201),(1763,1139533859148005463),(1766,29058400278),(1767,572010483352567839),(1768,66527433064470),(1774,3800466176181677662239),(1775,1008926177124515936),(1776,262470492295739760873408970758),(1777,1000352269719158940293994381341),(1781,1040455773166313607),(1782,1648378493358686257),(1791,981897982156013608),(1792,136903627710648),(1794,14905446628856040955950),(1796,116561924391109),(1801,207263780880439),(1804,1026900988382969909),(1807,860288145685758111),(1810,16711442556),(1811,14228414585),(1812,15089914069593136472110),(1816,8264965591174996852832),(1819,9150409306713055330424),(1820,16912769145),(1822,1108012517094187174),(1823,9150598491985956544632),(1825,9150598493085333971064),(1826,136354542354552),(1827,9150337241971252297848),(1829,38387195238943407693439008),(1830,4685765761687045275670),(1835,138553498271829),(1838,572010484829003831),(1839,138555176239228),(1840,1540300897656692758),(1842,136354743648341),(1843,139104864944248),(1844,5054687129612434276374),(1846,3837283095438648672264),(1848,125907840344228),(1851,153937466892319),(1853,138555109081173),(1854,74959267587872811111186552),(1856,135805055565988),(1857,170435509936150),(1858,9297983259302731743356),(1862,62870046294216368882516103),(1864,139104864895072),(1865,108210962388052655999623236),(1868,5152356036976606814653965145800890),(1871,1026900988382969941),(1872,62870636653088118829883534),(1878,8302025743299115630788),(1883,1008892084880941089),(1884,1139540462795194525),(1887,549700692145365843807275499662),(1888,139099496185896),(1889,3579091732649990234144),(1890,3579091732649990430761),(1891,47833118335007),(1895,153936527368209),(1896,1130507972356915350),(1897,1139540463332327612),(1899,1035953272043544681),(1900,124809201172684),(1901,1139531116745236676),(1902,136354743648309),(1906,51682885238803),(1909,125909249728645),(1910,1589827299619561545),(1912,1265568126448885833),(1914,7563953288127307718796),(1915,1107986675685154966),(1916,1040457422299799716),(1917,125356540370998),(1919,45640786973547689859612680),(1922,14905446628856040898589),(1924,38387195094810625283792928),(1925,125354929758238),(1928,1117002668415320073),(1931,125355600846888),(1932,3837386685926659776553),(1934,71939609054679745840807944),(1935,3726535066004918345736),(1937,136354744402004),(1939,12986944719391476154397),(1944,8523427206229543993549),(1950,11806208965891655467037),(1952,68916298890444174362026125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a03bc4ed004d 0x338436f40a580aa 0xb3467484408227 0x2940b98e8100b6) (w 0x3cc70f80ff0d46 0xac41ef83b900f6 0x24029819d1676 0x292093c6931316)) (q (w 0x2a7c4ee86ad0722 0x174c4a28127111e 0x9c28f80f3134a 0x14c1ef83b900f6) (w 0x2600486930562 0x2ffc2f582cf1da5 0x1a4c03b83df0c7a 0x387c089800280a7))) (q (q (w 0x2203dc3610722 0x2232004c0530d1a 0x387c4ed8a1f153e 0x3cc052839106fe) (w 0x3a041dc84e50842 0x147c00489a307be 0x2a5434380270a5a 0x245c39a807880a7)) (q (w 0x39744ed8393111a 0x33844aa407981e2 0x250c1c1838113b6 0x26c4079836100f2) (w 0x3c41ef83b90a52 0x147c29689a31252 0x13a203cc0270012 0x64404b411380e2)))) (q (q (q (w 0x110402880b50172 0xb6442182ad00de 0x3cc08988ef03ae 0x147c4d185291362) (w 0x3be44e383df0be6 0x9c2968929000e 0x158c60f40518012 0xcac69a88690e6e)) (q (w 0x17cc31c81631316 0x2d6763888c812f 0xc4c10c801305f2 0x287c72e89db012e) (w 0x24a4078807900a2 0x3cc007800700a6 0x14a44d884e50842 0x147c29680091346))) (q (q (w 0x17cc7388e81004e 0x14654a867f07be 0x364029c0d112d1 0x9c296800900a2) (w 0x1461ef85f30cda 0x14b402881c700a5 0x170a03cc0270012 0x25e15884a103e2)) (q (w 0xa3410885f90411 0x1b6c03c8097143e 0x1f843b28a1300f6 0x3cc2ca85d50fd6) (w 0x271c0d583df0772 0x129c28f89a3018e 0x19c29489b10302 0x70447784d11086))))) (q (q (q (q (w 0x9c004852d00a2 0x1e633c84e50842 0x250a04bc6691b65 0x162c09b81138df2) (w 0x262c4348563012e 0x3cc33f807913b6 0xf7c1dc85291362 0x14b4004851f1346)) (q (w 0x1e61ef860b004e 0x1c6c03181f30421 0x1f544938c3d074e 0x1f844f787650b2a) (w 0x60c3f5873f00ba 0x1f8c40a86cf0676 0x294067896880bb 0x1ec02e89db0d5a))) (q (q (w 0x259c27287e11426 0xac40d589a3139a 0x38dc166841680bb 0x24bc2ca888d13b6) (w 0x147c4d180f30ba2 0x60c0e383df0772 0x14a429680091362 0x174434407b804e)) (q (w 0x1f8c40a86cf067a 0x1e42f5863900f6 0x23bc06389c70a3e 0xee402881c70382) (w 0x244d880f307be 0x17601385290a5a 0x158c03dc98b10d1 0x14a44d8805d012f)))) (q (q (q (w 0x17601380090a5a 0xbc422080d11c8d 0x29dc5aa80df07e6 0x32242b181770b2a) (w 0x262c21182fd10d2 0xf7c079805d1286 0x1440e385291362 0x14b428f80091346)) (q (w 0x19d202ec079004e 0xbf425087730532 0x49e15880c70846 0x14b400480a500a5) (w 0xac40e383df004e 0x14403c805d0cf2 0x2941c8870c814b 0x17433c85e5024e))) (q (q (w 0xee429480f300f2 0x1440e086cd07be 0x287a02ec0270a5a 0x276c1c18393016a) (w 0x26c203cc361142a 0x9c2968529012e 0x11a42eb40a58012 0x20543f58a530d9e)) (q (w 0x1cdc39f824906d2 0x2d60c18115167a 0x81c3f9879d0f99 0x11041f98f190c0e) (w 0x192c0eb80b500b6 0x259c2ef80af138e 0x60c6908273139a 0xcf472e89db01e2)))))) (q (q (q (q (q (w 0x1b3c6e6881a816b 0x164c05a85eb0c72 0x21a4041833d0b16 0x3b1c44680a51316) (w 0x3c40c18e5d13b6 0x1440e088ef00f2 0xf7c1dc805d1252 0x14a44d8851f1346)) (q (w 0x3cc013852d0012 0x322203cc42109ca 0x26c428f89a30b2a 0x9c29680090a52) (w 0xfcc39f8cc88107 0x158c2e884ff0fd6 0x1ec4d180f102ee 0x24a403c89430106))) (q (q (w 0x26c428f83df00ba 0x9c29680090a52 0x1fac0c08ae080f3 0x13444218ae90e7e) (w 0x1440e088ef00f2 0x268c02e892901e2 0x14a429689b10a3e 0x26c404b80270012)) (q (w 0x9c294852d0012 0x17616786d480a3 0x1dac1b383171229 0x123479e86c70bfa) (w 0x1fac3f0879d1426 0x5dc4ed85950ba2 0x153c2c088690dda 0xb7c33f88ef00ba)))) (q (q (q (w 0x276431e8bff0bd6 0x26c44e683df00a2 0x14b400489a30a52 0x1a64028c0270a3e) (w 0xeac1b0821480bb 0x1e5c494825507aa 0xba436a89e10062 0x276c33f877d14c6)) (q (w 0x1bb42f58857138e 0x1744ec863d0076 0x10841ef8a1f0306 0x268c29489b109ca) (w 0x9c28f852d0012 0xc60d5807700a2 0xc402ec7030a09 0x144013852d0012))) (q (q (w 0x14b402883df036e 0x37fa013c009004e 0x2e9c66083a31e62 0x34ac0608cb88063) (w 0x172c1eb87b70b52 0x2e9c1d180310d5e 0x147426b8107112a 0xa8c0b084c480a3)) (q (w 0x1a4c06c40778222 0x235c08280fd0f7e 0x16c4479887313ce 0x2014509858b0b5e) (w 0x236203cc0510d6e 0x494427870b15ce 0x147408382a309a6 0x1adc407873f01be))))) (q (q (q (q (w 0x177203cc07900a2 0x2cbc2538873031a 0x1dc218842d01d2 0x1de46f84f3078e) (w 0x235c03b85750b99 0x144c28a83f30d66 0x203c39f851d09ae 0x14435b880d0f62)) (q (w 0x1dda03bc079020e 0x444607824701c2 0x23641268aa11b3e 0x10c4034805f0e16) (w 0x20e4398377138a 0x145c35989e711ad 0x239c1e3808307e6 0x21cc2e5830509e6))) (q (q (w 0x162c2d885ad0b52 0x1e433188f300ee 0x1cfc3ce851d09ae 0x1ec44028a13101e) (w 0x237c02886b7101a 0x612028c37d020e 0x16dc0b44077895e 0x20e2ce837680f3)) (q (w 0xc61a5803111c5 0x8aa04bc68d073d 0x18f435780a5858e 0x23c46608ba70062) (w 0xd2c47186930d1a 0x1b0c12182408063 0x103c11a86d5124e 0x2d2c0fa81f111d2)))) (q (q (q (w 0x109c04387b50f7e 0x132c32180bd0952 0x162c03c80050baa 0x16c0328b2f00be) (w 0x3c9c5808103079e 0x8c3c88dab022e 0x1cfc5368a3310e6 0x203409488d70f3a)) (q (w 0x184059880f100a 0xc8447980310d6e 0x5dc04b88d90d26 0x135c46d889511d6) (w 0x1a34478834b11c6 0x213c02888e511be 0x9c78b40238762 0xc676080238046))) (q (q (w 0xc406b870711c9 0x173a011c02311de 0x1bec20a40318d4e 0xe72028c02311c2) (w 0x2682011c0510046 0x19fc34086c109f6 0xb5402082d680a3 0x17e69b845e8083)) (q (w 0x21fa03cc69f1325 0x341c4d140878d22 0x6c26040979302 0x16a447d40b391f6) (w 0x30601e8962816b 0x1e5206bc6c10da9 0x37ac01141258e66 0x1c6c13741278c52))))))) (q (q (q (q (q (q (w 0x1b44b441379842 0xbca0a2c02300e6 0x1e7c27b4169843a 0x34f20b9cb070966) (w 0x61608281f1072a 0x16420c6c52f0045 0x21aa099c7310266 0x269a0c7c293031e)) (q (w 0x246a0c8c9971a1e 0xfa4672419d8d22 0x343c41c41b5801a 0x10c00241b7906e) (w 0x1945e081308087 0x28cc08b81111e4e 0x300c36f41318e7a 0x7ce45389a283e3))) (q (q (w 0x8a0fac2270045 0x70401141fd8552 0x81e32988588383 0x59a104c3a50919) (w 0x24a444688690ac6 0x2624016897682cf 0x2ca016c9b5123e 0x88c01140b398d6)) (q (w 0x3c4741860e842b 0xb6c1f9847a8433 0x86405783611c26 0x1e3c354865701e2) (w 0x94c51d40af901e 0x86620684d717ce 0xebc1b382890ee1 0x8762fe8e290756)))) (q (q (q (w 0x5740ac809b1cf9 0x103c0f2816882b3 0xbfc158837b004a 0x262c4c4415d837e) (w 0x67c4d881698d22 0x1bdc42f88830732 0x6fe0ba816b0306 0x220c111c0d31c61)) (q (w 0x5d40df86f710be 0x10d20dfc18302d6 0x5ac441422782ea 0x60c11142358306) (w 0x9360c18eb68447 0x94e4218691106d 0x1a3412ac701111d 0x1a44153426f82d6))) (q (q (w 0x3a3213dc0ff04e7 0x554009813f0992 0x48c17580490f46 0xa6604d867b0cee) (w 0x1a4453083b70751 0x387c1c783510946 0x5fc129829905e2 0x262c13d82730022)) (q (w 0x58433b867b0246 0x48e13786b50256 0x1f7c07f8b8b1d19 0xac40698089019a) (w 0xf7407f82a68533 0x4ac45782991c3e 0xa8e0248e8c8533 0x94c26986910531))))) (q (q (q (q (w 0x48c13786b502c2 0x20ea091c98b02fe 0xa945dc426f8306 0x34c0448183114a) (w 0x33477b83dd1c3e 0x58415886b30206 0x48c0bf826f046a 0xa640c1816e8533)) (q (w 0x29845d241238246 0x101c04488a507de 0x387c1c780d3019a 0x1a9c0cf82f70836) (w 0x60c15888b71362 0x9bc11a812302c2 0x5be11a822302fe 0x21604f808515c9))) (q (q (w 0x88e06987071c6d 0x1c1c14cc16b1119 0x88e091816f0446 0x262c24b883d106d) (w 0x1a9c0cf8ef71c3e 0x48c0bf8b391086 0x1c1c0b742a98446 0x390c0458e8c8587)) (q (w 0x32470f853312ca 0xb1e26988cb0136 0xb1c06980cd12d1 0xaa40b582c3111a) (w 0x584091816f0446 0x5be0ba88688247 0x23405b8a6107d9 0x36c40ab85b30032)))) (q (q (q (w 0x4470f80ff001e 0x3a8200cc09b071e 0x12417b84a3049e 0xac400c845300ea) (w 0x4470f80ff000e 0x96c05b40078136 0x26c269800704a2 0x9340b081750352)) (q (w 0x48c11380111c3e 0x1a4434680f4800f 0x5bc0ba886310ba 0x1c1ee819f0d66) (w 0x89c15880ff171a 0x121c48840078246 0x1e003812302ea 0x1c0b787070499))) (q (q (w 0x1a340b740078246 0x21aa00cc0070602 0x9340ba80190e02 0x1d6152825e8033) (w 0x1452046ce271195 0x148c2bc896f0e3e 0x3d62d888b50a32 0x2ec04d80d300fd)) (q (w 0x22426982a50192 0x33407a85b106ba 0x23412986b30206 0xbfc18081611316) (w 0x2360bf8019000e 0x25a207ac0d302b1 0x390c04580d30546 0x134c15882fb01ea)))))) (q (q (q (q (q (w 0x54c71f814681eb 0x22415280c918ce 0x134c1ca8e1f080e 0x22c1e982408247) (w 0x3d472180c9160a 0x25a471b81590136 0x3d609184d301a6 0x27c572808b1c85)) (q (w 0x54e269840702b6 0x48c0a980cd01e9 0x26c0aa40f59086 0x4ac4c5827304f6) (w 0x9cc09f80b08247 0x1f14058c12b1316 0x48626981230242 0x22415280b1028d))) (q (q (w 0x22626981211c3e 0x5c1e182e50d15 0x4c76c82e102aa 0x16cc2d581410116) (w 0x56c04f8ae5010a 0xac41a884071c3e 0x15dc484408589a6 0x3d438080850112)) (q (w 0x1c180801902fe 0xac0df808d02c2 0x1c180816101ea 0xae380817f0032) (w 0xc040158e391195 0x62015c701000e 0xc0401589b102d2 0xa6200cc183000e)))) (q (q (q (w 0x1c18080190d1a 0x6411a816b04aa 0x21f40048086800f 0x1c04441400990ce) (w 0x17dc0048a708033 0x223400380230032 0x902004c88f0df6 0x14bc0dc85e10576)) (q (w 0x106c283840f07da 0x57443d80fd09be 0x1acc00482ff13fe 0x1bec44685f71102) (w 0x26158888f10e2 0x252200cc5471479 0x2fe43b5402b98be 0x247401e8cbc810b))) (q (q (w 0x2265d886d4810f 0x12f2046c5810ae1 0x3a7c3ef40b18e0e 0x2c438088ce81eb) (w 0x1bec46540b1877e 0x48e34a87d88243 0xefc51e88cb1c4a 0x2c6c34c87fa827f)) (q (w 0x54e1e28c49027e 0x1a940d386f31d31 0x55e00d823d09ae 0x8cc17483011139) (w 0x1c240a988031142 0x207c05888a50de6 0x3cc0ab88110036 0x4fc1e28c491636))))) (q (q (q (q (w 0x2c6c3fd84d5077e 0x2c609f8c49078a 0x25a43468b1b119d 0x31241df813f0162) (w 0x2e7c51e40b1878a 0x1fec09087fb0162 0x48638388a481e7 0x386405883c51459)) (q (w 0xf437d88fa827f 0x3cc228845708ba 0x28b453840f38ff6 0x54c00c802282a7) (w 0x229437d8969078a 0x20443fd80b102f6 0x663fd813f01e6 0x2292079c72f1c09))) (q (q (w 0x24c15a413f94e2 0x55e24382a682a7 0x9ba0acc5bd1ae5 0x61c14a415b82fe) (w 0x5a62278f3082bb 0xc9207dc6ab01f5 0x2edc049417f8996 0x6a615885c2834f)) (q (w 0x92a0dfc62d0c75 0xdb41c342238c5a 0x8d62c983f4844f 0x14211ec6210c01) (w 0xa8401140519032 0x6ee0dd80228497 0x8a0dcc1b90045 0xc24011424f860e)))) (q (q (q (w 0x94e155802284a3 0x8a12ac2970045 0x1b4011407380e6 0x1c6038802280db) (w 0x8a12dc2ff0045 0x79c01141e583ca 0x7a60f4802283cf 0x8a0f6c1ed0045)) (q (w 0x70c01141bd837a 0x86e10d80228387 0x8a0f5c1eb0045 0x87c01140918122) (w 0x8961128022843f 0x7da011c2210045 0x7fc0fd41f783fe 0x7260ff81c883f7))) (q (q (w 0xc4a0e6c1ff0399 0x7fc03f422183fe 0x7fe0ff831080ff 0x3d212fc1830d8d) (w 0x2c41e28a2d0032 0x3d634680198ff6 0x17ba137c5bf0cb1 0x1a6400c42738382)) (q (w 0xa5634b801884f7 0x2c41e2827b04e5 0x1f7c16687e6852f 0x96414b81c9052a) (w 0x3d44b485eb0bde 0x48a07ac0b1078a 0x6434c80190382 0x72613a81f68247)))))))) (q (q (q (q (q (q (q (w 0x1fa207ac0f51021 0x1bcc40182e90e12 0x486090801b103e 0x8e41f781fb0245) (w 0x1b8c36582e105e6 0x8cc1e1845d0d16 0x1a9c18087090de6 0x1f7c09088130562)) (q (w 0x6436683c5052a 0x48613d89690036 0x2c41e282731d3d 0x9ec04887e70fbe) (w 0x2c6090881112d2 0x4fa07ac12101e9 0x2c4090827b0e0e 0x1a34058c96901ea))) (q (q (w 0x303451740198032 0x486003886681eb 0x2832091c02716e1 0x9c4c1413f804e) (w 0x8ce0f5801883ef 0x96628d84370a29 0x17b41ed867917d2 0x17cc1f18c0b0be6)) (q (w 0x273400d89c284f7 0xa5e37d8944852b 0x16746b142998e12 0xa8e32685fe8543) (w 0x902152c7091279 0x2d2153c24b04aa 0x3544c940b58b5a 0x18fc1f285f28553)))) (q (q (q (w 0xad626b8eac8557 0x5a45bd86930381 0xaee29484530556 0x57a161c45302d1) (w 0x30c2ec827f04fa 0x36c2c686750cca 0x210c04582530dee 0x1cf43188ecf111a)) (q (w 0x250c19b82c10f06 0x1c2c061c4c7089e 0x70c0e0870113b2 0xaac31f84830356) (w 0xb0c4e38623098e 0xad415d89a31302 0x14ac294857307ca 0xfe40758d1881b7))) (q (q (w 0x155c244817282bf 0x1ebc09c89df0866 0x1cd439d874713de 0xcf41fc81170e6e) (w 0x5bc434870113b2 0x118c24180810116 0x36c2f184e50b8a 0x268c4e38967139a)) (q (w 0x250c2b983e5056a 0x14a44c0806b0e16 0x20626480a90a56 0x8440ec80210e1d) (w 0x2a743af8bcf1416 0x1eb432a806b07f2 0x20631f80808043 0x27640bc833700f5))))) (q (q (q (q (w 0x843cc87610e02 0x13940408843051a 0x271c4b380db0bc6 0x15cc1f282b51346) (w 0x1c2c4a185291302 0x30c4ec40818a56 0x6ac0e181c10e02 0x131c31f84830be6)) (q (w 0x15cc1f282b51346 0x1c2c29585291302 0x11405b40818102 0xb0c04040458176) (w 0x1fe012807e8103 0xbdc1b086870c2d 0x7b453a80df05e2 0x2de50989ef0d62))) (q (q (w 0x2292061c03d12e5 0x340206dc0d901a2 0x70c5b0413999d6 0x166c21f41c38bbe) (w 0x377c5f383d909e6 0x76633e84d7197e 0x22dc0ec840d0935 0x10340238d0083b3)) (q (w 0x36e35581d901b6 0x76668e88d10161 0x4e213ec24f0d7d 0x12c680413989ae) (w 0x1a9400d84d7139e 0xbd413a81fa8097 0x9d615c80fd13d6 0x89213fc02712ed)))) (q (q (q (w 0xad617882f70be2 0xaee14487c905a9 0x87a160c06d0c39 0x1b72161c2f30326) (w 0x9f2163c3710c9e 0x9fa13ec6a70a5a 0x9fe4d58a490c3e 0xd2447c81e50351)) (q (w 0x9040dc81f48353 0xa2a167c1e70092 0x38f216cc619004e 0x7042f942db83d2) (w 0xb86377863f05bf 0x62172c2cf043d 0x3600b8013001a 0x4e0de864119f5))) (q (q (w 0x5e32381bd0bd9 0x6ee15a81bb0465 0x16e20dcc1b907d9 0x8ce12d81eb020a) (w 0x6e612d83530371 0x301a15ace290899 0xee433f83930cce 0xbae2df827305be)) (q (w 0x32179c6ed16fd 0x1cfc35042f98142 0x6217fc80f05f7 0x2e00a800b0022) (w 0x902008c2b305a1 0x5b460e40158c22 0xc1e22282c4860b 0x2c8a159c2b315d5)))))) (q (q (q (q (q (w 0xc261aa81c50c8e 0x722099c2c90265 0x34d20e4ccd918b6 0xb4c04c871b01c6) (w 0x4060808d8c8617 0x18da188cabb160d 0x76c782431380d2 0x4ee09d85a683b7)) (q (w 0xb0218bc56d0019 0x35400680190116 0xc861f582ea8583 0x464782801d0621) (w 0x13ac793854d0f6a 0x1b141fe80fb10d6 0x260c0c184d70a72 0x3ee447873f13a2))) (q (q (w 0x40408cc0d10031 0xfac15580fb001a 0x325424981c105d6 0x28cc636888f141a) (w 0x2014406878f14da 0x272449586b7101e 0xbcc26b86ab05b2 0x60c37686930132)) (q (w 0x8e0e0802281f7 0x3ea160c1870581 0x1bb468f40fb8d1a 0x251409f80fb0623) (w 0x1a3400582f30dda 0x35c424d851081f7 0x2c26b86ab0a3e 0x3ee37c80fa827f)))) (q (q (q (w 0x177c12b81e90029 0x283400ac00b19b2 0x135c35580fb0d26 0x174a07dc2f30dda) (w 0x126c28d41e98466 0x62191c00b09ae 0x8cc19180fd01b2 0x1aac17980fb0d26)) (q (w 0x1a3c43040fb8dee 0xc960c188668647 0x3ee376894501f6 0x3ec19dc6ed1305) (w 0x1a4c179813f0df2 0x62a07dc3110d1a 0x2cdc28e84d715e2 0x2c17986ab01f6))) (q (q (w 0x1bb41708a0c81f7 0x16ec2da800d05e6 0xc1209fc69301f6 0x11403f418b8306) (w 0x132c156817f0116 0x5b40c588291092 0x219c006816102ee 0x1adc4068a3319b6)) (q (w 0x16d42dd858b0dae 0x18ac21080fb0b7e 0x3ec2d78311027e 0x2dec0b488dc80ff) (w 0x2164463833a82c3 0x1adc4068a331316 0xbcc03f86930b16 0xbcc09f816101f6))))) (q (q (q (q (w 0x3ec2dd85b5001a 0x29640e88018827f 0x13cc068898b0b36 0x147c06c8be707b2) (w 0x135c3558693027e 0x16d400685af05e6 0x4fe00580fb0b76 0x147c349898b01b5)) (q (w 0x16bc03f813f12ee 0x46a03fc2f301f6 0x36e0a7814d017e 0x61c6d382f90171) (w 0x3ec25f800c81f7 0x1bf208dc2531b4e 0x2c6a09fc62f0e4a 0xa2c31e814d9da6))) (q (q (w 0x3bd4006414f9dae 0xd740aa85bd0282 0xd1c1ab8395013e 0x2c55a81870206) (w 0x3242de8ebe813f 0x61c08184bf0142 0x87422640c98016 0x5062c784ab0b92)) (q (w 0x5565b6821714a5 0x1e6c39c8a330d79 0x61c08d41618f32 0x98c57b416d80b6) (w 0x1944370881d104a 0x210a0bfc36d0b32 0x5b6767811702da 0x2094133875101b5)))) (q (q (q (w 0x8a43278155103a 0x12a43268a2881b7 0x1a0c36a41558b32 0x1fac3f984928317) (w 0x31ec33f801683a3 0xd1c4de863d0daa 0x333469a40178016 0x1cfc0b6888c842f)) (q (w 0x2f0c29e88250e9e 0x60c1b685390b1e 0x19dc4f0421d9302 0x37c3ce851b0756) (w 0x3c446268c7d0f66 0x19d425f8c2f1086 0x2ad45f488fb0cbe 0x5c12a8b1f111a))) (q (q (w 0x11b434e89bd0c7a 0x8743b6846708c6 0x4ac36689c702aa 0x60c26b8967139a) (w 0x1bb44ed836d1302 0x8a62a7869f1326 0x1f6c2ea8e29159d 0x159c2cc84a902fe)) (q (w 0x146a0bfc36d0eda 0x31a42088f111dfe 0x260455a8be911f6 0x2c7c44642678d5e) (w 0x118c23684ab04ce 0x1b34114821d02fe 0x135c4b389cd0256 0x260437689db0306))))))) (q (q (q (q (q (q (w 0xa8a114c69f1326 0x90c09742a387ee 0xeac44689270206 0x90e00589cd1b9e) (w 0xccc71489270311 0x6264e381ed0486 0x1f843ce8a6d0546 0x1f6c3d385d50fd6)) (q (w 0x1db42b385990952 0x28ba121c967139a 0xeb403b8333065a 0x208c3ce8a330756) (w 0x1de2c78bc3104a 0x33c12980c90581 0x3c442578ca28547 0x9aa156c9811086))) (q (q (w 0x2094410879d0fde 0x9ae4e68bc300ee 0x1b0c32d83a11da1 0xaa44f0867515f6) (w 0x2c8447d86430996 0x373c13589c703da 0x94c151888d06e6 0x60c29c858f055a)) (q (w 0x26041d286ed13b6 0x193c517426b9326 0x28a4199832d0152 0x16746e78171055a) (w 0x2c2054c183139a 0x2fa447d810101aa 0x1acc26b8ab5019e 0xdcc05441019326)))) (q (q (q (w 0x1bb44ed8101111a 0x40613487f68153 0x5c45148333065a 0x22342ce83731b9e) (w 0x2a44e382670583 0x1124231846d0956 0x8a4494826b0486 0x135c09586cd1302)) (q (w 0x264c37689db0306 0x9c76e40a98d3e 0x1f8450986ba8453 0x90e25485990baa) (w 0x17543f5879d0312 0x166425487db0f4e 0x5fc3b685671252 0x68a0bfc967139a))) (q (q (w 0x1eb421741898b3a 0x29f41d585fb0f32 0xd460541a386da 0x19fc28d8b1b0bd6) (w 0x3c440d189e10cee 0x197c33a84bf185e 0x26f400b863d04aa 0x276c26b89c70c36)) (q (w 0x2fa411489810dda 0x68201acab511f6 0x2c843578f11039e 0x23ec01a8c690822) (w 0x6244468ab517d2 0x8a44ed84d706da 0x19d201ac1830dda 0x23ec28d865f092a))))) (q (q (q (q (w 0x223455a810317d2 0x5c31e8255109a 0x276c26b861b137a 0xb020c4c6b30dda) (w 0x7b459088fb156a 0xd44948189138e 0x1124231846d0956 0x8a4054898113b6)) (q (w 0x1a7c4c981830dda 0x113c0c440358a9e 0x210c34384af09c2 0xdcc44682a30f96) (w 0x9840f2807706c2 0x186c4de80170c7a 0x8a44c089db139a 0x62629c81830dda))) (q (q (w 0x27843fc8a5d1da1 0x276c1d281491b9e 0x19fc5c841498016 0x4bc00c8231024e) (w 0x26f40a4888d019e 0x190c154816915f6 0x271c0f68b2111f6 0x14e410e89290312)) (q (w 0x2604054803502fe 0x153c37689db0452 0x264c0c1812b0d9a 0xd637d800b0d3e) (w 0x5f422f81310f35 0x19941ac8d6a8153 0x3b7427086750cfe 0x5a476e4127874a)))) (q (q (q (w 0x190c2658253024e 0x2fa42db85bd055a 0x33cc446817d0b16 0x49e43486ed13b6) (w 0x94c125819b1d7d 0x18f433a41498016 0x367424f8edd02ff 0x22344948b01083a)) (q (w 0x5242d3886919e6 0x2c0408185c509fa 0xe944c080a91252 0x135c4e68967066a) (w 0x1bb44ed8cf3111a 0x4c76e414990d2 0x40c0a481ed025e 0x27340548929024e))) (q (q (w 0x33cc446833512ce 0x260443486ed13b6 0x86438b40138016 0x147c5f38d2b17d2) (w 0x276c679888d0026 0x2c26b88690dda 0x153c434855d1326 0x117a009c6fb006a)) (q (w 0x141201ac335024a 0x118c00641258026 0x1dc3b685bd0b6e 0x2c7c3978155111e) (w 0x93c495803506da 0x139402c87e70b16 0x27244e8896b0a9e 0xd600581830036)))))) (q (q (q (q (q (w 0x387c12082b705e9 0xd45f640778016 0x2dc201acb131306 0xd42a78bed1172) (w 0x4e00981250d32 0xd6087816911f5 0x327a092c5b70019 0x30540b841278b7a)) (q (w 0x1db42b384a90f4e 0x28a40808170825f 0x5261b984490956 0xdcc510826d18f1) (w 0x1d4401f81e282d3 0xfe3aa88250eca 0x4043b380ad034a 0x18a40d98169050a))) (q (q (w 0x1ac0c189cd137a 0xcb419983731302 0x271c01a89db1b9e 0x112c29c853d0dda) (w 0xccc1968149025e 0x60c4b389cd1b9e 0x162c37689db09ca 0x4c4c0869913b2)) (q (w 0x1db42548ec28313 0x13940c18967139a 0x205a0cdc0130d32 0x60c01a89bd0366) (w 0x68655a898100d6 0x68e04584ef07cd 0x78e31480351379 0x13cc2c28bdf1a01)))) (q (q (q (w 0x61c04581a3028e 0x302c0d0832b055a 0x6244468be90552 0x21a426b84e50306) (w 0x27642c589c70d5e 0x2c2a780130d32 0x1a6464841898452 0x6940d9803e8343)) (q (w 0x4044de8767015a 0x78c0b48035050a 0x4bc22585390a7a 0xdcc199832d0292) (w 0x6844ed859d1b9e 0x60c4b389cd0d32 0x304c4c0806b09ca 0xfe00989c70312))) (q (q (w 0x3406a81a303a9 0x2ad40c182ad18d2 0x99a056c00b1826 0x16643b6846308da) (w 0x276c056858f0b8e 0x223455a81e30dda 0x6246098981007e 0x2734009854f138e)) (q (w 0x135c272818312ce 0xfe434869913b2 0x4bc233846d1549 0x1e7439f8136815b) (w 0x209407380e1025f 0x2b429e8bc303e2 0x373c1b9832d02aa 0x2b6311806b0306))))) (q (q (q (q (w 0xd1c63d81cd00e9 0x132c1f383d3024e 0x61c06a808b0c86 0xab4056888d17d2) (w 0x153c2c586ed13b6 0x13940c18967139a 0x2604434869913b2 0x1d6005803f0026)) (q (w 0x18d2056c59d0159 0x1cd404d813b1426 0x33c08b8c0b0032 0x12ac0cd409b81aa) (w 0x60c156809b1d8a 0x2b4446806b10d2 0x260403a81a113b6 0x27344b384e5007e))) (q (q (w 0x1c4a03ac0130d32 0x16643b6846d164a 0x276c03a858f0b8e 0x260403586230342) (w 0x1a644b389cd0026 0x8a401f84e50306 0x6ac11589bc807f 0x260403588171e3e)) (q (w 0x313a03ac3350306 0x135c03a851f0c92 0x74427140758256 0x1cfc376879b13b6) (w 0x1ac31181170e7a 0x60c4b389cd1302 0xcd403a89c70452 0x153c01f85610aaa)))) (q (q (q (w 0xfe34c89d90026 0x23c0a3811f0161 0x23ec321808b02ba 0x1d62688ab5030e) (w 0x18f44988eb90019 0xfe01f8078811f 0x6c34c86fb1391 0x223a058c03f0137)) (q (w 0x9c0938983015a 0x26544df8059035a 0x2c2a7896b13a2 0x2c4589812b0df6) (w 0x1a740098699007e 0x169c2c681388027 0x135c2908d2b004e 0x6c37d8995137e))) (q (q (w 0x4c2a7869d0d4a 0x4e34f803f0d32 0x150201fc6f31369 0x3c13a40598026) (w 0x1412007c6a50036 0x16400989b10e02 0xeb44fe86608027 0x2b6036801880b3)) (q (w 0x2b5a058c6f713b5 0x2d9a073c4af0302 0x123208fc6fb0026 0x1a7c4d640138026) (w 0x210c7888d12826f 0x4c28241399302 0x16b41764013823e 0x1945df411f8b52))))))))) (q (q (q (q (q (q (q (q (w 0x12bc599413b87a2 0x51e4c088431e22 0x2a40a4c1a113b5 0x250c19a8967139a) (w 0x3c9c1af415d90d2 0x1fac19489150ba2 0x1cf439f8a630f36 0x5a619a81830e6e)) (q (w 0x24541d7836701e9 0x284c3c087970652 0x4d43a287490e8e 0xe40328005017e) (w 0x33cc0b48ae7022e 0x52414383350306 0x259c4e6801309ea 0x174434815d1286))) (q (q (w 0xad207ac9811362 0x175c25d82630956 0x2a345e183ab156e 0x27cc509879b0fd6) (w 0x60c39a873d0e7e 0x12ac2eb413586da 0x2f043cd8ccf1466 0x60c6b383ab15a2)) (q (w 0x2ad40b6415d86da 0x223409a869913b2 0x259c4e680130542 0x26c44a181490306) (w 0x2ad415141699302 0x9a4070831282db 0x1cfc1d68111022e 0xccc0b287eb0f3a)))) (q (q (q (w 0x373c1b9859d047e 0x5b428240e18306 0x4c0a380e1111a 0x250c4c0818312ce) (w 0x5240b489291362 0x2ef41e383e68293 0x2f9447d805b0116 0x25bc0c380c90236)) (q (w 0x276c070888d0206 0x1a5c0a389d90dda 0x4c0a489930a6e 0x26c44a1818312ce) (w 0x5a449486b31302 0x1e2070c05d01ea 0x250a070c0e10452 0x5044ed405d80ba))) (q (q (w 0x27642eb86ed0952 0x1cfc34c879b0fd6 0x1ac30681170e7a 0x259c4e680131302) (w 0x26c402e82290306 0x25bc00640e181c2 0x46e35980c901eb 0x32403acbe500e9)) (q (w 0x38403c409f813e 0x326005824080f3 0x101a070c00b068d 0x2c47c41478016) (w 0x5a6005840e8293 0x31ea0b6c00b1475 0x2c24d41898016 0x68600584dc8337))))) (q (q (q (q (w 0x139a0d1c00b1c3d 0x2c21141a58016 0x64e00581928367 0x7620e6c00b0f89) (w 0x2c15341d58016 0x78e00582e483b3 0x6a20f6c00b05d5 0x2c16141a98016)) (q (w 0x86600582ce83e3 0x1e2005c00b0641 0x3ae203cc5050e02 0x83a10ec9bd0c7a) (w 0x5020e9c1d3181a 0x15cc006414193fa 0x272208fc5ad023e 0x1dfc4ee423f8d32))) (q (q (w 0x17cc23c89908483 0x92c32081bd03ea 0x9740fa41bd8462 0x1c2403c4231843e) (w 0x976383880a8497 0x92e12583fb00f1 0x57438d858b01e5 0x37c07180651162)) (q (w 0xdb409a89f9022e 0x60c0ee89dd13a2 0x8fc04c86f50d32 0x93c27c87bd0036) (w 0x324a079c7e70df6 0x265c1b6815d00ca 0xb4c04c8183131e 0xcdc5f640658d3e)))) (q (q (q (w 0x4da032c0650df6 0x3ce07981358df6 0x60c3068141022d 0x277409bc4a900d6) (w 0x13d416986fd12d6 0x8fc3118a690d32 0x1bec26b86a50036 0x1bec27c81830a42)) (q (w 0xe9407987e703fe 0x2cca0a0c6fb0f7a 0x4de0358183026e 0x1bec120869912d6) (w 0x3cc27a80650dfa 0x9740a087d10282 0x92c03c80130282 0x2dc2009c0790de6))) (q (q (w 0x4d434c80270df6 0x23ea009c0790026 0x4e2032c0b30102 0x142a03cc8430302) (w 0xec28240818452 0x3ce30a89928167 0x45c5c48eed1851 0x3940c185951de2)) (q (w 0x259c73381358476 0x268c4c0805d139a 0x29420a0c5050026 0x106410d8b1b0cf2) (w 0x794051828105e2 0x5c71b8019072a 0x160406785e301aa 0x3d0476d40178a16)))))) (q (q (q (q (q (w 0x51407d80bb1b4e 0x1e44258187094e 0x259c00b89bd0c36 0x33c4d1898107f2) (w 0x22aa00bc9290a16 0x76407086c3071e 0x1654494801704aa 0x399c0c189a305d2)) (q (w 0x4c29a869913b2 0x26c40a0886900ba 0x165c2804017938e 0xfe400b888d01d6) (w 0x4c4c089a3138e 0x2cc02e89b10306 0x183200bc0131346 0x4bc3e9407988ce))) (q (q (w 0x2aa407280791b6e 0x24c2ca814b071a 0x1ac311823507f2 0x50473380798306) (w 0x259c4ec803b138e 0x260402e89a3139a 0x1a6400b89b10026 0x20200bc6991c8a)) (q (w 0x5e28280170026 0x32ac23389ef1cc1 0x20fc73b89010e6a 0xee0c1809301d6) (w 0x5c202ec3950635 0x28c2040c4af051a 0x2a9a059c17d0ac6 0x272a05dc55f0956)))) (q (q (q (w 0x843cc40d5884a 0x5c00982be8043 0x1a6414c801681c3 0x1740dd807681f7) (w 0x2b202ec25303ea 0x150a02ec05d00e6 0x1bec34c892b1cba 0x2a6c00b80e101f6)) (q (w 0x33c02e4073802e 0x37c422888f030e 0x274428080e70076 0x16540c1868912d6) (w 0x260c1fc813510d6 0x27444b5868904fa 0x6c00985431392 0x1c1c37d86f301f6))) (q (q (w 0x1cc12786a701c2 0x5c54d8699002e 0xee37d80168027 0x24b202ec09b002d) (w 0x9c4e040738de6 0x2b6379809b930a 0x39e19a86c9026d 0x1ef2097c7071355)) (q (w 0x39c03c41358076 0xef43d5865480f3 0x274c61840e78776 0x1a6403c41378c5e) (w 0x188c2ca80e7026e 0x1e409a801680f3 0x384009805d01f6 0xec09184f88027))))) (q (q (q (q (w 0x25da009c0130d32 0x26a201dc0270e0e 0x34e202ec03b0e0e 0x1eec00b869f0026) (w 0x4c37980168027 0x5e0bb81308027 0x5a009c6930025 0x242a00bc2d30132)) (q (w 0x2f043a040418082 0x336c2c5874c80f3 0x3ee51289c881c3 0x27443928703127d) (w 0x48e31786fd13aa 0x5ec56081a5099d 0x12bc07041358d66 0x1fc49640e18302))) (q (q (w 0x10c2184141923a 0x1fc4d24043822a 0x1fc448414593ba 0x1fc49b414b9102) (w 0x1a4070415d928e 0x26d2034c80d1466 0x26ca070c99900fe 0x21c49541719b8e)) (q (w 0x5ee58b8944810f 0x1e44665882f0f69 0x6ee0be81819e4e 0x1acc07e82b91619) (w 0x7fe087831483bb 0x20aa10dc57d062d 0x203c39f81110072 0x1fc4cd40398d6e)))) (q (q (q (w 0x68c3e541119382 0x23e087808e8453 0x2160b585fd0109 0x5ae49989af1231) (w 0x241211dc1530df9 0x39c4342800d02da 0x54c4cf423f9636 0x646179819082a7)) (q (w 0x25cc48c813512f1 0x30e0618974826b 0x2612120c5bd0249 0x265a125c97500fe) (w 0x157c646424f85e6 0x98e2fc872484bb 0x4f648d813d1269 0x99e4e08cfb1395))) (q (q (w 0x9ae0dd8f0509c5 0x9b600983551aa9 0x9d606480130565 0x43c16d82730dde) (w 0x4c35785df04ae 0xa064c5886a84e7 0x2744139828b00c2 0x4c0138145134a)) (q (w 0x9c4c1818310ce 0x24ac43381e8850b 0x26940c1828503d3 0xa1600980271306) (w 0x260c20288bb1009 0x31c01384f501f6 0xa1427a8e5d010e 0x136c08542878026))))))) (q (q (q (q (q (q (w 0x2e6c35481c3002a 0xa7a00ac01318b6 0x2e6c24e8015015e 0xe9418f80fb1012) (w 0x277414284f50b8a 0x560138983050e 0xac451580d91d09 0x48412d40af8026)) (q (w 0x101417f888f015e 0x5404380c701f6 0xa1427a80271306 0x56009828713ba) (w 0xde416b8bd3005d 0x1e743c7873f156e 0x5d435b8959101e 0x18ac139402f86da))) (q (q (w 0x7a2057c98305b2 0x260c0ba80af005e 0x5144c5810710d6 0x26cc4e8896b134a) (w 0x309a057c013002a 0x1e345628d230852 0x285c40282d70d6e 0xdb44fb80271306)) (q (w 0xc9a083c0af01e2 0x5608389dd002a 0xeac6e881eb19bd 0x96c0c6832b0ba6) (w 0x1adc407879d000e 0x5404380c705b2 0x41e00980af09ea 0x1c083886703ed)))) (q (q (q (w 0x2bc27a8015010e 0x1242e940158026 0x7040fe821f03ea 0x2be4a2801304a2) (w 0x72c1404107802a 0x9c4c182bd0026 0xeb200ac107002a 0x9340dd845f03b6)) (q (w 0x13c40a7410786da 0x284c13182d48217 0xcac22f879513e6 0xd3c1b680610216) (w 0x25ec33f826d10b2 0x9cc58d802d05be 0x70427287010c7a 0xf412582d300fe))) (q (q (w 0x4c013897d002a 0x51627886d48217 0xb543ac8bcb03c1 0x27cc39c8a330302) (w 0x254413f861f05de 0x25643ca87990f36 0x2641b6824d0756 0x20320a7c01305a6)) (q (w 0x124449c86b7002e 0x9c0a789d7127e 0xcac13682730e02 0x5141a6816904c2) (w 0x18f416f8b1b0cfe 0x5fa0a7c0130382 0x10b42ff84a70c96 0x29b43d8851b07e6))))) (q (q (q (q (w 0x20144068127163a 0x201c2a884050296 0x53c0ae80e104ce 0xcac0b48255069a) (w 0x19fc1e383eb028a 0x9cc58d82df0cf2 0xf42f187010c7a 0x9c03f84d70382)) (q (w 0x38600a810b0026 0x4c12d81a50835 0x79c03680228217 0x10a0a5c01304aa) (w 0x1d0c5c4811d003a 0x3c9c3c8844d160e 0x934094870506ce 0x28cc3d8880f0e7e))) (q (q (w 0x6405e8913101a 0x29b43d88e930296 0x1a4402880d1062 0x214c48f889f080a) (w 0x26448c89230282 0xcac1a681690216 0xf1c1f5826d028a 0x2c6c16f86790cfe)) (q (w 0xf4380863d04e6 0x4c01384d70382 0x8cc06c8118803b 0x8ec00e40438026) (w 0x30a00ec01501c2 0x5400e84e5004e 0x3344083853a80d3 0xd343ce8a6d1466)))) (q (q (q (w 0x21744078805101a 0x262c30f8405028a 0x266416f80fb0cfe 0x1c0431e822b1636) (w 0x744a781530382 0x4c0348015007a 0xf7c74081f080d3 0x63412d82b10382)) (q (w 0x337c6e840e18026 0x384061861f12b2 0xcac0b4800703ca 0x96c0c680fb162e) (w 0x1a404380c70902 0x5427281c1003a 0x2940ff401d8026 0x1a6009863d0d5e))) (q (q (w 0x4c4be80610a91 0xb40348b7b069e 0x178c38080270136 0x54169807f09ca) (w 0x49c6b8402d803a 0x36400c84d709de 0x562043c01301a2 0x36400c821b09da)) (q (w 0x68204dc01301a2 0x22436a81c5059a 0x6140b480870136 0x40c06880d90032) (w 0x18f40b581290012 0xf412589490476 0x246415886b312ee 0x13942f181350d6e)))))) (q (q (q (q (q (w 0xb40138a1d16f6 0xb60098015003a 0x4c4c581cb10a9 0x1c12044c3250e06) (w 0x6ec79e8f05124e 0x203451984210056 0x203c3ce81830bfa 0x262a04dc62b0d6e)) (q (w 0x22400e40a58026 0x217a044c015005a 0xac315802f1316 0xae65080130842) (w 0x247c65080130241 0x48c38089b50056 0x1adc4028a130112 0x1fc00e802d0c56))) (q (q (w 0x2c5a015c015007a 0x30c00e83250e06 0xac013801509ca 0x743808998803b) (w 0x5600a803d0056 0x7600980910d7d 0x544006847f0359 0x22c40258d5d024e)) (q (w 0xa0c44780df12de 0x282459e84a71126 0x1ac3118a6918f2 0x740eb84d71306) (w 0x6c4e485210d4a 0x544ec85430306 0x397c4a2802706da 0x662015c01513b2)))) (q (q (q (w 0x3c0ea402d802a 0x24ac158830101b2 0x1a9400e802d0056 0x4c00a89d90a42) (w 0xb6352801c8057 0x514434832b0151 0xb7c58d867f04da 0x7044e689430c7a)) (q (w 0x9c57c80430132 0x1484016402f8026 0x1bb401789da805b 0xac021802d1252) (w 0x3a440158703002a 0xbe0158015005a 0x74c3c88f2704d5 0x2bb43cd87eb03a2))) (q (q (w 0x1cec39e873f1426 0x45c025c6230e6a 0x271c052886900ff 0xac376806913b6) (w 0xbc0358967139a 0x9c4c089430306 0xac00a8e91002a 0x822017c02b0df6)) (q (w 0xae017802b002a 0x34412a81e312d1 0x63406c8169068a 0x704174892904b6) (w 0x8ac4e3402f8026 0x3a4400981c1005e 0x544ec802b1346 0x1a664889da805f))))) (q (q (q (q (w 0xbe00a8943005e 0x165412f87271851 0x60c0358967139a 0x260405288691cce) (w 0x276401589a3004e 0x3a4401780151286 0x2764104801513b2 0x7ac2e94015802a)) (q (w 0x1a9c158818d03e2 0xbe00980910382 0x6c4e482e91cbd 0xbc49580af0a86) (w 0xbe00a802b1082 0x1dc044c4ef0771 0x223c06f841b015f 0xfe40358ddd071a))) (q (q (w 0xbc01389830062 0xc0435385950306 0xac42082e91256 0x25142a1801b1392) (w 0x52015c013002a 0x1c24015402f8de6 0xae00a802f13ba 0x5601586fb0029)) (q (w 0x7041ef8e8116b5 0x52015c0130122 0x5f4784402f8d1a 0x4c06c40c3867a) (w 0xeac16486b881c3 0x1e6c3f582c71786 0x1cd439e873f1426 0xe9438640fb8486)))) (q (q (q (w 0x54083c6d70d9a 0x2fa41da807c8217 0xe2c10c82771816 0x3640fa81670472) (w 0x2940fe8231043e 0x54085894304a2 0xbc01389b105a6 0x4c13981c10556)) (q (w 0x4c017807a80fb 0x223404381ec8217 0x4c01786ab01d2 0x4665258b52810f) (w 0x302c28d805700a5 0x73c08c888d0016 0xaac2d186ab09ae 0x5419e802f0382))) (q (q (w 0x94c011400b8026 0x8e009805b1e22 0x8c0c180870229 0xbc013810b0016) (w 0xd8c1b481be8017 0x1fac36789150592 0x1cfc12488150f36 0xcf400587370e7a)) (q (w 0x178c0c1810b0ac6 0xbc0138981002a 0x26c403e89db0226 0x654367400b805e) (w 0x182433c85ed0c72 0x26400a80df01d2 0x205472685c505a6 0xeac64b864d0f2e)))))))) (q (q (q (q (q (q (w 0x2d44e6836d15fa 0xcf40b781c10556 0x21a400a870b1286 0x9cc4e3800b1316) (w 0x2c4009802f1346 0x2e01789a30016 0x88a011c01300f5 0x20543f586cf0592)) (q (w 0x34cc39b873f0492 0x178c0118563067a 0x200469082d30132 0x2c0788183002a) (w 0xbc4d880271302 0x15e00980d080a7 0x3640fa8e47043d 0x704128805703fa))) (q (q (w 0x14c03dc9430026 0xdb40584053805e 0x2946408d6680fb 0x2940b7408781e2) (w 0x1f40058015010e 0xbc03d802f00a6 0x18241eb811e8017 0x3ec08b40538a3a)) (q (w 0x60c03582d30132 0x28646f1407b86da 0xb4c04c87950e6a 0xfcc30980ed01c6) (w 0x188c0bb80df04de 0x1b3c1648cd680fb 0x92440a87eb045a 0x45459e87370e7e)))) (q (q (q (w 0xf2c4ed888d00fa 0x1ac4e6833d0186 0x75c2b181771302 0x21e0bb871080fb) (w 0x91425787790521 0x12d410785d70302 0x284c57687eb03a6 0x26439a873b0e7e)) (q (w 0x75c0bb806b05a6 0x21e2b180870c46 0x178c03e89431912 0x260408589cd002a) (w 0x1f6005802f004e 0x72436285b50dd1 0x2d635780350cae 0x302c6be819b0a35))) (q (q (w 0x135c01a8eeb0b6e 0x59c00986af0bbe 0x42c00a812b05a6 0xbc4d1807d138e) (w 0xd405a89da806b 0x2c169807d138e 0x81201ac02f1346 0x1c2c4a1407d83ae)) (q (w 0x2c00a80b100fa 0xbc01a89b10216 0x1edc0cd8752816b 0x271c3578abf00ca) (w 0xd44d8851d016a 0x4c01789a309ae 0x1cd4325835a806b 0xdb407881151e3a))))) (q (q (q (q (w 0x158c378406582ea 0x1c2c4d840b582ee 0x1944a180b501a3 0x27c44e380a510d2) (w 0x9c4c0806b006a 0x19601780150016 0x276c62d819b1735 0xd44f889c700ca)) (q (w 0xbc01389810016 0x12400c400b8026 0xd60fa821f01b2 0x87c10a819312c9) (w 0x19600981eb04b6 0x63406c80570032 0x6205ac0130382 0x14c07080fd020a))) (q (q (w 0x7f401a40538d66 0xd600981c100ae 0x15c06c806512d1 0x2c49481c1031a) (w 0x19ca07ec013005e 0x974198874301b6 0x27a4663855f0aa6 0x41a06dc59d06e6)) (q (w 0x2c49489a300a6 0x4ca083c015005e 0x9241b783650fd6 0xcf408b8c930e7e) (w 0x1540cd410b8ac6 0xac4081839904de 0x2c01789290d66 0x42c44640558026)))) (q (q (q (w 0x276c052886900aa 0x259c4e68015020e 0x26c44c080fd00d6 0x1c01389a300a6) (w 0x4c005802f1252 0x2c3406c8afa80a7 0x14c4a182fd061a 0x24a415889a30d66)) (q (w 0x14e009800b005e 0x92440a82230d9d 0xcf42b18acb0e6e 0x11342f180a510d2) (w 0x259c1fc80bb0362 0x188c00a8235139a 0x3f403580c7138e 0x1c013898100a6))) (q (q (w 0x4c005802f1252 0xa34010817880ab 0x11a436740218c46 0x167c25988150aca) (w 0xe3456d87370b42 0xf3432a4107822a 0x1c6c6db8ca502e6 0x30544f78a6d0f5e)) (q (w 0x39b439a873b06ce 0x3bc08b8c93067e 0xcf4010810701ca 0x13942f180a510d2) (w 0x1ac4b389cd002a 0x14c1fc80fd0c46 0x31c4e380271302 0x1540058929000e)))))) (w 0x26c40588013005e 0x10c02f00aa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,139649050722388),(2,212945636025492529259076435972),(3,100609676443681),(4,6752219967892903854110),(5,136354811519031),(6,14631420108),(7,9187446923794593243177),(8,846779546632224820),(9,53),(10,15369674876),(11,129661980104098592927965213),(12,9798992004),(13,2040039),(14,136905708208168),(15,1589821251701178373),(16,136354811519041),(17,136353737015324),(19,15369674953),(20,1121515618521759816),(21,1121522215592468520),(22,136903627808808),(23,15369674873),(24,136903694671924),(26,1031441425609719848),(28,66527433064455),(29,1121522215591608392),(30,139102516093015),(31,136904231075936),(32,51509735024641985656579100647662878759),(33,118211795673128),(34,7674638256168252833927),(37,3133427581450308660646952202471494805883166728),(40,626473529050412767719657644182),(41,136354811519062),(43,1745043),(44,614078710204040693562854416416),(46,1121513411915284552),(47,314466089565865017625304031261),(48,314473343895708103675260362781),(50,851280945893924904),(52,136347898577016),(54,79723788034088),(56,110510113611816),(57,136901412503606),(58,42041865936656154083709590591702704248),(59,74355727132373220223869078),(60,1274554982120742916),(61,2576175536713918174866183383605289),(62,38388006922689403123212317),(63,172881056756109261183785164400014292918280),(64,38386973769913285627600913),(65,1720444883153936415),(66,53174799220554466331840348733311361055),(67,21104029996760417688503773728738713629),(68,1031443625975062580),(70,1139532215585316948),(71,76473081517829874771263645),(72,136901613223976),(73,8322211925),(74,1121515609998917704),(75,846825948168123464490605592598),(76,1491011),(77,314473343895676565283729121309),(79,5132063712970537385525107441672312),(82,1745053),(83,38387859353258005931458615),(84,2576128492271235292022412170158109),(86,1121513413660147784),(87,40878406079515758463294742859045060660),(89,37782510954693659789369373),(90,125908377067560),(91,1022608294705032899583736995880),(93,309516445471670216691156254728),(96,139103522725975),(97,314474552710815711071928918045),(98,9076798002144061153427),(99,127008962437172),(100,12483674284),(101,16643711061),(102,10537295924),(104,136352394838112),(105,10537181236),(106,76775275948592059533156393),(107,1139540462862557372),(108,14295277620),(109,172884213733461341704407390839260846481436),(112,1745029),(115,38387195238940657974796329),(121,136353669906519),(122,74356907868126720044556438),(123,15090697700326681010208),(125,382498484449131593350521562528136391278624),(126,136354811519016),(128,4095636594410358448172),(134,1135044009858662472),(135,127008962699471),(136,1026889992394014806),(141,534855084261184393301579710609),(146,1004420928229703839),(148,113945944449108413187104799),(150,64685353340880398324342839),(151,136904633532512),(152,8701468188776658315400228334993437),(155,38387342844427242545274953),(156,5030532801247085610380912419717152),(157,436895897998303237),(158,6490896017780346141832880142843945),(159,1720444883825246273),(161,7674638254518985408648),(163,103915527053364),(164,106115557081140),(165,1031420531667165224),(166,9335115476717939425444),(170,38387195238936259928244256),(171,73672916631580),(172,972895730904850567),(173,123154966519841),(175,1860043276791914527),(176,97020208170713515693719583),(177,69219010019235597269631028),(178,38387453493361539474243616),(180,139100905914420),(182,981902929958609095),(184,1008874494372872279),(189,7896071222853985009728),(194,7932924208295196221575),(196,9335115471767049961629),(197,1139540462862303411),(198,1031427681042202664),(199,1135023664799686749),(200,1139528367697019001),(206,116560447348790),(207,1121500773102043188),(208,76473819184913245789143092),(209,105015642783903),(211,53332153114655),(212,9076667382909312073768),(215,309516445471616158100518666245),(216,4612122917624860950560),(217,1031430430359216180),(218,1031444175261040773),(219,1139528367697166352),(220,1139511322648936488),(221,8215247437653889348809568935223325),(222,628943061641164679669790122024),(224,125905154768936),(226,125905692565556),(227,125905155432500),(229,544988886125060125),(230,12483698833),(236,12483698728),(238,7932969247590541787283),(239,886453928013460628651850924038),(241,56221839806623085169639464),(242,100617059360808),(245,100616522227752),(247,136902620020800),(248,609123627862609962203474067496),(249,136353804877910),(250,828759099466383400),(252,4685968447312595968073),(253,1035923583015108649),(254,12953460776),(256,4685909894469454929975),(259,8412616103307057635356),(265,4685968444013389815863),(267,3578961118363983855638),(270,76473708662077538261991524),(271,828759099600830504),(272,1116998273120780329),(274,828759099600601128),(275,4685909879624235933718),(276,7932924208294994952351),(277,139103724937380),(279,307041168527758110209454997532),(280,69520023849412203543560232),(283,29319919527907518755242016),(286,38387859380282902230523945),(287,626466878925324157189658804383),(288,122609976574111),(289,4685936918815461416992),(294,123155771826209),(295,116556689252436),(296,106115287646248),(297,11879456808),(298,11879702568),(299,127008962355252),(300,74357129229057803381416086),(301,101717106917416),(303,8052730667180552387098781711409181),(306,1121499673590276148),(314,9076816018191838199980),(317,5030621958623093183384319738241144),(318,1121513418693992488),(329,954848891298914397),(330,8053940326),(331,136902083575872),(332,16711123008),(334,8523251547150365376678),(336,4685909894467978453023),(338,136904633532480),(341,125908377247908),(343,1002816059063748984961822244868),(344,12282388532),(349,1000349247404609903721594560550),(354,1031448573710500004),(356,12987070831176427577376),(357,103916265316404),(360,846777896962129972),(366,106115556941876),(367,1062975419294580776),(369,136903425753172),(371,138552693170260),(372,4685936918815998222391),(376,855785096552431766),(377,17114497145),(381,238050777686047),(382,106115288719412),(384,136901614297140),(385,139102448779348),(387,69218825493248065018298420),(388,76473007492139706985095220),(389,122414069849547382961782788),(390,8449478081654073696308),(391,136903560691836),(393,180759194819677270514990202889),(401,125354795540508),(416,106115557187636),(417,103916399468596),(422,139101174472756),(425,139100905906228),(426,139100905775156),(442,1720444884026351671),(444,1396185707164606511),(445,846777896961876020),(450,125352446558295),(452,1148524020133707828),(454,3468379737510031573000),(459,1400689310483095607),(461,9335160511064878801074),(484,116556286443604),(485,2398324448454615752712),(489,7674633752569565028492),(490,8377249239881553192331087629180993),(496,138551350698048),(503,1121499673590530100),(504,1071983720276877513),(511,14942250052158476574726),(512,7822284264151601283133),(513,136353669947512),(521,614075085788296564800222068788),(525,9076626847213594787892),(541,4612122911576070422557),(546,1022420481855488052),(550,15053020595190753755202),(554,1720444884026400827),(557,4685909891719199383600),(560,8032705744873831707122461506551840),(567,16644735101),(568,9076667383459068690484),(570,136903559741526),(571,1139535514053419196),(576,1139516820879081524),(578,1139542110049198132),(583,1121500773101920308),(587,8449437548707335872564),(593,1112492474402897972),(598,138553767657556),(600,262470492148165809933201719312),(604,71939277553794800009076881),(605,12987079838376689000521),(637,125909249663177),(641,1855551772463710237),(645,1139547059529613432),(664,1031448572971753524),(673,138555176222816),(677,108313439338637),(692,136354744418390),(701,1860056471602651158),(707,5132068671078403787905528015323292),(732,7932928714642998607924),(749,1265581320789745686),(756,1040457422434017446),(766,11806488200064071442464),(768,38387453524891682856165417),(774,3579091739247060000800),(778,712789),(786,119996218165282677155168274),(787,5679337159514505195041872379568160),(793,116561118470208),(802,9335083938325132976273),(816,10331293683944152965152),(825,15089999660526313381934),(836,138552828133500),(861,1720444883556900943),(868,21103644608692004916113431088352010269),(873,1720444882952609847),(894,7181353014),(912,116560447381558),(913,29319587378409656904007692),(924,3449113),(926,3514649),(927,3547417),(944,1441187618913329169),(946,3547433),(949,1783483730447679532),(954,1842020080779714564),(957,11252991316006586122306),(964,123159530381408),(967,3547447),(974,3547457),(982,3449161),(986,14942340130748496445506),(988,139654687866976),(993,3837386676580274069545),(995,9371770235597569949822),(997,7932955736241568268447),(1002,4685909895569302077472),(1011,136903627808952),(1016,3481959),(1023,1135012671898640540),(1045,66527433064456),(1056,136903559970902),(1059,9371594577066536345673),(1061,141574580417182622171313540291119479586848),(1062,572010484359241759),(1064,99135754568062822179741737),(1075,66525352763424),(1097,9298059812248247607377),(1101,12987079838376689066049),(1105,1445725305884500000),(1142,12986944723789791436832),(1152,4685909894469454659606),(1168,125356540403766),(1171,14905541226988472623148),(1176,127008962617545),(1193,1261055726500159496),(1201,15302557817),(1207,9076784491345179041942),(1208,138553766936697),(1221,14295474228),(1239,12953510009),(1265,8227819867359624544288),(1268,572010485164548127),(1272,463918595274367017),(1273,3383607),(1274,2547993),(1276,34088551710742),(1277,572010482681298975),(1283,188574767759422),(1285,10920940906132697063462),(1286,16913301625),(1289,3383679),(1290,572010484828979255),(1292,122414069741461540117299206),(1293,1067469668241670228),(1296,4685968444011913281567),(1299,35738288988177),(1305,3514721),(1313,8191327264457543114887),(1322,3800452665382795550752),(1330,74356907868128918866485383),(1333,1139536064413335652),(1334,3383655),(1335,950360688727212182),(1336,1026874047126208553),(1339,3579091739247999451158),(1344,136903559987286),(1345,136902620446792),(1349,136903425769556),(1359,69824827367455),(1360,1441221704109391903),(1361,136904500314208),(1369,15302557821),(1371,11806488200064608370720),(1372,194072325898302),(1382,136353670496320),(1386,136901412487222),(1393,1787965337157812228),(1406,4685968426419391750173),(1411,14610298737421724516418),(1412,125357211492416),(1415,1771072099553976254472),(1416,139654687867004),(1417,16711139452),(1418,75566055071195379098968221),(1421,139103590695076),(1422,9371914350785645805694),(1423,69825498374175),(1438,2287643984012358369288),(1439,436895897662758934),(1447,1261038134985228295),(1458,1261048030589878294),(1466,123314344747336099095494722),(1471,16913170553),(1476,1787969188669833225),(1479,63473212971790566438557358302467293212),(1481,74356907868128919269482655),(1492,14228357255),(1493,10920940922624901677063),(1494,9298194926832661831741),(1495,9298059818841827450941),(1497,1720444882482872351),(1502,414377899525931016),(1503,436895897662758920),(1504,1787965339640979460),(1505,1720444883154198590),(1512,4685909893919564873760),(1513,170428463505427),(1515,12987079838376621940768),(1523,1139528917520589001),(1524,9150589481488032718968),(1532,14647975838707683164191),(1534,1860056469454905366),(1535,139103590449316),(1540,5030552625516973389041000359534712),(1542,210015244132399),(1546,14905446628855839596585),(1549,9298127387684947132540),(1558,136353803845717),(1561,8449532134196792926344),(1565,1071986467176579217),(1570,14094897809208430420000),(1578,76471568700152851159310493),(1586,1720444883154100286),(1596,257520847316002154761960103974),(1601,136354743689336),(1602,138555109081189),(1608,140204376555640),(1609,292768064666337288),(1611,4685896368825488080928),(1613,38386863053418398291853341),(1622,138555109965948),(1623,1117012568382709880),(1626,138553766740053),(1634,1396185707835744278),(1637,122408425186410819356295234),(1639,119688342092277903713206338),(1645,1585320401457192977),(1655,138555109965944),(1656,571992890495205398),(1677,136354744500320),(1710,9076770979996205965462),(1712,139103254282336),(1729,4685864846377076645896),(1738,1130525566757953671),(1739,1585320401457225760),(1743,1441221704109490207),(1768,66527433064470),(1774,3800466176181677662239),(1776,262470492295739760873408970758),(1777,1000352269719158940293994381341),(1782,1648378493358686257),(1792,136903627710648),(1796,116561924391109),(1816,8264965591174996852832),(1819,9150409306713055330424),(1826,136354542354552),(1829,38387195238943407693439008),(1830,4685765761687045275670),(1835,138553498271829),(1838,572010484829003831),(1840,1540300897656692758),(1842,136354743648341),(1844,5054687129612434276374),(1853,138555109081173),(1884,1139540462795194525),(1890,3579091732649990430761),(1899,1035953272043544681),(1906,51682885238803),(1917,125356540370998),(1922,14905446628856040898589),(1924,38387195094810625283792928),(1925,125354929758238),(1937,136354744402004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2713732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5dc2b185950c19 0x14c07e801501a2 0x262c43480271302 0x4c01780211286) (w 0x254c0af873480ab 0x276c1c48e37111a 0x262c43480d900aa 0x1ac02980211286)) (q (w 0x271c013898101fa 0xbc0058929018e 0x5dc725400b8026 0x2ebc78440218ac6) (w 0x25ec4bb8183014a 0x18bc300402f8d9a 0x2a2029c62300f6 0xa540528863175a))) (q (q (w 0x217a02ac6cd00a6 0x1544d5807d014a 0x1fc429402f805e 0x247c0c1806b014a) (w 0xbc49289231232 0x9c04c86b50036 0x1c1c00a800b005a 0x357407a402f8016)) (q (w 0xaac1e58891163a 0xc0c1806b03ae 0xfc4c2892d1396 0x6c27287070de6) (w 0xb401386a509ae 0xbc005852101c2 0x1ffc3378230805f 0x128c33c85ed1316)))) (q (q (q (w 0x1b340e08091003a 0x4c005801b002a 0x269c0298474807f 0x5401386f312ea) (w 0xfc005801b133a 0x156017891d074a 0xb246678b891925 0x1e6c4f98a3317a6)) (q (w 0xdb464b83ab0f2a 0x544cf86f3134e 0x58c195800b0306 0x247404c81c10122) (w 0x15429589990052 0x1ee009802f0016 0x14c4d386f30015 0xa4295899900f6))) (q (q (w 0xbc48e899d00aa 0xa6005801b002a 0xb40488035126d 0x2152016c0130016) (w 0x24fc49e8087014a 0x24e44a389131266 0x5438386f30e12 0xb400580270036)) (q (w 0xd040f140298052 0x24435f84a30766 0x52c0a3402d8026 0x15c00c824d02b6) (w 0x3932017c01301b2 0x9540f1405581e2 0x1ee00981470686 0xa0c12988470875))))) (q (q (q (q (w 0x1ec43687ff0462 0x178c37980ad136a 0x58c00d80150d9a 0x641d2803f0a56) (w 0x24406c81c100ae 0x15403ec0130016 0x14ac017832b0052 0xe9401f81c102c6)) (q (w 0xbe009800b0122 0x1654059807b10a5 0x246448f807d07f2 0x14ac00c802f1246) (w 0xfc02b816301b2 0x540e080910056 0xe94005801b0052 0xec005402b8026))) (q (q (w 0xee4f8812e805f 0xac50a801b005e 0xbe1b680290016 0xbc01386f301a9) (w 0x2c00d80290056 0x325c0d78926805f 0x1ed422687750ce6 0x6c405d838d0c9e)) (q (w 0x60c2ca81f90486 0x15631183f900d6 0x26402a8707123d 0x1cc00d8923124a) (w 0xa400a80271232 0xae005802f0056 0x1ec2bd850310a9 0x251c00c81630b2a)))) (q (q (q (w 0x1bcc02b80d9007e 0x540e08091006a 0x2c01480f10056 0x27c4152402f8026) (w 0x6c013802f03de 0xbe014802b0016 0x15c00c802d007d 0x4c00580d90382)) (q (w 0xb42958938805b 0x4c0058091006a 0x6c01381ef0076 0xac014802f0016) (w 0x2c38489128053 0x2172014c02b0052 0x267403580a500fe 0x253c37e8975134e))) (q (q (w 0xae009800705a6 0xd8453b80df033d 0x2ebc42c8c970ac6 0x178c0568595014a) (w 0x2d401580070d9a 0xc0401386f30fce 0x54005801b0052 0x4dc02a402d8026)) (q (w 0xbe311859501ce 0x262c3e387ff015d 0xbc001889107de 0x1b34272802d1bba) (w 0x1f9c01880b50056 0x36401387090de6 0x6c01486a70602 0xe00980150016)))))) (q (q (q (q (q (w 0x221a016c5db16c9 0x37c075841b015e 0xc4bd89cb005a 0x9c00d80070056) (w 0x1a9c18087e70de6 0xa400580b50062 0x68c24740038026 0x215406784970032)) (q (w 0x251c6ee802110ee 0xc49b81ef127a 0x1c2437987e7016a 0x36400d8015004e) (w 0x4c00580290602 0x67c04481a28007 0xfe46c188831c62 0x266449c89ab00d6))) (q (q (w 0x17401887e7136a 0x178c38486f30e0e 0x2c18080d90036 0x4c0018029016a) (w 0x100a005cb7f0007 0x17e457e40158006 0x216c3ca89f305aa 0xcac1aa80a70756)) (q (w 0x1a344ca836d0306 0x8600982f3132e 0x11dc06f82591c11 0x153c3ea858b13f2) (w 0x19fc34280210daa 0x2c6c16f898d0cf2 0xdb44ca8a1b0456 0x178c4c389970d1a)))) (q (q (q (w 0x7040c1800305e6 0xc0ce86910026 0xbcc72e89968043 0x50a013c19d0d22) (w 0x13440e6802980de 0x62441b89730146 0x55c0e28a2710ce 0x1b540c586c305a2)) (q (w 0x4c001812b06aa 0x121406b800c8057 0x43c2f483f11262 0x1844b98621131a) (w 0x60c015885b0396 0x286c4ca836d131e 0x2c7c43f85e30d1a 0x4c00182f3132e))) (q (q (w 0x1e7425c813c8057 0x192c40783f312e6 0x8f435b87c310ce 0x21fc087898d0c42) (w 0x153c3ea858b163e 0xe9411089870056 0xdb40c180270042 0xb600182f3132e)) (q (w 0x24c432d82750019 0x177c357825707e2 0x1844b98621131a 0xb4046885b0396) (w 0x263c34689950056 0x8841798987132e 0xe9400180270042 0x31146f640218026))))) (q (q (q (q (w 0x305415d837503ae 0x1ff40c1813f156e 0x6743488020804f 0x1c0c17340218006) (w 0x1a4400189350006 0x9400c40218042 0x189a012c013019a 0xd540a6402b97ae)) (q (w 0x153c2ad89d90c7a 0x4c0e080031326 0x9403882c4805b 0x7f4128844503ea) (w 0x4c0e0800305ba 0x223413d8e08804b 0xb7c34284770542 0x18f41aa8b1b13b6))) (q (q (w 0x24c4ec89a30dda 0xb40128943002a 0x4c00189930382 0x966578028802b) (w 0x324c2c58a13171d 0x1ac6ca87350512 0x260429b866100b2 0x98414d809d004a)) (q (w 0x6451381891086 0xdb416880d3038a 0x276c75c86d50316 0x1bb431e8355019a) (w 0x156c04989d91346 0xc4c985c50a9e 0x4c0c1812b139a 0xc0108402804b)))) (q (q (q (w 0x28433584a48053 0x191403a8c0902da 0x17442c58a271086 0x60c37689db06da) (w 0xd5431e8eb9195e 0xc2c15d402d8026 0x1e3c39f8ab7169e 0xb43f5801f0f3a)) (q (w 0x264c04789c703ae 0x22341aa8183139a 0xc37689db0542 0x1e6c013402d8026) (w 0x1cd439e89f31426 0x12ec476802b1996 0x333a013c1830ba2 0x2b8c10186d310a2))) (q (q (w 0x2d3c18582bb182a 0x284c3d68ab717a6 0x7c3ce878f0e7e 0x9c3f587e10fca) (w 0x276c1b6802d1302 0x27644d186ed019a 0x88401280290126 0xc4c983a50306)) (q (w 0x2644948015139a 0x264a00ac0130042 0x84012c0031cf6 0x8400a89430e06) (w 0x2c6c342827a802b 0x1a5c4ec80278c7a 0x268c00189930382 0x1e2014c0130402))))))) (q (q (q (q (q (q (w 0xc6405f811d00c6 0x1c8c5df8b3f00be 0x1664258846b08ca 0x157415085d10bae) (w 0xdb4513817717a2 0x378c5e982ae8057 0x7c3ce878f0e7e 0x1084014802b0fd6)) (q (w 0x22341b68177139a 0xc4c9855d0542 0x1dac5e08cc4803f 0xce41978ab7181a) (w 0x2a43cd878d1046 0x7c4c0813b0262 0x5dc0018993139a 0x276c34b8c90803f))) (q (q (w 0x7e0018993003e 0x7c4a187030049 0x5443480991252 0x56409240158042) (w 0x13ec29880191486 0xc171401f8026 0x223c07482168043 0x964ee836d03ae)) (q (w 0x71c0da85b71629 0x1a145328b930032 0x63c066801f0cfe 0xa600980030a9e) (w 0x19b406f8e69088d 0xf8c0da85f312de 0x29945c98019038e 0xae009801f0d0a)))) (q (q (q (w 0xa401589e30189 0x27240eb836d004a 0x1bcc0c1809113ba 0x1a9470086fb0a4e) (w 0x8404988410532 0x5456a80130036 0x4c1a18010804b 0x78c06980188023)) (q (w 0x704066801103b2 0xcac18340118026 0x434008886b0152 0x7437d8b1313a2) (w 0x1a9400181c10122 0x4c01080931082 0x3dc4fa82ba8053 0x60c2ac8b750f6a))) (q (q (w 0x38c0768de1177a 0x188c0aa8b3d18f2 0x1ac4e489d103ae 0x1bec1b6818317a2) (w 0x845898a830036 0x2b5438482970052 0x8600a8099004a 0x1bcc700812d132d)) (q (w 0x9600980030122 0x7c3428a6502ad 0x216c43f86a5019a 0x30c4fd8987012a) (w 0x940eb84211cba 0x4c35a80030792 0x1a5c00189351516 0x5400187210e12))))) (q (q (q (q (w 0x1004054401f8042 0x1bcc4cb801110b6 0x25cc4c783a50122 0x2a2a008c0130006) (w 0xf244b9801100a6 0x4634b80030d6a 0xc00a87090c65 0x7c01080990022)) (q (w 0xc3904011802a 0x2102008c0210022 0x4c17e40158126 0x8600982b0803f) (w 0x71a012c0130389 0x4c16540298026 0xb6009834c8057 0xd4a017c01306a9))) (q (q (w 0x4c0cf40358026 0xfe00981468077 0x522029c01304c9 0x4c0b440558026) (w 0x17e009841280bb 0x332037c0130835 0x4c23840738026 0x1e6009848080eb)) (q (w 0x29c203dc013045d 0x4c1bd407d8026 0x21e009849680ff 0x682044c01301a5) (w 0x4c0d9408d8026 0x25600980c6811f 0xc204ec0130b71 0x4c0ab40318026)))) (q (q (q (w 0x28e009830c8143 0x242053c0130601 0x4c0e040918026 0x2600980088153) (w 0x96a003c013000d 0x4c0c640ad8026 0x2c600981b8815f 0xc2205ac0130351)) (q (w 0xc3c440138026 0x1bec72b40bb8022 0x26c400180111312 0x2762008c0110176) (w 0x4438387010016 0x1c1c001846e8017 0x52005c00b0022 0x149400e40118d2e))) (q (q (w 0x150c4ec401d8d4a 0x1a2400a850a8177 0x2fe1278992802b 0x19e4061c1e503e1) (w 0xc4ca8b1b00ba 0x2bc05680a90042 0x30c02e40c58016 0x2a401089d90187)) (q (w 0x31e00580af015a 0xec08189e90011 0x6f40c780c9063a 0x79402e803f1366) (w 0x38040f886f31626 0x1acc34880c7003a 0x2a404a80210006 0x31400580af015a)))))) (q (q (q (q (q (w 0xfc3488014807f 0x1da01fc003018a 0xa4c4f4887f0206 0x1bcc4c481bd132e) (w 0x1a344c9801d1c02 0x1ffc04a80030d66 0x2a403280a10256 0xe9400580af015a)) (q (w 0x37c01d401d8d9a 0x16543ea836114ee 0x1bcc4c489970526 0x261c34689930e0e) (w 0x194050812b003a 0x1c05780a90006 0xfc34b803f0016 0x1540f2821e803b))) (q (q (w 0x2a4001893503fa 0x7400580af015a 0x2d40618944807f 0x2bc05680a90042) (w 0x24da02ac01d0016 0x154359868900f2 0x2a400580030126 0xfc34b803f003a)) (q (w 0x3ae405e80dc803b 0x2ffc11f80050066 0x374401c897300c6 0x13d416988671056) (w 0x263400e86211296 0xc43f800b012a 0x1aec1ff8c14800b 0x19d432584550c0a)))) (q (q (q (w 0x1ac41b897309a2 0x82c1068283051a 0x945d58229039e 0x13d437e80210356) (w 0x263400e862105a6 0xce00580950006 0x20dc04d8c3b12e5 0x216c114827104f2)) (q (w 0xbc01a805d0ec2 0x21fc01980050656 0x1e743b28a6d1426 0x1adc40788050252) (w 0x1bf400380211312 0x265c4a582d309ea 0x263400e86210dda 0x1c0400580950006))) (q (q (w 0xc4ca85e31436 0x1437d8992800b 0x2dfa002c003132a 0xd600280338d9a) (w 0x264a019c0030065 0x36a01ac003006a 0x3ea01cc9e90ac6 0x40c08b803b06c2)) (q (w 0x2624121803910fe 0x1c3798707132e 0x252c16984f50dfa 0x1ac0028095131a) (w 0x740538e0112e6 0x160058003006a 0x197c0c440358d22 0x4c0b2800d0a9e))))) (q (q (q (q (w 0x19d4421864b0c8a 0x1c00e8283051a 0x16741b9863d0016 0x178c017821d195e) (w 0x28cc5fc8460801b 0x1e643cd864d0e72 0x2f442ce8aa11442 0x15744f4403986e6)) (q (w 0x7401c800d10d2 0xb4c27a86fd000e 0x2544e38967000a 0x2ea40fd400d8016) (w 0x134404f867504f2 0xc141828d1086 0x18f400e800b012a 0x61462a80c8807f))) (q (q (w 0x15601080730032 0x2fa41cd80510b0d 0xc2208c330bce 0xbd401580550c7a) (w 0x68c08186b30042 0x2c01380250052 0x9e433a402b89a2 0xac20681fb0536)) (q (w 0x16c033884309a2 0x8a431e801d012a 0x2c0108027004a 0x8a40e7803f161e) (w 0x223401381ab004a 0x1c00e8021001a 0x1982006c9b10016 0x9604188250e7e)))) (q (q (q (w 0x94042804b00f5 0xe42fe83ab0512 0x1ac4b3837302c2 0xf4c0c440259302) (w 0x4c26585830116 0x40c31e811b030e 0x12c33040138016 0x2604035896710d2)) (q (w 0xa340098842804f 0x162009c01d0506 0xae00e800b000e 0x282c3b1873d0cc1) (w 0xac1b087cb039e 0x9444680270026 0x344c085370c46 0x1c00e80210006))) (q (q (w 0x271c16984f50dfa 0x27644d8800b012a 0x1a2006c035000a 0x3912006c00d006a) (w 0x12006c00d006a 0x3b12006c00d0d2e 0x13c0248143094e 0x306c00c80dd013a)) (q (w 0x367c422832b00a6 0xe40b080810506 0x27242a189830b3a 0xc37d8b1312d6) (w 0x13d437e8007012a 0x29c700800f05a6 0x74002800d0016 0x2ea2007c0050d2e)))))))) (q (q (q (q (q (q (w 0x1bc0d181fb010e 0x40c01d809d0027 0x1acc00e80950006 0x22012c00b014e) (w 0x1400780250d2e 0x264a002c00b001a 0x30b2004c0030066 0x2a7c4c3400d800a)) (q (w 0x2a7c0018005001a 0x1a240c88014801b 0xc00680bf0d2e 0xbec412400d800a) (w 0x261c3838bb31312 0xdcc00680050006 0x3e00680050022 0x1ee2008c0031515))) (q (q (w 0x1454081a70de6 0x36006800f0022 0x3e002800303e5 0xc01d801305ed) (w 0x1a9c00e80950042 0x2102009c00b014e 0xc4c3800f0d2e 0x19c0db400f800a)) (q (w 0x6ac14181cd0422 0x1b0c3258b1b0cea 0xc36a86db0cfe 0x1b2442d4015803a) (w 0x129c00a832b005e 0x165444d85d50a9e 0x1d94003894b131e 0x28cc4028a13101e)))) (q (q (q (w 0x188400286b7101a 0x2c04a8003131a 0x1a2450d8303003a 0x144c980bf0bc6) (w 0x32c004800f0006 0xa4c53b4005801e 0x262400c85950112 0x1c1c06f80ff01f2)) (q (w 0x4443f801305c6 0x3c00680070006 0x3c30a800b000a 0xa403c82e6800b) (w 0x1acc03a81050032 0x23c00f80a303ba 0xc49a89871326 0x1e002800b0042))) (q (q (w 0x41402f802d1cf5 0x23c00f86b300ea 0x2c34889431346 0x2b32003c007000a) (w 0x2c4d780050006 0x1e001800701e6 0xc49a86fb07c1 0x1c3848005000e)) (q (w 0x24ec34789428007 0x1e3478992800b 0xc004c68d1905 0xc58f8efa8017) (w 0x33c2006c0031e16 0x34494888d01d2 0x2c7c43b400d8306 0xc68d800d1226))))) (q (q (q (q (w 0x147c5218018801b 0xc506400f81c2 0x15c120800e8023 0x4e008800f97ce) (w 0x284c09f80610645 0x5600186b7100a 0xdb41bc804105a9 0x20946328100803b)) (q (w 0xcbc00e878f072e 0x60c55b83ab048e 0xc34789b906da 0x7400b879a803b) (w 0x17d434789b912f2 0x29400a8ed7040e 0x3bec001807d0026 0x3c64240138006))) (q (q (w 0x2f02007c003137a 0x1dac50c81150002 0x2f4c6068f050626 0x2adc123878f0e7e) (w 0x61b683ab065e 0x1fac0dd8c0d1e09 0x60c1d58ab70002 0x5c411400186da)) (q (w 0x273405288690002 0x8a000c00f1302 0x2604000879b002e 0x4c49489cd001e) (w 0xc006807d0132 0xc2b480031e46 0xc68d8003000a 0x15c03f80188003)))) (q (q (q (w 0x15c0708018800b 0x3e03e8042801b 0x4e00189630006 0x4009800f1325) (w 0x17400240018006 0x68c17881e503d6 0x1605680210162 0x346c00180010ad1)) (q (w 0x3e34880018006 0x17541d680ab0229 0x2ff455c87950e6a 0x3992009c18306da) (w 0x60018001001e 0x3e00087030021 0x1c0c007800319dd 0xc25640018002))) (q (q (w 0x1a6c0018cb4801f 0x404887e7001e 0x266c34a8840801f 0x1bec000800f0006) (w 0x3e001807d0002 0xc0078aa30001 0x13d472e817a8003 0x122c3bd400f8126)) (q (w 0x17541478d971cc2 0x91c1348ab9140e 0xdb40c182270026 0x27344a1845b0426) (w 0x3c416980990b2a 0x44346800e8023 0xc4b8400f8002 0x892008c0030182)))))) (q (q (q (q (q (w 0x3436a80710cde 0x1c4006401380ba 0x4c00ac255044a 0x4e41298044802f) (w 0xfe430d80190a96 0x14d44c0805709e6 0x2944de8a6f002e 0x23427a850b01c2)) (q (w 0x5e00180ad0162 0x5a00cc1eb0019 0x213448084a70a9e 0x14446819701d6) (w 0x2944a181830b2a 0x427a850b0032 0x3243618012800b 0xdc0ef4013802a))) (q (q (w 0x1f3c08487590fe2 0x15c1fc861b0376 0x153c0098981012e 0xf5471b87e10ba2) (w 0x259c2ca800501be 0x250c0c189bd139a 0x29443480e10162 0x13d42858019015a)) (q (w 0x1600189290002 0x13402382530171 0x15c66d81091086 0x153c25380131302) (w 0x37c48081970baa 0x2dc17b81a30fc2 0x144e386b1053a 0x8405680a50032)))) (q (q (q (w 0x24a428581830162 0x13d4008894313b2 0x16000800f0b2a 0xc0028c830d1a) (w 0x251417489c8800b 0x6c000800f8df6 0x1b41124011800a 0x224c129800d03d6)) (q (w 0x9f44c1861b1096 0x24ac4b589c90306 0x6c2ca8945137e 0x437d80030122) (w 0x13d418780050022 0x2c22006c0050002 0xc00680011cba 0x4e0018ab28023))) (q (q (w 0x56001827d1241 0x2ca00bc0031241 0x26dc430897907f2 0x29400cc6950006) (w 0x2c2400d8595002a 0x3400280030002 0x1600680130022 0x60c6cb8625160d)) (q (w 0x460018cac801b 0xa2419c86c9046d 0x1daa00ac1830b2a 0x3200ec37106ce) (w 0x284c39c8a331786 0x1e543cc879b1146 0x3b9464d876b0bfa 0x7400a81830b2a))))) (q (q (q (q (w 0x259c2ca825f002a 0x4401e8023139a 0xf44a2400d8002 0x14000800d1286) (w 0x1a240038a6a801b 0x427a8093001a 0x3a003c00b0006 0x14b40188ad50036)) (q (w 0x272452a89828017 0x1bec0c1801b0b2a 0x1c00280010016 0x5a002c007052e) (w 0x429680311cba 0x2942ca80188017 0x1c00d80010016 0xc584400b800a))) (q (q (w 0xc3a002c0050016 0x1c002801309ea 0x1c0c00840058002 0x1c240018009000a) (w 0x5c46b04005800a 0x1a5400289b30002 0x600180051352 0xc0008701137d)) (q (w 0x1c1c00040058d1a 0x160018005137a 0x1c0405d40078d1e 0x1a5400080070b8a) (w 0xe140884001800a 0x160008003137a 0x403440078d1e 0x160028695000e)))) (q (w 0x270434a80011622 0x1437980030002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h74 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1788,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z247,Z3971,Z247,Z247⟩,Z1180,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,Z1424,(R (R Z2196 u41 41) u59 59),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u12 Z795 12),Z4111,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1582,Z2374,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1038 u116 116),Z1818,Z2656⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,(R u120 Z1221 120),(R u101 Z1997 101),(R u121 Z3026 121)⟩,⟨⟨Z647,Z4057,Z647,Z647⟩,(R u85 Z1487 85),Z2252,Z3331⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1603,Z2399,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1867 u116 116),(R u120 Z2792 120)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4005,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),Z2048,(R u121 Z3137 121)⟩,⟨⟨Z705,Z4074,Z705,Z705⟩,Z1527,(R u101 Z2307 101),Z3445⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,(R u101 (R u65 Z1698 65) 101),Z2429,Z3689⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3953,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1129,(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨(R u12 Z513 12),Z4023,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1372,(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,Z1553,Z2344,Z3512⟩,⟨Z959,Z1753,Z2537,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),Z1798,Z2636⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,Z1193,(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨(R Z560 u76 76),Z4044,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1431,Z2205,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z807,Z4115,Z807,Z807⟩,Z1586,Z2379,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z1828,Z2663⟩,⟨⟨Z353,Z3992,Z353,Z353⟩,(R u120 Z1226 120),Z2016,(R u121 Z3036 121)⟩,⟨⟨(R Z669 u69 69),Z4062,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1496,Z2260,Z3339⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1628 u28 28) u64 64),Z2409,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u37 Z1873 37),Z2798⟩,⟨⟨(R u65 Z447 65),Z4011,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u74 Z1322 74),Z2052,(R u121 Z3150 121)⟩,⟨⟨Z724,Z4079,Z724,Z724⟩,Z1537,(R u101 Z2317 101),Z3454⟩,⟨⟨Z930,Z4152,Z930,Z930⟩,Z1723,Z2444,Z3715⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3958,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1133 21),(R u37 Z1908 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u12 Z518 12),Z4027,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1384,Z2148,Z3263⟩,⟨⟨(R u12 Z782 12),Z4098,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1558,Z2356,Z3519⟩,⟨Z969,Z1757,Z2586,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1015 u28 28),Z1808,(R Z2643 u116 116)⟩,⟨⟨(R Z295 u69 69),Z3980,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1206 u56 56),(R u37 Z1970 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z4049,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,(R Z1441 u76 76),Z2217,Z3318⟩,⟨⟨Z817,Z4119,Z817,Z817⟩,Z1592,Z2386,Z3602⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3902,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1060 85),(R Z1842 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z3997,Z400,Z400⟩,(R u121 Z1265 121),(R Z2034 u56 56),(R u121 Z3040 121)⟩,⟨⟨(R Z692 u10 10),Z4066,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1504,(R Z2271 u76 76),Z3399⟩,⟨⟨Z896,Z4138,Z896,Z896⟩,(R u128 Z1639 128),Z2415,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u101 Z1890 101),Z2826⟩,⟨⟨(R u74 Z495 74),Z4015,(R u74 Z495 74),(R u74 Z495 74)⟩,(R Z1336 u122 122),(R u120 Z2056 120),(R u128 Z3198 128)⟩,⟨⟨Z759,Z4084,Z759,Z759⟩,Z1543,Z2330,Z3467⟩,⟨⟨Z941,Z4158,Z941,Z941⟩,Z1727,(R (R Z2458 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨Z177,Z3962,Z177,Z177⟩,(R u85 Z1156 85),(R u101 Z1932 101),(R u120 Z2901 120)⟩,⟨⟨(R u12 Z522 12),Z4032,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1388,(R u74 Z2161 74),(R u128 Z3294 128)⟩,⟨⟨Z787,Z4102,Z787,Z787⟩,Z1562,Z2365,Z3525⟩,⟨Z979,Z1763,(R Z2592 u122 122),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,Z1812,Z2649⟩,⟨⟨(R Z323 u5 5),Z3984,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z618,Z4053,Z618,Z618⟩,(R u21 Z1455 21),Z2221,Z3323⟩,⟨⟨(R Z828 u76 76),Z4124,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1598,Z2390,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3908,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),Z1853,Z2753⟩,⟨⟨Z404,Z4001,Z404,Z404⟩,(R u121 Z1277 121),Z2044,(R u128 Z3084 128)⟩,⟨⟨(R Z697 u10 10),Z4070,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1514,Z2276,Z3434⟩,⟨⟨Z920,Z4142,Z920,Z920⟩,Z1659,Z2424,Z3665⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨(R u74 Z505 74),Z4019,(R u74 Z505 74),(R u74 Z505 74)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z2096 121),Z3231⟩,⟨⟨Z773,Z4088,Z773,Z773⟩,Z1547,Z2340,Z3505⟩,⟨⟨Z946,Z4165,Z946,Z946⟩,Z1749,(R u128 Z2467 128),Z3747⟩⟩,⟨⟨⟨Z186,Z3967,Z186,Z186⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨Z550,Z4036,Z550,Z550⟩,Z1392,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z791,Z4106,Z791,Z791⟩,Z1571,Z2370,Z3550⟩,⟨Z984,Z1773,Z2601,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,Z996,Z1791,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z270 u5 5),Z3972,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,Z1957,(R u121 Z2941 121)⟩,⟨⟨Z557,Z4041,Z557,Z557⟩,Z1425,Z2198,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u12 Z796 12),Z4112,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1583,Z2375,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u116 116),Z1822,Z2657⟩,⟨⟨Z343,Z3989,Z343,Z343⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨Z648,Z4058,Z648,Z648⟩,(R u85 Z1488 85),Z2254,Z3333⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4130,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1604,Z2401,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R Z1868 u116 116),(R u120 Z2793 120)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4006,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1316,(R u120 Z2049 120),(R u121 Z3138 121)⟩,⟨⟨(R u74 Z708 74),Z4076,(R u74 Z708 74),(R u74 Z708 74)⟩,Z1532,(R u101 Z2310 101),Z3449⟩,⟨⟨Z925,Z4148,Z925,Z925⟩,(R u101 (R u65 Z1703 65) 101),Z2432,Z3707⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3954,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1130 21),Z1905,Z2851⟩,⟨⟨(R u12 Z515 12),Z4024,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1375,Z2112,(R u128 Z3241 128)⟩,⟨⟨(R u12 Z778 12),Z4093,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1554,Z2345,Z3514⟩,⟨Z962,Z1754,Z2541,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),Z1799,Z2639⟩,⟨⟨Z288,Z3976,Z288,Z288⟩,Z1196,(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z562 u76 76),Z4045,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1433,Z2206,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z811,Z4116,Z811,Z811⟩,Z1587,Z2382,Z3577⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3898,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u21 Z1049 21),Z1837,Z2667⟩,⟨⟨Z372,Z3993,Z372,Z372⟩,(R u120 Z1227 120),Z2022,(R u121 Z3037 121)⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,Z1500,Z2261,Z3341⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,(R (R Z1629 u28 28) u64 64),Z2412,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3941,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u37 Z1879 37),Z2806⟩,⟨⟨(R u65 Z450 65),Z4012,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1325,(R u120 Z2053 120),Z3155⟩,⟨⟨Z747,Z4081,Z747,Z747⟩,Z1538,(R u101 Z2320 101),Z3458⟩,⟨⟨Z932,Z4153,Z932,Z932⟩,Z1724,Z2450,Z3716⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3959,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1140 21),(R u37 Z1909 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u12 Z519 12),Z4028,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1385,Z2154,(R u128 Z3291 128)⟩,⟨⟨(R u12 Z783 12),Z4099,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1559,Z2359,Z3521⟩,⟨Z970,Z1758,(R (R Z2588 u116 116) u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,Z1809,(R Z2644 u116 116)⟩,⟨⟨(R Z296 u69 69),Z3981,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,(R u37 Z1972 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4050,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,(R Z1445 u76 76),Z2218,Z3319⟩,⟨⟨Z818,Z4121,Z818,Z818⟩,Z1595,Z2387,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3903,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1061 85),(R Z1843 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z3998,Z401,Z401⟩,(R u121 Z1268 121),(R Z2035 u56 56),(R u121 Z3041 121)⟩,⟨⟨(R Z693 u10 10),Z4067,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1511,(R Z2272 u76 76),Z3427⟩,⟨⟨Z898,Z4139,Z898,Z898⟩,(R u128 Z1647 128),Z2417,Z3660⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),(R u101 Z1891 101),(R Z2829 u56 56)⟩,⟨⟨(R u74 Z502 74),Z4016,(R u74 Z502 74),(R u74 Z502 74)⟩,Z1341,(R u120 Z2057 120),(R u128 Z3199 128)⟩,⟨⟨Z764,Z4085,Z764,Z764⟩,Z1544,Z2332,Z3488⟩,⟨⟨Z943,Z4159,Z943,Z943⟩,Z1728,(R Z2459 u64 64),Z3724⟩⟩,⟨⟨⟨Z179,Z3963,Z179,Z179⟩,(R u85 Z1157 85),(R u101 Z1933 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z531,Z4033,Z531,Z531⟩,Z1389,(R Z2164 u122 122),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u12 Z788 12),Z4103,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1563,Z2366,Z3545⟩,⟨Z980,Z1765,(R (R Z2593 u116 116) u122 122),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,Z1029,Z1813,Z2650⟩,⟨⟨Z331,Z3985,Z331,Z331⟩,(R u120 Z1218 120),(R u101 Z1988 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R Z643 u5 5),Z4054,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),Z2222,Z3325⟩,⟨⟨(R Z829 u76 76),Z4125,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1599,Z2391,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3909,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),Z1855,(R Z2776 u56 56)⟩,⟨⟨Z405,Z4002,Z405,Z405⟩,(R u121 Z1280 121),(R u120 Z2045 120),(R u128 Z3085 128)⟩,⟨⟨(R u74 Z698 74),Z4071,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1515,(R u37 Z2278 37),Z3436⟩,⟨⟨Z921,Z4143,Z921,Z921⟩,(R u37 (R u1 Z1666 1) 37),Z2425,Z3666⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4020,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2100 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z774,Z4089,Z774,Z774⟩,Z1549,Z2341,Z3506⟩,⟨⟨Z954,Z4166,Z954,Z954⟩,Z1750,(R u128 Z2478 128),Z3749⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3968,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨Z551,Z4037,Z551,Z551⟩,Z1393,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z792,Z4107,Z792,Z792⟩,Z1572,Z2371,Z3551⟩,⟨Z985,Z1774,Z2604,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z1796,(R Z2619 u59 59)⟩,⟨⟨Z284,Z3973,Z284,Z284⟩,Z1187,Z1958,(R u121 Z2942 121)⟩,⟨⟨Z558,Z4042,Z558,Z558⟩,Z1427,Z2203,(R u128 Z3306 128)⟩,⟨⟨Z797,Z4113,Z797,Z797⟩,Z1584,Z2376,Z3570⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3886,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1040 u116 116),Z1824,Z2661⟩,⟨⟨(R Z347 u69 69),Z3990,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1224 120),Z2009,(R u121 Z3028 121)⟩,⟨⟨Z660,Z4059,Z660,Z660⟩,(R u85 Z1490 85),Z2255,Z3335⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4131,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1606,Z2404,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R Z1869 u116 116),Z2796⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4007,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u74 Z1317 74),Z2050,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z715 74),Z4077,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1533,(R u101 Z2311 101),Z3451⟩,⟨⟨Z927,Z4149,Z927,Z927⟩,(R u101 (R u65 Z1704 65) 101),Z2435,Z3708⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3955,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1131 21),(R u37 Z1906 37),Z2858⟩,⟨⟨(R u12 Z516 12),Z4025,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1377,Z2117,(R u128 Z3245 128)⟩,⟨⟨Z780,Z4094,Z780,Z780⟩,Z1556,Z2349,Z3515⟩,⟨Z967,Z1755,Z2574,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),Z1800,(R Z2641 u116 116)⟩,⟨⟨Z289,Z3978,Z289,Z289⟩,Z1199,(R u37 Z1962 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z4047,(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,Z1435,Z2213,(R u128 Z3313 128)⟩,⟨⟨Z812,Z4117,Z812,Z812⟩,Z1588,Z2383,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z3995,Z378,Z378⟩,(R u120 Z1228 120),Z2026,(R u121 Z3038 121)⟩,⟨⟨Z681,Z4064,Z681,Z681⟩,Z1501,Z2263,Z3375⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,(R (R Z1631 u28 28) u64 64),Z2413,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3942,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1086 21),(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨(R u74 Z491 74),Z4013,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u74 Z1328 74),(R u120 Z2054 120),Z3158⟩,⟨⟨Z748,Z4082,Z748,Z748⟩,Z1539,Z2325,Z3460⟩,⟨⟨Z933,Z4156,Z933,Z933⟩,Z1725,(R (R Z2456 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,(R u21 Z1142 21),(R u37 Z1910 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u12 Z520 12),Z4029,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1386,(R u74 Z2156 74),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u12 Z784 12),Z4100,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1560,Z2361,Z3522⟩,⟨Z971,Z1760,(R (R Z2589 u116 116) u122 122),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,Z1810,(R Z2645 u116 116)⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R u101 Z1985 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4051,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R Z1446 u76 76),Z2219,Z3321⟩,⟨⟨(R Z824 u76 76),Z4122,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1596,Z2388,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R Z1844 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z3999,Z402,Z402⟩,(R u121 Z1271 121),Z2042,Z3052⟩,⟨⟨(R Z694 u10 10),Z4068,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1512,(R Z2274 u76 76),Z3432⟩,⟨⟨Z899,Z4140,Z899,Z899⟩,(R u128 Z1651 128),Z2420,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨(R u74 Z503 74),Z4017,(R u74 Z503 74),(R u74 Z503 74)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2059,(R Z3209 u122 122)⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1545,Z2333,Z3500⟩,⟨⟨Z944,Z4160,Z944,Z944⟩,Z1732,(R (R Z2460 u44 44) u64 64),Z3742⟩⟩,⟨⟨⟨Z180,Z3964,Z180,Z180⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,Z1390,Z2170,(R u128 Z3297 128)⟩,⟨⟨(R u12 Z789 12),Z4104,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1566,Z2367,Z3546⟩,⟨Z982,Z1770,Z2594,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1036,Z1814,Z2651⟩,⟨⟨Z332,Z3986,Z332,Z332⟩,Z1219,(R u101 Z1995 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z644 u5 5),Z4055,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1475 85),Z2250,Z3327⟩,⟨⟨Z830,Z4126,Z830,Z830⟩,Z1601,Z2392,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3910,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R Z1865 u116 116),(R u120 Z2790 120)⟩,⟨⟨Z406,Z4003,Z406,Z406⟩,Z1282,Z2046,(R u128 Z3097 128)⟩,⟨⟨Z701,Z4072,Z701,Z701⟩,Z1516,(R u37 Z2285 37),Z3437⟩,⟨⟨Z922,Z4145,Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),Z2426,Z3668⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3951,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1112 85),(R u101 Z1898 101),(R u120 Z2840 120)⟩,⟨⟨(R (R u74 Z507 74) u76 76),Z4021,(R (R u74 Z507 74) u76 76),(R (R u74 Z507 74) u76 76)⟩,(R (R Z1367 u25 25) u59 59),(R u121 Z2102 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z775,Z4090,Z775,Z775⟩,Z1550,Z2342,Z3508⟩,⟨⟨Z956,Z4167,Z956,Z956⟩,Z1751,Z2483,Z3752⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3969,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨Z554,Z4038,Z554,Z554⟩,Z1421,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 Z3302 128)⟩,⟨⟨Z793,Z4108,Z793,Z793⟩,Z1573,Z2372,Z3563⟩,⟨Z988,Z1785,Z2613,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,Z1797,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z286,Z3974,Z286,Z286⟩,Z1190,(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨(R Z559 u76 76),Z4043,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1429,Z2204,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z805,Z4114,Z805,Z805⟩,Z1585,Z2377,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u116 116),Z1825,Z2662⟩,⟨⟨(R Z349 u69 69),Z3991,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1225,Z2011,(R u121 Z3029 121)⟩,⟨⟨(R Z665 u69 69),Z4060,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1493 85),Z2257,Z3337⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4132,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1608,Z2408,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R Z1870 u116 116),Z2797⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4008,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1319,(R u120 Z2051 120),(R u121 Z3144 121)⟩,⟨⟨Z721,Z4078,Z721,Z721⟩,Z1536,(R u101 Z2316 101),Z3452⟩,⟨⟨Z929,Z4151,Z929,Z929⟩,Z1712,Z2437,Z3710⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3956,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1132 21),(R u37 Z1907 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u12 Z517 12),Z4026,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1378,(R (R (R Z2139 u10 10) u41 41) u44 44),(R u128 Z3247 128)⟩,⟨⟨Z781,Z4097,Z781,Z781⟩,Z1557,Z2354,Z3517⟩,⟨Z968,Z1756,Z2577,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),Z1801,(R Z2642 u116 116)⟩,⟨⟨Z291,Z3979,Z291,Z291⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z4048,(R (R u12 (R Z587 u10 10) 12) u44 44),(R (R u12 (R Z587 u10 10) 12) u44 44)⟩,Z1438,Z2215,Z3317⟩,⟨⟨Z813,Z4118,Z813,Z813⟩,Z1591,Z2385,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1840 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z388,Z3996,Z388,Z388⟩,Z1229,Z2029,(R u121 Z3039 121)⟩,⟨⟨Z687,Z4065,Z687,Z687⟩,Z1503,Z2266,Z3388⟩,⟨⟨Z895,Z4136,Z895,Z895⟩,(R (R Z1632 u28 28) u64 64),Z2414,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u101 Z1889 101),Z2824⟩,⟨⟨(R u74 Z492 74),Z4014,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u74 Z1331 74),Z2055,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z749,Z4083,Z749,Z749⟩,Z1542,Z2329,Z3465⟩,⟨⟨Z936,Z4157,Z936,Z936⟩,Z1726,(R Z2457 u44 44),Z3721⟩⟩,⟨⟨⟨Z174,Z3961,Z174,Z174⟩,(R u21 Z1144 21),(R u37 Z1915 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u12 Z521 12),Z4031,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1387,(R u74 Z2158 74),(R u128 Z3293 128)⟩,⟨⟨Z786,Z4101,Z786,Z786⟩,Z1561,Z2362,Z3524⟩,⟨Z972,Z1761,(R (R Z2591 u116 116) u122 122),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,Z1811,Z2646⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z4052,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,(R u21 Z1449 21),Z2220,Z3322⟩,⟨⟨(R Z826 u76 76),Z4123,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1597,Z2389,Z3615⟩⟩,⟨⟨⟨Z88,Z3907,Z88,Z88⟩,(R u85 Z1064 85),Z1846,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,Z4000,Z403,Z403⟩,(R u121 Z1274 121),(R u120 Z2043 120),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z695,Z4069,Z695,Z695⟩,Z1513,(R Z2275 u76 76),Z3433⟩,⟨⟨Z908,Z4141,Z908,Z908⟩,Z1653,Z2421,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u101 Z1894 101),(R u120 Z2837 120)⟩,⟨⟨(R u74 Z504 74),Z4018,(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2093 121),Z3211⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1546,Z2339,Z3501⟩,⟨⟨Z945,Z4161,Z945,Z945⟩,Z1737,(R (R Z2461 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨Z183,Z3966,Z183,Z183⟩,(R u85 Z1167 85),(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,Z1391,Z2188,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u12 Z790 12),Z4105,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1569,Z2368,Z3547⟩,⟨Z983,Z1771,Z2600,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u116 116),Z1817,Z2655⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,Z1220,(R u101 Z1996 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z645,Z4056,Z645,Z645⟩,(R u85 Z1482 85),Z2251,Z3328⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1602,Z2394,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3911,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1073 85),Z1866,(R u120 Z2791 120)⟩,⟨⟨(R u1 Z417 1),Z4004,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,(R u120 Z2047 120),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u74 Z702 74),Z4073,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1525,(R u101 Z2304 101),Z3439⟩,⟨⟨Z923,Z4146,Z923,Z923⟩,(R u101 (R u65 Z1692 65) 101),Z2427,Z3670⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3952,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1128,(R u101 Z1901 101),(R u120 Z2842 120)⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,Z1369,(R u121 Z2106 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z776,Z4091,Z776,Z776⟩,Z1552,Z2343,Z3510⟩,⟨Z957,Z1752,(R u121 Z2516 121),Z3756⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3970,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1171 85),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,Z1422,(R (R Z2195 u44 44) u59 59),(R u128 Z3303 128)⟩,⟨⟨(R u12 Z794 12),Z4109,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1580,Z2373,Z3564⟩,⟨Z989,Z1787,(R (R Z2615 u49 49) u59 59),Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
