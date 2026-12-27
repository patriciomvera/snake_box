import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1885779 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 134153036538004) (lf 53332555767837) (lf 3457321)) (node (lf 46730922074117) (lf 69823216672799) (lf 1876069) (lf 3277151)) (node (lf 85837127663781805736280084) (lf 12101532526851584983048) (lf 1648386740299874350) (lf 136349643374616)) (node (lf 10773348923201055662084) (lf 123709085524113) (lf 140204578693311) (lf 138550679928886))) (node (node (lf 40133852209159) (lf 106115288719513) (lf 139103322218701) (lf 3473717)) (node (lf 30238247673875) (lf 106115557171377) (lf 1612345848116068390) (lf 3506535)) (node (lf 86441664369572614550765582) (lf 14631420108) (lf 2056439) (lf 92369580261406)) (node (lf 10920940892388331913224) (lf 990910679573102740) (lf 1729450434685042752) (lf 136352864600136))) (node (node (lf 9887797121271134814221) (lf 9150449853405433495704) (lf 69825364353055) (lf 3227973)) (node (lf 118209782210711) (lf 55531042086981) (lf 66527500738633) (lf 3449251)) (node (lf 18143888220177) (lf 6376005711) (lf 17114783975) (lf 1736788)) (node (lf 7315365933) (lf 119311441764553) (lf 3178765) (lf 125359358771296))) (node (node (lf 97317584773257) (lf 106115557138589) (lf 140202699514015) (lf 3260747)) (node (lf 6789122479188201341064) (lf 47833655336967) (lf 16712016041) (lf 116557896908816)) (node (lf 123705863938201) (lf 1712209) (lf 1121530463204868280) (lf 126455112319016)) (node (lf 11215908654132681342992) (lf 123709622395033) (lf 3424537) (lf 11215908654132681342992)))) (node (node (node (lf 1409392645) (lf 170428463505430) (lf 51132995575837) (lf 3195179)) (node (lf 46732801122309) (lf 140200686117047) (lf 1603338648727093284) (lf 3473761)) (node (lf 103914654638235) (lf 119310502125705) (lf 139654017630414) (lf 92369446043676)) (node (lf 56627600613383) (lf 745557) (lf 1148555359906676926) (lf 117660629778496))) (node (node (lf 22541666230281) (lf 136901614297241) (lf 121510330736797) (lf 3408183)) (node (lf 47830836387863) (lf 7121298999747529801888) (lf 135255904026855) (lf 3244397)) (node (lf 122608365592731) (lf 7315497029) (lf 16712114389) (lf 116558836432926)) (node (lf 127555161366664) (lf 1761367) (lf 3227907) (lf 123159530176596))) (node (node (lf 13691486349) (lf 1414164371881811994) (lf 123710025162959) (lf 3211591)) (node (lf 1253401) (lf 117111747322053) (lf 15638257893) (lf 3187075)) (node (lf 53328528744465) (lf 7449731143) (lf 16577781943) (lf 1884262)) (node (lf 3288719375) (lf 136904298930391) (lf 3211535) (lf 126459138850916))) (node (node (lf 1543675923) (lf 105565801316508) (lf 6510338141) (lf 3211601)) (node (lf 7969822190145161576584) (lf 12027736550504854511622) (lf 68726792429645) (lf 139647641436176)) (node (lf 106113677861009) (lf 53331750363153) (lf 139654890217690) (lf 100067638165556)) (node (lf 12953460881) (lf 9150562459341049888920) (lf 3244315) (lf 12953460881)))) (node (node (node (lf 2617319431) (lf 104465954168982) (lf 139103322218715) (lf 3178801)) (node (lf 117110136316053) (lf 139650863194294) (lf 134156258181349) (lf 3375461)) (node (lf 8117288054694580748428) (lf 8560262142083443753096) (lf 15906709681) (lf 109961632350236)) (node (lf 1384489) (lf 745491) (lf 8523849793) (lf 136352327729216))) (node (node (lf 92919001391241) (lf 136901614280873) (lf 1826911) (lf 3440955)) (node (lf 47832446984211) (lf 869299194036617376) (lf 135255904018630) (lf 3244399)) (node (lf 8191210140627843072142) (lf 14832738501) (lf 16980549813) (lf 126454441230366)) (node (lf 483373) (lf 119311441649815) (lf 3293443) (lf 138552693194836))) (node (node (lf 9961593105864873598982) (lf 68723570860085) (lf 123710025097375) (lf 3342663)) (node (lf 10330320810210796666888) (lf 116561924391109) (lf 15638257833) (lf 3539325)) (node (lf 123705863954589) (lf 14027448519) (lf 136905775456441) (lf 98967321215016)) (node (lf 7449600047) (lf 136903762043033) (lf 3522833) (lf 136354877866086))) (node (node (lf 1220629) (lf 35738356244535) (lf 6510321697) (lf 3490133)) (node (lf 50029859676187) (lf 127008023109831) (lf 15906676941) (lf 92369177608216)) (node (lf 7084274890716363292816) (lf 14027448521) (lf 1139548161054703836) (lf 125356405981236)) (node (lf 169328817643540) (lf 14967087323) (lf 3490079) (lf 169328817643540)))) (node (node (node (lf 4764917767) (lf 135252682399894) (lf 139103053766813) (lf 3326257)) (node (lf 116560313385109) (lf 11806208975238779502624) (lf 1892455) (lf 3539301)) (node (lf 86440483642843358226989070) (lf 181425459019852) (lf 130857454665904) (lf 126454307012636)) (node (lf 26940786647049) (lf 1531274456545656852) (lf 8389599329) (lf 117661166649416))) (node (node (lf 109961364504713) (lf 136902151184537) (lf 53332689936415) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 55530505183301) (lf 57731273498665) (lf 3252619)) (node (lf 53328528793629) (lf 14832738445) (lf 17114800375) (lf 1474612)) (node (lf 4094042157) (lf 1108007568621101206) (lf 3457285) (lf 126458199326806))) (node (node (lf 44533509398543) (lf 33538661785629) (lf 140202699612319) (lf 3539273)) (node (lf 1261025489527668744) (lf 1630279) (lf 15638241481) (lf 3211649)) (node (lf 106113677910161) (lf 13893165199) (lf 1121531563521933496) (lf 116559507521576)) (node (lf 26941189333009) (lf 136903762026697) (lf 3227927) (lf 26941189333009))) (node (node (lf 29139004465171) (lf 34638576148511) (lf 1013431976714764448) (lf 3277149)) (node (lf 10604478619) (lf 126458200178887) (lf 1957999) (lf 116558433779736)) (node (lf 55528894308389) (lf 14027432137) (lf 1139544861982818492) (lf 117659958689846)) (node (lf 103366442524820) (lf 53332555816989) (lf 3211559) (lf 103366442524820))))) (node (node (node (node (lf 872488965) (lf 1499191) (lf 53332555702301) (lf 3506473)) (node (lf 46732801155093) (lf 96114251527134608856891438) (lf 59930162274341) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 12101532530700077023240) (lf 17114718439) (lf 139648178307096)) (node (lf 30239724216359) (lf 14027399313) (lf 1148555360443678942) (lf 139650191573046))) (node (node (lf 22541666164741) (lf 136902151184567) (lf 123709890863261) (lf 3506485)) (node (lf 47830433718291) (lf 106115557171361) (lf 13208364209916567142438) (lf 3539303)) (node (lf 88521357615255) (lf 1679437) (lf 16779231476) (lf 100066161770526)) (node (lf 128104984289417) (lf 1098999269854716052) (lf 3162371) (lf 138551887888456))) (node (node (lf 9887797121271134789636) (lf 9150449853405299277976) (lf 105785658223678075989245982) (lf 3293509)) (node (lf 100066162573463) (lf 55530505150469) (lf 66527500738601) (lf 3473785)) (node (lf 35736342732825) (lf 7449747535) (lf 17114783959) (lf 1753174)) (node (lf 7315234829) (lf 136903762043093) (lf 3195149) (lf 126458870415456))) (node (node (lf 7674638256168252850316) (lf 139101174472885) (lf 8265145767599913156766) (lf 3293515)) (node (lf 7969714099905612644488) (lf 56629748359175) (lf 15638012073) (lf 117657408552976)) (node (lf 106113677893777) (lf 53331750412361) (lf 17114833147) (lf 136350717116456)) (node (lf 106114751733905) (lf 136904298930329) (lf 3473689) (lf 106114751733905)))) (node (node (node (lf 2483200005) (lf 170427993604118) (lf 68725718556701) (lf 3244331)) (node (lf 83418980840616371454885892) (lf 140200686117023) (lf 13134568226422339960868) (lf 3490145)) (node (lf 103914386186389) (lf 128106595147913) (lf 16040960233) (lf 98966515908636)) (node (lf 56628540137479) (lf 696339) (lf 1148553160883421374) (lf 123158187999296))) (node (node (lf 40133852274697) (lf 106115288703145) (lf 139103053717661) (lf 3473719)) (node (lf 30238247673863) (lf 869299194305118384) (lf 130857454854342) (lf 3342701)) (node (lf 7010483411371519295630) (lf 7315496973) (lf 16712114357) (lf 117658348077086)) (node (lf 127555698237576) (lf 1540282755446259734) (lf 3252619) (lf 125358553464916))) (node (node (lf 25840603766799) (lf 1548349) (lf 140202833862871) (lf 3227975)) (node (lf 18143619768341) (lf 125907840344261) (lf 136904835916005) (lf 3219847)) (node (lf 53330676293657) (lf 5302181903) (lf 16577650871) (lf 2031736)) (node (lf 7449485359) (lf 123709622509721) (lf 3244303) (lf 136354743648356))) (node (node (lf 1812111379) (lf 138551351550108) (lf 6510338129) (lf 3244369)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 68726792429613) (lf 85772107743256)) (node (lf 123705863905425) (lf 12396576851988690042896) (lf 2072701) (lf 105565196386356)) (node (lf 1482805) (lf 9150593986187843141784) (lf 3490077) (lf 1482805)))) (node (node (node (lf 4764803079) (lf 135252682408119) (lf 123709890977949) (lf 3211569)) (node (lf 117110136348821) (lf 139650863194270) (lf 129757943210180) (lf 3391845)) (node (lf 8117414157133615890572) (lf 647245) (lf 15906513073) (lf 116558702215196)) (node (lf 26940786663461) (lf 1744981) (lf 8523817057) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 136901614280857) (lf 53332690034719) (lf 3277117)) (node (lf 30238650327047) (lf 869298094524989600) (lf 1908841) (lf 3260783)) (node (lf 1318945) (lf 15906480325) (lf 16443547861) (lf 138549069316126)) (node (lf 483375) (lf 135804653068487) (lf 3326211) (lf 139652204838996))) (node (node (lf 13825605775) (lf 35738221977629) (lf 140202833862815) (lf 3408201)) (node (lf 1261025489527685140) (lf 125358017413317) (lf 136904835915977) (lf 3383707)) (node (lf 88521357598865) (lf 14966989007) (lf 136905775325369) (lf 100066832859176)) (node (lf 7449468943) (lf 123709622493385) (lf 3277077) (lf 138553901154406))) (node (node (lf 15944596496403) (lf 35738356211759) (lf 12986944728738600452128) (lf 3359063)) (node (lf 10404369013426366930962) (lf 117661570236615) (lf 16980484301) (lf 98966247473176)) (node (lf 29140078370853) (lf 15101206735) (lf 1139548161054703804) (lf 105565330604086)) (node (lf 169328347742228) (lf 1126021967399051418) (lf 3522847) (lf 169328347742228)))) (node (node (node (lf 4765048839) (lf 106115288719541) (lf 123709890928845) (lf 3375413)) (node (lf 116560313417877) (lf 106115691421881) (lf 61029808136231) (lf 3359079)) (node (lf 86441664234464075638292494) (lf 1695949) (lf 129757943038128) (lf 138548935098396)) (node (lf 10920940892388331929636) (lf 121510599237829) (lf 8389599297) (lf 123158724870216))) (node (node (lf 109962438312073) (lf 136901614182553) (lf 69825498701855) (lf 3522881)) (node (lf 100615985504407) (lf 55531042054213) (lf 66527500755017) (lf 3375481)) (node (lf 18144022437905) (lf 15906480269) (lf 16712130791) (lf 1490998)) (node (lf 7315267629) (lf 1108004270018969750) (lf 3514795) (lf 136353804124246))) (node (node (lf 44533509529617) (lf 68723570810925) (lf 140202699579599) (lf 3162443)) (node (lf 119307280507029) (lf 47834058006599) (lf 15638241449) (lf 86871082516496)) (node (lf 123705863954577) (lf 16040845519) (lf 1121531563521802424) (lf 117659019165736)) (node (lf 35737416605737) (lf 119311307448473) (lf 3277079) (lf 35737416605737))) (node (node (lf 29139004497941) (lf 69823216705591) (lf 1013431976714698912) (lf 3162463)) (node (lf 14631010459) (lf 1646665) (lf 69826438291535) (lf 117657945423896)) (node (lf 55528088969221) (lf 15101206733) (lf 2089087) (lf 123157516910646)) (node (lf 134153036562613) (lf 68725718605909) (lf 3309863) (lf 134153036562613))))) (node (node (node (node (lf 1409359877) (lf 34638307581975) (lf 68725987057693) (lf 3522857)) (node (lf 29139004465157) (lf 96114251527134608856825886) (lf 1603340847951945796) (lf 3342687)) (node (lf 85837127663780156267462668) (lf 12101532530700077006856) (lf 16040911055) (lf 86871887822876)) (node (lf 30239321546759) (lf 15101206673) (lf 1148555360443678910) (lf 109964048269376))) (node (node (lf 40133852209157) (lf 101717107875993) (lf 139103322218653) (lf 3522869)) (node (lf 17044108140551) (lf 106115557105825) (lf 131407277777095) (lf 3178861)) (node (lf 105014166282391) (lf 5436448837) (lf 16980582645) (lf 105563719991326)) (node (lf 101166882300040) (lf 1098997070629994644) (lf 3187075) (lf 139651399532616))) (node (node (lf 112710479126669) (lf 4228358203) (lf 123710025195735) (lf 3342661)) (node (lf 117658348617879) (lf 55531042021381) (lf 57731139051561) (lf 3506553)) (node (lf 53328528777241) (lf 5436465167) (lf 17114783927) (lf 1835104)) (node (lf 3288719399) (lf 119311441764505) (lf 3244301) (lf 138553498501216))) (node (node (lf 7674638256168252850312) (lf 139101174472861) (lf 9371950412022486253726) (lf 3342667)) (node (lf 7969822190145161576596) (lf 56630687948871) (lf 136904835670185) (lf 126453501706256)) (node (lf 123705863938193) (lf 53331750412305) (lf 16980599003) (lf 138549740404776)) (node (lf 12953460905) (lf 136903761928345) (lf 3490073) (lf 12953460905)))) (node (node (node (lf 4630683653) (lf 1396149973036613654) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 99516339658901) (lf 140200551833759) (lf 130307766132933) (lf 3514795)) (node (lf 121506572230805) (lf 8560262142083443769540) (lf 16040960209) (lf 100066027552796)) (node (lf 10846928735012546469894) (lf 745559) (lf 8523849849) (lf 125357211287616))) (node (node (lf 40134926016521) (lf 106115288703129) (lf 139103053652125) (lf 3506487)) (node (lf 47830433718279) (lf 869299194305118368) (lf 135255501365446) (lf 3162479)) (node (lf 8191075032088930599054) (lf 14027432133) (lf 16980549861) (lf 123155906297886)) (node (lf 1044936280432255112) (lf 122610110881991) (lf 3260675) (lf 126458065109076))) (node (node (lf 43432789811215) (lf 35738222026805) (lf 123710025162911) (lf 3260743)) (node (lf 13745439023113) (lf 125908377215173) (lf 16712016103) (lf 3416479)) (node (lf 88521357631641) (lf 7449862223) (lf 2039929) (lf 2064508)) (node (lf 4228243495) (lf 136903762043081) (lf 3260687) (lf 138553766936676))) (node (node (lf 172051) (lf 138551150149788) (lf 6510338081) (lf 3391829)) (node (lf 17044376608787) (lf 127007486189767) (lf 1639378441399271468) (lf 86871619387416)) (node (lf 123708011454617) (lf 12396644407632502292496) (lf 68726792364093) (lf 109963242962996)) (node (lf 33538661720085) (lf 778331) (lf 3522845) (lf 33538661720085)))) (node (node (node (lf 4764852231) (lf 1107989974287310998) (lf 139103053766869) (lf 3244337)) (node (lf 98966516727957) (lf 1581121) (lf 134155989721284) (lf 3457381)) (node (lf 1302559) (lf 745549) (lf 130857723298000) (lf 117658213859356)) (node (lf 22542605918217) (lf 6241820693) (lf 8523817025) (lf 139650862661696))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 69825498701911) (lf 3244351)) (node (lf 47832447049751) (lf 1613893) (lf 66527500755045) (lf 3285391)) (node (lf 18144022470681) (lf 13758931085) (lf 16443547829) (lf 139648580960286)) (node (lf 163831125229612) (lf 1108007568621101254) (lf 3350935) (lf 123159664394326))) (node (node (lf 13825720463) (lf 68723839311925) (lf 140202699612375) (lf 3457353)) (node (lf 1261021641035644936) (lf 125358554284229) (lf 136904835915945) (lf 3473791)) (node (lf 106113677910169) (lf 14966972615) (lf 136904835801273) (lf 105564391079976)) (node (lf 1450033) (lf 136904298930389) (lf 3162391) (lf 139653412798566))) (node (node (lf 29138736029715) (lf 35738356211743) (lf 1013431976714764496) (lf 3490135)) (node (lf 10404369013426501148690) (lf 126457663258823) (lf 139104127590605) (lf 100065759117336)) (node (lf 55528357437477) (lf 14027448465) (lf 1139548161054572732) (lf 109963377180726)) (node (lf 1387141674136010772) (lf 1810525) (lf 3178789) (lf 1387141674136010772)))) (node (node (node (lf 1122313) (lf 136901614297269) (lf 139103322218709) (lf 3391797)) (node (lf 1237015) (lf 106115691389089) (lf 1612349146718330950) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 1794253) (lf 2023669) (lf 139648446742556)) (node (lf 10920940888539839889416) (lf 134705007206597) (lf 8389402689) (lf 125357748158536))) (node (node (lf 42333143965709) (lf 7084382990303170461848) (lf 69825364418639) (lf 3547567)) (node (lf 118208171548823) (lf 46734143692805) (lf 66527500754985) (lf 3408249)) (node (lf 35736342749209) (lf 1695823) (lf 16712130775) (lf 1572928)) (node (lf 4094009381) (lf 1108007568553853078) (lf 3547567) (lf 138552827412566))) (node (node (lf 82209907356971112272592904) (lf 68723570810909) (lf 122609976598687) (lf 3195211)) (node (lf 101715631349909) (lf 56630151028807) (lf 136904835899593) (lf 1179664)) (node (lf 123708011454623) (lf 16040714383) (lf 9187586568371679461560) (lf 123156577386536)) (node (lf 26941055115281) (lf 136903762026649) (lf 3375385) (lf 26941055115281))) (node (node (lf 46731190542357) (lf 34638307647519) (lf 1013431976446263456) (lf 3211615)) (node (lf 1286173) (lf 40136939708425) (lf 69826438291503) (lf 125354526933016)) (node (lf 55528894275589) (lf 14027432081) (lf 69826438225983) (lf 125356540198966)) (node (lf 1098981675520925844) (lf 53332555767885) (lf 3375401) (lf 1098981675520925844))))) (node (node (node (node (lf 4630585349) (lf 170428463505446) (lf 68725718556749) (lf 3162411)) (node (lf 46732801187861) (lf 106115691372703) (lf 1603340847951945764) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 114912455614661) (lf 17114718415) (lf 1277980)) (node (lf 56628540153895) (lf 712789) (lf 1148555360443547838) (lf 116561118134336))) (node (node (lf 40134925950981) (lf 136901614297257) (lf 139103053717709) (lf 3359031)) (node (lf 30238650343447) (lf 106115288670369) (lf 1108016365787996358) (lf 3195245)) (node (lf 105014166282383) (lf 7315529805) (lf 16712114405) (lf 109961766567966)) (node (lf 127555698294953) (lf 1098999269653250196) (lf 3195139) (lf 117661971955796))) (node (node (lf 13691388045) (lf 4228341787) (lf 140202833862875) (lf 3162439)) (node (lf 117659959279767) (lf 11953868503918762827780) (lf 66527500509225) (lf 3539321)) (node (lf 35736342700049) (lf 6375989319) (lf 16577781975) (lf 1867876)) (node (lf 4228259887) (lf 123709622509769) (lf 3162383) (lf 139653010145376))) (node (node (lf 7674638256168252833928) (lf 139100905971869) (lf 1843297) (lf 3178833)) (node (lf 7969822186296669536392) (lf 12027664488512367419398) (lf 1941613) (lf 138548129792016)) (node (lf 123708011454621) (lf 53331750395977) (lf 17114816731) (lf 139649252048936)) (node (lf 11879653521) (lf 8265118743802991411352) (lf 3522841) (lf 11879653521)))) (node (node (node (lf 78582687194285503361908741) (lf 105015777091735) (lf 123709890978005) (lf 3309867)) (node (lf 117108525703317) (lf 105565935550622) (lf 1099008067021611204) (lf 3539297)) (node (lf 103914654638229) (lf 8560226109437932765320) (lf 15906709713) (lf 105563585773596)) (node (lf 10847144907794660253702) (lf 712723) (lf 8523849825) (lf 126456722931776))) (node (node (lf 40134926082057) (lf 136902151184565) (lf 9298154428528259072156) (lf 3522871)) (node (lf 47832447000599) (lf 869299194305052832) (lf 1108016365787996358) (lf 3211631)) (node (lf 8191210140627843104918) (lf 14832771277) (lf 16980549845) (lf 125354929586206)) (node (lf 385069) (lf 122610110881943) (lf 3285391) (lf 136353669906516))) (node (node (lf 9961593105863934074886) (lf 33539064504349) (lf 140202833862863) (lf 3293511)) (node (lf 18143619768329) (lf 125908377247941) (lf 15638257865) (lf 3441021)) (node (lf 106113677910173) (lf 6375989263) (lf 25233924200) (lf 2080894)) (node (lf 7449468967) (lf 119311441666201) (lf 3326223) (lf 139653278580836))) (node (node (lf 188435) (lf 1564735) (lf 6510321745) (lf 3473749)) (node (lf 32437673631771) (lf 127008023060679) (lf 16980484325) (lf 1245208)) (node (lf 123708011454609) (lf 123709085573321) (lf 1711436585126035516) (lf 117659824472116)) (node (lf 169328817643556) (lf 6376087579) (lf 3359007) (lf 169328817643556)))) (node (node (node (lf 2617434119) (lf 135252279746710) (lf 121510733455517) (lf 3260721)) (node (lf 116558702772373) (lf 4362592305) (lf 134156258156740) (lf 3506533)) (node (lf 52228882882575) (lf 745551) (lf 130857723101360) (lf 125354795368476)) (node (lf 26940786663433) (lf 51132995510293) (lf 8523620417) (lf 116561655005256))) (node (node (lf 92369178460297) (lf 136902151184553) (lf 53332690001951) (lf 3277119)) (node (lf 47832446984199) (lf 46734412161093) (lf 57731273498697) (lf 3482023)) (node (lf 18144022470673) (lf 15906611405) (lf 16443416757) (lf 1376296)) (node (lf 3288703013) (lf 999917878962077846) (lf 3416479) (lf 125358687682646))) (node (node (lf 1187857) (lf 68723839311901) (lf 122610245099679) (lf 3490121)) (node (lf 1261025489527685128) (lf 125358554316997) (lf 16712016101) (lf 3539327)) (node (lf 123705863954585) (lf 16040714439) (lf 1121531563521933528) (lf 109962437656616)) (node (lf 35737416622121) (lf 123709622493337) (lf 3211543) (lf 139654889193596))) (node (node (lf 46730922074131) (lf 69823350956087) (lf 8302034753247350751392) (lf 3244381)) (node (lf 120407194837147) (lf 126458200129735) (lf 138554371768524) (lf 105563317338136)) (node (lf 29139809902597) (lf 123709085556937) (lf 1139548160517701820) (lf 116560447045686)) (node (lf 103916265447573) (lf 53332555817045) (lf 3227941) (lf 103916265447573)))) (node (node (node (lf 22541666164743) (lf 106115288719529) (lf 123709890928797) (lf 3424565)) (node (lf 17044108140563) (lf 106115691323553) (lf 1612349146718330918) (lf 3457383)) (node (lf 86441664369572614550798350) (lf 1794255) (lf 2056437) (lf 1294366)) (node (lf 10920940892388331929608) (lf 1098999269854716100) (lf 8120967233) (lf 126457259802696))) (node (node (lf 9887797121270329483268) (lf 9150418326558640242840) (lf 69825364418591) (lf 3178821)) (node (lf 118209782161559) (lf 55530236715013) (lf 57731273269289) (lf 3424633)) (node (lf 53328528793625) (lf 5436465223) (lf 16712130743) (lf 1638472)) (node (lf 7315234853) (lf 123709622509781) (lf 3383707) (lf 139652339056726))) (node (node (lf 97316511015049) (lf 95509714830349899919622172) (lf 140202699579551) (lf 3244363)) (node (lf 119307280490633) (lf 56630687899719) (lf 16712016073) (lf 105562780467216)) (node (lf 106113677893785) (lf 8781650092566125265038) (lf 1121531562716496056) (lf 125355600674856)) (node (lf 35737416572945) (lf 136904298930377) (lf 3408153) (lf 35737416572945))) (node (node (lf 29138736029701) (lf 69823216672815) (lf 1013430876934635680) (lf 3244383)) (node (lf 33537050976269) (lf 12101532530700077023300) (lf 1648378493358686254) (lf 126454038577176)) (node (lf 10773132750418941878276) (lf 15101206729) (lf 1720444884026638398) (lf 126456051843126)) (node (lf 134152768102548) (lf 68725987057749) (lf 3408169) (lf 134152768102548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa3ecc6cd0d25 0x17743edc5bf0ce6 0x1f7e21b87dd81ae 0x1f8629a853705ad) (w 0x15de2bc851f0aed 0x7f22bcc08303e1 0xed23f1c261045a 0x19ca3f2c54308b6)) (q (w 0x1b4c31346738da6 0x8243f4c5dd0fcf 0x1fb604187eb81a6 0x1fbe13f8183040d) (w 0x17d43058181036a 0x168c2d485a50b56 0x2bc06947f18002 0x16242a2828e8fe7))) (q (q (w 0x13bc16947f58b06 0x14bc2b28571073e 0x1fe629783a28fef 0x15c23fdc0b50411) (w 0x1ffe29787fd8ac6 0x2f4400c5430771 0x112417583b69007 0x201e03d81f0900b)) (q (w 0x20263c8823b0ea9 0x1eaa3fec5250ff9 0x1e1a405c7b109de 0x1e463c8878507b2) (w 0xe8a406c5630ae9 0x8e4404480f8122 0x158428e855e9023 0x1586365865c8abf)))) (q (q (q (w 0x202440882350ec5 0x20261bf84748ec7 0x2032408c2631019 0x155a409c2630a62) (w 0x14a42ab48158a4a 0x14ec2698556902f 0x187e360861e9033 0x161240dc7e70c35)) (q (w 0x15242b182890a06 0x1c8c39887330e6a 0x8461468210903b 0x19b240fc4e50abd) (w 0x1a34345466d8d9a 0x1e5410887728d17 0x1bdc11b87008423 0x156a380c7630de2))) (q (q (w 0x11341dc47638a4a 0x208e164839e9043 0x203a412c5630ae5 0x16bc2e6480f8a6e) (w 0x1736118881e8b5f 0x157a095c14d0255 0x14e42ac414d89be 0x20a616483a0904f)) (q (w 0x11fa415c627040d 0x14f43df482d86fe 0x13bc2bb482f8a72 0x16ee2dd85ea9063) (w 0x17ae292852f0f5d 0xc6430786830cc5 0x14f42ad4833836a 0x20de29f855a906b))))) (q (q (q (q (w 0xaaa41cc4e50ab9 0x98c2ba483b83ca 0x1b3435e483d8a62 0x151410a483f8c3a) (w 0x99c29885749083 0x200e22f88029087 0x1fe22ecc6b90bb1 0x1b3430e48458856)) (q (w 0x10b42798576908f 0x210e2b188429093 0x19c240ac5391029 0x8c42ac46718d1a) (w 0x21360f281ac9097 0x1af235fc6c10d7d 0x1b4c34d484f8cda 0xfca429c69110a3))) (q (q (w 0x138c0d548558aca 0x2166210847490af 0x6d242dc545042d 0x14e42ad460f8c1e) (w 0x217e199851490bb 0xd541f883310641 0x1c7a430c47d08fe 0x41a431c743017a)) (q (w 0x152c10b4865880a 0x2132434c73b10cf 0x187c367486b89c6 0xce01980e28c3f) (w 0x155a367c2cd0929 0x14ec2ab486d87b2 0x21c62b1858290df 0x182c439c6b90b51)))) (q (q (q (w 0x21cc32f48758002 0xfca439c3190002 0x122220cc0f70832 0x16d42d9487782f2) (w 0x16dc34984848b67 0x19d22dbc6530b6b 0x1a4e31686758d1a 0x1e1243cc5650a45)) (q (w 0xaba43dc78d0576 0xf0c2ab487d8496 0x1a4c1d5487f8a52 0x220627b85148d27) (w 0x195a3efc0a90fbd 0x220e30186578d1a 0x1eca2f3c5bd0bcd 0x1f438548858b1e))) (q (q (w 0x212e295884a8e17 0x2443c14f0559 0x20aa2d4c5ab0b52 0x149c24745ab8b7e) (w 0x20ae2628300891f 0x20aa444c58f0ecd 0xaec3b8482b805e 0x16f4302476d8eda)) (q (w 0x18be2de862e8c0b 0x1892445c08303e5 0xaf43ce45bd8b7a 0x21d40da4625858a) (w 0x223610e81fe90eb 0xc02305c60b0369 0x197c18c488f805e 0x224627784908cbf)))))) (q (q (q (q (q (w 0x187630e86cd0bbd 0x17fa366c7d90ca5 0x1adc32a48938fb2 0x1c2a44ac5e30cab) (w 0x225406c470b8106 0x226610e8214912f 0x156244dc0a70419 0x514387489d8a76)) (q (w 0x1fa406b489f8296 0x228e33685de9143 0x168e2d285a30001 0x15622d2c2811135) (w 0x1adc30048a5843a 0x35a453c5e30c03 0x4fc3ef48a98156 0x178636085e08fbf))) (q (q (w 0x1de2360c5630b09 0x1c8a455c7890446 0xf6417948ad8152 0x5e4262819c915f) (w 0x16fc313820a9163 0x189e19b839e8b7f 0x22ba44ac89501ad 0x22be294855710fe)) (q (w 0x22ce1ee85290ab9 0xe8a45ac6d30bf9 0xf942ab48b78856 0x22ee13a82069173) (w 0x110c18c85610cf9 0x22f61ee88168ac3 0x229245fc81b03e1 0x113423b48a58a56)))) (q (q (q (w 0x125419984909183 0x67c44183009187 0x11da441c02f0576 0x8e445948c586a2) (w 0x229e45380d89167 0x10fc1d548c7833e 0x135c2ac443f85be 0x20d61e488349193)) (q (w 0x20ca465c1e90561 0x156a466c0ef01e2 0x1562467c52907aa 0x20d2468c53b099a) (w 0x114c2c348d38a56 0x2a4108872491ab 0xdfc1884211813a 0x23661ef814c91af))) (q (q (w 0x11fa46dc4cd0abd 0x237e21088dd86ee 0x15ca34bc68d0d2d 0x1adc34f48e189ce) (w 0x238e226847c8d3f 0x11f2472c0bf10d1 0x1a6a473c3730892 0x12c466469b916a)) (q (w 0x1a5635b86948097 0x22d61d586730d75 0x1514466c2890425 0x23ae1df83b891d3) (w 0x23b626384bd0f3d 0x160a477c4ef0ae5 0x151c25845838a06 0x16ce2d9800091e3))))) (q (q (q (q (w 0x12b2479c5410951 0x23de26488f58a8e 0x85247cc02d0609 0x112c40048fb8526) (w 0x18ee31e863a91fb 0x210247fc2df0941 0xb7c18048418512 0x1a5e34b85e49203)) (q (w 0xe8a472c20311c9 0x18f42f94903883a 0x241624685708be7 0x16262c485210b15) (w 0x22622c5c3c71009 0x14f443f48058a7e 0x2236295888c90ff 0x210244cc53f1149))) (q (q (w 0x2343f148418436 0x1b3e29986ce8fc7 0x10fa452c4b711fd 0x14b424b443f8152) (w 0x8460578210920f 0x2441c4c51105 0x169c00045b18b62 0x62d680008b4f)) (q (w 0x6d2007c5b9001d 0x18240da45ad8c0e 0x6d630681b48b73 0xc62124c6310491) (w 0x197418c46078cb6 0x183633083188c13 0xc62318c6630631 0x1b4c2f743198cca)))) (q (q (q (w 0x3e35b800e8bdf 0x17c22f2c68d0bc9 0x18f42f645f18d1a 0x174631e85d08bdb) (w 0x17522e3c6c90b8d 0x1b2432345d58d92 0x191e364867a8c7b 0x16b232dc6c90d59)) (q (w 0x1b2430345ad8d92 0x170e36585c28c0f 0x169a32ec6cb0d4d 0x1b2c2dc45a78d96) (w 0x182636586088b73 0x19022fbc6b90bed 0x1ae432546418d72 0x198635a86b28c97))) (q (q (w 0x193230bc6b50c2d 0x1ad4000464d8d6a 0x6d635a81b48003 0x190a306c6b50c19) (w 0x1a0c32746438d06 0x16c634185b08c9f 0x173a318c6830c61 0x18e430c45cf8c72)) (q (w 0x18e618e87f68c33 0x122a331c17903e5 0x5e40f7466582f2 0x131c261879c8cf7) (w 0x1a36423867a8d07 0x822353c5490959 0x14d40ff46ad8c5e 0x1ad641f81f08d67))))))) (q (q (q (q (q (q (w 0x12240dd83291065 0xb842d446b7890e 0x1e5a170c3ab071e 0x11d235cc7ab0982) (w 0x1dd2364c44f06e6 0x482365c72704ea 0x484026811d0096 0x13628184a88097)) (q (w 0xeea369c3c10749 0x18fc16347ab813a 0xe2c1c488728fef 0x242603e8398907f) (w 0xe6244bc8970609 0x242e06c88a39146 0x7e2486c40100fa 0x243e336839900e2))) (q (q (w 0x156a488c84703e1 0x244e29e85290786 0x16a248ac5630b0d 0x61c24f49178142) (w 0x35c102819e9233 0x159422b84189237 0x18142f3891a8833 0x2e400085da9237)) (q (w 0x247e10d81fa923b 0x20403b80ab0b65 0x34a490c0d901ae 0x16ca491c0a100ee) (w 0x248c4908023003e 0x249e0508208924b 0x30410ac2870429 0x2452494c54b0436)))) (q (q (q (w 0xa2c391492b8a86 0xa2439a492d8f06 0x34a496c92d050e 0x822497c077013e) (w 0x29c3f549318fce 0x117c145892a8fd7 0x600085d29267 0x1214243817b058d)) (q (w 0x14c40498200926b 0x28403980d2926f 0x1f9617587e49273 0xc12411c4271045) (w 0x82a49dc02f0576 0xa2c157493d830a 0x227c494870c927f 0xb14007489f828a))) (q (q (w 0x3e0bd80230102 0x250600f80a501ad 0x82248bc0ab122d 0x227c3824943814e) (w 0x18da44fc145027e 0xa161228285036a 0xb64177849d0fa5 0x251e13782ae928b)) (q (w 0xe8a4a4c33505a5 0x1c3c3c280930782 0x24fc3a7494b8a6e 0x294439494d84ce) (w 0x21ce4948732814b 0x184a4a7c14f127d 0x25460f084ed0cba 0x13b24a9c1bb064e))))) (q (q (q (q (w 0x6724aac6070d4a 0x16b430849578046 0x3424545ad83c2 0x181e303866692b3) (w 0x13b2333c5b50d79 0x16cc322495b8376 0x7f24aec00d058e 0xf041dc495f8436)) (q (w 0x151c281887092c3 0x24524b1c77f0f06 0x65c1054965851a 0x259e2f3862f01ae) (w 0x122c4b4c00d01b1 0x2ac2d3817b0046 0x150c291496b8142 0x14c43ca896d8ac6))) (q (q (w 0x140c48c878e92df 0x1e542a1887109f2 0x296052856092e3 0x86c3c1893f0e45) (w 0x158649682610552 0x16d249fc1c7040d 0x22a4b9c4e90582 0x151c4b040018002)) (q (w 0x1e524bac7a50faa 0x1e024bbc72508be 0x24a440e496392c6 0x25ee4b1873d12f3) (w 0x247400cc0190941 0x64c06c80d700ee 0x214400784870332 0x1af435d86c30fb2)))) (q (q (q (w 0x3e020897b0a9e 0x3641c5801f0171 0x1794007807d01a6 0x256c30885d50b86) (w 0x110a007c6130cba 0x191c0078313062a 0x10c42a786c50c22 0x72c0e2849e801f)) (q (w 0x214400781e10083 0x10c44bd854f0d76 0x169c0558966801f 0x25322e1c1e10c26) (w 0x1f5c374871d02b2 0x162428187d28bab 0x98c100494d9256 0x1e4a4bfc53112fb))) (q (q (w 0x20406c497192e2 0x71410349818046 0x26042e18983838e 0x1b1c31785e71246) (w 0x1b0a007c00f0a9e 0x170e2a784870d2a 0x261e0dd8985836e 0xe2c2d3400f801e)) (q (w 0x20fa4c4c1e10c26 0x1d324c5c3990582 0x86c487898d84c6 0xc64160873d0d7a) (w 0x258c4c580770b66 0x26240e581c5093e 0x19b44c086bb10a2 0x1b1c2f389410d7a)))))) (q (q (q (q (q (w 0x86c43441cb8a9e 0x2744c4c73d121f 0x72e21881ca931f 0x29c2a789670d8d) (w 0x1af43ec86b69323 0x6c40d781b70a9e 0x170a0d7c9910396 0xc5424f895b0326)) (q (w 0x214402084430a02 0x12720e5c54f0d76 0x72c1a386b7869a 0x1974323865b1327) (w 0x1040f086130c22 0x191e2a786bb10a2 0x1a0430b898303c1 0x185e363862f0886))) (q (q (w 0x19744b3895b12d5 0xc542f381e10c26 0x1b1c317898292d7 0x1b1c30b896b0a9e) (w 0x185e2a786bd0fb2 0x122c06c830312b9 0x2842d3817b0046 0x19744b3895b0156)) (q (w 0x260c2f381e10c26 0x195c30b8313068e 0x1af4362862f0fb2 0x191c4bd854f0d8e) (w 0xbc16346178862 0x25a601189688c8f 0x3e00789870c2d 0x36406b80690b65)))) (q (q (q (w 0x191a30bc19902f6 0x185c245819d12d2 0x190430c81e1038a 0x18664aa865f0632) (w 0x258a323c96f0f25 0x18540f08041121e 0x35c034809d0b52 0x243e0cc817b01b2)) (q (w 0x1c6e13182610e35 0x9bc4b1821b0556 0xb9c28081190946 0x196c0358073009e) (w 0x18442d385c70c7a 0x1ae0ea81e10c26 0x466298826312bd 0x1ac02089630e9a))) (q (q (w 0x1c40178023032e 0x1ae4a080d301ae 0x184c2d382c30911 0x25d43d9419783c2) (w 0x258c01788410587 0x65c0e28041033a 0x243c035809d013e 0x1f6442889410c32)) (q (w 0x1aec2f386050be6 0x1ae2a786c70d7a 0x14c40cbc26303f5 0x184610d874d0b8f) (w 0x2644323898700d5 0x3c2198439035e 0x164c218846b08da 0x62007c59f0b32))))) (q (q (q (q (w 0x19fc4c94017802e 0x176c2ec865d0cc2 0x1a400b80b90bae 0x179c42880d701b2) (w 0x25ec2a786c70d76 0x10c02e406b8862 0x110c02883150087 0xc4c1a78042835f)) (q (w 0x1a142e285cb035e 0x260403e89250b52 0x35c05080ab01b2 0x14402e40438052) (w 0x1a042d385af0012 0x253416141af8cfa 0x3fc181824904de 0x1440e5805d05d2))) (q (q (w 0x1aa4358860b0ca2 0x16a42d980010b96 0x195c35f81dd0862 0x6bc22183ef0d8a) (w 0x7642a786c70ba2 0x1442e786aa81ff 0x24245805d09da 0xc5407f817b001a)) (q (w 0x7640ee81af0886 0x1af43ec86c70ba2 0x256c33340518a9e 0x257400485a90d52) (w 0xd1c1a7830300ba 0x28402180510626 0x35c06c809d0156 0x1b142f385d10cae)))) (q (q (q (w 0x7ac035854f0d8e 0x10e0ec81dd0052 0x16d4028c6bd0a9d 0x174402e832b00d7) (w 0x1b1c2a740ff8582 0x45c04f80a501fe 0x3fe01480d71302 0x17940d7c6c50a9d)) (q (w 0x29207fc0ff0397 0x1740048001007a 0x35c06c8117013e 0x1b1c2f385d11282) (w 0xa40f580ff0a9e 0x179c36340098086 0x1762a780d7007b 0x10e400440a5814e))) (q (q (w 0x11ac00780430866 0x164c2cc859f08da 0x150c22f85868013 0x1e543b98563051a) (w 0x227a007c7930e4a 0x35a021c1330ac2 0x6640c9890f0032 0x11cc4a98487036e)) (q (w 0x1f64428868b0082 0x1af435d86c50bce 0x10c4bd854f0d8e 0x1e0a00cc1d5001e) (w 0x3fe4bc881d08be 0x36400b80691239 0x121c4b4819901ae 0x1042398953090a)))))))) (q (q (q (q (q (q (q (w 0x179c3ec88510d16 0x1b1c35e86bb0d8a 0x10c00c80ff0a9e 0x122200cc1d5001e) (w 0x1a448e817b001a 0x214406b80d9002e 0x1af435d85e70fb2 0x45e4bd854f0d8e)) (q (w 0x193428082e70939 0xd9405c85db0cc2 0x11cc00b806906d2 0x214434580d701b2) (w 0x1b1c35d86c50bce 0x76408b80ff0a9e 0x3c02180190052 0x24dc38e401983aa))) (q (q (w 0xc944ad84868087 0x2e606c83990332 0x1c7a07fc5d50e69 0x117c399411788be) (w 0x92619282c6836f 0x122c160c32712b5 0x16cc35486450492 0xbc01181990b52)) (q (w 0xd3e2cc874c868f 0xd96495828b0e3d 0x21444b8834f0e9e 0x167c2cc85930d76) (w 0x6dc3eb44338a9e 0x10cc08b874e836f 0x14c410044338b26 0x11b617788f488d7)))) (q (q (q (w 0x140c28c4561899e 0x622e5c4cf0b5f 0x164c2cc859f0866 0x10ce2d486a88033) (w 0x250406980b9013e 0x3cc08f40b99302 0x6c418b83450506 0xc9415d81e106d6)) (q (w 0x3ca192c9530b6a 0x71c0e4811f0712 0x185433583250366 0x1f42d486350bd2) (w 0x25043ec80b900ee 0xd1a05cc66d1302 0x250406980d9013e 0x18544c281e081e7))) (q (q (w 0x25620f0c9530b52 0x1b40f0432582f6 0x254c07983251282 0x168c30b895683c3) (w 0x1dd21a2c6a50d56 0xd1e3c1877f0b96 0xd1c1b383630cbd 0x42d480f11312)) (q (w 0xd1416080f3064a 0x48408f809d013e 0x71c0e281c90082 0x11cc1b080b903c2) (w 0x1f64428868b1282 0x1b142f386050be6 0x153c36386bd0d76 0x27e09f81d503d6))))) (q (q (q (q (w 0x1cea05cc21b0b8d 0x3ce04e80f19312 0x1a3c2f3811f81ae 0x6d431b828283c3) (w 0x263c090811b048e 0x47c2ee85ef0e76 0x4fc0f0847300b2 0x27c0ec81dd0052)) (q (w 0x2400c813f1322 0x262cf85990b26 0x19e403b80730819 0x6632f860d0b52) (w 0x1c9202cc1bb12a1 0x86410980c10436 0xe5c4ae409f8a96 0x47e23880088237))) (q (q (w 0x7e20ecc94b0f0d 0x7640eec21b0e36 0x71c0e4812083b3 0x3c404e805c8393) (w 0x786281858881e3 0x7e63eb87d3036e 0x2462141c97712e1 0xa2c0fc858909f2)) (q (w 0xc963eb8733036e 0x29c038828312fe 0x179c42880d701b2 0x3c42a786c70d76) (w 0x14dc3d840f18332 0xfdc1fc81d88333 0x100c0ec434587ea 0x1c41a2801907fa)))) (q (q (q (w 0x34c0178023003e 0x21ca00cc3f501ae 0x103208cc00f0232 0xb1c03986410cee) (w 0x122a039c3970236 0x17cc3ec81c900b2 0x1cc2a786c70d7a 0x1c418983170232)) (q (w 0xbc011801f0052 0x72c06b80d30032 0x11a407880f30e76 0x166406874e8033) (w 0xfd43a6853104c6 0x1b1c4b380a70506 0x642a786bb10a2 0x260048593023e))) (q (q (w 0x140c26782ef094d 0x1ce4ad848a8033 0x133c1778383061d 0x3c63d287d50dd2) (w 0x262cc859f0011 0x672079c01f1151 0x243a341198016 0xe0c267830e8013)) (q (w 0x1e8c37387d3128a 0x47e29881988237 0x247a0ccc5e501a5 0x1cec39e874d04c6) (w 0x99c49b41c9823e 0xa0e32b86c483b3 0xc3e2a18503095d 0x20341a2c5930e9d)))))) (q (q (q (q (q (w 0x1cf44c6811f0e9a 0xfde1b182e8868f 0x167c1fa8599068d 0x1e4c4218794868f) (w 0xfe61fa870f0b26 0x1cea201c40107fe 0x11ac3c0440d8c22 0x100a0eec71b03ba)) (q (w 0xd1c1ff859f081a 0x10362c980fe8807 0x29c20681e90db9 0xa44bf807101a6) (w 0x1b1c2f3874d101a 0x1d32206c71b0a9e 0x103620684698a62 0xe5c0ba84ed0909))) (q (q (w 0x1aa420680d90342 0x260449183f90b52 0x179c30287d901e6 0x100c2a786c70d7a) (w 0xd1c1ff83fd0802 0xd1e1fa80090b3e 0xd1a1cbc14b0e79 0x167c39e434788e2)) (q (w 0x10062cc811e87f3 0x72202cc0590e99 0x263402c41c9852a 0x1f5a201c5990b26) (w 0x103610d80b911d2 0x100c1fc44718e76 0x16643c944018802 0x1c6c02c44038b3e)))) (q (q (q (w 0x3c41b2811a80b3 0x10e41a6891d1232 0x34c4c582b500de 0x214402c807d0732) (w 0x260435e86bb0cda 0x10c4014801f003a 0x204408d406f8a9e 0xcfc15a849d01e2)) (q (w 0x1f44c583990686 0x2144345805908e6 0x1af435d86c50cda 0xa400f801d1302) (w 0x7e202cc06f0a9e 0x1be39987d70516 0x18140cf818712fe 0x1cec053854f0d8e))) (q (q (w 0x1c403e871b12be 0x72c02c80d701b2 0x242cc859308d2 0x1661fc8401068e) (w 0xc04328818707ed 0x3cc492819f1276 0x1b142f386050cae 0x16640ee854f0d8e)) (q (w 0xaec485890d00e2 0x10041fc8059005e 0x1eca02cc3470012 0x7a437440438086) (w 0x14c440680f181fe 0x16642c9871b0e9a 0xe5c0a4813f028a 0x29c105405980b2))))) (q (q (q (q (w 0x1d3448a873481ff 0x1cec496854b1252 0x1d341b280428237 0x5d4276893483bb) (w 0x7e6352863f0336 0x7040e180f50205 0x65424584ed0362 0x16a435285e903f2)) (q (w 0x7c01189390b46 0x1b1c2f686050bce 0x6c62a786bd0fb2 0x6c20eec71b03b9) (w 0x18fc1898317058e 0x1b1c2f389390b46 0xd36011801f0a9e 0x13b40e081c30205))) (q (q (w 0xb1c0fc81950916 0xd34221831507de 0x168c33e863f0d4a 0x1f640ee89390b4e) (w 0x1af42f386050bda 0x10c408d854f0d8e 0xaaa081c01f0046 0x1d3436d826303d2)) (q (w 0x1cec496821b1252 0x1ca421587048237 0x1d340ee804308be 0xc5c0d840438e36) (w 0x168c31f82490626 0x1b1c00f85e71272 0x12120cac0230a9e 0x9240ca836b064e)))) (q (q (q (w 0x169c2d186690c7e 0x1a2c23980431272 0x1af436285e70fb2 0x40c08d854f0d8e) (w 0x10e011801f0052 0x40e39d89290e3d 0xd943d889610f45 0x6da08dc2c30a86)) (q (w 0x1c40c3811b12fa 0x35c06c819f013a 0x153c36385e70c0a 0x164c1fc80430206) (w 0xc82021c599023e 0x25f43a64103866e 0x1b1c2f380d300e2 0xfe40e480a70a9e))) (q (q (w 0x10e2cc811f0086 0x27a08dc50710e1 0x1ba04fc73b125a 0x67c038818712fa) (w 0x1b1c2f3860501b2 0xbc08f809f0a9e 0x1034052873a80df 0x10c01783f900de)) (q (w 0x242cf85990b26 0x1b0a004c059068e 0x25dc4b8854f0d3e 0xcdc412400f801e) (w 0x16608b83648087 0x1aec42883250e9e 0x11ac3a6406f8a9e 0x34c038807d0e36))))))) (q (q (q (q (q (q (w 0x1b1c2f3806f014e 0x16642c984710a9e 0x3a004c00907f2 0x4fc0a585990b26) (w 0x164078400f8012 0x153c35d8851064a 0x52c0a28599013e 0x3c0048149027e)) (q (w 0x192c32f40098b26 0x260048746801f 0x2600484c30e8d 0x1660eb81db0c1d) (w 0x13a004c0090e85 0x243a5404f8b92 0x1be15f83008013 0x61c24488930339))) (q (q (w 0x2960c3819c813f 0x1282078c8a10419 0x61c25c89190692 0x35c3f485a4822f) (w 0xbc39f411f814e 0xe9419882d2832b 0x1fa449341b18746 0x209413387068393)) (q (w 0x75e3a688710a16 0x77610e89130e81 0x75e486859d03ad 0x178c3008297033d) (w 0x87429e821283f3 0xaec44c81d70526 0x75e29e852b03ba 0x1d1a0eec5970f9d)))) (q (q (q (w 0x30443441d783ae 0x1cec10e81d70493 0x26042d441d78012 0x1e0a161c941125e) (w 0x75c39f43158b2e 0x148a0ebc73d032a 0x156c1d788050b02 0xc5e10e853d0a56)) (q (w 0x14ac2ad83af11f5 0x92418b821d0a7a 0x240eb873b043a 0x8340c3874883af) (w 0xbd4283858904de 0x1f9c1da887f099a 0xee404e80d70bba 0x1d3a124c53d0786))) (q (q (w 0x132124c2490b2e 0x18bc351404d899a 0x16a40e480d6862f 0x9243a041c9922e) (w 0x75c0ca873d0012 0xd9c1c486308493 0x67c49d805906c6 0x13142f186010caa)) (q (w 0xba41b1893a864b 0x220c48d809f0cb2 0x1944305829702ea 0x3cc4c08921122e) (w 0xaec262832501ae 0x24ea192c27304e2 0x1f6432a84850582 0x1aa410386290c56))))) (q (q (q (q (w 0x131404f817b0392 0x72607880ab0576 0xb0629e804d0e91 0x67c19bc5ab0bf9) (w 0x1d3a0e4c4c50392 0x16740e482c18582 0x6821a3c3250b2e 0x193c2dc805902ea)) (q (w 0xc041b182e90c92 0x178c30086551276 0xaec138820501ae 0x6140c18187098a) (w 0x141417884ae80b3 0x61c2cb82c082eb 0x243a3873f068e 0x75c0ca82490e7a))) (q (q (w 0x1ecc22f8728840b 0x1c414b88c68493 0x9d412483c3074a 0x165c12442c184ee) (w 0x21fc26682f4868f 0xd261e183bb06aa 0x3c404e80a7068e 0xad429e852b0582)) (q (w 0x131443f87968583 0x1e92160c2c10966 0x1eaa1a3c6cb08be 0x179441580d705b2) (w 0x67c48d86030cb2 0xd1c12484c50786 0x80c29e8275052e 0x1e9422f8726852f)))) (q (q (q (w 0x29c1a48248868f 0x165c14b80f1013a 0x926004853d0582 0x9d43e7845f0e5d) (w 0x117c0ee429784ee 0xa5c07880a70e5e 0xeb42ab41dd8492 0x1eb4124c4cd061e)) (q (w 0x148a160c53d0f66 0x1f543e9830f8ac6 0x165c160887f099a 0x14ac0ee81870b3a) (w 0x65439e80090a7a 0x20aa0eec20503ae 0x1aac174895b0b6e 0xb0626282bb0ca2))) (q (q (w 0x19641a4c62f040d 0xd3626283631276 0xff41b3868908e5 0x220c41582c10caa) (w 0xd3432882bb05d2 0x672160c0f10156 0x16cc2f1817b0c02 0x28405582c11242)) (q (w 0x167419281c901e2 0x64c03941c9898a 0xa64125846a80e7 0x194c31d87d900e6) (w 0xc4c1b1893b0cb2 0x1ce26282bb0b3a 0x64e1fe836708e5 0x20ac32a8689107e)))))) (q (q (q (q (q (w 0x1944355807305d2 0x3644c0892100e2 0x1640c281870576 0x20441f40598392) (w 0x11bc1b1890b00e7 0x1a1c0c9c3050326 0x1642f185e10caa 0xaec26281c9030a)) (q (w 0x16742188347036e 0x1e94124879e80b3 0x13140c941b78a7a 0x195434381b70576) (w 0x178c2f08187030a 0x9d405380d701e2 0x166218852b00b2 0x3c40c382490f91))) (q (q (w 0x1f3c22f872f014e 0x14f42958059052e 0x212202cc5970012 0x16439e419384ce) (w 0x6540eb820503ba 0x3462f280d080b3 0x7ea0dbc2890e75 0x1c1a0e4c52b045e)) (q (w 0x24340e481d784c2 0x244c01787410576 0x16439f8747045e 0x75c0fd40598012) (w 0x27416c83bc8393 0x776049870683af 0x722102c1e90565 0x1641cb822f028a)))) (q (q (q (w 0xc8202cc0090a56 0xb5c18641c990f2 0xa5e12588e08493 0x14f429584df0aad) (w 0x260048059079a 0x16627984270ffd 0x155a004c0090e85 0x7dc1d142998a72)) (q (w 0xb7435b42c18aea 0xae4274848485d3 0xc4e19982d28573 0x245c192c18b0415) (w 0xd36307860b0b62 0xd0e1a1833f0939 0xed21b2c6af0a01 0x6fc0bf436788aa))) (q (q (w 0x662a1801882ff 0xdae252835705e9 0xe5e29e83d10ab5 0x11f21d6c3d90299) (w 0x14c09643af86de 0xfde1aa82f887df 0x15c21fec5290749 0x1036296840189de)) (q (w 0x217221cc2bb0601 0xac2221c3e30a4e 0x14f43b1405f80be 0x1d5c25d876088d3) (w 0x11be265848e88d7 0x2322238c2bb1211 0x122e29c84738a4e 0x123e132842b1019))))) (q (q (q (q (w 0x129629d84cb0ab1 0x16ca155c5110555 0xb84051c0a3015a 0xf9a056c65f0632) (w 0xb862ac855f0a52 0x15621f3c5250ab1 0xf342ae44af89be 0xb341cf44e989ba)) (q (w 0xefc1d1450187a6 0x1576428849c8a23 0x146a2c0c41d0aed 0x102c23845a586fe) (w 0x16ae15d839888e3 0x16d6224836f08e9 0xf1c2dbc37f08f9 0x172e3f386ba8b93))) (q (q (w 0x7c40ccc1990c45 0x17460a2890c8b9f 0x11e22eac8a301a5 0x1ec06945d782da) (w 0x176e1eb880e8bb3 0x11d22f0c6bb0a9d 0x11ea2f6c37f078e 0x15042c145ef870a)) (q (w 0x17ce1e288028b07 0x1622301c4491189 0x23ba309c507089e 0xa0c2a746158a5a) (w 0x18663ec80508c2f 0x392318c2650aed 0x39a31ac23502aa 0x9942ba40e7806a)))) (q (q (q (w 0x18ee11a883a8c6f 0x162231ec2cd0749 0x240a230c50708c2 0x8ec41c463f8a5e) (w 0x191e2de86988c8b 0x192629e83c30771 0xa62019c1530065 0xf24410415389be)) (q (w 0x193611c83968c97 0x193e29283d51205 0x19461ee85290ab5 0x162232cc45b0c91) (w 0x8e42af465b8a0e 0x20aa330c3e30cbb 0x155a333c6a10cae 0x21ba334c53b099a))) (q (q (w 0xa044a1466b8996 0x19e60b3847a8cef 0x15e233ec4d70aad 0x17c4316467f84aa) (w 0x149429e85568d03 0x14f41e485568d0b 0x1a261bd847e8d0f 0xb4a026c53b0099)) (q (w 0x35a345c4ef09e6 0xf94322468f8056 0x18f6299863c8c8b 0x1a861e0852f1045) (w 0x1a96297808f116d 0x153a354c25d03e1 0x8d407046ab898e 0x1ac60b4806481c3))))))))) (q (q (q (q (q (q (q (q (w 0x47608e86810411 0x11ea340c44b0b91 0x158c20046b788a6 0x1afe261854e8803) (w 0x153a361c44510a9 0x14bc24746cb909e 0x111c2b383f2891f 0x1b9e270855e8db7)) (q (w 0x134c177853d0959 0x11602280668e1f 0x1c6e295822f0ab1 0xc321b8c3710a31) (w 0xbd41da4725859a 0x1eae2a582188e67 0x207a200c52d0801 0x14bc1cf47e987ca))) (q (q (w 0x1ffa407c41d100b 0x14dc0ff4811883a 0x15144b2481d8122 0x208626683e6903f) (w 0x46a411c03501d1 0xa3410c411b889e 0x99c10048398a8a 0xc341ab82f884cf)) (q (w 0x129e2a084a685f3 0x12a4255854705e5 0x129e28184a69077 0x63240bc3d5102d) (w 0x63624e84a1039e 0x822361c4110d85 0x213e3f38843815e 0xd9a2ecc1350bb1)))) (q (q (q (w 0xf6c07543678a86 0x24f40c040eb806a 0x182c2d885f7016e 0x72c06941818c1e) (w 0x17de266871a8397 0x1c6e01782df0fbd 0x21723efc4e10ab1 0xaec244485587c6)) (q (w 0x21ce060821690df 0x72a01ec03d01b1 0xbbc47b4883813a 0x227e01480d89127) (w 0x2452412c4f31049 0x1782450c5430896 0x172c10548a38fce 0xab2454c54f0b97))) (q (q (w 0xf0431e48b782aa 0x140c2a086c08c7b 0x14ac1198396918b 0x232619982d0918f) (w 0x20ea470c2330ca1 0x362477c4ab06a2 0xd5c17948f58282 0x59c23f48fb8952)) (q (w 0x24261bf83d3083e 0xa621b8c50706e1 0x54a486c52907b2 0x89c2ac490f87b2) (w 0xf7c2ab49138a7e 0x20b61f0882c9237 0x11fa45bc235116d 0xf4c23f435386a6))))) (q (q (q (q (w 0x138443f491d86fe 0x248e11c8762923f 0x11f2492c38511c5 0xefc4814929870a) (w 0x99442449038a5e 0xe8429989489093 0x1d02495c3a30226 0x14e43b1492f8122)) (q (w 0x24de25a84a0926b 0x140249cc53b0951 0x14f432545018a66 0x250629c85868c97) (w 0x18e24a2c2331039 0x12d42e14639882a 0x16d61e385b48b87 0x7ea49dc4c51275))) (q (q (w 0x149c44849498a3a 0x27e25c809e9297 0x252a48cc4b91231 0x23b4235494b89ae) (w 0x12d430c887688d7 0x1ad635a854e8c33 0x914034801710e9 0x66c0f981ef038e)) (q (w 0x18142de82070416 0x7ba0e3c1870c5e 0x16f40e3819b0372 0x66a0dcc1870c0a) (w 0x12e402081d1066e 0x16c2020c919030e 0x82c006801700d2 0x1f643f381f30912)))) (q (q (q (w 0x5e42ff85fd108e 0x7ca006c1870972 0x1a62de81b9000a 0xca42d8838b058d) (w 0x1224243800705fa 0x67400980690d32 0x12843078643001a 0x5e402081870972)) (q (w 0x190441f82c6801b 0x1fda020c3290cbe 0x1041c885a30712 0x122424382fd0652) (w 0x4c08b80690d32 0x61c25c84a1033a 0x1060be81f28027 0x6260c4801f0339))) (q (q (w 0x15da0dcc1870415 0x138448941c78666 0x7cc3238488858f 0x11ec1bf83e885fb) (w 0x914103433788f2 0xfa616f849c8723 0x148a320c0af01a9 0x1fde2b186438a8a)) (q (w 0x23b61bf83d308e9 0x244e45283170415 0x1afa4a6c5430779 0x1d3a2e5c0af0b96) (w 0x7940d249518b1a 0x255616983a692a7 0x10ee21d84370f7d 0x10ec39584350e69)))))) (q (q (q (q (q (w 0x1cd62c987d68877 0x1cd24abc22d1039 0x16343e347358b32 0x256e2c687c492b3) (w 0x122424281bf09d9 0xd4e1a98478837f 0x13b61bd842308f5 0x23524afc3bf101d)) (q (w 0x87c47448d58516 0x1b1c2de866292c3 0x2d410649638a9e 0x4f406b49658502) (w 0xd8428d49678152 0x25ae29d877e92d3 0x25be2d885fb031d 0x25c63be84b50efd))) (q (q (w 0x1a124bac4d90d9d 0x5e43ad497789ba 0xc40d249798f6e 0x25ee29c88708063) (w 0x1f524bec3c90ec5 0x71a4c0c5390a76 0xf2c23f41c78662 0xf6c1d0498382da)) (q (w 0x17de29d85f6930b 0x261e36385bd03e5 0x12a24c4c8a30ff5 0x5e40d0498b8992) (w 0x14dc04881fc931b 0x7f60c389128123 0x226a4c7c187040d 0x1c40e5489b830e)))) (q (q (q (w 0x264e09d80d69323 0x3524cac08301a9 0x13a24cbc6c70bce 0x1cca274c53d0a4e) (w 0x61c2e547338a7a 0x26660c3819e8b97 0x7bc13d81c10019 0x21443f38847131e)) (q (w 0x17fc3ec84870bfa 0x17620e0c4b902f2 0x7040cd499b8bca 0x267e0b7847e933b) (w 0x210a4d0c0af0755 0xe624d1c6c70c5e 0x23413541ed83da 0x2672046c1fb03fe))) (q (q (w 0x267625c818702f2 0x21da4d2c5330921 0xbc0d049a78576 0x23fe42888fe9353) (w 0x6360c685b10bf5 0x17ee24286cd05fd 0xc0a366c08f01c9 0x10d44d046178c2e)) (q (w 0x26ae05080d29343 0x5fe244817f0909 0x11da488c0831221 0xdb24d6c44d077e) (w 0xb14244436d8c0e 0x20c35a417b82f6 0x23061e388c08c0f 0x11da4d7c02f0609))))) (q (q (q (q (w 0x6142d444778702 0x109431845a98c16 0x26c61c285168c17 0x7460e681d1093d) (w 0x1a60bc80690339 0x1b3224fc3cf1045 0x14b424846cd82be 0x207e229881e9047)) (q (w 0x1e4a4d9c4530bdd 0x165439e49b58b1a 0x26e62778906936f 0x26ee0bc825303e9) (w 0x6d612f81b50c65 0x1ce212fc5450431 0x57419b46338106 0x26f61bf830c866f))) (q (q (w 0x111c19049bf899e 0x270e2cd873c9383 0x462019c3e10065 0x16544da4119800a) (w 0x5e40b987f0936b 0x27162c6874c8fe3 0x271e15a89b90e8d 0x1dca4e4c4010e9d)) (q (w 0x1cf24e5c70d04ca 0xfec32f49cd8512 0x273412f465f880e 0x27361f085b684bf) (w 0xa2411085450425 0x5cc12c81f4939f 0x1504281898a93a3 0x161a4e9c7491317)))) (q (q (q (w 0x128a4eac5450512 0x132424a44a3830e 0x1d3c4e9874693af 0x86c11686f493a7) (w 0x276e2c689d293b3 0x1bba4e7c9cf0e75 0x17ba4eec5c7045a 0x16643eb49df82b6)) (q (w 0x24a60b7892893c3 0x1bba253c4d1094d 0x1acc3a346338c66 0x278e2cd874c8d67) (w 0x1c2c37580870de5 0x279e27c858893cb 0x85a4f4c4e30b49 0x2a42ec49eb818a))) (q (q (w 0x2a409a81ca93db 0x11de1f0847693df 0x84604e88410421 0x2454360835b08c5) (w 0x210410886f688c7 0x216c39d4211813a 0x216e2c987448d83 0x1de03b80810b65)) (q (w 0x1d2a040c37308f5 0x12b2446c739111a 0x135444e48fb91f6 0x27c61c2847e913b) (w 0x12aa228c4510101 0x136c24849f38a0a 0xf8c37349f589de 0x1f7e29c87de93ef))))))) (q (q (q (q (q (q (w 0x232624a88c90921 0x17ba4a0c28b1281 0x184439e49f982ca 0x13c416584928c23) (w 0x171e11585c693f7 0x12524fec02101a9 0x16443e349ff8a3a 0xa160e682849403)) (q (w 0x1cf2435c03510d5 0x28163a78a038b22 0x16da4fbc23b13ed 0x16443a745b787be) (w 0x282626a855e940f 0x1fb207bc0f70221 0x1fa2088c13d04ea 0x149c14c47e98476))) (q (q (w 0x163c02687948fdb 0x282e02687d68f2b 0x28363bf804d0f05 0x1d3a4b4c4e712d1) (w 0x7940d34a0f809a 0x8dc509c4e11423 0x285e27081a6942b 0x21f24fac52d13e9)) (q (w 0x6f40da487d84de 0x20de1138836836b 0x4a1f2c3e50299 0x5dc3f84a1990a2) (w 0x286e1f186ee8fe3 0x88c2ac84cd0dfd 0x23e250ec53f0a4a 0x135c3a348f986d2)))) (q (q (q (w 0x1a443028a18943f 0x1a460bc84870d32 0x1ce250cc525095d 0x52444f4a2184c6) (w 0x2896269891a9447 0x12be2928223095d 0x23420cbc22f032d 0x84a513c5250446)) (q (w 0x65c39c4a29850e 0x137448d4a2b8a4a 0x28b61f189229237 0x352517c7f103e5) (w 0x224437e4a318c3a 0x5743904a338a4a 0x28de2968890946b 0x13bc51cc4c90921))) (q (q (w 0x1d1a51ec52d1477 0x12cc39b84c3146e 0x290611a8a10947f 0x8d439f80350355) (w 0x1bbc11a81a68357 0x6ae0d586ee9487 0x180434f817b0025 0x5e4314862b0fb2)) (q (w 0x6ae0d58736948b 0x7ea523c52d0f95 0x18740fa4a498456 0x25864b0873a9497) (w 0x293626084bb13a5 0x146a176c2ed13e5 0x141419049f389e6 0x24e627985651272))))) (q (q (q (q (w 0x12e4527ca45131d 0x206c4c74a5184ee 0x121e25c848694a7 0x8a42ad4a558d2a) (w 0x14ec5124a578a7e 0x29660b981ee944b 0x1d02412c5251049 0x11544a64a5b811e)) (q (w 0x25f629e897c929b 0x27ea05dc0bb0e75 0x133c17649fb89b2 0x19ae293866a85db) (w 0x26ca43bc4b910ed 0x5ac23b49b382b6 0x246e293891a88ef 0x1cca4ccc4bd1331))) (q (q (w 0x13144d347338786 0x24e62668938934f 0x442108c57b0421 0x1ec4f74111814e) (w 0x1a4625c869093df 0x12a009c1790025 0xeb4169404b826e 0xe7c199855f091a)) (q (w 0x148420e857107aa 0xfa209bc525119e 0x12e45224a5d896e 0x208629d8820948b) (w 0x27aa52fc02f0c81 0x80c44686c101b6 0x7ac49a8213051a 0x1d1a06dc53f043a)))) (q (q (q (w 0x165c3a2428d8916 0x51c01580d88d83 0x295652a8620911b 0x298642886010025) (w 0x34a531c3170941 0x16fc2ee4a658286 0x1bbc03e870694cf 0x29ae341875694d3)) (q (w 0x1a0c53584c10ebd 0xc1c19682d08d07 0x29ae2cf8744860f 0x29b63a384b50e91) (w 0x1e7a479c50311e5 0x1f22537c4c1096a 0x29be537879d0976 0x12b2479c8f30e9d))) (q (q (w 0x1d2c3a082ed115e 0x211c33142ed899e 0x29c62158630915f 0x29ce383842b0e81) (w 0x14bc27a82cf092d 0xe8e04a83a294eb 0x227249cc9390ae9 0x964307489d846e)) (q (w 0xcb4169460f849e 0x29e651489ea94ef 0x16fc13f838f12dd 0x28ba13fc0af109e) (w 0x82c0c2827b071e 0x14ec269886c945f 0x26a60bc89a889a7 0x253dc2cf0641)))))) (q (q (q (q (q (w 0x5cc0c04001830a 0x6c4d0417382f2 0x2bc33985bf04fe 0x99449c8a708037) (w 0x35a0c0c5250856 0x2bc456427f8bba 0x2de05b893c915b 0x18e449cc37b0641)) (q (w 0x20b449ec47f06a6 0x16c2416c3d7083a 0x203a03cc079010a 0x1e430745b185a6) (w 0x183e429800c80f3 0x268627387d9090d 0x29f62978415073d 0x16fa53fc9e70ab9))) (q (q (w 0x299c0694a81830e 0xa12541c0af030e 0x7c4421820b04b2 0x177c2ee88470fce) (w 0xa1603d80af01a6 0x1a7c33180850025 0x18a431588470c02 0x2a1e30e81f0950b)) (q (w 0x29b2454c1871151 0x27bc544ca3f13ea 0x123c377871f0e0e 0xa160a282849517) (w 0x1c1a546c4bd1151 0x454247857b050a 0x1f6a545ca8b0dde 0x153c39f86bb05be)))) (q (q (q (w 0x27d40d38a6d09c6 0x1f6e3a4823503ca 0x1f6c39b8a3f1151 0x1d2438f8437016a) (w 0x142c30c81aa951f 0x162417d82b50e8e 0x18e453e84010ffe 0xc843a4841508b2)) (q (w 0x324547828b08c2 0x2a2e39e80591516 0x2a3e29787f70e75 0xd541794a8b9516) (w 0x160c47984b1099e 0x2a2c2a083558a06 0x15ec2b1874b0b3e 0x8d443544b18752))) (q (q (w 0x2a2e03d85ce90d7 0x1762548c0af028a 0x2144e84a87950e 0x13fc35785a70b72) (w 0xd2c00a857f03a6 0x19d436b81210756 0x3b407788470be2 0x474314862d0c5e)) (q (w 0x5614080b50ff6 0x2a02042c0a91515 0xd143a540ed816a 0x266c31640ef8962) (w 0x2a0a08ec0b51086 0x2120e9c07b028a 0x92c38f86ef0272 0x10dc05a87da810b))))) (q (q (q (q (w 0x216042871f139e 0x79427183710641 0x105423383a907d6 0x14bc042880d084e) (w 0x1c7c4c489ce8697 0x18ec30a826f14de 0x158c042834b07b6 0xd2e2478706810b)) (q (w 0x21624780850e0d 0x1c7c3778a3f13dd 0x1d5a1a5c0850696 0x2d41d580ed05be) (w 0x273c21b83718ce6 0x153c35d87490e3e 0x2141a583db08d6 0x158c2bd8354810b))) (q (q (w 0xea4042834b8a82 0x1d1c125868c810b 0x105435e8401101a 0x1cdc51f83210a9e) (w 0xa2c23080590a5e 0x142c1428a4286ab 0x1ffc3fb85890e76 0x1c1c190841508b2)) (q (w 0x164230835503ca 0x123c2bd82950a5e 0x1d2c042828b022a 0x22d42a7408581de) (w 0x2141a240ef816a 0x2d434987fa810b 0x4e400a42858502 0x2143a54015886a)))) (q (q (q (w 0x23fc30d408587f2 0xd5625b81870cf6 0x1ce2042c0850e95 0x8043b443eb8402) (w 0x1afc07686ba87f3 0x1c7c3a385c70e6e 0x158c51086150e72 0x3b61d4834b0e92)) (q (w 0x4e44ec88ad0395 0x1c344b8894900e2 0x15143b483f90e46 0x158c30a83a90696) (w 0x4e40db84628273 0x2884406841501da 0x123c233852f0752 0x3b62c9874f010a))) (q (q (w 0x4e62a786ad0d8d 0x1cf20dbc2bf0b4d 0xc82076c59f01da 0x1184510880d082a) (w 0x1d3c145852f00b2 0x1cf40768593010a 0x13ec02740858b3e 0x15fc2d3812109fa)) (q (w 0x7c01485f10dae 0x18b4317838f0046 0xa040c3889b023e 0x2143a540238152) (w 0x2161ee8922809f 0x3b62b1852f0a45 0x186c33d411f8a72 0xafe18983a68243)))))))) (q (q (q (q (q (q (q (w 0x1bc208fc11f009d 0x1bb21fcc7091522 0x1bfa21ac7051522 0x177a21bc7191522) (w 0x213c13f4459915e 0x1c5c2df812084ff 0xfe45488187015e 0x15c4189839e8243)) (q (w 0xb7c14244618a5e 0x1d9c3908757050b 0x186c1b8872688c7 0x1d821aac67b06aa) (w 0x26043988719002a 0x1cbc142879c86e3 0xaac2b942858f9e 0x118c1aa82848557))) (q (q (w 0xd561d4843b06e2 0x8e4155824b0e76 0x268431442ab8a42 0x92c4c781790ae6) (w 0xdc41aa8463050a 0xd561d4843b0a42 0xf742978a570e75 0xaac13783550963)) (q (w 0x157c2978a570cd2 0x8e41d680850d4a 0x26743a4408587ba 0x7543a787370e8e) (w 0x1d24542898e8557 0x9bc38387370e8e 0x55439d82ab0562 0x295c4a586a5010a)))) (q (q (q (w 0x14bc1ee82390cd2 0xaae5428964810b 0x61c38186eb0dfa 0x10dc1fc84350242) (w 0x472090c24b04ca 0x1c24380811d8502 0x198a1aac7670e42 0x1a6430285bd0232)) (q (w 0x12e40bc8691090e 0x74c38b4119830e 0x15441aa81191466 0x14ec1b882950a9a) (w 0x118c08c828486ab 0x139c1b88355075a 0x4842ba85730856 0x14841d4843b0a5e))) (q (q (w 0x2a2c4e541218a76 0x1a5c2ec42858496 0x10ac273870d090e 0x5e414285750ae6) (w 0x1dfc3a980a9027e 0x48439186f50efa 0x14bc290853f0a76 0x5438b4121852a)) (q (w 0x1c2408e86f0850b 0x1baa08ec7670e42 0x61c38186ed0556 0x8e09f80228557) (w 0x10ec0e9871d0e0a 0xaac37e41d38752 0x5438c41d383a6 0x1baa155c7d50e62))))) (q (q (q (q (w 0x5638186ed002a 0xd5603d84590bb1 0x1c44140802f04fd 0x2bc09f83550e3a) (w 0x51422c80d684ff 0x1c9c382802f00f6 0x1cba13fc0af04fe 0x5413f87cf050a)) (q (w 0x4740e982ab09a6 0x1cbc01186fc802b 0xea421d81190f9e 0x18c427387370e92) (w 0x14bc00a842b0302 0x1d8421f8756802b 0x17744108a190ce6 0x1bc405485d90446))) (q (q (w 0x1d9c39087090ea6 0x47605483548047 0x1c3438882230759 0x3620e9c71b023a) (w 0xa16017827f88b2 0x1ec0a28a190e4e 0x74c39187050446 0x88c50c879c83a7)) (q (w 0x74c397877d0e36 0x48400a80230dde 0xaae50e86f483a7 0xd56391811d0e19) (w 0x2084398811d0e31 0x1f2208ec3550446 0xaac08e877d144e 0x54090802303a6)))) (q (q (q (w 0x47626f886c8047 0x74e391871b0ee9 0x1dfa155c22313d5 0x1bbc08e82ab03a6) (w 0x5401181810e6e 0x252c29783a90242 0xd3400d4015810a 0x16fc4278041039a)) (q (w 0x177c2ee88470fce 0x93c057838f01a6 0xfe403d814504b2 0x1d9c384875f0de2) (w 0x5140cc86628037 0x106383802380f6 0x211c3f38a2f109d 0x51406985df0bba))) (q (q (w 0x1043e7871700f6 0x6e00d86ef015e 0x1cdc3a381190e91 0x10ac0c0863109ce) (w 0x14fc39d401b8036 0x4861118a788083 0x51403d82850ee9 0x6041118a288303)) (q (w 0x19ea0c0c52f023a 0x60438341998b7a 0x1bbc3a387370082 0x14fc4b540418036) (w 0x1cec29081208303 0x10421582650aea 0x5429783a90036 0x13c39c894b010a)))))) (q (q (q (q (q (w 0xa5c33d4015823e 0xc543b9401b8232 0x229434d88b08083 0x4862cb873c810b) (w 0x5408fc11f0e9e 0x74e52580d8802b 0x18da127c25300f6 0x284212cc52f0856)) (q (w 0x154c2304285846e 0x225418142978a42 0x47e50a811e8557 0x82a00ac04f002a) (w 0x61c25f831594c6 0x2384377435585be 0xdc64a287030a72 0xd5605783550e6d))) (q (q (w 0x14e408e873f06e2 0x1343a443718a5e 0x1cea1b8c37107f3 0xdc42a683a901b6) (w 0x35c0fc80f081b7 0x5406d874e83f3 0x14bc0cb40db809e 0x13c06d85970e7a)) (q (w 0x56027811f002a 0x203c151891d0625 0x14bc29085710aea 0x5b4416404f883a) (w 0xe9c15a866481b7 0x1a34125858109ce 0x107429788af00e2 0x1af43a3811f8fb2)))) (q (q (q (w 0x247449e41978a9e 0x1d121b8c41d0546 0x28fc0cb4435802a 0x10d439c87370e96) (w 0x2041ad8516832f 0x27bc38f443786e6 0x57421dc7070dde 0x114421d4437886e)) (q (w 0x1d2c39c8437054a 0x1244259849714f6 0x36c2c085710aca 0x13bc5388745083a) (w 0xa9600a852f032e 0x160a21bc8a3040d 0x5ac416443b888e 0xb438186e902d7))) (q (q (w 0x26e415a8301005e 0xb7c2a786c50cae 0x10043b387d50f4a 0x14042978a3b08d6) (w 0x5ac36f443f883a 0xc04017802d0dee 0x1b1432b89b9056a 0x1e3c3c282df0a9e)) (q (w 0x11ac21f85950eaa 0x1074280852f1476 0xa9421a81970e96 0x65e0c388a482d7) (w 0x4e605a82810271 0x247431f81331321 0x1cfa152c41d07a6 0x179c05782a514be))))) (q (q (q (q (w 0x1c439d854f0d8e 0x1cdc26189dd12fe 0x10d40b587470172 0x10742ed42a58e96) (w 0x10fe21a816b0dde 0x72a228c52f03fd 0x1cf451f87070286 0x9040ec845100e2)) (q (w 0x114610180af0192 0x11862b1852f0c85 0x26dc3a78451151d 0x1d2c152816b087e) (w 0x26dc20e89c8854b 0x5ac152883104c6 0x5ae3a58435083a 0x1a3a152c0af0b9d))) (q (q (w 0x1ec35a443f8282 0x1ce4383824b14da 0x171c247880d0696 0x36c377841d0a5e) (w 0x1ad403d87068697 0x574157824b04ca 0x4e4421871f04de 0x11462a786c70c5e)) (q (w 0x9642b88095057d 0x29e40d3852109c6 0x79420e852f043e 0x24241d142bf81b6) (w 0x1144260873f07a6 0x14bc39c82bf0e76 0x1d3c3a381e5083a 0xea406d86ef0696)))) (q (q (q (w 0xafc1318a48857f 0x1d2c21a816b0a5e 0x42c4768954857f 0xc8413484470db6) (w 0x14bc3a78059101a 0xad42424059883a 0x2bc0e58071074e 0x50c2a786bd0fb2)) (q (w 0x15042ed8a6d0dde 0x118429184e70e76 0x1d3c38385631022 0x1640ec873d0e8e) (w 0x1664db841d0a5e 0xd7a1a5c6c90e9d 0x1fd4040812705ee 0x141c22785890a82))) (q (q (w 0xea43a785630236 0xd2a040c373083a 0x26dc20e808107a6 0x10d415f874b00b2) (w 0xc5202cc16b13ea 0x5b423f4081815e 0xb7c040412787ae 0x9bc4f34081830e)) (q (w 0x5ae35d89a30aba 0xafe1e9837708e9 0x295a18ac8bf1085 0x5e4127434b87ba) (w 0xf7432e424f8286 0x14fc111855a86bf 0xb0629782c08747 0x65a228ca2d0ddd))))))) (q (q (q (q (q (q (w 0x1dac3c2811f0d3a 0x153409b870108a2 0x1bfc06d878e88a3 0x28b41d186f488c3) (w 0x1bdc1a5877288c7 0xd2e1ea852f08c6 0x1144231c22f0e79 0xf54297866908c2)) (q (w 0x107414b834b026e 0x13cc2d8434b826e 0xdc4230c58108a3 0x6240db882a86e3) (w 0x194c36c82df071e 0x47c2d0878f0bfe 0x54297856b0cd2 0x16421a83d50a9a))) (q (q (w 0x1d543b5878502f2 0xd2c1ea813706e2 0x118200ac059086a 0x118c00a418983ee) (w 0x5602c8435026e 0x8f441680dd0ff1 0xa5409b841d0406 0x1a5443b41b787aa)) (q (w 0xd2e1cf8621056a 0x10d40db84b10ddd 0x7d20dbc01500b2 0x11442c0824b0696) (w 0x1cdc0bc864f00e2 0xd2e29783d5083a 0x77c0a889f10dc9 0x1c644b381a10e62)))) (q (q (q (w 0x47c12785df0bfe 0x1e7c3b0802f02f2 0xf54334841d0696 0x540db87390a5e) (w 0x18fa00ac059086a 0xf5409b80150312 0x13843a38059086a 0x107429782970aae)) (q (w 0x16421a813707aa 0x10342908816802b 0x29f208fc41d09ae 0x6262978565120a) (w 0x16421a811f0029 0x14842068296802b 0x107400a84b3102e 0x5602c8435026e))) (q (q (w 0x247402780dd0479 0x148429f864f0582 0x47409b83d5083a 0x16421a852f002a) (w 0x24740878094809f 0x205c29085750c9e 0x13c3f484e50b9a 0x10d41ea841d0a5e)) (q (w 0x54280801500b2 0xeaa00ac435083a 0x543a0404f8862 0x6643514015870e) (w 0x3761c3874080b3 0x13a040c4bf0101 0x2bc35d816b0ce6 0x18140c38068809f))))) (q (q (q (q (w 0x47e29f84ae80d3 0x1fca00dca530035 0x7544a3416b828a 0x6de0fd87388333) (w 0x2612048c22d0121 0x21ac39f41df859a 0xc601886dc852f 0xd92073c3db01cd)) (q (w 0x29744528609039e 0xb0616f888e839f 0x1ba1a5ca350ea9 0xe3c0c6406f804a) (w 0x10c4077418d85be 0x3be27c849b0b12 0xd963a384c10e7d 0x1e633180790cf5))) (q (q (w 0x161a0c6c8510319 0xf24225855f041e 0xaec17e420f8a96 0xa621edc179098a) (w 0x14a408e44358792 0x118e26f881488a3 0xe5a235c3bf0769 0xf42a743978a4a)) (q (w 0x8561118214807b 0x157a243c08301a5 0x60c2d4448f8446 0x16f40b981ee8937) (w 0xcac01f41738c5e 0xcae05f8218807f 0xee41dd845d05e9 0x14141d882f2895f)))) (q (q (q (w 0xec625484ad042e 0x102c0f8861f0add 0x18e2258c25d010e 0x104440444e586fe) (w 0x13fe27287ae89fb 0xaec25b84e70bf5 0xb643e585710fa2 0xedc206851d0a8e)) (q (w 0x13f409187a10772 0x13fc1c387bb0d86 0x11e423a83610aca 0x1a5c44644ff8822) (w 0x1f415d84b7090a 0x1b8c37d87b90f6e 0x1a143c487150f32 0x139c334840d0a1e))) (q (q (w 0x159420885250ae2 0x1a1431c87a68a03 0x15c41bf85010a1e 0x14062b284110a4a) (w 0x14fc15580af0eed 0x1eb42ab84b705be 0x1be4370802b1016 0x18e43cb86690a1e)) (q (w 0xdfc29283610ad6 0x14942b88501070e 0x11d4099856509fe 0x56c0ab815d02a2) (w 0x185a27fc41108f2 0x1b0c09183b705b2 0x1b843d3802b0d72 0x18e43cb840d0df2)))))) (q (q (q (q (q (w 0x13fc00a83610aca 0x11d423c815702b6 0x104423a837f0822 0xac260803c8a17) (w 0x1bec3cc87b700fa 0x151c17a45518e2a 0x154e18f83b9076e 0x10342a985510dc5)) (q (w 0x13fc00a812309fa 0x142c099815102ae 0x1594208847902b6 0x48c36187428247) (w 0x29c0e54123802a 0x13fe07c86c282b7 0x11e40b0850b8246 0x94c35a45518822))) (q (q (w 0x1ac3db4553810e 0x14c42b884e7081a 0x156e2ca87be80d7 0xaec2a9806b0edd) (w 0x1e6438a87b70982 0x58420685510f12 0x104423c85650bae 0xbd2035c4fd070e)) (q (w 0x143c28683b511de 0x4242ba85770a3a 0x11d423c831f0d86 0x1d0a2a8c4110aca) (w 0x5c42a88553870e 0x1ac27e812308f2 0x16862088475070a 0x142a2d4c06b0ddd)))) (q (q (q (w 0x142e208847902ce 0xac26082bb112d 0x142c37187b70f32 0x20f40b389e50b52) (w 0x159420683850b42 0x11d41b084790266 0x13f403583870822 0xe14285817080d7)) (q (w 0x48c208847508f2 0x4241f941718aa2 0xa8c2af410988f2 0x15d41c2850f0a02) (w 0x159420885250ae2 0x1eec29285750212 0x11d423c856502e2 0xdfc03583870822))) (q (q (w 0x1dba084c41108ea 0x143c08c855f0466 0x1de43ad87b909ce 0x295c4fb86690ae2) (w 0x10343dd87b70a4a 0x1ac084816109fe 0x11d423c8565070e 0x3e2035c1230822)) (q (w 0x11e4361817102c2 0x1e9a084c1230822 0x11d42728123802a 0xdfc084806b0822) (w 0x1d0a035c41108ea 0x1ac3a08015077e 0x58600a87428213 0xe1c03583cb0e85))))) (q (q (q (q (w 0x207c2ad41718212 0x1e221f9c109070e 0x153420883f3066e 0x5c408483870726) (w 0x1db42428770866f 0x1cf4129860687e7 0x14c414383650e72 0x1c1c0e487ab0a5a)) (q (w 0x10642a580c10dde 0xc7418f8337078e 0x4260b8810900d6 0x3e20b8c0290079) (w 0x726361815d02ce 0x99408989f9008d 0x1d2c04c810901f2 0x1594208883d063a))) (q (q (w 0xefc1e583c90d86 0x2660e4844500d6 0x3e63dd83870bd5 0x582084c44713a9) (w 0x3743a140998132 0xefc04a863e8393 0x71c1a98320866f 0xcdc20e826502ce)) (q (w 0x1d0c3a083bf12be 0x22c40e281a086a7 0x241a0d0c179005e 0x20d20e2c2cb09ea) (w 0x4cc01e440d8446 0x26405c83528823 0xaec2424419802a 0x744cb854e89cb)))) (q (q (q (w 0x7940d381a50966 0x21a43a58083013a 0xa542b586110e72 0x87c4be84190406) (w 0x10641c387430dde 0x13f62a9841889eb 0x13f43a585250819 0x1c2c3658398881b)) (q (w 0x14064c3854e89ff 0x1c2c27f89630ed9 0x1cdc37787470172 0x1a0c20c83f5084a) (w 0x1bca27fc4f5081a 0x142e37886fd12c6 0x279435e88af0e71 0x1a0c2a784190172))) (q (q (w 0x15463a384f5081a 0x1f642bb84e70909 0x153c30386bd0496 0x1d5c3af82bb0ab7) (w 0x15442d0c6830ea2 0x1a0c20c89e50a16 0x13d427f80b9081a 0x1f6445783f28aa3)) (q (w 0x142c2d0874700a2 0x2e420686830832 0x182c27384f509fe 0x106405c86330aa2) (w 0x1244259860680a3 0x13bc29685770496 0x1064028840d0dde 0x1c9a028c0b90e72)))))))))) (q (q (w 0x3540178711026a 0x153c0e586c70bce 0xf21f9c09d0182 0x10944f28737032a) (w 0x103427a80b900a2 0xa1c38f41958832 0x13fc09a870689ff 0x1cdc1f98219032a)) (w 0x279420684fd0a96 0x13d405c8051084a 0x13d451f86ef0832 0x51881a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1703858595828610171101811505774596),(4,8412530502476195242009),(6,886396201694690895436865437737),(7,179776191578188),(9,886454532439467932373360123908),(10,2072663),(11,1612345848115683335),(12,140203236450505),(13,5132068673491790788065318878486569),(17,30528955852333008499712022),(24,828759099802066960),(25,68009493660596985775947921),(30,4464580457792821952520),(31,9887945740058032709636),(32,1144019870682980406),(33,9408979022452847386812),(34,62871706577752443885592712),(37,5801001902343641559859117187842065),(38,17114800359),(39,933483862479563845810486960153),(40,9335065921177307766936),(44,1616847795590176809),(46,4464580457792821968904),(47,58337681387904169407537289),(52,1072164276719381520996012302377),(53,1139534415682822360),(55,99135754586070623149301765),(57,3136297815084678422534),(59,1842018978516606982),(60,93091014591345407551578118),(64,3800421132487614603289),(66,255046176679795866753950859272),(70,9298257997024158195865),(72,959372836119945369),(76,1139534415481282743),(79,31133566403654604560826376),(81,1842020078028251140),(82,89464348038150891455676424),(86,6936816844380297962602180143947780),(91,1396163716931985415),(92,139101174423733),(93,87421443301430),(104,15827450544176243048456),(109,1139534415078629529),(110,1736791),(112,58336906516562834594365576),(115,64382716314351885230456980),(117,64382716314351885700243604),(118,140204713099477),(119,42372996323083928302132418435019497503),(120,18740379517029239962648584),(121,10330424401798990340103),(123,66499000473372251483439244),(124,1139547061610004600),(127,1396146123605008409),(129,130306960736462),(132,9408965501208470495415),(136,3136239256746529644569),(139,13208332683068297371689),(140,3984960646211910934569),(141,1148557009711014095),(142,1121531563521777865),(143,1139547608412856503),(144,12885942369),(145,139102583947348),(147,8302025742199268319385),(149,57429843203460139597349006),(155,1139547610023633080),(156,4686017987457581506591),(166,136903694819512),(169,1148554810553467081),(173,36573843213825437893599252),(176,2072790),(181,84628386433217747979804692),(184,36573843150775042707718161),(185,71946229990064425484256049839284043780),(186,1108013067185873103),(189,13134550210373489074181),(191,881501563393400291938766487556),(192,136905774383158),(196,76473155304808919596728533),(198,8376892688969361161525382806028292),(201,139101979713693),(203,108202661339699891323461673),(204,869298092913451057),(208,732891939054826197901163962393),(213,1044941221254201368),(215,28723585128),(216,9003038047446853288084),(218,37479061866046405432614940),(219,134153036562484),(220,1396172513025007638),(223,110025384225215271276216388),(224,89767428043307229095829545),(226,139103590523081),(227,139101979844796),(228,1753300),(229,4464580457792821968916),(231,7261414630130764430353781572075593),(232,1612345848116011055),(233,18135842811238431282331656),(235,1108007568552812567),(236,139102516584605),(238,117110136283164),(239,8449599694788474642580),(240,140203236507838),(246,102762089250996398223433765),(252,2109531547609123647395826059362312),(254,31133566489232894025080854),(258,869298094524858513),(263,631424987086793362052367179927),(264,631405037375569779219562496023),(266,9187586540330844151958),(292,574473094970082798742581878982),(295,30527775260712291088408584),(300,1139548158973976733),(303,140200014692416),(307,1139544858291314836),(319,30527332484806378459922440),(321,3088713),(322,136904768495785),(326,140204444156004),(331,106114214731848),(332,1148554810553598168),(338,26296350433634148407255060),(341,257515709381291294091886379016),(348,13134644787616005333065),(351,8302034753247149400265),(352,812120101642940573180854870041),(353,119996218156261733401092121),(355,136905573720233),(368,616568497062323850772938686616),(372,13208337187768510308425),(374,1108012515416014932),(380,591805464962424588981524570308),(382,3837377668280903565332),(387,116562259927237),(391,140204713099508),(393,130307430351045),(394,26296424243129542303227924),(395,2941239),(396,224306412503116),(402,1396172513024851975),(405,1108003718585311385),(411,76472860093849494552281240),(417,1612345848116158543),(418,17046642785),(419,8228216240753963761694),(420,238048428613670),(421,8301791526421677801502),(422,6287802010311564353210281994895364),(423,16912425057),(425,626465669999405451821728841812),(426,6198569927361683709977),(431,1121523864859844761),(434,125357748330601),(435,1148538315999994054),(437,131407277523143),(438,3542180230654153293840),(440,626466576952128180762137075897),(456,1396149423549374502),(459,1139547609352306841),(465,1121530462130938039),(470,136903493492920),(471,8302034751047723458720),(472,74357498236000719833858231),(493,3726625148993387438100),(498,136902688047257),(499,1139547611433074872),(500,13208364209916567281737),(501,134153036267572),(503,67102983767833649421140112),(507,126458804224199),(508,17114800230),(510,1121515068766847124),(512,140204712960220),(513,138551350992993),(518,9335065917328345727096),(520,5940396584465669980168),(524,9335065917328345727060),(537,200662080077828),(538,9408961008055076266199),(539,544992733677674534),(540,99135754586077220420763656),(541,1148555359436939483),(543,10330505459994743455761),(545,9408960999808268959897),(552,136905708183753),(556,1265567024185417748),(560,76472970819351584565690556),(561,1148557009912266953),(564,1139547609419669688),(565,9076811516241478590662),(566,127558852731081),(567,1121526065091354820),(568,102763306808172203745714201),(569,136905708314808),(571,8302034753246343667857),(579,10330559516384881221654),(581,140204444524728),(583,1121523865061171383),(589,17531453724441157293981700),(591,64987179224159200287596694),(593,108202919607636518030991401),(594,1121530463137865912),(595,140203236311209),(599,74357424381469331073261718),(600,563009332753899549),(617,1121530463137734857),(626,13134568226422340100169),(628,1121522215726686392),(630,1013431975707672733),(634,9335065917328345866392),(638,9335065928873889161368),(640,544992733073539092),(648,9003024538847128756372),(681,1753173),(685,5131994359915001605599770484056089),(686,1860047126223708230),(687,136904768684216),(688,15503909065),(699,139104060407996),(700,1387155418501259289),(704,1139540463198052540),(705,140204511650014),(708,140203706269886),(709,1013428127551529110),(721,213856219611140),(722,1062977070509400240),(723,216055242866692),(725,12544240884268099248148),(726,2361444477154332344336),(727,1148545463832150192),(729,224851335888900),(730,1013430876867518665),(731,1121520017173192864),(733,3514653),(734,3547445),(737,544994935452770340),(739,139101174407337),(740,1013431976379097248),(741,36573806527533111514046489),(743,2213847997219260776468),(744,3579051193653321211912),(746,27808430103891370167156756),(747,8302034753247350628505),(752,27649843304),(754,3514649),(755,3547417),(758,1013431976714756297),(759,1013431976714305681),(760,3514655),(761,1148536116774953113),(763,136904701386933),(768,3481897),(769,68010194893611054185111712),(770,3547433),(771,4464580486932229169177),(774,220458121805900),(775,883920321616120134887067189289),(777,140202833731774),(779,4464580484184322654216),(780,4464575992129231691817),(782,2531609),(786,1026930671908069381),(787,9003078579843499663556),(791,3547447),(792,1139540462862344349),(794,65289115463598185789964436),(797,869299194304995481),(798,1031442526463664276),(799,1139534415280119956),(800,10330568524683177787400),(802,9187586568369598701721),(803,2924853),(804,1121518367436087446),(805,1121520016703086742),(806,1121530462063829145),(808,1121531561441165465),(810,3481929),(811,3514697),(812,9408960992110882447510),(813,140202632405182),(815,1783494178157273166),(816,1121523865665151129),(817,1387164214124421140),(819,108504818881517118028062745),(820,136905574113496),(821,136904701681880),(822,3416405),(824,3514709),(825,3383639),(827,1396185707164459033),(828,8302034753246813757597),(829,1387164214594281513),(830,1121531563521908952),(831,11363757346092111798297),(832,1148541614467653792),(834,1139547610493419735),(835,1121530463204942039),(836,1013430876934611104),(837,139104127353029),(838,1878056573977665577),(842,3481957),(847,3481959),(848,1139528917520589001),(850,1139529467276009625),(851,127558852591799),(852,1387177408263856148),(853,206716306792489),(856,62871263855890825760325768),(857,101167217672292),(858,544992733543440404),(859,9408852908468268695711),(863,206716307021865),(864,15033425985),(868,1148541614803321039),(870,65289853441461269392728214),(871,127558718496969),(873,9002979499001624690836),(883,136903694680233),(903,136904701567177),(909,31133418915280303409061913),(914,70126147119328882568274118),(921,75264118773201901591314632),(922,139654889152609),(945,1139547611432943800),(968,8006751685094735937600),(970,9187518985782784958528),(1004,3416421),(1006,28412966809682178847457288),(1007,1148554810553204905),(1008,134703866224821),(1009,1098984424098472089),(1010,1148536666665377993),(1011,3383607),(1013,2287643980713756401684),(1014,1148554809748267224),(1015,1396185707164590121),(1016,6287861431433450082987026082316294),(1022,1148557009912430812),(1024,1148539965267435670),(1025,1148536666664984729),(1026,1139531666501050564),(1027,1387141674135953433),(1033,1148557007965921461),(1034,1148557009912398040),(1035,1121531562716569813),(1036,1121530463137759433),(1037,2548021),(1038,117110337872025),(1040,139104932913336),(1041,139104060506341),(1042,1148557009912176828),(1043,1148554810553598136),(1044,8117540287063462060180),(1045,99135643779503741924089881),(1047,136905774579798),(1048,139103590645948),(1049,3320765255823988736044),(1050,1121530462735098040),(1051,1121530462130856105),(1052,140200014766230),(1053,1071984270166835400),(1055,382848854380298244),(1056,1148524020133961878),(1057,1396163717401862169),(1058,1139529467276009620),(1059,3416373),(1060,139101979811997),(1061,1121531562716209321),(1062,1044941228771451016),(1064,3383655),(1065,2941285),(1066,9408961008054606168217),(1067,110513268007048),(1068,9335065933273479381197),(1069,15033426041),(1070,1148554810553467064),(1071,1071984268623323333),(1072,8302007725051375820960),(1073,84122773667870),(1074,703187724824897537175839735820),(1075,118209849516182),(1076,118209849245750),(1077,110513871986841),(1079,13134550210373489336356),(1080,1148557009711120606),(1081,1108003718182658207),(1082,2140029502323630850052),(1083,13134545706772720951337),(1084,139104731693275),(1085,8412616123095850721344),(1086,869291495843684413),(1087,136904768676053),(1088,9298230997419579539660),(1089,5571461702991948750868),(1090,1144030861974052948),(1091,7121298999747529662621),(1092,1144006672718241832),(1093,1387155418031357977),(1094,10330505479785952739345),(1096,139104597377253),(1097,127008962699465),(1100,136904768413877),(1102,1121530463137570985),(1103,10330361346455935025169),(1104,1148557008301646014),(1107,1337586683192967176),(1108,4464580496827498176534),(1109,9187442420738211446838),(1112,89464237222577360865640456),(1113,9187586561773334438041),(1115,7121298999746523029657),(1116,9187586568371679338649),(1117,1396151622304055327),(1118,1121531562716471449),(1120,68010194889103605864071327),(1121,134155989721293),(1122,140204712976574),(1123,136903627546777),(1124,1099005867796889800),(1125,869299194036486289),(1126,1148553157863211191),(1127,1121531562246709432),(1128,136905574113464),(1129,1121520016703291573),(1130,9408965512753745240223),(1131,8560302678878136598664),(1132,136904298799288),(1133,136904701575352),(1134,8302025743848334500000),(1135,9335065929974206242976),(1137,8302007728900270194847),(1138,118209849516185),(1139,1013428677844263072),(1140,140200686059703),(1141,9076811516241478590614),(1142,1013431976714739913),(1143,1071984270166859976),(1144,130857387614406),(1145,15571148926),(1146,10330307299411780313096),(1147,127008962699462),(1148,99135754568056224505733137),(1149,1108013067185864904),(1150,1148541614534877334),(1152,99135754595085519187116040),(1153,1139534415213011092),(1156,1013427027637182621),(1157,27808430103891370167140360),(1158,1148554809748136137),(1159,1148554810553442505),(1160,1878047777884643353),(1161,31133566489232894025056278),(1162,1148557009710989502),(1163,1787959290313760772),(1164,13208364209366676987945),(1165,1121531562515243209),(1166,1013430876733251744),(1167,136903627808937),(1168,123622995615113317506555912),(1170,8302007728897048961169),(1171,1396149973036507155),(1172,1013431976446140561),(1173,544758907139040309621623595156),(1174,869299739899117598),(1175,99516071190612),(1176,227053312335894),(1177,1148557007630377119),(1178,1148557009912266936),(1179,13208413748962578186278),(1180,123709689569486),(1181,99135643833552435346219033),(1183,1396146124343336998),(1184,9408965514402811355295),(1185,1396149973036556313),(1189,16980582629),(1190,1148538315932745878),(1191,9408708775685859303581),(1192,17046675577),(1193,106115221495944),(1195,117110941851801),(1196,1144037459044016224),(1197,1135030259923492960),(1198,25390246441303524251942918),(1199,1139534415213011140),(1200,140200685936694),(1201,4464580495727852331028),(1204,127555160875089),(1206,140204713083095),(1207,30829305680793252013326340),(1209,15385147564608570695757),(1210,15369674953),(1211,9335174023512827027657),(1212,8412679160296561352741),(1213,1148557009912447198),(1214,1139547610023649464),(1215,139101174407316),(1217,8302025743298779947161),(1219,207261498900500),(1220,4464580488031875031071),(1221,17114652901),(1222,89464348029142593159110664),(1223,1396172513494884393),(1225,10330316306611169271816),(1226,10330559516384411435016),(1228,89464975227449398050234376),(1230,38387195256937462955900969),(1231,8302025743848535761041),(1233,1697904892435685401),(1234,129757943210197),(1235,13134536690777708732457),(1236,732891939054826197901231071257),(1237,10330424396850718212115),(1238,68010194889106355112902815),(1239,99135754491495030840434713),(1240,1071986468787191953),(1241,1148541614802854033),(1242,138551351042169),(1243,12885942393),(1244,16980418756),(1245,93091014645392451370721300),(1246,8560302678878136615108),(1247,8523409190730717511876),(1248,1148541615004565708),(1249,12885926009),(1250,16912474233),(1251,16979361861),(1254,1013431975439237273),(1255,140200685805622),(1257,8456552548),(1258,1148555358832697527),(1259,134155922612420),(1261,68727597744228),(1263,1013431976714297489),(1264,1144052852273913953),(1265,16912425025),(1266,810733705034899477),(1268,1062973220607885481),(1270,10330568523584068886553),(1273,1139538263033880752),(1274,16980418729),(1275,136904298537113),(1276,1013431976714281105),(1277,15369609417),(1278,10330505457795518857223),(1279,135805257162948),(1280,1144037459043811393),(1281,12885942397),(1282,17047224445),(1283,17046675521),(1284,1121523315305283753),(1285,1135044010798203004),(1286,1121496371229933622),(1287,16711999614),(1288,127556302340265),(1289,136902151176361),(1290,16711688361),(1291,136901547131049),(1292,1139547611432820920),(1293,136904298930200),(1295,16712015972),(1296,139101174472756),(1297,10330613552982870097937),(1298,1121530463137833161),(1301,139104932601908),(1304,1391626030229389320),(1307,16980443365),(1308,134156258173157),(1310,16980435173),(1311,139099496194153),(1312,127556302217369),(1314,93997782959226897801060393),(1315,1139547061609234532),(1318,69277353582665),(1319,257522661737839316826474324009),(1320,314467903544966811121101479977),(1321,1391668913867513897),(1322,11400574282943886073892),(1324,1387141674136084521),(1325,86321931657300),(1327,84628017435285879810891796),(1328,1052373858783932617113202925572),(1330,10330469431197724491796),(1331,154485075001366),(1332,85772108210197),(1333,15033376833),(1334,126459139006569),(1336,1139540462392582301),(1337,139103052660764),(1338,139103590588621),(1339,125358352957637),(1340,9076761960700578291864),(1341,1031444175731146949),(1342,1139531116745236676),(1343,124830999714591632020791366),(1346,93997782959210404992327709),(1347,18135842788718783878053908),(1348,139103656943721),(1350,544992183451983894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885779,get4 s1885779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cdc0b8c1710db9 0x106427a80b913ca 0x59c0b78133081a 0xf1c22483ae8173) (w 0xebe0148992832b 0x2e446f81950641 0x13f402883c70132 0x103427a8a3e80a3)) (q (w 0x26402886ee8133 0x54472874280a3 0x21c2028c0510442 0xd4417a40998a86) (w 0x7c404387068173 0xfce292864c86a3 0x1036210837b1305 0xc82035c44500d5))) (q (q (w 0x10361e5806b081a 0x103220cc51d0769 0x10361e5816d11ce 0x13d6226815d0b91) (w 0x6542c5815d0185 0x1ac20680510642 0x6f402544fd878e 0x211c2f8888b0af2)) (q (w 0x1ce433b86290c5a 0x1c1c053828112fe 0x1d3c3a0871f0dba 0x10c404b86ef0e76) (w 0x11d40ae816f02ce 0x108435088df06ee 0x103402884fd0646 0x974403404b878e)))) (q (q (q (w 0x13f60b7806486ef 0x144227fc25b14b1 0x1d3a285c5370126 0x144613782771142) (w 0x73a2a8c5950e9d 0x1f6442882b907da 0xaac2ef85dd0682 0xb7c25b87dd01ae)) (q (w 0xd06270884c8557 0x12521f6c46d0e85 0xc82236c4d70a4e 0x239c23c85a18826) (w 0x25f40e444ed89da 0x98404b4137826e 0x1cf4025874c8b53 0x164c2ca858d0e8a))) (q (q (w 0x16443a645b18af6 0xf4426f86850b73 0x1614401828e8b7f 0x14f426f82990a3e) (w 0x1736114858587a2 0x1612046c52b0119 0x1d3a2c2c5cd11ca 0x1cf427c85850b7e)) (q (w 0x24644bb87468b0b 0x1d244c7862b0d3e 0x8a439d870f04ee 0x1494322873707a2) (w 0x280c3a68a190a7a 0x161429e873d0e9e 0x118e1e884628b7f 0x173629384dd0531))))) (q (q (q (q (w 0x17343a380591231 0x1cec38782550e92 0x8cc11487370e72 0x118c3a683d10476) (w 0x1cf42c285bf07ca 0x1d04323886e80b3 0x194425c81790cf6 0x122c1fc87370e8e)) (q (w 0x1d3439c82550dce 0x14f439e8935011a 0x23602c873f07a2 0x2f44bd836b076d) (w 0x2f61e8881508be 0x1c7c13a801b143d 0x158c2928815017a 0x1cdc02c83d10e7a))) (q (q (w 0x1cec11987390476 0x6e1fc808d0452 0x18a4423867b143d 0x1c7a02cc2551176) (w 0x1cdc1e880591006 0x1cec11987390476 0xf4440140598452 0x19ec3f68746817b)) (q (w 0x1c7c45d8629108e 0x1d3412a8059017a 0x1cec1fc81870036 0x8cc11487370e72) (w 0xf4439e808d0476 0x1cec11488688037 0x23600d8a0480b3 0x2f613b8a5303dd)))) (q (q (q (w 0x16639d80bf00b1 0xf4429e82330ec5 0x2a14352870684eb 0x1d1c528898f0e82) (w 0x1a1433484d70e92 0x1ce41cb823b0e6e 0x2343a6852504ea 0x6c3a7805904ee)) (q (w 0x65a00dc73d07a2 0x1b0202cc98f062e 0x9dc02c873713ee 0x85c05d8292811b) (w 0x1cec29f82290426 0x85e1f2873e8177 0x76c126869f0019 0x263c4ce80bd0c56))) (q (q (w 0x85c11d873702f2 0x24ba006c277011a 0x14ac11981ff070e 0x2ea046c01b0e86) (w 0x1d0c39e874f001a 0x3604687390036 0x14e405dc65101b9 0x9c12a8172817b)) (q (w 0x9cc13886a30162 0x65c48980850e9a 0x47439f801500b2 0x61c1c387410a52) (w 0x8ec11487370e76 0x1cf40068539017a 0x23439c801b0e86 0x1d2c29d82ec801b)))))) (q (q (q (q (q (w 0x141417983870e92 0x14ec26684ad0952 0x6c3a1800d0e92 0x135c45c400d8e96) (w 0x22f4168401b8a4e 0x125424883330036 0x281a00dc52709ae 0x13bc3a6801b0a72)) (q (w 0x1d1c29384d70922 0x363a5873d001a 0x894472401b8dde 0x1661e5847c804f) (w 0x278a042c4230b41 0x2c63a1808d802a 0x112c04c40bd8e7a 0x26dc3a789e314d6))) (q (q (w 0x1cf205ec73d017a 0xcbc190411d8aa2 0x4720b9c47d08f2 0x2f63a480bd0a06) (w 0x1d1208ec5670a45 0x133c1f641979142 0x6c046873c83b7 0x8ce2a180ec844b)) (q (w 0x16542cd874f0e9a 0x12ec367873e8477 0x8ec3a0424d8966 0x1d0a138c73d0e86) (w 0x1cf42cd874d12da 0x9ce39e85950e9e 0x278a13ac3cb14d5 0x1ce439e82730a62)))) (q (q (q (w 0x1d12139c01b044a 0x1cf42a8859f11fa 0xbb63a180bf079e 0xc5e22a845b0641) (w 0xa4c18b82751001 0x26e44e242758e7a 0xb4413a88390e9e 0x152c19580bf0726)) (q (w 0x1af43ec89a70e8e 0xbb439f84bd0a9e 0x9c39b8271017a 0x10042a840bf8e86) (w 0x270c3a689b90662 0x1f644d38747017e 0xbb439f854f0d7a 0x2f40138737097a))) (q (q (w 0x9e138873d0e86 0x167c3a781970e99 0x11e205fc5950b36 0x1d141e581570842) (w 0x117c2cd859f0e9a 0x1cf43a18291051e 0x6c1128273004e 0x27ec39f40278dde)) (q (w 0x55e24c84bb14da 0x1cf43a18027017d 0xef2013c01b044a 0xbd205fc54306b2) (w 0xc841dc894d079e 0x4c20cbc3170a86 0x46c19040bf817e 0x1d142a183cb00d6))))) (q (q (q (q (w 0x166c2cf874f0e9a 0x8943a180270b2a 0x6e377873d0036 0xc1439b801d01c1) (w 0xda400d86ef11f2 0x117405f8344804f 0x9bc00d86ef02aa 0x2fc0cb8344817f)) (q (w 0x20ca05fc6ef0932 0x9140de838903a2 0x1b1c2de81f103e6 0x3862a786bb10a2) (w 0x1c1c1a788490035 0xc8c0ab80e1010e 0x1d0c3778863017e 0x43404d40878e3e))) (q (q (w 0x14c17a803308ee 0x4c409783b706b2 0xaa2019c3cb089a 0x17c09540bf83d2) (w 0x26c07480bf0216 0x6c0aa823901ca 0x17e0f583930dde 0x4ac097845d00a5)) (q (w 0x14c08582ac80a7 0xf44072809b00be 0x1d14043874b0472 0x7ac24c826f0066) (w 0x1d0c00d871f02aa 0xce1c986ef10c6 0x17e00d88b70ddd 0xee2043c4bb0c2d)))) (q (q (q (w 0xda4043874b0a7a 0xb6417a86030e8a 0x42c02f8129076e 0x127c39f8499021a) (w 0x3a400e83930136 0x6c3778155046a 0x163c325874480bf 0x1c7c29e87630e9a)) (q (w 0x2fe37788630e86 0xedc1f783590259 0x436226885a8217 0x1d3c05f874b0216) (w 0x8d402f80530516 0x6c38f81550e86 0x26c36e86ef10c6 0x254a029c1eb0726))) (q (q (w 0x6c11a805301be 0xadc41f40538dde 0x195c013805f857a 0x1d1425d854f0d8a) (w 0x18d41e883cb0e96 0x1cfc0c586dd00a6 0x1d0c39b8235093e 0x218c00d871f02aa)) (q (w 0x78c01840278dde 0x1cdc11a802700ae 0x1bbc019898f040e 0x79400d40278036) (w 0x153c50b874a8063 0x8d401881a70966 0x1932018c6ef0036 0xce00d86ef0a4e))))))) (q (q (q (q (q (q (w 0x1d2a029c4bd0a9d 0x29143a380530066 0x1f9c35d80310e6e 0xbd2013c743004e) (w 0x3a41dd845d0616 0x8e429e88b30c92 0x29b2018c3c502aa 0x4b2019c499049a)) (q (w 0xbd418f835901f6 0x117419040578766 0xc2c367409b88ae 0x26c1db83b900ae) (w 0x7c412e874d14ea 0x394074870700e2 0xf1400d81550d9a 0xd6409840bf8dde))) (q (q (w 0x25d425782f50766 0x189c24b40df8932 0x115c22e809b14f6 0x263c13780df076e) (w 0x14cc05f82350e6e 0x6c24c83c502aa 0x4341db409b8dde 0x127c36684af00ae)) (q (w 0x1d1c0348737046a 0x18bc2de88510136 0x5542a786c70d76 0xcc2f9874f078a) (w 0x6c24c80310e96 0x218c01387410dde 0x9e38f86ef0e86 0x1c4018c6a90e0d)))) (q (q (q (w 0x6c11a86350d9a 0x16643a240578dde 0x1cdc02b83d70137 0x543a686ef00d2) (w 0x1aec42886c70b7a 0xc202bc0330a9e 0x2662018c07114b6 0x1cdc00e898f0332)) (q (w 0x1d141eb863501c6 0x5540f5826d0b32 0xc4302862f0036 0xcc2a786c70b7a) (w 0x2fe37783930e9a 0x7415a89010e7d 0x107c07183a103be 0xc405f809b07ae))) (q (q (w 0x16f432b80570e8e 0x1d342a786c70d8a 0x1c7c0aa80150066 0x15e1c9801b0dde) (w 0x163c05fc0150e99 0x14a442e874f01bf 0x1bbc00d823907ba 0x1f9c4c7873681c7)) (q (w 0xacc30d826f0346 0x1d341368031055a 0x38c3a281370cc2 0xf7436680e501d2) (w 0x7ac02b874b0472 0x6c377871f02aa 0x7f439f40578726 0x138426f87470e6e))))) (q (q (q (q (w 0x16243a740e389ae 0xeac27c84310afa 0x3ac39f82df0aba 0xc413781870e6e) (w 0x16f433982090416 0x1d3436386bb0c5e 0x38c3a580150a9e 0x9c02b809d0726)) (q (w 0x6c377871f02aa 0x22a439b40e58966 0x39411c82350e96 0x9c02b809d0966) (w 0x22a2072c01b0dde 0x8d43a587370066 0x3a600d86ef0472 0x82c0c38a110e6d))) (q (q (w 0xcc2a786c70c5e 0x1d2a075c0e90036 0x27407280eb06be 0x9c00d86ef00ae) (w 0x6aa013c02701ba 0x8e43734057897a 0x1d0c37783d10036 0x193400d40e5870e)) (q (w 0x9e430740eb8dde 0x85c25f8a4f134e 0x149c3a3811909d6 0x1d34072873701d6) (w 0x1d0c29e83d10ec6 0x6c11c8027070e 0x38c1af40e58dde 0x14a40758743016a)))) (q (q (q (w 0x3943a086ef0036 0x39c39f40e3804e 0xc439b855d05be 0x9bc3a6818701de) (w 0x543a780e90416 0x31c09c80b51312 0x45410186ef0e86 0x1b1c2de862f0d76)) (q (w 0x2d63a080330a9e 0x1a4063c2970e6d 0x1bbc39f863d0e8e 0x11aa072c0330036) (w 0x5b422588e705ea 0x6c04d8543078a 0x3b43a686ef0932 0x214407282fb0a86))) (q (q (w 0xcc2a786c70d76 0x150c076874d0062 0xcc2a786c70b7a 0xc63a086ef016a) (w 0x16343a6840d10b5 0xc43a786ef0036 0x1d2c0138031816a 0xc5c32d403381c6)) (q (w 0x1d1c3a789fb032e 0x1a41378281013a 0x18bc428898f0416 0x14c25e86c70d76) (w 0x1bbc4358737030e 0x1d0c01384990036 0x38c3a58033070e 0x141c17a83bc816b)))))) (q (q (q (q (q (w 0x20fa072c5430b12 0xc5c19180e10112 0x126404e80b301ca 0x1d3c137873f0976) (w 0x57c1a840898502 0x79431d82b10496 0x82c0c38737046a 0x6c377826f0112)) (q (w 0xcc1c38743004e 0x153c36385bd0c5e 0x1d2c05a873f0976 0x5f441f408981c6) (w 0x13944378305064e 0x6943a3801d0576 0x8d450881e509b6 0x263c10487370166))) (q (q (w 0x9c00d86ef0112 0x1f64363862f0066 0x153c36286570d7a 0x1d2c05a873f0976) (w 0x12cc02b402781c6 0xdbc19040338036 0x11e423e840f0836 0x22620d88dc80af)) (q (w 0x15c22784470642 0x2ce11c83e480af 0x2ec3a140b58e7e 0x6c110853f11ca) (w 0x254205dc73b0dde 0x543a680e1939e 0x6c11088e50e86 0x2712071c6ef0e76)))) (q (q (q (w 0x38c3a540e7802a 0x39c3a540e38176 0x1d3c47287430176 0x9c39d89cf0442) (w 0x10ba013c01b0dde 0x2e41b384190fc6 0x112c23e8479065e 0x8b440e83cb02da)) (q (w 0xbec04d86ef0036 0x1a02074c74d0e72 0x1cfc1a7874502da 0x1d342c6874f01d2) (w 0x1d041c387430932 0x1bbc00d822d103a 0x6da075c0270e72 0x3b639c82630a62))) (q (q (w 0x154a077c0b30e95 0x20743a080fb918e 0x8b407680eb0e96 0x1bbc00d80270e72) (w 0x6c05986ee804f 0x164c3a540b38e7e 0xd3a059c0b301d7 0x692085c01b01da)) (q (w 0x1cdc01a849f053e 0x9bc104898f013a 0x1d1a01ac01b0dde 0xa5c0e2873700d2) (w 0x214401a8915062e 0x150c36386bb0c5e 0x1d3400a87430a9e 0x1cfc019810b0b32))))) (q (q (q (q (w 0x1bbc059874f139e 0x1bbc39f80ef0036 0x214c4d340358036 0x9c1468069822e) (w 0x19443a089cf006a 0x2ce00d86ef0a72 0x6c0598a130e6d 0x9bc0b488ca8167)) (q (w 0x1cdc016898f0dba 0x1b1c00e862f12a6 0x1d2c25d854f010e 0xd416e83630166) (w 0x6c37789cf004e 0x12640748552810f 0x2cc07d874a8167 0x1d0400d80ed006a))) (q (q (w 0x1bbc0438739103a 0x1d0a043c345006b 0x163c3a6801507e6 0x21c3a5801b0dde) (w 0x1b7201ac0350e9e 0x7a40c3819f005a 0x27dc158873703aa 0x181436a857f04de)) (q (w 0x12cc0b686a30d3e 0x13ec00d86ef0cc2 0x21e01a8745004e 0xeda059c4b30939) (w 0x10f4220874310c6 0x21c05940e98862 0x13ec16e801b0cc2 0xcf417d82f501d2)))) (q (q (q (w 0xd43a283e30932 0x1cda043c6ef004e 0x1d0439c806913ee 0x110c294852b0e8e) (w 0x9c043874f10aa 0xd43a286ef0176 0x1a446c873e80d3 0x1d0a034c0350e8a)) (q (w 0x13ec25182e50b62 0x1aec42880c7010f 0x6c01380e30a9e 0x1d2c019873f0dde) (w 0x112c4e6403380d2 0x15c3a083870e86 0x1cfc1f080330e9e 0x6c01a874502da))) (q (q (w 0xd9c0b940338dde 0x29fa059c3cb0896 0x1aec38f828b08a6 0x207439c854f0062) (w 0x2cc3a183870e82 0xd43a2816d139e 0x12ec16e86ef0036 0xbec17a80690e96)) (q (w 0x1264013833d0066 0x1d0c20689c48063 0x1d2c018874f01ce 0x1bbc01a874500d2) (w 0xb7439f40318036 0x1aec42884a3010e 0x1cec01384fb0a9e 0x8d439b84bd0442)))))))) (q (q (q (q (q (q (q (w 0x6c01882390e96 0x65c0e440338dde 0x2743a389fb12ea 0x18bc428820b022e) (w 0xcf424c86c70d76 0x8d439b8187004e 0x6c01882210e76 0x1cfc019874f0dde)) (q (w 0x8d439b84bd0a9e 0x6c01882390e96 0x214425040338dde 0xcc16e80530d76) (w 0x1cdc39d8187097a 0x8e411a82210e96 0x6c37780270062 0xc62258058804f))) (q (q (w 0x802019c22111c9 0x15a201ac73903ba 0x14f43998523063e 0x1a604183da80b3) (w 0x20c53482670e71 0xb9a043c0c900e2 0x14c439c400f801e 0x21e04180870167)) (q (w 0x2ee39c822d01d9 0x31e30d8a610c41 0x94403f807510e9 0x7bc33184ff030a) (w 0x18142de81a11162 0xe82071c02f02f2 0x112c47540e7883e 0x164222856881d3)))) (q (q (q (w 0x238a02cc53d0a46 0x30c05c80ef82ba 0x9aa07dc3b9076a 0x1ce40db81ff0126) (w 0x95412b80348127 0x103c23c40358496 0x51c44f410b888a 0x45620f850a821b)) (q (w 0xc8202bc3d300ad 0x162208dc41b081e 0xbd407d83570512 0xb4207dc44b0a86) (w 0x14b42bb84970842 0x30414382188253 0xf241da40c18a96 0x113438f412b8a7a))) (q (q (w 0x4be1e183fc825b 0xe7a098c02f1329 0x112c09541378a6e 0x14a420f839e8257) (w 0x5561ec839e8273 0x1b720b9c3d510b9 0xf5c073417d887e 0x65e1c2899e81cf)) (q (w 0x6320ccc7d910dd 0x1f5a0c6c0250042 0x19a20d0c0150b3a 0x9540e941a38a52) (w 0x88c23941a58296 0x2e423e41ab8a7e 0x29601780a4836f 0x1a220dec02f0079))))) (q (q (q (q (w 0x9740fa41c58836 0x94424d41d180f6 0x7bc27f807500fe 0x18bc2de820b03e6) (w 0x74e0bc82fc80eb 0x28420eec4450771 0xbbc4df41df8456 0x39e04780e683c7)) (q (w 0x7f61e684df0d09 0x23f2100c525148d 0x83e21a851f041e 0x174210bc4dd0e49) (w 0x1dc4464219805e 0x8961be89f28443 0x1282102c1630409 0x205a116c4bf0cce))) (q (q (w 0x59423f424d89c2 0x95e11b8a0882cb 0x19f2131c36b0255 0xf2429e82678a4e) (w 0x3be1c280ee84d7 0x134a136c5090a29 0x61453342738a52 0x1292079c0f30156)) (q (w 0x151c0ba42758a4e 0xa361ae805482eb 0xa3e29e83c30769 0x26200bc0170649) (w 0x5d204cc50708b6 0x7a44d842918992 0x3de20b80f6852f 0x610689270001)))) (q (q (q (w 0x1d2a0aac52902a9 0x28f43a6420d92a2 0xade2c6874a8553 0x1bea15ec58f0e89) (w 0x1d6a16ec6f9070e 0x23d2172c759070e 0x7a435842e780f6 0x7401683610dba)) (q (w 0x1b1432b843905fe 0x1cdc02a82bb0d7e 0x134416c82f10e7e 0x140c47880190966) (w 0x9c3a489d311e6 0x20aa016c57b0dde 0xaec2a787370506 0x274c25984d105b2))) (q (q (w 0x1264479850311e2 0x18bc4a142838af6 0x12ec176c54f0d8e 0xa0e141874905e3) (w 0xa743a685c90135 0x1cdc508831713ea 0x14c259815714da 0x250c3f386bb0a9e)) (q (w 0xa0c39f80190e92 0xa2c38f826f005a 0xbb2016c2890e76 0x644ba815794da) (w 0x1bc09a80008507 0x179c32b80d701aa 0x1b14071802f0c5e 0xb642a787370d8e)))))) (q (q (q (q (q (w 0x140c47884c109a2 0xbc43a489d311e6 0x8cc141874d0e7e 0x153a000c0a70af6) (w 0xbc44e984c11346 0x133c47940d78af6 0x1cfc4ba81570507 0x15ec000874301ae)) (q (w 0x57c214892a8003 0x9741dc8707062e 0x1d34038809d0496 0xf140f9820903de) (w 0x5e431785bd0466 0x262439b86c70e86 0xa0c25984d10a9e 0x274c39c854111e6))) (q (q (w 0x1bbc01389570e92 0x9bc2bd87410002 0xa2439d828b0e3e 0x401685528003) (w 0xb629b87388003 0x2c201ac03504aa 0x212058c73d0476 0x112c1e384750fca)) (q (w 0x136441140d786fe 0x35c535415789de 0x1ce435a82530e0e 0x150c54485230a62) (w 0xe1c2b180870e86 0x2c43a089c30e9a 0x6c39e857b0506 0xe641fa855a8163)))) (q (q (q (w 0x1ce43a383650576 0x1cfc29185310a5a 0x23cc544415f810e 0x19b435e854f0966) (w 0x150c119874102be 0x15ec2b180150e86 0x94e276870682bf 0x1cf4058815f13c5)) (q (w 0x150c07440b18036 0x1ce039839881d3 0x3e205ec0bd0019 0x149444e40f98a4a) (w 0xa7629286688507 0x3201fc1c3007d 0x165c0d0400d84e2 0x70e11788d28343))) (q (q (w 0xc2138c41b057d 0x159c084403182da 0xafe11b83408213 0x4e210ac53f0429) (w 0xf6410b413987aa 0x78e1e381e2842f 0x10e20c4c4150311 0x12fc16042ed8982)) (q (w 0x29625f80a48583 0x1620e9c4b903a5 0x15241d840598a52 0x4a62c0812885e3) (w 0xbda0c6c02f0319 0x159c21d40fb81f6 0xbfe00080b085ef 0x1cfa185c85f1101))))) (q (q (q (q (w 0x8543be4317949a 0x27405480af0e5e 0x16cc03b89aa842b 0x8649080250042) (w 0x822012c93f0335 0x1417e4077848a 0x7bc0ce80c7000e 0x160bc81870382)) (q (w 0x27a20cdc0150ec9 0x137c34341ef89ee 0x49609280c2848b 0x1a1a107c3c9041d) (w 0x13144c642fd89c2 0xc9620f8478863f 0x92618683310491 0x211c331807f0025))) (q (q (w 0x18ac34f86010c52 0x11b2193c20b0027 0x1b42d142cd859a 0x1224005817f0bea) (w 0xb14063400b8fb2 0x146424684f680db 0x17c1cc40c78a2e 0xcfc0bd883e80bf)) (q (w 0x195449d882b01e6 0x177c2f184090fb2 0x13140a180d91216 0xdb2079c02f0576) (w 0x1d320bfc3fb080e 0xcec27b432b8b3a 0xb0e09d82c28677 0x28e21a0c4e10531)))) (q (q (q (w 0x57448e43518a66 0xd6605483aa86af 0x75e10581d70941 0xd7e0f284d10b5d) (w 0x1721b1c0ab13f9 0x921b3c02b0276 0x960c1862f0c0a 0x42a0c1c52f074d)) (q (w 0x543cc410b877e 0xdae1e68a7886d3 0x7fc0a683d90b51 0x14ac117873f03f6) (w 0xdbe05a81fb8e72 0x1b6331806d03a5 0xa121cbc0290b59 0xf340e443b189be))) (q (q (w 0xc9a1d9c3ad029a 0x37c3d34327830e 0x82c00987ce81bf 0x1d9c05781870d9e) (w 0xeee3c187bf0faa 0xf3e2c780150f99 0x21141eec58f0fa5 0x8c00980710e32)) (q (w 0x211c16683cf0cc6 0x2bc13983d90c52 0x1c6412c83dc879f 0x6e21eec0af0046) (w 0x1f2410a81b9879e 0xf3e16682730efa 0x1e020dcc0af0371 0x6e42c783e1802a))))))) (q (q (q (q (q (q (w 0x137c139890d0776 0xec41d982230392 0xf740c041b986de 0xeec29083cf0372) (w 0x724139890d08a2 0x137c1d883b30446 0x163c0cd418186de 0x24341dd81810337)) (q (w 0x137c1d9822304e6 0x6061b783b10392 0x81c0ea887d0009 0x61c4ce84b90026) (w 0x1edc3ad88ab0f72 0x24341dd82cd0302 0x137c14a81c904e6 0xdbc1d982230762))) (q (q (w 0x1fbc1c883968303 0x4c002819d0376 0x12e408c899d0382 0x1b2002c18702f2) (w 0x1e0c3e781b98106 0x6e439d41bb8f66 0x99c43f87410e8e 0x7061e6853d09be)) (q (w 0x1f521c8c3b30446 0x1c64125828d129e 0x12c42b780630b1e 0x146428d84e70676) (w 0x288c37281e90706 0x188c2de85e50da2 0x1f4c04183ff0cc6 0x7f41c887ad0f92)))) (q (q (q (w 0xf34387826710fe 0x2502031c53d09be 0x96c1a6433b88be 0x177442387e70af2) (w 0x9e41c582c50bbe 0x1fac2ea848704fa 0xffc041813f014e 0x1c8419d888884b7)) (q (w 0x1d843b2825b84b6 0x18c3a987590ebe 0x155c133851f0e1e 0x14f41e681fd10fe) (w 0xec41d982230302 0xb9a031c36f09be 0x1e720c0c3770c3a 0x133426b879f000a))) (q (q (w 0x18e031873e84f3 0xd1c04e86590e65 0x9e407f820b0f4a 0x1d5c3ce81870026) (w 0x138426b87750f3e 0x14a443f83a30cd2 0xdbc14a87970f32 0x1eb438787a684f3)) (q (w 0x14f43dc427d8a52 0x9f613e88190aae 0xb163ac887f0eb5 0x18e05a80630ddd) (w 0xa6441783870f65 0x1efa173c5271236 0xfdc02687b3070e 0x11fc17382490b6e))))) (q (q (q (q (w 0x1f521a3c4df06fe 0xbbc22587670376 0x11fc1738249068e 0x137c101837f0b6e) (w 0x1f0c03687c08493 0x14e4026808304ce 0x9243e387a90eba 0xf7c3a242498762)) (q (w 0x926377873f0492 0x1e743ab80af064d 0x99c1a082790f3e 0x1e941ea86690a72) (w 0x14a41c986ef0f36 0x2d41b780630492 0x243443f83ba84f3 0x9e426f83b104e6))) (q (q (w 0x18c37782030492 0x2332124c0b506de 0x9e639d85390446 0x1f1c3c1822311b1) (w 0x18c124873f04f2 0x88c46c87448493 0x1d2213cc0630e76 0x85c39b8747000a)) (q (w 0x16dc1bf827307ee 0x1d0c1d8829501ba 0x1c3c081826c842f 0x11fc1f88217032a) (w 0x15ec1ef837f0b6e 0x1c3c3e1410389be 0x14f413387c1000a 0x1ea20cac75d052a)))) (q (q (q (w 0x1f041668217870e 0x1d740c3820b0026 0x9cc10b4267815e 0x6543da82670f86) (w 0x9e40818744832b 0x2d41b780630dde 0x154a031c73f0492 0x2bc011410383fa)) (q (w 0x65408c87b90e32 0x54455402383fa 0x8e0fe82950046 0x8c3e083cf0f6d) (w 0x24341dd83d9075a 0x137c08f81fd04e6 0x8e228852104b2 0x8c3ae819b0589))) (q (q (w 0x15cc2ba84e7083a 0x243415185210776 0x48c1d6827308a2 0x14940fe84df0206) (w 0x372011c157023e 0x3fc395410388a2 0x1c541c5849b029e 0xddc27f825102ee)) (q (w 0x211c3f381f11116 0x47e04185df0bba 0x29c37181590e55 0x20c08f80d31446) (w 0x40c3bc87a70f6a 0x155c1e6874d05ca 0x137c09984511236 0x12c2081c1ab0a4e)))))) (q (q (q (q (q (w 0x169438a811f89ce 0x20bc2c787b502ce 0x48e29e84df0f4e 0x1ec12e82810629) (w 0x59c0ae87130e52 0xe1c3d487770f66 0x5dc1c3888482ef 0xb343a685390246)) (q (w 0x40e0d582a70206 0x5dc1c380df0f65 0x163c3da40df80c6 0x1d3406f882f0247) (w 0x23642ac848b09d2 0x6ac2938103075a 0x18c39f802309be 0x1cac0ae812281bf))) (q (q (w 0x1343df41038cee 0x1b43f387b90206 0x1e9c44580830c36 0x3743bc89790f6e) (w 0x37c39f80230e9a 0x29540e8410380c6 0x59c2d2870d09ce 0x7043bf412382f2)) (q (w 0x1b940ac873082ef 0x17942438a23014e 0x1f2404186630c46 0xea409981c104fa) (w 0x5661e684df0e1e 0x188c053802901a1 0x5bc33187310dca 0x1f243e1808302ba)))) (q (q (q (w 0x1cb2068c13304fa 0x6ec07f85a50676 0x464002801309ce 0x14f42ab851f052a) (w 0x4e0c383cd09be 0x1cbc1bb881b01fd 0x1f040b3815d0e2e 0x56406881870026)) (q (w 0x1c3c0a682a70752 0x1f4a009c3cd09be 0x4c3d887cd0372 0x8c081870f02ee) (w 0x4e06f80630e7e 0x147c3b2825b0eb1 0xf3426f853d0aae 0x169408f870881a3))) (q (q (w 0xa9c068875d02ce 0x1d6426f83cd029a 0x1c3c3b040d18eca 0x1d4c3af82e501a2) (w 0x18c39f80230026 0xdac247401381be 0x137c00982230a7e 0x1dea009c0b50e7e)) (q (w 0x1438c40d1832a 0x40e38b87090e1a 0x59c08fc58f01a1 0xa5412e81038206) (w 0x9cc48683bb07b2 0x137c1d6822310fe 0x1f4c0028780829b 0x3420acc7650f9a))))) (q (q (q (q (w 0x19dc398858f02ba 0x1433d861b0fce 0x211c1bb4005852a 0x82c0b386290e2e) (w 0x1f241e7818701a2 0xf6400287b7042a 0x21fc139890d0776 0x53426f83ad0446)) (q (w 0x1dfc091811e800b 0xa9c1ec80050efa 0x21fc139890d0776 0x1626f83ad0446) (w 0xeec1ec82950205 0x137c43f8273121a 0x342081c3ad0446 0xa042f2834b02d6))) (q (q (w 0x1ec1bb83150c46 0x143a9875b0206 0x88c1dd8159029a 0xf64139890d10fe) (w 0x8c06f8013075a 0x1cfc26f8063052a 0x1bbc39f84df050a 0x1605a81fb016a)) (q (w 0x1fc40f980cd0339 0x2ac31786050b7a 0x2a34363827b0142 0x4e0c3854f086e) (w 0xc92011c17900e9 0x7340da406382ce 0x1d6105820900ee 0x1ce203bc41b1051)))) (q (q (q (w 0x86c43340b58436 0x11f41f8847e81a3 0x40e041898681bf 0xa2408486130641) (w 0x48e4a8874c823f 0x7ba08fc11f00a2 0x12f40e5414d83ca 0x37e06f832082b3)) (q (w 0x25420b5c1dd0641 0x29a40b841778896 0x1bbc099816702de 0x6560bb85c882e3) (w 0x1d1c39b84c302e2 0x138c508417193f6 0x4dc04a419b843e 0x242420d82c90742))) (q (q (w 0x1d340cd81710e82 0xce1e380510066 0x31203bc3d300ed 0x106c044835702da) (w 0x7a427e413787a6 0x4de09b81c882e3 0x5b423288410129 0x106c044807706ae)) (q (w 0x7241e9890904e2 0xc6c18e8033026e 0x256a019c73f023e 0x1d1203bc0330b26) (w 0x1dc474803313c2 0x86c07687390436 0xd143a240778e72 0x3b600a87b68113))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a044c0330111 0x9d411187951296 0x252c505411f8e76 0x47e08f859d0b2e) (w 0x23ea09bca010f15 0x14ec1ef819b8792 0x1340d581370996 0x1cec335894b0e9a)) (q (w 0x14a41d1411f823e 0x1a43cc413787aa 0xb943db82dd0f4e 0x1e1c0348784833b) (w 0xd6c25541b58f1a 0x2600487388373 0x6d62c881b50ded 0x1edc3cc80690df5))) (q (q (w 0x16441c388aa8377 0x8f403480048383 0x74639c81910dea 0x1d4a0eec5910ea9) (w 0x74611b822f03a2 0x1cfa0e0c1c10e81 0x1cdc3a086ef00d2 0x1d340e082ef0e8e)) (q (w 0x205c08f85250d4e 0x226439c8a0f0a76 0x7061138229099a 0x1ce450781b503b9) (w 0x89c11182291132 0x133440b81c1144a 0x6720dac11f0a76 0x1d320cec739002a)))) (q (q (q (w 0x1a1c512819d036a 0x47c11482270382 0x133444c853b102e 0x236c46c819a833b) (w 0x1d14266873b033a 0x1a4393419b8a76 0x6d6501874c833b 0x676397819d0e41)) (q (w 0x1264506858f0335 0x1020eec3e10383 0x66c3be81d1009a 0x14ec26683e7023e) (w 0x1de41e1877707a2 0x7043c0829d03ba 0xbc418488568083 0x14ec113855f095a))) (q (q (w 0x1d3a0e0c4cd0082 0x77602681d18b1e 0x14943a6819b8336 0x7ce034873683df) (w 0x88c0e0801b0e8e 0x226439c81ef11a2 0x1d0408f84cd0082 0x1cfc0f786690786)) (q (w 0x47e1b487a28083 0x133429d804111f5 0xf340b0874c8083 0x66c0f786690082) (w 0x66e29586688083 0x95a0e0c4cb1191 0x10940b241ef8792 0x7ee425873882cb))))) (q (q (q (q (w 0x19a210ac2fb0009 0xf0c1cf42178786 0x134503421b8a52 0x8a626a8284843f) (w 0x236a117c8210e99 0x1d1450d86ef0472 0x87c3a642498036 0x66e0cd873884a3)) (q (w 0x16f401280b700f1 0x1e4a012c1790c5e 0xf4414e804d03a2 0x2de1c3878880f3) (w 0x1e1a03cc24900f2 0x133429d8079117a 0x1e411c822e80f3 0x1e40ee824880f3))) (q (q (w 0xa5400d40798dde 0x1f4079407980f2 0x2de05b878681e7 0x1d120eec21f0e79) (w 0x1d3400a87430792 0x1ce42fb819b03ba 0x7762fb87388337 0x283c0ee81210335)) (q (w 0x47c1ef87b48337 0x1e1208fc0150ad6 0x1e6c50780050b2e 0x1e220eec3c9079a) (w 0x47c2cb821f800a 0x47e00a8a0f03ba 0x7760b083c30e81 0x47c0f98a3d0e8d)))) (q (q (q (w 0xa0c0cd807903ba 0x776034875c823f 0xf2408f81210e89 0xfe43a7411f82c2) (w 0x82a08fc499023e 0x211c3f386630196 0xbc45885ff0bfa 0x1f040ee879a8197)) (q (w 0x47e08f829c83bb 0x7ce3da859d043d 0x94210fc11f0e99 0x1c3c0d180b7023e) (w 0x143c840b7842a 0xf341ef81f2842b 0xbec08f80b70e9a 0x283c2c8821483e7))) (q (q (w 0x1d342a681f3070e 0x2de17d811f016e 0xfc01580050f09 0x168c2e0856f0b3a) (w 0x219405080ab0006 0x16ec36880d901a6 0x101431185bd0bca 0x2dc020837704ba)) (q (w 0x1e40a2819b00f6 0x6720f9c21f0007 0x6440dd81dd0c96 0x6cc1238207031e) (w 0x17e401f810501ea 0x245c2d385c50bd2 0x12c4273846f0c4a 0x102c1cc8389056a)))))) (q (q (q (q (q (w 0x29c05080ab0e82 0x12640c080d5013a 0x97403d80b70192 0x16ec2f2861b0fce) (w 0x1d341bb86230ce2 0x1040cd811f03e6 0x25bc103410580f2 0xfc0d982470052)) (q (w 0x41c2e285e901ea 0x2ac06789170202 0x1f9c12e807b014e 0xddc31185bb0c36) (w 0x25bc0178004807f 0x82443d8011039a 0x11bc01f8a650416 0xad400384b109ce))) (q (q (w 0x102c1cc83890716 0x1f9c03d80b70932 0x188c33885e50c36 0x1e4020819b06ee) (w 0x29c3258728800f 0x7bc3c38a65013a 0x1e9c3cb802f0eb2 0x2dc08280070f52)) (q (w 0xddc31185e500f6 0x66c08f81f30e9a 0x68c003c0790082 0xf541e187b48023) (w 0x1ef2008c0070022 0x85c008811f0006 0x85a001c0070a52 0x74410f40078a52)))) (q (q (q (w 0x1a43a34011809a 0x1439b80790336 0x2dc0e0403f8452 0xfe01f85270726) (w 0x1063a283c90cd5 0x1e01f80070f51 0x107c09c8a7708fd 0x59c3a083c9016e)) (q (w 0x1340d18712809b 0xfc02080070792 0x1c08f81b4800f 0x1d0c0018011141e) (w 0x1e0ea831e8007 0x4603d8a3106ed 0xea405b853b11f5 0x1622001c4cd0006))) (q (q (w 0x1ce201fc44b04c6 0x98439c40418462 0xf544a58370809b 0xa3a03cc00505f6) (w 0x2de1e48003036e 0x1160b181e90089 0x3da067c51f0749 0x11e18e814f008e)) (q (w 0x1ce2032c03b00c9 0x24439c40f5822a 0x7fc39c409184ba 0x40610e873881ef) (w 0x1ce204ac1eb0129 0x7dc39c41058fc2 0x4562958738820f 0x1ce208fc5350e71))))) (q (q (q (q (w 0x7ac134414f8456 0x63e0f582428303 0x8f20cdc1eb047d 0x64c39c419d83d6) (w 0x68e40987388327 0x1ce20d9c8c70e71 0x76439c41b592ae 0x6ee1088738836f)) (q (w 0x1ce20e0c5c70e71 0x7ac1a941cd8d66 0x7760f5833683b3 0x1ce20e1c1c30e71) (w 0x34439c41df83be 0x111c20989f881a3 0x7be1e087e483d7 0x23b20f9c44511d9))) (q (q (w 0x14a412241f78896 0x16d40f9832083ff 0x7dc350812283e7 0x7cc16481550e96) (w 0x5560f289e88247 0x7ce23e82a301ed 0x1d2c091841d1389 0x46c0f781ff0e9e)) (q (w 0xd2436341238246 0x7de08a824483df 0x48c2c0868b12bd 0x7be0c381ee83ff) (w 0x81e1db809d1519 0x112c018832f0bad 0x11f403085188063 0x1cd44ac87c480c3)))) (q (q (q (w 0x82e00a834e8413 0x242108c0150f75 0x2e423a40918496 0x7b40cc40b9876a) (w 0xcfc17641ed8cda 0x15b41cc4215860a 0x56c0178774842f 0x271a10ec135007a)) (q (w 0x18bc03a421f8576 0x56c35a86c7026a 0x1d6053854f0a02 0x112c04c88590641) (w 0xf1c035837f0e9e 0x15ec025422982c2 0x1cda025c1610452 0x10340b04229846a))) (q (q (w 0x8be135874a8457 0x1cdc11b897d0e85 0x26e2118c38700d2 0x12c39f423585a2) (w 0x12c51e83648473 0x8f611c84bb0e92 0x12dc3a580030e91 0x1f2a11fc239047a)) (q (w 0x12cc11f82010d0e 0x80611e822f047a 0x3e625980f91121 0x8f41008a150421) (w 0x1cdc26280ec8423 0x8f410080f90422 0x8c43a340ed8472 0x9ac03c87410dde))))))) (q (q (q (q (q (q (w 0x10343a5800512fa 0x1d438f407982c2 0x1e407682950ad6 0x87c39f40758106) (w 0x6a207cc3f50732 0x144c159819b0072 0x15dc23d85ef0a1e 0x1d40ae844d01f2)) (q (w 0x80c2bc80830496 0x1b1c2de854d0096 0x3b42a786bd0cda 0x1d042a986ef00f2) (w 0x99404a40758456 0x36c1df81ff0c7e 0x1d603a80150e86 0x7fc0b040798176))) (q (q (w 0x36e3a080751442 0x1d2a076c0750381 0xe6207cc0750386 0x1f435e866d043e) (w 0x1cfc38384c70a9e 0x1e41fa84250dde 0x3e407687370096 0x13943a3407981b6)) (q (w 0x28842bb84e71062 0x1af43ec807500f2 0x1cdc26380db0a9e 0x12c39f80f901da) (w 0x12e06d83870e86 0x29203ac4b709c9 0x173a03cc02f114e 0x6b439b40a58106)))) (q (q (q (w 0x131c0ef873681b7 0x9c3a440ed8966 0x112c00081e101f3 0x25440e1874b0192) (w 0x70c206874d0e96 0x68a0d6c7430e8a 0x10e0598a210086 0x6b20e0c1e50e6d)) (q (w 0x2ec3a641ad8b32 0x1d0c0d9874b035a 0x6b6076873e8177 0x1d020d9c00301f1) (w 0xe1c05d41ff836a 0x138439b40bb83fe 0x80606481b283ff 0x1af41ca81ed0d19))) (q (q (w 0x130c2a782bb07b6 0x4040b941ed8e6e 0xe0439f4173805a 0x84c05882928423) (w 0x2cc1878550843f 0x1402059c1610a96 0x20c4ae422b80e2 0x140405080ab0652)) (q (w 0x5e408c8a8d0c32 0x237a050c4c30012 0x1a843a080870822 0x153a055c1fd0e96) (w 0x12c39e851103de 0xea43a480a10e8a 0x1d1c26186ef05f6 0x158439b81fd0e96))))) (q (q (q (q (w 0x112419040a182ae 0x35c3a74119888a 0x7be1cc858d14d2 0x4640f783f50bd9) (w 0x1d2c2a786bd0cda 0xad44ba874104d6 0x33404f41ef8596 0x240bc832703a6)) (q (w 0x14740eb409f8e8e 0x136416584910232 0x24dc00b800e819b 0x3343a38973022e) (w 0x1aec31788510712 0x12f42a786c70d7a 0x76c3a4818705f6 0x3e09187410752))) (q (q (w 0x1446c819d03ed 0x1cdc17d800f0e96 0x4aa007c0c90406 0xb4c02c831b05ea) (w 0x5e001826b05aa 0xf438f81331359 0x6c43838071043a 0xefc20d80f5005a)) (q (w 0x1d1c16a82d301c6 0xd84363802f0406 0x153c3628657135e 0x5c3a584c7056a) (w 0x81a02cc73f0ad6 0x1cdc1df82cf0232 0xdb402d8020819b 0xb441c483230632)))) (q (q (q (w 0x1d244cc80cd0e82 0xcfc16c805911ee 0x181432b89af0602 0x153c36386c50bce) (w 0xbc00b874b098e 0xad439b800f0e7e 0x276a007c56b08ce 0x19c0be40218902)) (q (w 0x90402682a10e0e 0xcd401680f707d6 0x843a382d301c6 0x297c4d7807106c2) (w 0x1b1409985e70cae 0x153c02e87410d8e 0xc3a58387098e 0xec040802f0e92))) (q (q (w 0x80c15a87370e7e 0x46a02cc0af0192 0x247428b80cd86b6 0xfac12082a103e6) (w 0x1904099807101ee 0x2bc064820300ba 0x38e1e9854d06fe 0xa5c49480cd032d)) (q (w 0x3341208092819b 0x41407180290dba 0x1afc36385e70046 0xf4c3a384f70986) (w 0x15340e489750592 0x15ac06482030e6e 0x8e3a18059015e 0x454071c153140d)))))) (q (q (q (q (q (w 0xf7c46c873d033a 0xbec011874b000a 0x324101874300b2 0xccc0f784f68047) (w 0x324050874d001e 0x1661d481db01f2 0x3de1e3858b02d5 0x6fc0bd801f0865)) (q (w 0xb5c19180ab0716 0x270c3a681570e8e 0x12f402986bd0fb2 0x1d241e382b50e6e) (w 0x76c07c81230e82 0x112c136401f8752 0x1cf44f1831b10b2 0xdfc1e384e302aa))) (q (q (w 0x76c09182d70666 0x1dc39d40538752 0x1cdc00f80590c32 0xbec15a8a6d00a6) (w 0x1d1c1d481db0e92 0x11d42258508803f 0x1d2c0fe84df0616 0xb5c18d8331003e)) (q (w 0xf1c09183a903b6 0xfd42ea401f86fe 0x11d40998a69013a 0x150c34080d701ee) (w 0x3241bf83c7056a 0xea40ed80f90232 0x9ac3a6874b12a2 0x1d0400f81570596)))) (q (q (q (w 0x9ac106401f8246 0x4cc041888280a7 0x11ec3a0811f077a 0xcb416788c305ea) (w 0x1cfc25d831b0662 0x9ac3a58749003e 0x2c202cc44b0a86 0xb441df846b01f6)) (q (w 0x7c2a1844b00b2 0x166064826b0e96 0x14e51b80530e99 0x14e029898b00b1) (w 0x2184183850d06a1 0x5b42a388f70952 0x1bbc00d80f90796 0x274068405380a6))) (q (q (w 0x6f402e873b00f6 0xbc24684b3001e 0x1cfc07c84db0e6e 0x1d2c02984c9003e) (w 0x764510405984d6 0x1643a681290312 0x18c36e87070282 0x123400f83a9019a)) (q (w 0x14c26480f90192 0xb3c08c83bf0726 0x16411d873c80b3 0xc6202cc26b0e96) (w 0x1cc1c4817f0442 0x22341c4836c819b 0x336066874d010e 0x12e028804b0e75))))) (q (q (q (q (w 0x1cec16180c10e3d 0x1d34007817f0cbe 0x1cc066873d0096 0x26bc180833f05c6) (w 0x1b142f3866d0cae 0x153c19186c70d7a 0xbc02c874105a2 0x123439b80f90e92)) (q (w 0x14c25984db0992 0x119c15a826b0e96 0x11d2007c01f0e7e 0x1d2c20d83bf02ee) (w 0xb54169856b002e 0x5e00f800f14ee 0x41c234823b0e95 0x43c39e800d03ba))) (q (q (w 0x1184481804b038a 0xe4c1df80170e9a 0x7c00782d505a6 0x138428a400d8752) (w 0xc07c85090046 0xc6c39d82b7001a 0x543a68333065a 0x3e2bd800d0e86)) (q (w 0x16343a581371405 0x1d0c00a874d001e 0x194c160400f801a 0x20dc1fc87370d1a) (w 0x1d2c294817307aa 0x1d3c3a382b50b36 0x1cf401a801b001e 0xb3c39f80150e9a)))) (q (q (q (w 0x5e00687430592 0x153c3a585390499 0x1d2425b82df009e 0x5c39d8023094e) (w 0x1d3418d82f30036 0x1d0c164873f002a 0x1d3c1678747001a 0x15742f04017801e)) (q (w 0xb7c27084f90e96 0x1d2428d8517096e 0x1d0c011835f03ca 0x57435b401f801a) (w 0x1cec12f80c5006b 0xa5409386ef003e 0x1d34007874f002e 0xb3c39f8747002a))) (q (q (w 0xcc4164832d0666 0x1c1a007c00d0e86 0xe453d801103d6 0x14640d48507003a) (w 0xbec16984db03be 0x1d0c38f80a9001e 0x97c39d802303ca 0x3414a8035018a)) (q (w 0x49c377804b0e9a 0x1cfc4ba814c8023 0x97c39d80230022 0xd409380c50dde) (w 0x1d3414a800f001a 0xa7c06340118096 0x113c309850708fa 0x3c008839b0236)))))))) (q (q (q (q (q (q (w 0x136c0d440118096 0x324011803903ca 0xbdc08480f90e76 0xdfc1c2832105a6) (w 0x3c006801106e6 0x1d2a008c04b0e9a 0x8c39d858d0356 0x32401c81a9002f)) (q (w 0x143428988ef01f2 0x12c3a6800d134a 0xdfc16980110e9e 0xada00fc385001e) (w 0xb4c00f802389ae 0x12c3a6800f06fe 0x1d3200fc0110e9e 0x5e006804b002e))) (q (q (w 0x5c5088237056d 0x5e025874d0046 0x11f443081b90235 0x3e41eb816d08fe) (w 0x1d3401180170dde 0x7c008874f0096 0xbec00282b6802f 0x443a7801705a6)) (q (w 0x46007804b0e9a 0x2c43a540179406 0xf4c008839d02a6 0x23b436489c0803f) (w 0x7e1e9800f003e 0x7c3a78017017d 0x3c006874305a6 0x135c51b85b8801f)))) (q (q (q (w 0x5e00780110e7a 0x1d2a00fc0151369 0x343a1801f002e 0x14e440b40178022) (w 0x2343a5401f89ae 0x3c00b874f003e 0x343a180110e7a 0x36006874301ba)) (q (w 0x145428487fd0655 0xc26f800d0e8a 0xde417d80050e7a 0xccc198831b05aa) (w 0x92c303400f85ae 0x1d3c3a681c70346 0x167c2c985990e7a 0x3740ed80f914da))) (q (q (w 0xb5c198800f0e96 0x343a2874105aa 0x13443468736801f 0x71c112824b1442) (w 0x8cc1a2401183d2 0x1d143a1800f002f 0x29b200fc74d001a 0x8e259836507da)) (q (w 0x343a28599003d 0xe62ce873c803f 0x1cdc04f873b0746 0x343a282b5123e) (w 0x14a400187490786 0x1d0c00f874b001e 0x145c2ff800680a3 0x1cdc284868d005e))))) (q (q (q (q (w 0x138418d824b020e 0x29dc18981b1038e 0x11a4342873f05a6 0x1443a681fd0466) (w 0xf0c29480030e8e 0x1d0c007801f0e96 0x7e48f8736800f 0x6c37784d11481)) (q (w 0x244383405181f2 0x440b4874d0226 0x23e412580710dba 0x14439b867b0cc6) (w 0x1af436285bd0cae 0xcc419a854f0d8e 0x1d2c39f82d306ca 0x3e40da820103b6))) (q (q (w 0xad400386ef0036 0x3c3a3800d0e8a 0x46105874a800f 0x343a286ef0402) (w 0x140084053800e 0xbec003800d0e8a 0x1c00a84028023 0x166008800d0e8a)) (q (w 0x14a41ec81530341 0x4439e80590e96 0x1c0068745001e 0x40453c80928023) (w 0x1cec3ec853f10ee 0x1d2416080810ca6 0x1d1c15a80030a52 0x32400383a9001e)))) (q (q (q (w 0x16643a5405980a6 0x1cfc00a874d00b2 0x1c00687450022 0x3410587448023) (w 0x243c3a74059800e 0x1b7401585970e7e 0x6a415f81e70e7a 0x14c0068745003a)) (q (w 0x1cdc270800f0a52 0x23602c874b0022 0x1ff405782ab0e99 0xe6c39f83130e76) (w 0x14e414c8451058e 0x14c00387470e9e 0x1cdc270800f0a52 0x1d2c00187490022))) (q (q (w 0x9b2003c08d00b2 0xb4c53b83130636 0xc008873709c2 0x2362bd80590e96) (w 0x23417d80050241 0x1643a5800d0e8a 0x1cf40a58006811b 0x2343a787df046e)) (q (w 0x1cdc02c874b0a52 0x3c00687450022 0x3415e400780a6 0x1c2598a370e9a) (w 0x46006809a801f 0x12cc0038a370e9a 0xbec002803880a7 0x343a2805985a2)))))) (q (q (q (w 0x149c4618a370e9a 0x12cc00380530e96 0x1cdc1428038811b 0x2344ba873f097e) (w 0x3c4e980530e96 0x1d142598a370e9a 0x3e0038481001a 0x6ac14283550e75)) (q (w 0x21fc3a1859d0e7a 0x343a289750e7e 0x1d34001874901f2 0x16400384d7146e) (w 0x149c51b88c30e9a 0x1c006874509ae 0x52c318873c8073 0x21c10c81bd0e0e))) (q (q (w 0x3e439f87370662 0x55c4fa84ef046a 0x1d1415a874d0552 0x1d04003800f001a) (w 0x1d142cc80390e96 0x1e01c874b001a 0x3e01c80110e95 0x3c3a6801702c1)) (w 0x1d2c0068745000e 0x78072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,140200686116985),(1,2040039),(2,16711688264),(3,197),(4,8412152194057900466201),(5,1032473428561865705878389432326),(9,314473343821916600690245181465),(10,2072663),(12,140203236450505),(13,1572888),(15,136903627808808),(16,125902470979686),(17,125352446599254),(18,1072087509819083444718221467677),(19,843800),(22,16443416628),(24,77077323008161509956657305),(25,1013416031312355400),(26,9408852908468268966047),(30,4464580457792821952520),(31,77078208528443739909718206),(32,136901614182452),(33,1148557006959288372),(34,7674768878700193783944),(35,66196547806158497378369680),(37,16980385985),(38,106115556941876),(39,933483862479563845810486960153),(40,1384472),(43,1148541614333436064),(46,4464580457792821968904),(47,102762089251001896586608646),(48,589329584699413410391906197641),(49,8302034751048126046365),(50,515043509127709532471063355534),(52,3726625148993387438105),(53,1139534415481471191),(54,31133566480215799031472148),(55,99135754586070623149301765),(57,841827035144207538489986850822),(58,13134568225872584286281),(59,869295341517209652),(60,255037713018322819097787834388),(64,3800421132487614603289),(66,123709890871453),(67,139093925371925),(68,1144020420506099784),(74,85772108734517),(76,140204712845519),(77,15033409657),(80,9335020885729111900215),(81,1842020078028251140),(82,3136216737647471829014),(85,5132006768031478320872461231661064),(86,6936816844380297962602180143947780),(89,1139511319159382068),(90,106115288719412),(91,75263934305761164495749280),(92,609136020865069689675265532104),(93,12953264180),(94,12886155366),(101,250085952861235343942901571609),(103,1130522268021588116),(107,1148541614467653789),(109,1044936280431984680),(110,1736791),(111,8302007725051845640352),(112,869278849111629878),(113,9187577545777180811329),(114,77077507502623844480827542),(115,1013427027301343385),(116,1148541614467752086),(117,16644038753),(118,869261255583014964),(119,8302007728899263553681),(120,18740379517029239962648584),(121,250089580302831025376280682521),(122,1013428127953821748),(124,1884184),(125,631418941572179502029428236440),(127,1396146123605008409),(128,136901614297140),(129,1697903792319922201),(133,1013430327111753888),(134,10330469437794794242065),(136,3136239256746529644569),(138,16712114228),(140,123710025162956),(141,123709890928846),(142,140204243321051),(143,16443547700),(144,12885942369),(145,123709488275657),(146,860287595191664791),(150,123710025162782),(151,1121514519011033236),(152,84627943648308485461057558),(156,1121520016569172125),(167,106115288604724),(172,36573806257286895288631316),(173,36573843213825437893599252),(175,1148557006623154201),(176,2072790),(178,9335065929974407209105),(184,8301971688004395319432),(186,127558852731087),(187,1013432526134288505),(192,105565801119797),(193,1139531666299584660),(198,1022569908321455219912766332937),(199,9150449853404493840437),(201,139101979516980),(202,8302003217600839917689),(203,1013430876934512785),(204,15385052987366054633508),(205,9150418326557834805301),(210,309514328670786163637647212552),(214,900826036467212340),(215,28723585128),(217,2039832),(218,117110941622324),(219,139102516387892),(221,631405037375439139094697246743),(222,36573843294895179055702036),(224,12953460776),(225,1121520016703365172),(229,4464580457792821968916),(230,101165002686516),(231,7261414630130764430353781572075593),(232,17046675553),(237,15503794262),(240,140203236507838),(241,1040455223410761924),(246,6198650999852363227189),(251,1121520016703430708),(252,2109531547609123647395826059362312),(253,1121531562716110900),(254,139104932782281),(255,16712015912),(256,2039961),(258,869298094524833937),(260,139654889996409),(263,9408961001457536655543),(264,123709085065288),(266,6652929962923052896213875816955912),(267,102763306844201000429395988),(269,1121517267924459716),(271,9076662876560906502265),(274,1139538262832316561),(276,106115288473640),(277,671102871911440420),(278,255046176163273530137538510873),(281,140204712845525),(295,30527775260712291088408584),(297,8302034751048259993628),(300,1139548158973976733),(303,140200014692416),(319,30527332484806378459922440),(326,16040312975),(328,127008962699471),(338,26296350433634148407255060),(348,13134644787616005333065),(368,616568497062323850772938686616),(372,13208337187768510308425),(380,591805464962424588981524570308),(382,1121530462735098025),(383,17114325113),(395,109959619485801),(396,224306412503116),(417,1612345848116158543),(428,12617996332615759814681),(433,10330505474288394600455),(435,36573843294889681027776529),(438,3542180230654153293840),(443,1387177408263856153),(465,1121530462130938039),(471,10330361345906179227665),(500,13208364209916567281737),(501,134153036267572),(507,126458804224199),(510,1121515068766847124),(543,10330505459994743455761),(556,1265567024185417748),(565,9076811516241478590662),(566,16711983300),(568,102763306808172203745714201),(600,563009332753899549),(634,1013428127148810399),(680,17046642753),(681,1753173),(687,136904768684216),(705,140204511650014),(708,140203706269886),(725,12544240884268099248148),(734,3547445),(737,544994935452770340),(740,1013431976379097248),(741,36573806527533111514046489),(754,3514649),(755,3547417),(770,3547433),(771,4464580486932229169177),(774,220458121805900),(777,140202833731774),(791,3547447),(805,1121520016703086742),(811,3514697),(822,3416405),(825,3383639),(828,8302034753246813757597),(831,11363757346092111798297),(835,1121530463204942039),(842,3481957),(853,206716306792489),(858,544992733543440404),(873,9002979499001624690836),(909,31133418915280303409061913),(1004,3416421),(1026,1139531666501050564),(1042,1148557009912176828),(1043,1148554810553598136),(1050,1121530462735098040),(1053,1071984270166835400),(1057,1396163717401862169),(1059,3416373),(1060,139101979811997),(1064,3383655),(1081,1108003718182658207),(1084,139104731693275),(1087,136904768676053),(1091,7121298999747529662621),(1097,127008962699465),(1120,68010194889103605864071327),(1122,140204712976574),(1126,1148553157863211191),(1127,1121531562246709432),(1130,9408965512753745240223),(1131,8560302678878136598664),(1132,136904298799288),(1139,1013428677844263072),(1145,15571148926),(1150,1148541614534877334),(1156,1013427027637182621),(1160,1878047777884643353),(1170,8302007728897048961169),(1174,869299739899117598),(1176,227053312335894),(1177,1148557007630377119),(1180,123709689569486),(1181,99135643833552435346219033),(1192,17046675577),(1199,1139534415213011140),(1200,140200685936694),(1201,4464580495727852331028),(1204,127555160875089),(1209,15385147564608570695757),(1210,15369674953),(1214,1139547610023649464),(1223,1396172513494884393),(1236,732891939054826197901231071257),(1241,1148541614802854033),(1244,16980418756),(1245,93091014645392451370721300),(1246,8560302678878136615108),(1249,12885926009),(1258,1148555358832697527),(1259,134155922612420),(1263,1013431976714297489),(1270,10330568523584068886553),(1276,1013431976714281105),(1279,135805257162948),(1283,17046675521),(1290,16711688361),(1297,10330613552982870097937),(1301,139104932601908),(1330,10330469431197724491796),(1332,85772108210197),(1333,15033376833),(1336,1139540462392582301),(1337,139103052660764),(1340,9076761960700578291864),(1342,1139531116745236676),(1347,18135842788718783878053908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x86c03881bd0e95 0xbc1278a73074e 0x240a5852f0726 0xea439e895f0e8a) (w 0x1c4dc87470036 0x152c439821e801b 0x7f439d874b031e 0x24006873f0142)) (q (w 0x3241d4895f0e8a 0x1d1c39b84b90036 0x32007c0071372 0x76c3a5873f0046) (w 0xea400787490006 0x1cdc00389b902c2 0x3e0af8550801b 0x2e2008c01b0e7a))) (q (q (w 0x1c1c21281930232 0xf24080873b01e6 0x1d2c001853d12fa 0x1a400487450022) (w 0x1c4dc87470e7e 0x463a1801b0e7a 0x59438389bb0165 0x1c4dc8747078e)) (q (w 0x1b741c181fd0e96 0x29ac39e801b021a 0x153c36385e70b7a 0x1d2439d874b0972) (w 0x440ed80a103fa 0x1d041c380870e86 0x26e43a38737001a 0x32439e874d000e)))) (q (q (q (w 0x2ac190400d8036 0x1ac186801d05d6 0x1d141e3837f11ae 0x7f43a580230b3e) (w 0xea400389b909c6 0x1d3439e800d001e 0x10b40c0400f8036 0xc8427988250ae2)) (q (w 0x4843a785630132 0xbf443c81fb0e8a 0x1d2c292853d09c2 0x584006874d001e) (w 0x2854075400d8e9a 0x340258745001f 0x6bc3a540118e9a 0x25406c812f0bca))) (q (q (w 0x32407e800700f6 0x1d0c0048737005e 0x1cdc00389b9002a 0x5e0258745028a) (w 0x2400980890e75 0x133c3a58749002a 0x26e400b873f000a 0x15ec0258745000e)) (q (w 0xe92009c4b30e6e 0x1d2c0b083c50456 0x1bbc0da820102f2 0x26e43a384b30026) (w 0x4e39b852f000e 0xf140ba8a7d0641 0x1c37780f902c2 0x254369873e8073))))) (q (q (q (q (w 0x540b08009002e 0x1c4dc87470986 0x1cdc297804b0e8a 0x5a00ac0c901fa) (w 0x543a58005098a 0x4c1128039002b 0x1cdc00389b90e8e 0xf643a5401783d2)) (q (w 0xd743a480650b86 0x1d2a029c3750a0a 0x1464259855512c6 0x23c190837500a6) (w 0x15940bc84e700e2 0x58c0c18205100a 0x212412c81b714e2 0x5c3838a7304ca))) (q (q (w 0x1c4dc874703d2 0x288a00bc7370e82 0x1c404786ef08b2 0x1c1c53981b70306) (w 0x1c4dc87470026 0x1cdc3a0804b0e8a 0x9fa009c0170dba 0x10ac0c1405380e2)) (q (w 0x26e400a874680b3 0x16200ac737000e 0x5438381b700a6 0x1d1c37781490052) (w 0x12c3a280071372 0xe7a00ac7370e82 0xe42138161078a 0x1b7400980150192)))) (q (q (q (w 0x1d042978011002e 0x46006874d000e 0x1d2c0ed81ed0e7d 0x2ec10080f900a2) (w 0x1c4dc87470192 0x140348a2a8027 0x1cda00ac5930e96 0x4c3778015001e)) (q (w 0x26e43a38011070e 0x340258745000e 0x2740ac400f8e9a 0x25843a4825f0e6e) (w 0x40ad88c50e76 0x1c4dc82950046 0x12c3a2813f010e 0x463a189330e3e))) (q (q (w 0x1cdc19080690085 0x14940028a1510f2 0x26e43a380110e96 0x1d0c2a18099000e) (w 0x2314000874a8023 0x4e37780f90402 0x1d3c00983870021 0x363a6800d001e)) (q (w 0x343a0823302c1 0x363a6800f0e9e 0x1d12007c4e30e6d 0xe140b840118012) (w 0x561be80448027 0x2da00bc3cb0061 0xe1403040298246 0xe626082148063)))))) (q (q (q (q (q (w 0x1cda021c4db0e6d 0x89c39b404589a2 0x14611b87368097 0x1cda029c14f0e6d) (w 0x69c39b40418082 0xde0c8803680b3 0x66a01dc1910075 0x166400640618322)) (q (w 0x1ae2cd800c80cb 0x163400640878e96 0x23608f84948113 0x1d2a047c59d0019) (w 0x2ec4e140918b36 0x8a402280588127 0x32401380bd01f2 0x1660328744804f))) (q (q (w 0x32400d81c1004d 0x340b6809a804f 0x239c08583208133 0x26c3a183c5002e) (w 0x2640068951001a 0x1d1c4ba873e802f 0x270a04cc4c3098e 0x3200bc00d002e)) (q (w 0x132407c409f9386 0x3240038533092a 0x1b1c01280e08143 0x5c01380990a9e) (w 0x1c1c04f80a10e8e 0x26c006800701ce 0x5e0068093001a 0x27a012c0430119)))) (q (q (q (w 0x143406f408d8176 0x5b4249883b09e2 0x6c44984c90522 0xe1c3a183cb01f2) (w 0x1c3a380650e8a 0x6e00b87410192 0x1cfc35581990d79 0x32400380f903c6)) (q (w 0x2340bc84c30e82 0x5c00d80dd0e86 0x5e013800d0136 0x32400b81b30e95) (w 0x1d141078a06802f 0x1426f873d0b3a 0x1d2a00dc73f001a 0x211c35e801b0a9e))) (q (q (w 0x1d2c081854e8037 0x7d412a873d000a 0x1a4036873b0036 0x20c00684b902f2) (w 0x1d3a00dc0170dde 0x4c404e858d04be 0x1cec2cc87450066 0x1b1c2f3873d001a)) (q (w 0x9e00b86ef0a9e 0x3fc13788870e3d 0x80c0c3898f00c2 0x153c363862f004e) (w 0x5c377874b097a 0x1c1c12a873d0496 0x1ad2013c00d04ba 0x11b43a58027097a))))) (q (q (q (q (w 0x20c003801b0e8e 0x3200dc0170dde 0x1d24001874b0042 0x78c00c82088043) (w 0x15ac00380690e7e 0x1d24001874b001a 0x6600b86ef0036 0x6c00c80210e8d)) (q (w 0x46400085868033 0x163439e87450e9e 0x1d2c006859b0b32 0x124c28f852709e2) (w 0x1c02189ff092a 0xea4011401b8032 0x8e00d854f0043 0xaec03a82171221))) (q (q (w 0x9e3ec866d0106 0x40c24182170c0d 0xce35e866d0106 0x1d1439f80d712a1) (w 0x121438385990576 0x1af43ec80330962 0x1bbc00680210046 0x8e00d8747002e)) (q (w 0x7403a89690609 0x194c33780db0d2a 0x12dc15d80270b56 0x1cf40e0800500a2) (w 0x20c006859d07fe 0x1d240ff80170dde 0x4cc12940278006 0x179404e80a514ca)))) (q (q (q (w 0x1c7c311864b089a 0x1cec12a81110cfe 0x157c028804b0e7a 0x3401387450792) (w 0x1d1c00b86ef0106 0x1d2c00c81ff0036 0x7c3a040198046 0x21fc3a0401b8032)) (q (w 0x32c03c401f8032 0x1cf41d1873b030e 0x137c39f802f034a 0x11b43a38179003e) (w 0x25409c87450036 0x14a4097874900e2 0x1c00680030786 0x643a080170dde))) (q (q (w 0x7e02288f28037 0x8e00d80650e95 0x1d2a013c01b010d 0x33a019c01b0112) (w 0x112c2c18063012a 0x5c00380330e9e 0x1cf400c8741077e 0xce0118745004e)) (q (w 0x150c22580fb08d5 0xcc4a883bf0246 0x8c3a280270e7a 0x3400b80190e82) (w 0x254200cc01b0e96 0xf409d871f11aa 0x147c29987470982 0x4e41cf874b0a3a))))))) (q (q (q (q (q (q (w 0x1cfc36e80710056 0x107c48481970742 0x3400b86ef000e 0x1c7c0548a868037) (w 0x1d0c2c6874f08a6 0x5c377807b0032 0xff2011c00d04ba 0x8c3a54027800e)) (q (w 0x6c04a8707004e 0x84436e401b802e 0x4cc0a084bb08fa 0x1d2439d82a50d6a) (w 0x16343a7858313aa 0x9c03d825d0e96 0x18c04a8707019e 0x1bbc003800d0036))) (q (q (w 0x6e00c8743002e 0x2542cd83fd0e95 0x1cf400b8007001a 0x24400381390036) (w 0x6e006801b0e7a 0x9bc14388430e75 0x643a180170dde 0x7544d481c08047)) (q (w 0x13040f8824b055e 0x16f430280170dde 0x1d3a011c62f0046 0x143c013c58d006a) (w 0x1d1c2998495092e 0x57400680070046 0xf543a5806b0e7a 0x8e00d83d30e7e)))) (q (q (q (w 0x114c14581e10e91 0x16342a7874f0976 0x1cf400680230d8e 0x1cfc1ea874b00d6) (w 0x153a011c01b07a6 0xce006858d062e 0x146428b804309ed 0x7041c28013051a)) (q (w 0x7401786dd002a 0x34c06a87070276 0xcc36385e713da 0x1cf4011871f0152) (w 0x1d0c006856b00d6 0x1d2c1e9873f0032 0x5c377801b07aa 0xb6c15c80ac802b))) (q (q (w 0x1b744fc843106b2 0x34054838d06ce 0x643a180170dde 0x26cc4a840238982) (w 0x9c0064043801a 0x9c1b98938804f 0x8c38f8043008e 0x1c403f873f0e8e)) (q (w 0x1bbc00a807b0e0e 0x19cc35e87d9002e 0xf543a580330d76 0xe9a011c01b07a6) (w 0x1c400380230a66 0x1d2c00689c3002a 0xdda00ac01b07aa 0x1c1c01986c70b7a))))) (q (q (q (q (w 0xf543a58015083e 0x5c377801b07a6 0x6e02c8015801a 0xb82011c58f0019) (w 0x84a013c1ff00a2 0x20439d892d0446 0x1d3c29c80270e36 0x143a482fb0046)) (q (w 0x1cf400d874b0006 0x643a180170dde 0x342ce80150e8a 0x154a00ac0150e8a) (w 0x5600a87410032 0xc3401b83f70061 0xf7c020831105f2 0x1c26f88d906fe))) (q (q (w 0x660018015002e 0x7fc020882703a1 0x6e00a8115001a 0x141ec80e30e79) (w 0x3400d80810e7e 0x5408a80170dde 0xe1c3a080030e92 0x7fc020855e800b)) (q (w 0xf5400c873f0102 0x5c37780050e8a 0xea40018749002a 0x1d12002c3870e82) (w 0x40429f88cf011e 0x1439d83870e82 0x29e439e4019802a 0x5408083a90032)))) (q (q (q (w 0x5c002873b0a7e 0x1042ac40058e96 0x14f400a811503fe 0x663a580050e86) (w 0x45400384d70929 0x4200dc0150e96 0x4543a18101106a 0x1400a80170dde)) (q (w 0x463a5801b0032 0x23f401f81250051 0x342c8874f0896 0x45434383c903ee) (w 0x243a281c30e7a 0x1bbc00d80190022 0x1d2c0028743002e 0x249438f4023802a))) (q (q (w 0x4cc0a3813d0dba 0x1d140e1873d0792 0x1bbc00d80190012 0x1d2c0028743002e) (w 0x4b41db4027802a 0xb641e4809d014e 0x8c3a082bb045a 0x243a281f70e7e)) (q (w 0x1d1c00a80050e86 0x4439d81870036 0x1bbc3a580030e92 0x9c0fc8019002e) (w 0x7dc39e873f005e 0x240c387450386 0x1d1c25c80110e76 0x143a180190036)))))) (q (q (q (q (q (w 0x1bbc3a580030e92 0xee2001c015002e 0x112c27a83c70186 0x1cf43a781ad0a86) (w 0x1bbc02e859b0b1a 0x80c0068015002e 0x3944a840058006 0x13d4001800d0932)) (q (w 0x26137844d0e7a 0x243a481e112a1 0x113404e8003001a 0x9bc00280a70e3e) (w 0x23f2004c0170dde 0x162428180e5078e 0x113400482770e9e 0x1404e80a70e3e))) (q (q (w 0x1600b86ef04de 0x392004c06b0005 0x13d44a8828b03c2 0x1c7c22680090e7a) (w 0x1bbc078809d014e 0x14001800d002e 0x260448002800b 0x3a400582bb0e81)) (q (w 0x1743a386bd013a 0x12ec012854f007a 0x1bbc00381870316 0x140018015002e) (w 0x1622005c0090e9e 0x2c3a4850305fe 0xc004874f0896 0x1c7c0a888c08017)))) (q (q (q (w 0xbac53480a7010a 0x84186803d00ba 0x1d240c38025001e 0x78c1bf83c70e82) (w 0x14005873f0246 0x5400b86ef000e 0x2d446640058006 0x16343a7859b0e7a)) (q (w 0x152c0018015001a 0x72a002c0050e76 0x1c7c05384b314d2 0x1cec3a0831102ce) (w 0xdfc1e385c909ea 0x1c39f80770246 0x7400a80170dde 0x112c2cd873d000a))) (q (q (w 0xc006858d0e9e 0x5bc00082b08017 0xac02981c10dba 0x1cf43a7800b005e) (w 0x34002859b0b1a 0xc00a80170dde 0xab40008950800b 0x732005c003001a)) (q (w 0x13404b870708e2 0x153c35e866d0016 0x4cc00b86ef001a 0x540768393000a) (w 0x274072400b8006 0x1f422581e101aa 0xa6c2c687070e9e 0xbc17d800d009a))))) (q (q (q (q (w 0x179c00b86ef00a6 0x54076854f0d8e 0x122008c00b0006 0x7a403389df0672) (w 0x1c7c36e844d070a 0x1bbc38381350282 0x14c01d80050266 0x2c00a801705f6)) (q (w 0x21419e805e8033 0x1c433c836307ea 0x125424b83eb0a1e 0x614039401b823e) (w 0x19e402d83f5033e 0x24ec01c836106da 0x119c15d89730712 0x19b43638605005e))) (q (q (w 0x153c36286570d7a 0x7400d8746803b 0x3400b86ef000e 0x1b1c2f38053000a) (w 0x1cec2a786bd0cda 0xc00a80ed016a 0x5dc00c80110016 0x1cfa005c003001a)) (q (w 0xc006800b032a 0xc4e180050266 0x3bc36e400b801a 0x4d40a0873d0e3e) (w 0xefc07a87070286 0x1bbc002800b0e82 0xc04d8015002e 0x2e2a98005801a)))) (q (q (q (w 0x1d24008c009003d 0x1d040018099096a 0xba40e740198016 0x24c41d5857d071a) (w 0xfa416f8673015e 0xe340e7401b90a2 0x10fc045401d90a2 0xc642e980a301aa)) (q (w 0x164c1c6836d0c1a 0x6341818343003a 0xe3c15c806f0036 0x179c005801505be) (w 0x214435e87d90d8e 0x443a486c50cae 0x1bbc00c854f0d76 0x143a1800d002e))) (q (q (w 0x1dc4e1401b8006 0x26c1e989bc803b 0x2c3a0800705b2 0x3400d873f001e) (w 0x243a7804f0006 0x642a780110e92 0x143a180170dde 0x7439d40098006)) (q (w 0x54006801b0012 0x151453c40098006 0x163439e874f016a 0x5c006873b0b36) (w 0x3e0028003002a 0x5bc00980570075 0x1c7c02a83af0dba 0x46c190837b006a)))))))) (q (q (q (w 0x1bbc08e80010c26 0x2c3a0802d002e 0x1d142cd873d002a 0x342c6874f0b32) (w 0x1b1c2f380018006 0x1d1c00480190a9e 0x143a1800f015e 0x4600180170dde)) (q (w 0x442a085cb0e91 0xc006858d0e9e 0x1d0c00787470012 0x2600b86ef000a) (w 0x2d42a281bb0001 0x166c2c6873d0e9e 0x2642a786c70bce 0x94006800b0e82))) (q (w 0x5c00380150012 0x600180050e86 0x1cec04089d70e91 0x25d4012873f0002) (w 0x2c3a0802d0012 0x1bbc00a80050e86 0x7002e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h41 h44 h58 h59 h64 h81 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885779 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1339 u82 82) u89 89),Z2342,Z3512⟩,⟨Z474,Z1572,Z2541,Z3754⟩,⟨Z694,(R Z1842 u44 44),(R (R Z2830 u53 53) u56 56),Z3937⟩,⟨(R Z906 u17 17),Z2055,Z3253,Z4063⟩⟩,⟨⟨Z150,Z1426,Z2369,Z3568⟩,⟨Z515,Z1643,(R (R Z2618 u49 49) u59 59),Z3791⟩,⟨Z749,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2935 121),Z3963⟩,⟨(R Z1015 u28 28),(R Z2165 u105 105),(R u64 (R Z3290 u56 56) 64),Z4111⟩⟩,⟨⟨(R Z271 u5 5),Z1445,Z2402,Z3635⟩,⟨Z557,Z1729,Z2661,Z3861⟩,⟨Z788,(R u37 Z1960 37),(R u121 Z3036 121),(R u81 Z3996 81)⟩,⟨(R u21 Z1085 21),Z2251,Z3372,Z4133⟩⟩,⟨⟨Z396,Z1538,Z2428,Z3666⟩,⟨Z612,Z1774,(R u120 Z2691 120),Z3907⟩,⟨Z816,Z2011,(R Z3104 u128 128),Z4027⟩,⟨(R Z1206 u56 56),Z2267,Z3434,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2347,Z3519⟩,⟨Z479,Z1586,(R (R Z2565 u49 49) u58 58),Z3761⟩,⟨Z700,Z1853,(R (R Z2858 u87 87) u117 117),Z3943⟩,⟨Z946,(R u57 (R u41 Z2070 41) 57),(R Z3261 u128 128),Z4069⟩⟩,⟨⟨Z158,Z1430,Z2373,Z3574⟩,⟨Z519,Z1653,(R (R Z2642 u83 83) u113 113),Z3813⟩,⟨Z766,(R u37 Z1911 37),(R u121 Z2975 121),Z3970⟩,⟨(R (R Z1038 u82 82) u83 83),Z2170,Z3321,Z4115⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R Z1470 u25 25) u61 61),Z2413,Z3644⟩,⟨Z565,Z1749,(R u120 Z2674 120),Z3866⟩,⟨Z795,(R u37 Z1970 37),(R u121 Z3040 121),(R u81 Z4004 81)⟩,⟨(R u21 Z1132 21),Z2255,Z3384,Z4141⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1547 u86 86) u93 93),(R u64 Z2438 64),Z3690⟩,⟨Z616,(R Z1791 u33 33),Z2770,Z3917⟩,⟨Z820,Z2029,(R (R Z3155 u93 93) u117 117),Z4034⟩,⟨(R u120 Z1228 120),Z2273,Z3445,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1388 u83 83) u89 89),Z2358,Z3545⟩,⟨Z501,(R (R Z1601 u87 87) u93 93),(R (R Z2589 u82 82) u113 113),Z3775⟩,⟨Z719,Z1870,(R u120 Z2898 120),Z3949⟩,⟨Z989,(R u57 (R u41 Z2083 41) 57),(R u64 Z3268 64),Z4076⟩⟩,⟨⟨Z184,Z1435,Z2382,Z3593⟩,⟨Z528,(R Z1657 u128 128),(R (R Z2646 u83 83) u113 113),Z3821⟩,⟨Z775,(R u101 Z1936 101),(R u121 Z2979 121),Z3974⟩,⟨(R u21 Z1046 21),Z2205,Z3325,Z4122⟩⟩,⟨⟨(R Z326 u5 5),Z1507,Z2417,Z3651⟩,⟨(R Z586 u28 28),(R (R Z1760 u66 66) u97 97),(R u120 Z2680 120),Z3879⟩,⟨Z807,(R u101 Z1985 101),Z3087,Z4017⟩,⟨(R u21 Z1144 21),Z2259,Z3399,Z4151⟩⟩,⟨⟨Z459,Z1554,(R u64 Z2451 64),Z3713⟩,⟨Z622,Z1808,(R u120 Z2791 120),Z3922⟩,⟨Z824,(R u120 Z2043 120),(R Z3205 u128 128),Z4042⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2304 101),Z3465,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u83 83) u89 89),Z2365,Z3551⟩,⟨(R (R Z509 u66 66) u73 73),(R Z1627 u28 28),Z2594,Z3783⟩,⟨Z745,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u120 Z2910 120) u128 128),Z3954⟩,⟨Z1001,(R (R Z2143 u44 44) u58 58),(R u64 Z3276 64),Z4104⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1439,Z2391,Z3613⟩,⟨Z538,Z1724,Z2651,Z3854⟩,⟨Z781,(R u101 Z1940 101),(R u121 Z3026 121),(R u81 Z3984 81)⟩,⟨(R u21 Z1078 21),(R Z2219 u105 105),Z3334,Z4126⟩⟩,⟨⟨Z363,Z1517,Z2424,Z3660⟩,⟨(R (R Z591 u28 28) u44 44),Z1765,(R u120 Z2685 120),Z3888⟩,⟨Z811,(R u101 Z1997 101),(R Z3100 u128 128),Z4023⟩,⟨Z1188,Z2263,Z3425,Z1188⟩⟩,⟨⟨Z465,Z1565,(R Z2484 u128 128),Z3746⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R (R Z1817 u67 67) u97 97),Z2806,Z3929⟩,⟨Z898,(R u120 Z2049 120),(R Z3210 u128 128),Z4055⟩,⟨(R (R Z1335 u82 82) u89 89),Z2333,Z3500,(R (R Z1335 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1341,Z2344,Z3514⟩,⟨Z475,Z1575,Z2560,Z3756⟩,⟨Z695,(R Z1843 u44 44),(R u120 Z2837 120),Z3939⟩,⟨Z941,(R u120 Z2056 120),(R Z3258 u128 128),Z4064⟩⟩,⟨⟨Z155,Z1427,Z2370,Z3569⟩,⟨Z516,Z1644,(R Z2619 u59 59),Z3792⟩,⟨Z751,Z1905,(R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121),Z3965⟩,⟨Z1034,(R Z2166 u105 105),Z3317,Z4112⟩⟩,⟨⟨(R Z272 u5 5),Z1446,Z2408,Z3639⟩,⟨(R (R Z559 u67 67) u73 73),Z1731,Z2662,Z3862⟩,⟨Z789,(R u37 Z1961 37),(R u121 Z3037 121),(R u81 Z3998 81)⟩,⟨(R u21 Z1086 21),Z2252,Z3373,Z4134⟩⟩,⟨⟨Z403,Z1539,Z2430,Z3668⟩,⟨Z613,Z1775,(R u120 Z2692 120),Z3908⟩,⟨Z817,Z2016,(R u121 Z3132 121),Z4031⟩,⟨Z1225,Z2268,Z3436,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2348,Z3521⟩,⟨Z484,Z1589,(R Z2567 u58 58),Z3762⟩,⟨Z703,Z1854,(R u120 Z2886 120),Z3944⟩,⟨Z956,(R u57 (R u41 Z2074 41) 57),(R Z3262 u128 128),Z4070⟩⟩,⟨⟨Z159,Z1431,Z2374,Z3577⟩,⟨Z520,(R Z1654 u128 128),(R (R Z2643 u83 83) u113 113),Z3817⟩,⟨Z771,(R u37 Z1915 37),(R u121 Z2976 121),Z3971⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R Z2195 u44 44) u59 59),Z3322,Z4116⟩⟩,⟨⟨Z308,Z1500,Z2414,Z3645⟩,⟨Z566,Z1750,Z2675,Z3868⟩,⟨Z796,(R u37 Z1971 37),(R u121 Z3041 121),(R u81 Z4012 81)⟩,⟨(R u21 Z1133 21),Z2256,Z3385,Z4145⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1550 u86 86) u93 93),(R u64 Z2443 64),Z3691⟩,⟨Z617,Z1796,Z2771,Z3918⟩,⟨Z821,(R Z2034 u56 56),Z3158,Z4035⟩,⟨Z1288,Z2274,Z3456,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1389 u83 83) u89 89),Z2359,Z3546⟩,⟨Z504,(R (R Z1603 u87 87) u93 93),(R (R Z2590 u82 82) u113 113),Z3776⟩,⟨Z723,(R u37 Z1873 37),(R u120 Z2901 120),Z3950⟩,⟨Z990,Z2117,(R u64 Z3270 64),Z4077⟩⟩,⟨⟨Z185,Z1436,Z2386,Z3602⟩,⟨Z529,(R Z1658 u128 128),Z2647,Z3822⟩,⟨Z777,(R u101 Z1937 101),(R u121 Z2980 121),Z3979⟩,⟨(R u21 Z1050 21),Z2213,Z3327,Z4123⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z1512,Z2418,Z3653⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1761 u66 66) u97 97),Z2681,Z3881⟩,⟨Z808,(R u101 Z1986 101),Z3088,Z4018⟩,⟨(R u21 Z1145 21),Z2260,Z3417,Z4152⟩⟩,⟨⟨Z460,Z1558,(R Z2457 u44 44),Z3716⟩,⟨(R Z643 u5 5),(R (R Z1813 u67 67) u97 97),(R u120 Z2793 120),Z3923⟩,⟨Z894,(R u120 Z2045 120),(R Z3206 u128 128),Z4050⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2325 u105 105),Z3467,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1421,Z2366,Z3563⟩,⟨(R (R Z510 u66 66) u73 73),Z1633,Z2613,Z3784⟩,⟨Z746,(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128),Z3959⟩,⟨(R Z1011 u28 28),Z2154,(R u64 Z3277 64),Z4105⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1440,Z2392,Z3619⟩,⟨Z544,Z1726,Z2655,Z3858⟩,⟨Z782,(R u101 Z1941 101),(R u121 Z3027 121),(R u81 Z3986 81)⟩,⟨(R u21 Z1080 21),(R Z2220 u105 105),Z3337,Z4130⟩⟩,⟨⟨Z373,Z1518,Z2425,Z3661⟩,⟨Z595,Z1770,(R u120 Z2686 120),Z3897⟩,⟨Z812,(R u101 Z1998 101),(R Z3101 u128 128),Z4024⟩,⟨Z1193,Z2264,Z3427,Z1193⟩⟩,⟨⟨Z471,Z1566,(R Z2485 u128 128),Z3750⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z1818,Z2823,Z3930⟩,⟨Z899,(R u120 Z2051 120),Z3211,Z4056⟩,⟨(R (R Z1336 u82 82) u89 89),Z2335,Z3505,(R (R Z1336 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1358,Z2345,Z3515⟩,⟨Z476,Z1577,(R (R Z2562 u49 49) u58 58),Z3757⟩,⟨Z696,(R Z1844 u44 44),(R u120 Z2838 120),Z3940⟩,⟨Z944,(R u120 Z2057 120),(R Z3259 u128 128),Z4067⟩⟩,⟨⟨Z156,Z1428,Z2371,Z3570⟩,⟨Z517,Z1646,Z2626,Z3810⟩,⟨Z756,(R u37 Z1906 37),(R u121 Z2973 121),Z3966⟩,⟨(R (R Z1036 u82 82) u83 83),(R Z2167 u105 105),Z3318,Z4113⟩⟩,⟨⟨Z288,(R u21 Z1449 21),Z2409,Z3641⟩,⟨(R (R Z560 u67 67) u73 73),Z1732,Z2663,Z3863⟩,⟨Z790,(R u37 Z1962 37),(R u121 Z3038 121),(R u81 Z4000 81)⟩,⟨(R u21 Z1130 21),Z2253,Z3375,Z4139⟩⟩,⟨⟨Z404,Z1542,Z2434,Z3670⟩,⟨Z614,Z1782,Z2693,Z3911⟩,⟨Z818,Z2020,(R u121 Z3137 121),Z4032⟩,⟨(R u120 Z1226 120),Z2269,Z3437,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u59 59),Z2354,Z3522⟩,⟨Z497,Z1598,Z2579,Z3763⟩,⟨Z704,Z1865,(R u120 Z2888 120),Z3945⟩,⟨(R Z957 u17 17),(R u57 (R u41 Z2076 41) 57),(R u64 Z3265 64),Z4071⟩⟩,⟨⟨Z160,Z1432,Z2375,Z3578⟩,⟨Z521,(R Z1655 u128 128),(R (R Z2644 u83 83) u113 113),Z3818⟩,⟨Z772,(R u101 Z1932 101),(R u121 Z2977 121),Z3972⟩,⟨(R Z1041 u82 82),Z2201,Z3323,Z4117⟩⟩,⟨⟨Z309,Z1501,Z2415,Z3647⟩,⟨Z567,Z1752,(R u120 Z2678 120),Z3875⟩,⟨Z804,(R u37 Z1972 37),Z3052,(R u81 Z4014 81)⟩,⟨(R u21 Z1140 21),Z2257,Z3386,Z4146⟩⟩,⟨⟨(R u41 (R u1 Z415 1) 41),(R (R Z1551 u86 86) u93 93),(R u64 Z2445 64),Z3708⟩,⟨Z619,Z1797,(R (R Z2777 u53 53) u56 56),Z3919⟩,⟨Z822,(R Z2035 u56 56),Z3178,Z4038⟩,⟨Z1305,(R u41 (R u37 Z2287 37) 41),Z3458,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1390 u89 89),Z2361,Z3547⟩,⟨(R (R Z506 u66 66) u73 73),Z1606,(R (R Z2591 u82 82) u113 113),Z3780⟩,⟨Z724,(R u37 Z1875 37),(R (R u120 Z2906 120) u128 128),Z3951⟩,⟨Z992,(R u41 Z2124 41),(R u64 Z3271 64),Z4078⟩⟩,⟨⟨Z187,Z1437,Z2388,Z3609⟩,⟨Z531,Z1712,Z2649,Z3823⟩,⟨Z778,(R u101 Z1938 101),(R u121 Z2981 121),Z3980⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2217 u105 105),Z3328,Z4124⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z1513,Z2420,Z3656⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1762 u66 66) u97 97),Z2682,Z3884⟩,⟨Z809,(R u101 Z1995 101),Z3098,Z4019⟩,⟨Z1182,Z2261,Z3422,Z4153⟩⟩,⟨⟨Z462,Z1559,(R Z2482 u128 128),Z3722⟩,⟨(R Z644 u5 5),(R (R Z1814 u67 67) u97 97),Z2796,Z3924⟩,⟨Z896,(R u120 Z2047 120),(R Z3207 u128 128),Z4053⟩,⟨(R (R Z1314 u28 28) u58 58),Z2329,Z3488,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z141,Z1424,Z2367,Z3564⟩,⟨Z512,Z1638,(R (R Z2615 u49 49) u59 59),Z3786⟩,⟨Z747,(R u101 Z1891 101),(R u121 Z2930 121),Z3960⟩,⟨(R Z1013 u28 28),Z2160,(R u64 Z3280 64),Z4106⟩⟩,⟨⟨Z262,Z1441,Z2399,Z3620⟩,⟨Z545,Z1727,Z2656,Z3859⟩,⟨Z783,Z1958,(R u121 Z3028 121),(R u81 Z3988 81)⟩,⟨(R u21 Z1081 21),(R Z2222 u105 105),Z3339,Z4131⟩⟩,⟨⟨Z375,Z1519,Z2426,Z3663⟩,⟨Z603,Z1771,Z2687,(R u81 Z3899 81)⟩,⟨Z813,(R u101 Z2000 101),Z3102,Z4025⟩,⟨Z1194,Z2265,Z3432,Z1194⟩⟩,⟨⟨Z472,Z1570,(R Z2486 u128 128),Z3752⟩,⟨Z671,Z1822,Z2824,Z3932⟩,⟨Z903,(R u120 Z2053 120),Z3231,Z4057⟩,⟨(R Z1337 u89 89),Z2340,Z3508,(R Z1337 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2346,Z3517⟩,⟨Z478,Z1585,(R (R Z2563 u49 49) u58 58),Z3760⟩,⟨Z697,Z1845,(R u120 Z2840 120),(R u81 Z3942 81)⟩,⟨Z945,(R u57 (R u41 Z2067 41) 57),(R Z3260 u128 128),Z4068⟩⟩,⟨⟨Z157,Z1429,Z2372,Z3572⟩,⟨Z518,Z1649,(R Z2641 u113 113),Z3811⟩,⟨Z758,(R u37 Z1908 37),(R u121 Z2974 121),Z3969⟩,⟨(R (R Z1037 u82 82) u83 83),(R Z2168 u105 105),Z3319,Z4114⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u21 Z1461 21),Z2411,Z3642⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1734 u33 33),Z2667,Z3864⟩,⟨Z794,(R u37 Z1969 37),(R u121 Z3039 121),(R u81 Z4002 81)⟩,⟨(R u21 Z1131 21),Z2254,Z3382,Z4140⟩⟩,⟨⟨Z405,Z1545,Z2435,Z3689⟩,⟨Z615,(R Z1787 u33 33),Z2753,Z3916⟩,⟨Z819,Z2022,(R u121 Z3143 121),Z4033⟩,⟨(R u120 Z1227 120),Z2271,Z3439,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨Z61,Z1373,Z2356,Z3524⟩,⟨Z498,(R (R Z1600 u87 87) u93 93),(R Z2588 u113 113),Z3764⟩,⟨Z709,Z1867,(R u120 Z2897 120),Z3946⟩,⟨(R Z959 u17 17),(R u57 (R u41 Z2080 41) 57),(R u64 Z3267 64),Z4072⟩⟩,⟨⟨Z161,Z1433,Z2380,Z3579⟩,⟨Z522,(R Z1656 u128 128),(R Z2645 u83 83),Z3820⟩,⟨Z773,(R u101 Z1933 101),(R u121 Z2978 121),Z3973⟩,⟨(R u21 Z1044 21),Z2203,Z3324,Z4121⟩⟩,⟨⟨(R Z323 u5 5),Z1506,Z2416,Z3649⟩,⟨Z570,Z1755,(R u120 Z2679 120),Z3876⟩,⟨Z806,(R u37 Z1973 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u81 Z4016 81)⟩,⟨(R u21 Z1142 21),Z2258,Z3390,Z4147⟩⟩,⟨⟨(R u41 (R u1 Z421 1) 41),Z1553,(R u64 Z2449 64),Z3712⟩,⟨Z621,Z1799,(R u120 Z2790 120),(R u81 Z3921 81)⟩,⟨Z823,Z2042,(R (R Z3183 u58 58) u61 61),Z4040⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u37 Z2291 37),Z3460,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1391 u83 83) u89 89),Z2362,Z3548⟩,⟨(R (R Z507 u66 66) u73 73),(R u64 Z1615 64),(R (R Z2592 u82 82) u113 113),Z3782⟩,⟨Z742,(R u37 Z1879 37),(R (R u120 Z2909 120) u128 128),Z3953⟩,⟨Z995,Z2135,(R u64 Z3274 64),Z4103⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1438,Z2389,Z3610⟩,⟨Z532,Z1723,Z2650,Z3830⟩,⟨Z779,(R u101 Z1939 101),(R u121 Z2982 121),(R u81 Z3982 81)⟩,⟨(R u21 Z1077 21),(R Z2218 u105 105),Z3331,Z4125⟩⟩,⟨⟨Z353,Z1516,Z2421,Z3658⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1763 u66 66) u97 97),(R u120 Z2684 120),Z3886⟩,⟨Z810,(R u101 Z1996 101),(R Z3099 u128 128),Z4022⟩,⟨Z1187,Z2262,Z3424,Z4167⟩⟩,⟨⟨Z463,Z1560,Z2483,Z3745⟩,⟨Z648,(R (R Z1815 u67 67) u97 97),(R (R Z2804 u86 86) u117 117),Z3925⟩,⟨Z897,Z2048,(R Z3208 u128 128),Z4054⟩,⟨Z1326,Z2330,Z3491,Z1326⟩⟩⟩,⟨⟨⟨Z149,Z1425,Z2368,Z3566⟩,⟨Z513,Z1640,(R (R Z2616 u49 49) u59 59),Z3789⟩,⟨Z748,(R u101 Z1895 101),(R u121 Z2931 121),(R u81 Z3962 81)⟩,⟨(R Z1014 u28 28),(R Z2164 u105 105),(R u64 Z3283 64),Z4107⟩⟩,⟨⟨(R Z270 u5 5),Z1444,Z2401,Z3632⟩,⟨Z548,Z1728,Z2657,Z3860⟩,⟨Z784,(R u37 Z1959 37),(R u121 Z3029 121),(R u81 Z3994 81)⟩,⟨(R u21 Z1083 21),Z2250,Z3341,Z4132⟩⟩,⟨⟨Z385,Z1524,Z2427,Z3665⟩,⟨Z606,Z1773,(R u120 Z2690 120),Z3903⟩,⟨Z815,Z2009,(R Z3103 u128 128),Z4026⟩,⟨Z1199,Z2266,Z3433,Z1199⟩⟩,⟨⟨Z473,Z1571,(R Z2487 u128 128),Z3753⟩,⟨Z688,(R Z1839 u44 44),(R (R Z2829 u53 53) u56 56),Z3933⟩,⟨(R Z904 u17 17),(R u120 Z2054 120),(R (R Z3237 u59 59) u61 61),Z4058⟩,⟨(R (R Z1338 u82 82) u89 89),Z2341,Z3509,(R (R Z1338 u82 82) u89 89)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
