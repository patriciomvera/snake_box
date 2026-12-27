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
private def s1882347 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 140202833862863) (lf 141838207991812) (lf 141838207991812)) (node (lf 123708011454621) (lf 129757943038128) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 3178765) (lf 106115691323553) (lf 106115691323553)) (node (lf 1531274456545656852) (lf 1835104) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 46731190542357) (lf 130307766132933) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995911824) (lf 991287) (lf 105564995911824) (lf 105564995911824)) (node (lf 118211393167559) (lf 3391829) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709622509781) (lf 116560447045686) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 118209782161559) (lf 57731139051561) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 2072701) (lf 106115288719541) (lf 106115288719541)) (node (lf 1695949) (lf 100065222246416) (lf 1695949) (lf 1695949)) (node (lf 136903761928345) (lf 123158724870216) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 88521357615255) (lf 1941613) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 8523849825) (lf 68723839311901) (lf 68723839311901)) (node (lf 53331750412361) (lf 98966515908636) (lf 53331750412361) (lf 53331750412361)) (node (lf 139103053766813) (lf 126458870415456) (lf 139103053766813) (lf 139103053766813)))) (node (node (node (lf 22541666230281) (lf 1843297) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894308389) (lf 16779215058) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 3522841) (lf 1613893) (lf 1613893)) (node (lf 8117540287063797563540) (lf 2064508) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 99516339658901) (lf 134156258156740) (lf 99516339658901) (lf 99516339658901)) (node (lf 169328347742228) (lf 843863) (lf 169328347742228) (lf 169328347742228)) (node (lf 126457663258823) (lf 3514795) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904298930391) (lf 126456051843126) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1253401) (lf 15638257865) (lf 1253401) (lf 1253401)) (node (lf 136901614297257) (lf 1139548161054703836) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315496973) (lf 1245208) (lf 7315496973) (lf 7315496973)) (node (lf 9224371956933029675162) (lf 139651399532616) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 53328528793625) (lf 138554371768524) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 8523620417) (lf 139101174472861) (lf 139101174472861)) (node (lf 14027432137) (lf 92369580261406) (lf 14027432137) (lf 14027432137)) (node (lf 139103322218701) (lf 126459138850916) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 109962438312073) (lf 1013431976714698912) (lf 109962438312073) (lf 109962438312073)) (node (lf 127555698294953) (lf 16712114357) (lf 127555698294953) (lf 127555698294953)) (node (lf 125908377247941) (lf 3424565) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003002018649834291348) (lf 117659019165736) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 116558702772373) (lf 130857454854342) (lf 116558702772373) (lf 116558702772373)) (node (lf 134152768102548) (lf 136905574121688) (lf 134152768102548) (lf 134152768102548)) (node (lf 12101532530700077023300) (lf 3539301) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 123709622493385) (lf 116561118134336) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1261025489527668744) (lf 16712016101) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288604825) (lf 1139544861982818492) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906611405) (lf 109961363914776) (lf 15906611405) (lf 15906611405)) (node (lf 68725987057749) (lf 136353669906516) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 53330676293657) (lf 139654017630414) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8120967233) (lf 1564735) (lf 1564735)) (node (lf 14430150867) (lf 126454441230366) (lf 14430150867) (lf 14430150867)) (node (lf 139103053717661) (lf 139654889193596) (lf 139103053717661) (lf 139103053717661)))) (node (node (node (lf 7674638256168252850312) (lf 1603340847951945796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450033) (lf 16443416757) (lf 1450033) (lf 1450033)) (node (lf 125358554316997) (lf 3408193) (lf 125358554316997) (lf 125358554316997)) (node (lf 119311441649815) (lf 139649252048936) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 30238650343447) (lf 57731273498697) (lf 30238650343447) (lf 30238650343447)) (node (lf 12752191671) (lf 17114833147) (lf 12752191671) (lf 12752191671)) (node (lf 8560262142083443769540) (lf 3441021) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136903762026649) (lf 138551351017536) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 85837127663781805736230924) (lf 16712016073) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7084382990303170461848) (lf 140204511707326) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16040714439) (lf 138548666662936) (lf 16040714439) (lf 16040714439)) (node (lf 123709890978005) (lf 136353804124246) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 106113677893785) (lf 15906709681) (lf 106113677893785) (lf 106113677893785)) (node (lf 140200551833759) (lf 3326211) (lf 140200551833759) (lf 140200551833759)) (node (lf 1744981) (lf 1572928) (lf 1744981) (lf 1744981)) (lf 140202833862875)))) (node (node (node (node (lf 872488965) (lf 140202833862815) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 2056437) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 3408153) (lf 106115557171361) (lf 106115557171361)) (node (lf 121510599237829) (lf 1867876) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 46732801155093) (lf 134156258181349) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1040487) (lf 1482805) (lf 1482805)) (node (lf 127007486189767) (lf 3473749) (lf 127007486189767) (lf 127007486189767)) (node (lf 119311441764553) (lf 117659958689846) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 118209782210711) (lf 15638257893) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297269) (lf 68726792364093) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794253) (lf 117657408552976) (lf 1794253) (lf 1794253)) (node (lf 8265118743802991411352) (lf 126457259802696) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 105014166282395) (lf 16980484325) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 8523849793) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709085573321) (lf 100066027552796) (lf 123709085573321) (lf 123709085573321)) (node (lf 123709890928845) (lf 136354475212896) (lf 123709890928845) (lf 123709890928845)))) (node (node (node (lf 40133852274697) (lf 123710025212065) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 16980582645) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 3490077) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003002018649834406036) (lf 2080894) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 117108525703317) (lf 1892455) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674136010772) (lf 843831) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 126458200129735) (lf 3391845) (lf 126458200129735) (lf 126458200129735)) (node (lf 123709622509721) (lf 138550679928886) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10330320810210796666888) (lf 15638257833) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614297241) (lf 1139548161054703804) (lf 136901614297241) (lf 136901614297241)) (node (lf 14027432133) (lf 98966247473176) (lf 14027432133) (lf 14027432133)) (node (lf 1810525) (lf 117661971955796) (lf 1810525) (lf 1810525))) (node (node (lf 35736342732825) (lf 17114718439) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 8389599329) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101206733) (lf 100066161770526) (lf 15101206733) (lf 15101206733)) (node (lf 123709890863261) (lf 139653278580836) (lf 123709890863261) (lf 123709890863261)))) (node (node (node (lf 9887797121270329483268) (lf 1013431976446263456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127555698237576) (lf 16980549861) (lf 127555698237576) (lf 127555698237576)) (node (lf 116561924391109) (lf 3473717) (lf 116561924391109) (lf 116561924391109)) (node (lf 1761367) (lf 123156577386536) (lf 1761367) (lf 1761367))) (node (node (lf 116560313385109) (lf 15571148998) (lf 116560313385109) (lf 116560313385109)) (node (lf 134153036538004) (lf 136905574121656) (lf 134153036538004) (lf 134153036538004)) (node (lf 12101532526851584983048) (lf 3482023) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136904298930389) (lf 117660629778496) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 119307280507029) (lf 15638241481) (lf 119307280507029) (lf 119307280507029)) (node (lf 136902151184553) (lf 2089087) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027448519) (lf 123155503644696) (lf 14027448519) (lf 14027448519)) (node (lf 53332555767837) (lf 123159664394326) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 123705863954589) (lf 16040960233) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 1729451534465302624) (lf 106115691372703) (lf 106115691372703)) (node (lf 14698586323) (lf 1376296) (lf 14698586323) (lf 14698586323)) (lf 139103053652125))) (node (node (node (lf 1220629) (lf 1603340847951945764) (lf 1220629) (lf 1220629)) (node (lf 35737416572945) (lf 1040505) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834058006599) (lf 3408201) (lf 47834058006599) (lf 47834058006599)) (node (lf 999917878962176198) (lf 139650057355316) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 47830836387863) (lf 57731273498665) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465954168982) (lf 16980599003) (lf 104465954168982) (lf 104465954168982)) (node (lf 8560262142083443769480) (lf 3539325) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904298930377) (lf 139650862661696) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 103914654638235) (lf 16712016041) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548349) (lf 140204511576254) (lf 1548349) (lf 1548349)) (node (lf 16040845519) (lf 139648178307096) (lf 16040845519) (lf 16040845519)) (node (lf 139103322218715) (lf 138552827412566) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 123705863938201) (lf 130857723298000) (lf 123705863938201) (lf 123705863938201)) (node (lf 139650863194270) (lf 3350935) (lf 139650863194270) (lf 139650863194270)) (node (lf 186923151433796) (lf 1638472) (lf 186923151433796) (lf 186923151433796)) (lf 123710025162959)))) (node (node (node (node (lf 1122313) (lf 140202699579599) (lf 1122313) (lf 1122313)) (node (lf 123708011454609) (lf 2007251) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 3473689) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705007206597) (lf 1884262) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 46732801187861) (lf 129757943210180) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328817643556) (lf 1040471) (lf 169328817643556) (lf 169328817643556)) (node (lf 127008023060679) (lf 3490133) (lf 127008023060679) (lf 127008023060679)) (node (lf 136903762043093) (lf 123157516910646) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 100066162573463) (lf 136904835916005) (lf 100066162573463) (lf 100066162573463)) (node (lf 106115288719513) (lf 1711436585126035516) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794255) (lf 126453501706256) (lf 1794255) (lf 1794255)) (node (lf 14967087323) (lf 136352864600136) (lf 14967087323) (lf 14967087323))) (node (node (lf 1318945) (lf 15906676941) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 8523817057) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101206735) (lf 116558702215196) (lf 15101206735) (lf 15101206735)) (node (lf 139103322218709) (lf 138553498501216) (lf 139103322218709) (lf 139103322218709)))) (node (node (node (lf 40134926082057) (lf 1013431976714764496) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331913224) (lf 16712114405) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 117111747322053) (lf 3408169) (lf 117111747322053) (lf 117111747322053)) (node (lf 9002984002601856041108) (lf 100066832859176) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 117110136348821) (lf 130857454854342) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 712759) (lf 103916265447573) (lf 103916265447573)) (node (lf 126458200178887) (lf 3457381) (lf 126458200178887) (lf 126458200178887)) (node (lf 136903762043081) (lf 139650191573046) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1261025489527685140) (lf 136904835915977) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136902151184565) (lf 1139548161054572732) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832738501) (lf 100065759117336) (lf 14832738501) (lf 14832738501)) (node (lf 53332555817045) (lf 123159530176596) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 53328528777241) (lf 16040911055) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565801316508) (lf 8389599297) (lf 105565801316508) (lf 105565801316508)) (node (lf 15101206729) (lf 117658348077086) (lf 15101206729) (lf 15101206729)) (node (lf 139103322218653) (lf 138553901154406) (lf 139103322218653) (lf 139103322218653)))) (node (node (node (lf 13691388045) (lf 1013430876934635680) (lf 13691388045) (lf 13691388045)) (node (lf 1044936280432255112) (lf 16980549845) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 125358017413317) (lf 3506485) (lf 125358017413317) (lf 125358017413317)) (node (lf 122610110882003) (lf 126455112319016) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 1237015) (lf 15973802182) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 136905573990584) (lf 1499191) (lf 1499191)) (node (lf 12101532530700077006856) (lf 3449251) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 123709622493337) (lf 123158187999296) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 101715631349909) (lf 15638241449) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 140204578693311) (lf 136902151184537) (lf 136902151184537)) (node (lf 14966989007) (lf 126454038577176) (lf 14966989007) (lf 14966989007)) (node (lf 68725987057693) (lf 125358687682646) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 106113677910161) (lf 16040960209) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200686117047) (lf 3162371) (lf 140200686117047) (lf 140200686117047)) (node (lf 14698602707) (lf 1474612) (lf 14698602707) (lf 14698602707)) (lf 8265136760400524181660))) (node (node (node (lf 46732801122323) (lf 1603338648727093284) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460905) (lf 991335) (lf 12953460905) (lf 12953460905)) (node (lf 56630687899719) (lf 3457353) (lf 56630687899719) (lf 56630687899719)) (node (lf 999917878962176150) (lf 105565330604086) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 30238247673863) (lf 57731273269289) (lf 30238247673863) (lf 30238247673863)) (node (lf 12349530262) (lf 17114816731) (lf 12349530262) (lf 12349530262)) (node (lf 8560262142083443753096) (lf 3342721) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 123709622395033) (lf 116561655005256) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 103914654638229) (lf 15638012073) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 140203706269886) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040714383) (lf 1277980) (lf 16040714383) (lf 16040714383)) (node (lf 123709890977949) (lf 139652339056726) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 106113677893777) (lf 130857723101360) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 3514795) (lf 1581121) (lf 1581121)) (node (lf 186923151433748) (lf 1736788) (lf 186923151433748) (lf 186923151433748)) (lf 140202833862871)))) (node (node (node (node (lf 40134925950983) (lf 140202699579551) (lf 40134925950983) (lf 40134925950983)) (node (lf 7084274890716363292816) (lf 2056403) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 869298094524989600) (lf 3490073) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9003002018649834406084) (lf 2031736) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 46732801122309) (lf 134155989721284) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328817643540) (lf 1040439) (lf 169328817643540) (lf 169328817643540)) (node (lf 117661570236615) (lf 3539285) (lf 117661570236615) (lf 117661570236615)) (node (lf 123709622509769) (lf 125356540198966) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 117658348617879) (lf 16712016103) (lf 117658348617879) (lf 117658348617879)) (node (lf 136902151184567) (lf 139104127525053) (lf 136902151184567) (lf 136902151184567)) (node (lf 14631420108) (lf 85772107743256) (lf 14631420108) (lf 14631420108)) (node (lf 14832853203) (lf 138551887888456) (lf 14832853203) (lf 14832853203))) (node (node (lf 35736342749209) (lf 16980484301) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 8523817025) (lf 139101174472885) (lf 139101174472885)) (node (lf 14027448465) (lf 126454307012636) (lf 14027448465) (lf 14027448465)) (node (lf 123709890928797) (lf 139653010145376) (lf 123709890928797) (lf 123709890928797)))) (node (node (node (lf 110512261243017) (lf 1013431976714764448) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 16712114389) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907840344261) (lf 3391797) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003002017000365523092) (lf 116559507521576) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 98966516727957) (lf 15973810407) (lf 98966516727957) (lf 98966516727957)) (node (lf 134153036562613) (lf 136905641238713) (lf 134153036562613) (lf 134153036562613)) (node (lf 1646665) (lf 3506533) (lf 1646665) (lf 1646665)) (node (lf 136903762043033) (lf 109964048269376) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1261025489527685128) (lf 136904835915945) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136901614280873) (lf 1139548160517701820) (lf 136901614280873) (lf 136901614280873)) (node (lf 15906480325) (lf 105563317338136) (lf 15906480325) (lf 15906480325)) (node (lf 53332555767885) (lf 126458065109076) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 53328528744465) (lf 17114718415) (lf 53328528744465) (lf 53328528744465)) (node (lf 138551351550108) (lf 8389402689) (lf 138551351550108) (lf 138551351550108)) (node (lf 15101206673) (lf 125354929586206) (lf 15101206673) (lf 15101206673)) (node (lf 139103053717709) (lf 139653412798566) (lf 139103053717709) (lf 139103053717709)))) (node (node (node (lf 97317584773257) (lf 1876069) (lf 97317584773257) (lf 97317584773257)) (node (lf 7315234829) (lf 16980549813) (lf 7315234829) (lf 7315234829)) (node (lf 125358554284229) (lf 3522869) (lf 125358554284229) (lf 125358554284229)) (node (lf 122610110881943) (lf 138549740404776) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 30238247673875) (lf 1908841) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 136904768684216) (lf 105015777091735) (lf 105015777091735)) (node (lf 119310502125705) (lf 3416479) (lf 119310502125705) (lf 119310502125705)) (node (lf 136903762026697) (lf 126456722931776) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 10604478619) (lf 136904835899593) (lf 10604478619) (lf 10604478619)) (node (lf 136901614182553) (lf 140204511707358) (lf 136901614182553) (lf 136901614182553)) (node (lf 14966972615) (lf 136349643374616) (lf 14966972615) (lf 14966972615)) (node (lf 68725718556701) (lf 126458199326806) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 123708011454623) (lf 15906709713) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117023) (lf 3187075) (lf 140200686117023) (lf 140200686117023)) (node (lf 119861130461395) (lf 1490998) (lf 119861130461395) (lf 119861130461395)) (lf 123710025195735))) (node (node (node (lf 29139004497941) (lf 13134568226422339960868) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 991319) (lf 12953460881) (lf 12953460881)) (node (lf 47833655336967) (lf 3342667) (lf 47833655336967) (lf 47833655336967)) (node (lf 999917878962077846) (lf 109963377180726) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 47832447000599) (lf 66527500738633) (lf 47832447000599) (lf 47832447000599)) (node (lf 12752183446) (lf 139654890217690) (lf 12752183446) (lf 12752183446)) (node (lf 181425459019852) (lf 1179664) (lf 181425459019852) (lf 181425459019852)) (node (lf 136904298930329) (lf 117661166649416) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 8117414157133615890572) (lf 136904835670185) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311925) (lf 8523849849) (lf 68723839311925) (lf 68723839311925)) (node (lf 1712209) (lf 92369446043676) (lf 1712209) (lf 1712209)) (node (lf 139103053766869) (lf 125359358771296) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 123705863938193) (lf 130857454665904) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806208975238779502624) (lf 3547567) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 186922681532436) (lf 1753174) (lf 186922681532436) (lf 186922681532436)) (lf 123710025162911)))))
set_option maxRecDepth 65536 in
private def p1882347 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3a195c3370655 0x29a167c2d10506 0x8140cd42d18046 0xfd614382d687e7) (w 0xb240c382630229 0xfde0b982950576 0x6260c882850311 0xa5416482870315)) (q (w 0xfe615c82c88323 0x4840cf43fb852a 0x7c053419f83f6 0xfe614583f887fb) (w 0xffe0e081bf0781 0xffc1f181bd0789 0xd440dd835287c7 0xb321a8c3e306ae))) (q (q (w 0x5b410643538572 0x39c14b835286af 0x100614582b087c7 0xc42201c28f0561) (w 0x97c15b4311866a 0xc8619b8320866b 0x61a202c28b0569 0xae41654407821a)) (q (w 0x102e12c82b68813 0xc2a206c16d0429 0x39c16642fd85fa 0xa5c166430b852e) (w 0xcdc187440f81d6 0x7cc13382ce8823 0xc9419483148827 0x105e0bf80a9082b)))) (q (q (q (w 0x106619683330645 0xc9220dc21d02fe 0x33c159441d8652 0x72615d81c8883f) (w 0x103a210c25d0125 0x564138440f83da 0x10960a7827a8847 0xdda02cc1d500b1)) (q (w 0x3a40834427817a 0xc4419c407980f2 0xc4615c82d6820f 0xbe219cc0890439) (w 0xaec14442f985f6 0x74c012817c85f7 0xa3c0d282b08853 0x10b6134827a8857))) (q (q (w 0x5ea184c2ff0611 0x841b0442f8216 0x107e148841e86c3 0xc5a1ccc2e10731) (w 0x30c05842ff85fe 0x10c60068132862f 0xc0a219c2630445 0xc72187c30f066e)) (q (w 0xd82182c3050666 0xc14028431d8046 0xcde06180ba860b 0x21b0c3210605) (w 0xaca17ac2f705ea 0xd8402642f78186 0xae416c443582fa 0x10de01d836a85b3))))) (q (q (q (q (w 0x2a221cc1b7024d 0x10e221dc051061e 0x10e614782b10856 0x10f6194832f043d) (w 0xbda21fc1b90805 0x53c11142f78522 0x75c0be4441844e 0x111612882b28887)) (q (w 0xad2223c1a90569 0x112e14784498366 0x111a226c2470565 0x7f416d444f8522) (w 0x80c16d445181ea 0x4f60b6813c88a7 0xada22ac1bb0815 0x7fc1094457848e))) (q (q (w 0x1166020842683ff 0x116e0b281fb0425 0xcb2192c43d0649 0x3d405c432d8666) (w 0x10f613582d68667 0x1176129816d04fd 0x2ea000c2f90001 0x7f40ce40bb81f6)) (q (w 0x116605a845885f3 0x110a22fc1e50315 0xc940bd4443804a 0x67e0d3819e864b) (w 0x8a218bc291062d 0xc7c09f42298526 0xc1e1948306827f 0x2a218fc14307ed)))) (q (q (q (w 0x22410f40a98112 0x29604480a4843f 0x97409d43298822 0x59410643f782da) (w 0x9ac11744618402 0xc4c196821a88c7 0xc16182813488cb 0x1441b0c3610301)) (q (w 0x29a0e9c1d30042 0x69415a44678822 0xae416d4469851e 0xc0c190817c88d7) (w 0x11be01c843488db 0x11c614b802d0165 0x101a239c12107e5 0x3e4235440783de))) (q (q (w 0x11d607380ae88d7 0x3041c48477852e 0xb6613582d888f3 0x8ca23dc2eb0711) (w 0x30423b447d824a 0x924092822c88ef 0x3ac238422d84d6 0x11fe172838a88e3)) (q (w 0xde223cc47906ed 0xbc41bc448180e2 0x11e615084788907 0x11e2242c2a106ed) (w 0x51a23cc48305d6 0x544204448382a2 0x11e623c8386890f 0x452244c00d06f5)))))) (q (q (q (q (q (w 0x62e0c5818d029a 0x9cc20480eb06b9 0xdf2245c3890622 0x122a246c0c308d2) (w 0x2e2245c1d305de 0xbdc24580fb0186 0xe0c148848d0216 0x10e021842681f7)) (q (w 0x11e41bb80c301f6 0x122e17483ac81f7 0xde424480fb06f5 0xcdc16a828881f7) (w 0xa4415a8195032e 0x65c05d41958186 0x6540618291056a 0x3ec1bb80c30086))) (q (q (w 0x91c231404388f2 0xe2c07dc3850177 0x11e417482ab032b 0x104a021c04306f2) (w 0xc1c02540eb81d6 0xa4406680ae8097 0xb56072835c832f 0xdf408581d3032e)) (q (w 0xe0c0668469001a 0x10e23c804306f6 0xd720cbc2d5015d 0x1b40cb402d805a) (w 0xa440218481019a 0x46409c404388f2 0x74e12c82b0832f 0x11e402181ad0522)))) (q (q (q (w 0xb56137842c8087 0x7be13381ef07f5 0x70a021c04306fd 0x53c08a433784b2) (w 0xcbc20e817a87f7 0xcbe0b1821282f7 0x632234c1570259 0x82c1664479851e)) (q (w 0x5de0bb82888417 0x622240c1bf0809 0x98c164418983ca 0x42c19244898526) (w 0x9ce13982d6864b 0xaca16bc28d0889 0xa3c0e14445848a 0xaca246c2b3056e))) (q (q (w 0x42c20d448f8516 0x12460f282ce8837 0x602249c16d0501 0x58c10644958216) (w 0x5b4109416383f6 0x13224cc1a7092f 0x20c107436186c2 0x127620a80a68937)) (q (w 0x127e0b681a70419 0xb72250c16f0421 0xb3a251c26f0402 0x3a416644a581d2) (w 0x12a614a845e894f 0xad2255c2ff0661 0xac2256c1b9051e 0x91415844af848e))))) (q (q (q (q (w 0x12ce12882b08963 0x85225ac1a90561 0x99c08a44b782d6 0xa5420344b984c6) (w 0xd4a203c1710346 0x7f424c44bb8396 0x84610182108933 0x5fa0e4c1f70391)) (q (w 0x96c15b44bd893a 0x1306126847c897f 0x130e14880cd0565 0x672262c1290335) (w 0xae422844c782ea 0x13260e0833488a3 0x132e0f28295030d 0xfa2266c247091d))) (q (q (w 0xb52267c3d50552 0x100a16ac14102ca 0x32419a44038366 0x74013800089a3) (w 0x76c0ba81c889a7 0x135612384c28393 0x14226bc10b0439 0x99c20444d98012)) (q (w 0x13760a7811289b7 0x49a26fc1d102f9 0x74a270c22f02b2 0x32415944e3836e) (w 0x139e0dd82b089cb 0x10ba0dec1bd0819 0xa1c0c7440d8832 0x5560aa82148833)))) (q (q (q (w 0x10be0b681b10429 0x1012274c25b0855 0x68422f44eb81aa 0x104a22fc171052a) (w 0xa2c204441381d2 0x77e0ef831e89db 0x10ca0b1c1a702c5 0x4fa18fc251051a)) (q (w 0x2aa09fc1cd039e 0x72c06d817d082a 0xb3a0e6c2c90596 0x96c27241cf829e) (w 0x5b40d8820c8597 0x13be16f838a882b 0x13c614d82a10759 0x13ce17582e507e1))) (q (q (w 0x83a27ac2df07cd 0x684265415582aa 0xec033804e89ef 0x13e60af8280809f) (w 0x4c227dc1a90809 0x73a08dc1610236 0x6ac10a4131829a 0x90c11741618106)) (q (w 0x13f6044808c839f 0x13da262c1710989 0xa407744f782e2 0x5fa014c0af0162) (w 0x8c23340ef8216 0x13fe149822282ff 0xde2101c20308d5 0x98c114446b85ce))))))) (q (q (q (q (q (q (w 0x9240b681388453 0x140e0fc81468a03 0xdba282c2df0711 0xe9c1ef83eb0406) (w 0xd8c074839c86df 0x2fc07a837887bf 0x73e13581ce817f 0x3d416d4507870a)) (q (w 0x47c00381328a13 0xe2c2838382800f 0xe22099c2df023f 0x941a5450785da) (w 0xd2218ec31d068e 0x97424943478046 0x142e02380bc8697 0x9fa286c07706d5))) (q (q (w 0xe9212ec16d04ba 0xc5c1c3450d8a1a 0x1384119431786ea 0xcd2287c24f09c3) (w 0x93c15945118376 0x14560b782148a27 0x12fa118c26d0461 0x5ec10e4517837e)) (q (w 0x89c26e822282f7 0x3de07b82da843b 0xe1a03fc07f0941 0x96c20f44a1853e) (w 0x146615483ec89bb 0x13761ba84dd0941 0xde228dc2e307cd 0x147e1c5851d85c6)))) (q (q (q (w 0x114a28bc0d70a2d 0xddc16580f90506 0x125a290c4a1055a 0x148428f44978376) (w 0x2ec15483548a43 0xd5628f84a10a2e 0x12f2291c0670099 0x8c0c984cf0216)) (q (w 0xaa41e144bd81be 0xeda25ec4dd097a 0x2ec25e84cf8552 0xb2c064828d0a22) (w 0xb2e1aa84a10a3e 0x19c02684670605 0x37c156836b0076 0xab41ce40678046))) (q (q (w 0xd54165806706d7 0xe2a033c4dd0a42 0xfc21a42cb85c6 0x19e033838886ab) (w 0x119e15482ad0751 0xf8225ec2a907dd 0x4bc28782a905de 0xd4226ec4a10326)) (q (w 0xadc14f84dd05de 0x137625080c904b6 0xd3c264850f099d 0x324033819309ba) (w 0x96c24644dd8942 0x3240c9812f091b 0x24a28fc0490942 0xf84290c233026e))))) (q (q (q (q (w 0xf0412f83350552 0xbbc25080c90a3e 0x143c29082b6866b 0xcd415483b7049e) (w 0x12840c980c909ba 0x35c264433580ce 0xbbc05d851a81af 0xe921dbc4a108ce)) (q (w 0x19c1db44c9855a 0x2ec1dd43b7866a 0xedc1b543bb85c2 0x143c28c4335866a) (w 0xcd4250819301ae 0xeaa06bc33506b2 0x2ec1f84359855a 0xeac064848c86d7))) (q (q (w 0x12840c9812f055a 0x35c024833500ce 0xaa429083ec80cf 0xf1c12f80c909a2) (w 0xd64250833500ce 0x2ec1d64067866a 0x98427c40d78752 0xd6605d838a866b)) (q (w 0x96c048c09d0121 0x128403383b781a6 0x96c272837680cf 0x19c25083f18516) (w 0x123606482b480cf 0xd6a26ec03b0a45 0xa941c5435b8a2e 0x19e156806689cb)))) (q (q (q (w 0x144c27cc2a90709 0x34c1bc450f8516 0x704205450f8a1e 0x6fe0df83488a33) (w 0x105e044810b082d 0x106a0e0c1c106f5 0x9141d3441b8112 0x9441f4451f8752)) (q (w 0x7042754521848e 0xacc12384bc8383 0x87a291c0d50516 0xd4c13081cb081a) (w 0xd72206c10b0812 0x2ec1ca452581d2 0x149c20685208a4f 0xa2c15985250516))) (q (q (w 0x9e403c440d81aa 0xae40f0817680f3 0xaa4206417786a6 0x143c01281c10a46) (w 0x7d40e2827283c3 0xa2c20484db06a6 0xacc20480790572 0x1e606a84810516)) (q (w 0x35420d82d70705 0x143c0f081c106e6 0x7061bc82a50692 0x39c0f0c2a50735) (w 0xa2c05781e084e7 0x7041a480d504e6 0x1e60bc807883c3 0x1e4073c0e706e9)))))) (q (q (q (q (q (w 0xde40e081e10692 0x706156837680f3 0x78614582b3018e 0x2a2139c4110151) (w 0x136213cc32705fe 0xcdc159406f80de 0xad21cdc0c7056a 0xcde06684c3066e)) (q (w 0xf0a126c24d09cd 0x11d2206c39f0556 0x3cc05c441b819a 0x72c1ef835281e7) (w 0xe9c13c842902fa 0x5e4156839b075a 0xa94024828b0326 0x9e603c80230412))) (q (q (w 0xad415982570385 0x5e413c81c1018e 0x824024828b0326 0x70e287837300f2) (w 0xa2c0bc833706e9 0x1e410481930092 0x6ec15a41c38386 0xeb420b80c70792)) (q (w 0xdda13cc3e707d6 0x105c1cf4337818e 0xccc1d283a70376 0xa2c13c8337056a) (w 0xaa428f42798046 0xe2c19b82b30666 0xa2c1568279042e 0x1e60e182a500f2)))) (q (q (q (w 0x70e145841b06e9 0xde4287837300f2 0x9e617f80aa80f3 0x78212bc25709cd) (w 0xe3203cc079046e 0x1e41bc41e1855a 0xa4c21940798942 0x98c1218222866f)) (q (w 0x3c04942238526 0x3e1a480d106f6 0xee01f803b0a19 0x8c2049c30f0155) (w 0xba403c40d18246 0xe1c12683810247 0x8bc135838a8463 0x8c61bd8231049b))) (q (q (w 0x8c412382490789 0x8c414583868463 0x5de14581768463 0x136c0fa81c70511) (w 0x12f415c82cd02ee 0x824145819302f2 0x71e12c837a82ef 0x7d61e481bb07cd)) (q (w 0xbfc26e80a906dd 0x72c0be83270612 0x8c0fa82b9059a 0xa2c05a82b106a2) (w 0xffc06c417d80f2 0x5dc0be848f0562 0x8c403c80fd038e 0x1e615283750516))))) (q (q (q (q (w 0x5de16383470399 0xcc417f83470155 0x9841c2823b0436 0xb220bec08901b6) (w 0xae425e417782ee 0xe0c044817d02ee 0x71c14582b30196 0x5f611d821a82ef)) (q (w 0xa9403c823102ed 0xe1c1ba823108ce 0x1e61b98387063e 0xc920bbc4170705) (w 0x12f20e3c2410112 0x9841c181c70976 0x102425e41cd8516 0x7d6145824d039a))) (q (q (w 0x1c000813f02f5 0x42c194831b0236 0x7401382410112 0x60bb80db0706) (w 0x91c25e81cd09d9 0xdd4091800103ea 0x72c0e3400180f2 0xae427682cd04c2)) (q (w 0xbca00ec4e50516 0x1c269833d0582 0x7406d83290636 0x90420b80010216) (w 0xdd41c182a500f2 0x61c38373063e 0x9e2003c0cb0569 0xa2c26d401d81b6)))) (q (q (q (w 0x1e612480d0804f 0xce2068c28d0961 0xa3412b411b8476 0x4fe0d284c48247) (w 0xc5c21380530a15 0x101405c80f9016a 0x64c25e80c30146 0x60e083590002)) (q (w 0x2029c28b03a5 0xe1c15683f1054a 0xd24010835c8003 0x614f80008173) (w 0x8ca07cc2f10701 0xe1c1be80790872 0x22421d40798492 0x7c42524177801a))) (q (q (w 0xd740f8837c82f7 0x7360698512838f 0x142a0fac14b0229 0xfc21b40f381e6) (w 0x77c0b58146807f 0x6f4104c21502aa 0x132a0dec1b503ca 0xa741c2421b822a)) (q (w 0x9240ab81268463 0x13aa11ac24d046a 0x5cc144424d8372 0x7bc15c8295028e) (w 0x64c11a84f882e7 0x5cc137831105a6 0x7be139830282e7 0x6e414a800706ed)))))))) (q (q (q (q (q (q (q (w 0x8d615583848373 0xab41bb80c701e5 0x936250824d0326 0xde212bc48b0739) (w 0x5cc1c5827985d2 0x24c0284173849a 0x37606e801f0127 0x7c614a81f1094d)) (q (w 0x87a048c0d30121 0xa1c130818f0212 0xca406d8491059a 0x79414a82730036) (w 0x10bc104418f8656 0x61a081c1e50206 0x5cc1c04209850e 0x6d4041821482e7))) (q (q (w 0x1ac04480dc836b 0x87e06382b481bb 0xb3413382870435 0xa54081824d8922) (w 0x12bc267410383ca 0x12840b981b3052a 0x5cc0d9844b0206 0x2b412642738942)) (q (w 0x6441fd81888527 0x3640de80550313 0x3f422581e5016a 0xcb408d40558366) (w 0x46e0c383130212 0x5cc02a81b90691 0x62202ac2730942 0x6460d9818983ca)))) (q (q (q (w 0xcc4143801d0415 0x5f410d820d042a 0xa54130826704ee 0x2aa00ec08903ca) (w 0xb2406d82870236 0x64400d801d0922 0x79415883730112 0xd1200ec2950366)) (q (w 0xdc404d80730a2a 0xc341b3804f011a 0x2240c780dd0606 0x741e18395001a) (w 0xa540d984af03ca 0x5cc139805506ea 0xa54149401d8942 0x112c00e818903ca))) (q (q (w 0xe0c25081730366 0x6cc14a82b104b6 0x100a00ec4a102e6 0x5cc00e804f84a2) (w 0x8dc201401d8942 0x138c2508173003a 0x41be84a1052a 0xa5410482cc803b)) (q (w 0x1ce08e843080ab 0x7f415b80b705b5 0xa3c271408d8352 0x5c40d0819a8137) (w 0x2de142819a8157 0xada06ec0230099 0x524009411b818e 0x9b40cc81268027))))) (q (q (q (q (w 0x2f61178233017a 0x75c05381070589 0x110a053c0e3004a 0x77a012c025093a) (w 0x76c1ab410782da 0x52608383d0823b 0xf640e48061098d 0x83c10681490002)) (q (w 0x9dc200414983b6 0xaec0ed828b0592 0x76c106814902e7 0xa6c22983dc8293) (w 0x740308063098e 0xaec0ed820f0292 0x1840e4837e80c3 0x15c0e44061803a))) (q (q (w 0x1ec0a4c06100c7 0xf5a0bec1db041e 0xb9c1ee843d053a 0xaec24d817d0766) (w 0x4a20bec00103b6 0x9dc13a819b045e 0x5d40e4805b059e 0x76c106820f028a)) (q (w 0x626000837e80b7 0x184107808700b6 0x8340b7817d023a 0x5f41a4418f83b6) (w 0x83c04081488323 0x42c182414983b6 0xf541df800b047e 0xc740c881490686)))) (q (q (q (w 0x5bc0c7830b0102 0x83c03282bb0912 0x40ed820d02be 0x21a08ec11d02fa) (w 0x834107816f0292 0x16e02d806103b6 0x83402d817307b1 0x5b408e800103b6)) (q (w 0xf5a043c1db041a 0x12bc1d181498556 0x18c1ec828b000e 0x408e808700f6) (w 0x1e03081db041e 0x72402d807b00ad 0x16e03081db041e 0x41c030c01d0795))) (q (q (w 0x16c00381db041a 0x1e0ed820d02da 0xe2a02dc01d06fd 0x1ee10180638536) (w 0x72403b808100ad 0x17c03f8014810f 0xcc03d805701d2 0x76c1858143070e)) (q (w 0x6ac0d481c90576 0x21c0fb80070342 0xce0fc8508802b 0x12a200ac01500b5) (w 0x15e0b881a1005e 0x2040988155028d 0x13dc02b81e501d2 0x17e1bf837d0342)))))) (q (q (q (q (q (w 0x17a03dc0c7088d 0x5600e801508ee 0x2a202fc10b0431 0x62400a407f88ca) (w 0xe1c145807a802b 0x1144031407b802a 0xcba00ac07b002a 0xdfa031c1a703f6)) (q (w 0x54062801d08b2 0x1ee0a98128802b 0x21e0f4816b02c1 0x51a003c1f7000d) (w 0x116c0d58007010e 0xff2003c1ab0106 0xb9c1c5408381c6 0x41e0d484be810f))) (q (q (w 0x89a08ec47d06fd 0x51a0a1c251051a 0x394018415383ba 0x39617183888063) (w 0xa4401441558802 0xddc26082348053 0x135a0afc5190196 0x224052837d0956)) (q (w 0xdcc1c184ad0476 0x37c25f82d701f6 0x1014014838906ea 0x57c1bd81af06f2) (w 0xddc15580fa8053 0x109a014c0290196 0xddc02083770196 0xa6014838b054e)))) (q (q (q (w 0xdfa020c2ab06ed 0x57e01480a58552 0x39203cc0790709 0x49c03c81618002) (w 0xe2c119822f04da 0x57c1c280fb048e 0xe1c014837f06f2 0xa2203cc3490053)) (q (w 0x54a093c171052a 0x74283415383d6 0x5ae1bc837f02bf 0xc42093c2b9024d) (w 0xe2c28380f903fa 0x3e61bc816b08d6 0x3e4135808706f1 0x92408e40f9870a))) (q (q (w 0xe2c0938388823b 0xdf40b5c2e705da 0x3e20b7c37906fe 0xe2203cc079053a) (w 0x35428c40f9803a 0x1164052417386f6 0xddc1a48079018a 0xb941c340a58556)) (q (w 0x63e14f837e82fb 0x11620c8c29d070d 0xb405940c5818a 0x51415f402d86ea) (w 0x2ce0b8813f0512 0xdd209fc023082d 0x34c2884145852e 0x2cc0fb82be8333))))) (q (q (q (q (w 0x7fa059c1710512 0x66c022807b00ee 0x3840164045833a 0x51a016c0db01be) (w 0xb72070c1e303b2 0x4a4022815901ea 0x6a40cd404583fa 0x6760d2847882b3)) (q (w 0x61a0acc1fd02b1 0x61a0d5c28f03ce 0x38c0124187836e 0x6e606784be804b) (w 0x24a0dec28f095d 0xb5a038c07101be 0x5c40ce4093818e 0x7260f184b6833b))) (q (q (w 0x14020ecc1f7098d 0x6b402941db824a 0xa1404682f880a7 0x4a2046c4b50506) (w 0xabc05b843d05aa 0x2de25a828d0506 0x6a40eec28d0965 0x7a6138827a83bf)) (q (w 0xfca0f5c28d0889 0x81418841f987ea 0xa3c0c341ff84de 0x80e2778386830f) (w 0xbea102c2df070d 0x3d4242417582ea 0x82614c837481eb 0x7e2016c02d01be)))) (q (q (q (w 0x8340a9826f0242 0x4860b681fd034e 0x54e131825309fd 0xe141c081fd0879) (w 0x741bf829d05e2 0xde428381f98572 0x3e00780788417 0x12ba0e6c28b0399)) (q (w 0x25c00942198516 0xa60b780288027 0xca04bc0cd089d 0x6cc0d54033857a) (w 0x6ae0d381da82df 0x2ca039c23d00e5 0x11409540b3851e 0x4ae0008388808b))) (q (q (w 0x100a0edc4250859 0x96425a421b84b6 0x2360d4808c845f 0x13f211ac25b0969) (w 0x79c107423b8482 0x4e40a68196841f 0x9fc11082688273 0xc84077422184fa)) (q (w 0x3403580510606 0x3be177838880d7 0x54409e808f0695 0x10640f8423d829a) (w 0x741df423f852a 0x9260d680f28483 0x2c420581b70061 0xa44066837b015e))))))) (q (q (q (q (q (q (w 0x2be0b9803186ea 0xdda058c2590121 0x6b41bf82ad01e6 0xaa408f40f38816) (w 0x8c1b980a9054a 0x8c26f832705fe 0xe22129c0b106fe 0x94e1be82530312)) (q (w 0x94a131c01d0755 0xeb2129c0af0136 0x31c020426b8556 0x107426f427381e6) (w 0xfb401180a9062a 0x14c13983cf07d2 0x6b426081dd0856 0x81c07b41dd84b2))) (q (q (w 0x8c034846e81ef 0x3dc1cc406983a2 0xe3c1cb806906d2 0xa0c0ee838d00d3) (w 0x6b4029842b0562 0x2c407980c704a6 0xdec057817304b2 0x87c257840c815f)) (q (w 0xf2a058c3bd051e 0xac414783cf0982 0x5cc057834881e7 0x2ec15683dc815f) (w 0x48c09c849708d2 0x3de12c816d042a 0x4940fe826b07dd 0x854091813901ee)))) (q (q (q (w 0x96405a816d092e 0x2ec15583e0816b 0xe0205ac0b507ce 0x2d61bd80b50376) (w 0x5e41e081b30161 0x2d404d80af016a 0x31c19940b1815e 0x31c22a40b586ee)) (q (w 0xdec05a83e7075a 0xdfa058c0af0162 0x120c0f440b5854a 0x71405a80630982) (w 0x6ec0b68497042a 0x2bc1c0825905a6 0x622031c37b0162 0x26c03040af80a6))) (q (q (w 0xe42030c053015e 0x1d41a040af83c2 0x10d4184803f00de 0xab40e884df064e) (w 0xdf401fc0650046 0x24c264809b0126 0x8c23640b18246 0xd0c03a836c81ef)) (q (w 0x3dc026806f0072 0xf2c1e9802303a2 0xe2405780b10746 0x26c09182b1035a) (w 0x24c146825900ca 0x2c6031837b00c2 0xf5c15380bb07b9 0xab407bc3a30556))))) (q (q (q (q (w 0x2040eb83628273 0xfc01d83a5086a 0x3dc09c83a10046 0xdec03080650712) (w 0x1041d4403b80c6 0xd1403a8370807f 0xc1c06e806f0072 0xfa401180a9062a)) (q (w 0x64c032804101e6 0x1d60d682590982 0xc5401c80090095 0x2140548371068a) (w 0xfa41f0802300ee 0x1d4155806501e6 0x6b412c84c10326 0xdec01d84c1007e))) (q (q (w 0x1a2004c0b100c6 0x6b412c82b10506 0xd7c13080a68073 0xe41c980810926) (w 0x9640d6840b020a 0xe340578397071e 0x18c1bd80610012 0x31c124811a8013)) (q (w 0x5cc1bd82590012 0x964048837b0136 0xc40b9834906f6 0x204107400982e6) (w 0xe606083748063 0xe2201dc15104d1 0x7640a3403f89de 0x1860fe84ee8097)))) (q (q (q (w 0x64c031c11d0461 0x1d61bd818f00d3 0xee2042c00108f5 0x7ac06383bb063e) (w 0xc7c1b5409b86ee 0x26e04d82ef05d2 0x1382053c51b0769 0x9140dd80a98352)) (q (w 0xe2405d8093014e 0x26c1bb80d1063e 0x6cc147821e8137 0x10e0218374814f) (w 0xd3406c813f0011 0x3341c683750116 0x4fc1bd408b81a6 0xe0c1b9837d0692))) (q (q (w 0x26c11980b5024a 0xbdc1ba83590806 0x2be06480cb048e 0x2bc22b84550151) (w 0x2a61c0824706ee 0x2a2057c51d0711 0x2c611580d705c2 0x2ec12b40b584c6)) (q (w 0x26c05483a70116 0xe840d78247091e 0x86405a83a3034a 0x1082045c0b10756) (w 0xadc11980bd026e 0x2c6123808b0192 0x2ec05ac2e10715 0xe24054c0a9017b)))))) (q (q (q (q (q (w 0x4fc1b940c18516 0x2c403c83830197 0xdd4060844d018e 0x26c123808b05ee) (w 0x30425781a506fa 0x9041e3408b86f6 0x91c04584e08137 0x6b402d83888117)) (q (w 0x2a406084af0116 0x2a614884ae8117 0xdd2058c2450439 0x4bc00440c1883e) (w 0x3360d284ae818f 0xe2206bc0bb0595 0x93c04840d9817a 0x37626683888123))) (q (q (w 0x6fc1a480d508ad 0xe22079c0790702 0x2a41ba40f781ae 0x2ec05a83b88153) (w 0x362082c1af0432 0x3cc08283b30002 0x36421f83b081b3 0x35406e40d9848e)) (q (w 0x2f407940d581b2 0x1e205ec34901aa 0x1aa05ec0bd01fa 0x35c1bc40218042) (w 0xdfc0d4838080d7 0x2a40358389003a 0xdd2035c37509aa 0x9e403540a989aa)))) (q (q (q (w 0xf4a035c3590152 0x74160809b0376 0x2417483ae8137 0x6a40d683c106b2) (w 0xba400483b28153 0x741ac80a90136 0x16c0d2837c8137 0x32c11183828153)) (q (w 0x1ac05e80a90136 0x9e41c0409b839a 0x65402d81a90136 0xe2404dc2190456) (w 0x32e04d80f68153 0x22c06582ad0765 0xeba063c0c70982 0xbbc009800b0012))) (q (q (w 0xc17a8301058a 0x13402c8037007a 0xc1c17e833b00a2 0x38c0ea831505fe) (w 0x7c063808b0106 0xe05e806d00d6 0x26c1c4802506f9 0x4e0de800b80d6)) (q (w 0x4c0d981a507a5 0xc1ed40138016 0xa3c06680130136 0xa3c06640038016) (w 0x2ec05a80a88017 0x1ac09f83828027 0x2440048373017a 0x5e406380b0804b))))) (q (q (q (q (w 0x342012c025051a 0xf3201bc3810352 0x852005c0250016 0x5c40f3816f03ea) (w 0x2041be81a9018e 0xf40de8364807b 0x9401b800b0352 0x2c04d80ae8017)) (q (w 0xdfc001801306b2 0x2e04c823a8007 0xc0c980c709c1 0x241bc4003848e) (w 0x26401d84928027 0xb6c03280f101fe 0x37c1608497041a 0x5b4091841f06ea))) (q (q (w 0x960dd82b10506 0x2da01bc1fd0291 0xdc01283bf0352 0x37c16884110632) (w 0xab400182c10026 0xefa009c41f06ea 0xa2c20084b50376 0xe24009837c804b)) (q (w 0xddc20182ad004a 0xefa007c00f0192 0x41c28883bd00ce 0x3e12d8403001e) (w 0x1002009c0cf06e9 0x972012c1bb04b6 0x11a41fb808f04e2 0x12d422a800f0006)))) (q (q (q (w 0x117201bc1bb04b6 0x56c0cb83f7011e 0xee0b6814102ae 0x96c0dd8455006e) (w 0x65c211842c806f 0x23c09e403d82da 0x9c40b6827f03b6 0xc01d8037051a)) (q (w 0x9422a81bb04b6 0x55201bc21b001e 0xebc00783c904b6 0xefa01dc0370012) (w 0xef401d81a902c2 0xdc1e483af0436 0xd3a01bc00f0012 0x6ec0cc81550a2e))) (q (q (w 0x3c1ad837b04be 0x127c11e803c8077 0xc25f805303be 0xdd2026c1bb04be) (w 0x3c1c540518372 0xf411e820c80b3 0x97c00184bf02da 0x39402c403d8376)) (q (w 0xeca012c37b004a 0x77c1ce81cb06aa 0xf42688065041a 0x94200849702da) (w 0x97c01b800f0046 0xec1bd81bb0332 0x961bd81bb00a2 0x6641d882e301f1))))))))) (q (q (q (q (q (q (q (w 0xec02683ca8077 0xdec01b800f004a 0x66428e400f80b2 0x1052012c37b00b2) (w 0x3c012838903ca 0x40a007c37b006e 0x2409781b3063e 0xa0c143818c804b)) (q (w 0x460088018806f 0xba00cc0c306e9 0x2b41ba402f8146 0xf614883748077) (w 0xdd2026c0a301d9 0xf8c1ba405181d6 0x19e207837480b3 0x15a035c47106e9))) (q (q (w 0x25c1ba40578146 0x5c40d184728103 0x22e0fb84148107 0x8ba047c1fd0829) (w 0x22c0a34091851e 0x101c01f408b82c6 0x5c40c38387011e 0x141201fc08b021a)) (q (w 0xe2c1c3803f03ca 0xfc07080830122 0x124425c84f6807f 0x2141c04083807e) (w 0x13cc27a83e4810b 0x23e00e847a8117 0xa1c0cd807b0419 0x246161818080f7)))) (q (q (q (w 0xdcc06984fb06fd 0xd241c18001027e 0x13ec0ef802506fa 0x16c00383870012) (w 0x20c02d40078542 0x961be800701ce 0xa840038081070d 0x6012800106fe)) (q (w 0x1e14a81e50499 0xdca012c23900bd 0x2941c2405f812a 0x39c24380588103) (w 0x2741b94059828a 0x25600180808107 0x25204bc25b06e5 0x3141bb40998092))) (q (q (w 0x82400c84488137 0x28e1508386813b 0x2960fb81fb028d 0x5c40a0812902b1) (w 0x77c08b81150166 0x85c09940a98006 0x2be156837e815b 0x12e0d3819f0095)) (q (w 0x76c10681fd04e1 0x1a41c3805304b2 0x47408c8141029a 0x5b40d3803f0326) (w 0xd40e5836080d3 0x12c10680650172 0x69c08484990242 0x204052804902da))))) (q (q (q (q (w 0xe1c2778193023a 0x54c08781df0712 0xd601f837d00d2 0xe1a025c1df0405) (w 0x1a60ef80658462 0x12e19b804b0711 0x12e02581cf00d1 0x600a800106ed)) (q (w 0xe1c02582430461 0x184106401583be 0x2a41c381e30342 0x7d408b81150582) (w 0xe1a025c035002a 0x15c01d840502d6 0x72402e83790052 0xe24003845f0002))) (q (q (w 0x4540bc81a10096 0x64c01a8015022e 0xddc00ac0af000f 0xe1c053851c8053) (w 0x741c4802905be 0xd6003837f0053 0xdcc194831b00e5 0x2740d9848d01f6)) (q (w 0x4241768387051e 0x1e401a838b0706 0x741c48379005a 0xdfc086811106f6) (w 0x1c1bf81c1000e 0x12e03b8210805b 0x541bb80bf008e 0xe2c01680fd036a)))) (q (q (q (w 0x1c0a6814b006a 0xb60578376802b 0x3f40258047017e 0x88201ac1b5000e) (w 0x128c13782130202 0xd40c180e10402 0xb201ac001002a 0xd40b281470066)) (q (w 0xe1a016c015000e 0x2bc1bb82df0126 0xe2c0008389000e 0x241024033805a) (w 0xe2c0198115025e 0x540008389005a 0x74c1058386805b 0xce0d8802d030a))) (q (q (w 0xcc20a84610a05 0xe2a019c1b1002a 0xdfc08a80330052 0xe1a00ac015000e) (w 0xde400a804f02be 0x56003837f005a 0xa3422081230225 0x5414f838704a2)) (q (w 0x4ea014c00706fe 0x4b410a80a1002e 0x53c004800f0502 0x6ec12c8141029a) (w 0x45c08c812f02da 0xa7c1c380030052 0x1e003837f002a 0x9ec13883f901dd)))))) (q (q (q (q (q (w 0xc12c80070702 0x5a4097800906f2 0x53c0a68141022e 0x1c042400f8232) (w 0x18c007838706fa 0x3e08b800f070e 0xdfc007812708fd 0xbac1c480070702)) (q (w 0xde200ac0070702 0xddc10f801785de 0x69400383810556 0x3c1478003070a) (w 0xa61bf8015070e 0x3413e830d0015 0xec1b982710652 0x4c412d814101b6))) (q (q (w 0x4540fa83fb0316 0x49c202840106f6 0xe0c014838900a6 0x694147800302e2) (w 0xdfc0078015070e 0x3e27483728017 0x1e404d80990145 0x2e1bf800b0692)) (q (w 0x2c003808f0701 0xe14154800a802b 0x2e00a83870006 0x44c0978009002d) (w 0xde404981c0802b 0xe04215837f05de 0x94419b8389000e 0x11041c480150016)))) (q (q (q (w 0xe04128828d066e 0x47a003c00b000e 0x2c10b829b053a 0xe2a003c007070e) (w 0xe1a005c1270546 0xe1400180158536 0x16c093800b0716 0xde40fc80868017)) (q (w 0x144052807a802f 0x841ae81ed00ce 0x5c1c380030352 0xdec09f80430702) (w 0xde400382290706 0x192010c37f00f2 0xdfc010811d00a6 0xdcc005837d0256))) (q (q (w 0x5c1c4400b8712 0xb240f9804c802f 0x7fc0a38267004e 0xe0413c838b0572) (w 0x96c11a81750182 0xe2400b83870516 0x2e1c4805b0016 0xe0400bc3b702f9)) (q (w 0x861c4800b0002 0x10c1b9801f02ed 0x1c1148383003a 0x41c0806d06e6) (w 0x2403a8386803b 0x314242401d803a 0x2641c3805b003f 0xe1a00ec01d0692))))) (q (q (q (q (w 0xe14008829d036e 0x460b3826d02ba 0x4413f823700fd 0x6c015814702ce) (w 0x15415d808904c2 0x1ac0bd807d047e 0x71c074841303e2 0xe0c04f801d06ba)) (q (w 0xdcc1be80070452 0xd240f7806e8023 0x1ac11f801b0056 0xe0c00e835d038e) (w 0x41c080070452 0x4419f837306fa 0x4600583890042 0x26406284f1070d))) (q (q (w 0x4fc0e1401d86fe 0x8617283870012 0xd24010801706e5 0xb4c008812b003a) (w 0xe0400382290706 0x61c4800b0002 0x4607a82d90461 0xdcc0a3813f00b1)) (q (w 0xa2c00483b702ea 0x8a41c18011070e 0x461bf81ff000e 0x26416c80f5070d) (w 0x4200bc3490102 0x41c580170256 0x16a005c3890016 0xe2c005837d024e)))) (q (q (q (w 0xe02000c3890002 0x9541b9400b8086 0x5e12583728023 0xdca00ec0c906e5) (w 0x4c1b9402181a6 0x9e17580008027 0xa61c382ed0001 0xdfc024801f00f1)) (q (w 0x2541c3401f853e 0xb2a00fc049003e 0xde41778381011a 0xdec000800904b2) (w 0x4fc15583770322 0x642015c01f0692 0x1c01583830286 0xe1c05680008057))) (q (q (w 0x22a016c3850006 0x4fc1bd81ab045a 0xe1c00082c1000e 0xd2401583850006) (w 0xb41c14033803e 0xb6a015c02b0066 0xe041c580a501ea 0xbb417582df06f2)) (q (w 0xa3413283870002 0x4411382250506 0x118a008c02b000e 0xe2c14e8385002e) (w 0x5e015800105be 0x42c012809102fd 0xb619583210046 0x1401283350269))))))) (q (q (q (q (w 0xc6c191805f065a 0x8e4085802d092a 0xde404180090042 0x8c00082ef03a2) (w 0xe1404b801f0692 0x7402040058006 0x141c081a9056e 0xac04b80110706)) (q (w 0x5c1c38003070a 0x14007837c800b 0x14215837c8013 0xde410f8040801f) (w 0x9641bd800d00e2 0x50c1c18089001e 0xbc0b783810012 0xa3c0ce83850036))) (q (q (w 0x1c0008003034a 0xdf40b8801f0692 0x9c1c34009800a 0x24014400d8012) (w 0x460048014801f 0x10f4018802f006d 0x1c008838b03fa 0x141be81a1003e)) (q (w 0x341c0800f06f2 0x7f402280aa8023 0x13bc0d0803f02e2 0xe0400783790022) (w 0x7c002837d001a 0x1600483870002 0xdfc004c00309f1 0x140c7400d800a)))) (q (q (w 0x140068386800b 0x25c00982b2800b 0xe1a006c005007a 0x341c340098012) (w 0x1c1288226801b 0x1e0028387007a 0xdfc00c84470015 0x1400f8349007a)) (q (w 0xe1c003800d0012 0xe1c00183850082 0xcca003c2a10007 0xe2c17683790072) (w 0xc002800105be 0x706ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1882347 : (runProg 5 (evenMask 217) (s1882347,get4 s1882347 0) p1882347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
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
  have good : Claims4 f s1882347 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2416,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z819,(R (R u120 Z2911 120) u128 128),Z819,Z819⟩,⟨Z1640,Z3372,Z1640,Z1640⟩,⟨(R (R Z2143 u44 44) u58 58),(R u81 Z4000 81),(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨Z472,Z2579,Z472,Z472⟩,⟨(R (R Z1229 u86 86) u87 87),(R u59 (R u57 Z3003 57) 59),(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,⟨Z1796,Z3708,Z1796,Z1796⟩,⟨Z2250,Z4054,Z2250,Z2250⟩⟩,⟨⟨Z548,Z2663,Z548,Z548⟩,⟨Z1421,Z3158,Z1421,Z1421⟩,⟨(R u101 Z1889 101),Z3902,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2269,Z4105,Z2269,Z2269⟩⟩,⟨⟨Z751,Z2753,Z751,Z751⟩,⟨Z1516,(R u64 Z3267 64),Z1516,Z1516⟩,⟨Z2016,Z3944,Z2016,Z2016⟩,⟨Z2365,Z4134,Z2365,Z2365⟩⟩⟩,⟨⟨⟨Z158,Z2435,Z158,Z158⟩,⟨Z898,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),Z898,Z898⟩,⟨Z1712,Z3439,Z1712,Z1712⟩,⟨Z2165,(R u81 Z4014 81),Z2165,Z2165⟩⟩,⟨⟨Z497,(R (R Z2592 u82 82) u113 113),Z497,Z497⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u59 (R u57 Z3013 57) 59),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3763,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2255,Z4058,Z2255,Z2255⟩⟩,⟨⟨Z565,(R u120 Z2679 120),Z565,Z565⟩,⟨Z1429,(R Z3205 u128 128),Z1429,Z1429⟩,⟨(R u37 Z1915 37),(R u81 Z3921 81),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2325,Z4113,Z2325,Z2325⟩⟩,⟨⟨Z784,(R (R Z2804 u86 86) u117 117),Z784,Z784⟩,⟨Z1542,(R u64 Z3274 64),Z1542,Z1542⟩,⟨(R u120 Z2049 120),Z3963,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨Z2369,Z4141,Z2369,Z2369⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z2485 u128 128),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1037 u82 82) u83 83),(R u121 Z2976 121),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1755,Z3566,Z1755,Z1755⟩,⟨Z2169,Z4024,Z2169,Z2169⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z2643 u83 83) u113 113),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1338 u82 82) u89 89),(R (R Z3099 u123 123) u128 128),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨(R Z1839 u44 44),Z3783,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2260,Z4068,Z2260,Z2260⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R u120 Z2684 120),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1437,(R Z3210 u128 128),Z1437,Z1437⟩,⟨(R u101 Z1939 101),Z3928,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2341,Z4121,Z2341,Z2341⟩⟩,⟨⟨Z796,(R (R Z2858 u87 87) u117 117),Z796,Z796⟩,⟨Z1553,(R u64 Z3283 64),Z1553,Z1553⟩,⟨(R u121 Z2093 121),Z3974,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2374,Z4167,Z2374,Z2374⟩⟩⟩,⟨⟨⟨Z404,(R (R Z2562 u49 49) u58 58),Z404,Z404⟩,⟨Z1182,(R u121 Z2982 121),Z1182,Z1182⟩,⟨(R (R Z1763 u66 66) u97 97),Z3615,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2205,Z4033,Z2205,Z2205⟩⟩,⟨⟨Z518,Z2650,Z518,Z518⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),(R u121 Z3132 121),(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨Z1865,Z3876,Z1865,Z1865⟩,⟨Z2265,Z4077,Z2265,Z2265⟩⟩,⟨⟨Z697,(R u120 Z2690 120),Z697,Z697⟩,⟨Z1441,(R (R Z3259 u123 123) u128 128),Z1441,Z1441⟩,⟨(R u101 Z1996 101),Z3938,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2356,Z4130,Z2356,Z2356⟩⟩,⟨⟨Z815,(R u120 Z2898 120),Z815,Z815⟩,⟨Z1598,Z3327,Z1598,Z1598⟩,⟨Z2117,(R u81 Z3988 81),Z2117,Z2117⟩,Z2411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z822,(R u121 Z2931 121),Z822,Z822⟩,⟨Z1644,Z3433,Z1644,Z1644⟩,⟨Z2154,(R u81 Z4002 81),Z2154,Z2154⟩⟩,⟨⟨Z475,(R (R Z2589 u82 82) u113 113),Z475,Z475⟩,⟨Z1288,(R u59 (R u57 Z3010 57) 59),Z1288,Z1288⟩,⟨Z1797,Z3712,Z1797,Z1797⟩,⟨Z2251,Z4055,Z2251,Z2251⟩⟩,⟨⟨Z557,(R u120 Z2674 120),Z557,Z557⟩,⟨Z1424,Z3178,Z1424,Z1424⟩,⟨(R u101 Z1891 101),Z3908,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2271,Z4107,Z2271,Z2271⟩⟩,⟨⟨Z753,(R u120 Z2790 120),Z753,Z753⟩,⟨Z1519,(R u64 Z3268 64),Z1519,Z1519⟩,⟨Z2042,Z3945,Z2042,Z2042⟩,⟨Z2366,Z4138,Z2366,Z2366⟩⟩⟩,⟨⟨⟨Z159,Z2465,Z159,Z159⟩,⟨Z989,(R u121 Z2973 121),Z989,Z989⟩,⟨Z1726,Z3456,Z1726,Z1726⟩,⟨Z2166,(R u81 Z4016 81),Z2166,Z2166⟩⟩,⟨⟨Z498,Z2594,Z498,Z498⟩,⟨(R (R Z1314 u28 28) u58 58),(R u59 (R u57 Z3014 57) 59),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3776,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2256,Z4063,Z2256,Z2256⟩⟩,⟨⟨(R Z586 u28 28),(R u120 Z2680 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1430,(R Z3206 u128 128),Z1430,Z1430⟩,⟨(R u101 Z1932 101),Z3923,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2329,Z4114,Z2329,Z2329⟩⟩,⟨⟨Z789,(R u120 Z2837 120),Z789,Z789⟩,⟨Z1545,(R u64 Z3276 64),Z1545,Z1545⟩,⟨(R u120 Z2051 120),Z3965,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨Z2370,Z4147,Z2370,Z2370⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z2486 u128 128),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1039 u82 82) u83 83),(R u121 Z2977 121),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3568,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2170,Z4025,Z2170,Z2170⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R Z2644 u83 83) u113 113) u123 123),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1339 u82 82) u89 89),(R (R Z3100 u123 123) u128 128),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R Z1842 u44 44),Z3830,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2261,Z4069,Z2261,Z2261⟩⟩,⟨⟨Z595,(R u120 Z2685 120),Z595,Z595⟩,⟨Z1438,Z3211,Z1438,Z1438⟩,⟨(R u101 Z1985 101),Z3931,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2342,Z4124,Z2342,Z2342⟩⟩,⟨⟨Z807,(R u120 Z2886 120),Z807,Z807⟩,⟨Z1585,(R u64 (R Z3285 u56 56) 64),Z1585,Z1585⟩,⟨(R u121 Z2096 121),(R u81 Z3982 81),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2375⟩⟩,⟨⟨⟨Z459,(R (R Z2563 u49 49) u58 58),Z459,Z459⟩,⟨Z1199,(R u59 (R u57 Z3000 57) 59),Z1199,Z1199⟩,⟨Z1770,Z3653,Z1770,Z1770⟩,⟨(R Z2217 u123 123),Z4049,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨Z519,Z2651,Z519,Z519⟩,⟨(R (R Z1390 u89 89) u123 123),(R u121 Z3137 121),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1869,Z3879,Z1869,Z1869⟩,⟨Z2266,Z4078,Z2266,Z2266⟩⟩,⟨⟨Z700,(R u120 Z2691 120),Z700,Z700⟩,⟨Z1500,(R (R Z3260 u123 123) u128 128),Z1500,Z1500⟩,⟨(R u101 Z1998 101),Z3939,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2358,Z4131,Z2358,Z2358⟩⟩,⟨⟨Z816,(R (R u120 Z2906 120) u128 128),Z816,Z816⟩,⟨(R (R Z1603 u87 87) u93 93),Z3328,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R u81 Z3994 81),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,Z2413⟩⟩⟩,⟨⟨⟨⟨Z141,Z2425,Z141,Z141⟩,⟨Z823,(R u121 Z2933 121),Z823,Z823⟩,⟨Z1649,Z3436,Z1649,Z1649⟩,⟨Z2160,(R u81 Z4004 81),Z2160,Z2160⟩⟩,⟨⟨Z478,(R (R Z2590 u82 82) u113 113),Z478,Z478⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u59 (R u57 Z3011 57) 59),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1799,Z3713,Z1799,Z1799⟩,⟨Z2252,Z4056,Z2252,Z2252⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2675,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1426,(R (R Z3183 u58 58) u61 61),Z1426,Z1426⟩,⟨(R u101 Z1895 101),Z3911,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2304 101),Z4111,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z777,(R u120 Z2791 120),Z777,Z777⟩,⟨Z1538,(R u64 Z3270 64),Z1538,Z1538⟩,⟨(R u120 Z2045 120),Z3950,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨Z2367,Z4139,Z2367,Z2367⟩⟩⟩,⟨⟨⟨Z161,(R Z2482 u128 128),Z161,Z161⟩,⟨(R Z1015 u28 28),(R u121 Z2974 121),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1749,Z3509,Z1749,Z1749⟩,⟨Z2167,Z4018,Z2167,Z2167⟩⟩,⟨⟨Z504,(R (R Z2641 u113 113) u123 123),Z504,Z504⟩,⟨Z1326,(R u59 (R u57 Z3015 57) 59),Z1326,Z1326⟩,⟨(R (R Z1817 u67 67) u97 97),Z3780,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2257,Z4064,Z2257,Z2257⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2681,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1433,(R Z3207 u128 128),Z1433,Z1433⟩,⟨(R u101 Z1936 101),Z3924,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2330,Z4115,Z2330,Z2330⟩⟩,⟨⟨Z790,(R u120 Z2838 120),Z790,Z790⟩,⟨(R (R Z1547 u86 86) u93 93),(R u64 Z3277 64),(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u120 Z2054 120),Z3971,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2371,Z4152,Z2371,Z2371⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z2487 u128 128),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R Z1041 u82 82),(R u121 Z2978 121),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3569,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2197,Z4027,Z2197,Z2197⟩⟩,⟨⟨Z512,(R (R (R Z2646 u83 83) u113 113) u123 123),Z512,Z512⟩,⟨Z1341,(R (R Z3101 u123 123) u128 128),Z1341,Z1341⟩,⟨(R Z1844 u44 44),Z3861,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2262,Z4070,Z2262,Z2262⟩⟩,⟨⟨Z603,(R u120 Z2686 120),Z603,Z603⟩,⟨Z1439,Z3253,Z1439,Z1439⟩,⟨(R u101 Z1986 101),Z3933,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2345,Z4125,Z2345,Z2345⟩⟩,⟨⟨Z811,(R u120 Z2888 120),Z811,Z811⟩,⟨Z1586,Z3317,Z1586,Z1586⟩,⟨(R u121 Z2102 121),(R u81 Z3984 81),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2377⟩⟩,⟨⟨⟨Z469,(R (R Z2565 u49 49) u58 58),Z469,Z469⟩,⟨(R u120 Z1226 120),(R u59 (R u57 Z3001 57) 59),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1773,Z3656,Z1773,Z1773⟩,⟨(R Z2219 u123 123),Z4050,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨Z520,Z2657,Z520,Z520⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),(R u121 Z3143 121),(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨Z1870,Z3892,Z1870,Z1870⟩,⟨Z2267,Z4103,Z2267,Z2267⟩⟩,⟨⟨Z709,(R u120 Z2692 120),Z709,Z709⟩,⟨Z1512,(R (R Z3262 u123 123) u128 128),Z1512,Z1512⟩,⟨(R u101 Z2000 101),(R u81 Z3942 81),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2359,Z4132,Z2359,Z2359⟩⟩,⟨⟨Z817,(R (R u120 Z2909 120) u128 128),Z817,Z817⟩,⟨Z1606,Z3337,Z1606,Z1606⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R u81 Z3996 81),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,Z2414⟩⟩⟩,⟨⟨⟨⟨Z151,Z2427,Z151,Z151⟩,⟨Z824,(R u121 Z2940 121),Z824,Z824⟩,⟨(R Z1658 u128 128),Z3437,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2164,(R u81 Z4012 81),Z2164,Z2164⟩⟩,⟨⟨Z479,(R (R Z2591 u82 82) u113 113),Z479,Z479⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u59 (R u57 Z3012 57) 59),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3715,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2254,Z4057,Z2254,Z2254⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u120 Z2678 120),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1427,Z3204,Z1427,Z1427⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3918,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨(R u101 Z2307 101),Z4112,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z783,(R u120 Z2793 120),Z783,Z783⟩,⟨Z1539,(R u64 Z3271 64),Z1539,Z1539⟩,⟨(R u120 Z2047 120),Z3954,(R u120 Z2047 120),(R u120 Z2047 120)⟩,⟨Z2368,Z4140,Z2368,Z2368⟩⟩⟩,⟨⟨⟨Z187,(R Z2484 u128 128),Z187,Z187⟩,⟨Z1032,(R u121 Z2975 121),Z1032,Z1032⟩,⟨Z1750,Z3564,Z1750,Z1750⟩,⟨Z2168,Z4023,Z2168,Z2168⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R (R Z2642 u83 83) u113 113) u123 123),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1336 u82 82) u89 89),Z3093,(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨Z1818,Z3782,Z1818,Z1818⟩,⟨Z2259,Z4067,Z2259,Z2259⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2682,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1435,(R Z3208 u128 128),Z1435,Z1435⟩,⟨(R u101 Z1937 101),Z3925,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2340,Z4117,Z2340,Z2340⟩⟩,⟨⟨Z795,(R u120 Z2840 120),Z795,Z795⟩,⟨(R (R Z1550 u86 86) u93 93),(R u64 Z3280 64),(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u120 Z2057 120),Z3973,(R u120 Z2057 120),(R u120 Z2057 120)⟩,⟨Z2372,Z4153,Z2372,Z2372⟩⟩⟩,⟨⟨⟨Z396,Z2541,Z396,Z396⟩,⟨(R u21 Z1086 21),(R u121 Z2979 121),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3570,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2203,Z4032,Z2203,Z2203⟩⟩,⟨⟨Z515,Z2647,Z515,Z515⟩,⟨Z1373,(R (R Z3103 u123 123) u128 128),Z1373,Z1373⟩,⟨Z1853,Z3875,Z1853,Z1853⟩,⟨Z2263,Z4072,Z2263,Z2263⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2687,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z1440,(R (R Z3258 u123 123) u128 128),Z1440,Z1440⟩,⟨(R u101 Z1995 101),Z3937,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2348,Z4126,Z2348,Z2348⟩⟩,⟨⟨Z813,(R u120 Z2897 120),Z813,Z813⟩,⟨Z1589,Z3318,Z1589,Z1589⟩,⟨(R (R Z2112 u73 73) u97 97),(R u81 Z3986 81),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,Z2409⟩⟩,⟨⟨⟨Z471,(R Z2567 u58 58),Z471,Z471⟩,⟨(R u120 Z1228 120),(R u59 (R u57 Z3002 57) 59),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1774,Z3670,Z1774,Z1774⟩,⟨(R Z2221 u123 123),Z4053,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨Z522,Z2661,Z522,Z522⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R Z3155 u93 93) u117 117),(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u81 Z3899 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2268,Z4104,Z2268,Z2268⟩⟩,⟨⟨Z723,Z2693,Z723,Z723⟩,⟨Z1513,(R u64 Z3265 64),Z1513,Z1513⟩,⟨Z2011,Z3943,Z2011,Z2011⟩,⟨Z2361,Z4133,Z2361,Z2361⟩⟩,⟨⟨Z818,(R (R u120 Z2910 120) u128 128),Z818,Z818⟩,⟨(R Z1627 u28 28),Z3339,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R u81 Z3998 81),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,Z2415⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1882347 ok1882347)
