import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2696278 : Store4 := (node (node (node (node (node (lf 1106053) (lf 99517749035156) (lf 1958123) (lf 17047249022)) (node (lf 7674638256168252833928) (lf 1581121) (lf 16846119099) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 85771570872336) (lf 6936696433977169445004)) (node (lf 2751782921) (lf 139103053717661) (lf 12080971816) (lf 2751782921))) (node (node (lf 13221666949) (lf 450601) (lf 1957999) (lf 15772336214)) (node (lf 99516071190661) (lf 1859779) (lf 9445881521099734106302) (lf 99516071190661)) (node (lf 53328528777241) (lf 132505178595473) (lf 100065759117336) (lf 53328528777241)) (node (lf 1053944579064430754) (lf 9371954918371161194702) (lf 12886376512) (lf 1053944579064430754))) (node (node (lf 92918464454791) (lf 139100906021021) (lf 1974385) (lf 16913317990)) (node (lf 100615582834823) (lf 118211393151111) (lf 3547567) (lf 100615582834823)) (node (lf 106113677861009) (lf 1761367) (lf 12080873500) (lf 106113677861009)) (node (lf 16040452263) (lf 130307766132901) (lf 109963377180726) (lf 16040452263))) (node (node (lf 918828891648401540) (lf 106115691372719) (lf 2056403) (lf 918828891648401540)) (node (lf 10268893333) (lf 1925325) (lf 3539297) (lf 10268893333)) (node (lf 125906229436549) (lf 15101141145) (lf 15302115358) (lf 125906229436549)) (node (lf 106114751766673) (lf 9076843046387410583718) (lf 15302393920) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 4228309015) (lf 139104396091621) (lf 16913072200)) (node (lf 10403111059) (lf 141300197744817) (lf 139104127525053) (lf 10403111059)) (node (lf 1302559) (lf 13893165199) (lf 12080775184) (lf 1302559)) (node (lf 1044931881915957412) (lf 69825498701911) (lf 13087604776) (lf 1044931881915957412))) (node (node (lf 11208302727) (lf 335897) (lf 132507192058063) (lf 15302656096)) (node (lf 117110136348821) (lf 125907571875973) (lf 9408965512754617893054) (lf 117110136348821)) (node (lf 53330676293657) (lf 14698586323) (lf 109961363914776) (lf 53330676293657)) (node (lf 12684992677) (lf 1843297) (lf 1736884) (lf 12684992677))) (node (node (lf 110512261111943) (lf 106115557073053) (lf 1657386792527724592) (lf 16913399920)) (node (lf 118208171532435) (lf 8486430125394151096454) (lf 3375433) (lf 118208171532435)) (node (lf 1351843) (lf 14967038151) (lf 14228357148) (lf 1351843)) (node (lf 1450033) (lf 1044961022799544484) (lf 15302311990) (lf 1450033))) (node (node (lf 96216999387271) (lf 140200686117039) (lf 1126035161941164210) (lf 96216999387271)) (node (lf 10268876937) (lf 1794243) (lf 3211631) (lf 10268876937)) (node (lf 100617059377319) (lf 16846135515) (lf 1474723) (lf 100617059377319)) (node (lf 132503030800529) (lf 128108608659657) (lf 16913006656) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 855784546461073558) (lf 139104396091565) (lf 1867988)) (node (lf 1220629) (lf 869299194305052832) (lf 1139548160517701820) (lf 1220629)) (node (lf 8191075032088930599054) (lf 1712209) (lf 14228258832) (lf 8191075032088930599054)) (node (lf 1044931881915941000) (lf 140202833862875) (lf 123156577386536) (lf 1044931881915941000))) (node (node (lf 11208417415) (lf 16845889723) (lf 132507191861423) (lf 139653010145376)) (node (lf 1237015) (lf 7822338331541218279556) (lf 141304358904001) (lf 1237015)) (node (lf 106113677910173) (lf 8043744303020015894674) (lf 15302066200) (lf 106113677910173)) (node (lf 15906218125) (lf 12986944728738600452128) (lf 15436513382) (lf 15906218125))) (node (node (lf 92919001391241) (lf 139100905971869) (lf 9445818464107209818288) (lf 92919001391241)) (node (lf 118209782210711) (lf 1477224663142154248) (lf 3359063) (lf 118209782210711)) (node (lf 99517413531813) (lf 15101255893) (lf 92369580261406) (lf 99517413531813)) (node (lf 97318524493969) (lf 196819964190790) (lf 16912924726) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 140200551866527) (lf 16577781975) (lf 113811198713999)) (node (lf 102815008792731) (lf 14832771277) (lf 3482023) (lf 102815008792731)) (node (lf 127005875314855) (lf 1810525) (lf 1736867) (lf 127005875314855)) (node (lf 12550840499) (lf 132506789388489) (lf 14362894422) (lf 12550840499)))) (node (node (node (lf 11074084997) (lf 1107989974220062870) (lf 130307497500845) (lf 2064596)) (node (lf 117110136283283) (lf 1153027620096835744) (lf 210015244501054) (lf 117110136283283)) (node (lf 53328528793629) (lf 62127843385361) (lf 86871619387416) (lf 53328528793629)) (node (lf 1532079) (lf 140202699612319) (lf 131952670539816) (lf 1532079))) (node (node (lf 1122313) (lf 106115557187765) (lf 140203773255855) (lf 16107995248)) (node (lf 87421443301523) (lf 127007486189767) (lf 141303419248833) (lf 87421443301523)) (node (lf 123708011454623) (lf 14832803989) (lf 16912678936) (lf 123708011454623)) (node (lf 12819243183) (lf 17248821457) (lf 17047126142) (lf 12819243183))) (node (node (lf 7379454313395251101828) (lf 69823216672799) (lf 2023651) (lf 7379454313395251101828)) (node (lf 1253401) (lf 12175328519692063703106) (lf 3375457) (lf 1253401)) (node (lf 125905424130181) (lf 14430052505) (lf 109961766567966) (lf 125905424130181)) (node (lf 132503030849681) (lf 131407143297191) (lf 109964048269376) (lf 132503030849681))) (node (node (lf 7674566190327676371080) (lf 140200551768223) (lf 16980599003) (lf 7674566190327676371080)) (node (lf 981886983952629915) (lf 15906480325) (lf 3383707) (lf 981886983952629915)) (node (lf 127005875298439) (lf 139103322218701) (lf 1925283) (lf 127005875298439)) (node (lf 12550824083) (lf 1080992019110461640) (lf 1925315) (lf 12550824083))))) (node (node (node (node (lf 1204357) (lf 846776247694688404) (lf 1925347) (lf 14228717640)) (node (lf 10134659219) (lf 106115691421873) (lf 9372081034554964132026) (lf 10134659219)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 86871082516496) (lf 8117288054694580748428)) (node (lf 128104447402149) (lf 8265136760400524181660) (lf 100066832859176) (lf 128104447402149))) (node (node (lf 13221798021) (lf 450585) (lf 69826572574823) (lf 131955757547606)) (node (lf 117108257235077) (lf 1613893) (lf 9445881521099733975230) (lf 117108257235077)) (node (lf 53328528777233) (lf 132505178579145) (lf 105563317338136) (lf 53328528777233)) (node (lf 11879686309) (lf 8265145767599913156766) (lf 1474627) (lf 11879686309))) (node (node (lf 110510650499207) (lf 106115557138605) (lf 1657386792662171728) (lf 139653412798566)) (node (lf 118207768879239) (lf 127008023044231) (lf 3383707) (lf 118207768879239)) (node (lf 123708011454617) (lf 188022797295686) (lf 100066027552796) (lf 123708011454617)) (node (lf 12819226767) (lf 130307497435301) (lf 14228570166) (lf 12819226767))) (node (node (lf 918828892453732493) (lf 106115691372703) (lf 2056371) (lf 918828892453732493)) (node (lf 10805780631) (lf 1695939) (lf 3424615) (lf 10805780631)) (node (lf 6641602578041397330052) (lf 123159665344712) (lf 16912728094) (lf 6641602578041397330052)) (node (lf 132504104607917) (lf 9076870068535266164902) (lf 126456722931776) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 3691307031) (lf 132507057823949) (lf 139651399532616)) (node (lf 14161207443) (lf 141300197744801) (lf 1153060609606910172) (lf 14161207443)) (node (lf 88521357615255) (lf 16040845519) (lf 100065222246416) (lf 88521357615255)) (node (lf 8560081976655523119240) (lf 53332690001951) (lf 109962437656616) (lf 8560081976655523119240))) (node (node (lf 13355786375) (lf 12819341499) (lf 132507192058031) (lf 126458870415456)) (node (lf 117110136283269) (lf 125908377247941) (lf 141304359002353) (lf 117110136283269)) (node (lf 53330676293649) (lf 14295916691) (lf 14228324376) (lf 53330676293649)) (node (lf 11611185293) (lf 1585320401457348688) (lf 14362771542) (lf 11611185293))) (node (node (lf 84122371432581) (lf 139101174472877) (lf 132507192107185) (lf 139654083887216)) (node (lf 118209782145171) (lf 8486466154191170060422) (lf 3424585) (lf 118209782145171)) (node (lf 1368227) (lf 14967038103) (lf 15302098972) (lf 1368227)) (node (lf 62125695639569) (lf 1062975421309026468) (lf 126456051843126) (lf 62125695639569))) (node (node (lf 113809185431687) (lf 140200686117023) (lf 17114783975) (lf 113809185431687)) (node (lf 10805780617) (lf 1925339) (lf 3375473) (lf 10805780617)) (node (lf 96218610196615) (lf 14967070875) (lf 12215148598) (lf 96218610196615)) (node (lf 132504104607889) (lf 128108608659625) (lf 139650862661696) (lf 132504104607889)))) (node (node (node (lf 873787397950718084) (lf 1107989974220161190) (lf 132507057627309) (lf 15436775526)) (node (lf 99516071190675) (lf 1153027620231151792) (lf 1153060608667254972) (lf 99516071190675)) (node (lf 8191210140627843072142) (lf 53331750412361) (lf 15302000656) (lf 8191210140627843072142)) (node (lf 1433773) (lf 140202833862863) (lf 15302197288) (lf 1433773))) (node (node (lf 13355901063) (lf 12550824091) (lf 140203773452495) (lf 15436906598)) (node (lf 47830836387863) (lf 8412634141899923931268) (lf 141304224686305) (lf 47830836387863)) (node (lf 88521357598865) (lf 121510330785941) (lf 126454038577176) (lf 88521357598865)) (node (lf 8707709976289488437388) (lf 1585320401457250336) (lf 1925300) (lf 8707709976289488437388))) (node (node (lf 110512261177481) (lf 139100905906333) (lf 9445818464106941382832) (lf 110512261177481)) (node (lf 118209782145159) (lf 15638012101) (lf 3424599) (lf 118209782145159)) (node (lf 125905692598437) (lf 14430150857) (lf 12080889886) (lf 125905692598437)) (node (lf 132503030849705) (lf 196819964190758) (lf 139650191573046) (lf 132503030849705))) (node (node (lf 96217938911367) (lf 105015642808479) (lf 16577781943) (lf 96217938911367)) (node (lf 102815008776339) (lf 15906513101) (lf 3449251) (lf 102815008776339)) (node (lf 127004935774343) (lf 53332555816989) (lf 14362632278) (lf 127004935774343)) (node (lf 12148170899) (lf 132506789388457) (lf 15033983072) (lf 12148170899)))) (node (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 139104127393965) (lf 17047388286)) (node (lf 86321931657349) (lf 1614019) (lf 1720444884026638398) (lf 86321931657349)) (node (lf 53328528793625) (lf 62128917192721) (lf 10939990040) (lf 53328528793625)) (node (lf 1925295) (lf 140202699579599) (lf 16912810024) (lf 1925295))) (node (node (lf 40133852274697) (lf 106115557187741) (lf 8855513644349823500462) (lf 2064612)) (node (lf 100615582834835) (lf 127008023060679) (lf 1157564759124345056) (lf 100615582834835)) (node (lf 88521223381137) (lf 14295802005) (lf 139648178307096) (lf 88521223381137)) (node (lf 16040468655) (lf 17248821409) (lf 105565330604086) (lf 16040468655))) (node (node (lf 86321394720901) (lf 106115691405495) (lf 2023635) (lf 86321394720901)) (node (lf 2214797333) (lf 1695949) (lf 3440993) (lf 2214797333)) (node (lf 99517413499013) (lf 15101239497) (lf 14228373534) (lf 99517413499013)) (node (lf 106114751766697) (lf 9076870068535266394310) (lf 14228652096) (lf 106114751766697))) (node (node (lf 7674638247921714299016) (lf 7084410014100092207262) (lf 16980598971) (lf 7674638247921714299016)) (node (lf 981886983818403986) (lf 13758931085) (lf 3441023) (lf 981886983818403986)) (node (lf 6715398561535624495238) (lf 139103322218653) (lf 16107462768) (lf 6715398561535624495238)) (node (lf 6863008549520194945170) (lf 1080992019110232232) (lf 16107724912) (lf 6863008549520194945170))))) (node (node (node (node (lf 1335429) (lf 103366241058964) (lf 2056427) (lf 15302459464)) (node (lf 10403094675) (lf 106115691421857) (lf 139105067180221) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 16040730831) (lf 10939924496) (lf 8117414157133615939732)) (node (lf 128104447385737) (lf 9298167940976811278492) (lf 105564391079976) (lf 128104447385737))) (node (node (lf 7231862348606289805445) (lf 532521) (lf 110621361578709332567638062) (lf 16913186902)) (node (lf 117110136316053) (lf 125907840344261) (lf 9445881521099197104318) (lf 117110136316053)) (node (lf 53330676293661) (lf 8855446076609906966728) (lf 10201096216) (lf 53330676293661)) (node (lf 12685025453) (lf 9371954918371161194654) (lf 1597620) (lf 12685025453))) (node (node (lf 92919001325703) (lf 106115557138589) (lf 1657386792662171696) (lf 16108052592)) (node (lf 118209782161559) (lf 8486466157489772093634) (lf 3473689) (lf 118209782161559)) (node (lf 123708011454609) (lf 188022797295638) (lf 105563585773596) (lf 123708011454609)) (node (lf 16040583343) (lf 1062977070778040516) (lf 117659958689846) (lf 16040583343))) (node (node (lf 918828892453707908) (lf 140200686117047) (lf 1859763) (lf 918828892453707908)) (node (lf 10268893321) (lf 1794255) (lf 3457383) (lf 10268893321)) (node (lf 8412490009117514285188) (lf 123159531028632) (lf 139648580960286) (lf 8412490009117514285188)) (node (lf 106114751733905) (lf 9076870067985174806694) (lf 15772155968) (lf 106114751733905)))) (node (node (node (lf 1597575) (lf 105015642742935) (lf 132507057823917) (lf 14363033686)) (node (lf 12013756563) (lf 106115557105825) (lf 1153060609606910140) (lf 12013756563)) (node (lf 122606352326807) (lf 16040714383) (lf 105562780467216) (lf 122606352326807)) (node (lf 1044928033423917192) (lf 69825498701855) (lf 14228455464) (lf 1044928033423917192))) (node (node (lf 10134610055) (lf 16845873339) (lf 140203907735759) (lf 15772418144)) (node (lf 6641530511650192507012) (lf 125907840311429) (lf 141304359002337) (lf 6641530511650192507012)) (node (lf 88521357631641) (lf 14698602707) (lf 117657945423896) (lf 88521357631641)) (node (lf 15906218149) (lf 12986944728738600452128) (lf 15033860192) (lf 15906218149))) (node (node (lf 92918464454789) (lf 139101174472861) (lf 9445818464107210014896) (lf 17047715966)) (node (lf 100615985488007) (lf 1646665) (lf 3457353) (lf 100615985488007)) (node (lf 1466531) (lf 14430036119) (lf 16912711708) (lf 1466531)) (node (lf 62126769446929) (lf 1062977070777794724) (lf 15772074038) (lf 62126769446929))) (node (node (lf 96217938927759) (lf 105015911309471) (lf 17114783959) (lf 96217938927759)) (node (lf 720660063086346376) (lf 1053962173398220994) (lf 3441009) (lf 720660063086346376)) (node (lf 127005338443943) (lf 16846119067) (lf 12886237248) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 132506789404873) (lf 1736771) (lf 8855234388183685070992)))) (node (node (node (lf 9463472261) (lf 1107989974220161174) (lf 139104127590605) (lf 1925332)) (node (lf 117108257235091) (lf 1153027620231151776) (lf 2089087) (lf 117108257235091)) (node (lf 8191210140077751713934) (lf 62128917192777) (lf 16912613392) (lf 8191210140077751713934)) (node (lf 1532077) (lf 140202699612375) (lf 126455112319016) (lf 1532077))) (node (node (lf 13356032135) (lf 16845856923) (lf 140203773452463) (lf 1867883)) (node (lf 47832447000599) (lf 1630279) (lf 141304224686273) (lf 47832447000599)) (node (lf 106113677910169) (lf 117112149942421) (lf 15771828248) (lf 106113677910169)) (node (lf 1433647) (lf 1585320401323032608) (lf 16107602032) (lf 1433647))) (node (node (lf 110512261243017) (lf 1564735) (lf 9445818463007429755056) (lf 110512261243017)) (node (lf 7895918115861830975622) (lf 13490495625) (lf 3473751) (lf 7895918115861830975622)) (node (lf 99517145063557) (lf 14430150809) (lf 100066161770526) (lf 99517145063557)) (node (lf 106114751783057) (lf 196819494158374) (lf 12885450816) (lf 106114751783057))) (node (node (lf 113810124955783) (lf 140200551833775) (lf 16577650871) (lf 113810124955783)) (node (lf 120407194820755) (lf 14027432077) (lf 3219847) (lf 120407194820755)) (node (lf 127005875364007) (lf 139103053766869) (lf 15033720928) (lf 127005875364007)) (node (lf 12550856883) (lf 128108474212521) (lf 1867843) (lf 12550856883)))) (node (node (node (lf 13221601413) (lf 532535) (lf 8855504637150434525356) (lf 123159664394326)) (node (lf 99516339658901) (lf 1630403) (lf 140204578824383) (lf 99516339658901)) (node (lf 53328528793617) (lf 132505178595529) (lf 92369177608216) (lf 53328528793617)) (node (lf 1532067) (lf 140202699579551) (lf 139649252048936) (lf 1532067))) (node (node (lf 40134926016521) (lf 139101174472891) (lf 9372026984762365821102) (lf 17047519358)) (node (lf 87421443301511) (lf 127007083520135) (lf 1157564758318907584) (lf 87421443301511)) (node (lf 106113677893785) (lf 121510330671253) (lf 86871887822876) (lf 106113677893785)) (node (lf 12819226791) (lf 15504023779) (lf 12214362166) (lf 12819226791))) (node (node (lf 95118293082253) (lf 106115691405471) (lf 2023603) (lf 95118293082253)) (node (lf 1677893641) (lf 1679555) (lf 3473761) (lf 1677893641)) (node (lf 125906229502117) (lf 15101239449) (lf 117658348077086) (lf 125906229502117)) (node (lf 97318390276241) (lf 9076870068535266394278) (lf 117660629778496) (lf 97318390276241))) (node (node (lf 7674638256168252850316) (lf 9371810785588751483038) (lf 17114816731) (lf 7674638256168252850316)) (node (lf 981886983952621714) (lf 15906611405) (lf 3506559) (lf 981886983952621714)) (node (lf 8486285992611741450374) (lf 139103053717709) (lf 2064547) (lf 8486285992611741450374)) (node (lf 103366241173668) (lf 909419) (lf 2064451) (lf 103366241173668))))) (node (node (node (node (lf 1597573) (lf 1499191) (lf 1941613) (lf 131954818023496)) (node (lf 14161191059) (lf 141300197744829) (lf 141304224522429) (lf 14161191059)) (node (lf 8117414157133615890572) (lf 16040714439) (lf 92368640737296) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 1826911) (lf 11274838056) (lf 792726454291169416))) (node (node (lf 10134560903) (lf 532505) (lf 140203907735783) (lf 139652339056726)) (node (lf 117108525670533) (lf 125908377215173) (lf 9445881518900173848766) (lf 117108525670533)) (node (lf 53328528744465) (lf 14430150867) (lf 13087473688) (lf 53328528744465)) (node (lf 15906250925) (lf 9371954918370892693662) (lf 13423247432) (lf 15906250925))) (node (node (lf 110511187370119) (lf 139101174472885) (lf 1657386792661942320) (lf 2064619)) (node (lf 100615985488019) (lf 7896134315035445444742) (lf 3522841) (lf 100615985488019)) (node (lf 8264866511433774596240) (lf 1540282755446259734) (lf 13087506460) (lf 8264866511433774596240)) (node (lf 16040452239) (lf 1062977070778040484) (lf 123157516910646) (lf 16040452239))) (node (node (lf 87420906365063) (lf 106115691307167) (lf 1728691) (lf 87420906365063)) (node (lf 10805780629) (lf 1925327) (lf 3506535) (lf 10805780629)) (node (lf 1368103) (lf 14967087323) (lf 11275624488) (lf 1368103)) (node (lf 132504104607913) (lf 132506789404901) (lf 131954281152576) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 135802505322663) (lf 139104396091597) (lf 15034122336)) (node (lf 7748434236364146507923) (lf 141300197728433) (lf 1153060609606779068) (lf 7748434236364146507923)) (node (lf 87421577519247) (lf 8781650092566125265038) (lf 13087408144) (lf 87421577519247)) (node (lf 1044931881915957384) (lf 69825364418591) (lf 117659019165736) (lf 1044931881915957384))) (node (node (lf 11208351879) (lf 12819325083) (lf 140203907735727) (lf 16913268832)) (node (lf 7822122132367603810436) (lf 125908377182341) (lf 141304359002305) (lf 7822122132367603810436)) (node (lf 88521357631633) (lf 14698569875) (lf 123155503644696) (lf 88521357631633)) (node (lf 15906349229) (lf 1585320401457348640) (lf 1867956) (lf 15906349229))) (node (node (lf 92919001325701) (lf 139100905971885) (lf 8892402629997261095088) (lf 92919001325701)) (node (lf 118208171532423) (lf 1477220814650114056) (lf 3195211) (lf 118208171532423)) (node (lf 1859747) (lf 9076798001593970114710) (lf 10940039198) (lf 1859747)) (node (lf 106114751783081) (lf 1892455) (lf 131953610063926) (lf 106114751783081))) (node (node (lf 113810124972175) (lf 140200551866551) (lf 17114783927) (lf 113810124972175)) (node (lf 87421711769747) (lf 6241787981) (lf 3457393) (lf 87421711769747)) (node (lf 100616656707719) (lf 9224371956933029675162) (lf 1597603) (lf 100616656707719)) (node (lf 12282405043) (lf 132506789404841) (lf 1736899) (lf 12282405043)))) (node (node (node (lf 10000343173) (lf 1107986125593821334) (lf 139104127590573) (lf 16107864176)) (node (lf 117108525670547) (lf 1153027620231053472) (lf 210015244632158) (lf 117108525670547)) (node (lf 1318945) (lf 53331750363153) (lf 85772107743256) (lf 1318945)) (node (lf 1433763) (lf 122610245099679) (lf 15771959336) (lf 1433763))) (node (node (lf 7305658333200028598407) (lf 9224227824150620029082) (lf 131407143362735) (lf 1925348)) (node (lf 47832447049751) (lf 56630687899719) (lf 141304224555201) (lf 47832447049751)) (node (lf 106113677910161) (lf 14832804037) (lf 131951596797976) (lf 106113677910161)) (node (lf 11879702695) (lf 15101304993) (lf 2064564) (lf 11879702695))) (node (node (lf 7379382255801213173892) (lf 69823350956063) (lf 2056439) (lf 7379382255801213173892)) (node (lf 7896026205551422750854) (lf 8560226109437932765320) (lf 3490135) (lf 7896026205551422750854)) (node (lf 125906229469349) (lf 15101255833) (lf 105563719991326) (lf 125906229469349)) (node (lf 132504104607919) (lf 128108608413863) (lf 13087801408) (lf 132504104607919))) (node (node (lf 6493974569610265067656) (lf 140200551833759) (lf 17114833147) (lf 6493974569610265067656)) (node (lf 981871590655615122) (lf 14832738501) (lf 3359103) (lf 981871590655615122)) (node (lf 127005338427527) (lf 139103322218709) (lf 1867939) (lf 127005338427527)) (node (lf 12282388627) (lf 132506789159081) (lf 1867971) (lf 12282388627)))) (node (node (node (lf 11074183301) (lf 3691323417) (lf 9298240007368015970476) (lf 15302574166)) (node (lf 117108525703317) (lf 1728707) (lf 9445881521099734106334) (lf 117108525703317)) (node (lf 53330676293663) (lf 114912858284177) (lf 12080840728) (lf 53330676293663)) (node (lf 1925307) (lf 140202699514015) (lf 12215287862) (lf 1925307))) (node (node (lf 84122371432583) (lf 139100906021045) (lf 9372022478413690945710) (lf 131956831289446)) (node (lf 100615985504407) (lf 127008023109831) (lf 1157563658807279808) (lf 100615985504407)) (node (lf 123708011454621) (lf 990909030104334484) (lf 10940022812) (lf 123708011454621)) (node (lf 11745419407) (lf 8634112179769926238370) (lf 13087719478) (lf 11745419407))) (node (node (lf 112710479126669) (lf 140200686117051) (lf 2056419) (lf 112710479126669)) (node (lf 10330320810210796666888) (lf 1794253) (lf 3514795) (lf 10330320810210796666888)) (node (lf 125905692565637) (lf 14295834777) (lf 123155906297886) (lf 125905692565637)) (node (lf 132503030833321) (lf 8781695141208057757862) (lf 123158187999296) (lf 132503030833321))) (node (node (lf 7674638256168252850312) (lf 9371806279240076607646) (lf 17114816699) (lf 7674638256168252850312)) (node (lf 121506840682645) (lf 14832738445) (lf 83572547584016) (lf 121506840682645)) (node (lf 1384489) (lf 121510330736797) (lf 17046986878) (lf 1384489)) (node (lf 103366241173652) (lf 1941739) (lf 2064579) (lf 103366241173652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193e112821d0b05 0x862328c2b70685 0x852108c21108ba 0x9a40d0421983de) (w 0x9140ff425f84be 0x195627c84d08ca7 0x11941ee46578992 0x1ac03d465988ba)) (q (w 0x122a035c2ed00ca 0x284009407b88ee 0x13e427b465b8126 0x16dc20485ae8cbb) (w 0x1024308465f8b6a 0x682330c6170c32 0x16a212ec25d04ce 0x123a331c5a706be))) (q (q (w 0x157a332c477095e 0x16422afc143026a 0x123a333c58d06ba 0x91c332466988ee) (w 0x148c29c853b0cd7 0x19be27c84d88cdb 0x19ce1d9867189ee 0x19d623782770429)) (q (w 0x19de2ec835f0bb5 0x19be1a1866f09a1 0x123233cc4750429 0x18dc0d0467b88ee) (w 0x52433ec15102ae 0x17041af85c28cff 0x1a0e25686688d03 0x1a162a080a50a91)))) (q (q (q (w 0x682343c45d03fd 0x97c30d468983b6 0xa62345c5710c2a 0x2942c0468d83ce) (w 0x2942d3468f8b1a 0x13e427546918c06 0x167c05285c289d7 0x1a4e204849289f3)) (q (w 0x1a562dc80a50c35 0x1a5e2da80a50c2d 0x7fa34cc16f042d 0xa4a34dc09903e6) (w 0x91c247469d83ce 0x4d413582968d3f 0x1a8e23782148d43 0x1a96131816f0421))) (q (q (w 0x91c0a8825f0525 0x1aa6128848e8d4f 0x16a2355c47b0341 0x1a1404fc09d013e) (w 0x1ab60d181a08d0b 0x842357c25103fd 0x9bc0d046b182d2 0x5240a5818c84df)) (q (w 0x116c23382168d67 0x1ade23782168d6b 0x111c275c4eb09ed 0x1ae621184f78936) (w 0x64235dc307087d 0x123a35ec1db02a2 0x13441a246bf88ae 0xecc261c4d90986))))) (q (q (q (q (w 0x1b0623a821689a3 0x4a357c1ef0d5d 0x1342361c0c10176 0x93414c46c58712) (w 0x6dc14846c7827a 0x120423446c9837a 0x1b2e04180128903 0x13ec269c4f309a5)) (q (w 0x132a367c3430d9b 0x1b4616884db09e6 0x11dc24f46d38766 0x1b5e24184688dab) (w 0xcfa36cc24f0341 0x8041028467090e 0x1b6611f86d88db7 0x68236ec3890685))) (q (q (w 0x1262120c24104a6 0xe341d982538ce2 0x7cc04746df84ae 0x9b40d481a08dc3) (w 0x7bc10c820103fe 0x135e26f84d68dc7 0x11a226fc1f50341 0x19bc1d746e588f2)) (q (w 0x1b9e23f81a08cdf 0xeca260c4c1098d 0x6dc14944c78636 0xcb424046e9837a) (w 0x5d426f82148dd7 0x7bc0fe46ed8296 0x1bc618b85088ddf 0x1bba379c16d0341)))) (q (q (q (w 0x7e423446f582ba 0x8e40d041f988fe 0x137427884ee88ff 0x13be1da844909bb) (w 0x133237bc1a903fd 0x7ea262c4c509e2 0x105c1e3408d811a 0x4a4090854483f7)) (q (w 0x1be61318290899b 0x1b9a37dc2650941 0x4dc14846e7880a 0x1bfe23b84a08dfb) (w 0xf22380c0b30aa9 0x9dc2544703855e 0x3be07781048e0b 0x1c1e2c783890b39))) (q (q (w 0x1c2619581f708d1 0x1c2e2dd81710b09 0x1dc03f805f0649 0x14403f405f8276) (w 0x8d411984688277 0x11fe121847e846b 0x7a409d470d83fe 0x1c3e04583308277)) (q (w 0x111624b84eb0889 0x13ae1e482f9078d 0x1c461c782570931 0xbce22982f30899) (w 0x100c2fc870f08d1 0x352229c40505d6 0x97a387c00f0016 0x91c2468295082e)))))) (q (q (q (q (q (w 0x68c0fe471388ee 0x1c560d3848d08c6 0x7bc377801f03fd 0x1b6036807e8e2f) (w 0x13ea38cc423092d 0x406a471b89e6 0x191c23f471d8006 0x9240d0471f848e)) (q (w 0x5940fe423b8476 0x37a124c19503e2 0x85a262c2d1098a 0x10f2390c033006a) (w 0x195c167443d860e 0x1c8e1de83dc8caf 0x8ea276c4f309d9 0x1c9614b829904c2))) (q (q (w 0x139238dc71b09c5 0x3040be44e589e2 0x84c10a814b036e 0x108415a83e489e3) (w 0x19341c785628e4f 0xcc1f247298c4a 0x132e27684ca8e57 0x682276c46303fd)) (q (w 0xa6412d826103c6 0x91c29c472d852a 0xeec364472f8a3e 0xddc05743bb8dd2) (w 0x12dc14a848f027e 0x1c5c0ff80830a72 0xeec109821108ae 0x88429081ef04c2)))) (q (q (q (w 0xdec05743bb8a3e 0x2425b848f06ee 0x96c0d0437b8002 0x1cce1bd85388e63) (w 0x14840f7845703fe 0x14c239ac51f0442 0x147c39bc6ef02ba 0x14d40d082210a42)) (q (w 0x84c12d851b0776 0x88429081ef0e6a 0x1cdc0d047358a3e 0x994109473784b6) (w 0x1b2c0ff473988de 0x1cdc0f782110e2e 0x14d4293851b0e6a 0xeec28f82210a42))) (q (q (w 0x124c1db82988d97 0x68c0d68539096e 0x96c0d0851f0dde 0xeec29a82210a42) (w 0x8121dbc72f0a36 0x86238bc0170032 0x4c39ac4730106 0x115c399473782fa)) (q (w 0x7c39b80310432 0x1b2c1db86ef03fe 0x14840f7872f0776 0x149c29182210a3e) (w 0xede114817f0a36 0x19417d83010789 0xee41b0807907f6 0x13c4017802908b2))))) (q (q (q (q (w 0xeee0f681ef02fa 0xeec0bc85ff0cb5 0x68c04e80a102ca 0x5fc0f786ef03fe) (w 0xfee11085c28777 0x12e41dd84f186ba 0x1b241488295096e 0xba436b43bb8286)) (q (w 0x1862364c29f0542 0xeec12386cb86ba 0x7bc014817a8777 0x5ea36bc1ff01da) (w 0x5ee0de820d0062 0x1b5a106c4090919 0x50c2e6847f09f2 0x1cbe0bf817b037a))) (q (q (w 0x10141ff848d0c8d 0x1bbc14c81a30342 0xd5c19847338e3e 0xbac20185f908d2) (w 0x50c3994331880a 0x29404983308e6f 0x185c21186128663 0x182418c86b88e77)) (q (w 0x192432085150e52 0xd5c1b086b98c9a 0xbc014817900ee 0x1b240d0865b0356) (w 0xa2436b86ef0662 0x1cdc25b84b9050e 0x98c132825b041e 0x5ec110872f03de)))) (q (q (q (w 0x5fc1dd8255037a 0x6ac040417b8286 0x3a432386b90342 0x12dc25c82890772) (w 0x1c7c39986ef03fe 0x7bc1b083570286 0x98412d826304aa 0x5842ff86c28103)) (q (w 0x80412382110c22 0x20410880e103fe 0x5ec0f7873906ba 0x384229870c8103) (w 0x11cc109821704c2 0xd740bd81ef0102 0x8842e6408186ae 0x5ee0dc86ac81d3))) (q (q (w 0x5ea107c02b07c1 0xa640ff820503e2 0x20604084f0850f 0x802144c46503f9) (w 0x6ec250433188ca 0xeee0bc82168773 0xa6414b826108fd 0x114c123864688a7)) (q (w 0x12dc30c44538532 0x7240a1835d08a6 0x9f2040c4f10102 0x9d413744538456) (w 0x11fe0b0820084df 0x128425cc1c10425 0x9d6237847704ea 0x7bc10c81bd042d))))))) (q (q (q (q (q (q (w 0x115c23d81a109e3 0x111c26582d08cb7 0x862265c3190846 0x13c422946ad88e6) (w 0x1bdc10044538432 0x89411085ba8d73 0x132e15b84ca8d87 0x206040835d0bb5)) (q (w 0xd12364c26f0431 0x1b8c22946d78d9a 0x114e0f781ff09e2 0x202364c46f0d91) (w 0x11bc10c4081844a 0x2041db46e384ca 0x7bc13a86d88103 0x14440e5861684eb))) (q (q (w 0xa40178076876f 0x1c3601882128def 0x202271c4f309c5 0x91c2be4081844a) (w 0x15aa279c1490dde 0x2042b684f30442 0xd742d44081844a 0x8f40d047298102)) (q (w 0xe3c2a9472f8496 0x1cbc0dd86fe8e67 0x1cf613182108e6f 0x8842cf473f82ce) (w 0x1d0e114851e8e83 0x1b9a040c0810e52 0x1ca625384a3085e 0x19d60f780bf0ce9)))) (q (q (q (w 0x1d1612181e30531 0x1b9c0d082710945 0x118c1ff848c8dcf 0x91c14a81ff050e) (w 0x129422b84a6850f 0x6c0d58164894b 0x1014241401b8292 0x10fe200843e8357)) (q (w 0xb1221dc4010875 0xa7416442c5853a 0xefe15083be8593 0xac2163c29d058d) (w 0xa6c15942b18536 0x5f60a5817c8567 0x1072165c29d0595 0xffc20f441d87fe))) (q (q (w 0x5960a48164883f 0x1aea0b1c14902c5 0x8cc04644838802 0x5ee0a4817a811b) (w 0x194a119c4010879 0xff4212443d813a 0x109606686a487fb 0x1bb2253c24f0e29)) (q (w 0x674124465388e6 0xa3e14787368493 0x1aa352c1490d4d 0x133c16c406b801a) (w 0x17e400942d989ea 0xb8e1718012899f 0x4a14fc29f0025 0xa74009429b8536))))) (q (q (q (q (w 0xa861508012853b 0x4a16ec2dd0025 0x162400942e985d2 0x16262fb801289eb) (w 0x4a2f7c5ef0025 0x17fc00945d78bae 0x17e630080128bef 0x4a2fdc5fb0025)) (q (w 0x16fc00945f18be2 0x149e29380128b7f 0x4a2f9c5f30025 0x143c00945a58b4a) (w 0x4e2a380128a1f 0xbb2008c01105d9 0x1c17645478ade 0x3600682ec800f))) (q (q (w 0x133a176c5790a8d 0x53c1df44cf8af2 0x2360a6808c877f 0x13d2150c14f0541) (w 0x15dc2c444f58ace 0x15be2b885ee8a8f 0x17da2c4c56d0bad 0x15fc2fc45d78afa)) (q (w 0x17de2bd85fa8bdf 0x16fa2f8c5730be1 0x146c29345bf8ad6 0x17ce2ba85f28a4f) (w 0x143a2d2c5690b49 0x14fc00945058a0a 0x143e32982108027 0xa3a2fcc11f0dbd)))) (q (q (q (w 0x12bc38942838506 0x1ae000806a851f 0x17ee06080bb0b11 0x80435c801902c9) (w 0x30405d829a8bff 0x194e23983e08c03 0x6bc24746a782e2 0x1a8a36fc41d0d77)) (q (w 0x8742cf46a384de 0x169c15b85b08ddb 0x128c0e2827a8e27 0x16c213dc4770daa) (w 0x80238ac5b50846 0x1d1e0f7873782aa 0x1ad635a816f053d 0x13d236fc6df0915))) (q (q (w 0x16923a4c0c10176 0xa5a3a5c0c10176 0xa0e397828304d2 0xa540ea81e10e61) (w 0x98414b47318532 0x1cc439781d50e9b 0xa0e14182948e9f 0x11d406986f7042d)) (q (w 0x6e40e180768def 0x1d4e00f81fc8ea3 0x684124c24903e2 0xa6414a84a70372) (w 0x6b420e4755850e 0x123c0fe875785fa 0x1d6622b845d091a 0x124c24781a70d55)))))) (q (q (q (q (q (w 0x1d6e23b84a28d57 0x5923aac2470ea9 0x7f40ff801f035a 0x1d76249848f08c6) (w 0x9260f8824903fd 0x7860f081d50341 0x1d7e28585cd0ad6 0x7bc06882630429)) (q (w 0x45c14a476188ea 0x1d96236875a8ec7 0x1d9e2e9826b0aa9 0x1d9c13182650ac9) (w 0x1da617e841c8ecf 0x123a3b5c1bb0341 0xbf4247476d88f6 0x3400885888edf))) (q (q (w 0x12bc3ad4771800e 0x19c02e80768ee7 0x1dde257867a8eeb 0x1b523bcc1ef03fd) (w 0x9dc3ad477b8956 0xa4c12187288efb 0x175a3bfc4b104ca 0x1de23c0c0d30196)) (q (w 0x91c3774783848e 0x1e1e13282928f0b 0x17442dd84b50b9d 0x80c231848e8f13) (w 0x12bc2f3478b848e 0x12d4325478d8956 0x1932325c78d0bd6 0x192c32485e90962)))) (q (q (q (w 0x1e3e193833e8c97 0x5923c8c0230535 0x342a347938822 0x8623cac0070022) (w 0x2ac2eb479788ea 0x91c2be871e8f33 0x1e7612a84988f37 0x1dc23c8c1490f21)) (q (w 0x104433d47718bca 0xc8403e479f849e 0x19a625586688643 0x1e86215817507b9) (w 0x1ca23d1c4ab0f3d 0x11bc132877f03c6 0x342f8477f8962 0x17c63108011000e))) (q (q (w 0x128a3d2c2610525 0x11dc255879f04de 0xed636883b48f4f 0x1ca2368c71b0935) (w 0x123238dc4b104be 0x714373472988f6 0x1d963cf87650daa 0x68436c84110919)) (q (w 0x1eae00687908f53 0x78e0f181d70341 0x1eb60a6814903f9 0x4a3cfc79f04bd) (w 0xa623d7c0a90156 0x342fb47b183d6 0xa722fbc6450022 0x13741d847b38132))))) (q (q (q (q (w 0x2643d743b18892 0xefe20183be8893 0x10ea3a9c75303fd 0x19c424b47af838a) (w 0xdf403d4671875e 0x13c436c47b5881e 0xcf619e82028f6f 0x12343a9879303f9)) (q (w 0xaca3c9c45708ba 0x5a410947b985f2 0x1ef61af858c8f77 0x11cc2ca86510b16) (w 0x2cc05b851d0b06 0x1cfc2a847bf89a6 0xd1405887bf07a6 0x11bc38384d309c6))) (q (q (w 0x134e23985950682 0x1cfe09383170765 0x1f403f801500c9 0x1f0625b82868f7f) (w 0x122a3e1c46f0dfd 0x69c0f647c58812 0x99423782828f8f 0xa643e384928507)) (q (w 0x1cbc0f1874c8f8f 0xeea396c72d047a 0xa410747c988e6 0x199e1d48666841f) (w 0xeba3e5c2b70da5 0x112c3bb44c38986 0x1bfc217872f0526 0x1f3625782828897)))) (q (q (q (w 0x1cb23e7c4af0dfd 0x82424c472d896a 0x1f4632a865d068a 0x1d223e9c31b09dd) (w 0x141a3a4c1ef08fe 0x45c0a081c90fa6 0x1d623e9c2950526 0x1ae40b247938f26)) (q (w 0x19d42a847d58402 0x1f5e2c787070716 0x1e0a3ecc4170921 0x1f6e2cd85810d1e) (w 0x166a3eec3550b19 0x1a3c0ff87df848e 0x12a23f0c45d0b02 0x68c23181f10ed6))) (q (q (w 0x1f7c14881ff040a 0x165c1b18581014a 0x1f843de86670ace 0xe2c2a8813504d6) (w 0xe1c33385910b1e 0x5741e341a38fba 0x1f74383476b881a 0x68e33385910346)) (q (w 0x1f4a3eec7df0b01 0x102420b859904be 0x101c2b385970b26 0x166c2578477091a) (w 0x1f4e3ee86670b22 0x141c2cc81410f61 0x1262283c317062a 0x197409a855104b2)))))))) (q (q (q (q (q (q (q (w 0xa523d8c3ab09b2 0x136432e87b10f3a 0x199c2c885070756 0x160c0d187bd0b16) (w 0x1f4c2ce87dd0fb6 0x16341aa858e8a0f 0xc541d584d90fa2 0x199c2c884b50b32)) (q (w 0x160c0d187bd0b16 0x1674283859b0fb6 0xf0c3dc41a38fa6 0x119c248833f0046) (w 0x1a3c10281ff08c6 0x68c1b8859b0b1a 0x68e2c087dd0f7a 0x1a3c32787790b01))) (q (q (w 0x842283c1a30b0a 0x164c0b382550e92 0x139427e83d50932 0xadc32884d509ae) (w 0x11cc23785950b3a 0x164a3d8c3410fae 0x1b643d884f10e92 0x165c32785810d1e)) (q (w 0x162c33385910ace 0x141c0d185850f7a 0x11d406287b68ccf 0x199c2c7864f0b02) (w 0x16142b385970a0e 0xef41e341a38346 0x68e0d1859a8a0f 0x147225cc1c50971)))) (q (q (q (w 0x7b2327c1a3044e 0xa4c0dd81a703c2 0x199e2b385970f9e 0x1142347c79f0895) (w 0xadc1a347498622 0x1ec61118582868f 0x1ede12683810cc9 0x20c07f836701ed)) (q (w 0x112c333810d046e 0xa0c3c187770eb6 0x99423786e303de 0x16042c182470cd6) (w 0x166c25784770446 0x68c28e85670b2e 0x13d2141c64f0b0a 0x85410980830062))) (q (q (w 0xebc26984da8897 0x163c2ca83710846 0x115c23a8473091e 0xa0c2ce87630896) (w 0x1d4c32785850f06 0x1604111858303de 0xeba26dc1a30a3a 0x6b4249837104a6)) (q (w 0x96c2a881a10236 0x165c12a826304c2 0x8342cc46678ace 0x112c26d84570f26) (w 0x1e0c141859d0cce 0x1d4c32785850f0a 0x1604111858303de 0x125a26dc1a30a3a))))) (q (q (q (q (w 0x165421184d309f6 0x112c23a84730b1e 0x5742c944d383de 0x134c130825b0342) (w 0x1d4c26d84b50b32 0x159c2cb87830f0a 0xa0c2ce864f0b0a 0x1604111858303de)) (q (w 0x1f7c2cd81a30a3a 0xa0e32785850b02 0x1474269c2270b09 0x78414844db8346) (w 0xe342a84595826e 0x193e13282630b3a 0x454089813101f5 0xe343b085508ccf))) (q (q (w 0x136a2a8c59d0e0e 0x1de2383c5810fbe 0x112e0f787530896 0x193c2a8846f0e0e) (w 0x136c11185810b06 0xa0e0d1851d0506 0x136e0d187b10a39 0x166c2a8c3770925)) (q (w 0x98412d81a1035a 0x159c2cb84db0dde 0xa0c2c8858d0fbe 0x112c1bb86be89b7) (w 0x136c11185830b36 0xa0c2c881a30a3a 0x166a225c58d0fbe 0xa0c2c8844b096e)))) (q (q (q (w 0x112e36687188507 0x160226dc1450e9d 0x68c28e84d30506 0x7fc0f987908347) (w 0x1292141c33f040a 0x71c08944d3885e 0x88c2de4567894a 0x193e0b082028b07)) (q (w 0x81215cc2b907b5 0x109c24f46bf82ae 0xe4c25246cd88d6 0x1d3e12684928e0f) (w 0x1d8e216839f0949 0x12323d8c3810921 0x1ee620b84770496 0x1ef6099805101d9))) (q (q (w 0x128a3e9c2b10791 0x63a3d7c49f0f5e 0xb041a747d7808a 0x1f6e12e82908583) (w 0x17f42fa82470d7d 0x1f7e08d83ae8fbb 0x1ca23f0c1e708a9 0x6e422847298812)) (q (w 0x1f960d8841e8fc7 0x1a7a3f3c3bd0791 0xc1425247e9896e 0x19cc24d47eb8606) (w 0x1d9625587648937 0x1f723f6c4310899 0x161c2ea85a3014a 0x14942de8221043a)))))) (q (q (q (q (q (w 0x1fac22845838b06 0x160e2c185ec8b7b 0x1f7626b84fd0931 0x122a3f5c4750435) (w 0x1fbe23b84090956 0x1fc61bb84ad00f5 0x8023f9c171042d 0x19541a147f5814a)) (q (w 0x7bc0ab87f48fef 0x168c2fa85870ff3 0x1e0a2c3c583044a 0x17542d185f5814a) (w 0x17b42c185fd0b0e 0x161e0f782008b07 0x168e0ab80930401 0x8da2eac46f0e09))) (q (q (w 0x55c2c340f381e6 0x24c050856e8bdb 0x55c0f881fc8bfb 0x1a260e786888e0b) (w 0x1fee0b681d3031d 0xf6a3fec4730425 0x8c0b147ff88d6 0x200612885448047)) (q (w 0x149a401c3bd0d4d 0x14d4003800d0022 0xcac04c86e0900b 0x201e11780fa8dc3) (w 0x6823e1c26f0f85 0x123c24581af0456 0x191400385f69013 0x7c00b81868bef)))) (q (q (q (w 0x44640381109017 0x201e18b811d0765 0x10ea401c3eb1005 0xeaa0e3c1c7061a) (w 0x28423f430d89b2 0x203613087ba8757 0x1a6239bc0ab0e6d 0x2843a3469981a6)) (q (w 0x204613086b0901f 0x204e0b7808901a9 0x1232391c1750e45 0xa521bcc379083a) (w 0x11ac37f4815826a 0x138c1e94817884e 0x20663e884d889c7 0xac21e9c6d107a5))) (q (q (w 0x2c41a746d185f2 0x1f6e09a87da9037 0x3b240ec2390e09 0xa9c19f481f808a) (w 0x3b402a83629043 0x2096217872e9047 0x1c8a036c1d100d9 0x2c41a2472388e6)) (q (w 0x1072413c3890422 0x50414c4829834e 0x14962c185249057 0x1ee22c1c3010fc9) (w 0x12ac40b47b9895e 0x17f605285fc8fcb 0x1fea34cc4750d31 0x12bc35247fb87de))))) (q (q (q (q (w 0x1e9e23787a68d4b 0x136a3cfc4b10f3d 0x12c434744db896e 0xe9417283a68d1f) (w 0xf7c22c83e2874b 0xf7e11281a2874f 0x1d921f1c1f30b45 0x5443c245a388da)) (q (w 0x1eae00887aa8ecb 0x2a412884ed0d51 0xbe424946a98702 0x1df6237877c902f) (w 0x14c21e8c2b707a1 0x88411485c90bea 0x1e5631b8794905b 0x20be23b846f08d1))) (q (q (w 0x20c6208824f0925 0x3ea3d9c0ab0f65 0x3ee0898115025a 0x81408ac2470c75) (w 0xfcc2c1412d82aa 0xabc38183cb004a 0x8141988247025a 0x4b6052804f02aa)) (q (w 0xa6c1c2c385067d 0xcfa2c1c2dd05d2 0xe2c31348338566 0xe242b24835871a) (w 0x1e6a2aec8350aba 0x160c0188187039e 0x55c100814d08ce 0x294072811507c6)))) (q (q (q (w 0x3961228247025a 0xa340c3816b0f35 0x119c2c1804501da 0xf8c0ab8201029a) (w 0x914123812d014a 0xd9c41940e581ca 0x452146c3a305be 0xacc1c240e581ca)) (q (w 0x1afc3eb8546822b 0x73c05281ff03e6 0x1afc0b58546870b 0x159605281ff03e6) (w 0x15743ebc4350951 0x2dc2614833870e 0x20d62e4861f0ac2 0x20d42ae825f1065))) (q (q (w 0x71439548338336 0x35e076829101ae 0x124414687d70975 0xcfc15982f905b6) (w 0x45c145883306e2 0x6141fc87db01ae 0x66c0e78565070a 0x1afc1aa835f025a)) (q (w 0x118c22e87790f5a 0x7fc0f9846708ca 0x294072820502a2 0x8140ff81f10cfe) (w 0x1a2206bc0a501ca 0x61614c82870c8e 0xbac1ff848d0229 0x1a7c31d428b85c2))))))) (q (q (q (q (q (q (w 0x97c2ae883506e2 0x4d414586890526 0x4b40c28117027a 0x118c3d686bf06be) (w 0x5440ff81f108ce 0x2940728779040a 0x18da06bc0d706aa 0x61605280e50d7e)) (q (w 0x35c35f84b50c75 0x452145c0e5014a 0xdc16282db05ca 0x157441a41158b06) (w 0x1fec08a869f06e2 0x38c075825f0386 0xa4c3748117027a 0x6843ed828b0d1a))) (q (q (w 0x54406b81e7030a 0x118c23381f303e2 0x7fc3d68779040a 0x4b405280e50d7e) (w 0x18a206bc35506be 0x38e06b80a50d7e 0x35c07182470c5d 0x140c091853c81af)) (q (w 0x46408e850081c7 0x19cc38c40e381c6 0xecc17783ae81cb 0x4b61b383a2822b) (w 0xf720c2c659042d 0x70e1de817107d6 0xa2e30483170a29 0x11ec10b81690341)))) (q (q (q (w 0xf4a146c45708c6 0x91c28f42ef8846 0x1a7428e43858526 0xd9c185880487a7) (w 0xbf438d87cf0a07 0x1e7c12387770cd6 0x1e4c3d185350a36 0x14d43cf83d302fe)) (q (w 0xf4e12384af0a36 0x12bc3e785030eb5 0x91c3bb866b05fa 0x12bc10683d28a07) (w 0x14aa1e9c24708ee 0x159617e880506ea 0x68440e82210a39 0x146c29a81a7083a))) (q (q (w 0x12bc2b28439070a 0x1484123877705fa 0x140c1e9866b08de 0x145c08c84c2870b) (w 0x146405b852b0f6e 0x20141c9839f0a5e 0xe14252838706ce 0x11bc23685210a5a)) (q (w 0xbf41b884af0a06 0xe1612387770cd6 0xe1412f87b90a61 0x205a1c2c5350a36) (w 0x11e41c142f785ee 0x1f3a1c9c48d0926 0x640c443d3904a 0x118c2454019831e))))) (q (q (q (q (w 0x140e3a181a28987 0xf8228ec14b0de5 0x11c40b985658586 0x1a8c0b484de8b07) (w 0x9bc25444df8422 0x18e0d880628ce7 0xcfa379c4730fe5 0x11cc0e1472b8156)) (q (w 0xffc202848c8e87 0x1fce01582c68f27 0x1de240bc3e707b9 0xd41ed4825814a) (w 0x304267483387ba 0x12bc3c948378176 0x20e60cd86470f36 0x11a241dc0d70c29))) (q (q (w 0x100c202832708ea 0x1e6c3c9483d83de 0xf1241fc6470336 0x1f3a011c3c70046) (w 0x284267484188d6 0xbc07d48438126 0x68a017c0090062 0xe0c24840818102)) (q (w 0x1014323883f096e 0x21161ff82eb05c2 0x66c31b867f078d 0x211e20183ff033e) (w 0x16ca03cc06500f1 0x2fc1084847908e 0x212e1ef85e49093 0x139e27384d70db9)))) (q (q (q (w 0x179236ec45d03f9 0x20f430a484d843a 0x1954328483d8b66 0x214601a82c8909f) (w 0x392429c0a503fd 0x1c6242ac389062a 0x216615b88578d9e 0x1004202846f0df5)) (q (w 0x58e00f81628803 0x1bee29a82290b2d 0x100242dc033058d 0x19fc3c24401895e) (w 0x88c2f285cd0b66 0x67c0cd8647044e 0xa5a29ac5350df6 0xd7430a46fb84c6))) (q (q (w 0x1cdc30a485d8a6a 0x18560f78535106e 0x2112316c85d0c59 0x14d412385f5087a) (w 0x12d441f484583de 0x20ec2f2483f8c8e 0x3a410e859710bb 0x19fc3fa485f8b9a)) (q (w 0x1e4c24582510706 0x21142f284bd07be 0x67c0cd840503de 0x14d41ff82eb05c2) (w 0x18b432384410752 0x14d42d9885f0b66 0x211a170c62d0752 0x11cc100817d0306)))))) (q (q (q (q (q (w 0x66c0f782191086 0x14d405f8211005e 0xb9c31683a90742 0x16cc0cf82eb0682) (w 0x211c1f98636805f 0xbc13185e507be 0x1792017c2e10c8a 0x173410e85b3107e)) (q (w 0xbe1708645005e 0x23a0bec8450c8d 0x210c26786af01f2 0x116c323816f101e) (w 0xf7c30a82190422 0x7bc0be85e504fa 0x14d4175819f0336 0x16ca017c5b3005e))) (q (q (w 0x3a410e859710ba 0xea429a802f0b9a 0xf8c308402f8c5a 0x20dc23486b50656) (w 0x100c2bc8405101e 0x7bc29a802f08de 0x191a0bec5b31096 0x5f6017817d0802)) (q (w 0x20e40be884d0b99 0x1882017c02f0b66 0x1732017c02f107a 0x5f62f2802f043a) (w 0x20ec2cb802f01d1 0x5f431683a90a6a 0xac1a7402f8b66 0x5f6123880081d3)))) (q (q (q (w 0x1e0c3c2801f015d 0x174433585d2803f 0x17243c1863a8307 0x11cc23786428337) (w 0x52c364419f842e 0x67e01781ef033e 0x8662e086750ab1 0x1f1204ec09d0d5d)) (q (w 0x12dc14c427d88ee 0x2742dd42e1848e 0x14ea173c5e90a8a 0xbae28f8539070a) (w 0x1742173c2e70a45 0x196a1ffc64d0dc6 0x5e41f04401805e 0x115c3ce82148807))) (q (q (w 0x9840a581a0880b 0xbc10a821704b6 0x14d60f786b6899f 0x50c25b87ad050d) (w 0x1e0c12385210b8e 0x15e621583e48ab3 0x16822cbc2630529 0x1e0c29042e785ce)) (q (w 0x9342dd45b38a3e 0x9942b645cd8a86 0xbc23786ff0f86 0x9942b6826e8bcb) (w 0x12241e54615805e 0x178413e85e68c43 0x1fbc2da427d8bd2 0x18b62dc85af0b6e))))) (q (q (q (q (w 0x18de2dc87830ba5 0x1932322c79b0409 0x9943b946478c6e 0x12dc318465b88de) (w 0x5340a582128c63 0x12bc25685de8cff 0x12b431885ea895b 0xef42138816895b)) (q (w 0x994251463188d6 0x60c2cf46af88de 0x177c3c285ac8307 0x175a35ac62f0b8e) (w 0x11dc35747738182 0x1abe2dc859f0b42 0x155a3c9c45f0789 0x1e7629185eb0cea))) (q (q (w 0x16e42d084af0d5d 0x97e017825e8d5f 0x1aa0d0c02f0341 0xbc12e406b805e) (w 0x1a9601786a484bb 0x902287c02f0a1d 0xbc11d4241805e 0xa3e017828e8477)) (q (w 0x5ea392c02f0e49 0xbc137417b805e 0x1cbe017872e84df 0x1b9a36cc02f0db1) (w 0xbc22946e7805e 0x9d6017827488a7 0x1a8a364c02f0d91 0xbc00346a3805e)))) (q (q (q (w 0x1d560178754800f 0x1aaa398c02f0e61 0xbc0f046ab805e 0x36017800c83c3) (w 0x1e9a008c02f0021 0xbc2d147a7805e 0x1ea601787a88b47 0x1a3a38dc02f0e35)) (q (w 0xbc0f1468f805e 0x1e7e017879e83c7 0x1f32396c02f0e59 0xbc2ca47cd805e) (w 0x136e01784da8b2b 0x1f0a400c02f1011 0xbc34447c3805e 0x1f6e01787da8d13))) (q (q (w 0x19ca3d5c02f0f55 0xbc28e4673805e 0xf4e01783d28a3b 0xa3226fc02f09bd) (w 0x1e742dd402f805e 0x14bc09c8518851b 0x1c2d2455f8abe 0x202606682108f3b)) (q (w 0x16fa407c7790b8d 0x12e433948178e72 0x91c3d687548ce7 0x20de35785b68eab) (w 0x20e600380110b7d 0x1c7a41dc0110bad 0x343ce483d82d2 0x76c12f479d8022))))))))) (q (q (q (q (q (q (q (q (w 0xf1a41fc2950532 0x622206c153081a 0x52c40b484387e6 0x3c0a680050016) (w 0x9743448290902f 0x1a940f88688908b 0x91c3d6820503fe 0x211e11e86888d4b)) (q (w 0x154c09a86a1107e 0x1a72350c4af0ad2 0x1a2414b479f8f3e 0x1eb4257879e9097) (w 0x54c0c8479f848e 0x11ec1bc484d8fb6 0x129c34486ab103a 0x91c170868d039e))) (q (q (w 0xa5412d868885c3 0x1a243a643798532 0x129e1bc823d0e5e 0x1b64269c27909a5) (w 0x11740f8827a8e9b 0x1d4088811290bb 0x42c4094075817a 0x6840fa82370426)) (q (w 0x1f9a085c46f09be 0x3441d411187d6 0x10241e644df800e 0x52410043cd87e6) (w 0x9e43ad47e7829a 0x12940e381129027 0x1b9c0d0846b04e2 0x159e13c85669077)))) (q (q (q (w 0x19ca42fc4170919 0x1f5a339c47708de 0x20ea3ebc46b04f2 0x87429045678ace) (w 0x1d34334483b844e 0xfdc0c746698956 0x55c088474d83d2 0x1eee13787ba90c3)) (q (w 0x1c3e0a5870f042d 0x43c12081d100ed 0x40e02d8103020e 0x43e15a88030e25) (w 0x7460e981df0341 0x3ea0efc8170f99 0x3ee0e3843b05ca 0x1bba0e3c1390aa9))) (q (q (w 0x9b40d0424182ae 0x200c321426d84e6 0x1bee42386fa8c87 0x42a423c2eb0a45) (w 0x99414981cf03b6 0xffe1ff85b68217 0x1d6c37f830b0745 0xe641cf877090c7)) (q (w 0x5ac039803690cb 0x16b42f68628806f 0x52c35b856a80e7 0xf8c28246b7829a) (w 0x114028804f0a26 0x219e0fb85a48a0b 0xda3b9c7730ba1 0x9c0c34037808a))))) (q (q (q (q (w 0x20e6006883890d3 0x1bca435c25b0341 0x1194353486d83de 0x16cc29c486f8de6) (w 0x5c43fe48718a46 0x3c6078884490e7 0x7940304845820a 0x2114080829105fe)) (q (w 0x171a030c0f104ba 0x12dc17040f1838e 0x33406385888203 0x1b640b482730422) (w 0x71e2b687470ef2 0xde2139c16f1011 0x1e0c2a142e18df6 0x13b434f46fb8a9a))) (q (q (w 0x8dc0d044ed848e 0x8442c48169010a 0x544136802f04e6 0x7bc2b686ef0ea6) (w 0x9b4358402f838e 0xbe017824f0db2 0x21625b813905c1 0x20741fa86890321)) (q (w 0x2f4076413982ae 0x76c12e42e1808a 0x21aa0edc8150532 0x1eb4080480984c2) (w 0x5ac0228186902b 0x197c1f9844c908b 0x13c2435c5b50b5e 0x1b64377487588e6)))) (q (q (q (w 0x1ac4063852690ef 0x1ae436c826d04e6 0x146c29c87470ef2 0x21223a3c51903de) (w 0x1cc2e3487984da 0x200c11981c280e7 0x195c1a141c388e6 0xfbc4374657856e)) (q (w 0xfcc204879290df 0xc441d947938f8a 0x1f1e39787c690f7 0xde439281cf0475) (w 0xde626e84468477 0x7bc35c84cf08a5 0x1c96406871e888f 0x2ba406c86901a9))) (q (q (w 0x2be04180010182 0x63a392c1ef0e49 0x54c0fd47f38fe6 0x1d36029874c90d3) (w 0x63a215c42b07b9 0x114243ec1d302d6 0x1043ba44318862 0x21fe25987c48eeb)) (q (w 0x220620483f3078d 0x4020fdc1fb0341 0xa240fd41018286 0x6440db86d90e0a) (w 0x1174409418d831a 0x64610282010db2 0x9ea0dbc0b90b7d 0x8fc12387e70322)))))) (q (q (q (q (q (w 0x646100845d040a 0x6360ab86b30319 0xf241e380210da1 0x8140f8867c83f7) (w 0x7743ba467d83fe 0x150412685a08da3 0x1dd621c84a88e0b 0x8ea409c2dd0839)) (q (w 0x13cc2b6413f827e 0x13c02282a08477 0xf8c1f9818d1102 0xd9c1c1404f82ae) (w 0xd9e0ab86dc8543 0x91c35280e7107d 0xc1c0e887f28707 0x1bcc43781f50cb2))) (q (q (w 0x2f40db44f382e2 0x1fce390829c836f 0x20fe06380cd0bad 0x85a437c32308a9) (w 0x7740c348838176 0x776028887902a6 0x212a37cc1e50df1 0x76c125823d04ba)) (q (w 0x73c35541db826a 0x19ea425c6c7049a 0x20241494879882e 0x221e0f38411110b) (w 0x42e25384770215 0x40a444c12b098d 0x1442b581b70136 0x7341bc88888137)))) (q (q (q (w 0x2f42c441038636 0x13741d941b78172 0x22042bd41cd8886 0x6e435544438292) (w 0x142c3af882a89bb 0x20ae3dc825e8d57 0xc2c3ad48818946 0x782444c4770942)) (q (w 0x4dc3988297047a 0x21e4373413784c6 0x1b9e3ad82790db2 0x19ec14a81a704bd) (w 0x69e126813d0d8e 0x972363c41104bd 0x21e624682930822 0x3b22cbc1350b2d))) (q (q (w 0x5841e44047808e 0x73c14942a98552 0x1eac18e84549117 0xf1423c81e3054a) (w 0x1a240c742a5878e 0x117c15246b38d66 0xa96204820d0e52 0xf723d5c4351081)) (q (w 0x14740c44841886a 0x20740ab88690d12 0x197438c488d877a 0x2246041850e911f) (w 0x5c43b288090ff9 0x97c3d5489383de 0xa923d5c72f0496 0x1d9440442a587e2))))) (q (q (q (q (w 0x2d405980f0912b 0x18a4042856081e3 0x19fe131867e912f 0x210244cc72903c5) (w 0x210623581a10a3a 0x68428e843707b9 0x115c23c847b0ee2 0x10440d0489b8ada)) (q (w 0x6162398184913b 0x141a15cc4290571 0x101c222450787ce 0x10ec37f44458926) (w 0x1bfe136850e8877 0x1df41cc839f0bed 0x10ee444843a913f 0x18a21ac4350e45))) (q (q (w 0x7bc39b40638602 0xeae0f783aa8603 0x1e82221c14f0885 0xfb415c473788e6) (w 0xe761ce85a28573 0x1c3a0cfc495033d 0x81c0ef45a3829a 0x19f63d6867c83bf)) (q (w 0x21720e3c783038d 0x2403a470f83de 0x1d60c986728013 0x221a0d3c4af034d) (w 0xfac4464673896a 0x15de2bb88968f43 0x1012229c7e708a5 0x12bc085440588c6)))) (q (q (q (w 0x13ce1f784f28217 0x18242ec45f1135 0x4bc04d40618262 0xb4c43e841c8137) (w 0x68417c82b305aa 0x6b40b287ad03e2 0xcfc1e182830002 0x7fc231849108ce)) (q (w 0x94405482050702 0x94612388148263 0x22097c12f0da1 0x65c03a400985ca) (w 0xa0e257838280eb 0x227204dc0bf0135 0xace247849308f6 0xb4e24688290531))) (q (q (w 0x200c279830710b5 0x57420042d58e86 0xbe60f7820d03fa 0x1dd2183c76f0cf5) (w 0x18c21c1c39f04f2 0x1d520dec7e5037a 0x1b6433e43c38286 0x1e8c13787e489e7)) (q (w 0x116423282148c63 0x141c0d4802288b3 0x89c28f4023877a 0x116605f84588353) (w 0x141e36c876d0341 0x70a33ec45f091d 0xde41d941c3838a 0x1b46132888886f3))))))) (q (q (q (q (q (q (w 0x13fc12681230a2d 0x146c1318137052a 0x9343984137822e 0x46408e851709fe) (w 0x146c08b81370a32 0x9361c0874e826f 0x10123a7c7ab0cc9 0x1aec03d44058712)) (q (w 0x5d40d046bb88ee 0x16c05381068eab 0x105415583ca814f 0xa5426e82988edb) (w 0x79c339845489bb 0x6a60d485a088ab 0x1dbe1de81590e05 0x16ba0e1c1c30e85))) (q (q (w 0x19fc2d1474387d6 0x1ff401988668b47 0x21a43b788090422 0x16bc0b883bd1006) (w 0x6a42d187430b52 0x167c281834108e6 0x25c07741a98446 0x3be0d4851e812f)) (q (w 0xbb400680110535 0x21ea0d4c2af0556 0x2d438045a389b2 0xb6c16f83a2816b) (w 0x1c06111859e8cff 0x1d0e1ba837d0f39 0x1c9e24b87270685 0x1dd6077835d0b59)))) (q (q (q (w 0x16a23d1c8090a1d 0x11bc36847758eea 0x1eae0b282028da3 0x19fc43183750dbd) (w 0x11dc237865b04ca 0x10ec08686b08cff 0x9ac23784a70cb6 0x1ddc3638292821b)) (q (w 0x8341ba87948d8f 0x1f963da84770cca 0xdc424487490759 0x12242de83a2875b) (w 0x8a1d1c4a506ea 0x18b2011c40907ce 0x78c0d0842f0746 0x92c11e856904be))) (q (q (w 0x12261a083a9048e 0x59432282210b01 0x117411b80f70006 0x79c0eb81e310c6) (w 0x8341a086c704be 0xe3bb841108ee 0x5240cb86450ad1 0x1e7c3d540038006)) (q (w 0xa07bc7770822 0x3dc2b440038752 0x167a07bc14d000a 0x218c23780030d0e) (w 0xce420880f704be 0x19943bb820d06ea 0x1edc23b83a90912 0x115c2bc40038682))))) (q (q (q (q (w 0x1a7c418867d0a0e 0x88c29d40f7848e 0xea4110859d01ae 0x8842c244898b72) (w 0x10bc1a083a303a6 0x19541a385d883a7 0xeb422684d907e2 0x9f420481d30372)) (q (w 0x4641c583a90bc2 0x155c05b86a90a8a 0x15b42d086d9085e 0x6f42f041d38bce) (w 0x15b436c81d30bc6 0x17820dec5a10bce 0x179c23b81bd041a 0x6841cc84d2837b))) (q (q (w 0x92c11e85690f3a 0x1f941358763048e 0x74e13587b50ec6 0x68440e82210b31) (w 0x129421c86390f72 0x17dc44f839f0b9e 0x15ec335837506fa 0x74e13581d30b6a)) (q (w 0xf2a13ec15103f9 0x118c13e433d867a 0x79c34e887904ba 0x9c43b14347848e) (w 0x1aa138c7a90ee2 0x97c1e9406b8056 0x69422843998496 0xcfa0d2c3030822)))) (q (q (q (w 0x1c006829f015a 0x10540d482ed0022 0x1e4c23c81a8853f 0x58c19f42ed8f8a) (w 0x78c21841638796 0x1b521cfc23d0e5e 0x10b423787c3034a 0x14bc0528558834b)) (q (w 0xeb6114852e8747 0x91c106846310a6 0xace39782b287a7 0x21a40e887ed0341) (w 0xfcc204845f08f6 0x9a6134870687e3 0x5240a6824703f9 0x156611385a08863))) (q (q (w 0x9b42bcc2730b11 0xc3c03582ca8af7 0x1ae17282db00e2 0x1912038c3f105d9) (w 0x39c19f42cb814a 0x91c1b3430f8652 0x9a621c826886cf 0xbaa2dec5690e5d)) (q (w 0x19ac2d74645892a 0x88c357466586ee 0x191433584950502 0xd74332829f0722) (w 0xddc3f887b70cd6 0x55c23181fc8723 0x16f2322c2470d3e 0xddc341866b04d2)))))) (q (q (q (q (q (w 0x16f61f5884084d3 0x91c13e841d0aa1 0x15461bb86df08c6 0x1cb2341c43f08a1) (w 0xe643c346c78286 0x141a1ccc46f03ce 0x74c00146df9062 0x74e0a0872c8007)) (q (w 0x1c1e0c981d90f7d 0x15b40de88650cd1 0x19a63da84410cd6 0x9c2001c4410005) (w 0x6f41ba886509a6 0x1ed423b84410cd2 0x16ba0dec0030ada 0xf7c2c985e1105a))) (q (q (w 0x1dc40d285ba84e3 0xc0de867b0ada 0x1e940ae81a08007 0x174c39488990f0a) (w 0x17ac2bf8489048e 0x1e72001c4090006 0x6961238569073e 0x15a41578601099d)) (q (w 0x91c0b185030e82 0x17ea0b1c1a30496 0x148c41884010756 0x58c2b685a10d86) (w 0x130c22b845f08c2 0x68c20487c50d26 0x1c4c01e83b482c7 0xc7408b85090b4e)))) (q (q (q (w 0x8c3ce872d03a6 0xc4428187410ad2 0x68c20481a5048e 0x69600185b88047) (w 0xa4c1d7825504a5 0x15a439681e3022e 0x14820dec1a30e82 0x214c0ae81e3110a)) (q (w 0xe240de833d0f5a 0x19ec22f8463034a 0x1024011820d0e52 0xdf41ba83710442) (w 0x8e0d1822902c6 0x155c03781d90641 0x45c09181190a1a 0x178c33b82b70cde))) (q (q (w 0x114c36c806508e6 0x12541c482f90d72 0x7bc1d585fb014a 0x148c17387710006) (w 0x8c2b685a10d86 0xdc41c0837506fa 0x68c114822102c6 0x16b2001c3df04e2)) (q (w 0xc2c8827107a6 0x8c1ef85de8047 0x10e425240038006 0x8e125872f04be) (w 0x58e29b84c709fd 0x8840cd80a50a61 0x48c27f419b8452 0x66c2d741a58a2e))))) (q (q (q (q (w 0x66e1ef85e10346 0x6f623786151111 0x1d2a0e9c17d0e09 0x1e74108830f055e) (w 0x179436887cd0382 0x205c0d087411056 0x105435d823d048e 0x9d42dd407b80f6)) (q (w 0x1ec0e0c56d0b42 0x17ac34a864680f7 0x884423807b03b3 0x1ee0cd81a30452) (w 0x91c2b480230f39 0x1e7418585e48047 0x92c12380230e82 0x88442381d90382))) (q (q (w 0x1ec1ba837d0452 0x8842e740238346 0x68c2f385f70da2 0x66c33d84150006) (w 0x8c23b848f06ea 0x11bc18d875e80f7 0x7b443184ef0332 0xa4c0a081350392)) (q (w 0x211c40b882b052a 0x101c1a082290442 0xdd41b8867b082e 0x68c03d8477091e) (w 0x1ee001819b0046 0x1ec3b881bd0d85 0xdd433d8415082e 0x8c0d18477091e)))) (q (q (q (w 0x205c415407b8336 0x8c0d18221052a 0x6f603d81170336 0x159c22e864f036d) (w 0x155c05288650dce 0x15142668119108e 0x45c0de856d0b42 0x105c20a838100f6)) (q (w 0xc23b867b091e 0x211a011c0230336 0x68c114822103b2 0x50414b40238046) (w 0x5d4413407b83aa 0x13641bc86550e2a 0x1424263831b0396 0x15a4404872f00f6))) (q (q (w 0xe2428187410b6a 0x6f6123824b0346 0x48c397807b0a11 0x1d040e985691012) (w 0x92c12381bd0a06 0x6f600180230346 0x21d433b88590bc5 0x148c1d586d90bf6)) (q (w 0x179c11486c30b42 0xc0d181bd0ada 0x6f601183890336 0x16d429b85f50b9d) (w 0x101442f850e8383 0xd1424c80b104aa 0x16c426c86550cba 0xe2418a88550766)))))))) (q (q (q (q (q (q (q (w 0x8840e087410cc6 0x72c1d841ed8452 0x123435584070636 0x13b423181f106e2) (w 0x7b405285f510a6 0x8a411081c10712 0x8f60bc87fc83db 0x14cc21183390889)) (q (w 0x202414981c9047a 0x1e140f7852702ba 0x21c429080990156 0x7040f685030a36) (w 0xc0d182290442 0x6f401183890336 0x165c1c080e28007 0x8e08b84dd0e62))) (q (q (w 0xa1a071c7ad0ad1 0x45c011874109f2 0x4dc290402381c6 0x68c11482210046) (w 0x148a001c1bd0006 0x8a436185a1104a 0xf7c0de80030b0a 0x8e052833e8007)) (q (w 0x177a09bc0a5101d 0x8a411085ad0746 0xe0018591044a 0x213a0dec1950b29) (w 0x143a0f6c64b0712 0xf520dec263037a 0x1324167818109ce 0xcfc15b81ed0546)))) (q (q (q (w 0x13c443a845b0bc6 0x178433b83ab0bf6 0x7fc36c84870c96 0x7bc1148523014a) (w 0x68c11084410f12 0xc25a85a10ada 0x172a0c0c3df0752 0xa320f6c5b10bea)) (q (w 0x1abc42381d9095e 0x94e1c383890716 0x1694157815f0795 0x844384841702f2) (w 0x2c412a84050a1e 0x195432e83450932 0x88412983b309b2 0xea400183df0452))) (q (q (w 0xef40c085b5062a 0x57e0d1874108e6 0x2fc37f824b0379 0x48c08c85090aa6) (w 0x47428441bd8ad2 0x2fc3a5855300b6 0x16423183ba80b7 0x1e8c20b805d0f62)) (q (w 0x41c02d80ed002a 0x74c2a086850702 0x11cc0af8117037a 0x94c166885903da) (w 0x6042da87410452 0x168425781d90ad2 0x8841ef83a90006 0x560cd86630346))))) (q (q (q (q (w 0x136432a865d0e4d 0x155202cc3150766 0x48c08c875f0fb6 0x7b42df817700b2) (w 0x21640ae81610342 0x1a1c23281f103e6 0x17d437d8637040a 0x12bc0e0824710a6)) (q (w 0x8a411082530302 0xea400183df0346 0x16609880a50fce 0xeac35c85fb0d91) (w 0x1f9c36184bd03de 0x17d402c868080b7 0x60400a80a500b6 0xf7c0d182210336))) (q (q (w 0xb5a00ac3a90006 0xd4014888f0b46 0xb5c18881cc8053 0xa410880270066) (w 0xa621184070782 0x7bc22b870d0801 0x12441b88670806b 0x1e2014c4230052)) (q (w 0xdac1d082db063e 0x19c0668113046e 0xa44021851903c2 0xa408b81a50232) (w 0x216429482a7006a 0x574404823d0a66 0x7bc3c285170a4e 0x12bc12380ab0132)))) (q (q (q (w 0x21c429085370262 0x140c291851b108e 0x6041a0819b002a 0x68c114822104a6) (w 0xe1d4800307be 0x1ef200ac2190b4d 0x140429e8029817e 0x26c3de40358a86)) (q (w 0x16625a87e08087 0x4ec036806f087d 0x16e227813300a2 0x21340c7816d0e5d) (w 0x167c16a85b080bb 0x1be3fc85a080db 0x4a03cc6430ba5 0x774051809502de))) (q (q (w 0x14fc29e8501006a 0x2dc1a240138a86 0x16d425a81da812b 0x26e06b85530ad2) (w 0x28e2d780d70bc1 0x33600183a9043a 0x28e00183a90145 0x13f41e8871107f9)) (q (w 0x194426a84d709ca 0xb643fd84e90c66 0x13cc31a8505036a 0xc2d780a50fce) (w 0x45405180d90a4a 0xecc18b8313062a 0x16bc098854a820f 0x41e1d7810706e6)))))) (q (q (q (q (q (w 0x144c2b080290b91 0x18e408385af014a 0xc1d98315062e 0x21b43194029819a) (w 0xd1432885c90162 0xa426c86550b5e 0x1422014c003019a 0xe0409885530086)) (q (w 0x4ac34280350087 0x334051811f024a 0x162014c0030052 0x2542d086550b46) (w 0xc1f98409009e 0xc542684035843a 0x179c06b85b48147 0xea405b80350146))) (q (q (w 0xd610e80290006 0x1104027809b0b41 0x16e440c83b2820f 0x35c04d86a1062a) (w 0x17aa089c0030752 0x213c3e885e30b7a 0x64c0cc83b309b2 0x29427983150662)) (q (w 0x15b42d085e702ae 0x87401a81070226 0xd601480030752 0x1134182874305d9) (w 0xfcc25a81e700b2 0x13c2d080598812 0x1fda089c0290006 0xecc2cf84d9021e)))) (q (q (q (w 0xea406b85b5062a 0xd401482cd0006 0x45403785ba822b 0xd401480030226) (w 0x95c367849880df 0x43c33783710c5a 0xb34220804f0dda 0x16d434b85ec8227)) (q (w 0x43c37641158b9e 0x6642de85ca821f 0x13cc2c383310326 0x1adc0878157014a) (w 0x19441a182b500f2 0x2c42fc84d90caa 0x45418a80a30766 0xb34001806f0226))) (q (q (w 0x16a03cc0350052 0xc4418b850903d2 0x1fbc42784d90766 0x1b416a866f06e2) (w 0x110c3768553021e 0x11041f98409009e 0xf8202dc2cd0682 0x172c22e83eb02da)) (q (w 0x13cc2c382010662 0x43c0ab80a50fce 0x19543288343056a 0x45418a83b309b2) (w 0xd403c806f00b6 0xd601482cd0006 0x3f401682e500bd 0xa44044822f0b4a))))) (q (q (q (q (w 0x1440f284b501da 0xe044258105014e 0x38c2d085410a12 0x47434281d30d7e) (w 0x45c1d481090232 0x16e04d85e6805b 0xfac02881e500b9 0x74c030854080a3)) (q (w 0x14428481230d0a 0xef41f5876f10d2 0x1a842dc88590b62 0x16c2a985a10ad2) (w 0xea4166802d020e 0xabc310872a80a3 0xcc417084670b12 0xf8c35f85570402))) (q (q (w 0x14406b8157014a 0xc1d4821d005a 0xb202dc117059a 0xd41668003023e) (w 0x161c2dd402d8052 0x14406b8157014a 0xd402d80030752 0x10c00940518052)) (q (w 0x144092812b0d0a 0xa401a805b005a 0x35c2ec40138006 0x874014c35f0b4e) (w 0xb600980030752 0xa600183a90051 0xd6009835f0c09 0x169c34885ed0b81)))) (q (q (q (w 0xc016803506be 0x1a842dc40138026 0x294279402d81ae 0xda01ac5530a9e) (w 0xabc14d82c5036e 0x117436d87d70706 0x11dc100819109e6 0x155c0ab80a507c6)) (q (w 0x8742d0856d0bd6 0xd0410380cd005a 0xe241c380030752 0xb616680130716) (w 0xde2aa865b0aad 0x15542a9854f0f4d 0x167c27c84f28087 0x10c3be84d30ad6))) (q (q (w 0x7bc03a40438956 0xd62aa8553006a 0xd42d786750b91 0x4c1c3838b005a) (w 0x4c1c4863d0006 0xe1c01a800280a3 0xd601680130716 0xabc0dd88450b7d)) (q (w 0x9e422e86db0952 0xf8c27982010322 0x15ac2cf84f902ae 0x7d407d405b88ee) (w 0x85435881710e12 0x2fc2ea884908b2 0x10c02d827708de 0xe1c0018477006a))))))) (q (q (q (q (q (q (w 0x14401680130716 0x16e434a85ec806b 0xb402880350ba6 0xb600983890006) (w 0x52014c21d0052 0xb4009838b06be 0xd7c30540158052 0x4c1c4802d002a)) (q (w 0x4c11188468027 0x4c103883b092a 0xa625a8346802b 0x954016c7dd0129) (w 0x12d4014869d0a32 0x14ca01ac2470a36 0x82410587a105de 0xe2428d83450a62))) (q (q (w 0x4e2021c5370a3e 0xc54294853100a6 0x195426c83b302c6 0x147c01a85370086) (w 0x148c28d853b0712 0x88c00a80130006 0x223c1b8830c8087 0xc440d885330922)) (q (w 0x61c03f807702e6 0x118c293804100ce 0x54413e80ab0132 0xa44133825d09e6) (w 0x69408c81e50a32 0xd409885370a2e 0x14ec1c4851f048e 0x4c00185230a36)))) (q (q (q (w 0x88c0218117002a 0x5600982071076 0x14c201ac0ad1041 0x148c28f82470482) (w 0x4c00a85210006 0xfd415382d68087 0x16e1fa818c80a3 0x1b6202ec0130a61)) (q (w 0x11bc0f7824f0f76 0x17c120805c80bf 0x4c29080030a36 0x264293405d802a) (w 0xe432b852880c3 0xf340c682a3054e 0x147c298815707e6 0x1b600985370006))) (q (q (w 0x1be12a86d70931 0x21b40b887fd0162 0x7bc001806d0a66 0x17429d80150a42) (w 0x14c2036c0130a3e 0x40c27f805300b6 0x1d642c84230a52 0x5c43fe81c30a61)) (q (w 0x1b422080750a66 0x147c0f7805d0a76 0x5400985210006 0x4c28f40438086) (w 0x1d1c139806080bb 0x146413b805d0602 0x10c1c4838b0a76 0x5400985210006))))) (q (q (q (q (w 0x12bc358843a8087 0x2c405985570ece 0x169a02ec46f092a 0x28c38e81f7006a) (w 0x19fc35884b90652 0x218c2da812d00ba 0xe643e7810d0876 0x12bc3db82650da2)) (q (w 0x1684357856908de 0xea41a084950b3e 0x3bc02180150006 0x1642d740358026) (w 0xad402840598006 0x14242d7805310ae 0x13641d984c70622 0x16d442a85a7111e))) (q (q (w 0xd42dc85a100b2 0x4c07785b10006 0x20da01ac043044e 0xd41c48387002a) (w 0x173a01ac043044e 0x20ba028c5bb0f3e 0x9042478333077e 0x7bc11d805f03fe)) (q (w 0x14623b878d00a2 0x17c02cc2410bc1 0x172202ec5bb0ada 0x170402480618272) (w 0x42c2df866f056e 0x91c055809906e2 0xd0440b86a50cd6 0xd400a80130006)))) (q (q (q (w 0x124113805c8093 0xd402180150006 0x20e43a6806a8093 0x11e437481c5081e) (w 0x1a7c15988310926 0x91c34e81e70ad6 0x20e41f8820c80bb 0xdc41ba837d106a)) (q (w 0x51c362831100ba 0x1a3435483a5016a 0x173c3c482470052 0xd042b585d30b76) (w 0x5400980030752 0x1a72014c0350086 0x1761238895096a 0x2c4059802f0aad))) (q (q (w 0x55c421402f8476 0x1b640e881690bc2 0x16411d805d047e 0xc01a823b00ba) (w 0x91c120863880b3 0xa400180590bce 0x182014c035079e 0x15ac263850b00a6)) (q (w 0x16642a85c10b76 0x174c02c888f09b1 0xa401a80150006 0x112c31e40598092) (w 0x5bc4094061868a 0x2c420082110922 0x2254120809900c2 0x12412387830eca)))))) (q (q (q (q (w 0xc01a83010882 0x1782030c3af06e2 0x1764286805300b6 0xecc18a831b00c2) (w 0x8ec00180490052 0x18f2029c03500b2 0x223c2f582470482 0xa402c805309b2)) (q (w 0x89c02480350006 0xd9c3ac40298086 0x12bc12387670eb6 0x9dc04c85788093) (w 0x1242dd8301038e 0xde01b80510882 0x71c21280990bdd 0x15742e985eb0602))) (q (q (w 0x89c01bc387006e 0xf3c01483890716 0xd040018015006a 0x9b413940298086) (w 0x14e0ab87848093 0x172202cc2270b75 0x15ac01a80030f42 0x16401480150b96)) (q (w 0x179a02cc0150086 0x17c028810b0c62 0x17431f40518476 0x2c4017886d00b7) (w 0x16c2f1402f8476 0x1bc2f5405b8476 0x16c0b888930ffa 0x4c1a08051005e)))) (q (q (q (w 0xc0148043002a 0xbe01a823b03de 0x1c2c0a886150ff9 0x17c08586ef0bc6) (w 0x14611d81ef02fe 0x178c12382410c65 0x16e00180350052 0x224c3fe81c30bc1)) (q (w 0x1104028805b02e2 0x4c1a0823b005e 0x7bc0018029002a 0x1640218227006a) (w 0x14444985ea805f 0xe2c11380370476 0xd0402c802f0712 0x10c00a80130006))) (q (q (w 0xa42009c029006a 0x7942df812f04ba 0x142c1c080a7012e 0x16ec2a185cd0aaa) (w 0x45c00a80030ad6 0x49c08d81210252 0x142200ac0430026 0x15640e985530df2)) (w 0x48409481170006 0x10c00981270236 0x29802a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1139527814988177495),(3,119860593524869),(4,67103020661321796974485639),(6,119860593524871),(8,119860593524883),(9,1139527810223366176),(10,1139527815927701591),(12,1044931881915957381),(13,125355601207437),(15,626461740068109465145184551058),(17,8117526774614708363417),(20,1139527815793483863),(22,4685896380920115945503),(33,1139527810223366168),(35,7416311777694326096007),(36,6752283043033209102471),(39,9335137994713458876569),(41,9335083931726855446697),(46,76473450290564168848580770),(47,77078355904214853955690658),(49,130302598054029),(56,5192923332063693573856379245240482),(57,1008899235196436534),(61,9445602264932722876561),(64,1843368),(66,76472859994753809337565343),(70,100067639189659),(78,1139511323186667673),(79,10537345173),(87,7822243731756700311687),(107,8265100717857529208985),(114,38387564200849228897583136),(116,74357129229057799958372487),(119,1139537711398584407),(120,58337386136381010359820311),(121,75564874335441879278280851),(123,42540427911503954324634333193205760162),(128,76472859994752709825937561),(136,1040457421158686884),(152,139102516584605),(155,67707705058170880068943926),(156,69218419633349396719222920),(159,77379554359464781218594973),(178,1026915284316102788),(189,105015844151461),(190,1139514621720789020),(193,990898033108434998),(194,8781695141205171814550),(198,9335097462316812542088),(207,9408663735841026392166),(208,102266259734690),(209,1376296),(210,5756068777312087449624),(211,9408978994411341062297),(212,1031444175731146949),(213,1144052860663316666),(230,34156213174251582665654304),(239,1148557006153900192),(240,869296994543485073),(241,1085473625552068770),(252,9408947487359112798355),(253,70126147164364328548991125),(262,9445872513900143747260),(263,9076843046387410083975),(264,104465886920854),(281,1144046262788087982),(282,1108009767241474203),(285,100617461981248),(286,1040435979809603719),(288,1031427681043259561),(292,1026924081684324520),(294,9445872506201683009693),(296,9335065917328211648672),(302,869299742987010207),(303,1148524020670759074),(308,77380661434348274131263681),(310,860288145685758111),(311,1148522920622260386),(314,77380661434328480908484770),(317,5192928284428498061084938158391454),(318,846776247694762153),(321,77078355922228152148181145),(324,124807187701924),(325,1135017066924613713),(327,77078356084364336608592032),(333,887298196832829572),(334,896305396087570564),(335,42041642864817066882996140408101372056),(336,8265145769249046364316),(338,633901773564567404400195633314),(340,8560320698774204096645),(344,954875284611965060),(345,77380587593326033643094178),(348,9076883578784056991945),(352,74357129229057803783684231),(355,963883583378350214),(356,1035941177416278150),(357,7859182269645832093849),(361,5192923331761425220952177470046368),(366,923326993851793540),(368,6235720160275651002503),(369,932334193106534532),(372,986377388634980484),(373,106113073659928),(377,9445818464106941358256),(379,1153060606586691772),(384,959367338091946117),(387,9445881522749269713084),(445,626473226044032464684051505287),(450,9408978994412616089624),(456,9408979012006950060225),(457,633901773380077451713015414940),(462,77078356138419626764943519),(467,1071984270166769830),(469,1031424932129742981),(470,123155503644713),(472,279807093454717276362448961568),(475,1080980468465541161),(476,77380661420849018577494191),(479,15436906723),(481,633901773084934039686385827993),(486,9335137994714465509540),(495,1376321),(497,1031423831812808851),(509,14228570153),(511,1135013219036807222),(513,74357498236005667501957255),(518,8892375604550803234985),(526,1080994217999302828),(527,1135039063399170220),(530,869295344739147911),(533,74357830281905344559308966),(536,139101174407331),(538,9408884439714383716527),(542,869294245831483545),(545,1139536611148849264),(547,76775866167871466177216660),(548,959366236432547868),(553,76775866208404963610247316),(554,42540427911504256113344858334688518306),(575,1031423832416747653),(576,9076816018191502762162),(577,1144045712428294318),(589,38387453493361538668937248),(595,77380587377132908953485472),(598,1157564200911634496),(604,1108016912255041711),(608,3547417),(610,198092471764557110219083251720),(613,314470925933311835585707646984),(614,864776896871931929),(615,9076667379610442629270),(621,9335065917328345809041),(623,138553096519884),(625,231454580465702),(629,1044961022799618212),(632,1107986125795221654),(634,756685010740740136),(635,38387564232372776082063408),(636,100065827004470),(641,12080971928),(643,77380587498728999716487330),(647,1040435979809554582),(654,1040433780048076967),(659,684627416702812184),(666,1148518522441482390),(675,125354124558468),(680,42540427909027167736233862451151937705),(684,12886376473),(687,869283245211238424),(690,74357498236005668642668679),(695,116558031536260),(699,76472970675218251594334238),(701,3894675781945545143175014274596928),(705,8560329705974398263431),(707,100617461989524),(708,864771401797632064),(722,98965845491844),(729,9334921779597931888664),(735,819735405523927094),(747,138548264091780),(758,1031424932129874068),(760,981902380337037398),(761,1008886589873487968),(762,9335011874132817518745),(766,99516071190662),(767,8412530547011919970441),(802,77380587539282838114705577),(809,8560329705973257527462),(812,1071984270166614182),(814,3383679),(815,15906275440),(816,15906537584),(818,9408979013657022865601),(819,4503234732205480656826965045690510),(821,1148557007965921461),(822,8117382627536096722968),(825,626470506403660189539518193826),(828,968378385771675798),(830,1153060608063275196),(833,5192925804921273132636621099106478),(835,135802303979668),(836,869296994543542434),(837,954869236693827710),(839,77078356160951919358419106),(840,109961431654472),(841,9445872508951536042172),(843,131951664210032),(844,968374537145360519),(845,117110606307475),(849,9408663734191759048854),(851,8560329705973257527465),(854,1040435979809628310),(856,855784546259771542),(857,8560158547195238596744),(858,1008896482927444022),(859,140198672515126),(860,99517749108884),(862,8560158544446727987336),(863,1031427680908943508),(864,968374537145335958),(865,12886392873),(866,4685909891720205828118),(867,76473450434684854616735897),(869,16913277081),(870,9445881521099398504670),(873,29319919473868721944264712),(874,9445881522749001547998),(876,1139514621721690274),(878,135802303979684),(879,77380587593326032837787810),(880,959366236768223379),(881,1148524020133961878),(882,9335160511064878760114),(885,9076816018191838306482),(887,103366375415972),(888,810727104274112585),(889,1040432131183288470),(890,1031427681043259565),(891,532369531816794499237045960839),(894,7121298999746992791697),(896,12215287833),(897,8560320698775009263749),(899,596749970605233053198149886094),(900,9224480046622218576019),(903,633902378470167539337812926622),(906,1080990366486749295),(907,103366240837765),(908,1720444884228038750),(909,77078097884006443927306402),(911,869298644079460514),(912,1107994922022486151),(913,8781695141208258961583),(914,74356059200793093166407842),(918,9335137974922383736992),(919,1139516821281816738),(921,810734802868887639),(922,8523251546600475107475),(923,8892375605650314944687),(924,1148524020133937318),(925,1080990368634232943),(926,869295344537821334),(927,12986944728737324933137),(929,1139532216055480500),(930,9445818439364506919072),(935,9408979015305954599074),(936,7047444454062500708488),(937,103366241173637),(938,8523233532201361793186),(939,1080994217999442085),(940,77380587620358628872519861),(942,77380587534779238151790760),(944,968380035039142047),(946,9334921796642577686697),(948,1080994217999442092),(949,8892375604550803300525),(950,9335083949870810767524),(951,8560329707623531487365),(952,981897982156210240),(953,9297848146915528572982),(954,1139537711398125655),(955,1148557009039663292),(956,103366375415956),(957,9408979023553701462238),(959,77077913330981370322133154),(960,1135025315879510148),(961,1139516820879220884),(962,1139516820879220900),(965,77380587498735597255950484),(967,990910129817288852),(968,108312969494662),(970,125358956986572),(971,968378385771700374),(972,9298118379386046660742),(973,106115557138606),(976,76473081517817778801025186),(977,8523265057398753345686),(983,633902378359595187678180262094),(985,7859209291242790887558),(986,9445881522748665798861),(987,1148557007496159389),(992,76472859994752709356159124),(995,42540427909024748703827352296633925776),(996,1040432131183132807),(997,255044968012293734397047472136),(1001,574473397570472581674774593668),(1002,8412530547011919970436),(1004,9335178527112722612397),(1005,58337607564905675761115289),(1007,12986944728738600050713),(1009,77380144857966262831538351),(1011,12148039828),(1012,9335178524913699397813),(1013,7932955736241568268438),(1017,74356280534697629862477956),(1018,959366238378950809),(1022,1040435979809603750),(1023,9408911461862038323398),(1024,77380587633858430155210914),(1025,1040457421293019305),(1026,981897982155882520),(1027,12986944728737324982289),(1028,869299743725289634),(1029,792726454291046533),(1030,4340871461158526861009240978546834),(1032,869295345141883030),(1037,9076798001593970114583),(1038,1031430430090764457),(1039,6235720156976914792583),(1041,554661822953380429376729038996),(1045,9408979014204631015586),(1048,9445872508950931742893),(1049,9076870068535266394247),(1053,12215058497),(1054,58337644489923968843964578),(1055,1135007722082852996),(1056,631419546256495266526410383522),(1063,1860043277261791305),(1064,1035941177416278183),(1068,4685981958111276752969),(1070,5132071145749814730407088525484096),(1072,1040457421158785193),(1076,9335097462319832473769),(1077,9445804921418463649904),(1079,77380144848956864352297136),(1081,1040435979809603753),(1083,9334876759546322518178),(1087,9335178533710396661980),(1088,5192928284428645743144262272819362),(1089,9076622340864584392851),(1092,9445881522749001294014),(1093,9445602264933595472041),(1096,8523251546599871127699),(1097,76473081355682694657548450),(1098,76471679394125893476884642),(1100,633901773564567400001813487778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696278,get4 s2696278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133429e84250891 0xa40be81310ef2 0x4a4090811b002a 0xe00180430026) (w 0x4dc1d640138b5a 0x177c00982470442 0x561ef80030b22 0xc31440298102)) (q (w 0xbc1ae8530805f 0xde1ae802e806b 0x1722021c4310ad1 0x16bc02e80518446) (w 0x178401a80290086 0xe3c2bb805080b3 0x18e4302863d10b2 0x146001802f0cca))) (q (q (w 0xa4028835b005d 0x1462f08059006a 0xd202cc0ab0a4d 0x1460288035844e) (w 0x110c1bb807110fd 0x9a41c8405b8882 0x16e259805a80c3 0x2942ef821d00e5)) (q (w 0xa429785ad01ae 0xe3c016406b8006 0x1b61ae806a805b 0x1462037c4b70c89) (w 0x14ec42c838f0092 0x264127805f0a4e 0x14842f683010482 0x148c1ad8529043a)))) (q (q (q (w 0x146c29b851f00de 0x1ac1bb805b00da 0x1ad2024c0510052 0xc2d681570446) (w 0x17e02f824080d7 0x16e2035c22700d5 0x1861bb806100de 0x17c036c2230b75)) (q (w 0x1842b685a10bd6 0x1240358003095a 0x1cca02fc02900a2 0x16d42cf8859010a) (w 0x155a030c04300de 0xe3c04c824f0af6 0x21642f683010482 0x15b42f385a10b76))) (q (q (w 0x16c1bb822300c2 0xd6c2ec405b80d6 0x1bc1ad85a680c3 0xddc02f805b00c2) (w 0xa4028804900d6 0x18aa024c049044e 0x124299800306ba 0x16e024863280a3)) (q (w 0x16c1bb806f0b61 0xa400180490c56 0x16c11385e280b7 0x1bf2024c04900a2) (w 0x204017405183ca 0x107417b833e80b7 0x1fa424981ad08c2 0xddc25b82470f16))))) (q (q (q (q (w 0x964016405f8bc2 0x224c128855f0a42 0xdc336851b0a46 0xbc1bb80490006) (w 0x1b7a016c05b0b5e 0x15a01bc19d0332 0x3dc0a280190056 0x10c12881e70d66)) (q (w 0x20c401b851d0bc2 0xddc02483ef0966 0x36402d85af005e 0x17c0174019805a) (w 0x131201bc0190b5e 0x173c285803b0632 0xf9415a82230b82 0x1a242838293038a))) (q (q (w 0x3c423d841b0a3a 0x19f43ac8117028a 0x9443f485510926 0x12dc0218893048e) (w 0xbc1bb80490006 0x2442f0805b0b5e 0x660168019006e 0x62016c4310ad9)) (q (w 0x6601a802f06b6 0x1242ef87a10b59 0xbe00185750032 0xf8c0c680450be5) (w 0xd4113852e806b 0xfac3b7802f0026 0x12400c8003002a 0x58415783ca8007)))) (q (q (q (w 0xc1ae80ee8027 0x6ec0c540158092 0x14740d0820f0cb2 0x7cc0f88589005f) (w 0x55c100403588ba 0x11a4239806c806f 0x148c01a8037066a 0x21a43b7802d10ba)) (q (w 0x1db41bb806f10c2 0xd741f583bd02ae 0x640018029002a 0xbc14d402d8092) (w 0xbe22e81f303e2 0xb41ae85ed1075 0x6401480150006 0x20ec2398468806b))) (q (q (w 0x218401783c7090a 0xef41f5886902ae 0xbc120883a805f 0x21843b78035066a) (w 0xa400a835d07d6 0xb402480190006 0x54113851a802b 0xe001835d005a)) (q (w 0x177200ac0ab08fd 0x16a200cc5db0006 0xb62d580298006 0x15ba017c22700d9) (w 0x202414a40358006 0xde3c2824702ba 0x12627d816709c5 0xa202bc0030c21)))))) (q (q (q (q (q (w 0xa6040805700a6 0x222c28340538b56 0x14c1238765112a 0x20401484b70ae6) (w 0x133a029c35106ee 0x7bc3b2801f0196 0x15c423a813f0b52 0xa404080530c1a)) (q (w 0x1ac4397401f896e 0x52c3aa4029850a 0x7a029c3bd07ca 0x91c2d4405b86c2) (w 0x136c3e38261052a 0x50c25b86c7094e 0x7c1ae8571003e 0x129c01b83c280bf))) (q (q (w 0x12dc02f83770ae2 0x184a01bc01f0286 0x144401e87750996 0x180c30b858d076e) (w 0x136c01b860d0c36 0x15c436384b7094e 0x77c02d805f06ee 0xd5c1d4801f0286)) (q (w 0xafc3ff401f803e 0x98c33c40378866 0x17e1c4885880b7 0x5d428781c50309) (w 0xc30740618326 0x1c9413e880880d7 0xf82036c79703de 0x15a2037c14b029e)))) (q (q (q (w 0x1c60cb81490596 0x5240a687f50ad1 0x1d628d80738ae2 0x83203cc4150795) (w 0x13aa042c4770956 0x1d2044c14f0292 0x8ec2d24091844e 0x14007800b0122)) (q (w 0x2c002800f0b7e 0x1cc11185268123 0x2c00780050122 0x20141aa856e8123) (w 0xba417182dd044e 0x91c2eb40958122 0xba417180950ee2 0x13d204ac09105ba))) (q (q (w 0x88c11485bf0482 0x1e542b783550a4e 0xba417182dd012a 0x175a04ac5a50122) (w 0xba404a85f1006a 0xd604882dd05c6 0xafc234836d0021 0xcac11a4095877a)) (q (w 0xc439c40978dc2 0x187a04dc1ef0dc6 0x16ac30680a50bda 0x89c296821d0b8a) (w 0x102c1e240a387be 0x68411887ea814f 0x1cdc0fb870902e2 0x1672056c4710196))))) (q (q (q (q (w 0x14ec11485b902ae 0x2c41aa861a8163 0x23e231808e8163 0x1b2058c0b10c79) (w 0xc326406d88ea 0x2c6058861b0c4e 0x21ba059c1e30975 0x8cc0c240b58826)) (q (w 0x126a030c34d00c2 0x34412a8553071a 0x119421086f310e6 0x5c403086a7074e) (w 0xb42db40618b72 0x38e37886d2819b 0x3be0eb872f1131 0xe5c07a808f06dd))) (q (q (w 0xc9c19d83370352 0x3c60fc8840811f 0x140a07ac2290b01 0x200c38040f786aa) (w 0x2341b740fb8692 0x6a423e84690e12 0x3c40a983c9066e 0x167a046c3eb077a)) (q (w 0x16d418a822300c2 0xdc04640618236 0xfac1de8471064e 0x88c3d1859e811b) (w 0x23c08881530ab2 0x154c064834f057e 0x169407d808d00c2 0x3dc1f585830ede)))) (q (q (q (w 0xd442d3851f0b5a 0xc9c2b4835306aa 0x1c02030c3bd08e2 0x160c3b785a5015a) (w 0xef403083e7081a 0x3d41aa851f0ad2 0x1841aa851e80c3 0x34423a834e80c3)) (q (w 0xb41a985a8811b 0x2b61aa85a8811f 0x3ba064c4b10d99 0x20ac44440ef896a) (w 0x11b444040f188da 0x12bc07840f5895e 0xe3408d83b281ef 0xe6c236877a81f7))) (q (q (w 0x2b401640fd885a 0xd04066402d8b6e 0x1cb40208146815b 0x167c126818f084a) (w 0x16bc111865f07e6 0x79c220851f0ad2 0x16dc0478365096a 0x167c0b783a9005a)) (q (w 0x89c2d085030446 0x3ec18a85b501b2 0x7dc0658216811f 0x1e3c2d440cd88ea) (w 0x13440581870f22 0x1361b880cd0b4a 0x15a42db84b50565 0x1cb42db410386e2))))))) (q (q (q (q (q (q (w 0x1340b48102820b 0x36428182230b3e 0xe343ef404d83d6 0x41e1e687148207) (w 0x167c2ac85690209 0x120c22841058446 0xa4c33983ef04c2 0x16dc25a802908aa)) (q (w 0xc4418a85b5020a 0x88c2cf84950ad2 0xa4a082c55903ca 0x1c5425a872d0052) (w 0x125c2db806104aa 0x136432e85af0932 0x15a41a6810501f6 0x88c2cf83530b4e))) (q (q (w 0x7941a885ad071a 0xd5428f85590a06 0xabc0ac81068053 0x19742d7849700c2) (w 0x1342da410589b2 0x156407d8103062a 0x3ee08285b6809b 0x32c06985a5009a)) (q (w 0x167c28183530b4e 0xe341aa851f0446 0xd3a081c3510b5a 0x11d419381030052) (w 0xd5428f82230b3e 0x206c06f40298aa6 0x138436984c1056a 0x142439f803b062e)))) (q (q (q (w 0x154c1c6811b0052 0x16b41a985a7064e 0x88c2cf847506a2 0x199a01dc3550a3e) (w 0x7dc16482e50612 0x109402d817103ea 0x34402dc73d04c6 0x88c2cf803b011a)) (q (w 0x147c19385030ab2 0x38a01dc35306aa 0x16c2a98029071a 0x169c193834f056a) (w 0x140c1a885ad06a6 0x88c2cf84750ab2 0x1cfa02dc3550a3e 0xa41c6850901f6))) (q (q (w 0x34c06885a50aa6 0x36c2cf805b0196 0x147c281822301ba 0x16b41a985a706aa) (w 0x21aa014c03b06a2 0x1c540778441096a 0x125c2db80610842 0x19742d785030ab2)) (q (w 0xd5428f856909b2 0x154a01dc029070e 0x1cbc0b78051009a 0x15642b486b10422) (w 0x132028c2230b3e 0x1441318553011e 0x1564111859f0b6e 0x147c39f85090a06))))) (q (q (q (q (w 0xa41c3834b0076 0xd4c1a885a70b5a 0x11f43d7402986aa 0x136157878e8077) (w 0x1b52028c4ab0f69 0x11dc2518801038a 0x5742c3405b8956 0x208a030c19f0126)) (q (w 0xbec158408d826a 0x9c2b7401d803a 0x15ba00bc083002e 0x100a047c0c10176) (w 0x7f2068c473057a 0x36e0ae83c7035e 0x3761f481ef077a 0x137c0d0832f0901))) (q (q (w 0x15f420f82b90e6e 0x8ac28740df88e6 0x11a4043808b0ef2 0x1de2071c1ef08e6) (w 0x38c11682311122 0x22c10d40e38342 0x1c8c0d581c508d2 0x38c0cc8175086a)) (q (w 0x11cc2be80df05be 0x34415485d703de 0x37606e83e9077a 0x1c8c06fc1c50435) (w 0x1de2071c47302ea 0x22c35640fb8456 0x1de2043c08701f6 0x11a411682310e6a)))) (q (q (q (w 0x7bc1de8473010e 0x5d406d81a0810f 0x21c00781ef077a 0x7bc04182168117) (w 0x80a06dc4730116 0x3ee0ae83c7035e 0x36c07d84b90341 0x3c043808b07ba)) (q (w 0x21e0f783bd08e6 0x58415481fb08fd 0x14005856e8117 0xf8401887c881b7) (w 0x11cc04587f30ade 0x21c06d81ef077a 0x7ec068829a8117 0x57407d83c90042))) (q (q (w 0x34604381ef077a 0xca40d480a70019 0xcc10d823108d2 0x6840f783d9058e) (w 0x2441de87370ed6 0x29e21484730116 0x36e0bc81610bad 0x40e1e487030535)) (q (w 0x5e4081840901b5 0xef404380a707c2 0xf14239808b0122 0xf840bc81030f22) (w 0x24404383bd014e 0x40a053c4730116 0xf6c0bc829d02c2 0x24404383bd07ba)))))) (q (q (q (q (q (w 0xd206dc4730116 0xf22082c10302c2 0x11a40ae80fb066a 0x86c119849d04de) (w 0x5e4329803301c6 0x21c0f783bd020a 0x36c239808b0122 0xf1420480dc81c7)) (q (w 0x36c07180a7054e 0x149a045c3bd0116 0x58427a83550452 0x22c043810302ae) (w 0x100a053c091077a 0x107a06dc4730586 0xf1c003823f0852 0x843c882ad0406))) (q (q (w 0x15ba010c3bd0536 0x1bac01083c902c2 0x1bc0ba80d10342 0x7bc23983e107b6) (w 0x22c06d80a7010e 0x121420f4021877a 0x68423481750856 0x80c00386eb065a)) (q (w 0xf241e381fb055a 0x11cc068829d02c2 0x36c053808703de 0x8415f82bb077a) (w 0x2243e9406f8116 0xaec03780050292 0x22c06d80a70042 0x9bc0d54021877a)))) (q (q (q (w 0xb7c1188419082a 0x21e19686e480df 0x58400382ad00f1 0x226114852a80f3) (w 0x1c8410b826301a9 0x22e0f784730ffa 0x2241d5808f042d 0xfac0f784730b1a)) (q (w 0x1fca053c02107ae 0x3460f783ab1106 0x86c01980c70539 0x7bc0b0815d04da) (w 0x1ff4130871e8067 0x22e0f7808b0d36 0x31e01083eb07bd 0x22c06380190bd1))) (q (q (w 0x8404883d701a2 0x1a045c0a708e6 0x134009836905fa 0xdfc01980f88027) (w 0xaac037833f0796 0x25c3f5809506da 0x4c14e80cb0dc2 0xafc19387b308d2)) (q (w 0xf5c053808b0586 0x2440f783bd08e6 0x5d406f40138042 0x7bc23981a100a6) (w 0x14a019c0130122 0x8e438f804d8972 0x7bc23987790d72 0x682029c0130122))))) (q (q (q (q (w 0x1a6c35c822d009a 0x264009809103de 0x1be1de84730e12 0x1bd2045c2290a6d) (w 0x148a04ac8090e3e 0x254114809787be 0x1f241f281c50182 0x5401a8179047a)) (q (w 0x7bc1de84730346 0x4c010809107d6 0x3043e4406f80de 0x8f425c8094814f) (w 0x5e41f2809103de 0x30600983bd08e6 0x11cc35684f10129 0x90c02640c78122))) (q (q (w 0xd43a982390e3e 0x14c06080c70106 0x4c04881ef08e6 0x30606987c8809b) (w 0x7bc1d580a70069 0x1ae43518452814f 0x1bc30c40c783de 0x114c04980a681a3)) (q (w 0xf2a030c0a700c2 0x5d443b401d803a 0x10dc36c81fc814f 0x58403c80a707ca) (w 0x11cc04380d3006a 0x4c04881ef077a 0xf7c00c401381a2 0x841f5801300f3)))) (q (q (q (w 0x1e2009c0d1009a 0x841f580130196 0x182009c0d1009a 0x4c0268473079e) (w 0x841f580808027 0xfa4037801306ca 0x26402c40138042 0x88c03885268043)) (q (w 0x1400784950d16 0x99412f856b0016 0x1d4113856c800b 0x3e05280208017) (w 0x1e82010c4310201 0x4d4170404d8122 0x176218805c80b3 0x252030c26100f5))) (q (q (w 0x10c4141406f84c2 0x1e625a82a480e3 0x31a03dc7e7088d 0x2c13740878fce) (w 0x1c01a400b800a 0xe3412c849a800f 0x29e4048212812b 0x1632063c0a10409)) (q (w 0x622068c59b0006 0x3560ab881d0d12 0x36e31d81570b6d 0x18ea06ec0bb0ee5) (w 0x17a410e85d10bda 0x37e30c86cb01ae 0x1742071c35d01ad 0x3ee0f780f98442)))))))) (q (q (q (q (q (q (q (w 0x1f2c320803301f1 0x1ae40ff87d50472 0xf4145811701f6 0x18242cd81410a2a) (w 0x158c1c5861906be 0xce365862f026a 0xef401280630795 0x3ac31d82af02c2)) (q (w 0x190401986190282 0x158c01e838b0f96 0x50409a85150516 0x1b2c317859b022e) (w 0x37c30c835f0c12 0x14c0f785fe804b 0xe243e586408067 0x8842e883ff0066))) (q (q (w 0x166c28a828b0246 0x1f201ec0390c12 0xc44011870705fe 0x132416782d10546) (w 0x84415b81bf109e 0x1bc1c484bb0c82 0xffc03086e30066 0xe4304857d0ba2)) (q (w 0x7540f985ff0656 0x12c2eb869b0f36 0x94076803d007e 0x1b2c317861906be) (w 0x166c110854d01be 0x8842cd402381be 0xce0f785d1004b 0x186401980150c75)))) (q (q (q (w 0x3742e8403381be 0x37c2cd80330442 0xf7c2f440238046 0xe63cd86ee8067) (w 0x9201ec35d0c5d 0xea410e85e901ae 0x36c1ef4025807a 0x942e881ef0fea)) (q (w 0x17440f7843d0bd2 0x37c0194025804a 0xd5431280250046 0x1b02011c619014a) (w 0xa7c245402583de 0x3d407883950e86 0x11dc3db83550ad2 0x16bc01485b9095e))) (q (q (w 0xb428f40298b6e 0x16a2016c2810ab2 0x168405685ab0052 0xb9401d4029805a) (w 0xc941818008805b 0xfc03f807705ea 0xbd4032400980ce 0x64c0ea875100fe)) (q (w 0x3bc12481e28067 0x1d7201dc1e7048e 0x38c306403d8d26 0x14e38f80288097) (w 0xa2030c81d0051 0x2644064063848e 0xc0441f81cf02d2 0x174401c85ed1022))))) (q (q (q (q (w 0x18ec11382230bd2 0xd04011853901b6 0x8a42cd40398006 0x1e62032c0230a72) (w 0x2e401a40678132 0x1f54049803480ef 0x91c01d829880fb 0xb61ca802c80ff)) (q (w 0x1da056c0030c2d 0x8140aa808d00b2 0x188c056864880ef 0xd641118536811b) (w 0x812046c607011a 0x91c3bb866b0eae 0x15602a81388173 0x166206dc35f0c2d))) (q (q (w 0x20f406a408b8116 0x22c12083f501ab 0xa406d86390122 0x22e303808d0b9e) (w 0x23606980cb0069 0x36e00f835b0c31 0x9840f184130d05 0x37616d825b1012)) (q (w 0x182206fc77f0051 0x182206dc01f01b6 0x38e30180290bea 0x8a42c5805d0051) (w 0x91c01e40eb8a52 0x182201ec4b500ba 0x38e04580e301d6 0x19206ac0d50481)))) (q (q (q (w 0xe631286190072 0x15f41fb80d50c75 0xa4071808b00ca 0x356011853880cb) (w 0x372075c15b018d 0x99419180b507da 0x2d419c8392816b 0xa4c07f81650822)) (q (w 0xec01e875300f2 0x91c3c2878300fe 0x19402184b500ba 0x36c045802903de) (w 0x1ac30e403b81c6 0x176001855a807b 0x1a032c21f0b1d 0x1b52003c011001a))) (q (q (w 0x1a006c4330736 0x463a7837506fa 0x252035c2450051 0x1d4c01440798846) (w 0x2a605480288117 0x2d621787e30941 0x34206dc1f30051 0x1844026801307f6)) (q (w 0x1842009c0030b52 0x88401480d100aa 0x346111852b0ae2 0xa206ec1510051) (w 0x80401440e383fa 0x3c60ff802881df 0xa207cc2430051 0x81401440a5814a)))))) (q (q (q (q (q (w 0x24e049802881f7 0xa204cc0990051 0x2ac01440a18142 0x3fe0aa80288157) (w 0xa2080c1ef0051 0x8fc014410383e2 0x41e0ab8028820b 0xa2084c15d0051)) (q (w 0x93c014410b82c2 0x43e35e8028821b 0xa2088c6ef0051 0x1d140144113851e) (w 0x46e38b8028822b 0xa208ec6d90051 0x13c4014411f84ea 0x49614480288247))) (q (q (w 0xa2093c2490051 0x1e0c01441298f2e 0x4b63c280288257 0xa2097c39d0051) (w 0x1d8401441338ef2 0x4e63358028826f 0xa209dc68f0051 0x17f4014413f8d7e)) (q (w 0x52e2f68028828b 0xa20a6c5870051 0x1ecc01440d781ae 0x5461c28028829f) (w 0xa20a9c6dd0051 0x27401441558756 0x55e29a8028813b 0xa203dc07b0051)))) (q (q (q (w 0x10f401441598e1e 0x576120802882b7 0xa20afc7c10051 0x8401441618d0e) (w 0x1c603880288043 0xa2027c04f0051 0x13401441318262 0x1b60368028809b)) (q (w 0xa20b1c69b0051 0x1bc014409b8136 0x21e043802880df 0xa2007c00f0051) (w 0x940144015802a 0x8e0118028804b 0xa2063c0c70051 0x354014407780ee))) (q (q (w 0x1fe03f802881ab 0xa2025c04b0051 0x3ac01440398072 0x1f603e802881d7) (w 0xa2033c0670051 0x2e4014405580aa 0x2e600f86248053 0x14b405c82230b89)) (q (w 0x14aa025c58f0096 0x18c07840b98446 0xd64068860c82cb 0x15602a861081a3) (w 0x11b423e8395093d 0x5b61ae80d682cf 0x29409982210b89 0x5b62ee816d0b1e))))) (q (q (q (q (w 0x17740b680630c49 0xc6c0e584f682db 0x28c0b641758846 0x1942e2416d8c1a) (w 0x25c11481a280cb 0x5de0378210812f 0xd20bcc08d0251 0x84040417d8132)) (q (w 0x14b205cc0b90043 0x12a032c00300ca 0xd44032817f0006 0x12e05c8021040e) (w 0x123a032c0ff01f5 0x14c205cc48d0ed2 0x25c291883b0296 0x14b400185388297))) (q (q (w 0x14ac0a5800f0d32 0x148c41d80970202 0x52e0ae81a2812f 0xa20aec35502d9) (w 0x57430740298276 0x3ea0aec16d06ae 0x594011406b80d6 0x5e20bfc09301b6)) (q (w 0xbf43bb418180de 0x68a0c2c0630272 0x27c0354107820e 0x24c06d80ee8313) (w 0x3ae07c80ea8317 0x4ce03180e70265 0x1fa0c6c8090251 0x36c0b2407f896a)))) (q (q (q (w 0x42c06341658126 0x6c37b807c818f 0x6e08081110116 0x2413f80690065) (w 0x60a08001007e 0x68c098809d07f5 0x184c1c681748013 0x4a4060855b04aa)) (q (w 0x8842e18101026e 0x6a019c6170a22 0x784148800100de 0x6540c683fa8003) (w 0xd5406180430346 0x6c0a080008037 0x30c1aa861b0066 0x10c03181a30752))) (q (q (w 0x5b40ae80230012 0x42c1aa86108003 0x40a2803501f6 0x8c0b2806302da) (w 0x1fc09983fa8003 0xd5402181a30002 0x5b41ac816d0046 0xa407382d28003)) (q (w 0x6140d382a101ea 0x4ec257813908ee 0x10c1aa800108da 0xea40b6802300c6) (w 0x1c4011400182ba 0x13c30840098002 0x57401183a901ae 0x30c40f401b8002))))))) (q (q (q (q (q (q (w 0x5940318065006a 0x1844026873a8067 0x156c18a8119012a 0xfe30d86170a92) (w 0x43c0c3817307f1 0x11404887db01ba 0x1a4401f84f8809b 0x184201fc3a901ae)) (q (w 0x4d4099803f027e 0x35c1ac8063027a 0x27c01f404f8752 0x1860308610807f) (w 0x105c092801d0365 0x2443ed804d01ba 0x184344401d80c6 0x30c036803f003a))) (q (q (w 0x13c01980a1006a 0xea406b816506b2 0x2400d80230122 0x60ae816d0002) (w 0xa6414a810302f5 0x2609e818902b6 0x15bc1b180bd008d 0xc011401b8682)) (q (w 0x6e00081350036 0x41a080d700ed 0x6e0bf801a803b 0xce1af80d10b85) (w 0xd8c00181270165 0x3b414a80bf0066 0x31c08d825d0fb6 0xd0409a801b01d6)))) (q (q (q (w 0x3ec0a4801d0002 0x7623180f08037 0x97c0d083b90525 0x183c1c5855a8067) (w 0xcc2578022807f 0x3ec0a4801d02c2 0x8a019c0f10206 0x58401981090052)) (q (w 0x1b12019c0fb0292 0x2dc08c8603062a 0x2b42e1854901a2 0xd0401e805d0006) (w 0x8c09580b10002 0x12ea01ec03301f6 0x2601e80090066 0x4c42e180d106c5))) (q (q (w 0xd0401e80090256 0x57c01140098002 0x3ec0a480090286 0x1a2406d80f28013) (w 0x16412e87db006a 0x52400e80dd00ca 0x6a01ec00901f6 0xf400480330102)) (q (w 0x12d410680568013 0x4004801d0046 0x2403180228013 0x6e01080228013) (w 0xd4052809b07f5 0x68c00480a10126 0x2405283fa803b 0x1c6402481768043))))) (q (q (q (q (w 0x841c480af0c22 0x7430d84230c1e 0x29404f80a1006a 0x36403a80090126) (w 0x760d1801b0002 0x68c00e803b07f5 0x1541668009014a 0x36403a8009014a)) (q (w 0xc5401f83b0803b 0x198408b81350392 0x20ac1498371080e 0x12bc09c87770226) (w 0x36403a802300c6 0x1a44000801b0c1e 0x240528611003a 0x201c42784d88043))) (q (q (w 0x4d40a0855b0a22 0xe2434b802300fe 0x1d4010861b00be 0x183c00e869101b2) (w 0x400d8009014a 0x7602281a28037 0x184c00080130045 0x600480a50036)) (q (w 0xe6c01b845f0191 0x4e11380968013 0x170a00dc477060d 0x542010c5c50006) (w 0x417540338002 0xee00085b2806f 0x32016c46d0059 0x404053400d88d6)))) (q (q (q (w 0xa60218028807b 0x40410386b70d45 0x10e06e81a2807f 0x68a022c1cf0345) (w 0x79c0d1404783ca 0x1361f581a28093 0x68a027c3ef0345 0x3fc0d140418082)) (q (w 0x1660b481a280ab 0x68a02ec16b0345 0x5c40d1405f82e6 0x1960b781a280c3) (w 0x68a034c1870345 0x19401a406d831e 0x1640dc821080df 0x1ae054806a80e3))) (q (q (w 0x5e200fc01f0a41 0x1640d0407584ca 0x1a8c13781f50422 0x1f6083814c80ef) (w 0x3e402980590079 0x47417880b4807b 0x11dc207801b0916 0x20604283be80ff)) (q (w 0xa4c07d80430009 0x118c19c848e800b 0x21603180fb01c6 0x42019c2230065) (w 0x10c088400d801a 0x48c01f811d0023 0x21a01fc46d018a 0x1ba049c0bb0126)))))) (q (q (q (q (q (w 0x24c04381570142 0x154077406f88de 0x19406980248127 0x460868010812b) (w 0x22c07880830a8d 0x16408e80650296 0x4403b800b0426 0x12fc2e1846f0202)) (q (w 0x52c05c40658122 0x24423b811f0022 0x19603285c30c32 0x1a4036810707f1) (w 0x176c10e806480db 0x11a4082808080cb 0xe54196815904f6 0x12ac097807f000e))) (q (q (w 0x1cc23b80fd007e 0x384037403f88da 0xfc032406f80fa 0x1bc02b403f8c32) (w 0x1be10e85c280cb 0x19630c860d00ca 0xd5c2ed8013007e 0x194009403f8026)) (q (w 0x14e201fc5db007e 0x52c308401f803e 0x1962b8846f007a 0x14ac03282230b85) (w 0x47201fc03f0002 0x234109808b00b2 0x40400886a30016 0x6c003406588da)))) (q (q (q (w 0x24425780f7005a 0x24003401b80c6 0x2621384b102ce 0x184008800b0ff9) (w 0xbcc004400b8202 0x1242588427009e 0x87401985da8013 0x186401f800b0b86)) (q (w 0x148a008c2250017 0xce112802d8452 0x2c01fc0010111 0x1482005c0110bb6) (w 0x14c2008c6c30002 0x1ce2f0804f8002 0x2a01fc03f0bb5 0x33c160407786aa))) (q (q (w 0x20603b801280ff 0x1dc040802f0a45 0x20403285e880ef 0x1a040c0770122) (w 0x14407e805b06ea 0xc41a7405188da 0x404049403190a2 0xac036405b811a)) (q (w 0x202015c2c910a2 0x1d2036c495006e 0x1d6080803d0116 0xa2041c2230ba1) (w 0x17440c1801b0672 0x88c236800b092a 0x1d200dc08100da 0x6c014c09108da))))) (q (q (q (q (w 0x12bc006401b8102 0xd5404b400d8122 0x1b624a80370016 0x2c00d800d0105) (w 0x16a006c07700da 0x33401280350156 0x1592012c061012a 0x94006405b80be)) (q (w 0x1a2006c00b0036 0x127c020842d0062 0x51c0558463006a 0x58c002806b01c6) (w 0x1c6c07c8043022a 0x11b404080490962 0x341a98355064e 0xa4a002c0910016))) (q (q (w 0x12c438d826b01f2 0x11b400280810092 0x352002c091001a 0x340048051005e) (w 0x16048800b000a 0x21c07780550f01 0x2604a810100ce 0xc9c043814f069d)) (q (w 0x2ac049401b8122 0x6c0658035004b 0x1406f8101012a 0x244006846d0016) (w 0xca002c00b06a2 0x36002800b06aa 0x1424a8229006d 0xbc04b4005801a)))) (q (q (q (w 0xe54003818506aa 0x1600580050736 0x142e8822301a9 0x1e0488064800b) (w 0x1400380290011 0x1b2002c46d0016 0x1242002c0050452 0x2440d0400788c6)) (q (w 0x2e048825c8013 0x472006c09100a5 0x2440bb401b8122 0xc604881808053) (w 0x14e2019c0910079 0x174a00fc01f0096 0x174201bc5c5000a 0x1430f40218042))) (q (q (w 0x31403d403d8c7a 0x8c001816c8083 0xa04009802386aa 0x44423a80328087) (w 0xe411181070ba2 0x14e402185e90452 0x12d404240398046 0x126026805a8087)) (q (w 0x5f2025c0450011 0x40404a807d002a 0xc60558030802b 0x1fc3ec804b0055) (w 0xe1c19c80cf069e 0xc9c03c80e50a32 0x3c00a852102a6 0x38c081846301f6))))))))) (q (q (q (q (q (w 0x10c29b831500c6 0x14cc1a98529020e 0xce43ec800a8057 0x46402385190522) (w 0x4c428b8117034a 0x41c071846301f6 0xac29d400b80c6 0x3c024800b000a)) (q (w 0x41c07d812502a6 0xc401d400580c6 0x14bc00282210022 0xe40118097003e) (w 0xe1c01380e8800b 0x11402e81cd00d2 0x1f640038009080e 0x38c081846302a6))) (q (q (w 0xc9c19c810700c6 0x58c07d80ab006a 0xd4c2e0831500c6 0x5408380430b9e) (w 0x172c0268832800f 0x48400384210846 0x118c01a837b0b8e 0x54c07185cf0156)) (q (w 0x10c0b180fb024a 0xdc017854300c6 0x8a41118107002a 0x4c40018023000a) (w 0x4b401040058072 0x8a41118019020e 0xc002852d0146 0x102001c0230072)))) (q (q (q (w 0x1ba002c475014a 0x42ed40078006 0x14aa000c0070006 0x170c11180010006) (w 0x62c01a40018006 0x1e000810702aa 0x23c00e807100d1 0x41c0018155000e)) (q (w 0x6c009800100b2 0x186400082810296 0x5c01440078006 0x34022805900d2) (w 0x52c08380030bb6 0x6003800100fa 0xc01f4007844a 0x14c2000c0070002))) (q (q (w 0x187a001c00106aa 0x184400180078002 0xd2001c02f0002 0x4a004c1630116) (w 0x43088495000a 0x21a003c0070006 0x9401a80990196 0xb423a8101012a)) (q (w 0x1c2ed85dd000a 0x22001c4950006 0x40423a80950066 0x88c000804e800b) (w 0xc00285c90006 0x1600086110002 0xc140822900e5 0x430f8001000a))))) (q (w 0x15c000863a8007 0xe0018001000b 0xc00080050079 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h59 h60 h64 h92 h108 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u58 := (R (R (R u60 (R (R (R Z3073 u44 44) u52 52) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3077 u44 44) u52 52) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1338 u92 92) u122 122),(R u101 (R u85 Z2742 85) 101),Z4102⟩,⟨Z405,Z1606,(R u121 Z3150 121),Z405⟩,⟨Z718,(R u101 Z1941 101),Z3896,Z718⟩,⟨(R u28 Z997 28),Z2374,(R Z4017 u26 26),(R u28 Z997 28)⟩⟩,⟨⟨(R u65 Z70 65),(R u60 (R u28 Z1403 28) 60),Z2806,Z4128⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),Z3259,Z499⟩,⟨Z790,Z2047,Z3924,Z790⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2429,(R Z4035 u26 26),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z173,Z1536,Z2859,(R Z4152 u62 62)⟩,⟨Z546,Z1809,Z3339,Z546⟩,⟨Z820,Z2170,(R Z3944 u26 26),Z820⟩,⟨(R u85 Z1168 85),Z2580,Z4053,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1584,(R u121 Z2940 121),(R Z296 u69 69)⟩,⟨(R u108 Z595 108),(R u101 Z1892 101),Z3764,(R u108 Z595 108)⟩,⟨Z929,(R u108 Z2267 108),(R Z3973 u50 50),Z929⟩,⟨Z1222,Z2644,(R Z4071 u50 50),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z1347 28),Z2790,(R Z4112 u62 62)⟩,⟨(R u65 Z443 65),Z1641,Z3204,(R u65 Z443 65)⟩,⟨Z724,(R u101 Z1997 101),(R Z3901 u26 26),Z724⟩,⟨(R Z1037 u92 92),Z2388,Z4021,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u60 (R u28 Z1414 28) 60),Z2838,(R Z4133 u50 50)⟩,⟨Z504,Z1754,Z3263,Z504⟩,⟨Z796,(R u121 Z2096 121),Z3928,Z796⟩,⟨(R u85 Z1107 85),Z2435,(R (R Z4039 u26 26) u42 42),(R u85 Z1107 85)⟩⟩,⟨⟨Z177,Z1540,(R (R Z2885 u52 52) u64 64),(R Z4163 u62 62)⟩,⟨Z551,Z1814,Z3652,Z551⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2201 108),(R Z3950 u42 42),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1182,(R Z2591 u122 122),(R Z4057 u50 50),Z1182⟩⟩,⟨⟨Z332,Z1588,(R (R u121 Z2945 121) u122 122),Z332⟩,⟨(R u108 Z606 108),(R u101 Z1898 101),Z3820,(R u108 Z606 108)⟩,⟨Z967,(R u101 Z2310 101),(R Z3984 u26 26),Z967⟩,⟨Z1227,Z2676,(R Z4077 u62 62),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1388 u92 92),Z2794,(R (R Z4116 u42 42) u50 50)⟩,⟨Z459,(R Z1653 u92 92),(R Z3209 u122 122),Z459⟩,⟨Z772,Z2011,(R Z3907 u42 42),Z772⟩,⟨(R Z1041 u92 92),Z2411,Z4025,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1488 85),Z2842,Z4140⟩,⟨Z512,Z1760,Z3299,Z512⟩,⟨Z806,Z2112,(R Z3932 u50 50),Z806⟩,⟨(R u85 Z1112 85),(R Z2459 u64 64),(R Z4043 u26 26),(R u85 Z1112 85)⟩⟩,⟨⟨Z184,Z1545,Z2909,Z184⟩,⟨Z557,(R (R Z1843 u44 44) u52 52),Z3716,Z557⟩,⟨Z920,(R u108 Z2250 108),Z3963,Z920⟩,⟨Z1214,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z4063 u62 62),Z1214⟩⟩,⟨⟨Z336,Z1595,(R u121 Z3039 121),Z336⟩,⟨Z647,(R u101 Z1933 101),Z3830,Z647⟩,⟨Z971,Z2329,(R Z3996 u42 42),Z971⟩,⟨(R u121 Z1268 121),Z2685,Z4084,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1392 u92 92),Z2798,(R (R Z4122 u42 42) u62 62)⟩,⟨Z495,(R Z1658 u92 92),(R (R (R Z3234 u59 59) u61 61) u64 64),Z495⟩,⟨Z781,Z2030,Z3919,Z781⟩,⟨(R u85 Z1066 85),Z2424,Z4030,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,Z1527,Z2852,(R Z4144 u50 50)⟩,⟨Z539,Z1797,Z3310,Z539⟩,⟨Z813,(R u108 Z2156 108),(R Z3938 u62 62),Z813⟩,⟨(R u85 Z1157 85),(R u108 Z2478 108),(R Z4049 u26 26),(R u85 Z1157 85)⟩⟩,⟨⟨Z190,Z1572,(R u121 Z2936 121),Z190⟩,⟨Z565,(R u37 (R Z1888 u5 5) 37),Z3758,Z565⟩,⟨Z925,(R u108 Z2258 108),Z3969,Z925⟩,⟨Z1218,Z2639,Z4067,Z1218⟩⟩,⟨⟨Z401,Z1599,(R u121 Z3137 121),Z401⟩,⟨(R Z668 u69 69),(R u101 Z1937 101),Z3881,(R Z668 u69 69)⟩,⟨Z982,Z2369,Z4008,Z982⟩,⟨(R u121 Z1280 121),(R Z2694 u124 124),Z4094,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1339 u122 122),(R u101 (R u85 Z2745 85) 101),(R Z4103 u42 42)⟩,⟨(R u65 Z434 65),Z1634,Z3155,(R u65 Z434 65)⟩,⟨Z719,(R u101 Z1986 101),Z3897,Z719⟩,⟨Z1019,Z2377,Z4018,Z1019⟩⟩,⟨⟨(R u65 Z71 65),(R u60 (R u28 Z1404 28) 60),Z2811,Z4129⟩,⟨Z500,Z1712,Z3260,Z500⟩,⟨Z792,Z2049,Z3925,Z792⟩,⟨(R u85 Z1103 85),Z2430,(R Z4036 u26 26),(R u85 Z1103 85)⟩⟩,⟨⟨Z174,Z1537,(R (R Z2880 u52 52) u64 64),Z4153⟩,⟨Z547,Z1811,Z3341,Z547⟩,⟨Z822,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3945,Z822⟩,⟨(R u85 Z1169 85),Z2586,(R Z4054 u42 42),(R u85 Z1169 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1585,(R u121 Z2941 121),(R Z297 u69 69)⟩,⟨(R u108 Z598 108),(R u101 Z1894 101),Z3787,(R u108 Z598 108)⟩,⟨Z930,(R (R u108 Z2270 108) u124 124),(R Z3979 u62 62),Z930⟩,⟨Z1223,Z2645,Z4072,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1349 28),Z2791,Z4113⟩,⟨(R u65 Z447 65),Z1642,(R Z3205 u122 122),(R u65 Z447 65)⟩,⟨Z751,(R u101 Z1998 101),Z3902,Z751⟩,⟨Z1038,Z2389,Z4022,Z1038⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),Z2839,Z4134⟩,⟨Z505,Z1755,Z3292,Z505⟩,⟨Z797,(R u121 Z2100 121),(R Z3929 u42 42),Z797⟩,⟨(R u85 Z1108 85),(R (R Z2456 u44 44) u64 64),(R Z4040 u26 26),(R u85 Z1108 85)⟩⟩,⟨⟨Z178,Z1541,Z2889,Z4164⟩,⟨Z554,Z1815,Z3654,Z554⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2203 108),(R Z3953 u50 50),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1201,(R Z2592 u122 122),Z4058,Z1201⟩⟩,⟨⟨Z333,Z1589,(R u121 Z3036 121),Z333⟩,⟨(R u108 Z609 108),(R u101 Z1901 101),Z3826,(R u108 Z609 108)⟩,⟨Z968,(R u101 Z2317 101),Z3986,Z968⟩,⟨Z1228,Z2677,Z4078,Z1228⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1389 u92 92),Z2795,(R Z4117 u42 42)⟩,⟨Z488,(R Z1654 u92 92),(R Z3210 u122 122),Z488⟩,⟨Z775,Z2016,(R Z3910 u50 50),Z775⟩,⟨(R u85 Z1060 85),Z2416,(R Z4026 u50 50),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1490 85),Z2849,(R Z4141 u50 50)⟩,⟨Z519,Z1761,Z3304,Z519⟩,⟨Z808,Z2150,Z3933,Z808⟩,⟨Z1128,(R (R Z2460 u44 44) u64 64),(R Z4045 u26 26),Z1128⟩⟩,⟨⟨Z186,Z1546,Z2910,Z186⟩,⟨Z558,(R u108 Z1858 108),Z3719,Z558⟩,⟨Z922,(R u108 Z2251 108),(R Z3964 u26 26),Z922⟩,⟨Z1215,(R (R (R Z2616 u49 49) u52 52) u59 59),Z4064,Z1215⟩⟩,⟨⟨Z343,Z1596,(R u121 Z3040 121),Z343⟩,⟨Z656,(R u101 Z1934 101),Z3861,Z656⟩,⟨Z972,Z2333,Z3998,Z972⟩,⟨(R u121 Z1271 121),Z2686,Z4086,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1393,Z2799,(R Z4123 u42 42)⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),(R (R Z3236 u59 59) u64 64),Z496⟩,⟨Z784,Z2031,Z3921,Z784⟩,⟨(R u85 Z1068 85),Z2425,(R Z4032 u62 62),(R u85 Z1068 85)⟩⟩,⟨⟨Z159,Z1529,Z2855,(R (R Z4146 u50 50) u62 62)⟩,⟨Z541,Z1799,(R Z3311 u124 124),Z541⟩,⟨Z814,(R u108 Z2158 108),Z3939,Z814⟩,⟨(R u85 Z1159 85),(R u108 Z2480 108),Z4050,(R u85 Z1159 85)⟩⟩,⟨⟨Z284,Z1580,(R u121 Z2937 121),Z284⟩,⟨(R u28 Z577 28),(R u101 Z1889 101),Z3760,(R u28 Z577 28)⟩,⟨Z926,(R u108 Z2260 108),(R Z3970 u42 42),Z926⟩,⟨Z1219,Z2641,(R Z4068 u42 42),Z1219⟩⟩,⟨⟨Z402,Z1600,(R u121 Z3138 121),Z402⟩,⟨(R Z669 u69 69),(R u101 Z1938 101),Z3883,(R Z669 u69 69)⟩,⟨Z983,Z2371,Z4010,Z983⟩,⟨Z1282,(R Z2698 u124 124),Z4096,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1340 u92 92) u122 122),(R u101 (R u85 Z2746 85) 101),(R Z4106 u50 50)⟩,⟨(R u65 Z437 65),Z1635,Z3193,(R u65 Z437 65)⟩,⟨Z720,(R u101 Z1987 101),Z3899,Z720⟩,⟨Z1031,Z2379,Z4019,Z1031⟩⟩,⟨⟨Z87,(R u60 (R u28 Z1412 28) 60),Z2830,(R Z4131 u62 62)⟩,⟨Z501,Z1750,Z3261,Z501⟩,⟨Z793,Z2058,Z3926,Z793⟩,⟨(R u85 Z1104 85),Z2431,(R Z4037 u26 26),(R u85 Z1104 85)⟩⟩,⟨⟨Z175,Z1538,(R (R Z2881 u52 52) u64 64),Z4155⟩,⟨Z548,Z1812,Z3436,Z548⟩,⟨Z823,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3946,Z823⟩,⟨(R u85 Z1170 85),(R Z2588 u122 122),Z4055,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1586,(R u121 Z2943 121),(R Z298 u69 69)⟩,⟨(R u108 Z600 108),(R u101 Z1895 101),Z3789,(R u108 Z600 108)⟩,⟨Z932,(R (R u108 Z2275 108) u124 124),Z3980,Z932⟩,⟨Z1225,Z2646,Z4074,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1384,Z2792,(R Z4114 u42 42)⟩,⟨(R u65 Z449 65),Z1646,(R Z3206 u122 122),(R u65 Z449 65)⟩,⟨Z757,(R u101 Z2000 101),Z3903,Z757⟩,⟨(R Z1039 u92 92),Z2392,(R Z4023 u42 42),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1482 85),Z2840,Z4136⟩,⟨Z506,Z1757,Z3293,Z506⟩,⟨Z804,(R u121 Z2102 121),Z3930,Z804⟩,⟨(R u85 Z1109 85),(R Z2457 u44 44),(R Z4041 u26 26),(R u85 Z1109 85)⟩⟩,⟨⟨Z179,Z1542,Z2907,(R Z4167 u62 62)⟩,⟨Z555,Z1818,Z3656,Z555⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 Z2205 108),(R Z3959 u62 62),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1202,(R Z2593 u122 122),Z4060,Z1202⟩⟩,⟨⟨Z334,Z1591,(R u121 Z3037 121),Z334⟩,⟨(R Z612 u92 92),(R u101 (R Z1904 u69 69) 101),Z3828,(R Z612 u92 92)⟩,⟨Z969,(R u101 Z2322 101),Z3988,Z969⟩,⟨Z1231,Z2679,(R Z4081 u42 42),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1390 u92 92),Z2796,(R Z4119 u42 42)⟩,⟨Z489,(R Z1655 u92 92),Z3211,Z489⟩,⟨Z776,Z2028,(R Z3916 u62 62),Z776⟩,⟨(R u85 Z1062 85),Z2420,Z4027,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),Z2850,(R Z4142 u50 50)⟩,⟨Z522,Z1765,Z3305,Z522⟩,⟨Z809,Z2152,Z3935,Z809⟩,⟨Z1129,(R (R Z2461 u44 44) u64 64),(R Z4046 u26 26),Z1129⟩⟩,⟨⟨Z187,Z1553,Z2911,Z187⟩,⟨Z560,(R u108 Z1859 108),Z3721,Z560⟩,⟨Z923,(R u108 Z2253 108),Z3965,Z923⟩,⟨Z1216,(R (R (R Z2618 u49 49) u52 52) u59 59),Z4065,Z1216⟩⟩,⟨⟨Z344,Z1597,(R u121 Z3041 121),Z344⟩,⟨Z657,(R u101 Z1935 101),Z3868,Z657⟩,⟨Z980,Z2361,Z4000,Z980⟩,⟨(R u121 Z1274 121),Z2689,(R Z4087 u50 50),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 (R u28 Z1401 28) 60),Z2802,Z4124⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),Z3252,Z497⟩,⟨Z786,Z2043,Z3922,Z786⟩,⟨(R u85 Z1069 85),Z2427,Z4033,(R u85 Z1069 85)⟩⟩,⟨⟨Z160,Z1530,Z2856,(R Z4147 u50 50)⟩,⟨Z543,Z1801,(R Z3315 u124 124),Z543⟩,⟨Z815,Z2161,Z3940,Z815⟩,⟨(R u85 Z1166 85),(R u121 Z2516 121),Z4051,(R u85 Z1166 85)⟩⟩,⟨⟨Z287,Z1582,(R u121 Z2938 121),Z287⟩,⟨(R u28 Z579 28),(R u101 Z1890 101),Z3761,(R u28 Z579 28)⟩,⟨Z927,(R u108 Z2262 108),Z3971,Z927⟩,⟨Z1220,Z2642,Z4069,Z1220⟩⟩,⟨⟨Z403,Z1603,(R u121 Z3143 121),Z403⟩,⟨(R Z670 u69 69),(R u101 Z1939 101),Z3885,(R Z670 u69 69)⟩,⟨Z985,Z2372,(R Z4014 u62 62),Z985⟩,⟨(R (R Z1336 u92 92) u122 122),(R u37 (R u21 Z2716 21) 37),(R Z4099 u62 62),(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1341,Z2753,Z4110⟩,⟨(R u65 Z441 65),Z1636,Z3200,(R u65 Z441 65)⟩,⟨Z723,(R u101 Z1996 101),Z3900,Z723⟩,⟨(R Z1036 u92 92),Z2382,Z4020,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u60 (R u28 Z1413 28) 60),Z2837,Z4132⟩,⟨Z503,Z1752,Z3262,Z503⟩,⟨Z795,(R u121 Z2093 121),Z3927,Z795⟩,⟨(R u85 Z1106 85),Z2433,(R Z4038 u26 26),(R u85 Z1106 85)⟩⟩,⟨⟨Z176,Z1539,(R (R Z2884 u52 52) u64 64),(R Z4159 u62 62)⟩,⟨Z550,Z1813,Z3439,Z550⟩,⟨Z825,(R (R Z2195 u44 44) u59 59),Z3948,Z825⟩,⟨(R u85 Z1171 85),(R Z2589 u122 122),Z4056,(R u85 Z1171 85)⟩⟩,⟨⟨Z331,Z1587,(R u121 Z2944 121),Z331⟩,⟨(R u108 Z604 108),(R u101 Z1896 101),Z3791,(R u108 Z604 108)⟩,⟨Z936,(R u101 Z2304 101),Z3982,Z936⟩,⟨Z1226,Z2674,Z4075,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1385,Z2793,(R Z4115 u42 42)⟩,⟨Z455,Z1647,(R Z3207 u122 122),Z455⟩,⟨Z761,Z2009,Z3905,Z761⟩,⟨(R Z1040 u92 92),Z2401,Z4024,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1487 85),Z2841,(R Z4139 u62 62)⟩,⟨Z507,Z1758,Z3294,Z507⟩,⟨Z805,(R u121 Z2109 121),Z3931,Z805⟩,⟨(R u85 Z1111 85),(R (R Z2458 u44 44) u64 64),(R (R Z4042 u26 26) u50 50),(R u85 Z1111 85)⟩⟩,⟨⟨Z181,Z1544,Z2908,Z181⟩,⟨Z556,(R (R Z1842 u44 44) u52 52),Z3663,Z556⟩,⟨(R u85 (R u65 Z875 65) 85),Z2222,Z3962,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1213,Z2594,Z4061,Z1213⟩⟩,⟨⟨Z335,Z1592,(R u121 Z3038 121),Z335⟩,⟨Z645,(R u37 Z1907 37),Z3829,Z645⟩,⟨Z970,Z2325,Z3992,Z970⟩,⟨(R u121 Z1265 121),Z2680,(R Z4082 u42 42),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1391 u92 92),Z2797,(R Z4120 u42 42)⟩,⟨Z492,(R Z1657 u92 92),(R (R (R Z3232 u59 59) u61 61) u64 64),Z492⟩,⟨Z777,Z2029,Z3918,Z777⟩,⟨(R u85 Z1065 85),Z2421,Z4029,(R u85 Z1065 85)⟩⟩,⟨⟨Z139,Z1496,Z2851,(R Z4143 u50 50)⟩,⟨Z531,Z1773,Z3306,Z531⟩,⟨Z811,(R u108 Z2154 108),Z3936,Z811⟩,⟨(R u85 Z1156 85),(R u108 Z2474 108),(R (R Z4048 u26 26) u62 62),(R u85 Z1156 85)⟩⟩,⟨⟨Z189,Z1563,(R u121 Z2935 121),Z189⟩,⟨Z564,Z1867,Z3722,Z564⟩,⟨Z924,(R u108 Z2256 108),Z3966,Z924⟩,⟨Z1217,Z2630,Z4066,Z1217⟩⟩,⟨⟨Z400,Z1598,(R u121 Z3132 121),Z400⟩,⟨(R Z666 u69 69),(R u101 Z1936 101),Z3880,(R Z666 u69 69)⟩,⟨Z981,Z2367,(R Z4002 u50 50),Z981⟩,⟨(R u121 Z1277 121),Z2692,(R Z4088 u50 50),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 Z1402 28),Z2803,(R Z4125 u50 50)⟩,⟨Z498,(R u101 (R u65 Z1703 65) 101),Z3258,Z498⟩,⟨Z787,Z2044,(R Z3923 u26 26),Z787⟩,⟨(R u85 Z1073 85),Z2428,(R Z4034 u26 26),(R u85 Z1073 85)⟩⟩,⟨⟨Z172,Z1533,Z2858,Z4150⟩,⟨Z544,Z1808,(R Z3316 u124 124),Z544⟩,⟨Z819,(R Z2168 u122 122),Z3942,Z819⟩,⟨(R u85 Z1167 85),Z2537,Z4052,(R u85 Z1167 85)⟩⟩,⟨⟨Z288,Z1583,(R u121 Z2939 121),Z288⟩,⟨(R Z587 u44 44),(R u101 Z1891 101),Z3763,(R Z587 u44 44)⟩,⟨Z928,(R u108 Z2264 108),Z3972,Z928⟩,⟨Z1221,Z2643,Z4070,Z1221⟩⟩,⟨⟨Z404,Z1605,(R u121 Z3144 121),Z404⟩,⟨Z710,(R u101 Z1940 101),Z3895,Z710⟩,⟨Z989,Z2373,Z4016,Z989⟩,⟨(R (R Z1337 u92 92) u122 122),(R u101 (R u85 Z2736 85) 101),(R Z4100 u62 62),(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
