import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2752717 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123154966773776) (lf 286725) (lf 286725)) (lf 100617059360903) (lf 1925327) (lf 139104396091597)) (node (node (lf 918828892453732493) (lf 1925155) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 121510330671253) (lf 1859795)) (node (node (lf 14429642887) (lf 1597547) (lf 14429642887) (lf 14429642887)) (lf 9076626847213796245654) (lf 9298167940976811344028) (lf 140204578824383)) (node (lf 122608365609119) (lf 1144019321196298414) (lf 1062975421309026468) (lf 3391803))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 8707854109071898083468) (lf 110621361574202983892762670)) (node (node (lf 82209907429036952849055752) (lf 117659019165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524493969) (lf 1108007568553951382) (lf 16712130775)) (node (node (lf 10805747849) (lf 131955623329876) (lf 10805747849) (lf 10805747849)) (lf 12685107355) (lf 140202833862875) (lf 141303956250849)) (node (lf 10805829789) (lf 1859779) (lf 1908841) (lf 3539287))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 14967070931) (lf 136905708339384)) (node (node (lf 120407060603027) (lf 15772418144) (lf 120407060603027) (lf 120407060603027)) (lf 8389107757) (lf 9371954918371161194654) (lf 3178761)) (node (lf 29140078370853) (lf 14430101703) (lf 16175145191) (lf 3342701))) (node (node (node (lf 9731907717) (lf 12080930868) (lf 9731907717) (lf 9731907717)) (lf 12685025453) (lf 16175079633) (lf 141303419347121)) (node (node (lf 14295670933) (lf 15772074038) (lf 14295670933) (lf 14295670933)) (lf 1499191) (lf 123709890977949) (lf 139104127525053)) (node (node (lf 103914654638229) (lf 138553901154406) (lf 103914654638229) (lf 103914654638229)) (lf 4228309023) (lf 1153045214564941984) (lf 3506473)) (node (lf 8412490009117514285188) (lf 15637995657) (lf 893035) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 7315529805) (lf 130307497500845)) (node (node (lf 25840603766799) (lf 16107462768) (lf 25840603766799) (lf 25840603766799)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 1024121)) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (lf 12416639157) (lf 53332690034775) (lf 9445881521099197104318)) (node (lf 8191210140627843104918) (lf 4094042145) (lf 1612349146718330918) (lf 3473729))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 7449747535) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 6510272597) (lf 17114783927)) (node (node (lf 87970997764232) (lf 123159664394326) (lf 87970997764232) (lf 87970997764232)) (lf 16845889723) (lf 123710025162911) (lf 1157563659344281824)) (node (lf 10805813393) (lf 15369674949) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 53331750395921) (lf 13577312605488510795824)) (node (node (lf 10182836931262867980292) (lf 131953475846196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387141674136010772) (lf 16846119067) (lf 16980598971)) (node (node (lf 981886983952629915) (lf 139653010145376) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 1843297) (lf 3457297)) (node (lf 88255274378863047984037892) (lf 14430036103) (lf 15638257833) (lf 3441009))) (node (node (node (lf 11342585993) (lf 1335363) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 8855446076609906966672) (lf 9445818464107210014896)) (node (node (lf 117110136283269) (lf 139650191573046) (lf 117110136283269) (lf 117110136283269)) (lf 170428463505430) (lf 123709890928845) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 16643981419) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705591) (lf 15504023779) (lf 3309867)) (node (lf 30239724216359) (lf 127557309087940) (lf 1925347) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 14832771277) (lf 1957999)) (node (node (lf 113809185431687) (lf 16912769148) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 6376054807) (lf 1024101)) (node (node (lf 118209782145159) (lf 17046683715) (lf 118209782145159) (lf 118209782145159)) (lf 16711622839) (lf 53332690001951) (lf 141304359002353)) (node (lf 18144022470673) (lf 1441185969645944864) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 16040730831) (lf 140203773452463)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 189124053745748) (lf 2039929)) (node (node (lf 101165808386184) (lf 15772336214) (lf 101165808386184) (lf 101165808386184)) (lf 1548349) (lf 140202699612375) (lf 3227907)) (node (lf 1335331) (lf 117111747289221) (lf 62129454227497) (lf 3514795))) (node (node (node (lf 22541129293831) (lf 15771877406) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 14027448465) (lf 141303419363565)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447573) (lf 51133398294557) (lf 9372081034554964132026)) (node (node (lf 33537050976269) (lf 131956697071716) (lf 33537050976269) (lf 33537050976269)) (lf 139100905906333) (lf 123710025113761) (lf 3359007)) (node (lf 125906229469349) (lf 127007486173319) (lf 16712016101) (lf 3539313))) (node (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 47832446984199) (lf 14362894422) (lf 47832446984199) (lf 47832446984199)) (lf 105015777091751) (lf 123709890863261) (lf 210015244632158)) (node (node (lf 8117414157133615890572) (lf 17046683755) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015911309471) (lf 128108474425541) (lf 3391797)) (node (lf 56628540203047) (lf 127557309071496) (lf 62129722662989) (lf 9663963152)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 13758931085) (lf 69826572574799)) (node (node (lf 113810124955783) (lf 100066832859176) (lf 113810124955783) (lf 113810124955783)) (lf 3288670225) (lf 122609976631495) (lf 827445)) (node (node (lf 12416376981) (lf 125358553464916) (lf 12416376981) (lf 12416376981)) (lf 16711622825) (lf 69825364451359) (lf 141304358904033)) (node (lf 2214830097) (lf 581699) (lf 8781695141208057757862) (lf 3293515))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 13893165199) (lf 9372026984762366017710)) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 14967087323) (lf 141303956185273)) (node (node (lf 50029859676187) (lf 139652339056726) (lf 50029859676187) (lf 50029859676187)) (lf 4094074925) (lf 122609976598687) (lf 3449251)) (node (lf 1368227) (lf 1630279) (lf 136904835916005) (lf 3424615))) (node (node (node (lf 9731907719) (lf 139648580960286) (lf 9731907719) (lf 9731907719)) (lf 1053944579064430754) (lf 16174948557) (lf 141303419347177)) (node (node (lf 12147990677) (lf 123157516910646) (lf 12147990677) (lf 12147990677)) (lf 846777897163571348) (lf 68725987057693) (lf 141304224768189)) (node (node (lf 103914654638235) (lf 15435915366) (lf 103914654638235) (lf 103914654638235)) (lf 1564735) (lf 141302345474209) (lf 3375401)) (node (lf 125905692565637) (lf 15637995717) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 15301640227) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 1744981) (lf 2023603)) (node (node (lf 10671546503) (lf 15302418532) (lf 10671546503) (lf 10671546503)) (lf 135801968320663) (lf 139103053717661) (lf 1720444884026638398)) (node (node (lf 88521357615255) (lf 139654083887216) (lf 88521357615255) (lf 88521357615255)) (lf 140200551833775) (lf 130307497435301) (lf 3424567)) (node (lf 127005338443943) (lf 1794253) (lf 110016824868412175078228012) (lf 100065222246416))))) (node (node (node (node (node (lf 286739) (lf 125353990062096) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 1794243) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 1335403) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 120960574963908) (lf 1859763)) (node (node (lf 14429905047) (lf 1925315) (lf 14429905047) (lf 14429905047)) (lf 9076653869361651826838) (lf 9298167940976811278492) (lf 9445881521099734106334)) (node (lf 122606218076311) (lf 1144019321196298398) (lf 1062977070777794724) (lf 3375425))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 1695823) (lf 140203907735783)) (node (node (lf 114910844690577) (lf 123156577386536) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849705) (lf 1108003719927611542) (lf 16712130743)) (node (node (lf 12416458901) (lf 136353669906516) (lf 12416458901) (lf 12416458901)) (lf 16845873339) (lf 123710025195679) (lf 1157564759124410608)) (node (lf 88521357631633) (lf 1613893) (lf 62129454243941) (lf 3227993))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (lf 368675) (lf 1712209) (lf 62129722499121)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 16846151899) (lf 140754200363192)) (node (node (lf 120409073901723) (lf 131956428636256) (lf 120409073901723) (lf 120409073901723)) (lf 8389107741) (lf 9371954918371161129118) (lf 3244301)) (node (lf 55528357437477) (lf 15503843527) (lf 132506789404841) (lf 3211631))) (node (node (node (lf 9731907717) (lf 12214255651) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 15101206673) (lf 141303419314353)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 139103053766869) (lf 1153060609606910172)) (node (node (lf 121506840682645) (lf 139653412798566) (lf 121506840682645) (lf 121506840682645)) (lf 8523341879) (lf 9445746397716005126304) (lf 3522857)) (node (lf 8412526037914533249156) (lf 15638077637) (lf 909419) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (lf 8486322024707362447522) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 9961593105863934074886) (lf 16643981347) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 120960574849172) (lf 991333)) (node (node (lf 100615985488007) (lf 16644595832) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297269) (lf 69825498701915) (lf 9445881518900173848766)) (node (lf 8191210140627843072142) (lf 1441185969645944864) (lf 1612345848116068390) (lf 3506497))) (node (node (node (lf 13221601413) (lf 10469859356) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 7449731143) (lf 140203907735727)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 8120885333) (lf 16577781975)) (node (node (lf 101165808402580) (lf 125358687682646) (lf 101165808402580) (lf 101165808402580)) (lf 12550824091) (lf 140202833862863) (lf 3162371)) (node (lf 15100813469) (lf 14295801989) (lf 62129454243881) (lf 3375457))) (node (node (node (lf 13356032135) (lf 125354929586206) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 62128917192721) (lf 13577312605488242360368)) (node (node (lf 10537312403) (lf 136351522422836) (lf 10537312403) (lf 10537312403)) (lf 101716973740181) (lf 9224371956933029675162) (lf 17114816731)) (node (node (lf 981886983818403986) (lf 126459138850916) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996946589) (lf 6510223393) (lf 3490065)) (node (lf 99517413531813) (lf 15503777927) (lf 136905372803301) (lf 3457393))) (node (node (node (lf 1187977) (lf 1597603) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 170427993604118) (lf 139103322218709) (lf 1153060608667254972)) (node (node (lf 8117288054694580748428) (lf 16644923512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216672815) (lf 8634112179769926238370) (lf 3326251)) (node (lf 56628003282983) (lf 114362498449544) (lf 2056427) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 15906513101) (lf 69826572574823)) (node (node (lf 96217938927759) (lf 17046683683) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 5839052823) (lf 1024085)) (node (node (lf 7896026205551422750854) (lf 17047249022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622761) (lf 69825498701903) (lf 141304359002337)) (node (lf 2214846493) (lf 175926021586976) (lf 131407143297191) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 138548935098396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289445) (lf 14027448463) (lf 131407143362735)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328720) (lf 189124053827670) (lf 141303956300009)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 122610245099679) (lf 3252619)) (node (lf 303139) (lf 125907840311429) (lf 66527500738601) (lf 3539297))) (node (node (node (lf 1188959098322862084) (lf 131951999451166) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1925295) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 101716973625493) (lf 68725987057749) (lf 2072701)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 851282596235411612) (lf 141302345490593) (lf 3490079)) (node (lf 125905424130181) (lf 127008023044231) (lf 136904835899561) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 14362632278) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 14430134419) (lf 2056439)) (node (node (lf 10671546515) (lf 15033172035) (lf 10671546515) (lf 10671546515)) (lf 101717107859607) (lf 139103322218653) (lf 210015244632126)) (node (node (lf 1302559) (lf 17047576702) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 130307766132933) (lf 3473717)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 62129722662957) (lf 10939924496)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 15906611405) (lf 69826572574767)) (node (node (lf 927828394321764486) (lf 11274838056) (lf 927828394321764486) (lf 927828394321764486)) (lf 7583703081) (lf 122609976533143) (lf 696373)) (node (node (lf 10805764233) (lf 126458065109076) (lf 10805764233) (lf 10805764233)) (lf 1116994424628740264) (lf 69825364418639) (lf 141304224751857)) (node (lf 53328528777233) (lf 1614019) (lf 9076843046387410583718) (lf 3359063))) (node (node (node (lf 9597689991) (lf 92369580261406) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123428) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 14832853203) (lf 140754200477928)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 4094074909) (lf 140202699579551) (lf 3514795)) (node (lf 1466531) (lf 56630687948871) (lf 15638257893) (lf 3457383))) (node (node (node (lf 11342520455) (lf 11274616867) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 14027432081) (lf 132507057856721)) (node (node (lf 14295474325) (lf 125356540198966) (lf 14295474325) (lf 14295474325)) (lf 828761849185206420) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 121506840682651) (lf 15772467302) (lf 121506840682651) (lf 121506840682651)) (lf 4228341815) (lf 141302345375905) (lf 3408169)) (node (lf 125906229436549) (lf 13356277897) (lf 16175145129) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 15302156388) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 6241820693) (lf 2056419)) (node (node (lf 12282224791) (lf 15435874371) (lf 12282224791) (lf 12282224791)) (lf 7010591510958326464662) (lf 139103053652125) (lf 141304358985951)) (node (node (lf 105014166282395) (lf 138555109113976) (lf 105014166282395) (lf 105014166282395)) (lf 140200551833759) (lf 1062977070778040516) (lf 3473719)) (node (lf 100616656707719) (lf 1925325) (lf 139104396091621) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 1925339) (lf 139104127590605)) (node (node (lf 1171471) (lf 1925283) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 120960574963860) (lf 1728691)) (node (node (lf 100615985488019) (lf 16107044931) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 9298167940976408625308) (lf 9445881521099734106302)) (node (lf 7010483411371519295630) (lf 1144019321196232862) (lf 1892455) (lf 3408193))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 5436465223) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 125355600674856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 1108007568553853078) (lf 17114783975)) (node (node (lf 12416360585) (lf 138552693194836) (lf 12416360585) (lf 12416360585)) (lf 12819325107) (lf 123710025162959) (lf 1157564759124345056)) (node (lf 10805829777) (lf 14295867589) (lf 66527500755045) (lf 3293529))) (node (node (node (lf 13355835527) (lf 116558836432926) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 29139004465171) (lf 12080472116) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 14967070875) (lf 17114833147)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 9371954918370892693662) (lf 3211535)) (node (lf 29139809902597) (lf 13893165191) (lf 16712016103) (lf 3342703))) (node (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (lf 15906250925) (lf 16174948497) (lf 141303419117745)) (node (node (lf 117108525670533) (lf 136351656640566) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036613654) (lf 121510733455517) (lf 1153060609606910140)) (node (node (lf 121508719763613) (lf 16107044971) (lf 121508719763613) (lf 121508719763613)) (lf 8523341871) (lf 1153045214564843680) (lf 3162411)) (node (lf 8412526040113556504708) (lf 15637979273) (lf 1941739) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 7315496973) (lf 9298240007368015970476)) (node (node (lf 87420906365063) (lf 16644333688) (lf 87420906365063) (lf 87420906365063)) (lf 3288719401) (lf 1761367) (lf 991317)) (node (node (lf 118208171532423) (lf 16912449603) (lf 118208171532423) (lf 118208171532423)) (lf 12416639145) (lf 53332690001999) (lf 9408965512754617893054)) (node (lf 8191210140077751713934) (lf 175926021685296) (lf 13208364209916567142438) (lf 3522881))) (node (node (node (lf 11074183301) (lf 15771861020) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 14027448519) (lf 132507191861423)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 8120967255) (lf 16577781943)) (node (node (lf 101165137297544) (lf 126458199326806) (lf 101165137297544) (lf 101165137297544)) (lf 16845856923) (lf 123710025097375) (lf 3187075)) (node (lf 15100813457) (lf 15369543813) (lf 66527500754985) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 15101206735) (lf 13577312604388730732592)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 103915996995749) (lf 1810525) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 15301697636) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 12986944728738600452128) (lf 3227925)) (node (lf 125905692598437) (lf 127008023109831) (lf 16175145189) (lf 3482023))) (node (node (node (lf 11342585993) (lf 14227767331) (lf 11342585993) (lf 11342585993)) (lf 12684992653) (lf 14698586323) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 123709890928797) (lf 2089087)) (node (node (lf 8117414157133615939732) (lf 16912449643) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 1876069) (lf 3457325)) (node (lf 30239321546759) (lf 127556637982856) (lf 1941613) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 57727112241161) (lf 14832738501) (lf 62129856897103)) (node (node (lf 113810124972175) (lf 17046986878) (lf 113810124972175) (lf 113810124972175)) (lf 3288703017) (lf 52232641372183) (lf 1024053)) (node (node (lf 10805764245) (lf 117661971955796) (lf 10805764245) (lf 10805764245)) (lf 136901614280873) (lf 69825498701855) (lf 141304358969585)) (node (lf 2214846481) (lf 175925887369248) (lf 9076870068535266394310) (lf 3195211))) (node (node (node (lf 2617319431) (lf 139648446742556) (lf 2617319431) (lf 2617319431)) (lf 101716168319113) (lf 14966972615) (lf 140203773255855)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (lf 1080961229026295952) (lf 1794139) (lf 141303956299961)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 4094124061) (lf 140202699612319) (lf 3293443)) (node (lf 319523) (lf 125908377182341) (lf 66528037642281) (lf 3391845))) (node (node (node (lf 9731907719) (lf 136350046027806) (lf 9731907719) (lf 9731907719)) (lf 1532067) (lf 123709085573265) (lf 132507192074449)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 53332555767837) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1135011022429913260) (lf 141302345474257) (lf 3522847)) (node (lf 99517413499013) (lf 8486466157489704943750) (lf 15638241449) (lf 3449251))) (node (node (node (lf 9887797121271134789636) (lf 15033172003) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702695) (lf 14698569875) (lf 2023651)) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (lf 105015642742935) (lf 139103053717709) (lf 210015244501054)) (node (node (lf 86441664369572614550798358) (lf 136355548954736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866527) (lf 130307766132901) (lf 3359031)) (node (lf 100617059377319) (lf 1695949) (lf 68727060930637) (lf 92368640737296)))) (node (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 14832738445) (lf 69826438291535)) (node (node (lf 927837191354310790) (lf 13087604776) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695639569) (lf 1108007568553951430) (lf 17114800375)) (node (node (lf 12416458903) (lf 14227955796) (lf 12416458903) (lf 12416458903)) (lf 1414164371881811994) (lf 69825364418591) (lf 141304224751841)) (node (lf 6509830173) (lf 1630403) (lf 9076870068535266164902) (lf 3424599))) (node (node (node (lf 10134560903) (lf 98966650126366) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 14966972559) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 117659824472116) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 16846135515) (lf 1153058410315186360)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 8389107765) (lf 140202699514015) (lf 3547567)) (node (lf 1859747) (lf 56630687883271) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 1122439) (lf 11275624488) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 132506252353741) (lf 132507057856689)) (node (node (lf 12147925125) (lf 126456051843126) (lf 12147925125) (lf 12147925125)) (lf 846776247694688404) (lf 123709890978005) (lf 141304224653501)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (lf 8523341883) (lf 1153045214564942032) (lf 3424553)) (node (lf 6641602578041397330052) (lf 15638077639) (lf 16712016041) (lf 3416479))) (node (node (node (lf 112710479093893) (lf 15435874339) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 121510330785941) (lf 2056403)) (node (node (lf 14429708439) (lf 15436636262) (lf 14429708439) (lf 14429708439)) (lf 9076653869361651925158) (lf 9298167940976811344076) (lf 141304358887647)) (node (node (lf 122606352326811) (lf 139654620758136) (lf 122606352326811) (lf 122606352326811)) (lf 140200551768223) (lf 1062977070778040484) (lf 3506487)) (node (lf 127005875314855) (lf 1695939) (lf 132507057823949) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 17043571204103) (lf 16107044899) (lf 17043571204103) (lf 17043571204103)) (lf 16040452239) (lf 117112082825364) (lf 1126035161941164210)) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974313) (lf 1826911) (lf 9445881521099733975230)) (node (lf 8191075032088930599054) (lf 1144019320927797406) (lf 1612349146718330950) (lf 3440961))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 6376005711) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 828750302433935496) (lf 139652204838996) (lf 828750302433935496) (lf 828750302433935496)) (lf 12819325083) (lf 140202833862871) (lf 1157564758855909600)) (node (lf 15100813471) (lf 15369609413) (lf 57731273498665) (lf 3391835))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 62128917192781) (lf 13577312605488510992432)) (node (node (lf 46732801187861) (lf 15772057652) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 14698569883) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 9371950412022486253726) (lf 3293455)) (node (lf 55528894308389) (lf 15503909063) (lf 136904835915945) (lf 3375473))) (node (node (node (lf 1122437) (lf 1597475) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (lf 170428463505446) (lf 139103053766813) (lf 1153060609606779068)) (node (node (lf 121506572181645) (lf 16108052592) (lf 121506572181645) (lf 121506572181645)) (lf 8523341855) (lf 1153045214430625952) (lf 3244331)) (node (lf 1368103) (lf 15638077577) (lf 1958123) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 139647641436176) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 96216999387271) (lf 16912449571) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 6376054855) (lf 991285)) (node (node (lf 118209782210711) (lf 16913031292) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 69825498701911) (lf 141304359002361)) (node (lf 1318945) (lf 175926021685280) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 14966989007) (lf 140203773452495)) (node (node (lf 10134659219) (lf 136350717116456) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 8120967253) (lf 16577650871)) (node (node (lf 101165808402568) (lf 14362173526) (lf 101165808402568) (lf 101165808402568)) (lf 9224227824150620029082) (lf 140202833862815) (lf 3195139)) (node (lf 1008894837821505680) (lf 125908377247941) (lf 66528037642341) (lf 3490145))) (node (node (node (lf 1122313) (lf 10604077086) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 16174948559) (lf 132507192107241)) (node (node (lf 14295408787) (lf 139650057355316) (lf 14295408787) (lf 14295408787)) (lf 103916265447589) (lf 53332555816989) (lf 16846119099)) (node (node (lf 1286173) (lf 15772450916) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 123710025212065) (lf 3522845)) (node (lf 99517145063557) (lf 118211393151111) (lf 132506789388457) (lf 3506545))) (node (node (node (lf 1384585) (lf 14228414548) (lf 1384585) (lf 1384585)) (lf 15906349229) (lf 14295916691) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 139103322218701) (lf 69826438225983)) (node (node (lf 8117414155484147122316) (lf 16913358972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216607263) (lf 13134568226422339960868) (lf 3375413)) (node (lf 56628540153895) (lf 127557309087880) (lf 68727060930661) (lf 86871082516496)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 15906480325) (lf 62129856897071)) (node (node (lf 113811198713999) (lf 98967321215016) (lf 113811198713999) (lf 113811198713999)) (lf 7583703085) (lf 1540282755446259734) (lf 827477)) (node (node (lf 10134659209) (lf 123159530176596) (lf 10134659209) (lf 10134659209)) (lf 16711622837) (lf 69825364451415) (lf 141304358969569)) (node (lf 6509830175) (lf 1597507) (lf 9076870068535266394278) (lf 3244363))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 16040714439) (lf 9372026984762366017742)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 1080961228892078224) (lf 1558297154291458074) (lf 136905775456441)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 8389107771) (lf 140202699579599) (lf 3350935)) (node (lf 1351843) (lf 8412670172895966150788) (lf 132506789404901) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 138549069316126) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 15101206733) (lf 141303419363537)) (node (node (lf 10537312389) (lf 117659958689846) (lf 10537312389) (lf 10537312389)) (lf 846777897163571364) (lf 53332555702301) (lf 141304224768221)) (node (node (lf 88521223397525) (lf 139653278580836) (lf 88521223397525) (lf 88521223397525)) (lf 1135011022429847708) (lf 123709890896033) (lf 3227941)) (node (lf 125906229502117) (lf 14027382981) (lf 16712081641) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 14429642899) (lf 15301640259) (lf 14429642899) (lf 14429642899)) (lf 135802505322647) (lf 121510330736797) (lf 1720444884026638398)) (node (node (lf 86441664369572614550765582) (lf 138554572243056) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 105015642808479) (lf 128108474179749) (lf 3408183)) (node (lf 96218610196615) (lf 1679555) (lf 68727060930605) (lf 98965710602256)))) (node (node (node (node (lf 9463472261) (lf 13087506460) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331913224) (lf 15906480269) (lf 69826438291503)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 999917328870719638) (lf 16712130791)) (node (node (lf 12416376969) (lf 15772319828) (lf 12416376969) (lf 12416376969)) (lf 12819341499) (lf 123710025195735) (lf 141304224686305)) (node (lf 6509830161) (lf 1728707) (lf 9076870067985174806694) (lf 3490135))) (node (node (node (lf 11208302727) (lf 100066161770526) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 14832853147) (lf 140754200477880)) (node (node (lf 120407194837147) (lf 15033262176) (lf 120407194837147) (lf 120407194837147)) (lf 4094009373) (lf 8265145767599913156766) (lf 3383707)) (node (lf 1351717) (lf 12027664488512300269574) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 11342520455) (lf 12080021539) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 123709085556881) (lf 141303419347153)) (node (node (lf 14295408773) (lf 12214689846) (lf 14295408773) (lf 14295408773)) (lf 846777897163456660) (lf 139103322218715) (lf 141304224522429)) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (lf 4228309039) (lf 1013431976714698912) (lf 3457321)) (node (lf 8412526040113757855906) (lf 14027382921) (lf 9150666052579048063144) (lf 3359103))) (node (node (node (lf 918828891648401540) (lf 15436374118) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 117112149942421) (lf 2056371)) (node (node (lf 12282159239) (lf 1925187) (lf 12282159239) (lf 12282159239)) (lf 9076653869361651925142) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 105014166282391) (lf 139654889193596) (lf 105014166282391) (lf 105014166282391)) (lf 860289795624386718) (lf 1044961022799544484) (lf 3522871)) (node (lf 127004935774343) (lf 1794255) (lf 132507057823917) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26060c98361071d 0x260e48a84ad122d 0x260c25784ab1251 0x1ba427c88309307) (w 0xc0a4c2c3310676 0xbfa17dc2fb0cf2 0x73c16f43038572 0x1bd24c4c0e3130f)) (q (w 0x9a40b4498b86da 0x19c00c498d84ce 0x1f743da498f80ba 0x1a9c29b849c8f6b) (w 0x1e6e3f0879a9323 0x262a4c9c7e10ee9 0x1f743ed49958a2a 0x266630986f2932f))) (q (q (w 0x101c04180910151 0x19dc33e87028123 0x55c05881449337 0x1ce43f286f482af) (w 0x148c20347398f3a 0x19f4242499d8a5a 0xba24d0c6e3133f 0x1b1437149a381de)) (q (w 0x269e35384a0934b 0x1f843ef49a981fa 0x3cc07c80189357 0x127c33b84a4935b) (w 0x26be29283c1093f 0x3a44d8c3ab090d 0x8424dac67d1367 0x26924dbc27d05e2)))) (q (q (q (w 0x233446789b98e1e 0x17ec48c49bb9196 0x1b8a4dec921124a 0x69c09749bf8ce6) (w 0x270e07084849383 0x248c4e2c3170d85 0x177436149c79386 0x1c744e5c3191393)) (q (w 0x232c45f8897119a 0x273e3ee8784939b 0x1a744e8c5d712f1 0x1e524e9c6bf0d86) (w 0x1d161f987450fb2 0x1b0a3cac6c50dcd 0xc5c45749d58e1e 0x1c3c35d49d78626))) (q (q (w 0x276e1e4804c93b3 0x2776354837b05fd 0xea44efc5fb0af5 0x278e2ea857a93c3) (w 0x1eba4f2c3c70b35 0x273c3b847af8f62 0x27a6164838b13cf 0x27ae3f487af0a99)) (q (w 0x12824f6c3c70945 0xe9424149ef8a52 0x225c18c88ca93e3 0x1b1437249d793ae) (w 0x14ec1e484a493e7 0x253c12c44a58d4e 0x27d60db81cb03a2 0x1bd24fbc3c9093d))))) (q (q (q (q (w 0xc544e449f986c6 0x27f63f0878293f7 0x1e0a4ffc7130f29 0x6840c24a019326) (w 0x28162eb86c29407 0x2082503c1cb04b1 0xb62504c81901c2 0xe942454a0b8cf2)) (q (w 0x283e0d08186941b 0x159a508c77505cd 0x1b6c2bd4a1388c2 0x1a743508938942b) (w 0x28660708896942f 0x1f843e34a1b913e 0x192c50fc7b7143b 0x288e35186c09443))) (q (q (w 0x3844914a258bba 0x17ec3754a279196 0x28ae50083929453 0x28b649280e11199) (w 0x28be46780e1124d 0x28c646480e11241 0xfcc3b487a90f31 0x1a8435f4a33848a)) (q (w 0x28de15e82d8946b 0x17743604a3981aa 0x28f61e480189477 0x1cde12287370ed5) (w 0x12123b5c6a10d81 0x1aa417f4a3f88d6 0x290e1a786e69483 0x4a24d4c53b1351)))) (q (q (q (w 0x36c45d4a458342 0x1212504ca0901b2 0x103c1f74a4789f2 0x1f743b84a4987da) (w 0x223448580189497 0x293630086ea9217 0x122a527c3c90945 0x29461d284f701a6)) (q (w 0x962529c34f05b1 0x27f43ef437386e6 0xe5252ac39313fb 0xe7451e49e793ce) (w 0x295e34284a2947b 0x212252cc5530dcd 0x8f252dc1ab0342 0x27da52ec1b70372))) (q (q (w 0x13ac2b04a5f8a3e 0x14a424f4a61834e 0x29963f087b694c7 0xc02533c5fb0ccd) (w 0x132a534c6770d0a 0x13bc2ae4a6b8d8e 0x29be354830094db 0x1afa3b4c7690489)) (q (w 0x14bc2b24a718d3a 0xc644a24a73834e 0x28743ef4a759146 0x199a50ec6f30fbf) (w 0x10542034a77882e 0x15942b384350972 0x11d40a084ca94f3 0x29ee4fe89988283)))))) (q (q (q (q (q (w 0x210e41c88430031 0x29f607e810101ee 0x21cc47889ad108d 0x26b44224a7d94fa) (w 0xc024d6c8ed10de 0x6ec4328a7f8d5e 0xae45294a818372 0x3fc07a801894a7)) (q (w 0xe3a541c91311d2 0x279c1644a859402 0x1a1a4f3c1c70536 0x13dc5064a87897a) (w 0xfc4208848a9513 0x11bc203898f074a 0x19ac392498f88da 0x138c25e870d0c1e))) (q (q (w 0xea41eb84070972 0x263c2438485074a 0x33c00c498f873a 0x263e1ce898f01be) (w 0x2452545c06b0251 0x9d44c78a8d8d36 0xc44104824704fa 0x164c1e189310632)) (q (w 0xc5c45e85490372 0xf1c34f86c10d76 0x1532547c04b0b22 0xed42434a918336) (w 0xb9650082e49527 0x22ea54ac3611302 0xc5c45a4a97862e 0xc4446a4a998622)))) (q (q (q (w 0x2a761b182e69537 0x2a7e1b18a8505cd 0x1d6a3edc9cf0fb5 0x4c23b8c7710fba) (w 0x1f543c349cf81ae 0x105c3064aa18eba 0x1b0434a8a969547 0x164454784a9124a)) (q (w 0x5740944aa58d3e 0x3ac03580a51406 0x125c3fe8821108a 0x63c0cf819d032e) (w 0x1cec3c1879f0726 0x9d43ba877d0e7e 0xb9c14d827f04fa 0xd8c287889f0412))) (q (q (w 0x248454d83110632 0x1c3c38d86c1124e 0x1a7c1dc86bb154a 0x164402581e70372) (w 0x121239dca8f0952 0x1e82547c6870dae 0x2a6e3bf84970e7a 0x12c0dc83c3131d)) (q (w 0x9f413a85930b22 0xc64104824704a6 0x12c0dc85490622 0x1a7c39d86bb0d82) (w 0xea42bf45938b22 0x263e36786868e77 0x1e72552c3430729 0xcec1ca479d8faa))))) (q (q (q (q (w 0x65c1b38392954f 0x2aae36287029553 0x1de63f287d50ef1 0x1cc2556c6f505ce) (w 0x2abe00287670fa6 0x15ec2bf826b0c19 0x2ace1a682589563 0x2aca3aec7d50eb9)) (q (w 0x281c16d4ab3868e 0x2ad615c82da940f 0x132a39fc73f1421 0x15ea508c13f09ce) (w 0x1b243434ab78c0a 0xd4412c4ab98586 0xc9c1c043498692 0x3021a8c18b030e))) (q (q (w 0x19845514381857a 0x15f4120857f04ca 0x962551c31503a2 0xb6c16c837104ce) (w 0x1a1a55dc2b90606 0x1ec43cf4abd857e 0x28de0688a368f3f 0x16c455fc1c70431)) (q (w 0x2b0e1b18aac9583 0x2ab2562c6c70d0d 0x199a563c51506da 0x199c307866f04ca) (w 0x2b2e36682589593 0x1cc639987310009 0xb5a399c471131d 0x1cf43b14acd8572)))) (q (q (q (w 0x1dfe39e877e8ec7 0x912567c1f904b1 0xc2c55a4aaf955e 0x1d9e3b3824495a3) (w 0x2b4e17383590e19 0x9623cbc79707e5 0x281a1a5c34b068a 0x281e2f5867f0646)) (q (w 0x1eb43e5c7cd0f95 0x2554387895695ab 0x1c3c38a897695af 0x25fc38d897895b3) (w 0x11cc55c4adb95b2 0x2b7614d8ac09573 0x1e34326873d0fa1 0x2b7e01682d88e7b))) (q (q (w 0xb12570c26705b1 0xcc454f4ae3817a 0x2b9e03b817095cb 0xc0a574c30b1599) (w 0x181c2be4aeb8616 0x1cb4395800495db 0x1cb63e6875e8e57 0xbb23afc5eb1595)) (q (w 0x1b143824acb86c2 0x2bc626a881a95df 0x1c32579c3b50afd 0x4ec0b6437b86f6) (w 0x228428788b295eb 0x11bc160868695ef 0x2bee09d80c095f3 0xdd43864afd81a6))))))) (q (q (q (q (q (q (w 0x2c063f0875895ff 0x1c6c33747758eea 0x2c1618c88b09607 0x4aa583c3190d85) (w 0x63c0954b098342 0x2c361b082e69617 0x1b02587c3670de9 0x11ac2504b118632)) (q (w 0xcb419586869627 0xd561908354962b 0x4c257fc6cd15fd 0x2c6618c8b1780de) (w 0x1b0258dc2990729 0x99c1ab4b1d862e 0x2c8628789f8963f 0x1aea591c2e50725))) (q (q (w 0x1af2592c69f0b22 0x1a544bf4b278616 0x164c4a4871d1653 0x2c744674b2b964a) (w 0x2cae34f85911656 0x22fa596c3110d81 0x1a7c58e89470d2a 0x1c5c2c9870f0b22)) (q (w 0x121a592cb251656 0x14745874b2b88d6 0xc4407d82fe961f 0x287650e8646965f) (w 0xb5a598c6830b01 0x994372867f04be 0x2cce30986f084cb 0x2cd609b81391465)))) (q (q (q (w 0x1f923efc7df0c95 0x92c1c24b378faa 0x15a42cd4b39848e 0x127259dc69f0b72) (w 0x2b7c5744b3d8a4a 0x147c24e4adf8572 0x11cc2514b3f88e2 0x2d0e35781091683)) (q (w 0x1b025a2c5d107dd 0x78416b4b478ba2 0xc025a4c24b0576 0x18f25a5c0490096) (w 0x9a40b84b4d886e 0x187430f8a32969f 0x2d4601881e08c3f 0x1b025a9c5690b2d))) (q (q (w 0x1f543e44b558b8a 0x8323e4c7b90c8e 0x29a417f8b5784fa 0x145c5194b598d0a) (w 0x10242fb836906d6 0x191c37986f1084e 0x1f543e387e50c96 0x16343db87b90fc2)) (q (w 0x16221b5c61303de 0xfc09744278f92 0xbfc5a58b568f93 0x2d5e08184a30602) (w 0x2d6e30985ef084d 0x374098802305b5 0x262e28e898a96bb 0x1ee43ea87e50df1))))) (q (q (q (q (w 0x614291814a8df3 0x13bc22b8566830b 0x2d8637c858896bf 0x1ee25b1c5d712cd) (w 0x267441e4b37966e 0x1eea4cec8b9118e 0x114c2b247bb8f9a 0x2d9e0818a8096cb)) (q (w 0x14942b24b5796ae 0x2c043db4b6988a6 0x2c062eb89208f6f 0x2aba4e7c067139d) (w 0x4dc09a80870112 0x21e0c8817502ee 0x24dc4bf851d10ad 0x128c2c883008113))) (q (q (w 0x8409541358206 0x16e43604aaf825e 0x16fc3614b6b8d3e 0xc7c58f4b6d8e42) (w 0xb7a58fc2db05b2 0x80c17e4b6f81b2 0x2dce1dc858a96e3 0x2dd6010802305bd)) (q (w 0x1a245bbc68d1249 0xbd4023820896f3 0x17ec3724b7b84fa 0x2dfe372896e96fb) (w 0x2e0649086131235 0x62a5c1c0410b35 0x3842434b858a0e 0x2e2634182d6970f)))) (q (q (q (w 0x2e1a5c5c68305b5 0x1c459a4b8d88d6 0x54e0c8815302aa 0x127a5c7c51f093d) (w 0x81c1804b918a4e 0x2e5618f83849727 0xbf431586230419 0xdca5cbc6a90e0a)) (q (w 0x9441ab437386f2 0x2e6e0ed82da9733 0x1c145cec28105f9 0x2e7e35486c506f2) (w 0xae4181827d0601 0x2e8e4fe86f69743 0x9625d2c6130722 0x2e9e33986c91742))) (q (q (w 0xc0a5b8c6ad16e1 0x2e845ca4ba98d5a 0xf2c1f74bab8606 0x2b8657082da975b) (w 0x44a5d7c527134d 0x125a004c009000e 0x2e925d8c7e90f3e 0xd9c5d24bb38536)) (q (w 0xd6417d4bb58a3a 0x2ee63098646976f 0x202614d82991011 0x1e325ddc5590261) (w 0x1fac1c8878d8f1e 0xe461b38390977b 0x5c25dfc3730605 0x2aec5d54bc18052)))))) (q (q (q (q (q (w 0x2aee15c82d91742 0x11025dfc6a9177d 0x2e7c5594095812a 0xea40f04b9f8572) (w 0x25da5e1c2db090e 0xfba5e2c80d053a 0x1a1a5e3c4610b82 0x11c17e4bc9816a)) (q (w 0x1ee63ea87b89797 0x12123eac2e116cd 0xe9c2bd4b6789d6 0x15a42ca4bcd8bfa) (w 0x2f460128486979f 0x2c3a5e9c0730141 0x1d525eac367177a 0xf2c5e347558f1e))) (q (q (w 0x239c1a1881a978f 0x17ec5a882da97af 0x122c4d086850c06 0x2d4607084eb1386) (w 0xb6c57085790c15 0x122c4d08685082e 0x2f6607084eb1386 0x2f6e587836714a9)) (q (w 0x13ac5ec85e51341 0x27725a8cb5101c2 0x1c1a5ecc2b901f6 0x2f763af825906ea) (w 0x1c2638486730e15 0x1c2e15c82bd0225 0x7825efc51d0de9 0x2dea5f0c02904d2)))) (q (q (q (w 0x6dc5f04b7b8372 0x83e0dc820e97c3 0xb12105c1b90415 0x17ac36842c58376) (w 0x18fe2f3863e8da3 0xf5231bc5e70c6d 0x179c31d43d5873a 0x18e62f386388c77)) (q (w 0x11da2b5c3a10ad5 0xe6c1db4477873e 0x8260dc8208876f 0x832108c1b90421) (w 0x179c31e420d8372 0x182e2f2860a8c7b 0x183a306c5e50c19 0x6dc0f0460f8bca))) (q (q (w 0x7760db81dc83c3 0x7920f1c1b703c5 0x6dc0ef41e5836e 0x26de0dc89b683bf) (w 0x1aea575c6a315d5 0xcac5714be38d42 0x2c9e3518b2695c7 0x2d325ecc30917b1)) (q (w 0x1c845024b4d8bce 0x17e62f085f897cb 0x18821dfc399077d 0x6cc0e446218bc6) (w 0x129608684a48393 0x2b7a541c8951505 0x1a8c5974adf8616 0x2f9e34f8b54965f))))) (q (q (q (q (w 0x2b2a512c30f1449 0xd341324acb81de 0x29e61cd8a7884cb 0x2d6a5a4c2551691) (w 0x19dc5ac4b5b8b46 0x4d6355813496b3 0x2d5a30fc5e30c3d 0x4c0484b5785c2)) (q (w 0xdae2d5836a8123 0x1239ac7350009 0x1d9412240058e5e 0x9763b6825c848b) (w 0xfca18ec7810639 0x1e9c25b43f38f32 0x1cbe3f08750896f 0x12da18ec7dd0639))) (q (q (w 0x1f343a444b78fba 0x9763e6825c8e93 0x1d4a3a5c7b10e95 0x1e3c3a747518f62) (w 0x9163eb82448e9f 0x1d32002c7d90009 0x1f4c3ab474d8fa6 0x1d5e3e987908ea7)) (q (w 0x1d1a3b2c7d30f45 0x1ea43c947478f52 0x1e063d487a48edb 0xfca39ac7a90e69) (w 0x240c00c43f38f52 0xff61fe80188f1f 0x621cfc39f0031 0x219c00c439b8736)))) (q (q (q (w 0x1e4e48080188f23 0x621cbc3970031 0xe8400c439d873a 0xfde1fb80188743) (w 0x62201c4030031 0x23e400c4799913a 0x1e9647680188f47 0x623d3c90f0031)) (q (w 0x241c00c47a99226 0x1f3647880188f63 0x623e9c8d30031 0x23d400c47d791fa) (w 0x1f7645c80188fb3 0x623f0c7fb0031 0x5c2034019903e 0x1fee4358406802f))) (q (q (w 0x101a006c00d080d 0x22143fd40138026 0x1e3e442878e880f 0x2b8a2b5c1bd0ad5) (w 0x6c43c847fb8376 0x1e4e44187928f23 0xe821cbc869072d 0x21743cc43a1837a)) (q (w 0x1e8e43d87a28f33 0x1e9a3d2c86f0f49 0x22543d447a79122 0x1ec644487b08f53) (w 0x1f4a3e6c8730f99 0x21fc3eb47d390ca 0x1f6643b87d88faf 0x1f823eec8610fb9)))))))) (q (q (q (q (q (q (q (w 0x205400c47e18fe6 0x1fce2e98aa28033 0x24240ac6af16ad 0x341cf4091800e) (w 0x266c314881f8026 0x28041c5486788de 0x22761b089a310d7 0x1804433852b103d)) (q (w 0x2684237846d0bca 0x2f1a40fc4eb090a 0xeac1cf486780ba 0x13ac242848b08de) (w 0xcec19e88329173 0x17341d483f091a7 0x8c0f048ed88c2 0x242a478c2db15c2))) (q (q (w 0x25ac0068013002e 0x11841d683f091eb 0x3d41cd48f98b9a 0x3d448548fd81fe) (w 0xd844d1490181fe 0x241e356859a9207 0x243e3f5877f05d1 0x3bc1b689139316)) (q (w 0xaec2ff83569317 0x2e2c16f82db0afa 0x4a551c5cf03a2 0x1b9a571c5210a56) (w 0x2f1e3058b5784de 0x122c5f4c4170cfa 0x2fae27589a1090a 0x2fb611e825f03c9)))) (q (q (q (w 0xb625f7c36d1345 0x1b345708bf186ae 0xdcc52046cd8cfe 0x33c06f879897e7) (w 0x11842ed83ee97eb 0x2fe6345891897ef 0xa141bf4bfb8d1a 0x2ff63628aab0e0e)) (q (w 0x2ffe46486131185 0x30061b3836111d1 0x3fc47e839d07d9 0x73c16d4c0381ea) (w 0x2302603c2b9180b 0x2062604c8c90b5e 0xe7a605c33d0686 0x1b8a606ca6903f6))) (q (q (w 0x1a2c4aa4bc7978e 0x114c2ae4c0f8d12 0xe6a609c52b1823 0x122c4e18c1588de) (w 0x306634788c0982f 0x105c5e34c1b8d16 0x13ac4d286c50906 0x227619d889c983b)) (q (w 0x307e07f80f50fb9 0x1532610c4f90dd5 0x2a8410c4c23899a 0x9dc14180a4984b) (w 0x30a601682d6984f 0x5c25a4cb490576 0x182a615c2df17c2 0xb5c20d8c2d84d6))))) (q (q (q (q (w 0x19cc33c86e50dce 0x30c63628706985f 0x30ce15d8b4905b1 0x184c61ac1ef0b11) (w 0x30e628586f4986f 0x128a61dc5f10c89 0xa6c1ca4c3d8cfa 0x17842f18646987f)) (q (w 0x6d40d982189883 0x14cc2388a109887 0x41c0604a118d8e 0x34409d82bd08e6) (w 0x16d42d8895281a3 0x1a9c29d8c30988b 0x31263538c30988f 0x23d2625c41b0c15))) (q (q (w 0x1b243734c4d8a62 0x106620c8082989f 0x1bda628c1ef0b15 0xe5a629c36d0a2a) (w 0xfaa62ac0d501d2 0x39c2424c57878a 0x1b9a62dc4f918b3 0xf044c84c5d8836)) (q (w 0x318627a89f098bf 0x23d2631c0e90909 0x1284632c5390a66 0x31a6309858698cf) (w 0x31ae1dc83c712be 0x1ea2636c1ed05d5 0x31be4b9800d0026 0x31c604680790149)))) (q (q (q (w 0x5d2639c10d13ed 0x26ac37a4c758eaa 0x246263cc7ab18ef 0x31f64928c7b8d22) (w 0x31fe43c8691111d 0x127a640c10d149d 0x1a9c3864c838a72 0x1aac1e3849c990b)) (q (w 0x32263888aaa990f 0x6e42f382811565 0x6d40d9821a9917 0x25fc29d88568437) (w 0x323e0458176991b 0x324616e867f0dcd 0x1704649c3c70b29 0xcc41c74c958c46))) (q (q (w 0x3266018839a992f 0x3400b80130f45 0x1c3431187289937 0x6dc64c4c9d8e0e) (w 0x121c20a85029933 0x32863148aaa993f 0x328e1a6860313e5 0xe72652c7110f29)) (q (w 0x80c2cb4ca7802e 0x1c446514ca98c4e 0x3400987cc9957 0x872656c931002e) (w 0x202a657c3931542 0x2b845e14cb188ca 0x32ce4d982bd01aa 0x1abc1e481110945)))))) (q (q (q (q (q (w 0x32de3c6838e996b 0x1ba265ccba30725 0x1be461a4cbb8d92 0x32fe3db821c997b) (w 0x169c61a842b0b15 0x11ac643442b83de 0x33061dc849e990f 0x23d2661c3c707dd)) (q (w 0x2dca662c44f08b2 0x1b243724cc794ca 0x2aac1428bdc9993 0x782624cca31892) (w 0x328e1858acd15be 0x332e35087150d7d 0x2bac5d58b391945 0x1c0c33d85949757))) (q (q (w 0x333e3bf87bc999b 0x3346289850b07e5 0x142e289850b0f2d 0x144e4b9801718dd) (w 0x1e5e493853b1089 0x162a637c9931539 0x32fe2d381ef197e 0x27ca4eec10f13b9)) (q (w 0x6dc16b4cd38e1e 0x1a042cd4cd58376 0xf2465344a7894e 0x4c3d84ca78782) (w 0xba266bc967002e 0xe7266cc7831326 0x2b542a64cdb81aa 0x337623589b295ab)))) (q (q (q (w 0x127266fc3c7093d 0xfba670c3c10a72 0xedc1f64ce380b2 0xd8c63b4ce59492) (w 0x1654140820899cf 0x11941f74ce98b36 0x29242344ceb80b2 0x15ac3434ced87de)) (q (w 0x33c621783ee99df 0x17a42b54ced99da 0xfbc01283e899e7 0x33de1db83e899eb) (w 0x33e667387830725 0x1bec3434cfb86c6 0x1bee5a1849d0742 0x121a67ec1ef1645))) (q (q (w 0x7bc6574cff81aa 0x30a661482d89a03 0x334a681c2850c75 0xd845914d0598ba) (w 0x29ee53d83929a0f 0x1b42684cccf05d9 0x44424f4d0b897a 0x11cc1cf4d0d8792)) (q (w 0x34461db83ea9a1f 0x1532689c39f007e 0x18a45644d158886 0x180427a89a49a2f) (w 0xc2c5cf8ca29a33 0x39c1a582d89a37 0x1b941358ae89a3b 0x1c3c3628b9f1a36))))) (q (q (q (q (w 0xd9c65c4d1b8616 0x1e1a690c5151a3f 0x1c5435d4d238f72 0x120416e4d258d3a) (w 0x348e69183929a4f 0xefa694c4310c79 0x7c417340398072 0x14c424e4d2b86be)) (q (w 0x32563538c949a5b 0x1654592cb250b2d 0x1402697c69d0dda 0x782280c50507f2) (w 0x11242a645058752 0x34c622685648893 0x18ec3824d338a5a 0x1c7435f4d358d3a))) (q (q (w 0xe0c12883869a6f 0xe1e38b8a708707 0x9c20e81670105 0x9e05380ab04c6) (w 0x2d0a0b3c5ef1439 0x3740984a1d878e 0x1aa45774d3980ce 0x3cc07c87989a77)) (q (w 0x29662a78a589a7b 0x34da69fc71f0dc5 0x13ac2454d418d46 0x35162fd86e29a87) (w 0x2e4a6a3c573178d 0x3f44f74b938d5a 0x2e0e01f8b8293df 0x4b26a4c02315e5)))) (q (q (q (w 0x12826a5c301007e 0x1840984d4d8206 0x35462df86c09a9f 0x128a6a9c71b0d7d) (w 0x19326aac10314d2 0x1741cf4d578896 0x356e1f084a29ab3 0x6946aec0f9025d)) (q (w 0x184c37b4d5f80aa 0x358e1b385151ac3 0x359602780eb0259 0x359e06e8b750259) (w 0x7826b4c4510151 0x4b26b5c0310aee 0xf40984d6d8202 0xee42ca4d6f8256))) (q (q (w 0x14161d585049ae3 0x7826b9cb8b0afd 0x35de16d8d7595c2 0x35e62ff81d70af9) (w 0x35ee06580d70f31 0x164e2ca85930b2d 0x15f2597c377165d 0x172c35e4d7d8ad2)) (q (w 0x49a6c0c7151aff 0x15ea6c1c0d700c2 0x361e2dc8d858ad2 0x1e625cec2851739) (w 0x128a6c4c1050216 0x14142454d8b88d6 0x3a406a87989b1b 0x1a8c5e58aea9b1f))))))) (q (q (q (q (q (q (w 0x1c6c6bf4bcb8572 0x3646023820c9aff 0x1a7c2dc85690b25 0x17ec4df8d7e9b27) (w 0x365623584829aff 0x35aa6cbc69d1861 0xea42414d9995c2 0x36766c682da9b37)) (q (w 0x1bca6cfc4eb0dd5 0x4446c54da1966e 0x369623085649b47 0x1a1a6d3c1b505cd) (w 0x1c543814da98ad2 0x16ac3088911120a 0x5d42c5858f0a2a 0x226c3dd875103de))) (q (q (w 0xba418c877b0efa 0x3ac1cc819706c2 0xeac2414dab91a2 0x36ac07e88409b5b) (w 0x23ec25084c90266 0x131c350849d078e 0xd8c4884dab898a 0x36c634988ea9b5f)) (q (w 0x1c742428db3921a 0x4746d588f30ac2 0x131426384a10232 0x15826d5c6a1097e) (w 0xc5c45b4db58e3a 0x36e6349890c9b6f 0x12fc6d688eb1a6e 0x145467d4dbb898e)))) (q (q (q (w 0x2414387829b1222 0x36e40cb8d530d7e 0x21046dd88f30d42 0xe5c6d688eb01fa) (w 0x131c46884a1016e 0x36ac35084bf098a 0x36ac3508a3a9b77 0x32626d5cdbb1136)) (q (w 0x36ee16f82d9057a 0x36ba62acc550909 0x125a6d7c5610e2e 0x36fe28e8dbd8e72) (w 0x12146e0c0b1072d 0x12fc2638dc39b5a 0x17443fd8cee9b8b 0x1afc35d83170b8a))) (q (q (w 0x33be47f84c70992 0x36e26e3c1230ac1 0x12a44794db98e3a 0x23bc6778db91b93) (w 0x33be6d58dc511d6 0x3bc587851d1761 0x69c2b04bb18732 0x12a4479871d1b73)) (q (w 0x23ca6e5c4bf098a 0x63c0cb8db59b6a 0x125c3d0875502ea 0x372c42080ef0a3a) (w 0x4cc1cc8693121a 0x372e1b184bf098a 0x24446e58dc511d5 0x36ac4778cef0d3a))))) (q (q (q (q (w 0x18ac3844cef91a2 0x370606f8dc09b57 0xb726e2c0dd072d 0x11842ae4b319662) (w 0x37361d5848a9b97 0x12bc4754dcf81ca 0x374e231855e9ba3 0x1a3c4758c55116d)) (q (w 0x242425f84c70d1a 0x12ac4754c5599de 0x37561d5839699df 0x16526ebc4ad11dd) (w 0x1a943178dd98786 0xc4c0e882de9bb7 0x1a9431187029bbb 0x31d663a87a09bbf))) (q (q (w 0x121a6f0c46b1351 0x1a2c47b4de3874a 0x11ac24383a91bcb 0x23bc25788eb1b82) (w 0x370a6f3c8f3095a 0x69c0a34dc388d6 0x11342af4de98356 0x37b63558c929bd7)) (q (w 0x370e6e1868d11d5 0x36fe07783991b7d 0x31d61cc8c75092d 0x37be2558a0d11d5) (w 0x2fc255848511d5 0x370c4778de90162 0x4ac037831a9bd3 0x305c05b8df18252)))) (q (q (q (w 0x122c43483ab072e 0x379c6f486b11b82 0x370c4778cef18aa 0x18a429587089b87) (w 0x5c00683969bd3 0x37d61d683ea9be7 0x23aa6fbc3a9090d 0x1a24346890d09d6)) (q (w 0x370e6f38dc31bf3 0x7726f3c6ab0945 0x1bc0964dfb84d6 0x37fe09d881c9bfb) (w 0x31424f6c6ab13d9 0x2c46e24e018732 0x76c15e83969b8b 0x1222701c2df05b2))) (q (q (w 0xf1c1f64e058af2 0x18a429e87089c0f 0x382e27c86e89c13 0xe5a67bccf519ed) (w 0x2102706c0b101ca 0x14f40064dff9bfe 0x9441908bdd1a0a 0x21a40a581470496)) (q (w 0x1b14387869d11fe 0x52c70688b89c1f 0x36b433e86e70642 0xe5c434871d09d6) (w 0x3bc2888c749c23 0x37c27c8dcc9c27 0x77c04080329b9b 0x4a418b8319034a)))))) (q (q (q (q (q (w 0x3ac6de41df825a 0x285435d4dbd8732 0x19c6de81df0ba2 0x11ac27a88ef0a1e) (w 0x121c24586770d02 0x92c48883631baa 0x37340a581471c1e 0xe5c70888f301be)) (q (w 0x285618b8c2883bf 0x52c190869b116e 0x28561a78a149b7b 0x23ea6eac3191475) (w 0x285445b4e0f8b8a 0x4a250acdbd0d36 0x7e06b8171003e 0x4a26dec3c70b39))) (q (q (w 0x1a6c45b4e1180ce 0x23ac50a83969c2b 0x31546e1890903be 0x69c69941df91a2) (w 0xc5c5ba8130942b 0x2dd6071834f02b6 0x68470189891855 0xd3c0718b75062e)) (q (w 0x1fec195814d0296 0x370c4848c5503be 0xf0425141df872e 0x262635084a08657) (w 0x2fc47f832b002d 0x33ca5bac6a1016e 0x1a1c374860513da 0x2dc05f86a1017a)))) (q (q (q (w 0x1a6c6db812a9857 0x334c2a1817d82fa 0x13bc27a841b11d6 0x2fc05884a11856) (w 0x2dd41fa86a1016e 0x1c746e488ea96eb 0x2a2a615c6e7090a 0xc5c16c4db7834a)) (q (w 0x380e2eb8d249b93 0x372470bc699116d 0x23ac24383a911ee 0x6746ff4e198952) (w 0x2c470c4dff832e 0x385270dc0bd017e 0x13ac4758e1d9b92 0x2c405e8e1b11e6))) (q (q (w 0x23bc05880bf1856 0x372445b4b7596ea 0x38745b388ea9857 0x386e05880bd017e) (w 0x150a70ec69711ed 0x23bc25084a3086a 0x387e48888411b7e 0x1e341c7833b1855)) (q (w 0x128428386f50fd6 0x207470c836311de 0x23cc6ff8e1f0276 0x2fc05883631c36) (w 0x207648880bd016e 0x23ac615c4f5147d 0x19cc362881c9c33 0x1c3c6cb481d96ea))))) (q (q (q (q (w 0x1b7c1f286c296eb 0x12a44758485090e 0x4ac09681a711e6 0x365e05b80bf0162) (w 0x171470dc69f0d75 0x2a7c0f788fb1c3f 0x121447986df1bfe 0xcc405f80b116ce)) (q (w 0x23aa6ffc3191136 0x22dc6ff8e218d36 0x17146794dff862e 0x23ac35d84870ae2) (w 0x1c3c36286870d36 0x22dc6ff89110d3a 0x2fc0588d97062e 0x14446da4d97817a))) (q (q (w 0x1df43cf84970a0e 0x3bc0ac815f1206 0xe646cb88410292 0x1c3c2a14d978642) (w 0x4a41f086bb0e3a 0x10d4058813b02b2 0x2fc35084a10946 0x5f40a44db5816e)) (q (w 0x2fc35084a10162 0x5c6da8e19016e 0x1a8425084a3086a 0x2c447f8d9711de) (w 0x207419080b7017e 0x242462a88d103be 0x327c242417d9b86 0x4b40bc813083bf)))) (q (q (q (w 0x327e34a88b6903b 0x52c1908d979b92 0x37040ef8685017e 0xd847094db5921a) (w 0x37fe0c781a11082 0x4c4709c317193d 0x243409980671bfe 0x24241cb8e0d02fa)) (q (w 0x234423588ef1b86 0x37fe1cb8e0d1362 0x36d270cce011135 0x370c484817d1bfe) (w 0x31d26ffc8f318aa 0x57c6cb4e2386c2 0x37fc05f80bd090a 0x242462a8db51c1a))) (q (q (w 0x2f60be890d1b86 0x386262accd9071d 0xe4a6cbc5a10bb2 0x17145244db58532) (w 0x2a145864dff878e 0x36c2706c361067a 0x2f60be890d017a 0x226a6d8c3191135)) (q (w 0xd5c2d581ab1632 0x372457088fb0642 0x371448286790d3e 0x1b0c45b8721163a) (w 0x16844868e130d2a 0x1a7438b86ba9c33 0x3bc54d89a29c4b 0x149c42088ef06c2))))))))) (q (q (q (q (q (q (q (q (w 0x389e28383990a5e 0xe1a714c5d10d75 0x5f405e890d1c26 0x1582715cdc31212) (w 0xc841ab81ab02be 0x1afc33c8dc915c2 0x38b659b858682bf 0x38be1cc86131332)) (q (w 0x2dac718c69111ed 0x38d671788fb1c67 0x37140af8721120a 0x24441b18695116e) (w 0x2f47098e191c56 0x370c484817d121a 0x38d4486415f91a2 0x2c40c181129b8b))) (q (q (w 0x1bc58c86a1025e 0x16ac47b889b168e 0x154c71988fb0b46 0x384c6e285a10d86) (w 0xd8c6e18909017a 0x23440be890d02be 0x1b0c6cb88fa9c33 0x3864482872116da)) (q (w 0x384c4fc87e50f72 0x24240be890d017a 0x57c28388d11b86 0x57c1c3891082bf) (w 0x2f40be890d1c26 0x2cca05ecdc31212 0x57e1cc86131c5a 0x5f634f85bf0d75)))) (q (q (q (w 0x2db61b6851d18e9 0x243263ac5b91c35 0xeb42bf4d979c62 0x122a709c1db1b87) (w 0x1a7435d4e1989d2 0x127402484a09c57 0x15ac58a814c9c5b 0x3c2e885c51902)) (q (w 0x11ac3508e2d098a 0x38d608089f68ad7 0x2f271bc05d025d 0x182a2b5c8ff0ad6) (w 0xf3c24f4e39882e 0x3872086c10d1c77 0x65c1c94e1d8ba2 0xd8c6b04e3d86c2))) (q (q (w 0x15ac70e88ea9c7f 0x1a842358e2c8ad7 0x39062d58e2e9c3b 0x1a84527c101149d) (w 0x390e34988eb08d6 0x184c1b186f90b0d 0x1c6c38789051222 0x24142d5889a8df3)) (q (w 0x1be61cc86f89c8b 0x1c6c37c83191c89 0x390c48686bb0d82 0x2f44688e350a0e) (w 0x18f271ac56b0d42 0x166c2ca82050876 0x391621780129c87 0x127c21784710025))))) (q (q (q (q (w 0x1a841f78a490946 0x1aea723c03f008e 0x128a724c6a10e42 0xf4c35086810202) (w 0x39362fd857c9c97 0x392c723ce470b35 0x15ac71a88fb07a6 0x15ae35080bd11fe)) (q (w 0x365a71ac0470945 0x63c7114e4b8b72 0x2c7464f4e2381de 0x18240ee4e4f921a) (w 0x1a6447b46098afe 0x22dc1f683a91ca3 0x23ac58e83cb00ba 0x394e34f85c50952))) (q (q (w 0x395634f85c51639 0x1c744868695116e 0x2f470f8e5311e6 0xba2729c56b11de) (w 0xb3c2be4e5786c6 0x19dc2b986ba9cb3 0x4a72dc9a11a86 0x159c262842f08ba)) (q (w 0xc9c69a4e5d8ac2 0x5342a38251065a 0x159c72e84c5085e 0x388a69ac00f0ac2) (w 0x388e42081330a0e 0x1c1a72ec51d02bd 0x1a7472fc7031a06 0x39845b689109cc3)))) (q (q (q (w 0x113423080130992 0x63c711855d08ae 0x23cc09988ff1a6a 0x4ce477884101de) (w 0x2b8c5b6cbb11221 0x56c009844d0aca 0x4cc25f814709e2 0x2104479800f11fe)) (q (w 0x1c5c5b6413391de 0x23cc47788410266 0x1b0433a87f28267 0x168c02f831511ee) (w 0x3904717889b0b42 0x241434a8363116e 0x1c743908911121a 0x2a7202fc8ff0e2e))) (q (q (w 0x39025b6c7bd0efe 0x175c4e24d3586c6 0xfbc53c83f09c47 0x23fc230805d034e) (w 0x34d46d84a79817a 0x1b0c53c89051cc7 0x23ec479805f0266 0x234405e856b1ca6)) (q (w 0x399669a889a94f3 0x29e42eb85dd120a 0x29e64688e5311f6 0x5ec2eb8d331cc1) (w 0x1a743628b750d76 0x1744718417b8a5e 0x5ec35d8e31921a 0x17c53c89110d3a)))))) (q (q (q (q (q (w 0x15ac05e88f30266 0x17e72988fb11a2 0x4ce1b181ef1559 0x5ee28783191136) (w 0x1b0c0bd8e2b1221 0xea42bd417b9c62 0x169c4f088f694f3 0x1dec47587bb1c02)) (q (w 0x34d454e89050952 0x244418c889b03de 0x1b0c35d86750d3a 0x399e56e88b693c3) (w 0x399a734c1ef062e 0x23ac734812d01c2 0x1d8c02e80f90952 0x226c0f78e010f7a))) (q (q (w 0x175c2ee88f7120a 0x5ec4f085a10ba2 0x23442b588ef017a 0x5ee02f8e5311f6) (w 0x125c3d0877f1205 0x5ec42080ef0a22 0x23442b588ef0732 0x143c71f417b80be)) (q (w 0x63c1458cb88f43 0x79c171812f047e 0x1ee424b858f01d6 0x184c3d087e50f3a) (w 0xb8e28783190732 0x210440e80e1193d 0x241438d890d1762 0x1b0434e891105c6)))) (q (q (q (w 0x23ac02e83190bba 0x143c09947a18952 0x1c3c7188e4e903b 0x20745d8c9110d3a) (w 0x17c0bd87a11136 0x15ac4778e5311f6 0xb6202fc0bd11a2 0x2e1c24586850dbe)) (q (w 0x24222b5c0e102f7 0xea459547a1895a 0x1a3447b88eb193f 0x14e40094e3f8d16) (w 0x394e2358c609c9f 0x132636484c90295 0x11ac733c0db148d 0x131472781469cd3))) (q (q (w 0x3c1e48e53093e 0x393e23581011cce 0x393c735c6891219 0x19f43734e4f91fe) (w 0x2f47278dd09cdb 0x1212727c05f1212 0x375a737c4c7097e 0x393e02f89091c9e)) (q (w 0x52c1a984c71385 0x1b9c371832104de 0xd42264c4eb0992 0xec12880130a5a) (w 0x350c094814b075e 0x22dc4e180e1098e 0x23fc345868f11ee 0x13ac02f8909001e))))) (q (q (q (q (w 0x3e472788f3034e 0xf2c1f6403b817a 0x36fc01d88409ce3 0x1324389891106c6) (w 0x23cc46880bd001e 0x17c4848cef1c9e 0x17c25589088077 0x158420b8e448993)) (q (w 0x4a2722c6e30ace 0x210407c8e7380ba 0x1c4c48883631b7e 0x12146a1867d1c8a) (w 0x132447580db1cde 0x234405e88ff0356 0x393c479803b09e6 0x131429481468077))) (q (q (w 0x1ba43028de4828f 0x4c2798321065a 0x14a42928147029a 0x51e00788ff098a) (w 0x27da196c3631331 0xec4778101028e 0x23cc02f8909017a 0x39ac484403b9c9e)) (q (w 0xfaa01dc05f0076 0x122a02fc457074e 0x51e07080bd8752 0x366a264c68d11d6) (w 0x11ac4e149f788d6 0xaf423980c09b7f 0x3792722c0f7019a 0x297c00944c98992)))) (q (q (q (w 0x11bc2424a5f935e 0x393e23589ec9bcb 0x33226f9c0131be5 0x23fc6f94cc98bf6) (w 0x39d613b866c9be7 0x4c2264cdf90991 0x37e603780e10626 0x38ea73bc06f17ed)) (q (w 0x39e62928e3b8202 0x297a47cc06711f1 0x17408083c900be 0x297e138860c80bf) (w 0x15fa73dc46f1bed 0x147c5354e7d8ad2 0x3a0608a849e9cff 0x3a0e075804f0251))) (q (q (w 0x3a1628f85251be5 0x1c22743c3630719 0xfa2744c42f0862 0x11346f94e8b8786) (w 0x2fba747c4df1d1b 0x1b8a54dc0ef1536 0x103c20984830cfa 0x3a4603383ea97df)) (q (w 0x22da6dec6ab1b79 0x13262648e938d1e 0x1a8474ac05d07a9 0x38c458e83f107d2) (w 0x385474bc31717ce 0x13a4277841511d6 0x51c45b4e1587ea 0x1a4c34a88f711d6))))))) (q (q (q (q (q (q (w 0x157438e890d0d22 0x69c2a34e999c2a 0xfd42b38a351d37 0x3a7618b838707f2) (w 0x168c47b83a71d2d 0x24346e28e3311f6 0xd8c390890507ea 0x244474c8e151d3a)) (q (w 0x3a7438e8317070e 0x24326e2ce151d32 0x3a5e38e8e338d2a 0x28d40918c2b1c41) (w 0x1a54713890d0a8e 0x22dc74b8567034e 0xfd474c8e151b8a 0xa6c67d4c2b87f2))) (q (q (w 0x23ec71789049b8b 0x38562d085c50bae 0x13244848c2b11a1 0x132470d89089857) (w 0x234473186c29c37 0x386c47d84c91212 0x386c34e89109c37 0x386e26489090d76)) (q (w 0x23445868a731081 0x7bc70087bd0efe 0x36c44688e1b0b42 0x13244848911070e) (w 0x132418c89089c03 0x389e4688e011cca 0x389c69a89c91135 0x132448488d11c02)))) (q (q (q (w 0x13244848e1b1c1e 0x244454d88409c03 0xe6429085231537 0x14ac54d4e1b8a0e) (w 0xe6470d8df30a5a 0x2a6e74288ef0a0e 0x22dc71084eb1c65 0x241454d855d1c46)) (q (w 0x13244848c2b1c02 0x9bc3064a9b91a2 0x19e42be82d71c03 0xc540e886c10cea) (w 0x16842d1889b11ee 0x389e4828e2f1c82 0x23ec34f8e4b1639 0x244445b83631c4e))) (q (q (w 0x1c5c38e87211d2e 0x24244688c2b1536 0x11c47164a9b8992 0x392e06783969857) (w 0x13742368dad090a 0x22dc70a8b1c9cc7 0x156c74b89111b5e 0x38c435d85550e2e)) (q (w 0x132448488d10da6 0x34d44824e159536 0x1a7c48888fb08c2 0x132448488d10d3a) (w 0x182a70ace151536 0x1b8c137865b0ba2 0x3a3c74686c70dce 0x243438e8a9b0d76))))) (q (q (q (q (w 0x196e26489091c2a 0x3a3c01d84cb1d19 0x243432d86730cee 0x37ca32dca9b1c2a) (w 0x10bc4778e159c36 0x2a6c468865b1d0a 0x3a1470d88ee8cb7 0x1c842ec86ba9c37)) (q (w 0x3942732c4c91212 0xc5445b86bb0ba6 0x196c44d84c91212 0x3a3e26489090d7e) (w 0x23ec74cc5c70d81 0x36bc45b8e27062a 0x15542ad8e971222 0x399474787170e3a))) (q (q (w 0x132448488d11c36 0x3a3432d889b1536 0x137c4864e1b9536 0x22dc6f986950996) (w 0x2a6c01d89fb089a 0x19dc339865b1136 0xee26489091c36 0x3a5c6d78e27116d)) (q (w 0x1c7439085550ab6 0x244454d88d10076 0x386c34f88fb0d3a 0x385201dc4c91212) (w 0x1a84477803b085e 0x132448488d11c36 0xee54d84571536 0x1afc34e8d351221)))) (q (q (q (w 0x23dc34c88b7062e 0x17142e8889b11f6 0x2c1c2aac8d10bba 0x244469a88fa8ab7) (w 0x1aec34e869f0cb7 0x156c44d88d10aaa 0x156e14d864a8aab 0x16ac44d806f05c5)) (q (w 0x143c34f88fb0df2 0x23cc32086ed0e4a 0xb8e46885550076 0x1f9c2a587cb0c91) (w 0x361c37b8cb90bda 0x39446c983a90c22 0x34d447d84a911d6 0xc6445b889b0536))) (q (q (w 0xd8c28786c1163a 0xb8c468803b11e6 0x171437c88fa85c7 0x143c39282e30b42) (w 0x190401d88f30dda 0x15545d888d10aaa 0x152e23989ec85c7 0xf1c3508e4719d1)) (q (w 0x37c7254a9b8b8a 0x79c56e8db09763 0x18446c9859d11ee 0x1dfc3ac87eb0dee) (w 0x3ac28382e919ce 0x321c1e385c516aa 0x1a8401d88f313da 0xd8c17188ef08d6)))))) (q (q (q (q (q (w 0x23442aa870f1222 0x36be07582e896ab 0x1ef4283877f1312 0xe642d18c690df2) (w 0x1c3c488836308d6 0xf0411a83ec8df3 0x138c36d8df30b06 0x1b0472983a90906)) (q (w 0x226c37c88f70ba6 0x24445aa88fb1a6a 0x234435085550e1e 0x38cc17188ef08d6) (w 0x2d562b48a9a8df3 0x196a37cc6f91c41 0x38c42e2889b0e1e 0x15544688b1d1baa))) (q (q (w 0x22dc17188ef0d42 0x175c58e42e38df2 0x155635082e3120a 0x22dc5f1871b1c65) (w 0xb8c48285d70aaa 0x196e03788f08aab 0x4b433b86791bee 0x3ac58e831701c2)) (q (w 0x23ac3f2879d092e 0x244428784a913f2 0xe6434a88b71a4a 0x24142eb803b11e6) (w 0x23442aa88ef05c6 0x278434f88fa8733 0xec47988d10d76 0x1c6c2aa88ef0bae)))) (q (q (q (w 0xe6448682e3120a 0xe6606d8a3e85c7 0x1556362834f16f9 0x312237cc44f0cdd) (w 0xea41f4479d8e22 0xf0422785cd11a3 0x34d61e183ee93c3 0x24226d8c19d071d)) (q (w 0x385647782e31c7e 0x127c02e842f07d5 0x12041fe8e1b8202 0x389e1e080df019e) (w 0x3852718c05d07f9 0x37cc25688ef1c4e 0x23cc43484e309ea 0x39ac17189090076))) (q (q (w 0x2a4a70ac2e31212 0x38546e84a9381be 0xb8c484803b11e6 0xec25688f29c2b) (w 0x2422713c2e31212 0x23dc1718e338d16 0x12bc4fb88ea9c8f 0xb8c484803b11e6)) (q (w 0x391c71388ef1c2a 0x2d0c71883ec8077 0x23fc4348ca71be6 0x49440a42e38076) (w 0x385608189ed00de 0x30445b80cf1c41 0x13141cb82c11c8a 0xb8c23884a1196a))))) (q (q (q (q (w 0xb8e01d81030d5e 0x6040e68bf30a85 0x21a417f812f102a 0x12841fc83f511fe) (w 0x23fe01d81030d5e 0x23fc710c3091d25 0x160c1cb82c108e6 0x115c20983c9078e)) (q (w 0x2cb448483f107da 0xb8e171803b0d5e 0xb042398e151c7d 0x2424171805d072e) (w 0xb8e01d86af165a 0x3a1447fc4710941 0xec35784571be6 0x3886710803a9c2b))) (q (q (w 0x388409680df1ba1 0xfb42168e1511e6 0x40c171806707e2 0xec3578b2d1212) (w 0x3746340857a85c7 0x37ee2bf8dfb0af5 0x11841f84e158d02 0xc4434789089c43)) (q (w 0xec713c309116e 0x38fe22683f09c63 0x375a723c4ad11e6 0x1a046a44dd785c6) (w 0xf407a8487072e 0x23ca08bc03b022e 0x303470a4d499bae 0x51c237811501be)))) (q (q (q (w 0xec4348d9b0916 0x39ec1fe4dd79c62 0x37cc033812100ba 0x155c26e84e907e2) (w 0xff22abc8691bae 0x19c02e812b019e 0x38c44348e47022e 0x23bc25588eb0aae)) (q (w 0x39ea08bcd4905c6 0x3fc71b4dd7819e 0x37c2748dee9c8f 0x391c73183971be6) (w 0x23ac2ab81171bae 0x23bc01d8d490956 0x242208bce3105c6 0xec71881171446))) (q (q (w 0xb8e07f8d4a822f 0xe5a2abc5d1022d 0x375c2438cb501be 0xec34688eb08d6) (w 0x2d626a4c5571212 0x3845c3812d00ba 0xec434868f116e 0x1a145cd8e929a97)) (q (w 0x3fc1cb80df1bee 0x175401d8dd71a96 0x155c48481170b76 0x24246a488ef19de) (w 0x45e01d8e270aae 0x1b8a2abc71f1451 0x33be36285fb0e22 0x365c6a4c70f0d7d)))))))) (q (q (q (q (q (q (q (w 0x57a6a5c03b0d46 0x352c488850f0b42 0x45c01d86a30d82 0xec35186c11c1e) (w 0x175c3604d4b8f42 0xec6f9c6a31bdf 0x352c48284ad1212 0x352c18887a09a97)) (q (w 0x2ec424347a18076 0x23bc01d846b196a 0x1a5c47547a18f42 0x1e8608b88f70f42) (w 0xc446a086911219 0x23cc08b88f70076 0xf1c5c847a18f42 0x1a1417f4d4b8206))) (q (q (w 0x389e27584829c1f 0x38ca725c0e105b5 0x45e08b88f70f42 0x1e86012802f0259) (w 0x1abc01f80411aa9 0x2ec4718812c9aab 0x11ac2518cb507b6 0x23bc47586af0206)) (q (w 0x132447984ad095e 0x150a264c1170076 0xf643b54bb187f2 0x150a718c3111686) (w 0xbfc1fa86ff0302 0x11c45348d130d7e 0x17441f1868508d6 0x32d41e48d0d1c8e)))) (q (q (q (w 0x1e8471883970ed6 0x1a8c08b88690206 0xec26489090622 0x4b40708e169a27) (w 0xeac1f288f711fa 0x12a447586c10752 0x45c4348d1311de 0x132448483110d46)) (q (w 0x128a475c8f30076 0x23ea479c6c107b2 0x81c44d83591c82 0x29a460682ff072e) (w 0x2414479868508e6 0x1afc1c387211222 0x1e8447586a310d2 0x132448483110206))) (q (q (w 0x36ca1cbc1170076 0x242418888eb1a82 0x365a3d0c03b0992 0x45c43488fd076a) (w 0xec18887a11a82 0x45e264890911d6 0xc444758d411b2d 0x21a601d84c91212)) (q (w 0xbec095803f1b81 0xd640d389c10312 0x397471785071082 0x21a45b588fb02be) (w 0x16844888905022e 0x1afc36083870e42 0x23ac1cb88ef0f42 0x132448486a30622))))) (q (q (q (q (w 0x1a8c59641178076 0xe5e3578b1282bf 0x132635185d11659 0x1e860e880cd05b5) (w 0x4b2420c06f025d 0x149c381465b8cb6 0x23ae2958ca090d3 0xdea477c26903b9)) (q (w 0x74455a437b8d52 0x18c1f548f3860e 0xfd42298d1680c7 0x5c3d248f78e32) (w 0x23ee48f8013001a 0x241606680dd0f49 0x127c25083d31a1d 0x172c5964ca18d56))) (q (q (w 0x9ec31e4b2d8d5e 0x74415d82d69a1f 0x7e4151823e9a27 0x365e34f86c09a2f) (w 0xfa41f884371d29 0xbc24083b69b67 0x385e35285949b83 0x1672717c6ad1579)) (q (w 0x772718c6230d4a 0x15ec1338e338062 0x1b8c33d8e418afa 0x394638d85fb1452) (w 0xb5412082750479 0x114404a4e5d9566 0x67c0cb87ee812b 0x9641a48cba9cc7)))) (q (q (q (w 0x11bc06a83809977 0x137c2388e7e9ccb 0x39fe193814a9cd7 0x3a1622684570025) (w 0x96269dc3731a75 0x1b8c1378e8d863e 0x3466b4e8f8dce 0xb2c1624cd792ce)) (q (w 0x8411c40b38166 0x11c469642cb805a 0x3e45224d2d8d4e 0x39fe73f81869d27) (w 0x127a74ac0dd15c1 0x13a44f84e978206 0x3c463681c893e3 0x1da43b387350ea6))) (q (q (w 0xa1c21f863a8393 0x2a743ba8c428ea7 0x224c14d85b11d3b 0x6d43908717110e) (w 0x3a8610b885a9d3f 0x40c41b8ac710c5 0x2aea751c1b501fa 0x3a9635188810362)) (q (w 0x3a94753c69510bd 0x1a4c4364ea58622 0x21c435084a108d6 0xd8c55685070a1e) (w 0x1bb40da8ea510c6 0x3a7614d8e9c9d4b 0xe4c027818f0251 0x264c3968783042e)))))) (q (q (q (q (q (w 0xa6c54e83630ef6 0xc64188885b10c6 0x217a754c1b3036a 0xcec1ac886315d6) (w 0x1dfc1ca8393153a 0x308a755c1b50f1a 0x11bc3b084850f5e 0x1fc43c882170896)) (q (w 0x1ac033805d10b6 0x63c0d981b500de 0x3aa4096804f0256 0x1a442d4c238a1e) (w 0x3ab614f829b0fe2 0x3ab42548c2310d9 0x308e0618ea9025a 0x20dc42d8367195d))) (q (q (w 0x63c0da81a500d2 0x1bbc2a64eaf809e 0x1ebc3e8847b0c96 0x85c65787610ec6) (w 0x204a23dc1b3036a 0x39a4050839502a2 0x1cb4436874b0f12 0x216c10b847b0ec2)) (q (w 0x3abc3f8844b00de 0x6d435086c10b42 0x13c095818f0366 0x30c754812d1d5a) (w 0x544611887082a3 0x3a94447871b110e 0x1d7475041518186 0xe5443c87870ba6)))) (q (q (q (w 0x6cc0da83430d22 0x1934206807488f7 0x1d8c3a587d10142 0x1d612180010ec2) (w 0xe543a6833d0191 0x1cb403a87890e86 0x1fc442d844b042e 0x11ec40981a900de)) (q (w 0x4ac0c786c10b42 0x6cc0018001036a 0x3ab4027888f0186 0xe18b8ea68003) (w 0x1c54443869d0002 0x544449870f111e 0x1d6001812c8003 0x1d2050c1d110f1))) (q (q (w 0x224c387888f0002 0x21f2000c0c302a2 0x1a444cc887916d6 0x20dc75583670fd6) (w 0x63c0d581a71026 0x3aa4096812b1d5a 0x1c5c443888f1126 0x443a87210e3a)) (q (w 0x1e0c1c640018186 0x2a741b1899300eb 0x1fac4cc40c9836a 0x2a741b181518efe) (w 0x2dac43e84c910c6 0x2c72121c11f036a 0xcf442d885f0b8e 0x21f434f80c91d3e))))) (q (q (q (q (w 0x1c5c44981b516b6 0x1fc2064c721110e 0x1e445ed819500c2 0x3ec07a8871106e) (w 0x21e406488630206 0x1c5c44388930486 0x2f6a064c03d0e42 0x2b0c4314243832e)) (q (w 0x90c206c83701f6 0x6d475188710a1e 0x216c39682168487 0x1e4417580650ef6) (w 0x6d407d80f310c6 0xf402780eb0366 0x2b2c1b08a2a88f7 0x3d403387908ddf))) (q (q (w 0xf40da86ef10c6 0x1d0e23d8837032e 0xd840328caf10b5 0x40c07b88630f22) (w 0x1b042d0874310e2 0x90c449869d032e 0x13c0da80c910ea 0x11ec41b803d023e)) (q (w 0x21c408188628193 0x65c3a18cfb0487 0x1c7444988750a2a 0x20dc064888f0e1e) (w 0x2b4442f40c988f6 0x1e441c78023067a 0x218c3f580f50f1a 0x65c1b38ac7161e)))) (q (q (q (w 0x3a8c438803d036a 0x3a8c438850f081a 0x1c5444788751126 0x3ab4443871b0e42) (w 0x21f2064c1b50192 0xa7c552440d8b8a 0x6940d087f11026 0x217c18b8131031e)) (q (w 0x1c3c443888f0d2a 0x1e0c59088930e2a 0xbac3bf87eb1326 0xc098447b836a) (w 0x21d438e81a7111e 0x3f4431887108f6 0xe06480eb01f6 0x11ee28a81971b89))) (q (q (w 0x1c6c4498875110e 0x1a54447870f0e3a 0xc64188885b10c6 0x6a414f87f08e87) (w 0xcec38d8813110e 0x1a541c9838f111e 0xd8417689930f06 0x310a3a5c18f036a)) (q (w 0x216c14d83931542 0x221c2d083671baa 0x1c3c38d86c11126 0x1d8634a888e8e9b) (w 0x1d2c43186a30e9a 0x1d0c0648131031e 0x1d0e0758003106e 0x1a8c6e48ae510c5))))))) (q (q (q (q (q (q (w 0x216a3a5c1b50cf2 0x261e14d8331130e 0x21d40cb874b0e99 0x20dc387871d1126) (w 0x1d0c42f83170006 0xe3c4c383928e97 0x1c544c988870f06 0x1e44449836105da)) (q (w 0x40407b8ea310c6 0x20dc07581b50206 0x1d0c42f83170006 0x6a41a188128e9b) (w 0xa7c3c187f1071e 0xd8456586ef1326 0x21e2377c18f036a 0x1e440ed89878d22))) (q (q (w 0x218c07f80f515a2 0x325c6e446ef8dde 0x218c3f582b90f1a 0x224c1b38ac7161e) (w 0x21c437788870e2a 0xc41b81b50e9a 0x1d2c447874310be 0x2f6c12146ef831e)) (q (w 0x1fc41a1829f152a 0x6b444388931026 0x21d439087170356 0x3ac0da818f0dde) (w 0x1d2c4478003106e 0x1d0c42f83170262 0xe06180010192 0x1e42064c29b1885)))) (q (q (q (w 0x2acc56f82d9015e 0x2bac5e582fd03ea 0x1a8c15c88810362 0xb2c60342438616) (w 0xf42ee823e8597 0x1d0e07a87908ddf 0xb2e18582cb0dde 0x10361988bb30819)) (q (w 0x145420685d11945 0x354c43a8887032e 0xc2c35186c11a6e 0x3745cd440d90b6) (w 0xae407f80f50f22 0x224c165840c8e97 0x9f413b8379106e 0x1a8c1238ba106ee))) (q (q (w 0x1b02165c3590616 0xe1461986ef0466 0x42c17a82d70d46 0xae416c80af0f22) (w 0xb2c5598adf0616 0x8ce37681b11102 0xb5c1b981cb1a35 0x6c444082cb1566)) (q (w 0x2f22377c30b0572 0x9643c88cf30652 0x6c40e581fb03fa 0x1d3635182b91102) (w 0x2b7c16c80cd0f21 0x6c444082cb1566 0x162254ac30b0572 0x2024309844b1442))))) (q (q (q (q (w 0x354c6af88870fe2 0x169c0da8d4110ea 0x21e442d820710fa 0x1d345a48a95070a) (w 0x1a8c44982330602 0x2acc16c8adf05ae 0xae40d888810596 0x21f2119c6ef0616)) (q (w 0x132411942cb8c26 0x8cc3a58aea8467 0x3a5420646ef8616 0x3d441b879106ce) (w 0xae41858bcb01f6 0x1bbc68d889315d6 0x8cc12188810362 0x90e35186be8467))) (q (q (w 0x13244c3440d8616 0x261a119c233111e 0x175c44346ef8b72 0x2886257886c8e9b) (w 0x205254ac1030945 0x392c2358225026a 0x1abc15c81030602 0x3a460241358612)) (q (w 0x2a962938e96844b 0x2b7e11986891115 0x222c256813510e1 0x8cc4458a210466) (w 0x28863458878826b 0x392c5708d6b1a85 0xae4346886d01c2 0x4d443a8adf111e)))) (q (q (q (w 0xc2410982331116 0x2b7e2ea8a20826b 0x8cc445813510b6 0x1d0e07f8742826b) (w 0x384572c4ab10d9 0x21c4119888b1693 0xae432d4bc98d5e 0xc1c5e488f3180f)) (q (w 0x1d0c06e8c0491e7 0x23ce18382b911e6 0x1d0c438822515c9 0x222c18382b90206) (w 0xc1c55a4bc98466 0x72c5df8aba9847 0x2f2444081b11846 0x1e42611c30711e6))) (q (q (w 0x308c64bc0cd01ba 0x23cc5e4830103f6 0x2882479c3070572 0x1d2e119888b0e96) (w 0x37dc4364bc985f6 0x8cc44584ab180e 0x301e35788710cee 0x64c1c742f985f2)) (q (w 0x2f2417b8c069847 0x6ac5f842f785f2 0x21d44368d391172 0x40c43884ad0956) (w 0xae40d880ff0e86 0x94412382331116 0x2d4a17bc2f71742 0x1d2c5d042f98406)))))) (q (q (q (q (q (w 0x222c5a482f68e87 0x1d0c35788710466 0x6b405542f78612 0xa643f8474388ce) (w 0x223c2fd88788e97 0x8325a4c6890d16 0x1741808791143a 0xae4184810300ce)) (q (w 0xbde35782f711e6 0x38406e8b4b19c9 0xc24081812d192e 0xbdc35781350572) (w 0x21b42578874943b 0x4b464b80e100be 0x222c44083090206 0xbde17b8a1d0466))) (q (q (w 0x1e440338e3f0019 0x2e1c33b846f05c6 0x367428284dd09d2 0xc240708e4b15c2) (w 0x12b4255887510da 0xae444082f710e2 0x23cc09a82331116 0x8ce0068790826b)) (q (w 0x85c17bc7751539 0x1fc45c882991126 0x16c02a804110b6 0x4040d981b5009e) (w 0x6d45158a9c8eeb 0x30cc5be863a91e7 0x328421b8251068e 0x1b145c88bfd1556)))) (q (q (q (w 0x224c35387130a4e 0x6c442d829911e6 0x4d4431883706c2 0x4c30089f291e7) (w 0x10dc12883470c76 0x2ff45558ca11856 0x1a9c38985271722 0x1c09a88810362)) (q (w 0x221c1e48bf6943b 0x264c3c18393053e 0x28d2515c1b5153a 0x2f264458b538e3a) (w 0x23cc50e8a2b1125 0x6b441b87f106c2 0x1c09789c1031e 0x4d443187750202))) (q (q (w 0x6b43a5839291e7 0x1a34436474b831e 0x1d2c09480e11457 0xd8c54e89930f06) (w 0x218c3ba8101036a 0x3124681474b826a 0x2aac6188ca1086e 0x1c4c2938b91143a)) (q (w 0x216c3a588930d4e 0x23cc18b83131116 0x22040d880070202 0x10dc23982328e97) (w 0x8ce4408b91175e 0x1e442b284310019 0x137c11980f7023a 0x30c41428e8f09de))))) (q (q (q (w 0x1c4c29386c51556 0x8ce44081b10d4e 0x2682064c5b50191 0x1a345a4886d09d6) (w 0x1cb406488870e3e 0x8cc4498a9d0ef6 0xc5c189888b10b6 0x325c09a8863036a)) (q (w 0x13ac6df42338e96 0x16223baca2b0e97 0x1dd45e448f38f76 0x184c3a642338466) (w 0x1dd62d081b50b12 0x1a7c449887d16da 0x1c7469b83870d86 0x287609a8863036a))) (q (q (w 0x2b92515c68505b5 0x8cc43881b116a2 0x20da572ca1d1116 0x2d2607580ef1382) (w 0x28744458adf15c9 0x69c64b812a95bf 0x3bc5a4883700b6 0x2d2609a886301d6)) (q (w 0x17b4725856f0141 0x350c4d086850746 0x21b407084eb16ce 0xbac3bb87b50956) (w 0x4d443181b3036a 0x2b945a48a1d1116 0x50c23310e2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1157562003498491925),(1,141303954563093),(2,14499438098204019703812),(4,963870386419851397),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,8117414157133615906949),(19,66800826099900788803485832),(28,1468220762757849127),(29,1491011),(47,1053968221987332231),(49,936857587298738309),(58,226503556562992),(67,3189150858733221330172583010611119795462086660),(68,9372081014208897974367),(72,38884340957047103400135936313234882695),(74,8781650092015765151889),(80,77380587521248647589986339),(89,837771247731761301),(94,125908847075476),(100,1333132017738784803),(104,968373436358566035),(134,999917328669073543),(139,67),(153,572013783833567273),(154,12282404899),(160,9224371956933029240979),(163,125908847075509),(168,1400689310684733502),(169,25942836127355921462632720756362311845709443399697),(171,837758051981418645),(175,16712007863),(179,314474553079809160784839688240),(189,77682818922115706626941076),(190,140754200436967),(194,37389060829265809130654960225495433358),(228,28317776298909169624835092882408776170547508822020),(238,810742502202318980),(239,76170591758968490734878868),(240,1026915284316102788),(241,1026919682362613892),(242,1026919682631049348),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981128999046),(264,1035927981531652230),(269,1333122667058061320),(274,7859141737249454235781),(281,1139534415212748835),(289,140754199969975),(290,14352044302795457003554),(302,128452353101016640017170444),(306,9445872477612233072813),(354,837769598330101906),(357,1035897740867788835),(369,9076626847213796098183),(370,1445689568937689110),(379,163286000001062),(380,74357719601440902503391407),(381,855785096552431766),(385,9076653869361651949718),(398,1878035133500973082),(405,1108003719927685270),(406,1720444884228038711),(420,9335106447525364908189),(421,8633927506343123763357),(424,628940642055360348704992313486),(426,1135011022027194523),(437,1416267480067650669641118391654492923136122914),(441,9408893424920318804130),(445,9408965508355497320607),(448,7748447747163028619411),(449,139650796011678),(451,140204444491960),(456,11806488197315359408159),(459,999917329071923350),(460,120960709206173),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(475,1026937276964839556),(479,1468220762757849094),(490,1035945575865442438),(505,14942340130748496445506),(507,923326993851793540),(510,932334193106534532),(513,986377388634980484),(515,119860593524899),(518,140754199961781),(524,887303695062114436),(531,34156213174255431560069158),(533,13208332683068297371689),(548,106389051217826614702506001),(571,981902380739747986),(573,4685981954810124247071),(591,122060220711062),(594,140202162249863),(595,609136625549340423124380074134),(603,1878052727834763290),(612,16711983287),(640,1135030266232471708),(642,959375034069352613),(645,119688342092277903713206338),(649,1144034165945630846),(677,127008022642835),(682,77380661434357071297814685),(683,9335137994716412084412),(685,13577312605488242360361),(693,9482765981703577469109),(713,75264709141079201391853665),(764,13429788191944442740780),(772,4807505549463016331527576549130372),(773,1080994217999302828),(774,1135039063399170220),(775,1135037413527748780),(783,2576140873485644109582156943425570),(784,13503584176538181550126),(795,1144046262788341966),(796,1144046262788341934),(797,1080995317645164718),(798,1144046262788145326),(799,1144045712428351662),(813,8412544059460740628628),(870,77078319289950433189265556),(872,1144052860663316666),(887,1121524415823061027),(892,9445818464106941374640),(893,42706621988170840432728614230585032836),(900,1153061708313116862),(901,7896021713497137275014),(917,14351864145614343290884),(918,3481897),(919,3383583),(920,14647012050793696116740),(921,9076816018191838306482),(922,14942159955973048942596),(923,15089914065743839068194),(924,188574767759422),(925,1044961022799683748),(926,11843318661460032880688),(927,227053312335910),(929,8892344050210917433480),(930,9998612718994336612418),(931,3318031),(932,3481873),(933,1139534415213011125),(934,136904834940963),(935,3547421),(936,3514655),(937,131957436235919),(938,3547423),(939,3252551),(942,3449129),(943,1148555905367113890),(944,16911867939),(945,3547433),(946,3252569),(947,14610298719827390726178),(948,14905446625006743552034),(949,136904768676024),(950,3318087),(952,2531625),(954,13208990281184882516003),(956,3137847),(959,3547447),(960,3318105),(966,3547457),(967,129202415255684),(968,80273342496803),(969,80273342496875),(970,1153061709319733436),(971,8228216247351033626654),(972,756685010740740136),(973,3383639),(974,42374274424413263064541129182150934687),(975,3514711),(976,8449437547608159887507),(977,1026900988382969956),(978,954843394345042004),(979,1134987379439861884),(980,1143994578694602878),(983,3514721),(984,1080944183911415920),(986,3416421),(987,2941225),(988,3449191),(989,3481959),(996,828754151395737735),(997,3481969),(998,963850593599782998),(1001,819735405523927094),(1002,118209849516195),(1003,1035908187637710950),(1004,1008886589873487968),(1005,3121473),(1006,810728206269186100),(1007,14130714927699528908848),(1008,657604719426961424),(1017,5213203265182545509298726564601992),(1021,100067639189659),(1028,131951059410985),(1034,69521167673649961752740008),(1038,4685936918815998140457),(1039,633902378470253125874822168724),(1056,101166412464278),(1057,711649014467035166),(1075,132506655137927),(1076,77380661420849021799112919),(1077,1400653572999610400),(1102,26296165957183463277977629),(1116,9335065928322052685958),(1128,1044961021927227590),(1129,138548934582325),(1141,77380661434359820882550991),(1142,1085493419378909320),(1143,810740302977540228),(1144,68915560935102388437680265),(1145,1914090321752154150),(1146,1117012568181407864),(1147,631425591254564275236019904719),(1148,132506520920197),(1149,981901280825409620),(1150,887309742778802308),(1151,1108007568822427798),(1152,1116993323036344440),(1153,170430141227039),(1154,954862636805177428),(1155,8560329705973257527462),(1157,1116972980930379896),(1159,210560637919254),(1161,4685864841978359046166),(1216,1441184869798633501),(1217,123159665344633),(1218,626473226892776360600414953525),(1219,15301845027),(1220,1121518367436062870),(1221,69824827285535),(1222,6383316631413488566420),(1223,9076816018191502762162),(1224,1148536116574019782),(1225,3383607),(1226,1720444883153903647),(1227,3416445),(1228,1720444884228038718),(1229,1153061708313116883),(1230,8302039248048467902494),(1231,138003474981012),(1232,9445872506202152935572),(1233,1396163717401862175),(1234,1153061709319864540),(1235,1148539965200285846),(1236,140202162667679),(1237,3383679),(1238,954846142989500446),(1239,123709488226454),(1240,117112082432133),(1241,117112082702469),(1242,138003004956805),(1243,1035932930072174726),(1244,1148557009912430812),(1245,71334740735372763992096820),(1246,8744711522236567945300),(1247,1153060609405583580),(1248,1013411081899655304),(1249,120960574963893),(1250,140754200363189),(1251,77379812735493847303258196),(1252,140754199969961),(1253,17181909161),(1254,6641386378866373066792),(1255,101165808459909),(1256,1144051210187161712),(1257,1153058406153568368),(1258,1148557009912398008),(1259,101712879058984),(1260,1148557009912512744),(1261,7932847631706153353351),(1262,9408807852679108116639),(1263,9335137996365948010692),(1264,1085493418707820751),(1265,1062975421309026473),(1266,9076843046387410722982),(1267,34155880916661280966967316),(1268,18740564052032768300023828),(1269,14130642861308592652320),(1270,127008023134358),(1271,1108009217821393055),(1272,123709354033357),(1273,1153061709319864508),(1274,6863004042621361627236),(1275,125908847091925),(1276,210015244501047),(1277,140754199945385),(1278,3137857),(1279,1148557008301686972),(1280,2629943),(1281,7010478906672380297358),(1282,140754200436920),(1283,621503028255454755554388623508),(1284,81919253839900),(1285,1112492474403037332),(1286,120960574922900),(1287,8191070527389791600782),(1288,1139531116677685405),(1289,1153054010859290784),(1290,140752589545631),(1291,136905774579798),(1292,959359089606295592),(1293,756686656652083240),(1294,9335174021311656009763),(1295,3023207),(1296,15301812259),(1297,136904768422071),(1298,16711606441),(1299,1116974629257904180),(1300,9445872508951536042172),(1301,950360688592978068),(1302,1134989028035821620),(1303,1143996227424780340),(1304,1080945831702069300),(1305,2150158270771006118241827568320546),(1306,140754200223928),(1307,846777897163399315),(1308,959370087072440467),(1309,136905707946153),(1310,968383332164452484),(1311,120960709206164),(1312,9408695262688423854230),(1313,9445872513898734067869),(1314,716158662482231432),(1315,1139527817807241364),(1316,127557107761288),(1317,3416373),(1318,9445872508950931939516),(1319,135254360342663),(1320,117111746961555),(1321,9334881264245931221140),(1322,210560637861920),(1323,1108003719122149526),(1324,9335178524913900683425),(1325,88521222914078),(1326,1044936279962443912),(1327,1135039063399170189),(1328,9445872500154973200543),(1329,1013428126947205270),(1330,3383655),(1331,77380587593335931865440464),(1332,950360688727212182),(1333,9335052421375286984858),(1334,9445872500154973159629),(1335,9408668240540568174742),(1336,140754603155640),(1337,1153061707440586911),(1338,1008908029410410536),(1339,77380144857964063808397509),(1340,1062977070778040533),(1341,4685981958109128949792),(1342,83021986971678),(1343,7932928714643804045462),(1344,968375085894385718),(1345,1143997327339405366),(1346,170978219360288),(1347,9076816019291618558130),(1348,117111746961556),(1349,87970997764241),(1350,117661971955765),(1351,636377653827592101486417821844),(1352,106389051217826614903808017),(1353,125908377288837),(1354,1108003719927611575),(1355,1121512867863625780),(1356,136901613240372),(1357,75264266387692935362035880),(1358,170432825581606),(1359,571990141716185120),(1360,2629929),(1361,623994626029900987564490457236),(1362,1148541614467629239),(1363,1441181021038182429),(1364,1441221706256875551),(1365,9445881522749001547998),(1366,572008833883758630),(1367,101165808402565),(1368,623994323983129723818510745796),(1369,9335106447525834768546),(1370,828762948898160788),(1371,9335097462319832735940),(1372,9335160511064610136211),(1373,5152341176555802368311032515051668),(1374,9224480046622017282231),(1375,89464348029142593159110694),(1376,89464680070535919931039782),(1377,69825297047590),(1378,9335160511064878760114),(1379,572010482681298975),(1380,5192920853161189796119410466488524),(1381,1396163716931960863),(1382,846777897297813668),(1383,70730683680981960566825122),(1384,1121496924677243028),(1385,767599902602416256267235811366),(1386,13614134027244725207072),(1387,9482747975546707083364),(1388,1157565308677881968),(1389,1157562001888608368),(1390,10920981453922841731110),(1391,77380587557299984799277091),(1392,828761849185280148),(1393,9408893443614701092999),(1395,66497856775238581375606917),(1396,1121499673590669476),(1397,1121500773102297238),(1398,9335097462319832473764),(1399,9445881522749001547966),(1400,6715317457704702353462),(1401,8560320698775009263749),(1402,66497856775239681491239059),(1403,9371909852130196578344),(1404,9224480046622218576019),(1405,63475173286816934754680979),(1406,64383048328718116948459667),(1407,9408947493956987871391),(1408,1121524414547886164),(1409,76473745654672370307825840),(1410,1135044007711178792),(1411,140754200363177),(1412,828749753147900052),(1413,101165137297441),(1414,170427993604127),(1415,210015244443679),(1416,136905708339369),(1417,1108007568553975958),(1418,1108009767241474203),(1419,101166412464276),(1420,136900540366996),(1421,1441184868859117585),(1422,136905708339381),(1423,76169374120719644240347284),(1424,1720444883154165815),(1425,2287643989510319243286),(1426,616568497283720817802066059390),(1427,1153058409375260853),(1428,139654889193525),(1429,118211795779732),(1430,1121528813736091831),(1431,1121496924476006559),(1432,71335072848857773487980692),(1433,1720444884228038750),(1434,17613853160286055090968586459025743899),(1435,3137895),(1436,139650795937950),(1437,1121523316177813670),(1438,9076811512392852299974),(1439,1108009218089869510),(1440,1108003719121911955),(1441,118210789040275),(1442,1121522215256899720),(1443,136905708314808),(1445,9076694401758298259591),(1446,1144046262788087982),(1447,66497856833789775383339156),(1449,1139547610023649464),(1450,75264266387694584629477544),(1451,9445872513899875238061),(1452,569516195697485668369336287366),(1453,38388006967746293204910118),(1454,828761849185173637),(1455,1153060607928934560),(1456,38387453524891684802379814),(1457,136904970150000),(1458,9445818456959444705440),(1459,1139534415078768788),(1460,9445818456958974943392),(1461,136904701681848),(1463,846777897163456669),(1464,8523251547150365376687),(1465,1612398074985766950),(1466,1148557009912316094),(1467,138552693194873),(1468,16913170553),(1469,105014636109975),(1470,9445872513900143747260),(1471,9445858995404277252220),(1472,8855473099851636269140),(1473,9076843046387410083975),(1474,7010483411371250794591),(1475,117112082825397),(1476,1022420481855627428),(1477,1022418282630906004),(1478,118211795779765),(1479,1013430327111630998),(1480,1148541614467629206),(1481,8523224525002509566087),(1482,1144019321397559454),(1483,348491517940605776222563223910101816721542),(1484,1135011021691650204),(1485,8449437547608159715461),(1486,9076874545743393079471),(1487,5192928284428055190603983178080418),(1488,9076626847213997645974),(1489,1445725306757038142),(1490,314470925933343354736590848032),(1491,5132071146352543551689834926194838),(1492,8523251547150365401238),(1493,42208039795297803119982643516800221334),(1494,1044962121102721159),(1495,1148541614467727510),(1496,9371954918370355814558),(1497,314470925933343354736590790688),(1498,314470925933311828438882189343),(1499,828762947891413055),(1500,111225861386506744800010288),(1501,9482639885311252005000),(1502,1724912746170286112),(1503,631420148985217473379543826582),(1504,66497856797758229383905413),(1505,35394955149406796885025996782125088900),(1506,9298239956233342033961),(1507,77380587633869427754893516),(1509,9187334333803909259399),(1510,1085495068914893005),(1511,9076870068535266418886),(1512,959382179284066437),(1513,673463562728653939856134774792),(1514,4685864840878377664543),(1515,1135007172124975158),(1516,140200014946463),(1517,572004984653348895),(1518,5192928282312435154891671529078943),(1519,1720444882482872351),(1520,125355601207437),(1521,140754200363223),(1522,136905372737720),(1523,16711999672),(1524,633901773527709959895014596805),(1525,77380587588826834210037908),(1526,4706083584322330999130647692378244),(1527,9445872497405590118605),(1529,631420148985217471730276384918),(1530,959359089606967336),(1531,1085491218543353992),(1532,125358553636948),(1533,15302557817),(1534,633902378470275642221879804062),(1535,8855473082259450224692),(1536,139650191056927),(1537,8560113498003617153156),(1538,6789217068525546537093),(1540,8855464075059792781364),(1541,98966516506685),(1542,522466313918402277334697787524),(1543,16913301625),(1544,9445818456959444811983),(1545,9445881516150522347727),(1546,7859263343234412232836),(1547,66498779207020607806947460),(1548,125356406153316),(1549,15302295673),(1550,633902378470248623925267964114),(1551,824257697989820468),(1552,9445872506201682968733),(1553,1441185969645805597),(1554,11843278096073809510436),(1555,7047444454062500708488),(1556,846777897163571333),(1558,1080994217999302821),(1559,633901773785977887723682726069),(1560,9445881522749001416894),(1562,13208364209916567019561),(1563,108203546837467972772487209),(1564,1720444883154198590),(1565,111225344864159682825683021),(1566,1130538760830238870),(1567,1441214007192395808),(1568,1657386792460812336),(1569,1333122667527872547),(1570,1117018059497611305),(1571,9445881522746920779935),(1573,1080994217999442092),(1574,77078171589914098054824056),(1575,1153060607593251003),(1576,13208337187766832390185),(1577,14093884489946423025695),(1578,279256165937053718),(1579,936862535100989575),(1580,990909030104211613),(1581,1139527817807437981),(1582,9445872513899875115196),(1583,140202162667727),(1584,139102516822221),(1585,990909030104211589),(1586,9150589481488032718968),(1587,614092616356500735821922615416),(1588,13208440776058102145094),(1589,886440029462144621684601004136),(1590,1396146123806261255),(1591,227057674412070),(1592,435807185773826451725500874887),(1593,122060220391559),(1594,140754200355045),(1595,227057674731582),(1596,194072325898302),(1597,125358553669716),(1598,138553767657556),(1599,16913301539),(1600,1108003719927292039),(1601,968387732626989206),(1602,9408965508355497582782),(1603,127008492937429),(1604,9408979023553701462238),(1605,1139542110049312935),(1606,9298163434072474353694),(1607,389327891109150983242244042177918649106438),(1608,77380587498732848476881044),(1609,9076870068535266394327),(1610,1148550411634622679),(1611,99515802632227),(1612,108312969494662),(1613,8634103167071704154212),(1614,5172638446277990208752498553635006),(1615,125908511531156),(1616,8523395679379461947524),(1617,75264044833085625088704680),(1618,1148557009375428796),(1619,70730204196258027511496836),(1620,74357830281905344559374511),(1621,1148557009375109293),(1622,981902380337037398),(1623,31434358922440823179313160),(1624,1117025212765765648),(1625,64383048355751810078883987),(1626,118211594346631),(1627,238048428654624),(1628,4685968442362444513312),(1629,626468995135826796303411855517),(1630,314470019275912681901095575593),(1631,31133566412661804285370376),(1632,122060220317767),(1633,1044962121573073032),(1634,1117025213370474616),(1635,1860096054491144230),(1636,9445872508951535780027),(1637,1148554810352132280),(1638,633902378211985201893505482950),(1639,2941239),(1640,122408425186410819356295234),(1641,1148557009912430780),(1642,103366442524835),(1643,1080983771162443888),(1644,176475777458198),(1645,64382642513860942950875268),(1646,118211795656837),(1647,127008492937366),(1648,1108003719927685279),(1649,1044949476047986823),(1650,8560316187477793636484),(1651,227057674731575),(1652,609136625549358428175966994566),(1653,1085495066833854599),(1654,72544109475056877080543368),(1655,1148557009375502556),(1656,1044957722989609096),(1657,15436906723),(1658,127557309087877),(1659,8560316187478465282246),(1660,4685896367175750778912),(1661,572008833413939232),(1662,31132127499066211769253910),(1663,959382182505652371),(1664,257522660298858163390787092488),(1665,1080995317645164735),(1666,77380661434362020442513596),(1667,2029358041783033126934),(1668,1616826354777767958),(1669,1144052860663341242),(1670,122060220588167),(1671,1144046262788145329),(1672,68916594074382001775902852),(1673,8449455565305607004329),(1674,12987449133546267705376),(1675,72846340961464289745772680),(1676,9445881522748665798861),(1677,5172640921855320734684142732902562),(1678,579420320474669516182225436829),(1679,4685968442361504858143),(1680,4685968444010772299807),(1681,197366498328608),(1682,140204444623080),(1683,66801010733996155004666020),(1684,1144046262788169902),(1685,170431214968879),(1686,140202431144134),(1687,9408961004756541432034),(1688,1153045214564835488),(1689,1153045213557817503),(1690,1044962121103302792),(1691,1139547611433017528),(1692,101167217770629),(1693,633902378470239620021729198242),(1694,756692158707171368),(1695,9335178533710866424028),(1696,1139547610023395511),(1697,1139534415078654100),(1698,9445872513900143747292),(1699,5192923331761425261500518847054021),(1700,1148557009912512696),(1701,1148544913673740471),(1702,1108007568553951415),(1703,828750302299693189),(1704,1121531563320598712),(1705,1139547611433148600),(1706,968375087236456583),(1707,111225344855152483302244369),(1708,950348591616041092),(1709,9076847541189870796937),(1710,828750303037816967),(1711,101165741252743),(1712,14093884491596093440062),(1713,14093884491596093464607),(1714,101165002055689),(1715,846777897163341957),(1716,7637744759774295195784),(1717,1049447026616762533),(1718,968375084887638151),(1719,101165808386183),(1720,9076870068535266394183),(1721,70126147029240945290018964),(1722,564556275180358766082617671812),(1723,68915560935102388437680260),(1724,8892375604550803300525),(1725,756691059061342248),(1726,1062977070912282788),(1727,77380587629366377950445752),(1728,9408961009155191906488),(1729,6789122481387224572037),(1730,1062977070912282820),(1731,1121526065091354820),(1732,6752265023136403062824),(1733,1108003720128938134),(1734,8117526753722108256404),(1735,7859128219301800099880),(1736,1035923583082487959),(1737,1121527164602982497),(1738,120960709206212),(1739,136904768807096),(1740,576939604692820297115325735060),(1741,125908847075538),(1742,544757999374678868484915789972),(1743,9445872506202488479932),(1744,197370860912702),(1745,9076766475296261464199),(1746,1153054010859307168),(1747,170428463505443),(1748,9224480049372071608498),(1749,9445881516150320775343),(1750,120960574963845),(1751,170434436251703),(1752,1441205211233746973),(1753,8818588628804915822788),(1754,1441185968370745361),(1755,87421241950353),(1756,1153045214564941983),(1757,7268863942938726662278),(1758,1071984270166909094),(1759,120960709206197),(1760,1026942224767164565),(1761,1044961022799282309),(1762,4685981953160856805408),(1763,9445746397716004937877),(1764,1121499673456427156),(1765,1153054010859307228),(1766,139102516387973),(1767,120960574529669),(1768,1062977070777917636),(1769,1013431976714305681),(1770,16712122537),(1771,15369674899),(1772,9076870068535266394319),(1773,1148545463832297679),(1774,1031427680908943508),(1775,9445881521099398504670),(1776,140202162692255),(1777,117112082899092),(1778,120960574455955),(1779,1040449725517054102),(1780,9445881516150522241214),(1781,1013431976714690720),(1782,1071984270166999255),(1783,136905708413112),(1784,9150404814658904178836),(1785,136905372401847),(1786,1031438677165801605),(1787,125908377288852),(1788,117110136447136),(1789,70126147164355531113824388),(1790,101166412382356),(1791,1121523315238346888),(1792,1135039063399170237),(1793,17114800369),(1794,71637304411861567680061588),(1795,1044962121572974728),(1796,9445881516149314142367),(1797,9335178530960543547549),(1798,4611933745546501816351),(1799,9076748448252428738710),(1800,87970997764229),(1801,1044961022799421573),(1802,70126147096801536703266948),(1803,9408911461862038323398),(1804,1013427027905642644),(1805,968387732627292295),(1806,1121518367436087431),(1807,17181909223),(1808,1085495068646211720),(1809,140754200436917),(1810,140204444549345),(1811,1139534415078768836),(1812,140754200477925),(1813,140754603155688),(1814,1108007568553951367),(1815,9224412492627606724791),(1816,9408924972660920205478),(1817,887308094182588581),(1818,9076766473646993891463),(1819,101165808402567),(1820,1080994217999245484),(1821,122060220784775),(1822,1441205210763886623),(1824,71335183677961894706446504),(1825,5152341178370962201361577613508743),(1826,118209647952019),(1827,101167351988359),(1828,1121528813937500375),(1829,959367887847833764),(1830,9335137996365948010660),(1831,127008023158934),(1832,626472924403049034315482955944),(1833,139102651064525),(1834,16711999669),(1835,170432825581590),(1836,71335183677961894706487477),(1837,5192923331458787924176897119510676),(1838,42041582025006525734072404297139789960),(1839,633902378359595187678180262094),(1840,633902378359608698477062373582),(1841,86871083065377),(1842,959366236768223379),(1843,139102516822173),(1844,139102651064477),(1845,1139534415481462938),(1846,1153060607593439420),(1847,120410818699412),(1848,1044962120297414791),(1849,87970997764231),(1850,77380144857966262831538351),(1851,132506252263593),(1852,123709488226439),(1853,125908376780947),(1854,1044962122512498852),(1855,4503234731599910820776388678795406),(1856,999917328065110165),(1857,87970862522377),(1858,1053966022494265479),(1859,1441221703773904944),(1860,1153061706366836926),(1861,1044962121103302852),(1862,8633936517940425097378),(1863,633901773896631326170330546338),(1864,114362498449541),(1865,716158662347915399),(1866,828761849185280133),(1868,1121531562649125033),(1869,76775091584784699926102177),(1870,38387564205329735223656483),(1875,12080619555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752717,get4 s2752717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde5598c971b75 0x1bc68b886707e2 0x16bc43e888708c2 0x222c44081b10b4a) (w 0x16be0508adf143a 0x2e2c5c4806f1cb9 0x22040d885fb0afa 0x7fc3bb4ae583a2)) (q (w 0x15a411e857f03f2 0x221c2d4887d00de 0x16bc43c81d115ca 0x287444588810362) (w 0x36ea2d7c0a115be 0x325c2bd86271566 0x15a443385fb0cce 0x21f443c888708c2))) (q (q (w 0x216c2d685b30b6a 0x6c456f80a10b5e 0x28650e888b1102 0x15a40e885bd0e75) (w 0x1a2c43e886d10f2 0x32442d832d0956 0x1dec3bf872d0fd6 0x1c4c4438893153a)) (q (w 0x287444580a10e3e 0x218c1198871036a 0xbdc06440a1826a 0x1c7c38988871126) (w 0x14bc53042f7836a 0x12ac449883710da 0x1d644c98a9d1596 0x5c3c8452f836a)))) (q (q (q (w 0x12e400685af8026 0x15942b3843d083a 0x6b42338743015a 0x13c14582990fe2) (w 0x32410d8c43110e 0x32617b88810a5e 0x75c3138cc904b1 0x17ec2be8667059e)) (q (w 0x21f443c84610ad2 0x16d42d685b3110e 0x216c17b80c90b42 0x28418b83131116) (w 0x22040d8823310e2 0x1cea050c13510c6 0x75c57640c983a2 0x310c14d874c8363))) (q (q (w 0x27ec42d877b0e5a 0x224a10dc9c50b42 0x86c0da8a9d14e2 0x86e18b813510c6) (w 0x184c1ac8aef1125 0x8ce2c48da70c22 0x2bba17bca9d1125 0x21e220ec6230d4a)) (q (w 0x16ba297c5a515ca 0x394c66e84e318be 0x21c44368dbf08d6 0x21d444084ad095e) (w 0x3dc3c845a58142 0x21b47278cdd0202 0x16be25684af10e2 0x3842358df71441))))) (q (q (q (q (w 0x12b4257887110da 0x1dde05088750e9b 0x324a10dc21b1116 0x14bc43e47918ad2) (w 0x222c2d285af0e4e 0x21d418985a10436 0x32443c452f8142 0x21f425485a310da)) (q (w 0x19d4350869f10e2 0x14bc38d86c1110e 0x86c05088750626 0x16ac43e40c98b42) (w 0x1c6c36088870d3e 0x16b443e452f8b42 0xc5c29745a58b5e 0x32442d85a51116))) (q (q (w 0x32610d80a110ea 0x1c6c4498e9d110d 0x222a297c1b50e1e 0x4d4431852f0e9a) (w 0x32410d80a110ea 0x184c2878b608a5f 0x365c350887d10e2 0x3240da85dd1baa)) (q (w 0x21d4297885b0626 0xd8c38d88870142 0x1c3c449813510c6 0x28610d87771116) (w 0x1bca064c3171469 0x2a741b1821b8ef2 0x14be09a8863036a 0x16242d2cb5510f9)))) (q (q (q (w 0xa6c621875914ca 0x22040da8d81110e 0x4d463f82130d42 0x37522d7c3170142) (w 0x174c360474d8d42 0x176438a86bc8eef 0x16bc3a6885a8fe3 0x1a842d086c08b5f)) (q (w 0x16be2d78a1d862e 0x1774510c3170ed5 0x1c3433e84a094c3 0xd8407588370a76) (w 0x264c6d382eb06b2 0x216c14d8c430eb2 0x6d42d7861114c2 0x2874350813510c6))) (q (q (w 0x16bc66588868b5f 0x175c39245af862e 0x1a8435f86c1106f 0x15240508317143b) (w 0xb2c4434a618b5e 0x28d436087210dde 0x224c2978a6110ea 0x1a84050888f0b5e)) (q (w 0xe1c17b42cb862e 0xbde09a8863036a 0x21f43ba83871125 0x1c5c35e452f8dde) (w 0x365c43e45af8d3a 0x1b0c39088870c26 0x16bc44983630de6 0x1dfc3dd87eb0a5e)))))) (q (q (q (q (q (w 0x4d443182f70ef6 0xbde18b80a1111e 0x28444785d1130d 0x1b0433c8e4a8a5f) (w 0x1bbe0da8ac28d7b 0x21c4287813510c6 0x4d617b88750596 0x224c34e852f1639)) (q (w 0x1a244474135826a 0x28609a888b0142 0x3a9a09ac46f1965 0x18a437c42cb8142) (w 0x14be20983f085ef 0x104c2bd46f98af6 0x261e34f8d508eeb 0x298635183110d7d))) (q (q (w 0x29c6351830f0d81 0x2b7e20f82710c15 0x2b96050869b10bd 0x1dba5a4c3111a81) (w 0xcc406182c918de 0x1b9c24288631126 0x19cc33b86a30d3a 0x6d438e84eb0d76)) (q (w 0x21b4050885f0366 0x1dbe165888f15ca 0x224c561c50f1585 0x6d4351869d10c6) (w 0x2b9635d876f10ea 0x143c377815f10c5 0x223c572870f1126 0x17443b788750596)))) (q (q (q (w 0x28434c885e8ddf 0x1dbc37788788edf 0x13ac7368b668ddf 0x1bbc347888a8edf) (w 0x159a377c0a110be 0xd9c1c74875885e 0xbe635682f89127 0x1d82572c5d70d75)) (q (w 0x1d86050885f0e36 0x21c43b085d717c5 0x1a6443c47618dde 0x2d46050885f0ba6) (w 0xc4408180011469 0x218a000c6ef10e2 0x443e80030466 0x29943b985b90592))) (q (q (w 0x1d6439688791326 0xa6c19d8c430d32 0x399c4098b5110b6 0x28442f81b3036a) (w 0x11ac3b088870d42 0x62d086ef10e2 0x600082cb111d 0x223c19d8e671025)) (q (w 0x217c0d982cb0592 0x1bbc438846b0142 0x16ac2d288788367 0x1dcc3968c4315ba) (w 0xc42d829b0366 0x2f8c36083190622 0x217c44081b50002 0x1bbc43886a10142))))) (q (q (q (q (w 0x21b2000c761110e 0x28442f80010d36 0xe07e8b088003 0x217a0d9c0f70a95) (w 0x444580a10d1e 0x19c4218863e8003 0x6ac50940a18cd2 0x117433841b589e6)) (q (w 0x119c2b242338c02 0x149c24e42cb835a 0x107e20f8a5e8a97 0x2f2a2d2c4151b81) (w 0x11ac4c446ef8616 0x1076388841c8ec3 0x3522409c0e11209 0x1c64609485b8d3a))) (q (q (w 0x164e34f859290bf 0x36a2431c41117dd 0x1abc6d1486d8d3e 0x21e638d8d7e90e3) (w 0x1e822aac7110aa9 0xc5c35e47a18626 0x21f62d58c368d7b 0x2272440c5a318d1)) (q (w 0x1b1436648878326 0x4d600a81348d9b 0x23da445c6c51a09 0x1c6440f488f8802) (w 0x22763898c1c903f 0x348247bc0e1182d 0x169c65e4905832e 0x297e3528c9c9313)))) (q (q (q (w 0x3672584c30b1755 0x1aa437d4b5195c2 0xad412382b68df7 0x15041ff8544856b) (w 0x166433a859c856f 0x151615e87a08a83 0x222a2ccc5a71869 0x172c728459d8e1e)) (q (w 0x1e76353879c8f43 0x3392445c6a31611 0x2d02584c3ed005e 0x2a046064b41815e) (w 0x2a065a186af0946 0x1bac648867d1c09 0x267c5214b438dce 0x5c2521c4f901ce))) (q (q (w 0x1c4c5554b6d95be 0x2e1c6cc8e4a9757 0x38435f86770cf2 0x14744254bc9862e) (w 0x2fbe4a78c9a9797 0x2fc636286a90d0d 0x301e301834d0dd5 0x303608080f70f51)) (q (w 0x1214609c0e919b5 0x6340d0814a982f 0x3b4175418d8316 0x9ce1398620983b) (w 0x4aa615c0dd1a9d 0x392a619c0f7019a 0x158261ac0e11aea 0x1c3c555487590ea))))))) (q (q (q (q (q (q (w 0x310e66c838c986f 0x9b47464c4986c6 0x283c0b5816d0506 0x12c24f41898312) (w 0x10424f426d808e 0x1f7c37b4283807a 0x1aac1e38b3e8fbf 0xdb407782ec967f)) (q (w 0x18e1d5806298d3 0x31fe00380591a21 0x28ca378c5170de1 0x145e00085170a36) (w 0x146e5e386070dc5 0x3246350871b0d75 0x2cd2043c001010d 0x40a94b358002))) (q (q (w 0xdae000836a82a7 0x1caa30fc0010c3d 0x4002472b8002 0x1cc60008730800b) (w 0x1da239ac0010e69 0x439b47698002 0x1d9e00087668e6f 0x28ca122c0010489)) (q (w 0x40e44a338002 0x72625c853e8003 0x324e23583a91c4d 0x354a64bc0d30f31) (w 0x1c6c4904c9b8d42 0x12e42a14c9d924a 0x32f625184351967 0x27223c8c5bb0f21)))) (q (q (q (w 0x336e18c8ccb8e36 0x34161b385150de9 0x2282688c31117cd 0x1faa68bc92b038e) (w 0xd9c6828cb7996e 0x2d82690c1971a0b 0x1d026a0c6130b46 0x1a7461b472b8e56)) (q (w 0x30de28786f68e83 0x352634e869f12c5 0x5c00680130fb1 0x11643334d4f9282) (w 0x4242504d518c02 0xfaa6bac4730d5e 0x36b40108d7f8822 0x5c26c0c3a51bc6))) (q (q (w 0x2b3a6cbc27104de 0xc245d04acf8372 0x2fc263814a9b33 0x9b414189da8297) (w 0x40c1cb4d9d8202 0x91c1288352872f 0x369e1838acc9b47 0x1aac0ff83d30b35)) (q (w 0x3741848b9a9b83 0x38fe1b9870c9c0b 0xd841748a011301 0x39763518d529ca3) (w 0x39b61d580df0915 0x29e2746c0e90911 0x3a5e2f485e50b76 0x3a762f285eb0dc9))))) (q (q (q (q (w 0x2e1a74fc5b70b2d 0x35bc16c8dbb0d0a 0x2bc0984ea181c2 0x3fc3c74ea3825e) (w 0x7bc1734ea581ea 0x17a42f28a789d4f 0x59e30981669d53 0x3a8c09781010f1d)) (q (w 0x3ab63508b469d57 0x1b0a660ccc10b19 0x83417e4eaf8ba2 0x3ace0f7821c9d63) (w 0x364617e8d9105fd 0x1a8c37782b91d61 0x3ad6275891e9d63 0x2c5a75bc0df0261))) (q (q (w 0x382c4164eb981c2 0x38cc2bd4ebb92de 0x17941268e338afa 0x11c3e44ebd8bd2) (w 0x17042e482b08f93 0x93425589311bda 0x37b62f482530bce 0x3afe07b80cf0259)) (q (w 0x3a5c760c68b129d 0x37b64b58ded123e 0x171c2cb82270d81 0x37b434f85e90bce) (w 0x1c8423386669d87 0xac42df85931282 0x9346f68ec3055e 0x17a42f282530bce)))) (q (q (q (w 0x12402283509bdb 0x33ee0cb8cfa86a3 0x2c41ce4ec38a1e 0x32c1ce40b1805e) (w 0x3b160d4812901ae 0x3b1e15c83091869 0x3b262f285eb0dc5 0x94c4a789f50af9)) (q (w 0x27d62f485e504ae 0x1282765c46b1c4d 0xcf475d4ecd94d2 0x17942f583310676) (w 0x3b3e02483d49d77 0xacc231806d07e1 0x25cc29d870c9da3 0x17ac293870c9da7))) (q (q (w 0x12541764ed58bce 0xd8c7698850892b 0x179c2f5835906c2 0xd8c35389729da7) (w 0x35b43c74ed39da6 0xaca6b6cebf01c2 0x12bc4a08e21035a 0x3aac6b6891f076e)) (q (w 0x35b61fd8253049a 0x6b41598ecf17ed 0x247c0708eb9025a 0x24c425684ab1282) (w 0xc4c11e81cf1ada 0x9344fa856d00de 0x2fde6f6840104a6 0x231a6b6cea9129d)))))) (q (q (q (q (q (w 0x2fde5fb8eab8d1e 0x179c2f586a710d1 0x276634e89d890d3 0x2fdc4b5869d1621) (w 0x3b5e08782fa9d73 0x3b6619983390e6d 0x25bc0b3c5a302cd 0x3b6e390871d12ce)) (q (w 0xb6436f816506ad 0x3844e182310262 0x1b0c12b824d0d7a 0xc6436086790cee) (w 0x25043098c368463 0x25bc38d871d12ce 0xe343c189ab0d2a 0xd8c11888c71d76))) (q (q (w 0x1dac538893111c2 0x1b0c6f6895b0516 0x73c11e42318632 0x3641ab4edd80ca) (w 0x3b4276fc2d705b6 0xedc25489410e42 0x9341188edd123e 0x3ae44b983fb04a6)) (q (w 0x24c44fa856d0d86 0x25ac18a86c10d42 0x1a6c48f4ed197ee 0x25ac75c89730462) (w 0x8c676888c717ee 0x12a448f80e11785 0x19e435089411262 0x1b0c36087210cee)))) (q (q (q (w 0x94c12682b1110a 0x15f42bd80311d7a 0x3af418b85e90bca 0x1a6418b88c69787) (w 0x2e1a5fbcbc3129e 0x12a448f86bd0a0a 0x19dc35089411262 0x2fdc36186c10e42)) (q (w 0x2f0c4a78699118e 0x2f0e129824d0562 0x2f0a5fbc06b07dd 0x7bc54e42318462) (w 0x247a75cc77f1787 0x1a244b74ed18956 0x1a2c6b6891e9dbb 0x8c44b58d6d8d1a))) (q (q (w 0x14e39580528463 0x2d8c2e68ec112d5 0x93410982b10c82 0x3b02395c23104a6) (w 0x1cac45582310baa 0x3b8e06c882c9dc3 0x22ac77085dd12d5 0x2382118c2310e56)) (q (w 0xd9c1b188511dae 0x3f424f472b86b2 0x3b8633c82d69daf 0x17ac198833d16fd) (w 0x1dfc24a4b7f8bca 0x17342758c0e892b 0x250448f81ad0ace 0xf52772c4ad0956))))) (q (q (q (q (w 0x6b423183ef0f92 0x100424684ad1282 0x8a411582b31bda 0x94c12682b1044e) (w 0x40c10844018462 0x27d2773c12f0f92 0x1a3c28a88c71a82 0x6b4428894106ce)) (q (w 0x79c1298ee7034a 0x8a41158ded12b6 0x10044988231044e 0x9344b382b30562) (w 0x21c44984ee984a6 0x198c2e68ee518fe 0x3ba41fd846519d6 0x12c105824d055e))) (q (q (w 0x8c46f68253041a 0x35b61158d6c87f7 0x3b9a1fdc23107f6 0x26dc159806b035a) (w 0x149c76a871904da 0x24c44a086a710d2 0x94c12684ab095e 0xfec4b982311bda)) (q (w 0xfc114820c87f7 0x82c02588708453 0x12c71a4871841a 0x8c46b68870936f) (w 0xfec48f82531bda 0x25044768ec090e3 0x21c449884ad0802 0x8c411483fb123e)))) (q (q (q (w 0x1f12114c2531bda 0x185c51943fb8e6e 0x94c53882108803 0x8ac114896b1bda) (w 0x1af448f47378462 0x1b0435089310952 0x8a4361896a8f8b 0x3b6c11882270456)) (q (w 0xa2c2d7897306c6 0x27d4114896b044e 0x1cdc0fd88e10456 0x1cde6f6895b0462) (w 0x88439b87c51281 0x25ac118822b044e 0x334c4b942218452 0xcc419e836312de))) (q (q (w 0xa2c2f283950726 0x1b0239bc22912d6 0x264c54e89730d3a 0x8a44b581e70f06) (w 0x1f1611882270456 0x1f1439b818f0f91 0x37b412982e10422 0x8844638231044e)) (q (w 0x88451188e08443 0x25ac118822b044e 0x198c0af42218452 0x934158822912d6) (w 0x8c412982210416 0x1a8c35d42279bda 0x94c110820b0457 0x8a44b58ded0462)))))))) (q (q (q (q (q (q (q (w 0xac43208b63044e 0x25ac1298221049a 0x1edc2c442218452 0x164c4a04227957e) (w 0xd4c75384f312b6 0x93418c83171156 0x8a62f482570bce 0x8c64c9829b00e9)) (q (w 0xcc418c82291156 0x1b8c715897306c6 0x259c2f5896f1d3a 0x17942f382210cd2) (w 0x231a110c22b11c2 0x8ae18b82298d2a 0xb62110c6c30442 0x3aec463873781c2))) (q (q (w 0x6743c6838f0662 0x399c37b882d0fd6 0x238433b867906c6 0x256c309815f0d82) (w 0x259c2f485e70b26 0x1dac498850f0e36 0x1c744a0870f12e6 0x12a448f47b78442)) (q (w 0x1c744a0876b1262 0x253a3dbc7b70442 0x3af446387c58d32 0x1ede3db8319062e) (w 0x2c5a438c29b1155 0x37240ef8c3502ca 0x38475489b31386 0x1b0448f86770cf2)))) (q (q (q (w 0x10143b589310952 0x25ba202c5490f6e 0x101446387b70d2a 0x8ae3db896f0456) (w 0x1a441c689f510e1 0xd0c7718dc8880b 0x1a5446386790662 0x231c20287b712de)) (q (w 0x26643f5878d0d2a 0x1a8c4ad88e106c6 0x25cc39089670d3e 0x88411589410e2e) (w 0x25ba110c7b712de 0x2c74114422b8d22 0x8863db896f0442 0x121c114c0db0a05))) (q (q (w 0x177445544058906 0x2d8c11047b78442 0x273c751878e90e3 0x2144416806b1abe) (w 0x67c0cb819d100e 0x141c65c482d831e 0x253a395c72b1d9a 0x27d611085d10d22)) (q (w 0x2f2437184f906a5 0x95c2f5824d1d3a 0x1edc10982210bca 0x1a1436f89c29447) (w 0xeac6b58c3505be 0x231a538c0e10ad6 0x25bc5118a710d32 0x934254891f13ea))))) (q (q (q (q (w 0x17444a787b70426 0x8ac4a749f58442 0x21f2511c2210ba2 0x29c614d8ed31a46) (w 0x2ecc5ac850704d9 0xcc41ac86870602 0x9346518eb10572 0x17a412988850bd6)) (q (w 0x256c43887b70426 0x79c395424d8d42 0x40c12688c7044e 0x25cc3098a7111c2) (w 0x1a844168a2310b6 0x256c4a789f51262 0x8842d085c50ba2 0x93643887b70536))) (q (q (w 0x1cae2f985f11465 0x20b612683871281 0x69c07e8aaf1941 0x27d6198838c910b) (w 0x1ef44b78c2f0f1a 0x1a6443e8167118e 0x1a8c4ad88e106c6 0x1904110869f0d66)) (q (w 0x25cc3db88710536 0x8aa0b3c94f105a 0x25044a781671a6e 0x59e11085d1049a) (w 0x3a9c4ad85b90f89 0x8ae1c687831326 0x22ac463829b16fe 0xc4418c831711c2)))) (q (q (q (w 0x25cc382835910e2 0x1adc35c85e70bd6 0x3402126c22102ce 0x27f41c645e786c6) (w 0x172c3e246b39332 0x59c18b88c70442 0x259c14d822a8d6f 0x231c1b18b7f0d6e)) (q (w 0xc6418b88e11156 0x59c35c824d0622 0x41457e41678442 0x253a110c46f0582) (w 0x7b4398422b9d2e 0xa6c32641ed8ece 0x1ade14d838c849b 0x17e2398c4eb1d91))) (q (q (w 0x1c4c43444098812 0xd941ae87688f6f 0x39b4752865a8f8b 0x247c27580e1028e) (w 0xc240b3896b0956 0x1f243c7482d8572 0x11cc1c281a716ba 0x40c34383010606)) (q (w 0x17ac41689310d5e 0x1bb42f4825704a6 0x3ad2129c2b90612 0xe3419886e90956) (w 0x59c4b585e50bd6 0x1a418989c084af 0xa7c45588071b5e 0x1e343bf82570536)))))) (q (q (q (q (q (w 0x8ac4ad425792de 0x12ac196868b123e 0x8ae0b3896b0fd6 0x1dfc12b89a310a1) (w 0x94c47083630456 0x1cc4768422b92de 0x8ac4b3871f04a7 0x8ae4b7816712d6)) (q (w 0x24c43a5868d123d 0x25bc0b3896b0456 0x8ae0b3896b0d12 0x3aaa12bc0250261) (w 0x59c4b589410456 0x17963558b128457 0x59c4b5871304a5 0x8ac4b989411dba))) (q (q (w 0x3b72129c16712d6 0x24c40b3896b0f6e 0x2504115897304a6 0x59c4b584ad0457) (w 0x17a606f812c84a7 0x247c5c683a91d81 0x94c498822b095e 0x25ac755816712d6)) (q (w 0xb0457d416782ce 0x94e0cf8db48457 0x30c22f5c045030d 0x1aa44b147318e26) (w 0x2efa3c7c3010d5a 0xc2415c878f0372 0x11841f4478f82ce 0x1743d347b78b82)))) (q (q (q (w 0x17ec2e68670900f 0x3641848a52905b 0x21a61848a6e90a3 0x166a438c167174d) (w 0xc2447348ab840e 0x21a615c8868918f 0x1bd2470c5c11c61 0x181c2c0491f86d2)) (q (w 0x2506046804c9263 0x16dc31185691c2d 0x102e20585f8929f 0x17e62fd85cd0b05) (w 0x20424adc6e10b01 0xa44774967834e 0xbf2477c5810053 0x3a7a4b5c1bb0372))) (q (q (w 0x25be35285690c46 0x1e9a2c6c1ef0b19 0x2efc07a897381fe 0x2ad45cd8ae1036e) (w 0x239c4bf88c70572 0x288e0b388cd12aa 0xba2529c5b70af5 0x181c0ee40ed81da)) (q (w 0x294e2b48a5294df 0x24212cc16704b1 0x59c3f9409182ce 0xd260b383488fe7) (w 0x2ac21a5c1670695 0x59c5644a7182ce 0xdce0b383729563 0x2f72559c1671565))))) (q (q (q (q (w 0x59c55d4abf82ce 0x2b260b38b9e9577 0x2fca57dc167177d 0x59c0064afd82ce) (w 0x4e0b38012801b 0x2b8a00bc167002d 0x59c3ce4ae382ce 0x2d8e0b38d1c8f3b)) (q (w 0x329a5bfc1671a35 0x59c02f4b9f82ce 0x2e9e0b38e8e80bf 0x34ea54dc1671535) (w 0x59c5aa4bbf82ce 0x2f760b38e8496ab 0x6225f9c1671975 0x59c71f418982ce))) (q (q (w 0x59e0b38ace986b 0x1f72567c0f30f4d 0xc2416c4ca3801a 0x1da2653c8d90572) (w 0x5c3e94cbb86be 0x346e5ee8d01801a 0x1e9a68ec6130ab5 0x2f740068d23802e)) (q (w 0x1f5a69dc457089a 0x35b600680170026 0x35ca6f6c06d07d5 0x328a6b9c1d10b9e) (w 0x160a651c0170026 0x385e2e781cd0bfe 0x38c600680170f31 0x2acc6d5c37d1b55)))) (q (q (q (w 0x38fe1be82589c6b 0x3a1633c82bb17f9 0x3e404c8e7f0315 0x16f62de8e7c8133) (w 0x348e00680131a45 0x39f619983390ed1 0xb6a73fc343102d 0x1c22747c1bb036e)) (q (w 0x259c4124e9786fa 0x6943f6496794b6 0x6a43f74e9d8342 0x4c274fce9d1022) (w 0x38d46524ea580d2 0x176c11f4ca58e22 0xa840524e35855a 0x32c06b87d89d53))) (q (q (w 0xa8c15482589d57 0x1e409e82589d63 0x3ad61a4817102da 0x369a75dcdd30fe9) (w 0xdc412c4da783a2 0x10dc381437186ee 0x3b061ea84351d7b 0x19c4764c27b1565)) (q (w 0x180422c8d510dca 0x5c00980188ce3 0x4ec0c44d51801a 0x11842ed866e8313) (w 0x25ce4b988e69da3 0x1884139835f05cd 0x38c60098e3084e7 0x20d2680c0131a01))))))) (q (q (q (q (q (q (w 0x185c3254ed389aa 0x62607981889dab 0x8e411f85cf03c9 0x41408587d89db7) (w 0x3b8e30d86f29dbb 0x328a0c4c0150311 0x2562772c5230a5a 0x178c0f381fd0b12)) (q (w 0x3ec0d3812a83fb 0x42c082890a9dcf 0x42e5a68596820b 0x1e9a774c41f0065) (w 0x3bae07f80f51692 0x3bb616c8ab3163d 0x2bb23cac70f0f29 0x1b471a4eef839a))) (q (q (w 0x3cc07c890a9c6b 0x3bce31385969de3 0x9fe13f827d0315 0x3bd615181f7047d) (w 0x19b277bc4670acd 0x2644854ef98c5a 0x31c277dc0cd01ba 0x1c7c6a2405780ae)) (q (w 0x2dbe1a78b6e98e3 0x125a576caed04b1 0x2e245764efd8772 0x90413a8ab31a26) (w 0x1bc2ea8aed847a 0x25ec4a98d1383a2 0x12ac44686930d2e 0x3c0607987d29dff)))) (q (q (q (w 0x1764781c7210d85 0x19402d87a69e0b 0x3641a582de9e0f 0x10b41db83f09e13) (w 0x1572785cce507ea 0xfe420985671d36 0x3c365e386e307ea 0x334a787c78d0fa1)) (q (w 0x165a788c59d0c16 0x1b742be4f138c22 0x74452e8aec9e2b 0x1a5c349895494bb) (w 0x1bc4e486750fe6 0x1a5c49d4aed9baa 0x1bc4e48a5d0e3a 0x3bfc2548aed0bba))) (q (q (w 0x2bb634f8e9894bb 0xb7c15d81cb04b1 0x15a1a5c34b05b2 0xe9c7004057854e) (w 0x3b842bf8e998afa 0x177451d8be50cea 0x7c42c44eff83a2 0x1c744e446178c2e)) (q (w 0x3c6607987dc9e2f 0x3c6e27084f1002d 0x27325f6cbed047d 0x12ac52e84a90d26) (w 0x1242f54a5d8426 0x193421486468bd7 0x3c7614883928853 0x297278fc6350e19))))) (q (q (q (q (w 0x297610984ab13ae 0x2eaa790c0cd1215 0x160a791c62f0d4a 0x13fa792c5fd074e) (w 0x1a743f84f278972 0x137c2778ca28fe3 0x3cae07987b09e53 0xf52567c0f9159d)) (q (w 0x3cb61f683f1085a 0x3cbe0c587530e19 0x17540e983ad0b05 0x3cce09d890a9e63) (w 0x3c0279ac6750afd 0x3cc3d44f0181f2 0x2d2c1ce4f3781f2 0x3cee13a82109e73))) (q (q (w 0x192a79ec241047a 0x159a79fc4430516 0x148447a4f4188ba 0x3c1618c8f049e87) (w 0x192a7a2c0f50601 0xa7c1c94f478896 0x1cf41c64f49833e 0x137c27788f48e7b)) (q (w 0x34cc26f88f49e97 0x25127a6cb5f0ac2 0x148c47a4f4f96be 0xa7c6ab4f519a66) (w 0x32ee1ad8cba9aaf 0x3d364a281a71e99 0x2e927a9c3671ac1 0x3d3c7a84f55853e)))) (q (q (q (w 0x3d364a281a71e9a 0x3027a8c60713e5 0x31c41a40c18cf2 0x3d5e70f88dc818f) (w 0x30c27acc5d111b5 0x3d6e36287050876 0x159469984df1a35 0x137c7184d1b8ac2)) (q (w 0x3d7e2918d009ebb 0xdf45598f51157d 0x18942a04abf9862 0x3d4613381dc9863) (w 0x15fa7b0c2071215 0x242a537c57b14de 0x11c2cd4f6380ba 0x3d9e31885969ecb))) (q (q (w 0x3da646485b5112d 0x16f61d681d30b79 0x2cca7b5c3b919c9 0x3d3442a4f6d9356) (w 0x55403981529edf 0x42e085859a80e7 0x30c20a9c4611059 0xe9c55b41558786)) (q (w 0x2ade1ba8258905b 0x3762618c0671ec5 0x18b43334dd98c4a 0x3dc63278bbe9ec7) (w 0x19cc33a8e4116f9 0x3dce2e5871b0bf6 0x3dd6719825f0af9 0x3d766998b5f1eb9)))))) (q (q (q (q (q (w 0x38fa7b8c6031ee1 0x16dc6be4e3f86ea 0x3dde53088e29afb 0x3ae675c87eb1ac1) (w 0xac27bcc63b15dd 0x3dee05680a704f2 0x3df618880fb025d 0x3dfe30284fb0dc5)) (q (w 0x346a7c0c5351c61 0x2d7c46c883f034e 0x8c2bf4d1b91b2 0x364c46e4f83804a) (w 0x2f1a7c2c6110c26 0x6ac2b34f878826 0x3de67ad8f789f13 0x1b8a7c5c31f06a5))) (q (q (w 0x13bc7724f879f0e 0x69c38e85670aca 0x163450f855a9f1b 0x2d247c688b50886) (w 0x3e4631882f89f1f 0x1582200c6150801 0x35c5734f439e86 0x3e4e262814c95cf)) (q (w 0x2fe05f84c708ed 0xcba263c7cb0499 0xcbe15f8e2f017e 0x1e4220cc02b0831) (w 0xae470247918d56 0x38be07d8f009c0b 0x552780c5cd1e49 0x1c4c47541558b82)))) (q (q (q (w 0x8ce38f823291d7 0x374a0dac71f0369 0x1c7c0a94dd3835a 0x32a63568ca882a7) (w 0x1e726ecc5c11bb1 0x16a45dc479d8a76 0x3ace2d68eb29773 0x129a61ac6a91869)) (q (w 0x1abc76644a78d56 0x14e08b80529d9b 0x344a3c7c6ed0f1d 0x3c5c77f4d138626) (w 0xd2e747834a9dff 0x2a0232cc6591ee1 0x14a44424a8185c2 0x3a1615c8e84910b))) (q (q (w 0x1caa04cc00f0131 0x178c20045e18bc2 0x1cae7478aba8803 0x3bb2113c5a7044d) (w 0xffc77d4eed9d1e 0x3c5e2d58f8e9df7 0x121251bc34f146d 0x39c27c82d90d0a)) (q (w 0x28143054f25869e 0x1b0c2b986e704de 0x1b8c33b8483082e 0x1c7435f867309d6) (w 0xc5618a8efe9ee3 0x26202bc1a300ad 0x32c0c4409987fe 0x3bee06c8efa8313))))) (q (q (q (q (w 0x282a77fc71d1c3d 0x8627c7c34f01b2 0x2afc5fe4f958eba 0x2ff63dd858c957f) (w 0x79c2ad8a1f0b11 0x3e5e0c98bb4943f 0x109a5b0c61316c1 0x12a44514f998bda)) (q (w 0x388a7cdc8991692 0x3d747864e238e36 0x19cc25488a3034e 0x1bb42468eaf0d7e) (w 0x38c27aece23062e 0x1a6c45f4f9d88aa 0x3e8634d88ce9f3f 0x17444ab4fa39c4a))) (q (q (w 0x174434d88c09f4b 0x12a47cf86971f46 0x3e9e28e8f529f47 0x199a7cfc4a91f3d) (w 0x1a6c4614db39b66 0x3d7c68d4fa99dfe 0x346e0d38d3316be 0x3d7e36384df1e19)) (q (w 0x3eae4d187791f4d 0x20f268dc1731a35 0x2d8428e848f1e2e 0x3dcc5ff88c90b56) (w 0x230c460836303de 0x1aec34d8897116a 0x3bfc38e86971692 0x2ff278bcfa31f3e)))) (q (q (q (w 0x184c75c877b091e 0x3ea445289511d4e 0x3d642eb85d106c6 0x1a5c5a48f170b42) (w 0x21aa5fecfa31f3e 0x1632435cacb0326 0x124424782ed199e 0x23640f7836316c2)) (q (w 0x16ac34b893b0992 0x24f471189430c26 0xc5c42d89491caa 0x163625488a30952) (w 0x3ddc41f829b1f2d 0x23a47ab8d1b1036 0x21aa68dcb490e3a 0xa6c50a88591802))) (q (q (w 0x274c41a851303de 0x1474673486b92c6 0x213478bc78313a7 0x35b414d8a15071a) (w 0x2d827abc36312ba 0x25445f78a151796 0xd8c7ab81ef0d2e 0x2d242548d1b10d6)) (q (w 0x3d7c36185a10d3e 0x216c2468f0d09de 0x1c747578d370ce6 0x3e9c4fe898090d7) (w 0x229c45688171076 0x21ac4598f5d1f36 0x388c7578c2f0662 0x3e3c34f871d10b6))))))))) (q (q (q (q (q (q (q (q (w 0x2ff418b858d1a6e 0x21ae1b18faa8b1b 0x1634109869b1399 0x29724e6c6d30952) (w 0x16344e68bcb858e 0x105620a86e28b1b 0x277a4e6c67b0dd1 0x1741f749df8b9a)) (q (w 0x96433d81b097fb 0x9ec5598cc916fa 0x54c2fd85cd0cce 0x75c4384c2f92a6) (w 0x21c615c8b7d05ae 0x3b9c5578e471e41 0x346e18480fb034e 0x7c7398f3302d9))) (q (q (w 0x69c06c84f3069e 0x94413b8184803f 0x29c13182b11ba6 0x242c04680ab004e) (w 0x36dc23180cd01ba 0x32013c1a700d6 0x320c2c457089a 0x60c09f807d1bd6)) (q (w 0x7c0b8816d1de2 0x69c06c84f3069e 0xb9c667858a803f 0x98e0778f6e827f) (w 0x2522c5cc5d13e5 0x63204ac53d0c5e 0xd641294c5d86fa 0x75c57d4deb8e1a)))) (q (q (q (w 0x3814564890105ae 0x16ac10c4e238612 0xfee1fd86209e1b 0x232a310c41707e1) (w 0x199a790c58d0d36 0x17ec0a988711d92 0xc2434b89530b9a 0x1c7c230826311ca)) (q (w 0x16342548945111a 0x33e2131cf2101d6 0x20c440583630332 0x346c00f802711ca) (w 0x124407584a9128a 0x25d414d897d1e42 0x21c62c688af04c6 0xc0406680dd1ec1))) (q (q (w 0x184c4af86ad1576 0x214441881931972 0x3bc47282b90612 0xa6c438885506ce) (w 0x1244790826312ea 0x25f4457888d01d6 0x1a5c61742638b1a 0x223438f84611e42)) (q (w 0x21c62c684a9128a 0x664617ccd90725 0x1de44fc4ec99016 0x2394799c36305d2) (w 0x25f425489451a36 0x35c424b4f578b1a 0x1e6c35685690b76 0x1844309878312be))))) (q (q (q (q (w 0x20c40c98cb90726 0x1e6e4be836710a2 0x1e42b9825117e5 0xfac1f780b71f26) (w 0x374c0b681710252 0x13cc06c806b08c6 0x64c0ca88311016 0xe4c1dc8331031e)) (q (w 0x1ce43c18497071a 0xd9c3cd88e519ce 0x25144468f5710aa 0x1e62c6897d0952) (w 0x25d414d80271d91 0x346c4728363115e 0x9e418851d10aa 0x3bc41d681db1661))) (q (q (w 0x1b6c7a58efb004e 0x7c7a681a70a0e 0x12a44a2851d10aa 0x145a013c3310b1a) (w 0x9340f4821517a6 0x1d243e585ed05da 0x1e0c3c486e91326 0x66447a83930d8e)) (q (w 0x202c2218457089a 0xcd40138dd30abe 0x24244b48331067e 0x141c45789750536) (w 0xd8c00f8831034e 0x147442a8d1b11ca 0x310c2c684a9128a 0x215468d88e506c6)))) (q (q (q (w 0x254c79080790a3a 0x21c44ba829b0d2e 0x12a44a288af04c6 0xfaa00fc58d12fa) (w 0x3d0a013c1310b4a 0x14ac698407990ea 0x3d3c03c8f4b042b 0xb7203cc9450e26)) (q (w 0x98e0df82d70246 0x145e44682b91c45 0x1dec39682630431 0x257c0f785ab1596) (w 0x25d47428f4b1e46 0x1b145be8a5913fe 0x6b4405829910aa 0x98e389851711ca))) (q (q (w 0x1a942b485bb1ecd 0x2b2c0f381ef12be 0x2acc1c587831326 0x23941b082630662) (w 0x3c8434b89530a2e 0x63c0d6880b0532 0x1c4c7a6885500f2 0x251444688af003e)) (q (w 0x220200fc58d0952 0x1dfc3dc8e570926 0x395a03cc7eb0fca 0x123c2488587199e) (w 0x184c2d180791ac2 0x2f2c00f407986c6 0x81459d401f9e42 0x342443e42638796)))))) (q (q (q (q (q (w 0x17441f6451783de 0x1a6449d458d875a 0x1d2630885988b4b 0x1e6e387869d157d) (w 0xdf629e837d1e3d 0x13fc13b84b90e11 0x17ec2e686710cd2 0x2acc31585551a8a)) (q (w 0x155638886c516fa 0x34ba334c0610251 0x19c62b485b90c5e 0x3ae2438c77905d9) (w 0x1a74714487d86c6 0x2afe34b89529213 0x33920bec71b02f9 0x22b2598cf0b1d9e))) (q (q (w 0x250a5e5c5a90b5a 0x199a5e9c8a30b6a 0x2df42308ab30c56 0x17ec36287110aaa) (w 0x374c0c18db68aab 0x13cc0b6817100fe 0x5b60d380d9069e 0x60e26f85230ac1)) (q (w 0xe7200fc4ab003d 0x50c2654bf38796 0x2acc62782588287 0x23242d488c29887) (w 0x339607c8f18989f 0x2f1a684c71d0d75 0xb46c64d2f8d8e 0x15ec537826b0db6)))) (q (q (q (w 0x35c61d4873b0d76 0x1cec537802d1a85 0x36362b485bb0752 0x374e27184f51c61) (w 0x2692711c02d0915 0xc025abc6c516ae 0x1cea75cc1bb0372 0x1602764c5690b76)) (q (w 0x23d277dc605075e 0x962785c4e309ea 0x74c5794f1984ee 0x13cc41041d38ad2) (w 0xcfc3b44f1f89d6 0x34c57a4f21866a 0x21d44318ca295eb 0x3d361e585409e87))) (q (q (w 0x291c2458be91341 0x19f46cd4a4789f2 0x71c0e0800097d3 0x14fa000c2e10076) (w 0x328a0e0c3f507f2 0x3ad229fc4e309ea 0x135c51941a38346 0xa6c14f87f489af)) (q (w 0x33c06f87d89d6b 0x29e04680a69e9f 0x4a7abc33b1ca1 0x31b2207c40f0862) (w 0x13ac50940f181e2 0x1dc41644c6d8e3e 0x4ac02780c3043e 0xc645764771825e))))) (q (q (q (q (w 0x3d7606784849eb3 0xea42e68dd11bed 0x2f243614dd18bf6 0x138c23684829793) (w 0x3d8606787b09ebf 0x1a1a693cd270b01 0x6ec0de840708da 0x3dbe19d881a9ecf)) (q (w 0x3e3e123824b06fd 0x1aea788cf8b1e21 0xc5c5e44f939ee6 0x2f1c20b848a9793) (w 0x377a4d2c6c5134a 0x14f46d54ddf8a42 0x207c42f8f669b57 0x1a2c4ab485f89d6))) (q (q (w 0x19f420b885f1ecf 0x270c6a189a10cee 0x2d427cbc4eb01c2 0x2d462758b670d0a) (w 0x3e6e27184f51a9d 0x18ac289846d1385 0xa8c2ed8ed10466 0x3b462758c071886)) (q (w 0x13ac6e584351ced 0x13ac07089a49f3f 0x8141e8859e9f47 0x11342ae42058c66) (w 0x1e8433d8e5887a3 0x17ec6a288791452 0x19f471347a18b96 0x28a63398d0890f3)))) (q (q (q (w 0x35162758e5b16cd 0x21e2443c29b110d 0x13ac6cf86e70ae6 0x367e203839e90f3) (w 0x13ac37388791451 0x145e1b6851690f3 0x5847c58da31ef1 0x27fe27589ff16ae)) (q (w 0x310a514c52b1e45 0x36ac55b4c07980e 0xa341c94ab79c12 0x4a42378d58851b) (w 0xe6a621ce6d090a 0x310c24580f901e6 0x36c27c8c439cda 0xa361b2828c9b57))) (q (q (w 0x12b41b2c68b1275 0x39660778e509c13 0x96272dc68f117d 0x3846e84f23854a) (w 0x12b47048fa99cb6 0x236476e83049f57 0x3ea276ec35906c6 0x1bc41f94fa9895a)) (q (w 0x3eb603583f08de3 0x2182102c2050025 0x18d474b4cd599aa 0x268c46c4e979566) (w 0xdf45df83591092 0x3e6c33b86351eb6 0x2acc1d48147170e 0x1a3c4c988bf069a))))))) (q (q (q (q (q (q (w 0xcc443b83950f06 0x51c72d46358d8a 0x396a5dfc4ad1c12 0x64c424853d1d2e) (w 0x2efc27c8f9b104a 0x2524704829b0c6a 0x12b44a188a310ee 0x12b472d46359f56)) (q (w 0x4aa7d7c1471d2f 0x212407080fb0612 0xe5446c8367031e 0x2662743ce87071a) (w 0x86449e81e71dba 0x15ec0df81db0b76 0x19dc342868112b6 0xea45878b871092))) (q (q (w 0x1e0c3c389ab0eba 0x1b841b28e971d0e 0xcc431a829b177e 0x12b44a18bd31146) (w 0xf141f646359f56 0x15d40ed87d900ba 0x3845c3868505ba 0x22fc70483a91bae)) (q (w 0x1b9c7cd89f30d1e 0x12b431a89490d8a 0x2d0e0708b4292b7 0x38418480fb1575) (w 0xea42dd8e8a977f 0x9345dc8443127a 0x12444fc424d8536 0x1dfc4d582e91773)))) (q (q (q (w 0xd8c12687d10f8e 0x384653424d8bda 0x37da126c24d194f 0x934372867d01c2) (w 0x1a3c45f8b431f36 0x250c4ad863517a6 0x382425688a31f56 0xe3c14b8cba849b)) (q (w 0xeec2c34635872a 0x1ab45df46158c2a 0xcfc14a839492b7 0x51c7368a6e852b) (w 0x16ec1f84b438752 0x116c228851297a7 0x36ae0d08daa9d0f 0x3d821b7c36f0ded))) (q (q (w 0x3bd447b4e8b81be 0xc4c03785db1cda 0x3b7641e8839180e 0x18d4790835f1e39) (w 0x122c47e812c9e3b 0x1bc2ea83f09ec3 0x114469a4fab8752 0x3ece340882c9f63)) (q (w 0xfce1f98e7d0c69 0x1cea31ac0df0f51 0x2fcc1f64e7d8baa 0x74c0378dd70752) (w 0x31820e9cec9036e 0x10b41ea80131f66 0x1bc7d58f5f07da 0x341cf4bf38752))))) (q (q (q (q (w 0x2ff41e285469f67 0x69c45c881f08da 0x284c23080e11386 0x382438f84eb1b96) (w 0x21ea7dac48d1836 0x3ed67da8fb78d16 0x3e5e38f8a9f1f2d 0x79c7cb868b11b5)) (q (w 0x19742a3843d0512 0x11b41c183310c9e 0x69c3b789a1103e 0x63c24680e11386) (w 0x284c275871f180e 0x3ed460d84eb1b96 0x151e7db8e090e3e 0x2fa469f465d9f52))) (q (q (w 0x151c2fd865d09d6 0x15ac57085048a8f 0xae418480e11c96 0x19762a3824d1d2e) (w 0x1dbe18480e116a1 0x17ec1d485cd1b65 0x284c3b78c1a9427 0x151c32e871f08c2)) (q (w 0x37c70a4547891a 0x19dc4ff85668cbb 0x22744d28fa31f0e 0x1dbe27586c50e26) (w 0x225a44ec68b1149 0x13ac44e81470d1e 0x2b4a44ec4ad1146 0x264c1f5842f0862)))) (q (q (q (w 0x1f643ac805d078a 0x349c0df81db0432 0x7bc33b86850d02 0x1c9c72d8ca7170e) (w 0x1b6c36f86d70536 0xea46eb8faf1f36 0x22745e586b11c12 0x12b42a38943049a)) (q (w 0x2ff41e28bee8daf 0x350c2368bdd074a 0x230407089c311ee 0x1a2c43d8e6d0d1e) (w 0x151c2ef86d709d6 0x1a3c51745478d62 0x3bec7a886e8913b 0xfac1e280130c0a))) (q (q (w 0x51c3ee805d17ba 0x19f41d48f5f1cda 0x13ac6cd846f0d02 0x151c4ffc68f134b) (w 0x1a2c4a545478dae 0x24f44ff85470daf 0x308a2a3c4ad0a8e 0x3e7c76849ff8676)) (q (w 0x3b4460d4a138e3e 0xd8c1b08f9f1072 0x284c60d48398e3e 0x3e7c73b83d50022) (w 0x284e38f8547091a 0x1a3c76e80ef1225 0x31b40d388391426 0x20e627585470e3e)))))) (q (q (q (q (q (w 0x244e440848f1ac1 0x200c198851d1ea9 0x69c0d682d91096 0xc4c6fc8685031e) (w 0x23044a880e11386 0x3d9c1b1868f0d16 0x13ac2a388390ede 0x38460c476f9c12)) (q (w 0x21ec0378e6d1ec2 0x13ac34588db061a 0x29944d589129073 0x151c3b788389227) (w 0x1164006476f9c12 0x17545f94839889e 0x151c3b7848d1427 0x2b4e14b86468edf))) (q (q (w 0x151c509876f0dad 0x217c74d4547891a 0x1c7c6368dcb1bb2 0x1dbe6a183a509d6) (w 0x217e3748c2d05b9 0x3edc45c82051565 0x11b41d2876f10be 0x19dc33e86850d02)) (q (w 0x123407089c31a86 0x382460d84eb0a8e 0x1b7636e8e40840b 0x1dbe0ed83b50b01) (w 0x9365a186db0499 0x15a41d4857b1b1a 0x8142a385bb03a6 0x15ec4d2824c9687)))) (q (q (q (w 0x16ec0e985690752 0x2d0c16382050a8e 0x93634c8956840b 0x19dc50586df0909) (w 0x151e0708317163a 0xd9c472895b10a9 0x256e4be888d06c6 0x26960ce819f0fd9)) (q (w 0x2d0e45983631131 0x1a14705841710bd 0xd3c62d848b0cfa 0x3caa42fc4f901ce) (w 0x3a2c098812b00c2 0x4aa5a8c1a51abe 0x40c4f64bcb8622 0xf1c2e4859a97d3))) (q (q (w 0x2b840818afa980f 0x24bc18582b91106 0x216c34a896c9833 0x352c49f4c238622) (w 0x2fa4235891d095e 0x3341038792985b 0x3064434878f1d2a 0xc4461188c50572)) (q (w 0x1e3e4ac892f0206 0x25a260cc46b175d 0x237c4ac8c2d0f1e 0x25323c7c971125e) (w 0x308e4b684c90d22 0x17a2616c31110b6 0x1a3c46245e980ce 0x237c693c309194f))))) (q (q (q (q (w 0x205415c8ca69a97 0x1e4a653c5850426 0x1bc6fe8ebf01be 0x32d46a58ca71152) (w 0x25a4257891d08d6 0x237c4978103185a 0x20aa616c78f12e2 0x23140d5878d13fe)) (q (w 0x163c74a8aaf0f7a 0x79c42783590f26 0x277417f8afd1696 0x1abc2f188831d9a) (w 0x149c55283b91aea 0x20ae0818baf0d0a 0x20ac188868d12d1 0x237c2938397123a))) (q (q (w 0x25c44978c2d127e 0x1964305478f8f1e 0x334c2ce857504d6 0x19665938ac915d2) (w 0xfb2415c46b0939 0x37f40378a81005e 0xee42d085ad1152 0x40c2f1858f0b12)) (q (w 0xa6c2ee88a88b1f 0x213e2d089651882 0x25644cc81fd176d 0x1bda0fec5a10b8e) (w 0xbec76683590a0e 0x25642c8849e8b8f 0x178c37b89990a0e 0x2b04264894c93bb)))) (q (q (q (w 0x27741ac8aeb118a 0x22a414d85c703ce 0x1d8c53289ab03fa 0x259442787d10f8e) (w 0x40c2f18c9b02be 0x25a20fecc230622 0x259646f81fd1a4e 0x27760fe868f12d1)) (q (w 0xc9c7228d670f25 0x393c48e4793863e 0x22141c2491d895e 0x81c3c9891d127e) (w 0x1f943dc858f12b2 0xc041ac81e70de6 0x220c15c8d990606 0x40c37686af0bc6))) (q (q (w 0x1bca0fec1fd12d2 0x2774462458f93fa 0x7f646f896503fa 0xe6a3c9c625179d) (w 0xa6c482488399ea 0x24bc0fe878e910b 0x1e3e2e2859483fb 0x2b6c42b88d31a41)) (q (w 0x24dc4438856923b 0x239c458883315b6 0x165c0f382e6910f 0x230c30888c10ad2) (w 0x23244cc86f30d22 0xd8438b8721119e 0x230c37e8d92925f 0x22ec45e81ef0ec2)))))))) (q (q (q (q (q (q (q (w 0x1a4c48182e701d6 0x233c34888c105d2 0x26ac49788bf132a 0xd844c087831326) (w 0xea46c346fd8686 0x17b44acc8c3125f 0x265c17386d503de 0xe3c3c187851326)) (q (w 0x1a4446086931176 0x25660f7895892cb 0x16ac10e801d0431 0x307439a892f1186) (w 0x17b42fb8cbb12b2 0x265c3ae80f10daa 0x1e0c3c287871326 0x232445e829b072a))) (q (q (w 0xd8c46787151bc2 0x1a4445d88c112ca 0x225c46281170d26 0xc5c41e8a990632) (w 0x1bf41a1819d09b2 0x1ae418c88971532 0x9fa078c3170d6a 0x12c176820901d6)) (q (w 0x15a42ca859703ce 0x1a4428386111182 0x264c4d589f90de6 0x1acc1c688c30f06) (w 0x233c46483630536 0x22fc38b8721034e 0xd0c37e883d01e2 0x206446688971532)))) (q (q (q (w 0xc4435c83190d6a 0x7a40f6427f862e 0xa141438b8483db 0x165c3088b4d0dee) (w 0x2a7407581e71676 0x1c5c0d3897f1cae 0x251c42b89610ad2 0x1ae435a869512aa)) (q (w 0x3a9c4d586990c82 0xa6c1c687831326 0x32e237ec27f11a6 0x1d842cb85070c22) (w 0x395c54e80eb03ce 0x64c38b892512fe 0x258449b85690d36 0x1ad44aa8833128e))) (q (q (w 0x1e0c4c989a30d72 0x1bf434a88d3071a 0x1a643c189931d4e 0x9fc469829b071a) (w 0x251c39089768d6b 0x9fc35a86950dfb 0x1ad434a88b08d6b 0x251a35ac27f0632)) (q (w 0x1ae413f8e250d2a 0x148c26e855e92b3 0x122c32e848292cb 0xd8c4ac8b288cbb) (w 0x239a35ac27f0d6a 0xc4435a89598d2a 0x2d544b046b584fe 0x26043c189931d4e))))) (q (q (q (q (w 0x20cc42b888706c2 0x256446986951162 0x1bb418c831104fe 0x221e35a85490e4a) (w 0x1a544eec69912a9 0x221e13f888713fb 0x221c32086951239 0x2552443c6b504fe)) (q (w 0x23b64a3892511da 0x24762f785b10c8d 0x165c2ca804b0411 0x2b0633a8a709503) (w 0x2dc19081590289 0x3e1a0a2c6e702f2 0x137c36384611b36 0x2d2e491817988da))) (q (q (w 0xd8c1c98f0f0c91 0x24b446b8613053e 0x1a8c50b89330ffe 0x11847c38e290d42) (w 0x1b8c2f684431c3e 0x2e1626f8db88c93 0x55c1a982cf0259 0x3e1c28d83210afe)) (q (w 0xf5c1ee83df0dce 0x514250849f0cea 0x1b1c1fc84711cd6 0x6ac2ae8461170a) (w 0x19220a2c4df0ac2 0x24d20abc463031e 0x15843638157028a 0x137c346801f0aba)))) (q (q (q (w 0x17444e38352828b 0x146c7c386e71696 0x118436384df07f2 0x1e242da84c682af) (w 0xf7e6898395113e 0x1ff40c78353053e 0x5640ab833110de 0x110c2b084cb0642)) (q (w 0x51423181791242 0x11841fc851b1f0e 0x1b8c2f686e70aba 0x22ea0abc6c709be) (w 0xa7c1ef81598d1e 0x55c33b8e291696 0x1b8c7c383310bda 0x15840c786c70dce))) (q (q (w 0x248443787fd0886 0x1574230846302f2 0x22f20a2c14509be 0x1e920abc8bb003e) (w 0x12720bcc205003e 0x14941e843df8782 0x131e21b866c87a3 0xe7a1efc52507bd)) (q (w 0x34346ba851b99ea 0x1abc22683c107be 0x149469846498a4a 0xe6c5cf87b6938f) (w 0x5c0068cd71ada 0x1abc54a4b4b8026 0x32b400f88fa970b 0x1274340859e976f)))))) (q (q (q (q (q (w 0x1a0424e459f8d56 0x2eaa5e7c57f1e6a 0x147c0a24bab8d4e 0x152e353854a9847) (w 0x30f20acc68d02b1 0x13042a14c2d8ce6 0x1cc261ec49f0946 0x1652398c6a70a4e)) (q (w 0x310634f85690b72 0x122c24384bb0a05 0x329e03587f69937 0x19c3f780f30fc1) (w 0x4c40958d6f00d6 0x253c025896e9977 0x349e3428de2929f 0x34c633c86850939))) (q (q (w 0x352e1ce839f0939 0x1a2c3d283a90f45 0x12bc3d24d678d1a 0x235c00f88d49b1b) (w 0x30ee2238c3a9b67 0xb626dcc7210819 0xb1c19883431412 0x39062e88c7c9c13)) (q (w 0x396e5a486a3163a 0x10bc59682b10121 0x222c59c81af07ea 0x1bfc23881810a86) (w 0x26dc6aa81fb0f92 0x28d406c881304da 0x40c1808ba115d6 0x222e35183110572)))) (q (q (q (w 0x222c57083731575 0x21bc48a810315d6 0x396c15c83110d46 0x1e947028c7a9117) (w 0x1c3c57d892501ea 0xb8c570840d10de 0x2bae15c83110d46 0x246a596c6411601)) (q (w 0x2cb44908bb31a22 0x2d7444f818f06ce 0x3d442287a5039e 0x249c55d850f01f6) (w 0x3724171833115d6 0xae4188886f05b6 0x2c744458e5b122e 0x174448c4abb8d46))) (q (q (w 0x2bae580850f1a82 0x2bac493870f1c81 0xd640f382071236 0x204c07f86ef0602) (w 0x1a8c2068b1d1576 0x396c48b82b90622 0x31dc3c1488b9116 0x2bae19d8d209577)) (q (w 0x2462580c5b90afd 0xcf46904b2d8d32 0x2ece1888df29743 0x347a63bc33d0719) (w 0x13245964d1f8536 0x245a445c88b1176 0x166a690c01f040a 0xf1c6f9c1b9037a))))) (q (q (q (q (w 0x328a720c8730d56 0x220a72dc5370a62 0x1aac0d983e9136e 0x8140ab4883878e) (w 0x172c6fd49b7917a 0x222430987d69bf7 0x39de34a87dc9cd7 0x2c00886a1163a)) (q (w 0x175c6488891002a 0x2c00a86130f62 0x1a544484e8b8022 0x1e8a74bc9d91d2b) (w 0x3a5c2e88e9b8d32 0x2c00a83170fba 0x92476f4ecd8022 0x3b4612a81b70376))) (q (q (w 0x3b3442d88911cee 0x4400580151cef 0x547568e9a9d9b 0x1f5a76ec0110016) (w 0xc641888a9b1d16 0x6f4008800b002a 0x2f9c6a98e6a9d17 0x39ae008800b002a)) (q (w 0x39ac7688edd0fb9 0x5476688951d16 0x39ae35080110016 0x3ab4745c6910f45) (w 0x3b36008800b002a 0x1f5c1b1821b1d4d 0xc443cc8a9b0fa6 0x540de8ecd0632)))) (q (q (q (w 0x86e73580110016 0x174464889991111 0x1eec3f5859910f6 0x1f5c753877b0efe) (w 0xc443e98a9b06c6 0x1a846ea8799037a 0x3b3600a80110016 0x89c3c689f519a9)) (q (w 0x16640f7829b0f7a 0x1e8c3eb888906c6 0x3ab45f38d530fa6 0x37543cc8ecd0faa) (w 0x5444a821b1122 0x39ac35080110016 0x89e2e88e968437 0x86a3eac7151409))) (q (q (w 0x4400580151cee 0x3cf403482b28437 0x6dc00882490476 0xe12124c24f0372) (w 0xc444b58eb91c5e 0x2c00a87d30d46 0x95612a824f0022 0xb6c768801f1025)) (q (w 0x6dc00881bb062e 0x1f720ddc21b10e6 0x4444681bb0d32 0x3a5210dc0150016) (w 0x21ec2e5857d0bf6 0x1f740de81b70436 0x2c008888d0376 0x177412441b7802a))))))) (q (q (q (q (q (w 0xb842c2821b8632 0x6dc44686ed04aa 0x1e640a88ea68493 0x1bb412a83630492) (w 0x222400a800b0022 0x21ea0a8c88d036e 0x1dec3968add044e 0x1f740a887a91d4e)) (q (w 0x540f7888d0376 0x6dc44480110016 0x1a743878f78844f 0x89c1ac8e950493) (w 0x1ea42c281b7049e 0x22340dd87dd02a2 0x89e008800b002a 0xb84113821b10b9))) (q (q (w 0x86e4468585036e 0x3a54113c31110b5 0x5443d4821b0fa6 0x4444681bb0fba) (w 0x42a0a8c0150016 0x6e470f85c50e1e 0x224434f824f037a 0x6dc0a8887f0d2a)) (q (w 0x5444681bb0fba 0x35f20a8c0110016 0x149c5d541b78bf6 0x6f634587a28377) (w 0x440bc86891121 0x86e0a8800b002a 0x1a3c4308d67170d 0x543e687a508d6)))) (q (q (q (w 0x86c34680110016 0x18142c0400b82a2 0x1b143888b7c8023 0x86e309890482a3) (w 0xe62c480390b0d 0x1582127c4ed0915 0x1a8424e425589ba 0x1dee07e8a628567)) (q (w 0x23d438e84631f11 0xfdc1fe84030d1a 0x2c1cd8ecb0f4a 0x6546a887e109e6) (w 0x100c3bd88430326 0x2c1fb83fd073a 0x21ee2938d4a8f47 0xacc43fc6891215))) (q (q (w 0x1e9c005839f073a 0x1a8443f42b38f46 0x40c79987d290ff 0x1ea443f84a301d6) (w 0x1e9c15985070a4e 0x2c1cf839d0f46 0xe7c1ce84a28567 0x39a46c647a38016)) (q (w 0x1a8448586890f4e 0x6746a88a7d0f46 0x100c1598d4f032e 0x123400583f707fa) (w 0x1f4c1b187a88567 0x21ea3d1c6af0d4e 0x276243dc6a70016 0x12bc48548898bba))))) (q (q (q (w 0xa6c3cc8889112b 0x21ec6a782b30726 0x2c20183f707fa 0x6419d87dc92d7) (w 0x1e94531ce69171a 0xacc1c7839b12d6 0xba43e9496b8016 0x128c42d80eb05de)) (q (w 0xe7c1ce83a10d0e 0x264c36286a70016 0x353c44a896b0f06 0x100c1fb83fd10f6) (w 0x1a3c3ee42ef8016 0xe7c1cd84871026 0x121a44ac7a50016 0x1c3c51a84a30232))) (q (w 0xbbc3d2889511ea 0xff41ce839b0806 0x1a9c005839f07ee 0xe7c1ce8a9485df) (w 0x44ac6a70016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,968375085626007700),(2,1769950938648330244),(4,963870386419851397),(5,163),(6,119860593524869),(8,9335083949870273822884),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,16979255381),(19,68916926115772029073621128),(20,98967322140813),(28,108210888628098510292172878),(29,1491011),(41,81073589989720068),(43,6383334645262242160775),(47,125909182636167),(49,959381083127947397),(57,3166850113202627106908418604445470220431294481),(58,226503556562992),(60,4685981958111746514999),(67,389300641935207681905832873525591345864708),(68,9372081014208897974367),(72,4422080338314117699579800034803847),(74,9408879922918536241297),(76,8191286701821508419719),(80,633902075796053850299794063534),(83,62870046294216368882516103),(88,7342691439533838475398),(89,837771247731761301),(94,125908847075476),(95,117661972979867),(96,9113637413006729183379),(99,9371648620261259255829),(100,140754200223925),(104,968373436358566035),(118,1396163717401862163),(120,77682671222023288881840157),(130,9150409306713055330424),(133,628947897750361596845895303334),(134,999917328669073543),(139,67),(153,572013783833567273),(154,959367887847751827),(159,3837386676580274069542),(160,9224371956933029240979),(161,75566055071195379099197599),(162,1153060607929073883),(163,125908847075509),(165,116010960257179),(168,1148557009375502524),(169,1139543212245655728),(170,132506654990502),(171,1139528367697461300),(172,14228553849),(175,16712007863),(179,1040433780048076967),(182,626465669482842570164756783236),(188,9334710100518767632471),(189,77682818922115706626941076),(190,139104932995303),(193,9445872500154771439775),(194,123709689569413),(196,8191345248616664244371),(198,549711270910478344306795102350),(209,626464157218677831915835392145),(216,9335097462319832539309),(217,15503909011),(218,139104395993245),(219,1139543212379906212),(221,1148557009174143191),(222,1026900988382969977),(224,1008928926440464542),(228,8265145769249180598430),(233,1044962122512638121),(238,810742502202318980),(239,76170591758968490734878868),(240,1026915284316102788),(241,1026919682362613892),(242,1026919682631049348),(246,2150098843603716459575852614696964),(254,7181353014),(258,139102516093015),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981128999046),(264,1035927981531652230),(266,1153061707440578720),(269,4685981958111477760031),(272,959367336615452819),(274,7859141737249454235781),(275,140204713124023),(276,76170591772482038597779605),(277,63475357754257671850197139),(280,1400681610680434729),(281,9335137996365679403184),(289,140754199969975),(290,1751958533056086060),(292,77078356174462170967818414),(294,139653278580789),(295,1013427027301343380),(297,1441205211233591313),(298,9445746397715938058400),(299,887310292400373893),(300,102266259734690),(302,128452353101016640017170444),(305,1121523316177625223),(306,9445872477612233072813),(310,122060220457095),(313,110628150043578852197384247),(319,9482761497894420971572),(321,122060220211335),(326,1441221702901375008),(330,1441176622521909277),(345,968354193227153441),(346,131953274978448),(347,1144037465621446814),(354,837769598330101906),(357,1153054010859307153),(369,9076626847213796098183),(370,1445689568937689110),(375,631425892526392116410695163966),(379,9445881516150992003248),(380,8781695141208258961583),(381,855785096552431766),(385,9076653869361651949718),(394,1121522216397611177),(398,1878035133500973082),(405,1108003719927685270),(406,1720444884228038711),(407,5071174397523272421231499501068471),(420,1139514621251829917),(421,6789217066326523355284),(424,628940642682585683704784609415),(426,1135011022027194523),(434,125359358943328),(437,172884213875445638383925584918761343156265),(439,14093884489946221633567),(440,860288145685758111),(441,1148522920622260386),(445,9408965508355497320607),(446,9408965512752537133215),(448,7748447747163028619411),(449,139650796011678),(451,140204444491960),(456,11806488197315359408159),(459,122060220833975),(460,120960709206173),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(475,1026937276964839556),(479,1468220762757849094),(488,1153045214430683343),(490,1035945575865442438),(495,1108009217821393103),(505,435580207154399965940830382027568541188128),(507,923326993851793540),(509,311994441502579288907440308268),(510,932334193106534532),(512,279808000370424893023302664236),(513,986377388634980484),(514,76170591758968490735272132),(515,119860593524899),(516,13429788191944442781740),(517,13429788191944442880044),(518,140754199961781),(519,1076480171736342663),(522,9445872513899808006341),(524,108313439338637),(526,1148557009375518910),(527,138554573168781),(531,34156213174255431560069158),(532,13577312604388730724400),(533,13208332683068297371689),(548,106389051217826614702506001),(571,981902380739747986),(573,4685981954810124247071),(586,130869725246509817381969958),(591,122060220711062),(594,140202162249863),(595,70126220933327874010955926),(603,1878052727834763290),(611,77380144848943670346965168),(612,16711983287),(619,17614238568165740544017971682778382365),(640,1135030266232471708),(642,959375034069352613),(645,119688342092277903713206338),(649,1144034165945630846),(651,38387564200826135596228630),(653,70125483000505182580785286),(663,1067480668794552456),(671,9335047913926496256052),(672,1071984270166769830),(674,125906229469331),(675,9482766001497202925749),(677,1148541614467727558),(682,631425893486010170043717296290),(683,9335137994716412084412),(685,13577312605488242360361),(693,9482765981703577469109),(709,9445881522749269713084),(710,1121522214585303173),(711,176480139984958),(713,9187550532977523703905),(716,13208364209366676987945),(718,1148557009912176828),(719,8781690632659889864870),(722,125359358738485),(727,1148554809748234424),(734,127008962322565),(739,945851176566060885467527635054),(752,279807395833728110513388732462),(754,1040453574143418518),(755,314468205850073573737623715848),(756,117110337618053),(757,8191250673024489439367),(764,1139543212245418148),(772,4807505549463016331527576549130372),(773,1080994217999302828),(774,1135039063399170220),(775,1135037413527748780),(778,13208377720715449393231),(779,13208377720715449131055),(783,314470321470415540720478142508),(784,1067480668995952776),(794,9371905338088497397886),(795,1144046262788341966),(796,1144046262788341934),(797,1080995317645164718),(798,1144046262788145326),(799,1144045712428351662),(804,8560302678328783331490),(812,633902378470289132129839653026),(813,8412544059460740628628),(814,70126147137343280272277672),(820,720658413684662405),(824,1148554809681158351),(857,4685981958109129048112),(858,9482761497894420971616),(859,1441214007326769193),(862,1121523864859746468),(870,9408969982265559056532),(872,1144052860663316666),(875,126459139006566),(878,636377653311096785366848798888),(887,1121500773102297223),(888,8215321714056394086118746592215106),(892,8560320698774472654984),(893,5213210682546026171505261765771396),(894,9482761497890326970464),(900,1153061708313116862),(901,7896021713497137275014),(917,76775866172376166591283348),(918,3481897),(919,3383583),(920,1148557008301646014),(921,9076816018191838306482),(922,1823994134176776196),(923,959370087072440498),(924,188574767759422),(925,1044961022799683748),(926,34156139369251541321482288),(927,227053312335910),(928,1148557009912447198),(929,8892344050210917433480),(930,9998612718994336612418),(931,3318031),(932,13208945173718607781929),(933,1139534415213011125),(934,16711868585),(935,3547421),(936,3514655),(937,131957436235919),(938,3547423),(939,3252551),(942,3449129),(943,1148555905367113890),(944,1121518367436087446),(945,3547433),(946,3252569),(947,1783483730447679532),(948,1819512527466643500),(949,136904768676024),(950,3318087),(951,8707894651364685815941),(952,3732359553223034108255305516523556),(954,8560320698774741164228),(955,1121531562514907305),(956,3137847),(957,123709488152735),(959,3547447),(960,3318105),(966,3547457),(967,9187586565073077551302),(968,130857387729111),(969,74357830281905344760897734),(970,1148557009912299708),(971,8228216247351033626654),(972,756685010740740136),(973,5172640921855136240223457207820450),(974,77078356138419626764943519),(975,3514711),(976,77380587629366377950445736),(977,9113659926605745651775),(978,954843394345042004),(979,1134987379439861884),(980,1143994578694602878),(983,3514721),(984,1080944183911415920),(986,3416421),(987,1085494518890414276),(988,3449191),(989,3481959),(994,1819524075560099884),(996,101166278246535),(997,3481969),(998,963850593599782998),(1001,819735405523927094),(1002,140204444623032),(1003,1035908187637710950),(1004,1008886589873487968),(1005,3121473),(1006,810728206269186100),(1007,314470926191642825358326612016),(1008,657604719426961424),(1016,1148554810351878313),(1017,636377351706831180215142916232),(1021,100067639189659),(1027,1134987379641188476),(1028,131951059410985),(1033,99515802632276),(1034,69521167673649961752740008),(1038,4685936918815998140457),(1039,77078356138425126470566036),(1045,1108007568553976006),(1046,1139538264443338957),(1051,9482770506747238752480),(1052,132505782591621),(1056,101166412464278),(1057,711649014467035166),(1063,1657461568178036843),(1064,139100503318685),(1069,140204713124024),(1071,9335133490566223274141),(1073,1153060607123661005),(1075,132506655137927),(1076,1148518522441482390),(1077,4685981958110806728735),(1078,9224493560170953719986),(1080,1724912745834659862),(1082,1153045214430617760),(1084,77380587629359780612186300),(1085,9408852905715328663684),(1086,4685981958111276490793),(1087,9113659926605745651837),(1088,13208440776058035019846),(1089,70126220901799928511389858),(1090,4685981961959768399903),(1091,9482761497894420988060),(1092,140204713124009),(1093,136903426236500),(1095,77078319244940828349309135),(1097,1441221703773716511),(1098,9408807852126868914308),(1102,1143996227425083476),(1109,74357498236005667501957255),(1116,9335065928322052685958),(1123,1135008823070654518),(1128,1044961021927227590),(1129,138548934582325),(1136,1148550411634393254),(1141,9408979023553701355727),(1142,76171218578922891765350484),(1143,71335072983970160288530573),(1144,68915560935102388437680265),(1145,1914090321752154150),(1146,1117012568181407864),(1147,8117526758669507674244),(1148,132506520920197),(1149,981901280825409620),(1150,887309742778802308),(1151,1108007568822427798),(1152,1116993323036344440),(1153,170430141227039),(1154,572017632325533727),(1155,8560329705973257527462),(1156,140754603155685),(1157,1116972980930379896),(1159,210560637919254),(1161,124826276857168574034927678),(1166,111225787599531549271654441),(1167,1720444882952609847),(1175,1121526065091354837),(1176,9335083949869669654692),(1184,59847953106111429574983815),(1191,1148550411634647175),(1196,138550679355445),(1197,76775940171038136590073919),(1202,8302021238599640678559),(1203,88517128732700),(1207,1148550411634647206),(1209,9297839136966555172918),(1216,1441184869798633501),(1217,123159665344633),(1218,626473226892776360600414953525),(1219,136905372786872),(1220,314470019239010186554421731369),(1221,69824827285535),(1222,6383316631413488566420),(1223,9076816018191502762162),(1224,1148536116574019782),(1225,3383607),(1226,1720444883153903647),(1227,3416445),(1228,1720444884228038718),(1229,1153061708313116883),(1230,8302039248048467902494),(1231,138003474981012),(1232,9445872506202152935572),(1233,1396163717401862175),(1234,85771571437601),(1235,1148539965200285846),(1236,140202162667679),(1237,3383679),(1238,954846142989500446),(1239,123709488226454),(1240,117112082432133),(1241,117112082702469),(1242,138003004956805),(1243,1139528365549494324),(1244,1148557009912430812),(1245,71334740735372763992096820),(1246,8744711522236567945300),(1247,1153060609405583580),(1248,1013411081899655304),(1249,120960574963893),(1250,140754200363189),(1251,1153045214095073440),(1252,140754199969961),(1253,17181909161),(1254,1139540463332327612),(1255,101165808459909),(1256,1144051210187161712),(1257,1860056470931300383),(1258,1148557009912398008),(1259,101712879058984),(1260,140204713124072),(1261,7932847631706153353351),(1262,138553766936629),(1263,1139543212245663940),(1264,1085493418707820751),(1265,1062975421309026473),(1266,9076843046387410722982),(1267,34155880916661280966967316),(1268,18740564052032768300023828),(1269,14130642861308592652320),(1270,127008023134358),(1271,1108009217821393055),(1272,123709354033357),(1273,1153061709319864508),(1274,175934544527408),(1275,125908847091925),(1276,210015244501047),(1277,140754199945385),(1278,16913301557),(1279,1441185969176043549),(1280,2629943),(1281,7010478906672380297358),(1282,140754200436920),(1283,621503028255454755554388623508),(1284,81919253839900),(1285,1112492474403037332),(1286,120960574922900),(1287,8191070527389791600782),(1288,1139531116677685405),(1289,9335088455119772754089),(1290,140752589545631),(1291,136905774579798),(1292,959359089606295592),(1293,756686656652083240),(1294,9372081033454781391032),(1295,50476822428524566930915369),(1296,136904768676021),(1297,76167787439489185514700852),(1298,16711606441),(1299,1116974629257904180),(1300,1148557008704381135),(1301,950360688592978068),(1302,1134989028035821620),(1303,1143996227424780340),(1304,1080945831702069300),(1305,262470492037476332793191841836),(1306,140754200223928),(1307,1139511872942481555),(1308,959370087072440467),(1309,136905707946153),(1310,968383332164452484),(1311,120960709206164),(1312,9408695262688423854230),(1313,1153060607123431581),(1314,716158662482231432),(1315,77380587588826833404272788),(1316,127557107761288),(1317,3416373),(1318,9445872508950931939516),(1319,135254360342663),(1320,117111746961555),(1321,1085497268072390852),(1322,210560637861920),(1323,1108003719122149526),(1324,9335178524913900683425),(1325,88521222914078),(1326,92914571714612),(1327,631425591586668718407550746814),(1328,17181909175),(1329,626462647500402466617673416765),(1330,3383655),(1331,77380587593335931865440464),(1332,950360688727212182),(1333,9335052421375286984858),(1334,9445872500154973159629),(1335,626467786025566774630070681732),(1336,76171182117838041390874820),(1337,1153061707440586911),(1338,1008908029410410536),(1339,77380144857964063808397509),(1340,1062977070778040533),(1341,4685981958109128949792),(1342,83021986971678),(1343,7932928714643804045462),(1344,609138438975003871658447847592),(1345,1143997327339405366),(1346,170978219360288),(1347,9076816019291618558130),(1348,117111746961556),(1349,87970997764241),(1350,117661971955765),(1351,636377653827592101486417821844),(1352,106389051217826614903808017),(1353,125908377288837),(1354,1108003719927611575),(1355,1121512867863625780),(1356,136901613240372),(1357,9187519004480523124904),(1358,170432825581606),(1359,571990141716185120),(1360,2629929),(1361,623994626029900987564490457236),(1362,1148541614467629239),(1363,1441181021038182429),(1364,1441221706256875551),(1365,9445881522749001547998),(1366,572008833883758630),(1367,101165808402565),(1368,633901471333153050184327495884),(1369,1139514621721690274),(1370,828762948898160788),(1371,77380661380295180246335647),(1372,9335160511064610136211),(1373,176480139853886),(1374,9224480046622017282231),(1375,136354743648341),(1376,76171440408285519812329668),(1377,572010484828921894),(1378,9335160511064878760114),(1379,572010482681298975),(1380,633902378470018916152197423266),(1381,1396163716931960863),(1382,846777897297813668),(1383,1134994527406293116),(1384,1121496924677243028),(1385,13577312605488510992429),(1386,13614134027244725207072),(1387,9482747975546707083364),(1388,1157565308677881968),(1389,1157562001888608368),(1390,10920981453922841731110),(1391,131957302001805),(1392,828761849185280148),(1393,1148541615004549255),(1394,140754200477937),(1395,8117414157133615865989),(1396,1121499673590669476),(1397,572010482547023901),(1398,136904701313193),(1399,9445881522749001547966),(1400,6715317457704702353462),(1401,8560320698775009263749),(1402,66498779238544706425299091),(1403,9371909852130196578344),(1404,9224480046622218576019),(1405,77075810226509984157679766),(1406,77075810226508334890238102),(1407,9408947493956987871391),(1408,9187519006130528878756),(1409,76473745654672370307825840),(1410,1135044007711178792),(1411,140754200363177),(1412,8560316187477793742984),(1413,101165137297441),(1414,170427993604127),(1415,210015244443679),(1416,136905708339369),(1417,1108007568553975958),(1418,1108009767241474203),(1419,101166412464276),(1420,136900540366996),(1421,1441184868859117585),(1422,136905708339381),(1423,76169374120719644240347284),(1424,1720444883154165815),(1425,2287643989510319243286),(1426,616568497283720817802066059390),(1427,1153058409375260853),(1428,139654889193525),(1429,118211795779732),(1430,125358553333813),(1431,1121496924476006559),(1432,574473699875723473220919165060),(1433,1720444884228038750),(1434,2150128559605231334346751075393563),(1435,3137895),(1436,139650795937950),(1437,1121523316177813670),(1438,9076811512392852299974),(1439,127008694296791),(1440,1108003719121903763),(1441,1144014372185038888),(1442,1121522215256899720),(1443,136905708314808),(1444,139104932864183),(1445,557138912068617926374031491174),(1446,1144046262788087982),(1447,66497856833789775383339156),(1448,8855396523266955944048),(1449,1139547610023649464),(1450,9187519006129790566568),(1451,1153061709319733421),(1452,569516195697485668369336287366),(1453,38388006967746293204910118),(1454,828761849185173637),(1455,1153060607928934560),(1456,38387564205356127059689510),(1457,64382089111547529435299997),(1458,9445818456959444705440),(1459,1139534415078768788),(1460,9445818456958974943392),(1461,136904701681848),(1462,594282856124500891624589729940),(1463,1139511872942538909),(1464,8523251547150365376687),(1465,1612398074985766950),(1466,1148557009912316094),(1467,138552693194873),(1468,16913170553),(1469,105014636109975),(1471,631425893781140035533712720034),(1472,8855473099851636269140),(1473,9076843046387410083975),(1474,118211594469559),(1475,117112082825397),(1476,1022420481855627428),(1477,1022418282630906004),(1478,118211795779765),(1479,1013430327111630998),(1480,1148541614467629206),(1481,8523224525002509566087),(1482,1144019321397559454),(1483,348491517940605776222563223910101816721542),(1484,1135011021691650204),(1485,8449437547608159715461),(1486,9076874545743393079471),(1487,8043748802220791185540),(1488,572025878662783007),(1489,1445725306757038142),(1490,314470925933343354736590848032),(1491,77380587633858430155210914),(1492,8523251547150365401238),(1494,1044962121102721159),(1495,1148541614467727510),(1496,9371954918370355814558),(1497,16712081591),(1498,314470925933311828438882189343),(1499,9335034403677772824780),(1500,1720444882482814999),(1501,9482639885311252005000),(1502,1724912746170286112),(1503,76775866302980555785126047),(1504,66497856797758229383905413),(1505,1396185710385881129),(1506,9298239956233342033961),(1507,77380587633869427754893516),(1508,1153058408100176040),(1509,1121496923267842196),(1510,1085495068914893005),(1511,70126147146351579172995236),(1512,959382179284066437),(1513,1040457421964214408),(1514,4685864840878377664543),(1515,1135007172124975158),(1516,140200014946463),(1517,572004984653348895),(1518,123709689569415),(1519,1720444882482872351),(1520,125355601207437),(1521,140754200363223),(1522,136905372737720),(1523,16711999672),(1524,127008023134391),(1525,77380587588826834210037908),(1526,574473093789347041394067308676),(1527,1026940575633997924),(1528,9408979012556504359090),(1529,76473118415829319271751849),(1530,959359089606967336),(1531,127557309087889),(1532,125358553636948),(1533,15302557817),(1534,127557309087879),(1535,8855473082259450224692),(1536,139650191056927),(1537,8560113498003617153156),(1538,6789217068525546537093),(1539,9076838540038265708710),(1540,8855464075059792781364),(1541,98966516506685),(1542,1144032512986611838),(1543,16913301625),(1544,9445818456959444811983),(1545,7859209291242790887558),(1546,7859263343234412232836),(1547,66498779337645340180627590),(1548,1148541614467752086),(1549,15302295673),(1550,1396163716931960851),(1551,824257697989820468),(1552,9445872506201682968733),(1553,1153060607929049303),(1554,11843278096073809510436),(1555,7047444454062500708488),(1556,846777897163571333),(1557,828761847977091205),(1558,138003139313814),(1559,279253416688222230),(1560,136349240860792),(1561,968375087102427283),(1562,77078245444448234050519202),(1563,14093884489946423287870),(1564,1720444883154198590),(1565,111225344864159682825822285),(1566,628947897159989211547749826710),(1567,1441214007192395808),(1568,1121527164602982598),(1569,8117526748224013197460),(1570,1117018059497611305),(1571,9445881522746920779935),(1572,571990141716267030),(1573,1080994217999442092),(1574,77078171589914098054824056),(1575,8855473082259047522356),(1576,13208337187766832390185),(1577,14093884489946423025695),(1578,279256165937053718),(1579,936862535100989575),(1580,990909030104211613),(1581,1139527817807437981),(1582,5172564160201938812958670295548046),(1583,140202162667727),(1584,139102516822221),(1585,990909030104211589),(1586,9150589481488032718968),(1587,614092616356500735821922615416),(1588,11437553330685045162015),(1589,886440029462144621684601004136),(1590,1139543211977121952),(1591,227057674412070),(1592,9335178533710396661980),(1593,122060220391559),(1594,140754200355045),(1595,1441220604396478512),(1596,194072325898302),(1597,125358553669716),(1598,138553767657556),(1599,68916594074382001775976583),(1600,1108003719927292039),(1601,968387732626989206),(1602,9408965508355497582782),(1603,127008492937429),(1604,9408979023553701462238),(1605,1139542110049312935),(1606,9298163434072474353694),(1607,389327891109150983242244042177918649106438),(1608,1139547611097530583),(1609,1139536614907371733),(1610,1148550411634622679),(1611,64381498707634834069553192),(1612,108312969494662),(1613,76170591736445543856177300),(1614,9482747966750479745108),(1615,125908511531156),(1616,8523395679379461947524),(1617,981897982156111924),(1618,631425893485965129097560735903),(1619,98965240840208),(1620,8892375605650314944687),(1621,1148557009375109293),(1622,981902380337037398),(1623,31434358922440823179313160),(1624,1117025212765765648),(1625,9371954918371362455710),(1626,118211594346631),(1627,210560637960224),(1628,4685968442362444513312),(1629,828750302298750992),(1630,5152341173534926836467689682354326),(1631,31133566412661804285370376),(1632,886432171444096440866301599782),(1633,1044962121573073032),(1634,1117025213370474616),(1635,1860096054491144230),(1636,9445872508951535780027),(1637,1139547611097137321),(1638,633902378211985201893505482950),(1639,2941239),(1640,122408425186410819356295234),(1641,1148557009912430780),(1643,1080983771162443888),(1644,176475777458198),(1645,139104932995241),(1646,118211795656837),(1647,127008492937366),(1648,1108003719927685279),(1649,1044949476047986823),(1650,810735354235617332),(1651,227057674731575),(1652,609136625549358428175966994566),(1653,1085495066833854599),(1654,72544109475056877080543368),(1655,1148557009375502556),(1656,1044957722989609096),(1657,15436906723),(1658,127557309087877),(1659,8560316187478465282246),(1660,4685896367175750778912),(1661,4685909895566818934815),(1662,31132127499066211769253910),(1663,959382182505652371),(1664,981897982156128310),(1665,1080995317645164735),(1666,572010483016794143),(1667,2029358041783033126934),(1668,1139547611433074913),(1669,1144052860663341242),(1670,122060220588167),(1671,1144046262788145329),(1672,16711999671),(1673,1139536611954204834),(1674,12987449133546267705376),(1675,8412679160296561352741),(1676,9445881522748665798861),(1677,9150598471093557911672),(1678,111225861386504545709457449),(1679,38387564232372773464571935),(1680,1139533859148005463),(1681,1135026966690889852),(1682,140204444623080),(1683,117111747141780),(1684,1144046262788169902),(1685,170431214968879),(1686,140202431144134),(1687,77380587588826833874542796),(1688,122060220711091),(1689,1153045213557817503),(1690,1044962121103302792),(1691,1139547611433017528),(1692,101167217770629),(1693,1135030815786934396),(1694,756692158707171368),(1695,9335178533710866424028),(1696,38387564200851427920691238),(1697,1139534415078654100),(1698,77380587629359780612186260),(1699,5192923331761425261500518847054021),(1700,136905774579814),(1701,74357129229031411410845828),(1702,1108007568553951415),(1703,1008926177124515936),(1705,1139547611433148600),(1706,968375087236456583),(1707,13577312604388730871825),(1708,950348591616041092),(1709,9076847541189870796937),(1710,828750303037816967),(1711,101165741252743),(1712,14093884491596093440062),(1713,14093884491596093464607),(1714,101165002055689),(1716,7637744759774295195784),(1717,1049447026616762533),(1718,1035947774888738918),(1719,101165808386183),(1720,5132066198220934963634023593050280),(1721,72846230123373860933148820),(1722,122060220588179),(1723,68915560935102388437680260),(1724,8892375604550803300525),(1725,756691059061342248),(1726,1085497268072390820),(1727,995408230879887496),(1728,959382183109771397),(1729,6789122481387224572037),(1730,1062977070912282820),(1731,1121526065091354820),(1732,6752265023136403062824),(1733,1108003720128938134),(1735,7859128219301800099880),(1736,609136019573626447386241253544),(1737,1121527164602982497),(1738,120960709206212),(1739,8744747577974843482260),(1740,1107986125795221654),(1741,125908847075538),(1742,122060220252295),(1743,65894242622850078675615876),(1744,197370860912702),(1745,103915929854108),(1746,1153054010859307168),(1747,1031427681043259561),(1748,9224480049372071608498),(1749,1139527814586032285),(1750,120960574963845),(1751,170434436251703),(1752,1441205211233746973),(1753,1139528367697477686),(1754,1441185968370745361),(1755,87421241950353),(1756,1121528813467394229),(1757,7268863942938726662278),(1758,1071984270166909094),(1759,120960709206197),(1760,8560329705974398263431),(1761,1044961022799282309),(1762,4685981953160856805408),(1763,9445746397716004937877),(1764,1121499673456427156),(1765,1153054010859307228),(1766,139102516387973),(1767,120960574529669),(1768,1139543212245557396),(1769,9335047913926496157736),(1770,16712122537),(1771,15369674899),(1772,1108018014988288207),(1773,1148545463832297679),(1774,1031427680908943508),(1775,77380661420846272550281435),(1776,140202162692255),(1777,117112082899092),(1778,120960574455955),(1779,1040449725517054102),(1780,9445881516150522241214),(1781,6491002498155510675580671098167313),(1782,936857587298934929),(1783,136905708413112),(1784,9150404814658904178836),(1785,1108013067185733795),(1786,1031438677165801605),(1787,125908377288852),(1788,117110136447136),(1789,616566985794377865346520776836),(1790,101166412382356),(1791,1121523315238346888),(1792,1135039063399170237),(1793,17114800369),(1794,125906363785349),(1795,1044962121572974728),(1796,6789217068522593222717),(1797,9335178530960543547549),(1798,4611933745546501816351),(1799,9076748448252428738710),(1800,87970997764229),(1801,1044961022799421573),(1802,70126147096801536703266948),(1803,1085493417432424617),(1804,1013427027905642644),(1805,968387732627292295),(1806,1121518367436087431),(1807,17181909223),(1808,1085495068646211720),(1809,990909029164556421),(1810,140204444549345),(1811,1139534415078768836),(1812,140754200477925),(1813,140754603155688),(1814,1108007568553951367),(1816,981897982156013608),(1817,71335183677961894102401192),(1818,1085468676608802961),(1819,101165808402567),(1820,1080994217999245484),(1821,122060220784775),(1822,1441205210763886623),(1823,1148522919883980959),(1824,127558852304982),(1825,5152341178370962201361577613508743),(1826,118209647952019),(1827,101167351988359),(1828,1121528813937500375),(1829,959367887847833764),(1830,9335137996365948010660),(1831,127008023158934),(1832,270246216292605974),(1833,139102651064525),(1834,16711999669),(1835,170432825581590),(1836,391846156621307933),(1837,9408843898519966613556),(1838,1139547611097137335),(1839,633902378359595187678180262094),(1840,633902378359608698477062373582),(1841,86871083065377),(1842,959366236768223379),(1843,139102516822173),(1844,139102651064477),(1846,14765695109),(1847,120410818699412),(1848,1044962120297414791),(1849,87970997764231),(1850,77380144857966262831538351),(1852,123709488226439),(1853,125908376780947),(1854,1031448573777354916),(1855,756690507694317608),(1856,999917328065110165),(1857,87970862522377),(1858,77380661434346622716108958),(1859,1144034166146474110),(1860,1153061706366836926),(1861,1026900988382969981),(1862,8117526774614708363397),(1863,101167217795220),(1864,114362498449541),(1865,716158662347915399),(1868,623994323909329235073576706212),(1869,1026900988382969909),(1870,88521356574736),(1871,88512699531280),(1872,959370087072440480),(1873,101165808377992),(1874,828755250907349137),(1875,1396172513494884393),(1876,52896740328292604724740232),(1877,1008892638194090080),(1878,136904567349432),(1879,140754200338616),(1880,1085469776657326242),(1881,89464975227449398050234376),(1882,92368641335345),(1883,959367886438203525),(1885,68010268698575905854128144),(1886,77380661420849020725223623),(1887,968391030222250120),(1888,633902378359595182179548192902),(1889,4685909891718528237599),(1890,60150036978055297937506438),(1891,8412674664949647474820),(1892,127008962683044),(1895,1035945575865442455),(1897,9371648620262064889941),(1898,111225344837137533896097839),(1899,122060220711071),(1900,1842030525804879918),(1901,4888516330822665503396764843049092),(1904,1112492474403037348),(1905,1720444884227702831),(1906,8302039248048468779060),(1907,1013411083510341780),(1908,623994324093648022934819766405),(1909,9187491959238963527804),(1910,57732997103667068974366868),(1911,9335097462319832473769),(1912,1116980128896811128),(1913,74357830281905344559308966),(1914,72846340749790159054110855),(1915,9445818456959310102673),(1916,77380144848943670346776751),(1918,1540340480276619286),(1919,139104932913377),(1920,132506520756388),(1921,1121528813937500344),(1922,136905372737705),(1923,1135000024628928636),(1924,6789217066326187851933),(1925,9335169515514951745656),(1926,89464680079540369936924708),(1928,5172640921855542095617425226956956),(1929,9076843046387410321519),(1930,77682819007702244307476644),(1931,1445725305213214751),(1932,860289795288826018),(1933,1013431426018943123),(1934,122113314206249756458745885),(1935,1139534415614607388),(1936,1819512527667970077),(1937,8892168410377017901201),(1938,1139527816062607517),(1939,8265145769249046364316),(1940,9335065932723052249140),(1942,8560325195776425787526),(1943,42374213577184149730500987348122329238),(1944,129757741392005),(1946,1112516666678870180),(1947,1144001726661034110),(1948,609126650177158998776142250116),(1949,1035927981732978822),(1950,574473698252265855907775185030),(1951,13577744987886713684072),(1952,9445818456959310471328),(1953,42540427871886548447778810661801558068),(1954,9076626847213796245651),(1955,111225344864159682556985361),(1956,1441214009675595793),(1957,9335169517714511872120),(1958,1071984270166507655),(1959,1008923424519667808),(1960,851279296895164548),(1961,14093884491596093440031),(1962,314470925933343354736590716945),(1963,247727118644125718),(1964,16711999657),(1965,9445881522749001294014),(1966,120960574963859),(1967,139102919499972),(1969,77380144848956864553672879),(1970,74357498236005667501695111),(1971,139653278580857),(1972,8855247895680609230900),(1973,8560316187473632854087),(1974,1860056472676524126),(1975,819740898182479925),(1976,1139547610023633080),(1977,76473745681695617137934504),(1978,71335183677961894102442152),(1979,1153058409911550006),(1981,594274089346039146732810502280),(1982,1121496923267915912),(1983,9445872513899338244253),(1984,77077249176143169047486504),(1985,1044961022799061125),(1986,616563357282479176532825481270),(1987,77380587633869427754893521),(1988,1153045214430625949),(1989,860291444757594268),(1990,76473745582598280105418804),(1991,105015575683230),(1992,9408884439714383716527),(1993,633901773859769369819922989224),(1994,15532626910815719833636),(1996,71633024271780577488011302),(1998,68010121075103512023670824),(2000,139650057355349),(2002,1144051210187161700),(2003,14093884491596093382687),(2005,125908377272489),(2006,127557309071505),(2008,1044962121035686024),(2009,65894242622850079749456006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752717 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f744b5c33d18a9 0x128c3d280eb171a 0xe6c44a87d3095e 0x1a9c159839f073a) (w 0xfdc1fe887b1a9e 0xbbc3d3800b0806 0x103415c86fa90f7 0x1e6414d8c2e8df7)) (q (w 0x1f7437d87d31baa 0xe7425180eb0d2a 0x1e9c35382b3073e 0xff443d88f505de) (w 0xbbe00583f70806 0xd84421853b1a95 0xbbe177800b0d4e 0x1f4a37dc2b917e1))) (q (q (w 0xe7c1ce82ef152a 0x1e92177c00b0d4e 0x118c6f6487b8d1a 0xa7c14d87e10f32) (w 0xe6c67387830726 0x1ea4159800b073a 0x40c2a187d305de 0xe7c1ce84a301fa)) (q (w 0x2c20183fd05de 0x298c43d45438a0e 0x1f863f5878d071e 0x242c3eb87a71ac2) (w 0x150c35086ab10fe 0x1ea4159839b0a0e 0xcb22a1c00b05de 0xe6c34487a70fc2)))) (q (q (q (w 0xbbc3d4800b0566 0xacc35088f48567 0x1abc35587d30fae 0xff41fb85431a96) (w 0x128a159c00b0806 0xacc3d1836714fa 0xe7c1ce82ef0f52 0x18f2159c48d0016)) (q (w 0xbbe2cd85950502 0x29c22a1c5c519d1 0x389c5db47a38ba2 0xe7c1cd86950f4e) (w 0x100c1fb83fd0566 0xa7432647d78016 0x1a543d347e18896 0x2fbc2e88a6e90f7))) (q (q (w 0xe8434a87a70d32 0xff410982c70736 0x21fe005840307ee 0x353c43f84ad1215) (w 0x100c1598cad0fae 0x1f5e00583f707fa 0x2c1cf839b0905 0xfb4036846890ff)) (q (w 0x5e4114406d87d2 0x190403685dd1216 0xacc656839d0736 0x2c1fb83fd0806) (w 0x1b643f87d70f32 0x121c0368e2710f5 0x1b6005839f0736 0x32b20bcc06f07d9))))) (q (q (q (q (w 0xff420182b30956 0x1b43d2800b07ee 0x23d42ee817880db 0xe6c3eb879900da) (w 0xfdc1fe8403073a 0x2e1c3d2406d8016 0x32b403687dd0956 0xff41fb839f0566)) (q (w 0x5e600584030736 0x5e447a87a31d15 0x19041d0839b0da6 0x2c20183f707fa) (w 0x8a634f854282f3 0x5e43d38b87176d 0x100c159839f0736 0x1f7400583f707fa))) (q (q (w 0x99c5a7406d80da 0x38b20bccd970b02 0x6545ed45438a3e 0x7c349897a8faf) (w 0x21fe389814490f7 0x1dd61f4877514e1 0xe8244ac0df090d 0x128471680f71526)) (q (w 0x1f32531c6810cea 0x1f32537c0cd01ba 0x1f32549c0f501fe 0x1f3254ac06100aa) (w 0x1b25a7c05b00ca 0x5c5beccd7001a 0x14845d5c45717ba 0x1c5c2b088750ace)))) (q (q (q (w 0x29e02c80a697e3 0x265e3c289970da9 0x1b5636a87db187d 0x1f6e2e283c319ed) (w 0x1d8258dc19f1635 0x35145f54cd581fa 0x105c6a386ba99af 0x122c4d086770cfa)) (q (w 0x1b6416c49a1890a 0x17742a346d98cfe 0xadc2204cf793f6 0x4b46068f370086) (w 0xf9427180130c72 0x349c72a83e307b2 0x9ac57086e91b76 0x35ac0188247069a))) (q (q (w 0x1b6438d854702f6 0xc5c7b88cf71792 0x151e2ac872482f7 0x1a1436089c30bae) (w 0xc5c75087371416 0x37ba31ccbc902f6 0x156424387250cee 0xc5c6bb8b5d0062)) (q (w 0x18e41668bc902f6 0x172c2a38d6e8db3 0x19dc23786c10f52 0xc5c36c81db1bee) (w 0x1b022a3cbc902f6 0x121424586771ad6 0xc5c31c82670a8e 0x94402382108a8f)))))) (q (q (q (q (q (w 0x1c941ab81af1c6a 0x37f42ac81651e6e 0x19dc50589c3162e 0x2bb458386c102be) (w 0x73c0e585dd062e 0x249c517817b0a8e 0xf343c9417b919e 0x151e04680a88423)) (q (w 0x91c12f826b0141 0x97e5058dee8143 0x30fa31cc56d1f49 0x1b6639683430f12) (w 0x78a0bdc17b12f9 0x2b6a3c9c0310aee 0xc47114cf7987e 0x352e1d48e149a8f))) (q (q (w 0x292050c5cb0141 0x27c0294d518866 0x156a029c549035e 0x203c0f7844b04e6) (w 0x14c07d81a511d2 0x31401a80050f86 0x1f2c1648219043e 0x1e244c98a4b0eba)) (q (w 0x33dc3c187850f0e 0x20d4006833b0846 0x1c9436984f909ea 0x152448886410536) (w 0x16844e8818f0036 0x19dc23686c10d7e 0x351c2438131025a 0x6fc06f80230062)))) (q (q (q (w 0xd66a58df6800b 0x78a029c56d1f4a 0xb1c45980050c72 0x1b0433a8a78813f) (w 0x78c0ee826b013e 0x1616388b3000a 0xcec4bf8c211069 0x30c029409f867a)) (q (w 0x78c0df80538592 0x7741358267013e 0xa6c786409f858e 0x1cb40508979018b) (w 0x258c0f7809f0ee6 0x78c45981bf18ea 0x14a04fc2c703ba 0x6840b84053858e))) (q (q (w 0xcec41a84f901b6 0x264c586885900a6 0x8643ad87591496 0x25e4392829b0b56) (w 0x2b6a029c8b303de 0x14c32080a18d2a 0x14cc47f40538a92 0x14c497896284e7)) (q (w 0x9ac1338269013e 0xb1c0df81e303ba 0x14e002831111d2 0x20e4743841108d1) (w 0xfb479683f10786 0x11b400385490d72 0x78e06f848708d6 0x78c35d86991f49))))) (q (q (q (q (w 0x351c06f84870cee 0x1402980230062 0x13ac6a3809e800b 0x2ca400289490e3a) (w 0x8c5dd8d4680a7 0x2ce4707409f81be 0x1dc42ac81a70906 0xa6c04f81dd1506)) (q (w 0x16843c9833d12f2 0x57c188897f0e42 0x23a45a486a314c2 0x252445982c7037e) (w 0xa6c63b4005800a 0x25f4029800483c7 0xc647b88b28800b 0x3bc7ab883480a7))) (q (q (w 0x375433b8a171cce 0x25fc512885911d2 0x18e6002897d0d2a 0x4b424380311e6d) (w 0xe5414f80a08e5b 0xcec1648a4b0f0a 0x20d46af880f134a 0x33c06f87a901b6)) (q (w 0x1b0433b872d0186 0x25240378319037e 0x18e44e485dd00a6 0x16002897d0632) (w 0xfc2029c5330a25 0x140bd40a18822 0x227464f4005924e 0x12720bdc005124e)))) (q (q (q (w 0xb2635585950876 0x18e621b843b093d 0x32396cf6519d1 0x2cf23adc4f709ca) (w 0x3d9a3b9c6ab079a 0x3d020bdc00502f6 0x2dc0b4479389d2 0x12fc0a647c3815e)) (q (w 0x22762378cfe829b 0x24e4102868912fd 0x16002892702f6 0x6220bdc2690831) (w 0xd540b841898342 0x6641ca435582d6 0x172c36144198686 0x147c47f49118e42))) (q (q (w 0x27462b48b00925f 0x1eda525c30b0d81 0x285c6f747b7878e 0x29e625784a912fa) (w 0x255c35e8699119d 0x175c36086750e76 0x2252541c927000a 0xb043d488958756)) (q (w 0x11ac65a8be9102a 0x37f475f863495b7 0x32d40818adb00de 0x113c029463588d6) (w 0x36c5fe8a49035e 0x21046fe83c904da 0x3afc2ed8c0d0f52 0x381c79e405380de))))))) (q (q (q (q (q (q (w 0xab402980070756 0x176c037823d0482 0x116428940538c6a 0x120c1f584b9089e) (w 0x18d41d4824c8c6b 0x1ea451783c9093e 0x11ac6068ebf025a 0x375c60d4635924e)) (q (w 0x18d402e87a9026a 0x24e42358053112a 0x14541897d095a 0x14e53c8549124e) (w 0x12bc4be83171f41 0x12e4531463580a6 0x120c78089e10a26 0x142e6873b0d02))) (q (q (w 0x144e31a89270752 0x1aec092865f07e1 0x144c49c84ad12fa 0x19d434084870b06) (w 0x14c2e6873b0752 0x144e31a8005124e 0x121231ac0db1069 0x144c126465f89ca)) (q (w 0x29e6345897c94c7 0x255c53188cf062e 0x15fa029c0530a26 0xea42e88df70d02) (w 0x172c38d8f928a27 0x93e06d824e94c7 0x3242541c4ed0abd 0x2c946204adb8bae)))) (q (q (q (w 0xf52580c5691a92 0x2c96003806717a6 0x249a4c6c98d03b9 0x251a594c917070e) (w 0x25fa59ec85b070e 0x2ca459e89491ee2 0x121c2ac82569653 0x279c45842579b5a)) (q (w 0x1a8c2648dd512aa 0x33c72387a69777 0x2eea5e9cf7101be 0x1bf44698bd3031e) (w 0x28b4061854914c2 0x2eee7b880db08f2 0x25dc309829f1971 0xd8c5f38be512c2))) (q (q (w 0x69c0d68089101a 0x2ca47b88387031e 0x2f4e246854908f2 0x264c5b58ea712c1) (w 0x71c5f4c78312aa 0xa640cc89e90716 0x71e419836311a6 0x3c1c02a88b1101a)) (q (w 0x33c51680db0f4e 0x4bc0958aaf0186 0x11e45948f7117a6 0x24dc07589e98a92) (w 0x174c3bf876b1cae 0x1a6437989550fd6 0x3c144b089770c26 0x1524594836315da))))) (q (q (q (q (w 0x2f4e7b88479145a 0x215c09780eb1ca1 0x20346af81ad00aa 0x234c5e988b1038e) (w 0x28b406d87a71066 0x3dc406180cf01be 0x71e2a484791652 0x15244bb86fd1409)) (q (w 0x2fa41c64bd39ee2 0x4c25f4c29b0d32 0x215c07981a71e0e 0x2f4c0e389e910d6) (w 0x25842a484791652 0x24da4f4cf7115da 0x27a67b889e90e9a 0x4c424280251829))) (q (q (w 0x6ac276824f1ade 0x22c44698be8981b 0xd8c4f48c0d17a6 0x152423c8b29038e) (w 0x29a20e3cf711122 0x13c2428caf03ce 0x29845e5812d0ab2 0x25824f4c15f0b42)) (q (w 0x24dc5da8a6997ce 0x22c414d89e90206 0xd9c4698a610dfa 0x64c2a484791652) (w 0x30344198ee710ae 0x22440e388e71776 0x239c3518dd51ee2 0x27ea0e3cf71038e)))) (q (q (q (w 0x19dc2428b190ab2 0x71c51688cd1baa 0x1e22469c4791ee2 0x16ac1b1838d11e6) (w 0x239c19881ef0c26 0x1a7c3518a0b12c2 0xa6c23c8a2d1652 0x71c4668bc90dfa)) (q (w 0x3dc446988b10a92 0x15641f2813091e7 0x122a1f2c485170e 0x392c6b78d6b0ab2) (w 0x1a14237839f15c2 0x28ac12b43e587ca 0x23cc36083e5013e 0x233451688d31792))) (q (q (w 0x3dc44488479038e 0x95e0ca8db4838f 0x2a621f2cc0b0da9 0x33443b448d385c2) (w 0x3dc25148f3851a 0xfd41ff850293d3 0x23462e888d093f7 0x11a2516c19f194d)) (q (w 0xf040064b19885e 0x12747af8b29973e 0x232c46086a10752 0x321c4618c4f0b46) (w 0x1904430846b1ca6 0x2eee22887f6973f 0x168c44b8a131181 0x35c2509c8c30b56)))))) (q (q (q (q (q (w 0x275c2d888c10ad2 0x16845f38f590d3e 0x2e7c4db8a131196 0x1f7455c81669427) (w 0x37043558eef180e 0x3da462785690b7a 0x146a0b3c5a11812 0xb2421880470176)) (q (w 0x15a459d82ef0c72 0xb261e386a11b26 0xbbc1fa84310fb5 0x16c44eb451b8f1e) (w 0x190443082c91182 0x275a2dec8cb0b42 0x22fc2de88c30b56 0x1b0435d89d90e3a))) (q (q (w 0x55c0b388cb0d42 0x328a0b3c5a10c82 0x16f625c842f0822 0x133426c8a090909) (w 0xebc70c44d988f2 0x1e3e1b186b28c73 0xa6c3c78909119d 0x328a3c7cc751186)) (q (w 0x15942b0845309ba 0x23243edc7931dca 0x1b4c605827f0f1e 0x1e3e35889d7034e) (w 0x13ac7c681831e85 0x1f6a0c1c1a70e3a 0x23323edc721034e 0x22ec2308f8d0d26)))) (q (q (q (w 0x1a4446047db8fb6 0x1b0c55cc5d11213 0x22f400f88cd173f 0x2e7c0e34bcb946a) (w 0x15825cfcbcb1176 0x36c27686391dca 0x233454c81a70f1e 0x60c46689090306)) (q (w 0x1a4c45d4639973e 0x2f2e2e98b068f1f 0x2c3c5e9c77918d1 0x389472488cf117a) (w 0x7bc3ed85cb107a 0x298445a8bcb112e 0x55a5f4cc751186 0x301e4668a35038e))) (q (q (w 0x2d841b584950fd5 0x23242d5829b1332 0x7bc46288b717d2 0x31d44618bcb112e) (w 0xd8c35d86a1117a 0x298445a8e25119e 0x14745b0436b8ba2 0x23240c185ab107a)) (q (w 0xdac4668a6302ae 0x1a8446788bd06c6 0x7bc2e886bb1c4a 0x2f2c46188b5112e) (w 0x1e8a0c1cc7514c2 0x19dc33a89f10752 0x1a8445e8a5d1176 0x174c35889d70d82))))) (q (q (q (q (w 0x1fac3bf8bc3112e 0x233c38e83631332 0x60c39088c90e2e 0xdac26488b486d7) (w 0xecc0bc835486d7 0xeb4538407d80fa 0x13c403e41798ad2 0x1f0a03ec56902f2)) (q (w 0x15f420b841f1c02 0x1f7405b898d13a2 0x1cb408c804900fa 0x15a47ac869f0e42) (w 0x9fc0d585b902be 0x1c741b588c316d6 0xf6c674407d8306 0x10c417740b79706))) (q (q (w 0x98c1e58a8107de 0x2dc09480cb0fba 0x1a7c38b872114e2 0x16e40af85691eb2) (w 0x230c5b5827f0356 0x1f40c1871d06d6 0xe9c3048d86816f 0x15a42dc8f59016e)) (q (w 0x4a205bc36b1186 0x1f405b80d71f06 0x15a45b5827f0356 0x1c741b588c30b72) (w 0x35c708407d8306 0x5e634888cc816f 0x36842cc41838e3a 0xdae03e890884c7)))) (q (q (q (w 0x12564e3811d135d 0x389220cc9970831 0x171446146098bae 0x12340ab81788f87) (w 0x26342758178931b 0x5e24c6c07d1182 0x263445e85251e52 0x3bda0bcc07d1182)) (q (w 0x2b6c0ab498d835a 0x2b924cbc36b119a 0x31b409184850cee 0x1c746038179132e) (w 0x328a4cbc36b119a 0x21d47c388630d8e 0x1f466b81230ace 0x233438e8c0702f2))) (q (q (w 0x22ea0bcc99706d6 0x23040bc836b8d2e 0xdac460417980fa 0x371c66b436b80fa) (w 0xd8439e499789d6 0x6ac221883d1816 0x1cf62b0855d034e 0x20641f281931079)) (q (w 0x1cf426684ed0c72 0xa6c4cb88cd0bde 0x230435889d70b62 0x22d4464817900fa) (w 0x71a1f2c36b14c2 0xf9403e88c10d22 0x3dc3ee436b86d6 0x1826304836a87cb)))))))) (q (q (q (q (q (q (q (w 0x20f430487d7119d 0xb2c3fb82990fb6 0xdac782889702f2 0x18e656d88cc8c13) (w 0x1574333841b1561 0x1bcc30885d708c2 0xa641c987831356 0x233a333c6d3112e)) (q (w 0x22f431c86671c06 0x2a640ca83610c12 0xb2c41e87f7173e 0x1f41b58f050fb6) (w 0x4041f2417982f2 0x23040c1817886d7 0x1243ee407d80fa 0x60e340846f0e5a))) (q (q (w 0xf9627184e504fd 0x23243d9878d1e91 0x1144227854d0fee 0x328c1e183ef0886) (w 0x378c24284cd07ca 0x47c1b081970306 0x3d6434f86bb0d82 0x22f42888c1f116a)) (q (w 0x22fc672883d06d6 0x26c40c1c5c500fa 0xec40508e6c8c13 0x1cb42c984371946) (w 0x47c304868108da 0x1f445f86c102be 0x2860c18f590d3e 0x2820c1cc790a99)))) (q (q (q (w 0xf546bf40a18b8a 0x8f415381e48763 0x33940f381af047e 0x399c1b183ab1a82) (w 0x177433b88b5090e 0x1bc51d8b17144a 0x15b405088c300fa 0x796466885b119e)) (q (w 0x1114153cb3502e9 0xcfc3aa81eb088e 0x2ed43f58d410fbe 0x206441e8fa706ce) (w 0x4c40c781a9034a 0x168c46288b700d6 0x182614d86130a1e 0xd8c41e80fb1169))) (q (q (w 0x1fdc22587df06ce 0x143c2d180eb0c12 0x2a3a304c29b0c26 0x22d423786a30582) (w 0x19c02e85e70fba 0x4ac096818f009e 0x1f445f829b0c12 0x15b42c28cf30b46)) (q (w 0x2622304c85b119e 0x182453088b506c6 0x184c03e88bf0a1e 0x37f2304c85b119e) (w 0x143c304889703ca 0x22fc466885b119e 0xd8c6a041e580fa 0x29943a487028c13))))) (q (q (q (q (w 0xe4c7c787830a7a 0x6747ad83591e22 0x13d427188191946 0x1b1438789a1148e) (w 0x182231cc56d0d3a 0x7bc31c88cf0a1e 0xc444eb8a990536 0x1f445f86b103ca)) (q (w 0x355a0f2c8cd0c82 0x1f2c61c891f0bc2 0x1e2430d86191356 0x26947a48cb90f06) (w 0x20f46d58db70fee 0x233c28783631d86 0x171414d88b513b2 0x28444b85b11a22))) (q (q (w 0x21840f288c31eb2 0x233403e88bf116e 0x18661b1826283cb 0x1ac44eb861b8c26) (w 0x27d466946399532 0x109c3de85ed0f1a 0x7bc14d85a30b32 0x29945b983ea8b33)) (q (w 0x26ec3c1804f1c72 0x13ec1c98caf1f0e 0x20f46518f11032e 0x14ec29885371f1e) (w 0x1664308874115de 0x168c2b686410d62 0x1b4c35081ef0536 0x1666467870f0d8a)))) (q (q (q (w 0xd641b08c471079 0x1666467870f0b32 0x55c2ce8dab06a5 0x14d4651824704a2) (w 0x2dd47ad8249188e 0x20f434888cd0e1e 0x2c320835906c2 0x233c34e8a990b0a)) (q (w 0x1e0a31cc3170c72 0x6741c986678e7e 0x7c0f2829b1412 0x22fc24688cd02ae) (w 0x1ac44eb81ef00fa 0x1e0c66383ee8e7b 0xa2c2f38393009e 0x138c651844f1606))) (q (q (w 0x67454f83310dce 0x399c4c488190c22 0x19cc33b850f18c2 0x380c2eb8ae5119e) (w 0x22fc39e88c90e36 0x1234466815700fa 0x1ac44eb81ef0b4e 0x233c70188c88e7b)) (q (w 0x18e639e83630c72 0x2f8a39ec5d113b1 0x1d26466870f0ba2 0x138c3a085371945) (w 0x16744f986e70c9e 0x39a47c78f8b1e22 0x2f8c36283111bc2 0x1d24466870f146a)))))) (q (q (q (q (q (w 0x14c47298ca28c9f 0x1a743278b751eb6 0x1f0a327c8cd0e1e 0x193c45e8a990c72) (w 0x233442d89d91182 0x2334387869d1c52 0x1cf639e88cc8c9f 0x5e6466870f02f1)) (q (w 0x23323a4c8891199 0x16643e147d7844e 0x1aec44b88b502ae 0x1cf4460869d0e1e) (w 0x1f5c46686ed0c9e 0x1d240bc88bf1192 0x193c466815715b6 0x16666ea889682f3))) (q (q (w 0x2ffc442864f8d42 0x11e40ab8adb1192 0x1cf60bc88cf119a 0x150467382f31169) (w 0x24141c986110f06 0x275a3a4c3670a2a 0x1a0425187490536 0x17141e38be70a36)) (q (w 0x1a84358856d0e7a 0x11e40ab8adb1192 0x1cf60bc88cf119a 0x2ffc65c829b0c9d) (w 0x1cf446085d10592 0x2b6c464886106ce 0x1454466847902ae 0x193e0cb8179119e)))) (q (q (q (w 0x2a6c34080fd0945 0x230a39ec6a1078e 0x1e0c4d5873d1332 0x233c17083630726) (w 0x232414d821302f2 0x1d26466815715b6 0xe43ab850b1665 0x1f2c2ad8447088a)) (q (w 0x1e0c3c48a651356 0x59c00f88c5116e 0x11e40ab8adb1192 0xe60bc88cf119a) (w 0x79c1dc8a570609 0x2cca285c5890b0e 0x191c223825b11e6 0x142c53287c70ab6))) (q (q (w 0xd6435088c5116e 0x233c0b38a7b06ba 0x232414d8179072a 0xd76466815715b6) (w 0xd743f287b90a15 0x2ffc53d83590072 0x59c35088cf1186 0x22d408788c90536)) (q (w 0x20f456d81790e92 0x233423c81570c9e 0xb24340851a8073 0xe42e283c713da) (w 0x21843a488b5021e 0x55c56d81790d42 0x193c41e88cd08f2 0x11e40ab86a10b32))))) (q (q (q (q (w 0x141c5b04039919a 0x230c15981ef18e6 0x225c06580d706c6 0x3f454588b50e7a) (w 0x20647be87f71baa 0x63c0ce8a2d033e 0x59c35088cf0072 0x55c56d81791192)) (q (w 0x193c41e88cd08f2 0x55e03e88be8073 0x2ca425140398072 0x11ac7298b130a66) (w 0xb2638d8ae482cf 0x38a20b3c10f02cd 0x335445e435d8e3a 0x2414283850f107a))) (q (q (w 0x2ffc14d85ab16c2 0x1f445f83631192 0x2302285c8c303de 0x2b6c53188bd0c72) (w 0x233c46688c30a16 0x225c01c88bb02f2 0x67467c450b9532 0x3b0c41e8dab1032)) (q (w 0xd8c45d88610a1e 0x233c03e88bf1532 0x5f4464829b02f2 0x28228dc8cd0072) (w 0x146c45e8e4f0232 0x225c01c88bb0a16 0x1f1422286f08143 0x17c42f9864b0fce)))) (q (q (q (w 0x162421387c70f76 0x184c2878f6d1a82 0xbec07d883c8a17 0xe1228dc35906ce) (w 0xc940d2804d011e 0xbec180812f0fba 0x7946538c1f019e 0x1ee444083b900c6)) (q (w 0x112c3fb8d610fca 0x79c28d87df0886 0x230445b88c50a16 0x22d435186c10ba2) (w 0x184c2d5850f10fa 0x3dc445f8be71186 0xe445d88cd0142 0x5e446788970536))) (q (q (w 0xc9638d8a04811f 0x21840b389051079 0x22d2285c8970536 0x3ab4460850b0c32) (w 0x2ffc04788bd0d42 0x22fc46183251192 0x225c0508f7117ce 0x22ec0bc88cf119a)) (q (w 0x2863a6808f8072 0x1ac4047821313ad 0x28cc2f08ad28a17 0x185409c81370c2e) (w 0x399c46088191876 0x284c0cb817517e6 0x28ec45f82b70cee 0x1ee43e5850b1ee2))))))) (q (q (q (q (q (q (w 0x1fac3f287e70eaa 0x231445b86131ac2 0x23347ac88c30bba 0x22d4077836d1176) (w 0x147401c808f144a 0x233c05088bd107a 0x142c665451b82f2 0x2334047851b1192)) (q (w 0x26746e58bc68a17 0x19cc33b8c611b36 0x233438e84eb0d76 0x23c2ee80391176) (w 0x2332285c50b02e6 0x275a28dc08f19b6 0x178610985998d62 0x7940f380df17d9))) (q (q (w 0x1bc5f988c10c12 0x143c28d88c90bc2 0x3d64461850b117e 0x177445a80a1117a) (w 0xe445d808f144a 0xe60bc88cf119a 0x2302047c7b90b11 0xe434886bb0b96)) (q (w 0x5e61b38a7a8143 0x23e379808f0fc9 0x93a0f2c5c50d85 0x2ef437a450b8752) (w 0x84635582108a37 0x269a2f0c5fd14a5 0x11ac44a45f19cb6 0x22ec31cc36b0c33)))) (q (q (q (w 0x113445f84af093e 0x193e21689b70b7a 0x22fa378c6af1a99 0x3ca445d873d895e) (w 0x20aa327c64f0a7e 0x1a2446647498d56 0x2642327c64f0eaf 0x55c46547c39336)) (q (w 0x10b43e141578c9e 0x171472f47c38862 0x195634e87030caa 0x38aa3ebc4a91175) (w 0x232c1ff84bd0caa 0x1bca25ec5bd0c9e 0xd9c0c1465586c6 0x298445a41838a2a))) (q (q (w 0x1f6e3d589ab1642 0x23fc07e81831079 0x1f6c2a641838d42 0x60e0c188bd0a1e) (w 0x1fde35080fd11fd 0x139445d84a9117a 0x6740cb8819107a 0x110c25e88cf0306)) (q (w 0x232c0ab85bd099a 0x94c4eb41838c9e 0x1a7474486bf06b2 0x1ecc3ed878d119e) (w 0x10440ab81831946 0x101225ec64f1196 0x1a744cd86bb07c6 0x12f42a6850f119e))))) (q (q (q (q (w 0x16f42668443033e 0x1b4c0ab854909fa 0x10c432788cb0072 0x2eec20881831946) (w 0xf8e20881831946 0x22f425ec6a11055 0x152427e85bd07c6 0x232c01c86d302ae)) (q (w 0x60c651842d0c9e 0x2c8445a41838822 0xf8e34e86a3119e 0x24223edc5ff14a5) (w 0x232c45a80390992 0x139440c482b8c9e 0x1534254819d1176 0x143c59087e90f5e))) (q (q (w 0x13943eb483d899a 0x1f5e0ab84111946 0xe41f28ab90d81 0x233c34e87d70a02) (w 0x10442218ca3107a 0xe40ab85490da6 0x20ac0c1864f1196 0xea434087a287cb)) (q (w 0x36c48487a39bee 0x27ec32080390da6 0x10441f283ff09fa 0xe436981570a92) (w 0xf923ebc64f1196 0x1f5c46443e5889e 0x12f427e43e587ca 0x13f620883ff085a)))) (q (q (q (w 0x1f5e46586930071 0x22ec272827f0ed5 0x12ec24e83dd0fae 0x22f435084fd1946) (w 0x55c2a4818307ca 0x193c46580390da6 0x232a0abc5bd0822 0x112c54841838d12)) (q (w 0xf960a9873c84ff 0x1b4c01c84af1195 0x31c44d78f288977 0x1b4c01c88cb136e) (w 0x27dc3278faa89fb 0x1b4c01c88cb136e 0x16f425d88ba8b7b 0xdac36484fd117e))) (q (q (w 0x26dc4308f311d62 0x17ec36980391196 0x232c27e873c8977 0x1cf227ec6d30072) (w 0x26dc27e836b11f2 0x13f636980391196 0x26dc4fb89e10a7d 0x14fe36980391196)) (q (w 0x12ec7ba867b09f9 0x14fc45d85cd0bf6 0x232c29f88bb07ca 0x36da1f2c6d30072) (w 0x2ca424f44bb81fa 0x16ec140859a89fb 0x18f435583c70ad2 0x324c0ac453f8c6e)))))) (q (q (q (q (q (w 0x1b4c01c88cb136e 0x16f602e83ea82b3 0x193c06f8b2900da 0x394c1d484e31bae) (w 0x12bc45d89f7193e 0x26dc4308159117e 0x232436980391196 0xe44658c1b07ca)) (q (w 0x105c20a41598da6 0x35621f2c49907d6 0xfd45d8441580ce 0x14dc3538c888933) (w 0x16dc108464f8c52 0x1cf61e98de68423 0x1abc16081090601 0x128c35081828faf))) (q (q (w 0x56446683c90202 0x5643ab418388d6 0x20ae06f8bd08eaf 0x2caa1b5c06706d5) (w 0x1043ee80cf07b6 0x232c350882b0946 0xdae1b5846b0eae 0x29120acc1591199)) (q (w 0xe7240cc8191412 0x378c06f80cf0306 0x128c43088cf0be2 0x232c23586390d42) (w 0x31d448441838eae 0x22d44eb887d1186 0x23243928a61146a 0x18e43b085070da6)))) (q (q (q (w 0xe40c186ed00fa 0x12122f8c7571196 0x11e450488191966 0x37bc07880a09033) (w 0x60c37685f11032 0x1d8403e832b117e 0x1d5c46580390d42 0x286235836b0c72)) (q (w 0x38743b080af0739 0x2c42654183897a 0x1b2c72f40b18906 0x132e3888d1886d7) (w 0x1c1c5d382851555 0x18e638885f18d8a 0x23a3b0c36304a5 0x20a40cc3630c26))) (q (q (w 0x20f605480ab0352 0x39ca430c2850c79 0x2cdc44048858202 0xf6c4e848899ea6) (w 0x174411682350b36 0x1e92116c69f0ad2 0x3c6211ac0ff01ea 0x356a130c31f04c2)) (q (w 0x29a44bc6a108e6 0x23bc21040a788b6 0x22de47689768843 0x249448b81b51041) (w 0x142c41941b59242 0x6d41028955128e 0x3b1a0dac4ab0d16 0xd8451188e70ada))))) (q (q (q (q (w 0x142e07082c706ce 0x1a2c4818b0f1445 0x23163c189931356 0x239c46382b91851) (w 0xe4c19883610a16 0x38416388c5187e 0x8144bb88b10536 0x1ab41e588aa8a17)) (q (w 0x23b623a8a869193 0x165a477c475131d 0xb64178837310c2 0x23ce15c86ad065e) (w 0xae416c82f30701 0xbe4142830485e7 0x23ca17cc6ad0406 0x10dc18f8017179a))) (q (q (w 0x15a43568907060a 0x19f412580150572 0x2ec05a847308de 0xbc416c48f388ea) (w 0x5a178c2b9063e 0x15f420b860d1bb2 0xd1c167891f8afe 0x15a4356832f1752)) (q (w 0x11cc237867d0496 0x165a197c4750176 0x2d419782f111e6 0x5a178c5690d5a) (w 0x165c21b8b4d179a 0x1a1c3af86cf120e 0x1ab42b482b905e2 0xcbe1258251002a)))) (q (q (q (w 0x2bc5d482d3123d 0x1b3c194832f05e6 0x1a1c58a86c90646 0x15a4356824b05e2) (w 0x33416e42f18572 0x9640eb857d04de 0x5415c85690406 0x17fc43042f385e2)) (q (w 0x96416987010afa 0xbe418283010d0e 0x5415c80af016a 0x165c483843705e2) (w 0x2d6356856905e6 0x75c2be826f05b9 0x20b436380168653 0x25142548934865f))) (q (q (w 0xf5c2ae89831246 0xfe42618c1714e2 0xcbc39186d11a16 0xc2c08480bb0d0e) (w 0x3e447798b9d05f2 0x10dc05a832904b2 0xbc417989070b2e 0x15a4356800f002a)) (q (w 0x15a446440158572 0x1e9400f87cc816b 0x24d205dc015016a 0x384c05d42f19306) (w 0x384c1ce40bb8ad2 0x16540dc820705e7 0x542b486ad0b2e 0x15f44648c988617))))))))) (q (q (q (q (q (q (q (q (w 0x11dc1fc860d14e2 0x15a4356875f0d0e 0x188c05d80150572 0x23241cd40bb8616) (w 0x75c194857f005e 0xcbe00a82b90ad2 0x194459384ab1215 0x1f341cd82ef0af6)) (q (w 0x2d41ce83fd0f4a 0xc2c00a85690d5a 0x15a4709832f0176 0x241c02482f2816b) (w 0x15a405a820305f2 0x2d600580150572 0x2ee2bf8af30735 0x1654103839d03b6))) (q (q (w 0x2c00a85690b2e 0x1ec2177c6ad016a 0x2ec0ed82f380da 0xca423f857e8177) (w 0x1c041b9868703ae 0x12417c8305169a 0x15a405d8207120e 0x2d400580150572)) (q (w 0xfa205dc2ef0d5a 0xe742bd82f98ca6 0x2ec4648e130752 0x15a405a800b05de) (w 0xf4c45540b5802a 0x189430640bb8d5a 0xb742be800d068e 0xe6c0178c990766)))) (q (q (q (w 0xbe43d842ef8ad2 0x15fc2bd81db0566 0xcbc12c873305de 0x166c2ca8df30406) (w 0x2ec00a82b90d5a 0x2d41e38569016a 0x2d62388ac4802b 0x76c00683b30021)) (q (w 0x562dd80148023 0x38141848f451e71 0xd3416e40bb8572 0x13d4374420383ae) (w 0xbe628e8cb885df 0x1caa182c0ff1725 0xc2e15c8ae115fa 0xca644f801f1141))) (q (q (w 0x2122197c1d71261 0x24d223bc801032a 0x103223fc923003e 0x37c1fe440d8e2e) (w 0x1a2445744c3819e 0x19465ec8bbe8bff 0x772329c3a90fb5 0x17041f646d1964a)) (q (w 0x1c061ce839b05e6 0xe9422cc45907e1 0x1d7e2dc8b008e67 0x1ec62fd85cd0af9) (w 0x1f6e26e84e911e9 0x2a4a43dc68d10f5 0x16143af48ab8206 0x21fe290887e8ebf))))) (q (q (q (q (w 0x344a3fbc5330fed 0x6a457348c98016 0x241e38e8d4491e7 0x74a43cc71d10f1) (w 0x11c42a141d38baa 0x247e38e8cd68a87 0x1f0a498c47313d1 0x1c3c32c47c38a6e)) (q (w 0x15562e685548cb3 0x2d2a0e9c1d317e5 0x6e44414407880e 0xc2e747830a8373) (w 0xf9220cc3430831 0x64403943e58cfa 0x22c42da897680e7 0xd5413381709107))) (q (q (w 0x365c1aa49898052 0xe9c2f04355883e 0x165c13a8a808bc3 0x1b2c6ef498f8cd6) (w 0x2c1b949978e32 0x25542d988b0933b 0x269e53b8ab08b67 0x84459f83a7080d)) (q (w 0x101e32085850f6e 0x29ca3dbc2471731 0x6d44bd49b78e32 0xe7c5c287d2836b) (w 0x7c48c49bb873a 0x34a41f449e19256 0x17142c983c30c66 0x13cc1a781708c67)))) (q (q (q (w 0x27b62dd8dc293d3 0x27d607b81010fb1 0x1aac2b485bb13c9 0x29e03d80a693cb) (w 0x263a069c0d31bc9 0x1aac2ca81d107ae 0x16dc5298d7d0ad2 0x263e2e58e4887af)) (q (w 0x246a509c1991b69 0x399a511c01f040a 0x21d42b08d6d0982 0x288c4af871d09e6) (w 0x1306496801f1236 0x15440a2844d1ad9 0x257c38e88630982 0x24b400f891b1446))) (q (q (w 0x218e34c894a8983 0x290c461816110f2 0x13cc38e84c10ace 0x7c48d8a2312be) (w 0x19dc1644161925a 0x257c0b08485123e 0x24b400f8a231236 0xf446b6416189e6)) (q (w 0x1c742798f8887a3 0x130422b83d08983 0x58438e8c2309e6 0xd9c55d889287a3) (w 0x39a4346891a8983 0x5860b083d112be 0xac612582510561 0x227a17cc36705f1)))))) (q (q (q (q (q (w 0x1afa1e8c8b1040a 0x21e601c8875862e 0x392212ac52304a9 0x17444ee48c38bae) (w 0x15842088564945b 0x291634d88cc946b 0x291e0e38925062a 0x291c529c69712a9)) (q (w 0x291e45881c7124a 0x291a52bc1ad1d49 0x38a44ee4a47960a 0x291252ec69d10f2) (w 0x13a42b34a63862e 0x249412a8d3b1a46 0x9560d38d3314c6 0x3e401c8d390f4d))) (q (q (w 0x255475189c10d32 0x9543618eaf07ce 0x291449243e7834e 0x148c2968d2309d2) (w 0x69c1f385670aca 0x3abc06688f087cf 0x291c109805d0f4e 0x21e40d3867916ba)) (q (w 0x1e9a291c3e7058e 0x148c75189c101f2 0xb1c43c867916ba 0x95612a81a707ce) (w 0x9c24d84351d9d 0x1ac2b28567025e 0x79475781ad08c6 0x145c12188e6804f)))) (q (q (q (w 0x95442b812f01d6 0x258452e897f12ee 0x90e5238be503ca 0x239c378810316b1) (w 0x32e413189370a0e 0x90c0c7836705f2 0x95442b82131122 0x25dc3098eaf12aa)) (q (w 0x7944b08a5d12fe 0x291c5f28027178a 0x141c68688e68487 0xbe465c8263126e) (w 0xf9e309818f06ce 0x4bc075851712e5 0x90c007800707ce 0x95442b8a5d12fe))) (q (q (w 0x7944b08eaf12aa 0x2f940138bc512ee 0x225c49b4027948e 0x258428b80eb01de) (w 0x90c53088e68487 0x9c033805d0f4e 0x291c0f28be512ee 0x95442b8a5d12fe)) (q (w 0x79653180278d86 0x255445b81251bed 0x2b9433b8699124a 0x387c4b08f5312ee) (w 0x268c3bf87eb03ca 0xdb42a489370112 0x95442b8a5d12fe 0xc5c466831111ce))))) (q (q (q (q (w 0x28b45f14125804e 0x4940138317119a 0x2abc0668806804f 0xe418b812f0256) (w 0x22443e8a68824b 0x1c07c810112e6 0x152437e8a47001e 0x3e013871712fe)) (q (w 0x3cc07b808910f9 0x34e45f387a712c2 0x25fc2a486fd148e 0xc5c00780270e2e) (w 0x3bac15c8b5c801f 0x239a0f2c039062e 0x3e01c81e5001e 0x264c18b8bc314d1))) (q (q (w 0x25fc1b382570f06 0x79652380270e2e 0xcc42f9807104b9 0x30a40df808712aa) (w 0x2b44044801b1c0a 0x239c0818eeb0572 0x1e0c3c4872f03ca 0x215c406836704ae)) (q (w 0x69c0d681151066 0xe418b800f0356 0x1c5c4bf890d12da 0x152401386fd0536) (w 0x3e34d80eb148e 0x16ac038c1ef1031 0x184c17c8936810f 0x154c4b0885704da)))) (q (q (q (w 0x1f2410389c1031e 0x33406e87a7007e 0x1a8c15c830b0602 0x1bf414d871712fe) (w 0x3c5238549004e 0x22634d8039062e 0x24dc4b085c51441 0x1e0c4c989d31786)) (q (w 0x63c0d3839310ae 0xe452386fd0536 0x22447383630d36 0x9c38b897f0a92) (w 0x3e007869b024a 0x2624340857d13b9 0x36c276848506aa 0x1ad435c88cd0356))) (q (q (w 0x3c49281c7062e 0x84c2a480270e42 0xed4595400f948e 0x25ec3468c0f124a) (w 0xc1c6024027801e 0x327c49240898572 0x366a092c68d181e 0x4c20f2c46d09ba)) (q (w 0x337449b4207834e 0x90e25784ad124a 0x95600784ab12f5 0x95612a84a9128d) (w 0x1c1a12ec067100d 0x25ca1aac6cb0a6a 0x226044836d81ea 0x6bc23282ad0cd5))))))) (q (q (q (q (q (q (w 0x183c4fd8acf0c7e 0x378c4e1865b162e 0x19dc33c81cb039e 0x97c58886bd0f6e) (w 0x3c2ec87f11546 0x1c921f3c31315da 0x28ec4e485178d3a 0x249400783e70a47)) (q (w 0x239a1f3c31304aa 0x1a144d940898112 0x37746074225844a 0xb1c46289810662) (w 0x2241128acf10ae 0xc4c12a89251bfa 0x8961f3883312f6 0x2d72296c5c107a9))) (q (q (w 0x2b3c35cc82b0d0a 0xdb61b688e68dfb 0x4d469c8d6f0f4d 0x11b40168df68e0f) (w 0x113c1e58d230f4e 0x375c12e83f107da 0x24942f083a91d92 0x16b44b0872f84aa)) (q (w 0x168444185b31162 0x1b3c2368da88fe3 0x376412c8d23057e 0x15a444886ad1952) (w 0x393c39685e10ca6 0x194e35583c70ad2 0x251c32984af1249 0x1fc449b8407880e)))) (q (q (q (w 0x220c2d985ad12c2 0x24da2d9c8b10b42 0x1e9a203c4070e5e 0x251a329c10101ee) (w 0x6b4356c97b095a 0x26041988ea104be 0x264c40689770f06 0x2c8c17682990536)) (q (w 0x954492819306c2 0x1cbe0a782251162 0x142c60785b7080d 0x7bc4b08be712f6) (w 0x215c0c980eb0e5e 0x22c412a8925159e 0x53c3298937044a 0x5ec16e440786da))) (q (q (w 0x10c3d3870b113a 0xa2c2338743015a 0x284c1c98331101a 0x336428589471302) (w 0x47c18b897b095a 0x24944588407023a 0x194c49b8255044a 0x2b3c42b83610326)) (q (w 0x2b60a780eb06da 0x284c40681ad1515 0xb1c4588361118a 0x6fc764417b918e) (w 0x3acc10f8c0f12c2 0x375c60744078eba 0x3840d3812904ba 0x36da397c31712f6))))) (q (q (q (q (w 0x198c3a147f181c2 0x348c7108439142a 0x39b427483ab00c6 0x1fc44b28acf023e) (w 0x101a21cc1a708ce 0x284c3c38cd91d06 0x13b44bf883306c6 0x22442308c43136e)) (q (w 0x10e44068299034e 0xc4c2d988b1118e 0x101e18b897b01c2 0x177c0ed8ee90edd) (w 0x34ec1f583f10786 0x13a426e86811a46 0x224462183ab1366 0x69c18b80e10626))) (q (q (w 0x101c397811f159e 0x159460c8722880f 0x24dc66c852501d6 0xd844bd850b0726) (w 0xc5c463840710ae 0xc4c45889770536 0x23dc57187228873 0x13b4736855f0ace)) (q (w 0xfd421c81931066 0x101c42b83171122 0x11b426e89c28873 0x13a40708a0c8cc7) (w 0x2b8411285048e5f 0x122c4488c0d1c96 0x24dc4e1868501c2 0x2b40bd45059b7e)))) (q (q (q (w 0x36fc49b80e102f7 0x215c007897b0626 0x6d23a1c505080e 0x203422a84390c82) (w 0x20cc0d588c504ae 0x348c07082c70e86 0x36fc49b86630e5e 0x3c4bd83131162)) (q (w 0x231c203885706c2 0x303a0dac9470a0a 0x38424581b5076a 0x6d64a3800f12f6) (w 0x3c4bd88f9181d 0x141613b82ae8873 0x19b433785730c1d 0x266c7c784870a0a))) (q (q (w 0x14ac31482cb0e12 0x5ea165c4530e32 0xc4c070850b0872 0x215c0c9800f12f6) (w 0x6d42768833080e 0x7bc09f417b928e 0x127c0138652827f 0x9e4b0813f0772)) (q (w 0x24dc23587730a4a 0x16cc42b836102f6 0x231c18984071162 0x348c007897b01c2) (w 0x5ee4a386630e5e 0xe4c60c80eb19b1 0x25dc285829b126e 0x38417083610596)))))) (q (q (q (q (q (w 0x22c4331872f1a46 0xb2e0b9800f12f6 0x392c285809f172d 0x24dc1b680ff163e) (w 0x1aa41cb830b0572 0x22440c982cb11ce 0x14ac007897b1066 0x1b34331872f1a46)) (q (w 0x251c0da84ed01c2 0x1bf4095409f82f6 0x251c07081a7040e 0x27c42b420782f6) (w 0x384383409f840e 0x239a203c17b0597 0xe5c2358773004e 0xd9c12b88c5126e))) (q (q (w 0x101c0d6854f101a 0x22c42d9809f12fe 0x3c4bd80e1058e 0x251c331872f1a46) (w 0x9e1038857036a 0xcb44bb8aa3181d 0x258444987831356 0x1a9c75e8990813f)) (q (w 0x1edc503809f12fe 0x3c4bd88910ab2 0x295c40681910ee6 0x149437888e71066) (w 0x2c5c1988225126e 0x11ac2928e3b1b76 0x9c1128937171a 0x13b40bd820710ae)))) (q (q (q (w 0x198c3978d23036a 0xb2a013c0e1128e 0x49449b409f9bf2 0x27c18b897b095a) (w 0x49204fc02701c2 0x4d412e412581c2 0x4d6070812d1bfa 0x9c2568125126d)) (q (w 0x4d418b897b024b 0x646121897a82f7 0x104405482b1130e 0xd5c64d8d91013a) (w 0x19dc0d78b1f0f6e 0x351c243816513f6 0x392c5708c9917c2 0x3d407f8e051852))) (q (q (w 0x239c044836d0572 0x474013854901c2 0x22604f817b0236 0x2e3408083311b75) (w 0x12b466c8937071e 0xd84075802701c2 0x2e341d58652813b 0xa6459141b582f6)) (q (w 0x25840d481ef101a 0x240568be71066 0xd8404e897b036a 0x3ac42b818f01c2) (w 0xb8404f817b023a 0x23da04ec8b10112 0x148c12f8ef502ca 0xf9c070834b0bba))))) (q (q (q (q (w 0x25ec0da89370012 0x224170809d024a 0x22440bd811d0236 0x27c013854901c2) (w 0x27ec1d88c9a8113 0x152473683ab17ce 0x46c08e80f9004e 0x68407080fd159e)) (q (w 0x2b3c0c8809f0112 0x28aa04ec089004e 0x2b6070882b0046 0x25ea092c09d0269) (w 0x9c0928317095a 0x22c42d9813e826b 0x25841b181250626 0x127c35588e70772))) (q (q (w 0x12e4139897b072e 0x37840ef897f0fee 0x4d449b8dbf08d6 0x27c04481a1013a) (w 0x9e013854901c2 0xae406e80cd1e71 0x2760138b768113 0x29fa04fc1011c6d)) (q (w 0x11cc5d741258572 0x3ab4529413581ee 0x95449b897b062e 0x27604e8027124a) (w 0x26da0bdc3c507dd 0x1a440ac419188c2 0x6d61e58ce282b3 0x17440acc1591181)))) (q (q (q (w 0x89619b8c54840f 0x1e3a121c2ab1e45 0x3b12050c0390142 0x1d8212ec3c900d6) (w 0x341a12fc7eb0f1a 0x3752155c1ef032e 0x55c32e84830cee 0x24242e883a907e2)) (q (w 0x172c69241578072 0x9ac20986d08597 0x27446c38a710eea 0x97e12f8b20865b) (w 0x19c3ee8e7b02b1 0x22ec504815700ba 0x22f403e88bf0952 0x81c36041598142))) (q (q (w 0xdb61b18db08697 0x1fac45a88cf0f1a 0xd2c1f186a30d3a 0x5641a180a1117a) (w 0xd2e03e88bf0072 0x329c34e825f119d 0x22ec10381570d76 0x275c05088bd0952)) (q (w 0xd2c0788a990d62 0xe403e88bf02b2 0x2fc3fd86868073 0xe43ab88ca80fb) (w 0x28606b86688073 0xdaa05fc35f0489 0x1c7c53340f187fe 0x5662958b6482af)))))))) (q (q (q (q (q (q (w 0x81e290852b1959 0x23e1b181ef011d 0x9161b187e71331 0xee411f8f3f07dd) (w 0x1f2c2c4888103ce 0x1bc2ee82450f76 0x184c1b182631142 0x16dc6bc42458b46)) (q (w 0xda418e42638ad2 0x8142558918863b 0xd7e38f8a6c8697 0xda633b83090615) (w 0x9621b5c4ad12a5 0x10bc5f743238646 0xf8e29b8c4c8763 0xe21f3c1010e79))) (q (q (w 0x46c35c44078d9a 0xae41848e4a8873 0x142e02e8d5c8a0b 0x142c291c0f305e5) (w 0x24dc12a89248a9f 0x16260f7891a8ae7 0x37dc39d802d1bf5 0x1d7a2d9c5d70752)) (q (w 0x7c49045b78c46 0x50451e4669840a 0xbca0a0c6cb0a62 0x19be0d983c70b7a) (w 0x2dc094805d05e5 0x1a9c29888fe8d73 0x1b462748a0c8d9b 0x34e4619809f05e5)))) (q (q (q (w 0x1c1e6dd8b2a8dfb 0xb040d984731029 0x27c4208aaf05e6 0x19a44bb47098206) (w 0x12c01f83ea8cd3 0x1d0e20d860e8e77 0x1d5e41184ab1041 0x1dce65684ab11f5)) (q (w 0x1dd601f803d05f5 0x4442a189af0025 0x170472045438d5e 0x1eee01083fc8f1f) (w 0x24a23eeca231259 0x1abc0b347f19a42 0xd2e1a5892a82cf 0x2daa01bc037077d))) (q (q (w 0x1a5401c43bf8632 0x2a6240ac8e7100f 0x20565b58815058e 0xefc23c8b551b65) (w 0x3d7c68043bf902a 0x15a41d4882d0c66 0x23642dc89d90e36 0x235463a88150e3a)) (q (w 0x91c71943bf877e 0x23bc00b46338c7a 0xefc2dc815e8c7b 0xece1d9800c877f) (w 0x24a240ac00f128d 0x1a6446d482b803e 0xefe54c83bf1083 0x1274251811f19d9))))) (q (q (q (q (w 0x1a7c54d83c70d02 0xefe1df8be690af 0x1b2441c0db1819 0x37406688ab1726) (w 0x34441df48918572 0x208400f8822877f 0x225e1bc8b709127 0x1b245ac695126d)) (q (w 0x12a444f406d80c2 0x1ac0d28f7c916f 0x22f652580389177 0x34a245fc69318f5) (w 0xfc32bc3ef0cae 0xb8459d82290502 0x2472114c569077e 0x1a4c12a42818536))) (q (q (w 0x231649c88c1803e 0x195a463c69712ad 0x2d544f2822d03f2 0x231c3af8e29168e) (w 0x1a7c46285c5078e 0x3d72116c3bf05c2 0x1a6401c465788de 0x3b244ab875f963a)) (q (w 0x249c34f85c5000a 0x3954403422d845a 0xaf406a82dc918b 0x1a045c1839e918f) (w 0x28402a839e9197 0x28ac24248cd8252 0x14c4a448cf862e 0x8961ad822491df)))) (q (q (q (w 0xfba291c5230255 0x103e1f68541081e 0x2a7407581e7094d 0x20ac48b44a79cae) (w 0x2a045a682289057 0x15a41df82e10d3e 0x8b2478cc750b72 0x205247bc3bf06c6)) (q (w 0x212a47dc6951dfe 0x1a5440a49098d22 0xe248ec70f121b 0x387c48e89659caa) (w 0xe247bc8f7123b 0x31d449d496d90ea 0x1b4c32087250d22 0x2c744034973923a))) (q (q (w 0x25cc4a185bf0d3e 0x25ce58e80388b7f 0x399c00d88cb0251 0x212406d84f915ea) (w 0x240c41281ed01d6 0xccc19c8e57153a 0x245c58e80390676 0xec34f801f01da)) (q (w 0xcc41df893f05c2 0x3b634d89168037 0xe419d88251cd2 0x1dfc00d89291442) (w 0x1e3414d8393031e 0x7b645185c50fd6 0xefc00d890312cd 0x1a7c58e80390676)))))) (q (q (q (w 0x2334024872c8037 0x365c015807f073e 0x1e0c1c9818f02e2 0x382c20b801b1326) (w 0x399c245867d0d02 0x209406d84f901a6 0x171458e80390676 0xb8434f801f122e)) (q (w 0x6e19883bf1146 0x92c1588d511ef5 0x13ec0b48d4f029a 0x2004479807709ce) (w 0x27d407b884904ae 0x63c08c811f01fa 0x228c4a1829b0726 0xefc17088568057))) (q (q (w 0x390a03fc06b1252 0x3aac39e83d30d02 0x2dc650807f0252 0xe419d88250056) (w 0xcc434f8b1d0d82 0x63c116801b1252 0xa6c4c987830726 0x1714451817d1286)) (w 0x57 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,968375085626007700),(2,139649050722388),(4,963870386419851397),(5,163),(6,119860593524869),(7,138555177050236),(8,76473007717344430653874309),(9,119860593524871),(10,127008962437301),(11,119860593524883),(12,702641815212294172),(13,2821383227237579136151361068358965788580225072),(15,16979255381),(19,138552760770684),(20,98967322140813),(21,423353472570579813314570424938498896674877),(26,70126147105799939059515524),(27,1468220762757849097),(28,1474612),(29,1491011),(41,139654150996065),(43,6383334645262242160775),(47,125909182636167),(49,959381083127947397),(54,657605269384118385),(56,4685981958661636284457),(57,386578382959305066761281567924922548912145),(58,226503556562992),(60,4685981958111746514999),(62,619044376919488645341228990619),(67,572019281995685929),(68,74356280539203979544117397),(71,4685968447862754172969),(72,4422080338314117699579800034803847),(74,9408879922918536241297),(76,8191286701821508419719),(78,16912916604),(79,118209849327751),(80,720662262109577349),(83,7563885733583007129735),(86,959367887847497861),(88,41542878107970445532528149560772698246),(89,837771247731761301),(90,9335160511064878801074),(91,87971467542661),(93,74357387411402396527804578),(94,125908847075476),(95,14352044305545041469484),(96,9113637413006729183379),(98,10920981455021548027940),(99,9371648620261259255829),(100,140754200223925),(104,968373436358566035),(118,123159530176565),(120,77380661402831324217852123),(130,9150409306713055330424),(133,628947897750361596845895303334),(134,999917328669073543),(139,67),(146,7932928714644005372054),(153,572013783833567273),(154,140202833797267),(159,3837386676580274069545),(160,631415919036265032420110344324),(161,75566055071195379099197599),(162,1153060607929073883),(163,125908847075509),(165,116010960257179),(168,1148557009375502524),(169,1139543212245655728),(170,132506654990502),(171,76473450493253093336817872),(172,9445881516150522241184),(175,16712007863),(176,1139537164662710374),(179,9335020892327188381855),(182,626465669482842570164756783236),(188,4685981958108189294623),(189,1044949476651892871),(190,139104932995303),(193,75263823593770421912248452),(194,123709689569413),(196,999920074226901139),(198,549711270910478344306795102350),(200,140203907621023),(209,626464157218677831915835392145),(216,9335097462319832539309),(217,15503909011),(218,1044962121102794887),(219,1139543212379906212),(220,8560329699926749085863),(221,1148557009174143191),(222,1026900988382969977),(224,1008928926440464542),(227,1121520016569073788),(228,8265145769249180598430),(233,9335097462319027495081),(238,810742502202318980),(239,76170591758968490734878868),(240,1026915284316102788),(241,11806479219254102499369),(242,125909182669013),(246,4270937112650845481400983525905085487664054333),(254,7181353014),(257,9335083925129450070164),(258,139102516093015),(259,9408852910117939150934),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981128999046),(264,1085494519158989007),(266,1153061707440578720),(269,4685981958111477760031),(272,959367336615452819),(274,562982392705581078),(275,140204713124023),(276,5213208216942887131774114139259048),(277,63475357754257671850197139),(278,139654688727166),(280,1400681610680434729),(281,9335137996365679403184),(282,954863736451006548),(289,1085469776657268881),(290,5050849885261353762551576178376759),(292,77078356174462170967818414),(294,139653278580789),(295,123709353918621),(297,1441205211233591313),(298,138546787311701),(299,1441185968370737169),(300,102266259734690),(302,7932996257091933094033),(303,4685909891718528180241),(304,105016045478050),(305,1085494519158710445),(306,9445872477612233072813),(310,122060220457095),(313,1108005919286091926),(319,106389641527148872808505361),(320,13577366650333441073193),(321,122060220211335),(326,1441221702901375008),(330,1441176622521909277),(339,26125523834744543262775689672621798926481331822614),(341,31133418771151371437858838),(345,968354193227153521),(346,131953274978448),(347,1144037465621446814),(354,837769598330101906),(356,139104933036273),(357,140204444623077),(369,9076626847213796098183),(370,1445689568937689110),(375,9335178530960543686844),(376,1117015867253227606),(377,131951194325124),(379,9445881516150992003248),(380,4685968438513214160927),(381,855785096552431766),(385,9076653869361651949718),(386,1040432681274720391),(389,9076626847213997441172),(394,1121522216397611177),(398,15385156547615750807578),(401,1130507421997170850),(402,139104932995256),(404,1139528367697362984),(405,1108003719927685270),(406,2810232856133857735116150890026092585075245224),(407,9335083949869669720237),(420,1139514621251829917),(421,1139536064412590180),(424,628940642682585683704784609415),(426,9445881518898898518175),(430,1139547611433050337),(431,9335137992517187403981),(434,125359358943328),(436,950360138837049492),(437,1117018058625130583),(438,11806488217657130016797),(439,14093884489946221633567),(440,860288145685758111),(441,1148522920622260386),(445,9408965508355497320607),(446,9408965512752537133215),(448,7748447747163028619411),(449,139650796011678),(451,140204444491960),(456,11806488197315359408159),(459,122060220833975),(460,120960709206173),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(472,8412719720189254008932),(473,1031444175261311109),(475,1026937276964839556),(479,16711999542),(488,6198664521646495924264),(490,1035945575865442438),(491,596759038729724023150615118005),(495,1108009217821393103),(497,9408956492909435781240),(498,633901772900421572850433499272),(499,127008023134343),(505,435580207154399965940830382027568541188128),(507,923326993851793540),(509,311994441502579288907440308268),(510,932334193106534532),(512,279808000370424893023302664236),(513,986377388634980484),(514,76170591758968490735272132),(515,9408969982263881269300),(516,13429788191944442781740),(517,13429788191944442880044),(518,1148554809278128309),(519,70126220915304127504908423),(522,116009349562505),(524,4612172457767900258321),(526,1148557009375518910),(527,138554573168781),(528,4787215711312213236697871265726632),(531,34156213174255431560069158),(532,13577312604388730724400),(533,13208332683068297371689),(540,7859141737247642034309),(548,106389051217826614702506001),(556,1085495067304034440),(571,1008893187614048289),(573,4685981954810124247071),(575,1139547059529613432),(586,1153045214095073465),(588,1144037465621373086),(591,122060220711062),(594,140202162249863),(595,767592950577869098311467655223),(603,1878052727834763290),(605,118208171507857),(606,1121518367436087494),(608,572008833749352479),(609,959380530956247174),(611,77380144848943670346965168),(612,16711983287),(613,1148557009375371469),(619,17614238568165740544017971682778382365),(620,7859258800048003850292),(638,8191336271656999207062),(640,1135030266232471708),(642,117110270763172),(645,101165808476295),(649,1121522215592165524),(651,9482761497898582409440),(653,4685896367176086323232),(657,72542338299360237084262532),(662,8892380099902751432838),(663,1067480668794552456),(671,9372026984762030350542),(672,1071984270166769830),(673,1013428127350055047),(674,125906229469331),(675,62870636590026727588167815),(677,1148541614467727558),(679,8855265905683622715524),(682,77078356138427325426868386),(683,9335137994716412084412),(685,13577312605488242360361),(693,9482765981703577469109),(697,138552828133500),(708,8486457083210575978535),(709,9445881522749269713084),(710,1121522214585303173),(711,176480139984958),(713,9187550532977523703905),(716,136901613223976),(718,1148557009912176828),(719,8781690632659889864870),(722,125359358738485),(727,1148554809748234424),(729,616566985794377874694382977192),(731,9408961006405741748350),(734,114362498449543),(735,1121523315841671264),(739,945851176566060885467527635054),(752,132506655170765),(754,1040453574143418518),(755,314468205850073573737623715848),(756,117110337618053),(757,8191250673024489439367),(760,77380661434359819607441570),(764,1139543212245418148),(767,136350717157416),(772,38387564200851427920633894),(773,1080994217999302828),(774,1135039063399170220),(775,1135037413527748780),(778,13208377720715449393231),(779,13208377720715449131055),(780,14430150789),(781,4685981958111746252841),(783,314470321470415540720478142508),(784,1067480668995952776),(793,42207857236282629327687354801838260392),(794,1144031413340717084),(795,1144046262788341966),(796,77078356160951921304895650),(797,1080995317645164718),(798,74357276762474696936931475),(799,1144045712428351662),(804,8560302678328783331490),(807,1148557009375387855),(808,9076757451603191283871),(809,1135025313731870844),(810,210015244632119),(811,14765695123),(812,77078356174431381488050338),(813,8412544059460740628628),(814,70126147137343280272277672),(815,986405430476644500),(817,123709756711093),(819,176475777458214),(820,1080932088410931287),(823,8855477605105967595652),(824,1148554809681158351),(854,1135043460572610647),(857,4685981958109129048112),(858,9482761497894420971616),(859,1441214007326769193),(860,8855157817642694377618),(862,1121523864859746468),(870,140202431144086),(872,123709353992340),(874,37783101313557161385992224),(875,126459139006566),(876,10957928991862053666845),(878,636377653311096785366848798888),(887,1121500773102297223),(888,122060220809399),(892,8560320698774472654984),(893,9408979012556504359093),(894,1080982120418418848),(896,8523125425466923597956),(899,64987621964039615572770950),(900,1080982120418435232),(901,7896021713497137275014),(917,76775866172376166591283348),(919,123709353992373),(920,1148557008301646014),(921,1085495067840979080),(922,1823994134176776196),(923,959370087072440498),(924,188574767759422),(925,114362363994247),(927,227053312335910),(928,1148557009912447198),(929,1135037413527888044),(930,9998612718994336612418),(931,3318031),(932,1040453574143418566),(933,1139534415213011125),(934,16711868585),(935,3547421),(936,3514655),(937,131957436235919),(938,3547423),(939,963886878959804444),(941,995412629462950021),(942,3449129),(943,136905708339301),(944,11806488217656794357777),(945,3547433),(946,3252569),(947,1783483730447679532),(948,1819512527466643500),(949,136904768676024),(950,3318087),(951,8707894651364685815941),(952,3732359553223034108255305516523556),(953,8043744303019680432249),(954,855785096552194183),(955,1121531562514907305),(956,3137847),(957,123709488152735),(959,3547447),(960,3318105),(966,3547457),(967,132506654629974),(968,130857387729111),(969,9445818456958840709280),(970,1148557009912299708),(971,8228216247351033626654),(972,756685010740740136),(973,5172640921855136240223457207820450),(974,77078356138419626764943519),(975,3514711),(976,77380587629366377950445736),(977,76171514195260164309352596),(978,954843394345042004),(979,1134987379439861884),(980,1143994578694602878),(983,3514721),(984,1139543212245663908),(986,3416421),(987,138551150108828),(988,3449191),(989,7637681711578803675270),(993,1153061706769506511),(994,1819524075560099884),(996,101166278246535),(997,3481969),(998,963850593599782998),(1001,819735405523927094),(1002,140204444623032),(1003,968375087236694163),(1004,1008886589873487968),(1005,9150598491986426708088),(1006,1139537163924217958),(1007,314470926191642825358326612016),(1008,111225344855152483302187025),(1016,1139533865389334624),(1017,636377351706831180215142916232),(1019,136903896260767),(1021,100067639189659),(1027,1474685),(1028,131951059410985),(1033,99515802632276),(1034,138555176222816),(1036,4685981958661636284454),(1038,4685936918815998140457),(1039,77078356138425126470566036),(1045,1139533865390080096),(1046,1139538264443338957),(1051,9482770506747238752480),(1052,132505782591621),(1054,515044718053547153251739172996),(1056,125356539822133),(1057,711649014467035166),(1063,1657461568178036843),(1064,139100503318685),(1067,41377089721584384904641655138371829904),(1069,140204713124024),(1071,9335133490566223274141),(1072,1144046262788145343),(1073,126459138850869),(1075,132506655137927),(1076,1148518522441482390),(1077,4685981958110806728735),(1078,9224493560170953719986),(1080,1724912745834659862),(1082,140754200477877),(1084,1153058410314301492),(1085,16643711061),(1086,4685981958111276490793),(1087,140204712927451),(1088,13208440776058035019846),(1089,1013427026496077981),(1090,118208238616711),(1091,9482761497894420988060),(1092,38387564200851427920756767),(1093,136903426236500),(1095,77078319244940828349309135),(1096,69822255308822207565537366),(1097,1139528367697264668),(1098,14295908485),(1099,9408879910273146044591),(1102,117111143178387),(1109,100615448461398),(1114,138552827101237),(1115,954855486489550888),(1116,9335065928322052685958),(1117,136901479882897),(1118,1121531562716225588),(1119,15302557821),(1120,712789),(1121,136905372737751),(1122,16711999613),(1123,959370086870974611),(1124,139103590326441),(1126,522459663977790119690865098897),(1127,9187469457735514620052),(1128,1121522215592526022),(1129,136901614297140),(1136,1148550411634393254),(1141,9408979023553701355727),(1142,9076816019291618295955),(1143,139654151798910),(1144,76775977105068579481829544),(1146,1117012568181407864),(1147,136904700592191),(1148,132506520920197),(1149,1121523315908542517),(1150,887309742778802308),(1151,1108007568822427798),(1152,1116993323036344440),(1153,170430141227039),(1154,572017632325533727),(1155,9335174023513430990996),(1156,125354929791006),(1157,1116972980930379896),(1158,138555175993397),(1159,210560637919254),(1160,1121528813736173752),(1161,124826276857168574034927678),(1166,140204444541024),(1167,9335174029560744943764),(1175,1108009218089869462),(1176,135254360244371),(1184,59847953106111429574983815),(1191,1148550411634647175),(1196,138550679355445),(1197,76775940171038136590073919),(1202,16711999540),(1203,88517128732700),(1205,4611965271844411670550),(1206,140754200477748),(1207,1148550411634647206),(1209,136905708339252),(1216,1441184869798633501),(1217,123159665344633),(1218,626473226892776360600414953525),(1221,69824827285535),(1222,1153054010859290769),(1223,1121528813736173783),(1224,1148536116574019782),(1225,3383607),(1226,1720444883153903647),(1227,1148550411634614491),(1228,1720444884228038718),(1229,1153061708313116883),(1230,140200551833772),(1231,138003474981012),(1232,77380587629365827590594708),(1234,85771571437601),(1235,633901471333153050184327495877),(1236,140202162667679),(1237,3383679),(1238,954846142989500446),(1239,123709488226454),(1240,117112082432133),(1242,138003004956805),(1244,1148557009912430812),(1245,7932829615108083712054),(1246,8744711522236567945300),(1247,1153060609405583580),(1248,1013411081899655304),(1249,120960574963893),(1250,140754200363189),(1251,1153045214095073440),(1253,17181909161),(1254,1139540463332327612),(1255,101165808459909),(1257,1860056470931300383),(1258,1148557009912398008),(1259,101712879058984),(1260,140204713124072),(1261,7932847631706153353351),(1263,1139543212245663940),(1264,1139536064413335652),(1265,1062975421309026473),(1266,127008962699430),(1267,34155880916661280966967316),(1268,76472859940697968619978892),(1269,14130642861308592652320),(1270,1040457423171911813),(1271,1108009217821393055),(1272,123709354033357),(1273,1153061709319864508),(1274,1008924524165496928),(1275,125908847091925),(1276,210015244501047),(1277,1135030266232430748),(1278,16913301557),(1279,1441185969176043549),(1280,2629943),(1281,7010478906672380297358),(1282,140754200436920),(1284,81919253839900),(1285,1112492474403037332),(1287,8191070527389791600782),(1288,1139531116677685405),(1289,1441185968370720785),(1291,136905774579798),(1292,959359089606295592),(1293,756686656652083240),(1294,9372081033454781391032),(1295,50476822428524566930915369),(1296,136904768676021),(1298,16711606441),(1299,1116974629257904180),(1300,1148557008704381135),(1301,950360688592978068),(1303,1143996227424780340),(1304,1080945831702069300),(1305,262470492037476332793191841836),(1306,1153045214564819104),(1307,1139511872942481555),(1308,959370087072440467),(1310,968383332164452484),(1311,120960709206164),(1312,9408695262688423854230),(1313,1153060607123431581),(1316,127557107761288),(1318,9445872508950931939516),(1319,135254360342663),(1320,117111746961555),(1322,210560637861920),(1324,9335178524913900683425),(1325,88521222914078),(1327,631425591586668718407550746814),(1328,17181909175),(1330,3383655),(1333,9335052421375286984858),(1335,963869836059918422),(1336,76171182117838041390874820),(1337,1153061707440586911),(1338,1008908029410410536),(1340,139654620758117),(1341,4685981958109128949792),(1342,83021986971678),(1345,8302034749398522790045),(1346,170978219360288),(1348,117111746961556),(1349,87970997764241),(1350,117661971955765),(1354,963850594338021462),(1355,1121512867863625780),(1356,136901613240372),(1357,9187519004480523124904),(1358,170432825581606),(1359,571990141716185120),(1360,2629929),(1362,1148541614467629239),(1363,1441181021038182429),(1364,1441221706256875551),(1365,9445881522749001547998),(1366,572008833883758630),(1367,101165808402565),(1369,1139514621721690274),(1370,828762948898160788),(1371,77380661380295180246335647),(1373,176480139853886),(1374,9224480046622017282231),(1375,136354743648341),(1376,76171440408285519812329668),(1377,572010484828921894),(1379,572010482681298975),(1380,633902378470018916152197423266),(1381,1396163716931960863),(1382,846777897297813668),(1384,1121496924677243028),(1386,13614134027244725207072),(1387,9482747975546707083364),(1388,1157565308677881968),(1389,139104932995287),(1390,10920981453922841731110),(1391,131957302001805),(1392,828761849185280148),(1394,140754200477937),(1396,1121499673590669476),(1397,572010482547023901),(1399,9445881522749001547966),(1400,6715317457704702353462),(1403,9371909852130196578344),(1404,9224480046622218576019),(1405,77075810226509984157679766),(1406,77075810226508334890238102),(1407,9408947493956987871391),(1410,1135044007711178792),(1411,140754200363177),(1412,8560316187477793742984),(1413,101165137297441),(1414,170427993604127),(1415,210015244443679),(1420,8855446084306689687696),(1421,1441205211099373585),(1422,136905708339381),(1423,76169374120719644240347284),(1424,1720444883154165815),(1425,2287643989510319243286),(1426,69218899316263053487014021),(1428,981902929958592674),(1429,118211795779732),(1430,125358553333813),(1431,1121496924476006559),(1432,574473699875723473220919165060),(1433,1720444884228038750),(1436,139650795937950),(1437,1121523316177813670),(1438,1148554806526181472),(1439,127008694296791),(1440,1108003719121903763),(1441,1144014372185038888),(1442,1121522215256899720),(1443,136905708314808),(1444,139104932864183),(1447,963863238788849750),(1448,8855396523266955944048),(1449,1139547610023649464),(1450,9187519006129790566568),(1451,1153061709319733421),(1453,38388006967746293204910118),(1454,828761849185173637),(1455,1153060607928934560),(1456,38387564205356127059689510),(1457,64382089111547529435299997),(1459,1139534415078768788),(1460,9445818456958974943392),(1462,594282856124500891624589729940),(1463,1139511872942538909),(1466,1148557009912316094),(1468,16913170553),(1469,105014636109975),(1470,8855419053362740609158),(1471,631425893781140035533712720034),(1472,8855473099851636269140),(1473,9076843046387410083975),(1475,117112082825397),(1476,1022420481855627428),(1477,1022418282630906004),(1478,118211795779765),(1479,1013430327111630998),(1480,1148541614467629206),(1482,1144019321397559454),(1485,8449437547608159715461),(1488,572025878662783007),(1489,1445725306757038142),(1490,314470925933343354736590848032),(1493,1080987620258488526),(1494,1044962121102721159),(1497,16712081591),(1498,314470925933311828438882189343),(1499,9335034403677772824780),(1500,1720444882482814999),(1504,66497856797758229383905413),(1505,1396185710385881129),(1507,77380587633869427754893516),(1508,1153058408100176040),(1511,70126147146351579172995236),(1513,14130777965446639697951),(1514,4685864840878377664543),(1515,1135007172124975158),(1516,140200014946463),(1517,572004984653348895),(1518,123709689569415),(1519,1720444882482872351),(1522,136905372737720),(1523,16711999672),(1525,77380587588826834210037908),(1527,1026940575633997924),(1528,9408961005855583207584),(1530,959359089606967336),(1531,127557309087889),(1532,125358553636948),(1533,15302557817),(1534,127557309087879),(1536,139650191056927),(1537,8560113498003617153156),(1543,16913301625),(1544,9445818456959444811983),(1545,7859209291242790887558),(1547,66498779337645340180627590),(1550,1396163716931960851),(1553,1153060607929049303),(1554,11843278096073809510436),(1555,7047444454062500708488),(1556,846777897163571333),(1557,828761847977091205),(1558,138003139313814),(1559,279253416688222230),(1560,136349240860792),(1561,968375087102427283),(1562,77078245444448234050519202),(1563,14093884489946423287870),(1564,1720444883154198590),(1565,111225344864159682825822285),(1566,628947897159989211547749826710),(1567,1441214007192395808),(1569,8117526748224013197460),(1570,1117018059497611305),(1572,571990141716267030),(1573,1080994217999442092),(1576,13208337187766832390185),(1577,14093884489946423025695),(1578,279256165937053718),(1579,936862535100989575),(1580,990909030104211613),(1581,1139527817807437981),(1582,5172564160201938812958670295548046),(1583,140202162667727),(1584,139102516822221),(1585,990909030104211589),(1586,9150589481488032718968),(1587,614092616356500735821922615416),(1588,11437553330685045162015),(1589,886440029462144621684601004136),(1590,1139543211977121952),(1591,227057674412070),(1593,122060220391559),(1594,140754200355045),(1598,138553767657556),(1599,68916594074382001775976583),(1600,1108003719927292039),(1601,968387732626989206),(1602,9408965508355497582782),(1603,127008492937429),(1605,1139542110049312935),(1606,9298163434072474353694),(1607,389327891109150983242244042177918649106438),(1608,1139547611097530583),(1610,1148550411634622679),(1611,64381498707634834069553192),(1612,108312969494662),(1613,76170591736445543856177300),(1614,9482747966750479745108),(1615,125908511531156),(1616,8523395679379461947524),(1618,631425893485965129097560735903),(1621,1148557009375109293),(1624,1117025212765765648),(1626,118211594346631),(1627,210560637960224),(1628,4685968442362444513312),(1629,828750302298750992),(1630,5152341173534926836467689682354326),(1631,31133566412661804285370376),(1632,886432171444096440866301599782),(1633,1044962121573073032),(1634,1117025213370474616),(1636,9445872508951535780027),(1638,633902378211985201893505482950),(1639,2941239),(1641,1148557009912430780),(1644,176475777458198),(1645,139104932995241),(1646,118211795656837),(1647,127008492937366),(1648,1108003719927685279),(1651,227057674731575),(1653,1085495066833854599),(1655,1148557009375502556),(1656,1044957722989609096),(1657,15436906723),(1658,127557309087877),(1661,4685909895566818934815),(1662,31132127499066211769253910),(1664,981897982156128310),(1665,1080995317645164735),(1666,572010483016794143),(1668,1139547611433074913),(1670,122060220588167),(1671,1144046262788145329),(1674,12987449133546267705376),(1675,8412679160296561352741),(1677,9150598471093557911672),(1678,111225861386504545709457449),(1679,38387564232372773464571935),(1681,1135026966690889852),(1683,117111747141780),(1685,170431214968879),(1686,140202431144134),(1687,77380587588826833874542796),(1688,122060220711091),(1690,1044962121103302792),(1691,1139547611433017528),(1692,101167217770629),(1694,756692158707171368),(1695,9335178533710866424028),(1696,38387564200851427920691238),(1697,1139534415078654100),(1699,120960574595205),(1703,1008926177124515936),(1705,1139547611433148600),(1706,968375087236456583),(1709,9076847541189870796937),(1711,101165741252743),(1712,14093884491596093440062),(1713,14093884491596093464607),(1714,101165002055689),(1716,7637744759774295195784),(1717,1049447026616762533),(1718,1035947774888738918),(1719,101165808386183),(1720,5132066198220934963634023593050280),(1721,72846230123373860933148820),(1722,122060220588179),(1723,68915560935102388437680260),(1725,756691059061342248),(1727,995408230879887496),(1728,959382183109771397),(1729,6789122481387224572037),(1730,1062977070912282820),(1731,1121526065091354820),(1732,6752265023136403062824),(1733,1108003720128938134),(1735,7859128219301800099880),(1736,609136019573626447386241253544),(1737,1121527164602982497),(1738,120960709206212),(1740,1107986125795221654),(1741,125908847075538),(1742,122060220252295),(1743,65894242622850078675615876),(1745,103915929854108),(1746,1153054010859307168),(1747,1031427681043259561),(1749,1139527814586032285),(1751,170434436251703),(1752,1441205211233746973),(1753,1139528367697477686),(1755,87421241950353),(1756,1121528813467394229),(1757,7268863942938726662278),(1758,1071984270166909094),(1759,120960709206197),(1762,4685981953160856805408),(1764,1121499673456427156),(1765,1153054010859307228),(1766,139102516387973),(1767,120960574529669),(1768,1139543212245557396),(1769,9335047913926496157736),(1770,16712122537),(1771,15369674899),(1772,1108018014988288207),(1773,1148545463832297679),(1774,1031427680908943508),(1776,140202162692255),(1777,117112082899092),(1780,9445881516150522241214),(1781,6491002498155510675580671098167313),(1784,9150404814658904178836),(1786,1031438677165801605),(1787,125908377288852),(1788,117110136447136),(1789,616566985794377865346520776836),(1791,1121523315238346888),(1793,17114800369),(1794,125906363785349),(1796,6789217068522593222717),(1797,9335178530960543547549),(1798,4611933745546501816351),(1801,1044961022799421573),(1802,70126147096801536703266948),(1803,1085493417432424617),(1805,968387732627292295),(1807,17181909223),(1810,140204444549345),(1812,140754200477925),(1814,1108007568553951367),(1816,981897982156013608),(1817,71335183677961894102401192),(1821,122060220784775),(1822,1441205210763886623),(1823,1148522919883980959),(1826,118209647952019),(1827,101167351988359),(1829,959367887847833764),(1830,9335137996365948010660),(1831,127008023158934),(1832,270246216292605974),(1833,139102651064525),(1834,16711999669),(1835,170432825581590),(1836,391846156621307933),(1838,1139547611097137335),(1840,633902378359608698477062373582),(1841,86871083065377),(1842,959366236768223379),(1843,139102516822173),(1846,14765695109),(1847,120410818699412),(1848,1044962120297414791),(1850,77380144857966262831538351),(1852,123709488226439),(1854,1031448573777354916),(1855,756690507694317608),(1856,999917328065110165),(1858,77380661434346622716108958),(1862,8117526774614708363397),(1864,114362498449541),(1865,716158662347915399),(1868,623994323909329235073576706212),(1869,1026900988382969909),(1870,88521356574736),(1871,88512699531280),(1873,101165808377992),(1875,1396172513494884393),(1876,52896740328292604724740232),(1878,136904567349432),(1879,140754200338616),(1882,92368641335345),(1883,959367886438203525),(1885,68010268698575905854128144),(1887,968391030222250120),(1888,633902378359595182179548192902),(1889,4685909891718528237599),(1895,1035945575865442455),(1897,9371648620262064889941),(1898,111225344837137533896097839),(1899,122060220711071),(1900,1842030525804879918),(1901,4888516330822665503396764843049092),(1904,1112492474403037348),(1905,1720444884227702831),(1907,1013411083510341780),(1910,57732997103667068974366868),(1912,1116980128896811128),(1913,74357830281905344559308966),(1916,77380144848943670346776751),(1918,1540340480276619286),(1920,132506520756388),(1921,1121528813937500344),(1922,136905372737705),(1924,6789217066326187851933),(1925,9335169515514951745656),(1929,9076843046387410321519),(1930,77682819007702244307476644),(1931,1445725305213214751),(1933,1013431426018943123),(1934,122113314206249756458745885),(1935,1139534415614607388),(1936,1819512527667970077),(1938,1139527816062607517),(1939,8265145769249046364316),(1942,8560325195776425787526),(1943,42374213577184149730500987348122329238),(1946,1112516666678870180),(1948,609126650177158998776142250116),(1949,1035927981732978822),(1952,9445818456959310471328),(1955,111225344864159682556985361),(1956,1441214009675595793),(1957,9335169517714511872120),(1958,1071984270166507655),(1959,1008923424519667808),(1960,851279296895164548),(1961,14093884491596093440031),(1962,314470925933343354736590716945),(1964,16711999657),(1965,9445881522749001294014),(1967,139102919499972),(1969,77380144848956864553672879),(1971,139653278580857),(1973,8560316187473632854087),(1974,1860056472676524126),(1975,819740898182479925),(1976,1139547610023633080),(1977,76473745681695617137934504),(1979,1153058409911550006),(1983,9445872513899338244253),(1984,77077249176143169047486504),(1986,616563357282479176532825481270),(1988,1153045214430625949),(1989,860291444757594268),(1991,105015575683230),(1994,15532626910815719833636),(1996,71633024271780577488011302),(1998,68010121075103512023670824),(2003,14093884491596093382687),(2005,125908377272489),(2006,127557309071505),(2008,1044962121035686024),(2009,65894242622850079749456006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752717 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x328203fc69f0ebd 0x141c30288ff001a 0x184412386f71c66 0x2cec2cb810b079a) (w 0x79c03f893b0ad2 0x36bc2e28b1d153a 0x7b400d89290056 0xa6c1df822d0d3e)) (q (w 0x6e451817d1286 0xecc6a786051b0d 0x36bc1e688ff1942 0x16e41df869f094e) (w 0x79c78986f68057 0x312454e849100ff 0x15a411683bf0d3e 0x1fc54e40d38b72))) (q (q (w 0x34c494802b0a0e 0x8b434f85690b72 0xe343c189ab1326 0x6c0be89430536) (w 0x259200dc3bf1146 0x6c49d802b8d32 0x3d6448e85bf102a 0x2eda00dc8f70016)) (q (w 0x3400980170566 0x6a03fc4ef09d6 0x201a00dc96511f6 0x1c1c01c40d3862e) (w 0x171458e832c8217 0x19c41d485690d3e 0x1a0408f84a28233 0x1a7c54d83c71bfe)))) (q (q (q (w 0x320a0a6c3bf05c2 0x11b432f416981fa 0x2561e1809483db 0xe2158cb831759) (w 0x30ac291432d9b92 0xaca199c1a51abe 0x30cc06c8c2b1ade 0x2b5c70f42b3862e)) (q (w 0x2d5437688c50673 0xece7ac83bf05c2 0x3d644ec81190ae5 0x1bb42db85b9118a) (w 0x1bb446283b30672 0x2c740be86328233 0xce62dc85690d3e 0xece6918d71176d))) (q (q (w 0xecc41685e10e49 0x2d5463a8229086e 0xb8434f85691b26 0x6c2a48f59077e) (w 0x2fba1d9c5c5118a 0x150434083c318c2 0x2a7c30881e70b26 0x209c0ce833b1972)) (q (w 0x3b0c48c884b1b56 0xd8c005801f0a1e 0xe400d822d077e 0x25540be89510536) (w 0x2c741d988a5118a 0x3d6408c869f0b8a 0x2fdc1d8849c87a7 0xf1c0a688570d02))))) (q (q (q (q (w 0x2f9c1e9892b1536 0x2c741d9895502fa 0xefc170869f0b8a 0x231400d85491eb2) (w 0x145467d414d8232 0x8b41df87f71096 0xa6c0a6801b0232 0x23144aa817d12a2)) (q (w 0x3d321d8cf59114a 0x2a7c201861103ce 0x67419d80cf1972 0xe41d58827090a) (w 0x11b47af8dab09c6 0x24642e28e551096 0x24ac00f850f1d86 0x5f44a8829b0762))) (q (q (w 0x3d640058955114a 0x8b41df8363118a 0xec60a6801b0232 0x11b46b885b314e1) (w 0x32e21d9c3f90752 0x280c6db8809134a 0x2e40598507056e 0x15244368a6b058a)) (q (w 0x2f9c308822d06c6 0x1b1c03e88610652 0xce436d83bf05c2 0xa1c1288e1f07fe) (w 0xecc2b9817d11e2 0x5342b485b9163a 0x3d6408c88c50d3e 0x2ce00d83b11b26)))) (q (q (q (w 0x69405cc69b1089 0x11a444980a515d6 0xb4592802902de 0x10541cf89ed075a) (w 0x1b6c14380b308ea 0x1b744788d0f00fa 0x15cc0be86c70672 0x2c741e580390766)) (q (w 0xb8434f8e1f0452 0x23147ac800b0a92 0xffc08c822d077e 0x16e42b4814d07f2) (w 0x2d5400d83b11b26 0x3d641df82e10762 0xa638785f08037 0x6a403ec2b30071))) (q (q (w 0x6e015801a814b 0x3eca015c18519e9 0x2ce22b844d17ba 0x4661e58b8307d9) (w 0x22c20a6c00d1b3d 0x11c207416f9cfe 0x351c5154047807a 0x208a0becc6301d2)) (q (w 0x4c5be41858686 0x13c478d84e10453 0x8a600b8228845b 0x532143c28b1645) (w 0x12e4114414d8026 0x1b14387859d0dce 0x17c430282068567 0x81e38e88731372)))))) (q (q (q (q (q (w 0xb1627384fb0451 0xce627184f50451 0x25aa161c2c30c79 0x85411643b186c2) (w 0x249a10ac71717e2 0x31845e3422d8d36 0x15646fc43b39b36 0x375401c86771386)) (q (w 0x2c1a1dfc9cb0d2a 0xefc40a83d38e3a 0x3a1dfc5dd0a92 0xc5445f440f8d2a) (w 0xc56007840f0072 0xc521c8c29f0721 0xc562ee83bf07a6 0x5121dfc98b10a5))) (q (q (w 0x41c25043d38e3a 0x2f740bd440f88e6 0xc64122417b8452 0x1d345128db3003e) (w 0x1bb418a89cb0e4a 0x7bc06244178c82 0x228c71288b2818b 0x2fe1ad80be88af)) (q (w 0x2c7479680070069 0x6c2438677082a 0xd66eb83a90ba2 0xd4234c6951435) (w 0x11d6246889f10ba 0xbfc18083770419 0xdde6c487990582 0x3c2253c3ab1e59)))) (q (q (q (w 0x2c424240f18d4e 0x314a058c6c709c6 0x22645a1883b121e 0x228c309810301fa) (w 0x1c6c38e88b3115a 0x6c45388b10e1e 0x14cc0a1452381d6 0x17ac1ea414388e2)) (q (w 0x1a8423583de8ab3 0x165e1fc8d2e8b27 0x165a2d9cbc90071 0x10dc555459789c6) (w 0x16de35385371322 0x2fd420883c90b79 0xe9423581df0906 0x16f63ad8e6c8b73))) (q (q (w 0xe22dfc53d1f01 0xf040b445c59852 0x18ce2e08dbc8bd7 0x386a31ec107093d) (w 0x2cfc015465f8782 0x1a7e25588a08ce3 0x3e72072c0e5192d 0xea432e46dd83da)) (q (w 0x36045a087988cbb 0x35fa37bc46b1bc6 0xe9437b8483007a 0x317c3538e311b16) (w 0x286c64f46f788d6 0x11e434588a50d1e 0x1bde69686f68e0f 0x141c1b1890f1ac1))))) (q (q (q (q (w 0x1a846c580eb097a 0x6c45386f71166 0x12f61dc8707115e 0x22bc35081031b15) (w 0x270c01c472d8e0e 0x1cb425e88988e7b 0x1a241e844bd8772 0xf4623c87071142)) (q (w 0x1c1e1e8868d113d 0x1a4c234472d915e 0x39e07380388e9b 0x1d6e369816f067a) (w 0x2884096846b1ab5 0x275c07588a10d3a 0x1a241748903115e 0xe44c983610e9a))) (q (q (w 0x1d364d589951166 0x229a3afc71710e9 0x22b439186130036 0x13bc7a048079166) (w 0xd7a42bcb691c62 0x39d4382435f88ba 0x1a4c44f48618c56 0x21d634888b090db)) (q (w 0x275a449c6931161 0x21b445848c58d2a 0x152406d85b89197 0x232c2358de307f2) (w 0x20ec1998eb487f3 0x226438a8981115a 0x36c46c883951686 0x205c58f87b7033a)))) (q (q (q (w 0x2c746b5848b09ee 0x392c5708e090cee 0x2f246938de30e6e 0x11e400d86b113ae) (w 0x16e64588a190072 0x1fd457f850704fd 0x1c5419988ad0c76 0x2c843a688b31076)) (q (w 0x1edc1ab8d911132 0x133427b8817163e 0x19dc58e8d6b0916 0x378c39b8e4b15c2) (w 0x1ac44eb8bc91a4e 0xe445083f50036 0x26ac45883f91432 0x16e43c587af0f06))) (q (q (w 0xe21abc8b10d2a 0xd5c45b40d981b2 0x11a21abc3f91142 0x20ea1fcc8b10952) (w 0x14c429988b31742 0x38b4080832b1c62 0x227c50d846b17ea 0x1fdc2f58e3088d3)) (q (w 0x1a8444984688b73 0x22c41ab83f91142 0xfe629c8e3086af 0x327c234c6911149) (w 0xd5e1ab88b11196 0x35da15ec2bd0071 0x19dc34286c10aee 0x233c0be89c30916))))))) (q (q (q (q (q (q (w 0x15de01c86b113ae 0x11a231dc31105c5 0xd5c45084a908ea 0x2b469e44699162) (w 0xe44eb81310256 0x5e60ca817888eb 0xe238ac1011c9d 0x72c01c41d583aa)) (q (w 0xc5e18b80388397 0xe216bc2d70071 0xc0c01c42db85b6 0xb6616c80388607) (w 0xe2070c0e10071 0xb7c01c42dd85ba 0x38e071803885bf 0xe2066c0cd0071))) (q (q (w 0x37401c40d581aa 0xb46168803881bb 0xe2074c0e90071 0xc4c01c42d385a6) (w 0x73e0e780388627 0xe2183c3070071 0xae401c43098612 0xd4e16383528573)) (q (w 0xe2166c2cd0071 0xd1401c42bb8576 0xd1e1a38038868b 0xe20e8c1d10071) (w 0x76c01c41d783ae 0x1d364da803883b7 0x77218dc2c70635 0xb3c01c41dd858e)))) (q (q (q (w 0xb5616a8038859f 0xe21a7c34f0071 0x2b3401c434d869a 0x232e5748038916f) (w 0xe23f9c7f30071 0xb1c3fd48cf95a2 0x23c65ec80388ff7 0xe2479cb870071)) (q (w 0x99401c48f7971a 0x23ee570803884cb 0xe247fcb1f0071 0x1cac01c49039566) (w 0x243e56480388e57 0xe248ecafb0071 0x2e6c01c496596ba 0x25de5c4803892d7))) (q (q (w 0xe24c3cb8b0071 0x34401c498998b6 0x1c2e385803881a3 0xe24c8ccab0071) (w 0x322c01c479d8f3a 0x26ce6c780389347 0xe24dacb630071 0x2dfc01c46ef8dde)) (q (w 0x270e69c8038936f 0xe20a3c1470071 0x15ac01c49c99bba 0x27466dd80388ad7) (w 0xe24eece450071 0x1d2c01c40c98192 0x204e40980388e97 0xe232dc65b0071))))) (q (q (q (q (w 0x399401c43818702 0x281e1638e149407 0xe2506ccdd0071 0x36fc01c4a15956a) (w 0x15162a280389433 0xe250dcc170071 0x30cc01c46bd8d7a 0x28b661580389447)) (q (w 0xe251dca430071 0x3a3401c4a439826 0x291e7708038948b 0xe2525cd990071) (w 0xb1c6d14a539c0a 0x2146428803894af 0xe2434c8690071 0x329401c4a5d9d0a))) (q (q (w 0x299e6b9803894c7 0xe2534c2c71db5 0x369c01c4a6b9dda 0x282e505803894db) (w 0xe2464c8c90071 0x2dbc01c4a719e12 0x29fe792803894ef 0xe23cdc79b0071)) (q (w 0x6c401c4a819a36 0x28de51b80388363 0x3dca4e2c9c50071 0x384c01c4a87858e) (w 0x5b60b68038951f 0x3e2a2aac5550071 0x194401c4a91858e 0x1dbe3b780388ca3)))) (q (q (q (w 0xe24adc95b0071 0x196401c4a939c12 0x2a6e1638dfa8cb3 0xe2551cdb90071) (w 0xb1c6f8485f90be 0x288651080389563 0x3d4239bc7370071 0x227401c4ab3858e)) (q (w 0x28e651c8038913b 0xe237dc6fb0071 0xc2c01c440d881a 0x4600880388617) (w 0xe2210c2c70841 0x2ec01c42038406 0xcbe19780388177 0xe200ac0150071))) (q (q (w 0xf5c01c46638cc6 0x27a64f4803887af 0xe2092c1250071 0x9c01c409d813a) (w 0x28ae5158038804f 0xe2044c0890071 0x141401c40ad815a 0x224644880388a0b)) (q (w 0xe237ec6fd0071 0xda401c4a6f94de 0x231e463803886d3 0xe221cc4390071) (w 0x98c01c472f8e5e 0xcce199803884c7 0xe20bec17d0071 0xb1c32e4ab598b2)))))) (q (q (q (q (q (w 0xe63af8038858f 0x1976491801b1235 0x29ba1d8c0ef0761 0x1d7e095812f00ba) (w 0x4bc065805d0f99 0x27b255cc9cf0256 0x1f243e649ed8ad2 0x1f24117820c958b)) (q (w 0x1f32117c12f0602 0xd0c36a4ac99ade 0x197400f892c8dab 0x2b3e2268baa959b) (w 0xd1615d834505b9 0x3c20a4c4bf0291 0x15946d28acf167e 0xa7c28d40f18a4e))) (q (q (w 0x106c2c0456586ce 0xebc34282cd0912 0x12262878f6c875f 0x19be1e38e910cdd) (w 0x17242cf8b7b0e19 0x19f424f8ddb0c5e 0xf1c355849d0d02 0x2b460f78a9e8b3f)) (q (w 0xc0a569c46b18bd 0x2acc2c04ae18612 0x120c245868101be 0x1f1614a87c49567) (w 0x257a4ddc00b1375 0x11ac4f84ae38dae 0x26bc5c7801293e3 0x120c1cd81010792)))) (q (q (q (w 0x11ac73680cf0016 0x2c1cd49f193e2 0x11ac4f884848737 0x5c07b89ae93e3) (w 0x2b9e4f884e909ba 0x37dc1f582830985 0x25ec34889530752 0x1eea574c00b08d6)) (q (w 0x37dc3ddc3eb0506 0x1eea576c46b0752 0x303c57444818902 0x164c292800b15da) (w 0x2c1148acf1652 0x27c427484dd09d6 0x26c41fe459395ce 0x2c1e0846b0902))) (q (q (w 0x2b9c4f885251c76 0x348a240c59308c2 0x230c24087db0d12 0x13ac26e84e90b26) (w 0x13bc594448193e2 0xc5c5f2459389be 0x2a1c2e58d088f77 0x248c7828b2d0fb7)) (q (w 0x4aa3ddc9230f76 0x270c285854f1026 0x1b2c29887029363 0x7c12a49f18d4e) (w 0x2d7c0a2822884ab 0x14fc3c84145938e 0x127c08e82da938f 0x6b4516411d9a62))))) (q (q (q (q (w 0x2ba633c82da95cf 0x2a52576c7571061 0x2a56095812f0196 0x2bce5b48f4b0acd) (w 0x2bd606b80cb07ed 0x77257dc33b18a9 0x15ec243802d04d6 0xb633a86771e6a)) (q (w 0x1e8c22783c511a1 0x1f3436d841b0026 0x11b40ed86bb0af6 0x144c24586770d02) (w 0xea444e85d11bee 0x144e48a80e1122a 0x1e8e35d871b1169 0x227618b8ae912d9))) (q (q (w 0x4c409681a70e15 0x5e4206893891a3 0xa6400d892d116a 0x2bfe5f28932881b) (w 0x243ff8b49081a 0x4b40d381ad108e 0x103618a88a10262 0x10362068699062d)) (q (w 0x245434d81db1139 0x103449589070e3a 0xc5c468896a920f 0x10344958695000e) (w 0x24aa206c907126e 0x2a3453748d18d32 0x19c003840d01be 0x241e19d8822881b)))) (q (q (q (w 0xc54450861b15fd 0x24e4495801b125a 0x24da18ac317070e 0xc5446b8b490d22) (w 0xc56495893511a2 0x285c10384eb1519 0x24cc2d588191272 0x24b445081ef0fb6)) (q (w 0x3abc18b88b50036 0x1caa103ca6111ae 0x1f6e19e818501b2 0x211c16081a71589) (w 0xd641b382ff05f6 0xc4435187db0d66 0x184c04788d71156 0x24e449985ab0536))) (q (q (w 0x1c7438b8721126e 0x6c49688a1040e 0x81e49a8315081a 0x1a542a28b4f0fe5) (w 0x1c7433a8937081b 0xc642e986c30d82 0x81e49a8315040e 0xc56369840d1269)) (q (w 0xc6418a86750d81 0x24aa18ac9350bb2 0x1c9418a840d8d22 0x272c37686d3040e) (w 0x375449a4315926a 0xc5618a8935142e 0x24aa359ccdb1269 0x216c49c84171192)))))))) (q (q (q (q (q (q (q (w 0x24d418c801b125a 0x105e359893308f2 0x1b94162837d0691 0x105a1a4c6c50dc6) (w 0x105e18a89370d36 0x17740e982451255 0x336c42d89331272 0xc5449b8417122a)) (q (w 0x24d418c801b125a 0x91451288d6848b 0x245574245926a 0x112c14e87de862b) (w 0x1e0a20bc5ab0c26 0x24a4359c76118de 0x91445081ef040e 0x1f6e49a801b125a))) (q (q (w 0x2bac49983170649 0x1ffc0d4882310fa 0x24d400d892d0fb6 0x24a428a82451142) (w 0xc4472e47df840e 0x1f7e49a87df11ae 0x91445085151a3d 0x24d400d892d0c26)) (q (w 0x24cc3f9c2071252 0x21e23efc18f0fbe 0x1c3c50b8e2911a2 0x24d449b87df1272) (w 0x21e670189348fbf 0x22d2464cb471255 0x24d2468c7df0da6 0x103620684790a26)))) (q (q (q (w 0x1034289c6931229 0x144a206c7df11a2 0x1a8c43986950ca2 0x144e2068847126a) (w 0x2b4450b86911191 0x6140c7801b125a 0x68428988d7126a 0x103442382451142)) (q (w 0x38a20c2c93501a6 0x24e450b892b0e1e 0x7bc19d8a9f0d32 0x235c289c01b125a) (w 0x63c49a8311062e 0x91445081a11046 0x61449b840d108e 0x112c3098a1e8fbf))) (q (q (w 0x57c49983010b42 0x1a8c72e80fb0572 0x91445082071252 0x103442381a50ffe) (w 0x24dc3ef885b1272 0x24d400d892d030a 0x23243ed88d69193 0x103442381a50ffe)) (q (w 0x24dc3ef885b1272 0x34723edc935030a 0x1f2c49985a10896 0x235c3c48e5d02be) (w 0x1f6c19d8513072a 0x24dc3ef885b1272 0x208c3ff8299030a 0x103442381a1034a))))) (q (q (q (q (w 0x24d400d892d031e 0x91445082071252 0x2ae44838770830b 0x24cc3f9884701f6) (w 0x22842648d531a2e 0x1a8c1888245030a 0x354c499440d926a 0x914450840d0536)) (q (w 0x103649a86a30622 0x1ffc42380fb1529 0x6740cf81971046 0x6141038929081a) (w 0x24e2206c9350622 0x24d4188840d10b6 0x24ac7148934881b 0x24e43878a170d32))) (q (q (w 0x2a1c3d14513926a 0x24cc34c892b0b96 0x235c0f785131032 0x24d400d892d081a) (w 0x103645a82451142 0x24ac3d18a871169 0x16842d585a71266 0x24d400d892d081a)) (q (w 0x21c2206c2451142 0x235c1b3899503de 0x24e407588ab14fa 0x24cc43c875f1386) (w 0x81c494801b125a 0xc5c0c282451142 0x235a289c935081a 0x3ac4558a7d0556)))) (q (q (q (w 0x6c496875f1386 0x24d42068317030a 0x144c14d82071252 0x2b220c2c2451142) (w 0xc52103c0e11bae 0x81e0b9820714a6 0x91616c86851bed 0x178464d42ab81c2)) (q (w 0x24cc49683a91ba2 0x1d7410f85b50b5a 0x1ffc58d82990f0e 0x6840d2804f1252) (w 0x384095812d034e 0x29f41558331030a 0xaae42381bf03b6 0xaac18aca2b1bed))) (q (q (w 0x1b8430642ab81c2 0x2914533826f081b 0xebc51583b50ede 0x9be0e8898705b6) (w 0x2d3c1378a7d0259 0xaac45089c90a8a 0x38418a426f81c2 0xb8c72888d68557)) (q (w 0x1f3218ac12d01d6 0x1054411831503b6 0x51c6fb81650cee 0xcc415582cd1bae) (w 0x9bc10380e110e6 0x2452103c0e1048a 0x61410382458d1a 0xaae15e82d884df)))))) (q (q (q (q (q (w 0x612166c0d90261 0x1a2c4954245848a 0xebe06d8df6862b 0x4c21dac31b0259) (w 0xed4004817f0636 0x16041388032876b 0x30d41da41d983b2 0x350c39142718e1a)) (q (w 0x1a544bd43b58e4e 0x151624487828a27 0x20c40ce833b187e 0x144c45c84f9128a) (w 0x257c457897512fa 0x2f42e6868f126a 0xe7434081d904e2 0x10dc1e284350986))) (q (q (w 0xfac1f885d10b76 0x375c20a8fab0752 0x2c33b867d08d6 0x1dbc20682dc886b) (w 0x2f40ec843503b6 0xfd41e284c3073a 0x17341f586810d0a 0x375c005841507e2)) (q (w 0x1b6406240bd8752 0x239445789751062 0x63c0df868912be 0x106c09480270b02) (w 0x51c07084f709ea 0x3eac34086770176 0x11b40a685cd0ba2 0x2f41ea80490e76)))) (q (q (q (w 0xfac1f885bb08d6 0x375c00584150752 0x1a5435689368177 0x11ac2e884f509d2) (w 0x2c20a83a907e2 0x11b405e814d0176 0x1a3c28941299bae 0x2ec09484210c0a)) (q (w 0xfc42e880bd029a 0x11b434083a91f56 0x2ee6eb800b082a 0x144a05ec4110a05) (w 0x2cc05e82c70ba2 0x2c6eb846d0176 0x3314209860c8253 0x39f46ea89e3039a))) (q (q (w 0x11b434086770752 0xd428941cd8176 0x11ac005812901b6 0x10b40064129839a) (w 0x4a63478128839b 0x135a147c28f1da9 0x10b40a642c7899e 0x17544f183ed0826)) (q (w 0x105423686810752 0xf5605d8dd70016 0xfb4503882d0399 0x2acc17741cd8d02) (w 0x19f40a683390826 0x2acc37442ef88da 0x79c07f804c881b 0x1d74753821911ca))))) (q (q (q (q (w 0x1e0c3c383591326 0xed44c28b1b0e1a 0x19dc1cf8975053a 0x2b5432542198cfa) (w 0x25f21dac6130a1e 0x8640ec83b504e2 0x202c418819b053a 0x22bc4a2897512be)) (q (w 0x11ac33b868f030a 0x13343408581037e 0x19f420684f908fa 0x66c14e83b483b3) (w 0x25d44af880b1062 0x8660c288af128a 0x76455580050d1e 0x160420684cd09f2))) (q (q (w 0x1a0433e867708f2 0x37ac4be41d988d6 0x1f443e3878d0912 0x257c405829d0c9a) (w 0x614457894512ea 0x10bc0ec85ed0d1e 0xbbc218843308a2 0x17442e685bb07ba)) (q (w 0xea409481cd0b42 0x1054235867d0cee 0x2c05d80b30886 0x4a61ea8dd708da) (w 0x7360f780ef1645 0xd6471f88e510aa 0x66c4be870d186a 0xcbc27c88310432)))) (q (q (q (w 0x257c4a28185099a 0x22bc4ba880b053a 0x1c0c1da897c83b3 0x110c0ec8729033e) (w 0x257c4a28185099a 0x22bc4ba880b053a 0x814344802683b3 0x184c04788d6804f)) (q (w 0x24b449989390612 0x9e01382071142 0x1e1c0df81ef1f29 0x94c2c088d71012) (w 0x1b6c61a88a10ffe 0xcbc10287dd0fe2 0x1c0c38683590e52 0x16842dd81d9004e))) (q (q (w 0x1144216842f07da 0xd40a6844f0862 0x4a40a380e10822 0x105405d80b307aa) (w 0x19f4340846d08d6 0x375c1d4800b0cee 0x2f7462b8228804f 0x366c1d481e509d2)) (q (w 0x22546eb82f300ba 0x114462b4035804e 0x2ee2dd8e708167 0xfac19c84b90179) (w 0x4041e4865f093e 0x1a3c47940bd80ba 0x144a094c3a9004e 0x3eac2088ac11baa))))))) (q (q (q (q (q (q (w 0x2f447985d503a6 0x22546eb82f3006a 0xea401383af1b36 0x38a428941478252) (w 0x74c443851283a7 0x74a0ecc123030e 0x12fc0ec8b470e52 0xce41148ac10972)) (q (w 0xf742168049008a 0xbcc01a8df711e6 0xea41d788951bae 0x9c6cd84110252) (w 0x76619c851283a7 0xdec105825118b9 0xa3c19d807283cb 0x1ecc3d6874f0f96))) (q (q (w 0x66c4b485110a9a 0x3bc40f2804c80e7 0x25f4362807310aa 0x10c4219880b0432) (w 0x108c228842f13f6 0x20c445781d907fe 0x17444a2897512be 0x110c0e983ed0b42)) (q (w 0x37dc06188f3022e 0x61402e80bb099a 0xbcc01a80bd0252 0xebc6cd88951bae) (w 0xd60a383a9004e 0xfac2e883c503b1 0x174094803507e2 0xea44798dd705e6)))) (q (q (q (w 0xd60138d9b112a 0xfc41f4805d0739 0xfb40378a9a809b 0x2c1ce890b0742) (w 0x22541d488f31bae 0x1ce01a85cd004e 0x272c18c866514d1 0x156444340bd9c2e)) (q (w 0xb435d86c10246 0x37dc1d788f3017a 0x138c25f84b90176 0x13422784110026) (w 0x366c0058dd7112a 0xfb402583c9004e 0xea401a85cd00ba 0x1cc00984e30a26))) (q (q (w 0x113c6cd841111e6 0x9c44a85cd009a 0xd400583a91bae 0xea401388f30d1e) (w 0xf2414183ec804f 0x11bc236814c805b 0x1ce02c8546806b 0x2ee36f8f631205)) (q (w 0x2ca05ec62d0cd5 0x231c036405980b2 0x2b7c13580730152 0xcec1458cd30f36) (w 0xe4c21887f50662 0xdd471f8f49071e 0x2dd43a983591a06 0x67400d885d0e82))))) (q (q (q (q (w 0x1b63208205115e 0xcec4eb81a51361 0x2d0c7a4838f0fea 0x8140ce847900da) (w 0x3ad4553406d8c82 0x67442e88bb0ca2 0x1b410288af0d46 0x27fc469865880e7)) (q (w 0x1cda054cb7506b2 0x234c15c838f0662 0x2a44598aeb06ce 0x814457819d10ba) (w 0xeec1de8c8e8153 0x1ce43f584970eaa 0x2ce1b080ef1f4e 0x16747c78e290c15))) (q (q (w 0x1a745ba870f19a6 0x1da43a380b31166 0xcd419f829f0522 0x22644c08e3d0662) (w 0x22a441d85110152 0x22bc0ce801b114e 0x37a2054c641040a 0x9c45240b38e32)) (q (w 0x4a629983f88187 0xf2459485310161 0x51e630885d0dee 0x4a411480b10939) (w 0xb246308ce11902 0x22bc350846b10ba 0x2bac40b412987a2 0x3d4a072c0e51366)))) (q (q (q (w 0x11ac0a3419b93d6 0x22246fb88a4828f 0x51c459851501ca 0x120445688a3097a) (w 0x11ac00d88a70592 0x20ec1e888af0d42 0x1646e940e58252 0x229475a89f70752)) (q (w 0x12f43098889120a 0x51c45688a31166 0x6c45382c90902 0x38b428381291076) (w 0xf4445786a101ca 0x1204451405988d6 0xf44457805906ae 0x1a54070847480b3))) (q (q (w 0x15da072c3d1034e 0x1c846e5412981c2 0x15720a3c3d1115e 0xf4c0a381d3959e) (w 0x394007871d09d6 0x2bea072c3d1115e 0x15920a3c36101de 0x1c8445988ad0a3a)) (q (w 0x51c44c8a610e2e 0x6ac3fa88170676 0x22840c781ad0252 0x20ec1e888af00b2) (w 0x117c36e412981ca 0xe3c75a875b02de 0x1fac3c6836705f2 0x22c402c88a1161e)))))) (q (q (q (q (q (w 0x7640ca8eba83b3 0x1c8440388b3115a 0x157c2b0871d0e2e 0x20ec1e888af0252) (w 0xd9c65b412981ca 0xec444c41d9961e 0x16445080390622 0xf4445783870d3a)) (q (w 0x16445081d91166 0x205c0b788b10326 0x20ec09484eb09da 0x15c467940e581ca) (w 0x1fec5fa8687090e 0x6c0c380990296 0x17c46e9843f0d8a 0x1d04387885d0d3a))) (q (q (w 0x216c4eb831113b2 0x228c2348b7506ea 0x2661e888af01ca 0x6943fa8eb51e8d) (w 0x20ec3c487cb0132 0x2bec0a38db101d6 0xc444eb88990676 0x228442d89d90b42)) (q (w 0xd640ce814f00b2 0x18a4456861116ea 0x217434e85f11ba6 0x228c23487410e1e) (w 0x2661e888af01ca 0x22b43c180730151 0x22bc23486a30592 0x228c02c88a107a2)))) (q (q (q (w 0xb244568f6d01ca 0x11a400d88a70d46 0x16457b83d1115e 0x39445180991166) (w 0x1e3403680a880e7 0x6c4538d610fd6 0x2bdc45984691142 0x2d0c07288a300b2)) (q (w 0xf44457809900e6 0x2a1c34c88a480db 0x22b438d82c90b66 0x228c234806d00e7) (w 0x1b61e888af01ca 0x26616486771ccd 0x22cc4358dab1075 0x217406d89a10e1e))) (q (q (w 0x226427c801b114e 0x1b440b8099115a 0x228407288a308d2 0x2a61e888af00b2) (w 0x2a2014c69d0051 0x4a61e888af14c2 0x1c6c452869910bd 0x11a403688170252)) (q (w 0xf4445780e51146 0x22f450384828253 0x373409485d10752 0x205c27c80a90d46) (w 0x394451846900da 0x159a036c3d1115e 0x2a62cb8acf0246 0x3dc438e84eb123e))))) (q (q (q (q (w 0x9c1e888af0c82 0xc5c070833281cb 0x36c47a4833b0fea 0x1fac6d5878d102e) (w 0x1bb41b182b71ac2 0x16400d88a710ba 0x22bc320806d0a0e 0x394451889907a2)) (q (w 0x22cc38785b28253 0x52e1e888af0252 0x16fc0ce81471075 0x228427c84f5102e) (w 0x9220a3c06d00b2 0x268406d8a571522 0x52c0a3879516ae 0x228c09488b30e1e))) (q (q (w 0x190400d889901ca 0xe52072c3d1115e 0xadc0d28eb50a8a 0x2fd43878e471166) (w 0x67419d8a610622 0x1b402c88a1102e 0xf44457801b114e 0x4a606d854901ca)) (q (w 0x51e1e88a61115d 0x4b42f4805d06ed 0x1c3c15b831101f6 0x16400d8129028e) (w 0x22bc07286a300da 0xada094c54907a2 0x152409489b70ca2 0x9c036805910ba)))) (q (q (q (w 0xf4445780e50d46 0x1645a488a280b3 0x1cc1e888af01ca 0x30c43a83d1115e) (w 0x1b635188bc80b3 0x22ba039c05910d9 0xe32061c7070992 0x39614b864704b6)) (q (w 0x20ec2e8882d0b71 0x3b6405241299552 0x102c26a87c1102e 0x4a41c486430a9a) (w 0x19ec4518f490fea 0x17b437586e90e3a 0x954450856d1152 0x3944588059113e))) (q (q (w 0x12d471840e58662 0xfc41f983c1074e 0x17440358a2117ee 0x226c4548447088a) (w 0x6b42b341298886 0xe2409488a30e3a 0x191432384431d6a 0x95445088b101ca)) (q (w 0xc5a072c059113e 0x16444f8d370d36 0x1a6c03e41298d42 0x4a44518db1102e) (w 0xe341c78eb5031e 0x95445088b101ca 0x1f63c68059113e 0x1f2072c6a106b9))))))))) (q (q (q (q (q (q (q (q (w 0x22645a18b6103e2 0x1fa43e587af0186 0x1bb459987eb0fce 0x1cc38388af0c26) (w 0x30e34d8a2080fb 0x1c1c457807d0b42 0x227c03982551142 0x1c6c3d0407380b2)) (q (w 0x16444f889300fb 0x227a094c073115a 0x20ea0a3c059095e 0x215c4f7818f0982) (w 0x308c4df83310cfa 0x228c38f85571a7e 0x22c445085fb028e 0x4a445785ff04aa))) (q (q (w 0x1cc4568059113e 0x263c1ab88a280e7 0x14c43028e308253 0xa419489b90a6e) (w 0x21740a388af08d2 0x51e03988b300b2 0x1c4c35385270be1 0x224c02c885d0652)) (q (w 0x1cc4598059113e 0x38a2039c1471146 0x5c20a3c69d0e2e 0x22ba0a5c07701c6) (w 0x16444f801b0d3e 0x2cfc015879882df 0x12bc451805f0366 0x6c4578059113e)))) (q (q (q (w 0x229c0b783c70b76 0x1f4094407380e6 0x1a8429184a080fb 0x141c3408129918a) (w 0x1a847148ead00e6 0x4a20b7c707115e 0x38a475680730a0e 0x4a638388af0d42)) (q (w 0x20ec0bd85151145 0xb46398283074e 0x8c5e7402d8a0e 0x61e1d685d10b1a) (w 0x15fc59480230a5d 0xe7c1d6857b030e 0x4a42398471005a 0x22bc03e85d102de))) (q (q (w 0x1cc283885d0e0e 0x17442348456805b 0x1cc283885d0052 0xb6016872d1166) (w 0x227c01688c11141 0x12bc457402d80b2 0x16444f84c900e7 0x273c2c6831a80fb)) (q (w 0x1a84558412980ce 0x4a43cc893101ee 0x24c407b80c08253 0x163439640c188e6) (w 0x2d1418d416f80ce 0x38ec0968187885e 0x3020f2c10100ba 0x794094879902b6))))) (q (q (q (q (w 0x61c71d40c1805a 0x58c6bd809f00ba 0x2882060c02d0182 0x5bc06041298ba2) (w 0x139c27d82c51652 0x22bc2348adb0252 0x1f425488a1095e 0xb402c889f10ba)) (q (w 0x227c34d812880fb 0x1404194807300b2 0xb402c889f00fa 0x230444f40738a92) (w 0x1384718407d80b2 0x1cc451802d09e2 0x39435a8e288183 0x1f445086a11d5a))) (q (q (w 0x56e39680731146 0x3dc3cc83ad1d21 0x304594844d135e 0x17c0ad84f109c2) (w 0x1cc451807d1142 0x227a016c85d005a 0xb445280590d2e 0x1c4c43f81d2805b)) (q (w 0x137c03f40598a4e 0x1f62778a4c80e7 0x35b203fc09b0511 0x23d204dc8f50036) (w 0x1c4c5f540c18a3e 0x58e0d38c6c82b7 0x351c24588fd06d1 0x5be28280e10e7a)))) (q (q (q (w 0x38415c83090cb5 0x1b9462586e6830f 0x860108b2a83a7 0xb20f2c1e71a81) (w 0x2bc446a420794da 0x249c00f89388433 0x235425588d684b7 0xa0e1e3854a84e3)) (q (w 0xa263fe801f0ffd 0x13fa147c6b10309 0xd4a148c3f507fe 0x94415982291efe) (w 0x3d6c5ba8355048e 0x1a74362801b0492 0x24c75442498e1e 0x9160138244852f))) (q (q (w 0xa76137830911ad 0x91612283151269 0x1a2c49a42b3851e 0x24ac177c28f0593) (w 0xca641c83ea85f3 0xb2120c2410059 0x1a1416c41d183a2 0x33415e82da865f)) (q (w 0x1c043c782f28673 0xd56613825886a7 0x242a1abcccf18a1 0xaaa1aec09f1446) (w 0x28b440542ab819a 0xdde0818a4a86eb 0x242a1bdca3d0945 0xfaa1c3c0f70202)))))) (q (q (q (q (q (w 0xe2624d84991632 0x4b4020832f0945 0x19fc16c40418202 0xebe3bb802c865f) (w 0x35bc098802305e5 0x16846c2895e8763 0x85e10b821f03de 0x248a10fc9c30a9d)) (q (w 0x16c01643bb9116 0xc1615c830480b7 0xb21dec02711b5 0x6cc1a9423d847a) (w 0xc2448e4353891a 0x2c459443d18206 0x2c61e4846b1ca6 0xf4e0cc81930fdd))) (q (q (w 0x8d21bac3751215 0x3fc00c88fd049e 0x12ac3fe424f81ea 0x621eac7ff1016) (w 0x20421eec7d9033a 0x4aa1f4c19d032e 0x64c42143f381b2 0xfe606e80cd0032)) (q (w 0x102e42284ab108d 0x210c0cc80610fdd 0x1843f6440d9022 0x10340c981950032) (w 0x4ac6b7813101ea 0xf4c5764019831e 0xc0409280550d46 0xfe407f87c9025e)))) (q (q (q (w 0x63c15c801901c2 0x63c72340198612 0x12ac47a43d38612 0x26ec2018aa314de) (w 0x204c1fb82f307fa 0x2c17080dd019a 0xc2400c83d31dce 0x3641848ee68033)) (q (w 0x23ec1b843d38032 0x2c2a1fcc2b90eea 0x103600c80d90612 0x63c42a819506e9) (w 0x2a8c4b282f286eb 0x93a209c3090572 0x102a127c8ab0956 0x18421c83d5032a))) (q (q (w 0x3d42098375049e 0x63c206810301fe 0x640a7800b0612 0x6406c813107a6) (w 0x210a00cc309031e 0x11da127c7d9032e 0x3d41278a2d1cc6 0xc240c780fb01fe)) (q (w 0x664412424f8032 0x292c53889a51002 0x49c030802315d2 0x2c184818f01ba) (w 0x1f62030c24f0032 0x49c1b483f90456 0x49e005830901b2 0x63c12783090255))))) (q (q (q (q (w 0xda66af83dc8457 0x664400822b019a 0x63c4248127104a 0x18412780190612) (w 0xfa41b489a4824f 0x6418480d9019a 0x93c0938b0b00c2 0xfcc41240618612)) (q (w 0x93c0308193032e 0x660c783090032 0xb2030c26b116d 0x2c424e4127944a) (w 0x17340ab419988d6 0x1c7c03e415788c2 0x8ae362858a80fb 0x93e46b82051b65))) (q (q (w 0xda629885370451 0xc6c6c18d5f0fa5 0xc6e07e81890352 0x283c0c5815d184d) (w 0xd4402288cd00aa 0x127c25080a1073a 0x3f40d480290d42 0xf3c4a040298312)) (q (w 0x1540c68d0104fa 0x1f4c128809300f6 0x3640a581a302e2 0x624014831b069e) (w 0x3f450881a910ca 0x34040d480a68053 0x282022ca110a72 0x1f4a049c0fd0352)))) (q (q (q (w 0x2bd40b580930276 0x1ec0d48865008a 0x11650885391a02 0x15c09e815d06a9) (w 0x1140148a0f0316 0x6a443280db1b66 0x3a4c046805501f2 0x36ac6d9405580aa)) (q (w 0xa5c0d1405790ca 0x1f4c03480d700ee 0x15c02281890052 0xa60d4886500aa) (w 0x11627d84e71a01 0xbcc56d81bd1215 0xe844ef82f280ab 0x23cc3d38e9b0736))) (q (q (w 0x15e005839f0736 0x100c02b8055176d 0x277c00583fd07ee 0xbcc1d0839b0f4e) (w 0x15e2ed802c80ab 0x2b3a03bc0170299 0x1b3c0a1407b88c2 0x24e29c810c811b)) (q (w 0xc12050c7dd1599 0x168c30a40a78612 0x43608f843881af 0x398209dc5370b3d) (w 0x9c2aa413d8036 0x22618480888287 0xfea0a5c3091121 0x1a8c31d414d8bc6))))))) (q (q (q (q (q (q (w 0x5166d2814482bb 0x256a0b5c01b14bd 0xcf454941718036 0x5e614f81788313) (w 0x61a0c5c1950721 0x16b40474187804e 0x68e0058348831b 0x205dc6e10175)) (q (w 0xc8c1974001838a 0xb20dec67f11f6 0x94636181c58632 0xb214bc5d90059) (w 0x72c01642a98552 0xc162e9802c8397 0xb218cc5dd0059 0x1754016431b8b9e))) (q (q (w 0xcbe2e1802c8647 0xb21a4c5c90059 0xab4016430f861e 0xa8e151802c855b) (w 0xb2150c2a10059 0x1bc016406980d2 0x196032802c80df 0xb20e7c1cf0059)) (q (w 0xc1c016430d861a 0x7d60fa802c860f 0xb20fbc1f70059 0x7fc01641f983f2) (w 0x8de11b802c83ff 0xb2111c2230059 0xc4c01641fb83f6 0x8ee11d802c8627)))) (q (q (q (w 0xb211cc2390059 0x84c107402d847e 0x82e109820a841f 0x832104c2130411) (w 0x84c0f0420d8426 0x77610981dc83c3 0xaba11fc2130569 0x84c2ef42af8426)) (q (w 0xad61c482b68427 0x15ec2bf826b03b9 0x9ae0e286c083bb 0x1bc1f642b78d42) (w 0xe6c1ce805706a3 0x1521aac2f30016 0x9f410443758d12 0xae418487368713))) (q (q (w 0x71414b8f028723 0xc5c0ee8e9a879f 0xdd448583a10736 0x12a43e6435586aa) (w 0xf7634a805487a7 0x1e941ee8a2107a5 0x1b0c39087d9080a 0x1b4c1cd82f306aa)) (q (w 0x100c1fb839f00aa 0x175c1ba890b0016 0x15617983751216 0x188c005839d0b29) (w 0xcbc3d483a105e6 0xbce3d486a505e6 0x1521aac06f0059 0xa8c12c437583f6))))) (q (q (q (q (w 0x9dc17d439b8552 0x223427e427783ea 0x38f21cec3ff07ea 0xd8414d8ea71402) (w 0xf4e00384a68743 0xf76037805707dd 0x2152060c5250181 0x414145897d176a)) (q (w 0xbf417d82390d52 0x152082c1fb0eea 0xfb6751812f01fe 0xfb41f9c05b00a9) (w 0x3554065805487ef 0x2abc081812f0256 0xac467a805487f3 0x16ec2b4853f0862))) (q (q (w 0xac61e386ab0f22 0x16f469684e50281 0x3d402a414195a6 0x3cc02a43fb81fe) (w 0x9c1b240f981f2 0x29041bc820c86cb 0x1540d982c10fae 0x4b4033806f00ba)) (q (w 0x1a3448b43798206 0x78a1ffc36507fb 0x100e1b08b0d1402 0x264c1b0878303c5) (w 0x3ac07e82eb1092 0xbae18282b683c7 0x129405b847300a9 0x100c4248a5b1352)))) (q (q (q (w 0x250c4a381ef03c6 0x1324165870f11b2 0x24f434e8e290252 0x245a0f1c9450036) (w 0x101623582cb8d2e 0x251a205c31111b1 0x16f4165440d8d22 0xb2a209c40518be)) (q (w 0x128c6a78a3d14a2 0x317c20989f50d9a 0x21dc0f1893b080a 0x1daa0f1c9450d3a) (w 0x832165c1c50632 0x1941f944059a1a 0x9c34989168827 0xd6c000441b9276))) (q (q (w 0xd841188aca8003 0x9c2d2423183de 0x10c6013893a8843 0x1a14237815d00a9) (w 0x34ac00080c482bb 0x10c2000c2e7183a 0x83417e44318d22 0x2cf2219c8ff0f6e)) (q (w 0x10ca218c3170862 0xc2415c839105c6 0x2512171c0e10d52 0xd944a244338d16) (w 0x10c6210843106cb 0xff221ac68d1289 0x276435a43fd8862 0x1a742e88b471c52)))))) (q (q (q (q (q (w 0x3b621880ec886f 0x2cf221cca6518a1 0x251407683170d26 0x3b6218891707fa) (w 0xf2e1e581ff0a81 0x6ba1fec1cf0a09 0x10c6096812b00d2 0x37408a868506f5)) (q (w 0xdee15582df05ae 0xf61e4803d1b15 0x171c28381e71981 0x184c53289ab1666) (w 0xd9c12b8800888b 0x20944b381a9089b 0x116222bc0ed1292 0xac222cc3a70b9a))) (q (q (w 0x1c6c20644698366 0x168c2d3894304a2 0xffc4a2801b127a 0xcc4568440d8b42) (w 0xb6c505818f03a2 0x245a23ac6790262 0x1a5423a80e11182 0x34c36086a11252)) (q (w 0x6c49e80ed1292 0x103449d815f11b2 0x34e1ff89450b42 0x2b6c17585ab1285) (w 0x34c4a380271056 0x6c49e840d1276 0x2362069c3ff128a 0x184c2e8815f011e)))) (q (q (q (w 0x24f407689491286 0x1f141c9408f8036 0x1e0c0c7878108ae 0x40c22287090966) (w 0x6c49e893f091a 0x250c14d80ed1292 0x1942206c9450622 0x21dc1b388490d32)) (q (w 0xfb223ac0ed1292 0x1e0c1c9818f1d6e 0x24a441584751226 0x23643518311081a) (w 0xa6c047893b0c36 0x24f407689491286 0x34c1ff89450036 0x10844e2408f928e))) (q (q (w 0x175c648871b1056 0xffc4a28947011e 0x1c6c14b8250811f 0x9c03c893a81a7) (w 0x236435089291056 0x250c18c815f0d82 0x251c0478a7501a6 0x6c49e80ed1292)) (q (w 0x94203cc3ff128a 0x1904392808f8632 0x15f21f6c0ed0da6 0x744206c2410cc2) (w 0x1b0c01389170d36 0xa5c53a86c10cea 0x251403c83ed1286 0x1a4449d43ed87fe))))) (q (q (q (q (w 0x1e21f6c07907da 0x20dc03644218d2a 0x3b4351842112da 0x1e436983ff128a) (w 0x1086349807880db 0x4c407582e508ad 0xd8c41280d9025a 0x23640f780ed1292)) (q (w 0xfb400d893d00da 0xb961ff8945062e 0x3ac0c78a8505d9 0x245c070812d0262) (w 0xc5c17283430842 0x3b44a4836300f2 0x24f403688d903de 0xfb41ff89450036))) (q (q (w 0xb7a036c0790d2a 0x1b0203cc0dd039e 0x295437942e58632 0x77634081dc87db) (w 0x2caa010c0250041 0x41c6c583db1e9e 0x84350803d0fb2 0x2bc65e402580da)) (q (w 0x11ac5958d950306 0xf6c6c540af8d42 0x9405789f50d42 0x1a84010803d0fb2) (w 0xd9403680ed10ee 0x96184872a8043 0x30a01ec05d00d9 0x8448b86a11ab6)))) (q (q (q (w 0x19c3ec847313ea 0x245c21a803d00da 0x9f410640218042 0x9c415403d85fe) (w 0x8449d841b128e 0xb0401e8300815f 0x17403387d901ea 0x1b418886a30036)) (q (w 0x1d6201ec0af0866 0x32fc10e848f19ce 0x2002061c1ef0b4e 0x24f4061829900d6) (w 0x236434589450036 0x3b44a480af007a 0x84494806d009e 0x4c2010c06d00de))) (q (q (w 0x3cec11e403d80ca 0x7d412c406d8482 0x2bf41b982bf05f6 0x30e1548240815f) (w 0x152076c1d11429 0x16c03282370672 0xea40ee8482820f 0x10b426341838ba2)) (q (w 0x240c208886083bb 0x1b14300822b0dc6 0x15c31183ca846f 0x9640e5824084fb) (w 0x3bca01fc1f7007e 0x74a154c32f03f2 0xb061bf8f8f063e 0x367420a8df500a9)))))))) (q (q (q (q (q (q (q (w 0x5c02a436588e6 0x137c006c00d0026 0x1494608401389de 0xdce00985f0802f) (w 0x1b1455283650581 0x10fc2db87c3050a 0x5fc29381bb0026 0x2c02c85931722)) (q (w 0x160a02cc0f10e62 0x152078c31b03a2 0xaba0bfc8f900be 0xfc11d427984f2) (w 0x13742908562807f 0xb06295800c855f 0x22da1b2c06500a9 0x334185437f8396))) (q (q (w 0x25941fb40f581ea 0xdd21d4c2b90626 0x3d4185886901ba 0x4921e5c3130d52) (w 0x44618381fb0222 0xdfe183834d06fd 0x243c1bf820703a5 0xf6e183800b0d8a)) (q (w 0x1fe441f80450051 0x4541d440299036 0x1aa407683cb01ea 0x8dc0064045861a) (w 0xfc1b282408753 0x36453883450546 0x74418983390636 0xd96189826e868b)))) (q (q (q (w 0x17ac07e86cd0019 0xfde14f8f468797 0x2ba02cc71300b1 0x9d448143ff846a) (w 0x744120837b047a 0xdee189806f0646 0x342988a5d0169 0x1c440a1823719e6)) (q (w 0x2d6353879d0c9e 0x1bf2061c1cb0185 0xb321bdc31306f6 0xa8c12042cd8356) (w 0x2fec437837a8823 0x2de4346868f0d4e 0xdec05a8b7886f7 0x2d6346868f10de))) (q (q (w 0xc4c166441b9306 0x1a3c20d82cd80de 0x1ec43f8b788843 0x8f4036804b07de) (w 0xc4c037832303a2 0x87c4e0442d8d1e 0x10b45fd421f834e 0x1c4c1ed442d8836)) (q (w 0x72c0e783fe87b7 0x204a1ffc31310de 0xc4c434812d03f6 0xbd413082388867) (w 0x1c142a9870c85eb 0xbf40f384270c22 0x101c1ea829f05ea 0x204c03c89c315ce))))) (q (q (q (q (w 0xffc21980ff046a 0x24641ed89250bde 0x10b435482b9008a 0x1ac403783130836) (w 0x16a405a886f0d1e 0x1084346891b1242 0x8f4025806c808b 0x1c6476083dc8097)) (q (w 0x204c0de898308c2 0x2bc12080ff0546 0x30c21686a907fe 0x21bc347806f0626) (w 0x11402b80b50d1a 0xd441d68352808b 0x7fc1e3834900de 0x292411440b593ca))) (q (q (w 0xd240378d2d0276 0x11c1cf41bd878e 0xa0c5c8802b08e6 0x20e2015cb3f078e) (w 0x1bc0dc83531a5a 0x188c319827d065e 0x11e64a8681078e 0x3ce09880f30825)) (q (w 0x32015c3490055 0x193c388823713e2 0x8de15d82d68373 0xa0e02d806505e5) (w 0xb216bc6a51999 0xb619782a303f2 0x376c12c82c305e5 0x7442f089ed0552)))) (q (q (q (w 0x1a94376856904c6 0xdca154c27d065e 0x149c35287131452 0xae005802a8587) (w 0x23ac1d442f3808a 0x2c15442f58e32 0x269c03783f08553 0xaa4447800d08ba)) (q (w 0xaa64cb871905ea 0x260a17ac37b1305 0xbcc02282f5008e 0x1ec310877285e7) (w 0x28a4039887f0dc6 0xbd449087130d8a 0x1a3403780450692 0x1a24492407386f6))) (q (q (w 0x260a039c68d00e6 0x188c19782f30552 0x114352868f00e6 0xee421c40458016) (w 0x10243234073893e 0xaa630887bf0ab6 0xbce2b485bb1059 0x1adc0c783591e5d)) (q (w 0xaa464242f5987e 0xe4c14a8359017e 0x3741cf40bf8536 0x1bc41bc8d751a1a) (w 0x2f0416e42958612 0x1840e940e381c6 0x1c4c362890f13e6 0xda437f822a80c3)))))) (q (q (q (q (q (w 0xf4414a8303069a 0x2494081868f0612 0x1a3446a86a70016 0x445fd41d38d12) (w 0x1a042398a3d0782 0x2c25086cd093e 0xd8466c40118d4e 0x3f4422822b9c7a)) (q (w 0x1624173429581d6 0x264c345891905e6 0xda471e83610f06 0x1a3c14a80110f2e) (w 0xa6c48b81d30dda 0x1a3449280451242 0x36406886b88023 0x1a2400842958342))) (q (q (w 0x46431882088023 0x1e444f285bb0ad2 0x27ca08cc6a7074e 0x246c48181ef1f32) (w 0xb0c14d8611050a 0x249438981bb0e62 0x1a3449085b50016 0x1a3c008804503a6)) (q (w 0x6ee4c180118d12 0x74e4108f1f1f11 0x1b942ba85790099 0x3d448788b70b8a) (w 0x1aa415c830900c2 0x21fc03d86c50e26 0xd840778c2e809b 0x1a3c0c9804d11aa)))) (q (q (q (w 0x1ec539884503a6 0x2494389829b10fe 0x4448a89210016 0x1a2402281bb0d1a) (w 0x1160818ae08023 0x1364b7894f0711 0x5440dc862b1205 0x14c40b540618d4e)) (q (w 0xf5c2fe800d0d96 0x1363118211009a 0x1a3c5fd814316f1 0x42a008c0110016) (w 0x286407086df0082 0x394c1b481988287 0x28f20a8c00b0d4e 0x1bc2f484a31d7e))) (q (q (w 0x666235830d0206 0x2ca20dcc4e30019 0x16f40a08a3d14a2 0x77a0a0c00b15a6) (w 0x50450d82bd11da 0x12746798a3d1486 0x5060138a0d1c5a 0x1a9c24e80b10139)) (q (w 0x2c347801108d6 0x1a9c64381408163 0x1a3c369800b08d6 0x4424080b10022) (w 0x37e06f80548163 0x11ac0a0c0e11bc5 0x74e52780548377 0x84602b806f0e65))))) (q (q (q (q (w 0x44235868f0281 0x2c429b8531001a 0x50676989268163 0xa1630f836f1465) (w 0x1ba2135c31904d5 0x6f44af42a98cfe 0x18144e6882c837b 0x18e426583e28587)) (q (w 0xada173c00b0d4e 0xafc17f42b7852e 0xafe005837104b2 0x20a2181cb0505c9) (w 0x2dc02a436981b6 0x6a454540b7910a 0xdce18883f886df 0x25421bcc88b11a9))) (q (q (w 0x40c1b9437b8d32 0x9d613a820a86e7 0x24f21c4c02712a9 0x1e0c226416182c2) (w 0xdcc22289670352 0x21c46c81030622 0xe3a1b9c5ab029e 0x117c006438f9576)) (q (w 0x7bc201439f88aa 0xf5e043865c8753 0x2bcc2b0845d0181 0x1a6c49143db8e3e) (w 0x308c00b800c87f3 0x192a00bc71f06be 0x131447a42938526 0x321afc32b0942)))) (q (q (q (w 0xb9a1ffc4f709ca 0x152173c64f1e16 0x88465a8ce10b7a 0x32110c46b0d5e) (w 0x24bc006440384e6 0x2c12c4409935e 0x106e005890284b3 0x207a210c00b1805)) (q (w 0x2c45c44278016 0x10ce00589b4885b 0x328221ac00b1651 0x2c50d443f8016) (w 0x11560058a42889b 0xdc222bc00b14c5 0x2c6d543718016 0x117e0058c4288bb))) (q (q (w 0x38fa23ac00b0c91 0x2c20a44778016 0x9860058260882b 0x90a23ec00b1e71) (w 0x2c12e42438016 0x226005808884bb 0x164a0b3c00b02cd 0x2c44144838016)) (q (w 0x2ee00580ba8913 0x2ada24bc00b1479 0x2c0b7449b8016 0xf4600583d082df) (w 0xe6a1a2c00b0689 0x2c01f439b8016 0x2be00580ae807f 0x662030c00b00c1))))))) (q (q (q (q (w 0xf1c338400b8016 0x129622287c68333 0x129e36384bf0dd1 0x184c22287c707ed) (w 0x12f629b839c896b 0x1a644a9802707f1 0x184c252864a87f3 0x12fe3b28766894b)) (q (w 0x69c51a44c18966 0x131634889528987 0x66a263c69112f5 0x104a0cdc1970a2a) (w 0x32e097812b0196 0x104e22783c107b9 0x1ebc61c84490509 0x1e0c3c5861d1356))) (q (q (w 0x65c14c8257120a 0x3832142c3670a2a 0x1b3447a444983de 0x181c23b44bd897a) (w 0xc3e18783ae88ef 0xdb2267c69b1235 0x65c22444d58676 0x10541d386f88893)) (q (w 0x26a41e5868108e6 0x9c00d84ce89af 0x9c043822c89bb 0x2c6c0ce8028845b) (w 0x161c3de878d187e 0x20b434084a30772 0x3f42f587f7001a 0x23a47c2821b107e)))) (q (w 0x1a842e884c9045a 0xb0a014c5ab0536 0x17ac3fb800d058a 0xe8441a8859045b) (w 0xcec19885d1010e 0x38a42a487250052 0x2c38d42 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,51513588709714660182604864364451536934),(1,968375085626007700),(2,139649050722388),(4,963870386419851397),(5,1108003720128815144),(6,14631420108),(7,138555177050236),(8,17114497145),(9,139103322218702),(10,127008962437172),(11,9335137992517187502295),(12,12281348129),(13,2040039),(15,16979255381),(16,1835104),(18,9372053975568166846516),(19,1876181),(20,345768926677927209674460056148795697045545),(21,1148544913673740328),(22,8892371076208741384232),(26,117112150016204),(27,1468220762757849097),(28,1148554810687758388),(29,1491011),(30,828750302299594792),(31,574460400068223070638363279400),(32,74356870853029284300251188),(34,1108003718585311284),(35,1148550411634532392),(37,574473698805677192465142054952),(38,42374254129621236521009432375197073449),(41,139654150996065),(42,9798992004),(43,16175145000),(44,1148557009308360919),(45,9195020328),(47,125909182636167),(48,9408979020804116897844),(49,959381083127947397),(50,9195003944),(52,9731907624),(54,574473698252265853157117050920),(55,1122344),(56,4685981958661636284457),(57,1022605575765488267806602879017),(58,226503556562992),(59,119860929085644),(60,846777893941313576),(61,15101280465),(62,1139543211977056444),(63,4827723574395753611402740665286790),(67,572019281995685929),(68,1107994922022248500),(70,990912328974688415),(71,17181909032),(72,4422080338314117699579800034803847),(73,118211392823431),(74,1148544912465322129),(76,1139547611097374877),(77,981897982155620454),(78,16912449588),(79,118209849327751),(80,1139537163924963430),(82,9187446908948635852852),(83,127005875036212),(84,5192923328738667936555834057105557),(86,959367884894674996),(87,9408668240540165390376),(88,17114521721),(89,1148550411231813822),(90,127008962699304),(91,7932820613957216796818),(92,116558836178974),(93,626470506219318860588716105780),(94,72846488539933675336630447),(95,2256072911878318934955154245930838851914728757745118609437),(96,9150598493086072537208),(97,72846340749789057327202344),(98,10920981455022487576612),(99,9371648620261259255829),(100,140754200223796),(101,828750302903713832),(102,10000425012),(104,968361341596360756),(105,139104932995112),(106,117107988783156),(107,13208377720165559361615),(108,10537312308),(110,10000310324),(111,117107988775046),(112,14295408692),(113,66497856856305024539598900),(114,1139547610292166871),(115,117108525670452),(116,117107988668468),(118,8449437548705657290792),(120,8892393618947298459688),(121,6789122482486803333160),(122,1107986675685023796),(124,10671546500),(130,1520377768227550887526709376827385141229256069179943223328),(131,1049439877441421352),(133,64987621964039613358063668),(134,959349742952816692),(136,968374534258720808),(139,67),(140,77077544427637189627002921),(142,67103315980366511281963060),(146,7932928714642998607924),(147,16711606312),(148,136904567349300),(153,572013783833567273),(154,140202833797267),(157,140203236450511),(158,77380661420850671200747726),(159,3837386676580274069545),(160,9371900838335818244189),(161,77682819070744941636812852),(162,9445872500154973216928),(163,140204444524769),(164,995397782834741403),(165,8523220002706821922868),(166,38085258954455229361668140),(168,1148557009308278997),(169,1139543212245655728),(170,132506654990502),(171,1139543212849668321),(172,9445881516150522241184),(173,77078356133923176916361364),(174,9187437931438745485444),(175,16712007863),(176,1139537160098857056),(177,1139543211977121951),(179,1139528917520408735),(180,118211393142943),(181,77078319285472674971369662),(182,626465669482802030621150445620),(183,120960574742580),(184,9371986438064416743476),(188,572019281995489297),(189,72544109479557728331432071),(190,990909028358987828),(191,1085493419378925714),(193,75264081870705449968771113),(194,14362280022),(195,117110270509108),(196,828760196360339517),(197,11806488226453222842385),(198,4686017990757190131753),(200,140203907621023),(204,1044962122244219013),(205,38387564200849228763365407),(209,633902378470275652120839708829),(216,9335097462319832473652),(217,15503909011),(218,1044962121102794887),(219,1139543212379906212),(220,1139532216055480524),(221,118211795853364),(222,77078171666475285947924520),(224,1008928926440464542),(226,16711622696),(227,1121520016569073788),(228,8265145769249180598430),(229,95118829191208),(230,255041944517008944324290019359),(231,90718635196456),(232,125905154768936),(233,1108003719927185540),(234,95118829854772),(235,125905692565556),(236,572004985458655263),(237,125905155432500),(238,9445818463005751959728),(239,76170591758968490734878868),(240,1026915284114505769),(241,77077286110137871367929897),(242,50477338950868879790555198),(246,120410818715796),(250,100617059360808),(251,96218475716648),(252,127005338427432),(253,100616522227752),(254,7181353014),(255,127004801294376),(257,9335083923479846879284),(258,139102516093015),(259,1031427681042202664),(260,819750800901324841),(261,1035927981531652137),(262,1035923583015108649),(263,1035927981061619753),(264,132505447014440),(265,9150666052579048063017),(266,9408961005855582716061),(267,402935533289476175374275104854427744632840),(268,7822239228153448603702),(269,4685981958111477760031),(271,8855450566462484316212),(272,968391030155239581),(273,91820295004200),(274,562982392705581078),(275,140204713124023),(276,131956026753228),(277,436879403646181398),(278,5132066196407546234206030839144605),(279,4990049712076641765416029490774166),(280,34155954825238614974472223),(281,9335137996365679403184),(282,954863736451006548),(283,846779546632224820),(284,6789194543930004275240),(285,8560118009300832780328),(286,8560118003803140194344),(287,131953274781737),(288,8560118009300698333224),(289,132503634845841),(290,16644751446),(292,631425893781194104018612510773),(294,139653278580789),(295,1139528365683712054),(296,140754200363048),(297,1441205211233591313),(298,8322211925),(299,1441185968370737169),(300,12483674284),(301,1144053407936053374),(302,968383331828940945),(303,4685909891718528180241),(304,12819341489),(305,1085494519158644788),(306,9445872477611964604468),(309,16712122408),(310,122060220457095),(311,1031441974760751156),(312,963886880704634934),(313,1108005919286091926),(314,1035927981732978729),(315,6789226075175448133672),(316,797231701709414441),(318,1148550411633877032),(319,106389641527148872808505361),(320,13577366650333441073193),(321,1040411787466358824),(322,172881056756109266926182776045955352616977),(323,6530426655509198405654),(324,1139528367697166352),(326,1441221702901375008),(327,16711860310),(328,1008927826794635420),(329,111225344864159681416126481),(330,8855405516722181161012),(331,136905372803112),(334,1031441968183820340),(336,97318524297256),(337,132503030849576),(339,26125523834744543262775689672621798926481331822614),(340,1139540462862303411),(341,103366442246196),(342,132503030603816),(343,77380661308244186030014624),(344,9372026980363983839378),(345,1753174),(346,5152326318254455299283060167671944),(347,136905372655656),(348,12282388532),(349,12550823988),(350,12013690932),(351,74355727132373220223869078),(352,1148541615004664012),(353,345768261881387630783658570429739959754793),(355,2150175606465101724096830399414301),(356,136353803968598),(357,16711868456),(358,123705594642472),(359,103916265316404),(360,103916265185332),(361,101715899752500),(362,103914923008052),(363,77380661366798129219485894),(364,846777896961998900),(365,828760198978109492),(366,846774597487591476),(367,846777896022474804),(369,631425590848641303079366852649),(370,136905707946024),(371,77078356169959120089817208),(373,136904567349288),(375,14362124374),(376,1117015867253227606),(377,139103724937421),(378,3568466361322523995200307187572476569983615017),(379,9445881516150992003248),(380,15302574166),(381,855785096552431766),(385,1135044011804819496),(386,136904835899432),(387,101717106917416),(388,12416639028),(389,9076626847211917049908),(390,12416639016),(391,1121531562514898984),(393,12415565864),(394,125358687854678),(395,16711622708),(396,16712015912),(397,132506789388328),(398,15385156547615750807578),(401,15638241320),(402,139104932995256),(404,8892312537111576248453),(405,1108003719927685270),(406,1121499673254854708),(407,132506789404712),(409,8855265905133128654900),(412,101166076813364),(418,1085493414814187560),(419,139100906020916),(420,15638257704),(421,1139536064412590180),(422,139100905906228),(423,139100905775156),(424,127556637982760),(425,1040449720550473860),(426,1044936280432230440),(427,11474343244838134538281),(430,74961333744809005164724276),(431,614092616356500735821654179960),(434,1031441968183803944),(436,1035945022283628572),(437,1117018058625130583),(438,11806488217657130016797),(439,86321730322577),(440,105015642783903),(441,5050874653432421439870765313556521),(442,824250550828695592),(443,1108003718115483700),(444,136903425425462),(445,131956697071669),(446,9408965512752537133215),(447,1139511322648936488),(448,7748326147773932134452),(449,139650796011678),(451,1117010915222388856),(452,138552760303716),(455,572008833883799584),(456,117110606323764),(459,122060220833975),(460,120960709206173),(461,132503634845736),(462,9150584977888606601336),(463,123709689569425),(464,4169428084749983096863),(468,37783101291018821814263839),(471,1121531562514907176),(472,8855265908432468869266),(473,77380587633869427217965266),(474,21103786602893413711402746301108322336),(475,1026937276964839556),(477,116560514449492),(478,117110202990646),(479,8855148793948214583351),(485,140202162618527),(487,136905372737576),(488,1148536114761793588),(489,8560325195777566638213),(490,1117010369560313872),(491,64077754453064151814561833),(493,626472622171562600512659652728),(494,132505111412776),(495,1108009217821393103),(497,9408956492909435781240),(498,633901772900421572850433499272),(499,127008023134343),(500,86871888371745),(502,572017629976723488),(505,80273543823400),(507,13577312605488242499601),(508,16643981365),(509,12282159236),(510,959367334869762088),(511,121510330744989),(512,279808000370424893023302664236),(513,9076766471448373223574),(514,69521425950584441463431209),(515,9408969982263881269300),(516,1108009217821343894),(517,1121519464933490742),(518,5213176025363562016595877928435752),(519,1108007568553533587),(520,72846340749790158718566440),(521,132505581248552),(522,14161166473),(523,314470925933356883127793164305),(524,4612172457767900258321),(525,139100905914420),(526,1148557009375518910),(527,138554573168781),(528,1044935728998449284),(531,9408979020803848446100),(532,13577312604388730724400),(533,13208332683068297371689),(534,1139534415078260870),(536,67706635011892871997587496),(537,7859141735599918260276),(538,119861197504711),(539,1148554809546342496),(540,15237479035874883067945),(543,1040453574142902404),(546,8377167536142372484822111815008359),(548,37782732329115749859008543),(550,8117526774614909304884),(554,959376132037197876),(555,77078356138423477672861748),(556,132506520756360),(558,139102516404381),(559,990909026748588180),(564,1144046262251462871),(570,1044958823038181559),(571,9408979018605093445791),(573,4685981954810124247071),(574,74356280539203979342659716),(575,1139547059529613432),(576,15101255893),(577,1139534415615680711),(580,123709353820317),(586,1153045214095073465),(587,118210855846020),(588,1144037465621373086),(589,9445881516149313994911),(591,122060220711062),(594,35726734803218079774314508908038324272),(595,1139540462795194523),(602,35726734803218079774314508908038463505),(603,1878052727834763290),(605,118208171507857),(606,9408956488510650630264),(607,1553800149451784236),(608,36271685730575348786380844),(609,1153045214564819103),(610,136354743689336),(611,138555109081189),(612,16711983287),(613,1148557009375371469),(615,126458065109045),(618,11806488217656794456093),(619,1148545463697989791),(620,7859258800048003850292),(622,136904566423605),(640,1135030266232471708),(642,117110270623796),(645,101165808476295),(651,9482761497898582409440),(653,4685896367176086323232),(662,8892380099902751432838),(673,1013428127350055047),(677,1148541614467727558),(693,9482765981703577468980),(697,138552828133500),(711,176480139984958),(715,9445872508401713111253),(716,136901613223976),(727,1148554809748234424),(738,846777896961876020),(752,132506655170765),(754,1040453574143418518),(755,314468205850073573737623715848),(757,14430101663),(764,1139543212245418148),(772,38387564200851427920633894),(773,1080994217999302828),(775,1135037413527748780),(779,13208377720715449131055),(780,14430150789),(781,4685981958111746252841),(794,1144031413340717084),(795,1144046262788341966),(798,999917328065093779),(799,1144045712428351662),(809,1135025313731870844),(810,210015244632119),(811,14765695123),(813,8412544057809594122292),(814,116556286443604),(815,118211393126535),(817,123709756710964),(819,176475777458214),(820,1080932088410931287),(823,1080990918592037060),(857,4685909874125402587153),(862,1121523864859607092),(872,123709353992340),(874,37783101313557160110850077),(875,126459139006566),(887,1121500773101920308),(893,9408979012556504358964),(894,1080982120418246708),(900,1080982120418435232),(901,7896012694752540540980),(906,127008023158919),(917,76775866172376164510892084),(919,123709353992244),(922,1823994134176776196),(923,959370087072415796),(926,120960574963764),(927,227053312335910),(929,1135037413527888044),(930,9998612718994336612418),(932,1040453574143418566),(933,1139534415213010996),(934,138003004563508),(936,3514655),(938,3547423),(939,963886878959804444),(942,3449129),(944,11806488217656794357777),(945,3547433),(950,3318087),(954,855785096552194183),(956,3137847),(957,123709488152735),(959,3547447),(960,3318105),(966,3547457),(968,130857387729111),(969,9445818456958840709280),(975,3514711),(983,3514721),(984,1139543212245663908),(986,3416421),(988,3449191),(989,9335137992516515594324),(996,101166278246535),(997,3481969),(1002,140204444623032),(1006,1139537163924217958),(1008,111225344855152483302187025),(1028,131951059410985),(1033,81922609545268),(1034,138555176222816),(1038,4685936918815998140457),(1052,132505782591621),(1054,515044718053547153251739172996),(1056,125356539822133),(1063,1657461568178036843),(1064,139100503121972),(1069,140204713124024),(1071,9335133490566223077428),(1073,126459138850869),(1075,132506655137927),(1076,1148518521434718260),(1085,16643711061),(1086,4685981958111276490793),(1088,13208440776058035019846),(1090,118208238616711),(1091,9482761497894420988060),(1092,38387564200851427920756767),(1093,136903426236500),(1095,77078319244940828349309135),(1098,14295908485),(1099,9408879910273146044591),(1102,1153058404811571252),(1109,100615448461398),(1115,846777897297674292),(1119,15302557821),(1120,712789),(1121,136905372737751),(1123,959370085729984564),(1125,1121499673590530100),(1127,1121496923536261172),(1129,136901614297140),(1136,1148550411634393254),(1143,139654151798910),(1144,140200014766132),(1145,117112082825268),(1147,118211795779636),(1149,828760199582089268),(1151,76169374120717993496444980),(1152,1116993323036344440),(1156,125354929791006),(1158,138555175993397),(1160,1121528813736173752),(1167,9335174029560744943764),(1175,1108009218089869462),(1176,135254360244371),(1196,138550679355445),(1202,828760198709551156),(1206,140754200477748),(1209,136905708339252),(1211,1022420481855488052),(1217,123159665344633),(1219,1022418281489924148),(1220,1139527817807241268),(1221,69824827285535),(1222,1153054010859290769),(1223,1121528813736173783),(1224,1148557009375043636),(1225,3383607),(1228,1720444884228038718),(1229,1153061708313116883),(1230,140200551833772),(1231,138003474981012),(1232,77380587629365827590594708),(1233,1139542110049198132),(1234,85771571437601),(1236,140202162667679),(1237,3383679),(1238,954846142989500446),(1246,8744711522236567945300),(1249,101165808263220),(1250,140754200363060),(1251,9372026980363983839438),(1255,101165808459909),(1256,7268863942936511954996),(1257,1860056470931300383),(1258,1148557009912398008),(1260,140204713124072),(1261,7932847631706153353351),(1262,118207835955252),(1264,1139536064413335652),(1267,34155880916661280966967316),(1268,76472859846120726573711412),(1276,210015244501047),(1277,1135030266232430748),(1278,16913301557),(1281,959351393092788276),(1282,140754200436920),(1284,81919253839900),(1285,1112492474402766900),(1289,1441185968370720785),(1292,120960709206068),(1294,9372081033454781391032),(1296,136904768675892),(1297,968375085693034548),(1299,1116974629257904180),(1301,950360687451996212),(1303,1143996227424780340),(1304,1080945831702069300),(1305,262470492037476332793191841836),(1307,1139511871331786804),(1308,959370087072161844),(1309,1153060607123234868),(1311,120960709206164),(1315,1112492474402897972),(1316,127557107761288),(1321,125906363392052),(1324,9335178524913900683425),(1326,77380661434346622581719092),(1328,17181909175),(1330,3383655),(1333,57732997090154069860974644),(1339,1139511871801630772),(1340,139654620758117),(1341,4685981958109128949792),(1342,83021986971678),(1343,1139527816062410804),(1344,9150598471092081197108),(1345,8302034749398522790045),(1348,117111746961556),(1351,1044961022799028276),(1355,1121512867863625780),(1356,136901613240372),(1358,170432825581606),(1359,571990141716185120),(1360,2629929),(1366,572008833883758630),(1367,101165808402565),(1370,990909030104014900),(1374,9224480046622017282231),(1375,136354743648341),(1377,572010484828921894),(1379,572010482681298975),(1381,1396163716931960863),(1384,4685936898472885428256),(1385,140202162692303),(1387,9482747975546707083364),(1388,1157565308677881968),(1389,139104932995287),(1390,10920981453922841731110),(1393,136354878750822),(1394,140754200477937),(1396,1112490274037334068),(1398,1117010369560412188),(1399,9445881522749001547966),(1401,5192923331156999191128259740041336),(1404,9224480046622218576019),(1412,8560316187477793742984),(1420,8855446084306689687696),(1424,1720444883154165815),(1425,2287643989510319243286),(1431,1121496924476006559),(1432,574473699875723473220919165060),(1433,1720444884228038750),(1436,139650795937950),(1439,127008694296791),(1443,136905708314808),(1444,139104932864183),(1448,8855396523266955944048),(1449,1139547610023649464),(1451,1153061709319733421),(1453,38388006967746293204910118),(1459,1139534415078768788),(1462,594282856124500891624589729940),(1468,16913170553),(1472,8855473099851636269140),(1482,1144019321397559454),(1489,1445725306757038142),(1490,314470925933343354736590848032),(1497,16712081591),(1498,314470925933311828438882189343),(1500,1720444882482814999),(1505,1396185710385881129),(1513,14130777965446639697951),(1514,4685864840878377664543),(1515,1135007172124975158),(1517,572004984653348895),(1519,1720444882482872351),(1525,77380587588826834210037908),(1531,127557309087889),(1532,125358553636948),(1533,15302557817),(1534,127557309087879),(1536,139650191056927),(1543,16913301625),(1550,1396163716931960851),(1553,1153060607929049303),(1554,11843278096073809510436),(1558,138003139313814),(1560,136349240860792),(1563,14093884489946423287870),(1565,111225344864159682825822285),(1566,628947897159989211547749826710),(1567,1441214007192395808),(1570,1117018059497611305),(1576,13208337187766832390185),(1578,279256165937053718),(1586,9150589481488032718968),(1587,614092616356500735821922615416),(1588,11437553330685045162015),(1589,886440029462144621684601004136),(1590,1139543211977121952),(1598,138553767657556),(1599,68916594074382001775976583),(1600,1108003719927292039),(1606,9298163434072474353694),(1612,108312969494662),(1613,76170591736445543856177300),(1614,9482747966750479745108),(1615,125908511531156),(1624,1117025212765765648),(1626,118211594346631),(1629,828750302298750992),(1630,5152341173534926836467689682354326),(1633,1044962121573073032),(1634,1117025213370474616),(1636,9445872508951535780027),(1644,176475777458198),(1647,127008492937366),(1653,1085495066833854599),(1655,1148557009375502556),(1656,1044957722989609096),(1657,15436906723),(1658,127557309087877),(1662,31132127499066211769253910),(1666,572010483016794143),(1670,122060220588167),(1674,12987449133546267705376),(1683,117111747141780),(1686,140202431144134),(1688,122060220711091),(1690,1044962121103302792),(1691,1139547611433017528),(1696,38387564200851427920691238),(1712,14093884491596093440062),(1713,14093884491596093464607),(1714,101165002055689),(1716,7637744759774295195784),(1722,122060220588179),(1733,1108003720128938134),(1753,1139528367697477686),(1755,87421241950353),(1762,4685981953160856805408),(1766,139102516387973),(1767,120960574529669),(1772,1108018014988288207),(1776,140202162692255),(1793,17114800369),(1797,9335178530960543547549),(1812,140754200477925),(1821,122060220784775),(1822,1441205210763886623),(1830,9335137996365948010660),(1833,139102651064525),(1835,170432825581590),(1836,391846156621307933),(1843,139102516822173),(1846,14765695109),(1847,120410818699412),(1852,123709488226439),(1856,999917328065110165),(1868,623994323909329235073576706212),(1870,88521356574736),(1871,88512699531280),(1875,1396172513494884393),(1878,136904567349432),(1879,140754200338616),(1888,633902378359595182179548192902),(1889,4685909891718528237599),(1895,1035945575865442455),(1899,122060220711071),(1905,1720444884227702831),(1912,1116980128896811128),(1916,77380144848943670346776751),(1918,1540340480276619286),(1920,132506520756388),(1925,9335169515514951745656),(1930,77682819007702244307476644),(1931,1445725305213214751),(1934,122113314206249756458745885),(1936,1819512527667970077),(1939,8265145769249046364316),(1946,1112516666678870180),(1956,1441214009675595793),(1962,314470925933343354736590716945),(1965,9445881522749001294014),(1967,139102919499972),(1971,139653278580857),(1973,8560316187473632854087),(1975,819740898182479925),(1976,1139547610023633080),(1979,1153058409911550006),(1991,105015575683230),(2006,127557309071505),(2008,1044962121035686024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752717 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dbc10d822d107d 0xa419882c311d2 0x38a426485490e4a 0xa614d85d10d42) (w 0x3944a4808711b1 0xa62648029102a 0x9c014869b1241 0xa616584dd0d2a)) (q (w 0x135c01383a10171 0x2e434d88d48173 0x132401485d1099e 0x2e600d82cb004e) (w 0x2b64471844910a5 0x221c0f184cf0172 0xa40a3870f09ae 0x13247568e290ba2))) (q (q (w 0xb2c350801b004e 0x6c431402987f2 0x78e043824c8173 0x31c4f3422d9082) (w 0xe543c1844512ae 0x3a72063c5ab0536 0x68407e8835096a 0x59c34a8c8c8587)) (q (w 0x1e0c4458445072e 0xb0c19d8395018e 0xc44384818f0342 0xa6c0b980fd045a) (w 0x31e16580b90b56 0x8b6474821b107d 0xe543c184450499 0x3a7a161c5ab0536)))) (q (q (q (w 0x934081821b096a 0x1c240c782c30676 0x31c11681030622 0x2e40f185ab0536) (w 0x1a6c1bc40c78596 0x2e40f188d90902 0xfe401480c70596 0x25241b98824845b)) (q (w 0xcf419d88151a6e 0xc44384818f0586 0x1a84063822d0206 0xfe401480b90596) (w 0x2b5a063c02906f6 0x1d6417a8add067a 0x19f409e80730f06 0x3f42f589a90a76))) (q (q (w 0x16ac37686a10036 0x212a09ec0b903de 0x2e41d0813d0d32 0x216c4fe413d9082) (w 0x4f6165813d0622 0x24ec1d480591029 0xf2a05cc0b91096 0x2e429387170986)) (q (w 0x102a05cc6991276 0x1a5440a885b00b2 0xdec165813d0172 0xa61fc8029018e) (w 0xfc412e83ad0ca5 0x20cc035846517ee 0x1d8426a8955101a 0x2a744c987830d32))))) (q (q (q (q (w 0x1a544b0897f03de 0xadc2eb8adb0036 0x2e656d8bb312b2 0x2432063c8c31291) (w 0xa470180b915b6 0x3bf4194402987f2 0x2e644a83ab08da 0x2ff209ec363071d)) (q (w 0x15c1088035078a 0x33e06780de845b 0x2d5c6798abd04b1 0x3c2c01a862b19de) (w 0x1aa420e8f5b15de 0x37e26587110d8a 0x3eb212ec4a91245 0xeac03189fb0a5a))) (q (q (w 0x762031c4651cda 0x13ac23f42b78326 0xb162c7838c8587 0x93217ac0290309) (w 0x143c126c927004e 0x19dc1d9433d84aa 0x218a1b9c6bb0ce6 0x6c01480a1004e)) (q (w 0xfe400d896107f2 0xd8c5d1836c871b 0xe3419d824d0c26 0x93617a833d04aa) (w 0xdb646a86990779 0x93617a8255049a 0x25e4471833b0279 0x67417a833d049a)))) (q (q (q (w 0xc644ec8302827b 0x7bc000424d8d3a 0x2764714884f1296 0x634e801b0e1e) (w 0x1f2c00083890ae5 0x1e1c3c489930eba 0x93434c8c3f0f06 0x619d802907f2)) (q (w 0x456c8e2906f5 0x9541b683f90d3a 0x617a813d033a 0x252a09ec4c912ad) (w 0x4f42878b33004e 0x1a6461f87831356 0x222c093833b0036 0xc0e013837a827b))) (q (q (w 0xfe412a888b027a 0x222c1138388827b 0x9541fc813d0d32 0x617a8001033a) (w 0x209ec69d04d5 0x1a444a840018d2a 0x9c34c882684d7 0xa441182551042)) (q (w 0x601080010d2a 0x23a17ac6a3061d 0xcee1fc830f8e3a 0x247c1b985d10151) (w 0x2a638e84eb1ee2 0x1a6412d843713c1 0x2a46d980a1010e 0x205400d80290676)))))) (q (q (q (q (q (w 0xcee1fc80010a92 0xcec0008b4907f1 0x41fc8549102a 0xcec05489208677) (w 0xa440a828f003e 0x1a5400083f90a92 0x399c33b82e48003 0x114400640a9838a)) (q (w 0x395c3bc8c368677 0x219ec61306c6 0x1c92054c3f90152 0xfe4054808f049a) (w 0x60e6e781828153 0x5744268ec311b9 0x399c00d8dcd08ba 0xda44d0870f12c6))) (q (q (w 0xa6c0a783f90036 0x93600084f90042 0x399a1b4c45d0001 0x20fc06d815d82ba) (w 0x21c10d8dcd06d2 0x934010829b0002 0xa41fc828f0152 0x36c38789a08437)) (q (w 0x13e40c181e306d3 0x18d40ae88e88307 0x37340c18369029e 0x93400084f90436) (w 0xa41fc828f0152 0x2a434c83888153 0xcf442d825a8153 0xde4492801b0142)))) (q (q (q (w 0x714014828f04aa 0x684065414f87f2 0x53c07580ef108a 0x9541bc8001038a) (w 0x32e1fc8029051e 0x1a644f084770491 0x211434e870f0346 0x32c04383a104b6)) (q (w 0x2494050891706f2 0x954000801b0152 0x28601483f9051e 0x95405083031241) (w 0x28601483f9051e 0x2a600780db123d 0xc3c043821504b5 0x2a449083790356))) (q (q (w 0x2842a4800f02c2 0x6c014828f04aa 0x634a800107f2 0x714047851705c9) (w 0x2a60e284888143 0x2b92065c3251029 0x36e013893b0e42 0xef20a7c0d30711)) (q (w 0x2b0c493415d9766 0xde40f78029030a 0x5861fc801b1236 0x2d9c33b869901b5) (w 0x20540658c6d0246 0x32e1fc80210002 0x190464e8699029d 0x84254829704a2))))) (q (q (q (q (w 0x61400083f9079e 0x209a014c6950052 0x135401383890132 0x3a9c4c987830d32) (w 0xd8c01483f9071a 0xa204cc00100a6 0x1a640ae402982c2 0xfe401480010132)) (q (w 0x32c3dd40298d2a 0xa440a80210002 0xa634d869507f2 0x69c07d8b2f045d) (w 0x26618886a30036 0xfe40008e030051 0xa63ee89608003 0x178c0fe865512e1))) (q (q (w 0x25fc05889368197 0x24a405889488247 0x57612788e6829f 0x6e2000c68f0001) (w 0x112c149416189ea 0x252c64f891a8307 0x1ec66140298052 0x255c058892a8347)) (q (w 0x51638f81448373 0x78e49980b112f1 0x96a10ac45b0675 0x44493421b8022) (w 0x235c24088d48493 0x24c31e8054849b 0x5841d584350a72 0x11ac51f848709c6)))) (q (q (q (w 0x10040c18a328127 0x11d413d863e8307 0xac423983de849f 0x68a128c6ab138e) (w 0x68e59f806f0692 0x1260ff80490b35 0x1c541a883ab06a5 0x7fe1a4806f078e)) (q (w 0xa4e07e85eb0805 0x82158c4af11a9 0x69c0a24303895e 0x1b241008384828b) (w 0xaa4374830105fe 0x32d42a983e48403 0x15217fc07b1a1a 0xd4a033c0670366))) (q (q (w 0xeda033c0670332 0x126421d865f0f22 0x40438a843f187a 0x1e1e386ab000e) (w 0x24a033c86700cd 0x9c42540939ca6 0xc0625680208333 0x5643c982af0019)) (q (w 0x5660d684670e32 0x5a40cc85151559 0xd8c0f7813f0772 0x38423c83bd0052) (w 0x404e8a1902c2 0xf3449880548053 0x920b4c6ab07ce 0x309471e40258206))))))) (q (q (q (q (q (q (w 0xc5c35081428333 0x382a157c0010192 0xb72188c001069e 0x39c1a789890d0a) (w 0x267c188433b8002 0x16641d7431189f2 0x39c188433d8002 0xd1c66443118002)) (q (w 0x41b243518002 0xd0c0ce8ad086a7 0xaf406a82da86cb 0xda6563885481ab) (w 0xa7206ac00101a9 0x384012429d8002 0x1dd2012c0010d5e 0xc1c11d823d04c2))) (q (q (w 0x25b211dc00103f6 0x32ea183c0010e4a 0x4189436d9d3e 0xfc066805486e7) (w 0x106c1a3802f0546 0x39340788977130e 0x418d81d10bf6 0x1f2404681ae805f)) (q (w 0x1b40068ceb0736 0x3c040258241047a 0x74420980b500de 0x152400083450636) (w 0x154032806c807f 0xd14280803e80db 0xbc0008549004e 0x2c62017c35306e6)))) (q (q (q (w 0x8dc12c403f8146 0x8f413281f70836 0x236000805b0482 0x1e411e81f90835) (w 0x23402a806d00ca 0xfa032c0010672 0x12c13683ef1492 0x1bf40368241047a)) (q (w 0xce405a832300de 0xdcc2a4800103a2 0x152017c353005e 0x6cc5478293000e) (w 0x17342b486ab0bc2 0x9c5bc40078002 0x19e41498368807f 0x12e0008f0105ba))) (q (q (w 0x3440d0888500a9 0xdbc405828510aa 0xd0402581db070e 0x7bc4b48331066e) (w 0x364013892309a6 0x12e00083651062 0x65c40584bb10a9 0x3640258ad1033e)) (q (w 0x23944be83651062 0xec003803f12be 0xbc04e80010a92 0x3f4422403f8002) (w 0x2ab42838515093e 0x16b40f7813f0772 0x12bc493891b06c6 0x152400380270097))))) (q (q (q (q (w 0x125a046c0270562 0xe1c1af84a313ba 0x17e433a8681075a 0x28e00087b11e02) (w 0xdbc05ac6b31015 0x405181db070e 0x11cc253838081e3 0x11641f78497086a)) (q (w 0x17342fd806b08ca 0xb3c1c380b50002 0x7bc05181db05a6 0x25f42a4800712be) (w 0xfc04688e50002 0x32c41f8403f805e 0x47c59183ad0532 0x2362e680eb070e))) (q (q (w 0xa641298aa1042d 0x6fc027806b1016 0x17f47808459074e 0x65c1b0808d097a) (w 0x442e684d710aa 0x1344af81ef004e 0xfc008806111ca 0x40178549004e)) (q (w 0x1a041d681d2807f 0xce43d885f90cea 0x1c025404d8002 0xac42a480270022) (w 0x1a4c491404f804e 0x364078408d804e 0x1c4af81ef12fa 0x2d6000854900c2)))) (q (q (q (w 0xcc41f782ab092d 0x6bc54f806b08ca 0x40c7854902e6 0x202c333876081e3) (w 0x2d40788855034a 0xd8c4af835d03de 0x28c4be800703b6 0x1524046809d00c2)) (q (w 0x13c47280010b9a 0x9c178802f007e 0x67441440078a92 0x407e8294807f) (w 0x44234804a809f 0x260c003802f004e 0x9c1588549004e 0xf1c696809a8097))) (q (q (w 0x2364af813b0232 0x9c49186930139 0x21c4af409b8002 0x28e4ba86ed08d2) (w 0x1e0c3e3819d017d 0x3f402780731062 0x16ac1d088550a76 0x28c4be808d0d8a)) (q (w 0xbc2b6809b0da6 0x25d449a88e512d2 0x106a003c0070096 0x1b44bb805b0822) (w 0xce418d81b71c9a 0x1a017c00103a2 0x1c013825d095a 0x464e89c4800f)))))) (q (q (q (q (q (w 0x95451081848097 0x1ac401385d10096 0x1032025c0070002 0x13e00081d100de) (w 0xd946348a0906d9 0x1dfc02781ef04be 0x249c33a8b210fd6 0x4a43ea8b4704de)) (q (w 0xde44908a97138a 0x174435880270cba 0x12a40c2404f8002 0x4a4254826e80e7) (w 0x1c025804f062e 0x3c54523404b8002 0x19d4287887d03a2 0x27544b9828f04b6))) (q (q (w 0x9c2e889c50252 0x1ac4013865d0002 0x40138a97013a 0x1bb43928eae809f) (w 0x2d1a04dc6410a92 0x2a5c04d89270d3a 0x12c02786d3004e 0x4a2027c001000e)) (q (w 0x145c5a3409b8002 0x26c03940b59d5e 0x13e003804f0d62 0x453b80d90761) (w 0x4a46d980b480e7 0x12c3208549004e 0x402780071532 0x12e12a828e800f)))) (q (q (q (w 0x13e000834f0e49 0x9c189802f16f1 0x55c04e402f8002 0xbc0c686110d12) (w 0x9c00389170492 0x2a5c488402f8002 0x55a05ac001004e 0x1c7c1a882590c4e)) (q (w 0x1a240008263013a 0x2d4491802f1236 0x1c0138921122e 0x2d600081d4805f) (w 0xb6205fc00105b5 0x416e40f18002 0x47e00082de8233 0x332073c00101cd))) (q (q (w 0x406e40cd8002 0x4a600082d081bb 0xaf2074c00101d1 0x415c413b8002) (w 0x67e00082ba827f 0x75a0dbc001068d 0x40ed41d58002 0x76e000874c83af)) (q (w 0xd3a0fbc00105a9 0x41a641f98002 0x8de000873c842f 0x28c2129c001144d) (w 0x445b425f8002 0x9b60008a9684c7 0x2a62137c0011195 0x446742858002))))) (q (q (q (q (w 0xac60008972852b 0x23ca15cc00111e1 0x447b42bb8002 0x9960008264857b) (w 0x23fa167c00111f5 0x420d42d18002 0xb56000896485a7 0x34216cc001130d)) (q (w 0x438540d18002 0xb76000840685b7 0x268a16fc0011321 0x421942f18002) (w 0xd1600086ee8627 0x17121a3c0011385 0x4196434d8002 0xd3e000856a865b))) (q (q (w 0x27721aec00113a1 0x4064435f8002 0xd96000865a8193 0x28621b4c0011405) (w 0x4226436d8002 0xdee00086bc86df 0x28ea1c0c0011445 0x422a43858002)) (q (w 0xe360008a468713 0x21421c7c00114a5 0x443443958002 0xe6e000872a872f) (w 0x115a1d3c00114b9 0x453543a98002 0xece0008a0a875f 0x2a021e5c00114ed)))) (q (q (q (w 0x40d843df8002 0xf960008a368363 0x2a3a1f7c0011389 0x40b643f98002) (w 0x10060008a2e82db 0x217a0b8c00102e1 0x451044038002 0x102e0008736880f)) (q (w 0x28e2206c00109b1 0x437d44118002 0xc2e000830a8837 0x382101c0010405) (w 0x400a40e18002 0x107600089e8802b 0x272092c0010249 0x4515409d8002))) (q (q (w 0x22600080888867 0x1412056c0010159 0x40a544358002 0x42e000810a8297) (w 0x231a21bc0010df9 0x4086443b8002 0x10fe000872e821b 0x29fa222c0011569)) (q (w 0x43a544498002 0x11560008662889b 0x29222bc0011025 0x44b640a58002) (w 0xc26000830888b3 0xe222dc00111a5 0x418b40398002 0xcce0008332862f)))))))) (q (q (q (q (q (q (q (w 0x5f206cc00101b1 0x444e417d8002 0x476000811c88d3 0x2ba205dc0010175) (w 0x40e844738002 0xaae00082aa83a3 0x29a020c0010081 0x40e740a78002)) (q (w 0x660008018839f 0xf420b7c00102dd 0x40c343d18002 0x72e00081ca830f) (w 0xce21bbc00106ed 0x408343398002 0x81e0008206820f 0xe42076c00101d9))) (q (q (w 0x403c43918002 0xb3600082cc80f3 0xdfa07ac00101e9 0x4061437f8002) (w 0xb8e00082e28187 0x44210fc001043d 0x41fe41118002 0x186000806087fb)) (q (w 0x50a071c00101c5 0x40dd41438002 0x600080448377 0xce4191805f00d9) (w 0x962022c1d106e6 0x9ec09d80cd0406 0x54c0ab817f06a2 0x4ee010806d8e3e)))) (q (q (q (w 0x2b6c0d6846715e5 0x4ec159417f8e3e 0x274003802f04aa 0x80e18b8b528277) (w 0x250c499868d12ea 0x95404e80070276 0x1a7401c413b805e 0x119e00380208073)) (q (w 0x244223acbd317bd 0x7bc39f4477862e 0xbc349813a890f 0xe3474c8f34805f) (w 0x74418282b10cea 0x334095413b86e6 0x142c1a380f900aa 0x214c253c1a70947))) (q (q (w 0x99413d8258895f 0x1c7c1a8815702a6 0x9ee34688e484cb 0x9c46a88e3131e) (w 0xd46003802f11b2 0xd44138847711c9 0xbc46c88e3004e 0x114233402f800e)) (q (w 0x7145a9427184a2 0xbc320827086a3 0x96223bc4670dda 0x2e040c644bd833e) (w 0x1904346818d9236 0x130e23b802f004e 0xbc32080e50145 0x130c04e847708ce))))) (q (q (q (q (w 0x39640a897a8147 0x3b8a09bc1370639 0x28a18ec9ab06c6 0x190423386ed04a2) (w 0x4e425b40a3805e 0x28a25bc51909a2 0x26c4af40a38d12 0x11dc01780870146)) (q (w 0x1bb4017864104a2 0x64c591408788ce 0x211414581e701de 0x1d5c10f8241047a) (w 0xdcc166806f06c6 0x9c191891503a2 0x94625583528147 0x119c01786410146))) (q (q (w 0x1c7474c40a3810e 0x1b0c33a8f35071a 0x248c19181c5067a 0x87a19ec1d1004e) (w 0xe3642a837300de 0xcf404388c10309 0xbc32084670146 0x15cc025847e8147)) (q (w 0x36dc0da8456867b 0x284c14481b588c6 0x21144d6816d0eae 0x24541b187831316) (w 0x284c5dc8cd88513 0x5b43ab81b507aa 0x26ac4e98845135a 0x16ec0d883f90512)))) (q (q (q (w 0xd8c0c6856905e6 0x1ac423386410ae6 0x21c48a80a3005e 0x5b63468689004e) (w 0xcf20c6c02707ad 0x5b40c680270d26 0x21e01780870146 0x248a051c6b107ad)) (q (w 0x44138416d8492 0xd4c0178641004e 0x53e0a78944831b 0x6344be802b0089) (w 0x21c003814f06a6 0x24d400889388057 0x64c0f38286808b 0x2bb411e824106c2))) (q (q (w 0xdcc166806f01de 0x744191848d071a 0x12ac4a2802f0c82 0x9c003808702da) (w 0x96c09d402b8056 0x9c17580210b5e 0xc140178641000e 0xae043802b038a)) (q (w 0x4ee1b081930725 0x9c043868d02d9 0xd8421c8074829f 0x152c19888550772) (w 0x1a0c34081191352 0xeb4019841f0b02 0x30c402a80dd03ae 0x4d402c805f0b56)))))) (q (q (q (q (q (w 0x19040a7897d011a 0xac017829b010e 0x21c02280070042 0xd0c72c4059804e) (w 0x21ec0b6405f84aa 0x9c043805900eb 0xcb2046c09b00b3 0x17c198883501b2)) (q (w 0x17e00d89630462 0x19e402f84a710b1 0xc5c0138927168e 0x1ac40c28087005e) (w 0x1c046802100b2 0x1c01081470056 0x26c13d400780b2 0xae003802711aa))) (q (q (w 0x5e45eb80a50ff1 0x23745a98613058a 0xd9c13d801b050a 0xbe474829b11b2) (w 0xac46a88c111ad 0x8ea003c007004e 0x248422b802b8636 0x3b410381d1004e)) (q (w 0x15202cc007061a 0xc340e8838f0672 0x1c088805f800e 0x2362548020810f) (w 0x7444ba802b00bd 0x94417a8007040e 0xae0038059010e 0x8d402d82770471)))) (q (q (q (w 0x744013838f00be 0xb4c00381f5061a 0x248a02cc007040e 0x2de4491409b9306) (w 0x1c17a802700b2 0x164043825080b3 0x414130823880b3 0xe3c02f805b03f6)) (q (w 0xcc418681d1027e 0x257c00c802b040e 0x16449a8007002a 0xae00382f5010e) (w 0xafc10082911879 0x11f4169826303aa 0x22ac07a837700aa 0x4fc1c78309072a))) (q (q (w 0x9c00386af091a 0x15b44de806d00c2 0x16601389251242 0x64000835914f5) (w 0xac14d80070d5e 0x246c02c816d00b7 0x1660138007002a 0x16402fc45b1d59)) (q (w 0x1b4c5bc4059800e 0x9c491802700b2 0x6ba02cc00700be 0x75404f8ceb057e) (w 0xddc026805508fa 0xe3c184839501ea 0x173400386af027e 0xb4c0ea8262809b))))) (q (q (q (q (w 0x27e1818058810f 0x1c1c789010099 0x13604f897512f6 0x25d44bd806112f9) (w 0x54c2e6824e80c3 0x27e003801502ae 0x25ea052c68d00b1 0x1bb40528975013e)) (q (w 0x1b4091409f809a 0x27c026848d03c6 0x257a026c09f00c2 0x1c00a80a500b6) (w 0x21c1e84015809a 0x1c357830906ee 0x2944bd801512fa 0x543498058802b))) (q (q (w 0xeea00ac00700be 0xa7401384a91306 0x54010800705c2 0x24841848264809b) (w 0xa74013857304aa 0x13400382e1002a 0xc240c481d8809b 0x6409f802702da)) (q (w 0x1c1708015053a 0xcc406c80f080b3 0xa74460805880b7 0x13400382e1002a) (w 0x1342648006809b 0xa7400c8bda809b 0xa6c00382e1002a 0x1d2015c02b009a)))) (q (q (q (w 0xb8400a829d004e 0x1c264802b000e 0x15cc10d833c8057 0xb8400a829c809b) (w 0xf7c42a4059800e 0x17e25584a90042 0x5601380151305 0x211400a8309094d)) (q (w 0xac00380271246 0xac02f8006802b 0x1c2648059002a 0x9d41238090800f) (w 0x1744ed81af0416 0x78421d4015910a 0xd7c0a4824b0642 0x52013c00706da))) (q (q (w 0x1540808e3b087a 0x38430c844f004e 0x138c0b080158376 0x104c0b0402b86da) (w 0x12c2015c02b06da 0xa343448969097e 0xd0419b87eb0f1a 0x300428a8d050dea)) (q (w 0x242202cc6ed032e 0x27402cc059000e 0xdb41b984f900bb 0x5430c816880bf) (w 0x584271837308d6 0xdcc02f805d06da 0xdb420983fe802b 0x125c698818880bb))))))) (q (q (q (q (q (q (w 0x215202fcd050c32 0x17c030c84b0d16 0x39bc25c835f000e 0x38423583e903be) (w 0x16402e405f86da 0x6ba02ec09d00be 0x4c4217866d0486 0x2b43a481b70dc2)) (q (w 0x18941e681430216 0xac35583e702d2 0xdb402e8e6702c2 0x5600a846b01c2) (w 0x544a8868b12e9 0x37640064015800e 0x8400a82b28057 0x24643458922802b))) (q (q (w 0x303a00ac007002a 0x384049405d800e 0x19e41b2405d80ba 0x3840dd80fd0526) (w 0x1c5fc405f800e 0x2c241e4845680db 0xdcc0378057025a 0x1740364075800e)) (q (w 0x1d8425d880a810f 0x17944af84870f06 0x3f402f8c6506e6 0x248c1b180e10376) (w 0xca043c08711ca 0x3e404081cf0756 0x4b406181a1034a 0x1bc02b82110946)))) (q (q (q (w 0x21c17c403381c2 0x560108015000e 0x12140848cbd1ae9 0x186465a80e100aa) (w 0x20623586ed0d5e 0x21e208834d00a9 0x1d4131834d03c1 0xc7c0818309027e)) (q (w 0x1abc000837704b2 0x1bb40008b39000e 0x1d604089210d5e 0x884640838903bd) (w 0x1abc1398d8b02ce 0x1b4049c46b021e 0x73c05f407580ea 0x94491409f81d2))) (q (q (w 0x56376801500ea 0x7d40fd82d3010d 0x4fc1bf837105f6 0x541224075861a) (w 0x2e357800a802b 0x152043c3730861 0x29608080f70c32 0xdcc02f80e1010e)) (q (w 0xcac0b283b2815b 0x59401e40ed8256 0x40407b835d00aa 0x38423583ff01da) (w 0xf61b982bd06da 0x1a2c01440ad815a 0xa60038c4500b2 0x11ac3558cbd0bc9))))) (q (q (q (q (w 0x2b4376802906da 0xa602e80a5002a 0x17c0438619070d 0xf60708373007a) (w 0x11ec42a80fd18cd 0xf430d895f0d56 0x254c472846b0376 0x5600a8029000e)) (q (w 0x54014c06d1245 0x20200ac021048a 0x91401480150126 0x34406c80b6802b) (w 0xc0c00a402981fa 0x1660038abe807b 0x1e0a014c1a10051 0x16400a405d890e))) (q (q (w 0x37402a4015807a 0x40c037812d019a 0x96201ec111061a 0xd7c08f83270396) (w 0x16603c8055019a 0xddc66f84050249 0x127a02fc6af0612 0x1abc184830b0112)) (q (w 0x3a40e7811e80db 0xa3a040c41100aa 0x29600a80938596 0x5437683171439) (w 0x2de00a82af015b 0x3ac1dc835705d9 0x3460f784a1093a 0x6fc40481ef0331)))) (q (q (q (w 0xf2c42981a911c6 0xc5c0148437072a 0x2b6c4a8895d0b4e 0x29400a801b015a) (w 0x38ec61e4029800e 0x3c402a8497022a 0xaac0688685069a 0xaa405a860a815b)) (q (w 0x1c06e834d023e 0x197c238807681a3 0x34402a83b703a6 0xaac05684991e4e) (w 0x2dc3768a9f0662 0x10dc417819d0b42 0x175c4ae81ef06c6 0x5400d86a10d82))) (q (q (w 0xe4a03bc007014a 0x1dc0d2880900ba 0x1bb435f872506c6 0x20bc0ce801b12ba) (w 0xc5c36085d7086e 0x5435080a50052 0x1de59c81e08053 0x2b606e818104c6)) (q (w 0xddc1b2805f05a6 0x238c09f81030002 0x175c39284370052 0x1bb418b86c10d7e) (w 0x1c00a86a1014a 0x33f46b285e68053 0x40c1cd40b786c6 0xe06c800281a3)))))) (q (q (q (q (q (w 0x1fa014c0290041 0xad424e83c10c6e 0x8c11f8259025a 0x1541ae81a9016a) (w 0xf94342819f041e 0x1041c184370796 0xc392804f065a 0xb84064831701b2)) (q (w 0x1a84052801b0dda 0x1060148641002a 0xd9c0d484170ff1 0x20fc21b88dd0a2a) (w 0x1bb406c800301a2 0xa1432086a10036 0xa405280150082 0xf8406e812c8083))) (q (q (w 0x3f476b840f092e 0x37144268507009f 0x10dc0c7807108f6 0x6c20383170b42) (w 0x31fa03fc6410d42 0x60440184430932 0x12d4252820d0112 0xddc068805f024a)) (q (w 0x236c14d81030002 0x6c21b85ab0d42 0xabc052807f050a 0xa432080c90e4a) (w 0x2d600380150dda 0xcd40f584b71465 0x1f8c2128447067e 0x22240cd8ba51a82)))) (q (q (q (w 0x20fc28a83671ac6 0x3a614d881b0432 0x4941ac850703c9 0x3b6081800100be) (w 0x9fc1dc85071dad 0x1f3c53287af1102 0x6943fc83f70f8e 0x184c2d581fd01d2)) (q (w 0x3b410c881b031e 0x10dc1578379016a 0x1a8437680c90e4a 0xa1408b80410c82) (w 0x54052802900fe 0xb4c056822e8083 0xddc068872500da 0x32409f81030002))) (q (q (w 0xa1402088dd080e 0x29400d86ed00fe 0xa432080150d42 0x1ac40c28021000e) (w 0x1c1b54015802a 0x44c662822c8053 0x21c11b865708da 0x152020c0e1091a)) (q (w 0x8dc32b8035078a 0x1fe1088e6d07ba 0x6bc04082ad0121 0x30c098844f0176) (w 0x1bc108816109c6 0x384170804100ae 0x5410283730892 0x26a020c3730066))))) (q (q (q (q (w 0x9540208015091a 0xa43488015013a 0x12b44ba4041802a 0x102a020c0150082) (w 0x30c1698259033e 0xc4a048c32f005a 0xcbc01680c3097a 0xfec03a8086805b)) (q (w 0xdcc02b835480eb 0xdd2052c1f50546 0xebc19082fb06d2 0xfec05282590626) (w 0x3841fe8391059e 0x239412e813f06e6 0x10400a84ad12ea 0xecc36f82368083))) (q (q (w 0xb9418c83ef0cee 0x714069825f014b 0x1234020804b013a 0x34c49040ad802a) (w 0x10402580ad0ae6 0x2f2056c015091a 0xa8c1ff8743089e 0x39c1898445059e)) (q (w 0x27ec76740b5800e 0x38411b836507ba 0xfa468a40bd800e 0x1fa43d78033017a) (w 0x54287848d13f2 0x19e405a840d0036 0x71436086770da6 0x1b4c02080a1052e)))) (q (q (q (w 0x1c45f4033815a 0xce05680330143 0xa5c0af86910779 0x2d409388e2816b) (w 0x2b601980ad0082 0xde205ac1a10945 0x2b400a80bd8952 0x782019c0410066)) (q (w 0x2ec1048119048e 0xf0c227804197fa 0x121444a816102aa 0x2b600386770cf2) (w 0xc4419d860303c1 0xaa05dc0071b9a 0x122c340846d074a 0x33d4020402b846e))) (q (q (w 0xf0c6ec844f0d06 0x2b4015816102aa 0x257c020c5c1000e 0x9541298975103a) (w 0x2b61708015040a 0x1b840d782a503b9 0xd3c19480fb02c2 0x61c24582d51ebe)) (q (w 0xb4c1ca8309027e 0x10d401180310722 0xc2421a82cf03c2 0x94c05688e5027e) (w 0xcc04e820512ea 0x2b6003801504aa 0x2b4061c4ad1245 0x5f2056c01504aa))))))))) (q (q (q (q (q (q (q (q (w 0x1312069c9cf02ca 0x39e0038015095a 0x2ec20140ad815a 0xc5c50240bb800e) (w 0x2544076c71b01d3 0x3b441740f7800e 0x3ee16781e081db 0x39b424286850866)) (q (w 0x2d441df4101800e 0x25742d380b71012 0x3dc00d8317064a 0x2de05d80ed033a) (w 0xe4405dc6df0201 0xa1419288e31eee 0x5404e80e1016e 0x5f205bc0ad0066))) (q (q (w 0xb3c07881e10dbe 0x298422d813f052a 0xecc36040ed800e 0x22540f040f1862e) (w 0x3c4082c67704ce 0x38418b86c106f6 0x2f0c4ae40f1800e 0x1fac3bf80f10bae)) (q (w 0x3dda084c01b13f2 0x42407885d70e4a 0xcc00a850f0dda 0x2de05b86d3015a) (w 0xde2084c5d701e1 0x143c254865d0266 0x2b401980150d62 0x5744724033816e)))) (q (q (q (w 0x2de3348974815b 0x5d404581390e89 0x202c199885502ee 0x1f2c06b8c3b07ee) (w 0x1f943f387550f72 0x35840f981f10fd6 0x143c2d186131a82 0xd8c170803b0c82)) (q (w 0x8a2045c19d12d2 0x8547d88fad074a 0x1940e78ef1035e 0x3ac045895f0692) (w 0xb840378131025a 0x1c9c2cb80e10052 0x20c437680330c82 0x27410283730892))) (q (q (w 0x3712014c007002a 0x8141c28831033a 0x54287809d0052 0x1bb401986410e4e) (w 0xa600a82550186 0x274070839500e9 0x2b4186813f013e 0x19600a848d0052)) (q (w 0x1c4a9834b12a9 0x161410983d280eb 0x22e0038641091a 0x22c4af81710a35) (w 0xb3c19881e10046 0xe4421a8309040a 0x143c376809d01c2 0x1c14d8019027e))))) (q (q (q (q (w 0xa4056803300ca 0x9540618015091a 0x61a011c0e7002a 0x26a014c3fd07f6) (w 0x292032c48d0952 0x252c18b80e110fa 0x292045c0070036 0x8c04dc1c501c2)) (q (w 0x186c01f8dc4814b 0x274201808b014a 0xcc32080150a1e 0xfe00380230036) (w 0xe4453080e10175 0x22e003828511b6 0xcfc0f58755054d 0x358c5da8d410fd6))) (q (q (w 0x4b441f80eb06ce 0x112c3fc806b0666 0x5841da8423088e 0xa6c0ce8101099a) (w 0x3b446f88dd1036 0x100c00d850f01c2 0x45c00385b10c82 0x27404d808b050a)) (q (w 0x8c0198015007e 0x11a408283b2807f 0x23c18b80e108b2 0x1b4c3928023000e) (w 0x1bb40198641007e 0x73c7b58880807f 0x79c3f2823d0f72 0xd8c3048d6100de)))) (q (q (q (w 0xc640e289190a1e 0x8c358804b0cba 0xfc00a848d0066 0x8c0258379000e) (w 0x22e01f8015091a 0x1974045887d06f1 0x54287848d0096 0xfc01186b10066)) (q (w 0x1c9404780228097 0xcc320804b0da6 0x12a4051404b8dda 0xfc0118033002a) (w 0x8c01f80bd0096 0x2fea00ac021002a 0x24ac0038015089a 0x230c4a94023800e))) (q (q (w 0x5449589510046 0x150c02a4023800e 0x34416980dd00fa 0x1bb418480f506ee) (w 0x2552019c6af002a 0x2d9a011c0070046 0x19cc33b86e70252 0x27847b884eb01b6)) (q (w 0x1c7c011848d00ea 0x254400a854912aa 0x19a011c689000e 0x3cc095403f8b82) (w 0x19e39080e88097 0x25440118953002a 0x22e3458023800e 0x26e00a84810565)))))) (q (q (q (q (q (w 0xaac0068e7900a9 0x308c1b9807d00f2 0x2abc1f940798e3e 0x69c07e8381025e) (w 0x14a40a240a386e6 0x29643e48054814b 0x49461682d301ba 0x34407a808900da)) (q (w 0x114c77c406d86ee 0xb4c38f80130dc2 0x7dc1c3812c8177 0x41c1788239039e) (w 0x154430082330cda 0x2ec1ed80170182 0x1c7c03c82d30546 0x1e61a8837312ea))) (q (q (w 0x46c1948031017d 0x12546988387022a 0x5c0098483073a 0x230c2308af31846) (w 0x1741c540138e3e 0x4c060807d0662 0x202c14c803f12be 0x472009c8c302fe)) (q (w 0x65400940179d02 0x54461817f1016 0xcc42a88e506c6 0x1e41018975014a) (w 0x8c3488015013a 0x10b2009c08b030a 0x2e5402c4033819e 0x444357800106ee)))) (q (q (q (w 0x69c070804a807f 0x1661a182b68097 0x176161846100fd 0x215402e80590139) (w 0x54244804b1062 0x4a03cc373091a 0x4c03c89231182 0x9a40f040798116)) (q (w 0x239203ec0e30232 0x5bc1b382571e2e 0x58c4c688551016 0x5438f82c308fe) (w 0x1a4401140a5891a 0x4c03c80a5013a 0x3ec05f40238116 0x19c0114079800e))) (q (q (w 0x1644174023802a 0x22c4ba406790a6 0x129c033408b8046 0x4c18b81c70912) (w 0x19e00a808b0046 0x11d441781ef0599 0x6c4ae801500b2 0x19c49082550116)) (q (w 0x12bc1b180130046 0x8c0458015062e 0x76402d882e814b 0xac404c885300b2) (w 0x19c4908255002a 0x6422d813f0026 0x8c05288e30d46 0xaa403e40138116))))) (q (q (q (q (w 0x3640d5841d16da 0x7e4009864106e6 0x1c04e801509e6 0x235c017824c8047) (w 0x4c00a85490dda 0x1660388012805f 0x190400a81ab00e5 0x27401183e50026)) (q (w 0x209c34588308047 0x2fea011c0070046 0x17cc2b7405b800e 0x1e0425940678386) (w 0x4dc26040719e42 0x19e1d1806700e2 0x2cfc618807b07d6 0x6144af8c6b0366))) (q (q (w 0x1ed4065805b12a6 0x1e1453289ab063a 0xbc09d80590f06 0x1bb41b98c450536) (w 0x26c00980150a92 0x254a038c0070046 0xfb2039c00700b6 0x10dc0d6880b053e)) (q (w 0x190400a868b030a 0x4c309819306ce 0x68c4a5407380e6 0x257a03ec0071256) (w 0xbbc00a81a30d16 0x1ce039801500fa 0x2cfc03d80670cdd 0x16c4a9818512be)))) (q (q (q (w 0x26ac18e87b50196 0x4ec02c87830f0a 0x1cc622829b005e 0x1bb404d802300e2) (w 0x4c32080150a92 0x8e0038061000e 0x5457183c70ef5 0x38422f402f800e)) (q (w 0xbe202dc1a709d6 0xdcc6228059005e 0x8c00981a70946 0x2392011c007002a) (w 0x1c01188db0d16 0x5424088be8047 0x1c01182f9000e 0x52c17f820c8047))) (q (q (w 0x4840928409125e 0x40c1bb803d01a2 0x5437687090d5e 0xc5418480130c82) (w 0x1b2017c0070046 0x5437686af0206 0xbc0c2403d8612 0x22fa017c023007a)) (q (w 0xacc00386ed004a 0x8e011802f013a 0x1c46d80591295 0x6c1658691004b) (w 0x168400a8203013a 0x8c3588185080e 0x154c0f08016805f 0x374044803f1672))))))) (q (q (q (q (q (q (w 0xddc0688099045e 0x6c37681030002 0x298422d813f0d42 0xbc003801502be) (w 0x5e01186b1030a 0x8e46a80590cb9 0x5c246868b00e9 0x92017c6890d62)) (q (w 0x6c4a580130b56 0x96003802f12a6 0x6b41cf80690155 0x5dc1458803010a) (w 0x64c0778bd50316 0x209c42583430a3a 0x5c05484550096 0x26643f587550f1a))) (q (q (w 0x540e28f71001e 0xbc4a9801b1296 0x94003801306c6 0x257a01ec00711b6) (w 0x6b41a4880b1eaa 0x102c1d8817b0662 0x1054019851d0326 0x195c42a86850866)) (q (w 0x115402582370da2 0x2394418836304a6 0x19041b98f710892 0x11e401780170026) (w 0xf2019c01509d6 0x152401980e50d22 0x392019c02f002a 0x1e0c09d404b8d22)))) (q (q (q (w 0x16c418885513a6 0x5c32088e50806 0xcc14d8015005e 0x152402580070026) (w 0xce00a803d005e 0xcc18b8f710095 0xf400a802f0a92 0x39418789228067)) (q (w 0x5c00a854904aa 0xf601980a1005e 0x942d886970045 0xbc0098033007a) (w 0x248c275816f0047 0x542a480e504aa 0x1312012c017005e 0x960038025005e))) (q (q (w 0x542a48d3701c9 0x94351845b005e 0x49c012402f8046 0x2640af40338046) (w 0x94011813f002a 0x2d6c597884a802b 0xd1417e81e7041a 0x6c09f8a7b06b2)) (q (w 0x2f6c01286a308b6 0x5c01980130536 0x1c0118019005e 0xbc00a884c805f) (w 0xa6c5ed80250036 0x6400b80330026 0x1a2403a40138046 0x1c4a989570162))))) (q (q (q (q (w 0xb9c4be40158026 0x5e009818512ea 0x1fa00cc0150d16 0xab423282f71e16) (w 0x15c0378131035e 0x25f402e84490e22 0x81405b837304a6 0x11e404e8019091a)) (q (w 0x1a2c00a40198026 0x1a1c0a183a68047 0x6ec35386c507c6 0x8c0c2897d08d6) (w 0x4c2c28cf306e6 0xa846b44023800e 0x8dc12c808302c2 0x1a140cf8d270396))) (q (q (w 0x204205811f0086 0x9603783730892 0x8dc24583a50069 0xbe23c82531e16) (w 0xfd422880971079 0xb4c10b82a1005e 0x21c0d78009004a 0x94c246806f0262)) (q (w 0x1124011820508f2 0x94c4be815b06e6 0x643208023040a 0x4c0038479013a) (w 0x73c21988948033 0x1bc0968a7d0047 0x961b9817301c2 0x1bc09680231de1)))) (q (q (q (w 0x8e23c825306e6 0x27400c8025040a 0x5434b816c8033 0xc0a00cc0130032) (w 0x14d41d440258146 0xb7c24d8161001a 0x62019c4cb0e22 0xe6200ac0150d22)) (q (w 0xd0462a401987fe 0x24e445580ae806b 0x2c070809f059e 0x2e009830d027e) (w 0x440228025007d 0x4c186800b02da 0xa4255816c8017 0x2e00980150016))) (q (q (w 0x154066806f0259 0xc34480839703f6 0x2fa012c01312fa 0x940e7830d01ba) (w 0x2e00a813f0016 0x4c0b681a30605 0x24e4005896303fe 0x12402a40158026)) (q (w 0x1bc1a48895025a 0x11cc21982d906e6 0x5b4002840101aa 0x4c1b9800b12c6) (w 0x6e200ac0150956 0x9600380130d16 0x23840aa83ff06dd 0xa0c23780d50446)))))) (q (q (q (q (q (w 0xa6009802d04fa 0x34d2016c0070dad 0x3403d802d0692 0xc04037843f08aa) (w 0x34d2016c0110016 0x9201ec00d00f6 0x24d200ac015005a 0x2c4af897d008e)) (q (w 0x2c0de402d8026 0x54016897d126a 0x2b4c00c402d8026 0xb6c168816a8033) (w 0xb7404889fb0392 0x1bc13e802b010e 0x25f435280230052 0x257c00980e106e6))) (q (q (w 0xb42a4848d0016 0x33c416b4029802a 0x1ca4006862f0786 0xae2248a8903da) (w 0x6bc7d8802f098d 0xd2403781310056 0x257c4be89530046 0x3841b985490016)) (q (w 0x1c00980150052 0x8e016854900ca 0xd2403786d10079 0x2c4af845501c2) (w 0x8e00a8023128a 0x8c32e84c50099 0x54016848d0016 0xdea005c0070026)))) (q (q (q (w 0x560098479000a 0x4c00583cf11dd 0xa6049800a8047 0x1a5c00984010259) (w 0x4c4ab800b038a 0xc6400a402b800e 0x56009800b124e 0x1c9410f80091661)) (q (w 0x11e400f8319011e 0x6c0e2802b002a 0x8c014848d0016 0x2c09e806f000e) (w 0x5602989788013 0x2600581270011 0x2e00980151291 0x3dc4a980b100e9))) (q (q (w 0x24ca00ac007013a 0x13e4388836d016e 0x2c400b401f870a 0x2e441e4017891a) (w 0x1ac102802f089e 0x1e7c4058177010a 0x1df414582990ea2 0x2b2c077851119fa)) (q (w 0x132c0ce885506c2 0x2dc41882df0066 0x840f782c9040a 0x8e004809d002e) (w 0x24b4014c0e10081 0x257a015c0091266 0xac10280b70052 0x27400f80170046))))) (q (q (q (q (w 0x56004800b002a 0x7e34e8ad908b1 0x7c00b80150159 0x1f5200ac09d0016) (w 0x4c0b6892104da 0x254c25681b8802f 0x1cd200fc013000e 0x1a4400f402380a2)) (q (w 0xd64174401f8042 0x5c00f80148053 0x9c0e9401f8016 0x11ac00c86191bc2) (w 0xd840e640198012 0x1c13540278012 0x5c00a801f1c06 0xd3c76040158016))) (q (q (w 0x6bc1f8859100c6 0x11b40b288390652 0x22541a38e6d03b6 0x4344ce893305fa) (w 0xb3c01880ff0206 0xe4421a830b00f2 0x4fc07083090572 0xc0400fc0090d52)) (q (w 0xae00a800b002e 0xb540698063035d 0x2674015897501be 0xc2c03c82cf01fe) (w 0x38418482b90722 0x7c24686a9027e 0x240058017002a 0xb8c0698078803f)))) (q (q (q (w 0x175c12f802b8722 0x6c22d82270d82 0x5409f86a9003e 0x2e004800b002e) (w 0x25f400ac205181d 0x25e424081091272 0x1c00480130016 0x1ec1608a82803f)) (q (w 0xb60d58455087e 0x1102018c0b10565 0x183c1ec866d04f2 0x223c4cd8f8f0576) (w 0x5640c880b30c52 0x34295807b0e32 0x1c0048455087e 0x7c00a80308067))) (q (q (w 0x109c0194015800e 0x1704171403181c2 0x25d4213888f0062 0x5421f800d0072) (w 0x2c0708455005a 0x2e0038009003e 0x4c0058017124d 0x4c01c816c8017)) (q (w 0x249c0028434801b 0x4c7b340158026 0x1b7c1834017800e 0x40408f847308d2) (w 0x2c3208401062e 0x25f40048013000a 0x3e2002c013002e 0x12b4012401f87a6)))))))) (q (q (q (q (q (w 0x1a9c00c40258042 0x9e0cb8026805b 0x31410e801d0045 0x1dfc3b18f1d183a) (w 0x240f7829b0f1a 0x33f41ad82c6803b 0x123c24985f304fe 0x1f4462886170fc2)) (q (w 0xa6c00e87b30f7a 0x36da011c009033a 0x7e070806b003e 0x20c400f80231015) (w 0x84c013885508ba 0x311414d864112be 0xbc211895312d2 0x8aa00fc0070012))) (q (q (w 0x1244014402381de 0x17b437484cd04fe 0x264c3e587af0fc2 0x3d243c187890f16) (w 0x1c3441882d306b2 0x14f422e837d1016 0x18bc0118855012a 0x1b14017801f0d4a)) (q (w 0x1c0048c450536 0x8e00384c4803f 0x7a414084290299 0x1e2401a8b230f96) (w 0x3bc71e8361044a 0x4c2f7829b032e 0x8c04e40298012 0x7e0c28021003e)))) (q (q (q (w 0x2414d80271211 0xa44a54023800e 0x8e0038023109a 0x142428682250305) (w 0x1ecc3e8827f0922 0x1b5400e85f50bee 0x26944a688271006 0x7634880070012)) (q (w 0x201441485ef0831 0xccc05a801d1296 0x40404e84cd0046 0x3c418b870f0b42) (w 0x7c00d869d08b2 0x61414d864101c2 0x7600480070042 0x216c00fc6910139))) (q (q (w 0x7446d88e5050a 0x94003802d0076 0x1082002c0050016 0x384184836507a6) (w 0x106c1098af9082a 0x4fc11386c502a2 0x240038cf30d52 0x384184802a803b)) (q (w 0x190400e8009027e 0x326c0e0816a803b 0x34c0ed899d05a6 0x1e416788971932) (w 0x3d41c880a70032 0x38421a83090572 0x4fc00a86a9003a 0x16004800b000a))))) (q (q (q (q (w 0x249c136885b18f9 0x1c009800502da 0x1c4c0708bea800b 0x19046078007002b) (w 0x1c00b80050016 0x25f448f801e802f 0x2c32089570802 0x27200cc0070026)) (q (w 0x131200ac007002a 0x6400a80070072 0x2c3208005002e 0x2c00689268017) (w 0x11e4002c013000a 0x4c53c89568017 0x2afc002400d800e 0x2c0068011000e))) (q (q (w 0x4634b8004801b 0x14a00ac4db0da9 0x5e00980c70026 0x10ac628876d006d) (w 0x1d8c5328f1d043a 0x9fc3d987ab0f1a 0x504407804f0a0e 0x216400181a5106a)) (q (w 0x25c435083a103de 0xa6c4ab89630b4e 0x101c21b818f12f2 0x252400b83170036) (w 0x2c0098009091a 0x1dc1374003800e 0x17c16980dd0302 0x40c000837701a2)))) (q (q (w 0x1c9421b800311d2 0x5c35083170192 0x4c0038009001a 0x6ac00a88348003) (w 0x3c2f78437031e 0x25e44ab8203062e 0x4c0028009002e 0x60068001000e)) (q (w 0x274003800b117d 0x4006831710b6 0x1ac404681848003 0x60028001001a) (w 0x4006803912ad 0x88013000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  intro h28 h32 h44 h58 h64 h76 h100
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752717 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3909,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,(R u101 Z1896 101),Z2793⟩,⟨⟨(R Z297 u69 69),Z4006,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1168 85),Z2161,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z547 76),Z4093,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1391,Z2378,Z3252⟩,⟨Z760,(R Z1601 u96 96),(R Z2592 u122 122),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,Z1957,Z2832⟩,⟨⟨Z379,Z4024,Z379,Z379⟩,Z1214,(R Z2219 u108 108),(R u121 Z3028 121)⟩,⟨⟨(R u76 Z602 76),Z4120,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u85 Z1481 85),Z2411,Z3307⟩,⟨(R u76 Z804 76),(R u101 (R u65 Z1704 65) 101),Z2647,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,Z2009,Z2859⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,(R u121 Z1277 121),(R u101 Z2313 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,(R u32 Z1515 32),Z2431,Z3351⟩,⟨Z894,(R u100 Z1796 100),(R u100 Z2679 100),Z3817⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3984,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1104 85),(R u100 Z2054 100),Z2900⟩,⟨⟨(R u76 Z501 76),Z4060,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1341,Z2359,Z3204⟩,⟨⟨Z709,Z4152,Z709,Z709⟩,(R u32 Z1559 32),(R Z2484 u108 108),Z3514⟩,⟨Z932,(R u100 Z1854 100),(R u37 (R u21 Z2710 21) 37),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R u37 Z1908 37),Z2798⟩,⟨⟨Z308,Z4010,Z308,Z308⟩,Z1180,(R Z2168 u122 122),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,(R u76 Z1423 76),Z2383,Z3261⟩,⟨Z773,(R u32 Z1620 32),(R (R Z2616 u49 49) u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R u37 Z1961 37),Z2840⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,Z1221,(R u44 Z2224 44),(R u121 Z3038 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4124,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u85 Z1488 85),Z2415,(R Z3316 u96 96)⟩,⟨(R u76 Z814 76),(R u100 Z1752 100),Z2652,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3972,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),Z2026,(R Z2883 u64 64)⟩,⟨⟨(R Z480 u12 12),Z4046,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2322 101),(R u121 Z3138 121)⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1536,Z2435,Z3395⟩,⟨Z906,(R u100 Z1800 100),(R u100 Z2683 100),Z3828⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3991,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1108 85),Z2061,Z2907⟩,⟨⟨Z505,Z4064,Z505,Z505⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2366,(R Z3209 u122 122)⟩,⟨⟨Z718,Z4156,Z718,Z718⟩,Z1566,(R u121 Z2516 121),Z3524⟩,⟨Z941,(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,(R u101 Z1933 101),Z2806⟩,⟨⟨Z333,Z4014,Z333,Z333⟩,(R u32 Z1191 32),(R u44 Z2177 44),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z558,Z4101,Z558,Z558⟩,(R u76 Z1430 76),Z2389,Z3292⟩,⟨Z779,(R (R u32 Z1630 32) u64 64),Z2630,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,(R u101 Z1987 101),Z2850⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u96 96),(R u44 (R (R Z2247 u12 12) u36 36) 44),Z3052⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4128,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1500,Z2420,Z3321⟩,⟨Z830,Z1756,Z2660,Z3763⟩⟩,⟨⟨⟨Z147,Z3976,Z147,Z147⟩,(R u85 Z1066 85),(R u100 Z2044 100),Z2887⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1326,Z2336,Z3155⟩,⟨⟨Z688,Z4144,Z688,Z688⟩,Z1546,Z2470,Z3460⟩,⟨Z924,Z1810,(R u100 Z2687 100),Z3832⟩⟩,⟨⟨⟨Z261,Z3997,Z261,Z261⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z2911⟩,⟨⟨Z532,Z4084,Z532,Z532⟩,Z1372,Z2370,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z723,Z4160,Z723,Z723⟩,Z1591,Z2570,Z3564⟩,⟨Z954,(R (R u100 Z1870 100) u108 108),Z2765,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1011 u28 28),(R u101 Z1938 101),Z2814⟩,⟨⟨Z344,Z4018,Z344,Z344⟩,(R u32 Z1199 32),Z2207,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u76 Z594 76),Z4116,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u76 Z1440 76),Z2398,Z3298⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1672 1) 37),Z2643,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,(R u101 Z1997 101),Z2854⟩,⟨⟨(R u65 Z446 65),Z4037,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3096⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,(R u32 Z1511 32),Z2426,Z3333⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2675,Z3787⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3980,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2049 100),Z2896⟩,⟨⟨(R u76 Z497 76),Z4056,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1337 u122 122),Z2345,Z3188⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,Z1553,Z2477,Z3508⟩,⟨Z928,(R u100 Z1847 100),Z2691,Z3868⟩⟩,⟨⟨⟨Z287,Z4001,Z287,Z287⟩,(R u85 Z1158 85),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z543 76),Z4088,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1387,Z2374,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z751,Z4164,Z751,Z751⟩,Z1597,Z2586,Z3575⟩,⟨Z969,(R u101 Z1891 101),Z2778,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,(R u101 Z1898 101),Z2794⟩,⟨⟨(R Z298 u69 69),Z4007,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R (R Z2164 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z548 76),Z4094,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1392,Z2379,Z3258⟩,⟨Z763,(R Z1602 u96 96),(R Z2593 u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1958,Z2837⟩,⟨⟨Z399,Z4025,Z399,Z399⟩,Z1215,(R Z2220 u108 108),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z603 76),Z4121,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u85 Z1482 85),Z2412,(R Z3312 u96 96)⟩,⟨Z805,Z1712,Z2648,Z3727⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3968,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1045 21),Z2011,Z2875⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u121 Z1280 121),(R u101 Z2316 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z660,Z4137,Z660,Z660⟩,(R u32 Z1516 32),Z2432,Z3375⟩,⟨Z896,(R u100 Z1797 100),Z2680,Z3820⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3985,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1105 85),(R u100 Z2055 100),Z2903⟩,⟨⟨Z502,Z4061,Z502,Z502⟩,Z1358,Z2361,(R Z3205 u122 122)⟩,⟨⟨Z710,Z4153,Z710,Z710⟩,(R u32 Z1560 32),Z2485,Z3515⟩,⟨Z933,(R u100 Z1856 100),(R u37 (R u21 Z2716 21) 37),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,(R u37 Z1913 37),Z2802⟩,⟨⟨(R Z323 u5 5),Z4011,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,(R (R Z2169 u108 108) u122 122),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z555,Z4098,Z555,Z555⟩,Z1424,Z2385,Z3262⟩,⟨Z775,(R u32 (R Z1627 u28 28) 32),(R (R Z2618 u49 49) u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R u37 Z1970 37),Z2841⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,Z1224,(R u44 Z2226 44),(R u121 Z3039 121)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4125,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,(R u85 Z1490 85),Z2416,Z3317⟩,⟨(R u76 Z816 76),(R u100 Z1753 100),Z2654,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3973,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),Z2031,(R Z2884 u64 64)⟩,⟨⟨(R u76 Z486 76),Z4047,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1317,Z2325,(R u121 Z3143 121)⟩,⟨⟨(R Z669 u69 69),Z4141,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1543,(R u44 Z2453 44),Z3397⟩,⟨Z920,(R u100 Z1801 100),Z2684,Z3829⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3992,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z2908⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2367,(R Z3210 u122 122)⟩,⟨⟨Z719,Z4157,Z719,Z719⟩,Z1571,Z2537,Z3525⟩,⟨Z943,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R u101 Z1934 101),Z2811⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,Z1192,(R u44 Z2179 44),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z564,Z4102,Z564,Z564⟩,(R u76 Z1434 76),Z2390,Z3293⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2639,Z3649⟩⟩,⟨⟨⟨Z87,Z3959,Z87,Z87⟩,Z1028,(R u101 Z1988 101),Z2851⟩,⟨⟨(R u65 Z440 65),Z4033,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1232 u96 96),(R u44 (R (R Z2248 u12 12) u36 36) 44),Z3083⟩,⟨⟨Z618,Z4129,Z618,Z618⟩,(R u32 Z1501 32),Z2421,Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2662,Z3764⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3977,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1068 85),Z2045,Z2888⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,Z1328,Z2341,Z3158⟩,⟨⟨Z694,Z4145,Z694,Z694⟩,(R Z1547 u96 96),Z2471,Z3465⟩,⟨Z925,Z1811,Z2688,Z3854⟩⟩,⟨⟨⟨Z262,Z3998,Z262,Z262⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z539 76),Z4085,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1375,Z2371,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z724,Z4161,Z724,Z724⟩,Z1592,Z2579,Z3568⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),Z2766,Z3899⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R Z1013 u28 28),(R u101 Z1939 101),Z2815⟩,⟨⟨(R Z348 u69 69),Z4020,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u32 Z1200 32),Z2214,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u76 Z596 76),Z4117,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1442 u96 96),Z2399,Z3301⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),Z2644,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3963,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u101 Z1998 101),Z2855⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),(R u101 Z2307 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z645,Z4133,Z645,Z645⟩,(R u32 Z1512 32),Z2427,Z3337⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R u100 Z2676 100),Z3789⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3981,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1085 21),(R u100 Z2050 100),Z2897⟩,⟨⟨(R u76 Z498 76),Z4057,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1338 u122 122),Z2348,Z3198⟩,⟨⟨Z701,Z4149,Z701,Z701⟩,(R u32 Z1554 32),Z2481,Z3509⟩,⟨Z929,(R u100 Z1848 100),(R u100 Z2692 100),Z3874⟩⟩,⟨⟨⟨Z288,Z4002,Z288,Z288⟩,(R u85 Z1159 85),(R u44 Z2130 44),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z544 76),Z4089,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1388,Z2375,Z3240⟩,⟨⟨Z753,Z4165,Z753,Z753⟩,Z1598,(R Z2588 u122 122),Z3577⟩,⟨Z970,(R u101 Z1892 101),Z2790,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u101 Z1901 101),Z2796⟩,⟨⟨Z300,Z4008,Z300,Z300⟩,(R u85 Z1170 85),(R (R Z2166 u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z550,Z4095,Z550,Z550⟩,Z1393,Z2381,Z3259⟩,⟨Z771,(R Z1603 u96 96),Z2594,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,(R u37 Z1959 37),Z2838⟩,⟨⟨Z400,Z4026,Z400,Z400⟩,Z1218,(R Z2221 u108 108),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z605 76),Z4122,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u85 Z1484 85),Z2413,(R Z3314 u96 96)⟩,⟨(R u76 Z808 76),(R u100 Z1749 100),Z2649,Z3730⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3970,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2019,(R Z2880 u64 64)⟩,⟨⟨Z465,Z4044,Z465,Z465⟩,Z1282,(R u101 Z2317 101),(R u121 Z3132 121)⟩,⟨⟨(R Z665 u69 69),Z4138,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1532,Z2433,Z3384⟩,⟨Z897,(R u100 Z1798 100),(R u100 Z2681 100),Z3825⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3986,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1106 85),(R u100 Z2056 100),Z2905⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,(R (R Z1362 u25 25) u28 28),Z2362,(R Z3206 u122 122)⟩,⟨⟨Z713,Z4154,Z713,Z713⟩,(R u32 Z1562 32),(R Z2486 u108 108),Z3517⟩,⟨Z934,(R u100 Z1860 100),(R u101 (R u85 Z2736 85) 101),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u37 Z1915 37),Z2803⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,(R u32 Z1187 32),Z2170,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z556,Z4099,Z556,Z556⟩,(R u76 Z1428 76),Z2387,Z3263⟩,⟨Z776,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2619 u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 Z1985 101),Z2842⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,Z1227,(R u44 Z2229 44),(R u121 Z3040 121)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4126,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R u85 Z1493 85),Z2417,Z3318⟩,⟨(R u76 Z821 76),(R u100 Z1754 100),Z2656,Z3761⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z488 76),Z4048,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1319,Z2329,(R u121 Z3144 121)⟩,⟨⟨(R Z670 u69 69),Z4142,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1544,(R Z2459 u64 64),Z3415⟩,⟨Z922,Z1808,(R u100 Z2685 100),Z3830⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3995,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1110 85),(R u121 Z2096 121),Z2909⟩,⟨⟨Z528,Z4082,Z528,Z528⟩,(R (R Z1366 u28 28) u59 59),Z2368,Z3211⟩,⟨⟨Z720,Z4158,Z720,Z720⟩,Z1572,Z2541,Z3531⟩,⟨Z944,(R (R u100 Z1868 100) u108 108),Z2753,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R u101 Z1936 101),Z2812⟩,⟨⟨Z335,Z4016,Z335,Z335⟩,(R u32 Z1193 32),Z2188,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u76 Z592 76),Z4114,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1435,Z2392,Z3295⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2641,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1029,(R u101 Z1995 101),Z2852⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1233 u96 96),Z2276,Z3085⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,(R u32 Z1503 32),Z2424,Z3325⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2665,Z3776⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3978,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1069 85),Z2046,Z2891⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1331,Z2342,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z697,Z4146,Z697,Z697⟩,(R Z1548 u96 96),Z2475,Z3467⟩,⟨Z926,Z1817,(R u100 Z2689 100),Z3861⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3999,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z541 76),Z4086,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1384,Z2372,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z747,Z4162,Z747,Z747⟩,Z1595,Z2580,Z3572⟩,⟨Z967,(R u101 Z1889 101),Z2767,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1014 u28 28),(R u101 Z1940 101),Z2823⟩,⟨⟨(R Z352 u69 69),Z4021,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1201,(R Z2217 u108 108),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z597 76),Z4118,(R u76 Z597 76),(R u76 Z597 76)⟩,(R (R Z1470 u25 25) u61 61),Z2401,Z3302⟩,⟨(R u32 Z793 32),(R u101 (R u65 Z1698 65) 101),Z2645,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3964,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u101 Z1999 101),Z2856⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),(R u101 Z2310 101),(R Z3100 u122 122)⟩,⟨⟨Z647,Z4134,Z647,Z647⟩,(R u32 Z1513 32),Z2428,Z3339⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2677,Z3792⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3982,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1102,Z2051,Z2898⟩,⟨⟨(R u76 Z499 76),Z4058,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1339 u122 122),Z2356,Z3199⟩,⟨⟨Z702,Z4150,Z702,Z702⟩,(R u32 Z1557 32),(R Z2482 u108 108),Z3510⟩,⟨Z930,(R u100 Z1850 100),(R u100 Z2693 100),Z3875⟩⟩,⟨⟨⟨Z291,Z4003,Z291,Z291⟩,(R u85 Z1166 85),Z2150,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z545 76),Z4090,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1389,Z2376,Z3245⟩,⟨⟨Z754,Z4166,Z754,Z754⟩,Z1599,(R Z2589 u122 122),Z3578⟩,⟨Z971,(R u101 Z1894 101),Z2791,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z305,Z4009,Z305,Z305⟩,(R u85 Z1171 85),(R (R Z2167 u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z551,Z4096,Z551,Z551⟩,Z1422,Z2382,Z3260⟩,⟨Z772,(R Z1604 u96 96),(R (R Z2615 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3953,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,(R u37 Z1960 37),Z2839⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,Z1220,Z2222,(R u121 Z3037 121)⟩,⟨⟨(R u76 Z612 76),Z4123,(R u76 Z612 76),(R u76 Z612 76)⟩,(R u85 Z1487 85),Z2414,(R Z3315 u96 96)⟩,⟨(R u76 Z810 76),(R u100 Z1750 100),Z2651,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3971,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z2025,(R Z2881 u64 64)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1288,(R u101 Z2320 101),(R u121 Z3137 121)⟩,⟨⟨(R Z666 u69 69),Z4139,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1533,Z2434,Z3388⟩,⟨Z898,(R u100 Z1799 100),Z2682,Z3826⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3990,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1107 85),Z2057,Z2906⟩,⟨⟨Z504,Z4063,Z504,Z504⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2365,(R Z3207 u122 122)⟩,⟨⟨Z715,Z4155,Z715,Z715⟩,(R u32 Z1563 32),(R Z2487 u108 108),Z3521⟩,⟨Z936,(R u100 Z1863 100),(R u101 (R u85 Z2742 85) 101),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,(R u101 Z1932 101),Z2804⟩,⟨⟨Z332,Z4013,Z332,Z332⟩,Z1189,(R u44 Z2175 44),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z557,Z4100,Z557,Z557⟩,Z1429,Z2388,Z3291⟩,⟨Z777,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2620 u49 49) u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R u101 Z1986 101),Z2849⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1229 u96 96),(R u44 Z2235 44),(R u121 Z3041 121)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4127,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1496,Z2418,Z3319⟩,⟨(R Z827 u96 96),Z1755,Z2658,Z3762⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,(R u85 Z1065 85),(R u100 Z2043 100),Z2886⟩,⟨⟨(R u76 Z489 76),Z4049,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1325,Z2333,(R u121 Z3150 121)⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,Z1545,Z2465,Z3458⟩,⟨Z923,Z1809,Z2686,Z3831⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3996,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1111 85),(R u121 Z2100 121),Z2910⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,Z1370,Z2369,Z3231⟩,⟨⟨Z722,Z4159,Z722,Z722⟩,Z1573,(R Z2564 u49 49),Z3563⟩,⟨Z945,(R (R u100 Z1869 100) u108 108),Z2764,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1010 u28 28),(R u101 Z1937 101),Z2813⟩,⟨⟨Z336,Z4017,Z336,Z336⟩,(R u32 Z1197 32),(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u76 Z593 76),Z4115,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u76 Z1436 76),Z2394,Z3296⟩,⟨(R u32 Z787 32),Z1659,Z2642,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u101 Z1996 101),Z2853⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1234 u96 96),(R (R Z2299 u41 41) u61 61),Z3087⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,(R u32 Z1504 32),Z2425,Z3328⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,Z2674,Z3784⟩⟩,⟨⟨⟨Z173,Z3979,Z173,Z173⟩,(R u85 Z1073 85),(R u100 Z2048 100),Z2893⟩,⟨⟨(R u76 Z496 76),Z4055,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1336 u122 122),Z2344,Z3187⟩,⟨⟨Z698,Z4147,Z698,Z698⟩,(R Z1550 u96 96),Z2476,Z3491⟩,⟨Z927,(R u100 Z1845 100),(R u100 Z2690 100),Z3866⟩⟩,⟨⟨⟨Z284,Z4000,Z284,Z284⟩,(R u85 Z1157 85),Z2112,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z542 76),Z4087,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1386,Z2373,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z749,Z4163,Z749,Z749⟩,Z1596,Z2583,Z3574⟩,⟨Z968,(R u101 Z1890 101),Z2768,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3948,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1015 u28 28),(R u101 Z1941 101),Z2824⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,(R u32 Z1202 32),(R Z2218 u108 108),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z599 76),Z4119,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u85 Z1475 85),Z2409,Z3304⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1703 65) 101),Z2646,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3965,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,(R u101 Z2000 101),Z2858⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),(R u101 Z2311 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z648,Z4135,Z648,Z648⟩,(R u32 Z1514 32),Z2430,Z3341⟩,⟨Z883,(R Z1787 u36 36),Z2678,Z3810⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3983,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1103 85),Z2052,Z2899⟩,⟨⟨(R u76 Z500 76),Z4059,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1340 u122 122),Z2358,Z3200⟩,⟨⟨Z707,Z4151,Z707,Z707⟩,(R u32 Z1558 32),(R Z2483 u108 108),Z3512⟩,⟨Z931,(R u100 Z1851 100),Z2695,Z3880⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4004,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),Z2152,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z546 76),Z4092,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1390,Z2377,Z3247⟩,⟨⟨Z756,Z4167,Z756,Z756⟩,(R Z1600 u96 96),(R Z2591 u122 122),Z3579⟩,⟨Z972,(R u101 Z1895 101),Z2792,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
