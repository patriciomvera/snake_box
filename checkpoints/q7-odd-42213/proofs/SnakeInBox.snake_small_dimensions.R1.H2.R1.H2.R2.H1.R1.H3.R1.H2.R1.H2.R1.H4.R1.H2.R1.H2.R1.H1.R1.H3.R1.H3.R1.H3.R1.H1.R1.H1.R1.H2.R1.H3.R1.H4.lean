import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2719956 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030800529) (lf 139104396091597) (lf 14228455508)) (node (lf 113809185431687) (lf 12953559201) (lf 3211529) (lf 16107044931)) (node (lf 1261025489527668744) (lf 14027448463) (lf 3490135) (lf 1261025489527668744)) (node (lf 123708011454617) (lf 68725987057693) (lf 10201530392) (lf 123708011454617))) (node (node (lf 4630585349) (lf 4228341787) (lf 13577312605488510992432) (lf 12080300084)) (node (lf 1204243) (lf 1630279) (lf 3522845) (lf 14227914836)) (node (lf 51131384569877) (lf 132505178595529) (lf 3285391) (lf 51131384569877)) (node (lf 56628540203047) (lf 53332690051153) (lf 10469859356) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 106115557187765) (lf 827445) (lf 15301640246)) (node (lf 83418980840616371454885892) (lf 128107668906121) (lf 3391797) (lf 15772418144)) (node (lf 122606218043535) (lf 8855446076609906933904) (lf 3383707) (lf 122606218043535)) (node (lf 7315267629) (lf 61029808136231) (lf 10604183582) (lf 7315267629))) (node (node (lf 110512261111941) (lf 1564735) (lf 141304224686305) (lf 15772155968)) (node (lf 1237015) (lf 6241755205) (lf 3227973) (lf 1925240)) (node (lf 53330676293661) (lf 123709622493337) (lf 10939990040) (lf 53330676293661)) (node (lf 12819226767) (lf 132506789388489) (lf 15301640227) (lf 12819226767)))) (node (node (node (lf 1335429) (lf 12685058197) (lf 8855504637150434525356) (lf 1376358)) (node (lf 113810124955783) (lf 1614019) (lf 3211535) (lf 16913031292)) (node (lf 10404369013426501148690) (lf 8781650092566125265038) (lf 3318163) (lf 10404369013426501148690)) (node (lf 319523) (lf 53332690034775) (lf 10940022812) (lf 319523))) (node (node (lf 10000343173) (lf 104466222637210) (lf 9445818464107210014928) (lf 12080472116)) (node (lf 10403094675) (lf 56630687948871) (lf 3309861) (lf 14228062292)) (node (lf 88521223397525) (lf 132505178595473) (lf 3539313) (lf 88521223397525)) (node (lf 96218610196615) (lf 1585320401323032608) (lf 11275583518) (lf 96218610196615))) (node (node (lf 40133852209159) (lf 139100906021045) (lf 1711436585126035516) (lf 16107044918)) (node (lf 117108525670547) (lf 8560262142083443769480) (lf 3506487) (lf 15301697636)) (node (lf 8191210140627843072142) (lf 14497259716) (lf 98965710602256) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 13208364209916567142438) (lf 12080930868) (lf 15906349229))) (node (node (lf 110512261243017) (lf 11732417495893935505438) (lf 3187075) (lf 13422362691)) (node (lf 47830836387863) (lf 14027432077) (lf 3457353) (lf 138554572243056)) (node (lf 53330676293649) (lf 119311240331416) (lf 105563317338136) (lf 53330676293649)) (node (lf 62126769446957) (lf 1925227) (lf 1925283) (lf 62126769446957)))) (node (node (node (lf 1597575) (lf 170428463505430) (lf 16175194319) (lf 1376376)) (node (lf 44533509398537) (lf 117111747322053) (lf 3375385) (lf 125357748158536)) (node (lf 102815008776339) (lf 53331750395977) (lf 3473761) (lf 102815008776339)) (node (lf 10773348923200854310916) (lf 15101321435) (lf 105563585773596) (lf 10773348923200854310916))) (node (node (lf 11074183301) (lf 35738221977645) (lf 1024121) (lf 138550545711156)) (node (lf 46730922074131) (lf 113263053914246) (lf 3326247) (lf 835670)) (node (lf 846764701413228692) (lf 132506252353741) (lf 3449251) (lf 846764701413228692)) (node (lf 1433763) (lf 1153045214564843680) (lf 10603749406) (lf 1433763))) (node (node (lf 9740205138888510980100) (lf 106115557073053) (lf 16980476092) (lf 13087801408)) (node (lf 117108525703317) (lf 1679555) (lf 3350935) (lf 138553766936676)) (node (lf 53328528793629) (lf 118761551593620) (lf 109960827043856) (lf 53328528793629)) (node (lf 4228259887) (lf 66527500755045) (lf 1597603) (lf 4228259887))) (node (node (lf 95118293082253) (lf 12819325087) (lf 3260675) (lf 704579)) (node (lf 47832447049751) (lf 1062963875027648652) (lf 3195211) (lf 47832447049751)) (node (lf 88521357598865) (lf 14899962010) (lf 116558433779736) (lf 88521357598865)) (node (lf 132503030849705) (lf 1958123) (lf 16912449571) (lf 132503030849705)))) (node (node (node (lf 1089541) (lf 12148088985) (lf 1080995317913600174) (lf 12080144436)) (node (lf 7674638247921714299016) (lf 125908377247941) (lf 3490073) (lf 138551887888456)) (node (lf 981886983818403986) (lf 53331750363153) (lf 3359079) (lf 981886983818403986)) (node (lf 125906229469349) (lf 15101321375) (lf 116558702215196) (lf 125906229469349))) (node (node (lf 4764803079) (lf 68723839311901) (lf 1024101) (lf 13422362678)) (node (lf 46731190542357) (lf 57729796874249) (lf 3309867) (lf 983126)) (node (lf 86441664234464075638292494) (lf 123709085524113) (lf 3187075) (lf 86441664234464075638292494)) (node (lf 1925307) (lf 129757943210148) (lf 125354929586206) (lf 1925307))) (node (node (lf 110512261111943) (lf 139100905971885) (lf 17249050817) (lf 123158187999296)) (node (lf 117108525670533) (lf 1794243) (lf 3473729) (lf 16912449638)) (node (lf 18143888220177) (lf 188022327394326) (lf 9664659472) (lf 18143888220177)) (node (lf 7449600047) (lf 66527500755017) (lf 14228414548) (lf 7449600047))) (node (node (lf 918828892453707908) (lf 1441187619047702560) (lf 3514795) (lf 15302418532)) (node (lf 1253401) (lf 7449862223) (lf 3342667) (lf 1253401)) (node (lf 123708011454623) (lf 53332555767885) (lf 10201382936) (lf 123708011454623)) (node (lf 132503030833321) (lf 110016824868412175078228012) (lf 12886278208) (lf 132503030833321))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 139104396091565) (lf 1376342)) (node (lf 96217938927759) (lf 9445602264933595480224) (lf 3227913) (lf 983107)) (node (lf 14563877015) (lf 14966972615) (lf 3539287) (lf 14563877015)) (node (lf 123708011454609) (lf 51132995575837) (lf 138548666662936) (lf 123708011454609))) (node (node (lf 2483134469) (lf 12819341499) (lf 13577312605488242360368) (lf 123157382692916)) (node (lf 1812111379) (lf 47834058006599) (lf 3490079) (lf 14227955796)) (node (lf 85835946946058649289785356) (lf 114912858284177) (lf 3375473) (lf 85835946946058649289785356)) (node (lf 56628540137479) (lf 53332689952801) (lf 15771861020) (lf 56628540137479))) (node (node (lf 1122313) (lf 106115557187741) (lf 696373) (lf 835638)) (node (lf 86321931657363) (lf 8560262142083443769540) (lf 3522869) (lf 131956428636256)) (node (lf 8191075032088930599054) (lf 8855446076609772716176) (lf 83572547584016) (lf 8191075032088930599054)) (node (lf 90673421238059478307602444) (lf 1612349146718330950) (lf 1376291) (lf 90673421238059478307602444))) (node (node (lf 92919001391241) (lf 35738356244535) (lf 141304224686273) (lf 131954281152576)) (node (lf 30238247673875) (lf 7315628109) (lf 3293509) (lf 16912449643)) (node (lf 35736342700049) (lf 119311307448473) (lf 11275534360) (lf 35736342700049)) (node (lf 16040452239) (lf 132506789388457) (lf 15302156388) (lf 16040452239)))) (node (node (node (lf 1597573) (lf 103366241058964) (lf 9298240007368015970476) (lf 1376363)) (node (lf 113811198828687) (lf 1630403) (lf 3457297) (lf 116561655005256)) (node (lf 87421711769747) (lf 1712209) (lf 3375457) (lf 87421711769747)) (node (lf 1351843) (lf 53332690001999) (lf 11275567132) (lf 1351843))) (node (node (lf 11074084997) (lf 1548349) (lf 9445818464107210014896) (lf 15772057652)) (node (lf 1220629) (lf 56630687883271) (lf 3162407) (lf 138552693194836)) (node (lf 103914654638235) (lf 123709085556937) (lf 3252619) (lf 103914654638235)) (node (lf 8560081976655523119240) (lf 123710025179345) (lf 98966650126366) (lf 8560081976655523119240))) (node (node (lf 40133852209157) (lf 139100906021021) (lf 17181941996) (lf 983094)) (node (lf 117110136283283) (lf 8560262142083443753096) (lf 3522871) (lf 15772450916)) (node (lf 8191210140077751713934) (lf 14497259668) (lf 9664118800) (lf 8191210140077751713934)) (node (lf 15906218125) (lf 1612349146650951718) (lf 442403) (lf 15906218125))) (node (node (lf 9887797121270329483268) (lf 12953575611) (lf 3195139) (lf 13423370312)) (node (lf 47830433718279) (lf 15906480325) (lf 3490121) (lf 16912449656)) (node (lf 88521357631641) (lf 123159866572952) (lf 10201096216) (lf 88521357631641)) (node (lf 62126769446929) (lf 893035) (lf 16107044899) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 170427993604118) (lf 16175194287) (lf 16912810108)) (node (lf 82209907429036952849055752) (lf 125907840344261) (lf 3408153) (lf 13422608456)) (node (lf 120407194820755) (lf 62128917192781) (lf 3490145) (lf 120407194820755)) (node (lf 10773348927598900822020) (lf 123710025195679) (lf 10469531676) (lf 10773348927598900822020))) (node (node (lf 13221666949) (lf 35738221977629) (lf 991333) (lf 12885426230)) (node (lf 29139004465171) (lf 1646665) (lf 3195179) (lf 876630)) (node (lf 846764701413228684) (lf 123709085556881) (lf 3473785) (lf 846764701413228684)) (node (lf 1532079) (lf 9445746397715736690848) (lf 109961766567966) (lf 1532079))) (node (node (lf 84122371432583) (lf 139101174472877) (lf 140753462083774) (lf 109964048269376)) (node (lf 117108257235077) (lf 1794253) (lf 3375425) (lf 876646)) (node (lf 35736342749209) (lf 52232641372183) (lf 116557896908816) (lf 35736342749209)) (node (lf 4228243495) (lf 57731273498697) (lf 13422362659) (lf 4228243495))) (node (node (lf 112710479126669) (lf 12819226783) (lf 3293443) (lf 1597526)) (node (lf 47832446984199) (lf 5436465223) (lf 3244363) (lf 47832446984199)) (node (lf 123705863954585) (lf 53332555817045) (lf 10201251864) (lf 123705863954585)) (node (lf 106114751783057) (lf 1941613) (lf 16912769148) (lf 106114751783057)))) (node (node (node (lf 872488965) (lf 12953395353) (lf 1974385) (lf 13087703092)) (node (lf 7674638256168252850316) (lf 117111747289221) (lf 3522841) (lf 14227783764)) (node (lf 1286173) (lf 62127843385361) (lf 3457383) (lf 1286173)) (node (lf 125905424130181) (lf 14967070879) (lf 10469687324) (lf 125905424130181))) (node (node (lf 4765048839) (lf 33538661785629) (lf 1024085) (lf 14227767350)) (node (lf 29138736029701) (lf 12101532530700077023300) (lf 3391789) (lf 16912449622)) (node (lf 86441664369572614550798358) (lf 132506252353681) (lf 3219847) (lf 86441664369572614550798358)) (node (lf 1053944579064430754) (lf 127558718357668) (lf 10604036126) (lf 1053944579064430754))) (node (node (lf 84122371432581) (lf 139100905971869) (lf 17248952545) (lf 125357211287616)) (node (lf 117110136348821) (lf 1053962173398220994) (lf 3506497) (lf 16107044971)) (node (lf 35736342732825) (lf 1540282755446259734) (lf 85772107743256) (lf 35736342732825)) (node (lf 12819243183) (lf 66528037642341) (lf 704547) (lf 12819243183))) (node (node (lf 9961593105863934074886) (lf 1441187619047604256) (lf 3547567) (lf 835651)) (node (lf 10330320810210796666888) (lf 14027448519) (lf 3391829) (lf 10330320810210796666888)) (node (lf 88521223381137) (lf 53332555767837) (lf 10201423896) (lf 88521223381137)) (node (lf 106114751766673) (lf 139104396091621) (lf 1376323) (lf 106114751766673))))) (node (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 139104127590605) (lf 15033761888)) (node (lf 113810124972175) (lf 565315) (lf 3326217) (lf 1597560)) (node (lf 7969714099905612644488) (lf 14966972559) (lf 3277149) (lf 7969714099905612644488)) (node (lf 7084274890716363292816) (lf 105181121517887267174711324) (lf 86871887822876) (lf 7084274890716363292816))) (node (node (lf 4630814725) (lf 12685107355) (lf 13577312604388730732592) (lf 125356405981236)) (node (lf 1234000593027235859) (lf 56630687899719) (lf 3522847) (lf 15772319828)) (node (lf 85837127663781805736280076) (lf 132506252353743) (lf 3457393) (lf 85837127663781805736280076)) (node (lf 10846928735012479320070) (lf 1585320401457348640) (lf 131951865233436) (lf 10846928735012479320070))) (node (node (lf 13745036271623) (lf 139101174472891) (lf 25233924200) (lf 876598)) (node (lf 117108257235091) (lf 7969930299079227113608) (lf 3359031) (lf 15033368672)) (node (lf 8191210140627843104918) (lf 1744981) (lf 85771570872336) (lf 8191210140627843104918)) (node (lf 12685025453) (lf 1612349146718330918) (lf 1376419) (lf 12685025453))) (node (node (lf 110511187435657) (lf 35738356211759) (lf 141304224555201) (lf 12885884992)) (node (lf 47830433718291) (lf 14027432133) (lf 3375433) (lf 16913358972)) (node (lf 53328528744465) (lf 123709622395033) (lf 98966247473176) (lf 53328528744465)) (node (lf 1450033) (lf 128108474212521) (lf 835619) (lf 1450033)))) (node (node (node (lf 1204359) (lf 34638307581975) (lf 1957999) (lf 1925288)) (node (lf 927837191354310790) (lf 1613893) (lf 3391763) (lf 13422477384)) (node (lf 102815008792731) (lf 53331750412361) (lf 3408225) (lf 102815008792731)) (node (lf 1351717) (lf 53332690001951) (lf 98966515908636) (lf 1351717))) (node (node (lf 13221568645) (lf 35738222026781) (lf 9445818464106941382832) (lf 131953475846196)) (node (lf 15944596496403) (lf 113812943986823) (lf 3211559) (lf 15033172054)) (node (lf 6936696433977169445004) (lf 132505178579145) (lf 3375481) (lf 6936696433977169445004)) (node (lf 10994736881380318609442) (lf 1153045214564909264) (lf 10603642910) (lf 10994736881380318609442))) (node (node (lf 40133852274697) (lf 106115557138605) (lf 140754468831420) (lf 16912449590)) (node (lf 86321931657349) (lf 12175328519692063703106) (lf 3277117) (lf 131956697071716)) (node (lf 1318945) (lf 118761551593620) (lf 105562780467216) (lf 1318945)) (node (lf 8707709976289488437388) (lf 1908841) (lf 1335350) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 12953575599) (lf 3227907) (lf 14227767363)) (node (lf 47832447000599) (lf 13758931085) (lf 3539273) (lf 47832447000599)) (node (lf 88521357631633) (lf 6376104027) (lf 13087473688) (lf 88521357631633)) (node (lf 11216124826914795126800) (lf 909419) (lf 983075) (lf 11216124826914795126800)))) (node (node (node (lf 1597587) (lf 12953493673) (lf 132507191861423) (lf 12080037940)) (node (lf 6493974569610265067656) (lf 125908377215173) (lf 3424537) (lf 131954818023496)) (node (lf 120409073901723) (lf 53331750395921) (lf 3514795) (lf 120409073901723)) (node (lf 99517413531813) (lf 15101321423) (lf 13087506460) (lf 99517413531813))) (node (node (lf 7231862348606289805445) (lf 35738221912093) (lf 991317) (lf 548918)) (node (lf 15944596496389) (lf 44535120453701) (lf 3244331) (lf 1925206)) (node (lf 846764701413179532) (lf 132505178579089) (lf 3506553) (lf 846764701413179532)) (node (lf 1925295) (lf 1153045214162190496) (lf 116558836432926) (lf 1925295))) (node (node (lf 92918464454791) (lf 139101174472861) (lf 17249050865) (lf 116561118134336)) (node (lf 117110136316053) (lf 1695939) (lf 3408193) (lf 16107044966)) (node (lf 53328528793625) (lf 188022797295686) (lf 9664380944) (lf 53328528793625)) (node (lf 7449468967) (lf 66528037642343) (lf 13423108168) (lf 7449468967))) (node (node (lf 112711552868493) (lf 864796144299262110) (lf 3326211) (lf 15033172035)) (node (lf 87421443301523) (lf 6376005711) (lf 3260747) (lf 87421443301523)) (node (lf 106113677910161) (lf 68725987057755) (lf 123155503644696) (lf 106113677910161)) (node (lf 132503030849681) (lf 68727060930605) (lf 12080971828) (lf 132503030849681)))) (node (node (node (lf 1409359877) (lf 12886376600) (lf 62129856716849) (lf 109963242962996)) (node (lf 7674638256168252850312) (lf 125908377182341) (lf 3293467) (lf 123159530176596)) (node (lf 51129505521685) (lf 62128917192721) (lf 3506535) (lf 51129505521685)) (node (lf 125906229502117) (lf 14966972575) (lf 125354795368476) (lf 125906229502117))) (node (node (lf 13355786375) (lf 68723570745373) (lf 1024053) (lf 704566)) (node (lf 46732801155093) (lf 12101424440460528091144) (lf 3211569) (lf 125359358771296)) (node (lf 105014166282383) (lf 8855446076609906966728) (lf 3391869) (lf 105014166282383)) (node (lf 1417261) (lf 1062977070777794724) (lf 10604077086) (lf 1417261))) (node (node (lf 92918464454789) (lf 139100905906333) (lf 17248952513) (lf 12885737536)) (node (lf 117110136283269) (lf 1679437) (lf 3522881) (lf 16108052592)) (node (lf 53328528777241) (lf 1540282755446259734) (lf 86871619387416) (lf 53328528777241)) (node (lf 16040468655) (lf 66527500738633) (lf 1335382) (lf 16040468655))) (node (node (lf 87420906365063) (lf 1441187618913386528) (lf 3383707) (lf 1597542)) (node (lf 1261025489527685140) (lf 14966989007) (lf 3359063) (lf 1261025489527685140)) (node (lf 123705863938201) (lf 68725987057741) (lf 15771828248) (lf 123705863938201)) (node (lf 106114751733905) (lf 132507057823949) (lf 1597608) (lf 106114751733905))))) (node (node (node (node (lf 1204357) (lf 12685058213) (lf 139104127590573) (lf 15302197348)) (node (lf 96217938911367) (lf 581699) (lf 3178765) (lf 16912449603)) (node (lf 10404369013426501156891) (lf 16040714383) (lf 3211615) (lf 10404369013426501156891)) (node (lf 303139) (lf 1826911) (lf 10469269532) (lf 303139))) (node (node (lf 9463472261) (lf 12819325083) (lf 132507192107217) (lf 12080431156)) (node (lf 10134659219) (lf 47833655336967) (lf 3227941) (lf 131955623329876)) (node (lf 85837127663781805736230924) (lf 123709085573265) (lf 3482023) (lf 85837127663781805736230924)) (node (lf 10847144907794593103878) (lf 1585320401457250336) (lf 10469965852) (lf 10847144907794593103878))) (node (node (lf 40133315338247) (lf 103916399665309) (lf 2072701) (lf 1925174)) (node (lf 99516339626131) (lf 8560226109437932765320) (lf 3473719) (lf 15301656676)) (node (lf 8191210140627843104910) (lf 1531274456545656852) (lf 11275468816) (lf 8191210140627843104910)) (node (lf 12684992653) (lf 1612345848116068390) (lf 12080021539) (lf 12684992653))) (node (node (lf 110512261177481) (lf 35738356211743) (lf 3162371) (lf 138551351017536)) (node (lf 30238650343447) (lf 15906513101) (lf 3424585) (lf 16107110512)) (node (lf 53330676293657) (lf 123159866671256) (lf 10200989720) (lf 53330676293657)) (node (lf 62126769446959) (lf 132506789159081) (lf 1335398) (lf 62126769446959)))) (node (node (node (lf 1335431) (lf 170428463505446) (lf 62129856897071) (lf 16107503728)) (node (lf 1187857) (lf 97926681115943859833552900) (lf 3277077) (lf 123158724870216)) (node (lf 120407194837147) (lf 62128917192783) (lf 3440993) (lf 120407194837147)) (node (lf 29140078338053) (lf 12913153249393756454942) (lf 10469425180) (lf 29140078338053))) (node (node (lf 13221601413) (lf 68723839311931) (lf 9445818463007429755056) (lf 12080578612)) (node (lf 29138736029715) (lf 109964519030918) (lf 3309863) (lf 15301640278)) (node (lf 720662262378037388) (lf 114912724066449) (lf 3424633) (lf 720662262378037388)) (node (lf 1433773) (lf 1153045214564909216) (lf 105563719991326) (lf 1433773))) (node (node (lf 9739988966106397196292) (lf 139101174472885) (lf 17181941948) (lf 12885450816)) (node (lf 99516339658901) (lf 1695949) (lf 3277119) (lf 15301804132)) (node (lf 35736342749213) (lf 14295793812) (lf 9664225296) (lf 35736342749213)) (node (lf 1433647) (lf 62129454243941) (lf 12886237248) (lf 1433647))) (node (node (lf 95117487743109) (lf 12953575583) (lf 3252619) (lf 14228676692)) (node (lf 47832446984211) (lf 15906480269) (lf 3162443) (lf 47832446984211)) (node (lf 106113677910173) (lf 6241869851) (lf 109961363914776) (lf 106113677910173)) (node (lf 97318524493969) (lf 1941739) (lf 1335416) (lf 97318524493969)))) (node (node (node (lf 873787397950718084) (lf 12953493657) (lf 16040714415) (lf 105565196386356)) (node (lf 7674566190327676371080) (lf 125907571875973) (lf 3473689) (lf 13422755912)) (node (lf 837756402579759250) (lf 62128917192777) (lf 3539297) (lf 837756402579759250)) (node (lf 95119098552453) (lf 123710025097375) (lf 109961632350236) (lf 95119098552453))) (node (node (lf 2617319431) (lf 68723839311917) (lf 991285) (lf 1597494)) (node (lf 29139004497941) (lf 44535120453641) (lf 3260715) (lf 16107044950)) (node (lf 1302559) (lf 132506252353737) (lf 3539321) (lf 1302559)) (node (lf 1532067) (lf 1876069) (lf 10603905054) (lf 1532067))) (node (node (lf 110510650499207) (lf 103915996946589) (lf 17249050849) (lf 12885606464)) (node (lf 99516339626117) (lf 1794255) (lf 3440961) (lf 983142)) (node (lf 53330676293663) (lf 188022797295638) (lf 9664552976) (lf 53330676293663)) (node (lf 4228243471) (lf 62129454243913) (lf 14227767331) (lf 4228243471))) (node (node (lf 918828891648401540) (lf 1581121) (lf 3350935) (lf 15301640259)) (node (lf 87421443301511) (lf 6375989319) (lf 3293515) (lf 87421443301511)) (node (lf 123705863954577) (lf 53332555816989) (lf 125354526933016) (lf 123705863954577)) (node (lf 97318390276241) (lf 110016382146554406048989228) (lf 1376310) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 4228358203) (lf 13577312605488510992464) (lf 116560312827956)) (node (lf 7674638256168252833928) (lf 8412634141899923931268) (lf 3391773) (lf 125358553464916)) (node (lf 51129237020685) (lf 123709085573321) (lf 3309933) (lf 51129237020685)) (node (lf 1368103) (lf 1843297) (lf 10469818396) (lf 1368103))) (node (node (lf 10134610055) (lf 95509714816837451367415836) (lf 827477) (lf 15033172022)) (node (lf 29139004465157) (lf 12101532530700077023240) (lf 3375413) (lf 15033221216)) (node (lf 87421577519247) (lf 8855378520966094717072) (lf 3416479) (lf 87421577519247)) (node (lf 3288703013) (lf 57731273252903) (lf 131951999451166) (lf 3288703013))) (node (node (lf 110510650499205) (lf 7084401006900703232156) (lf 17248821441) (lf 12885778496)) (node (lf 6641530511650192507012) (lf 6241787981) (lf 3547567) (lf 983147)) (node (lf 53328528777233) (lf 123709622493385) (lf 10200834072) (lf 53328528777233)) (node (lf 16040452263) (lf 66528037642313) (lf 15033172003) (lf 16040452263))) (node (node (lf 96216999387271) (lf 12953575613) (lf 3178761) (lf 1925187)) (node (lf 1261025489527685128) (lf 16040730831) (lf 3473751) (lf 1261025489527685128)) (node (lf 106113677893777) (lf 53332555702301) (lf 131951596797976) (lf 106113677893777)) (node (lf 132504104607913) (lf 132507057823917) (lf 13423149128) (lf 132504104607913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb60a7826704f1 0x1142377c2a506a9 0x14c428746f18456 0x9b40dd46f3892a) (w 0x117c1da426b84d6 0x11f427e835a8deb 0xe3437bc0ff0922 0x1bee1c6835a8df3)) (q (w 0x131237ec54109f9 0x84424886ff8a82 0x14f2381c0fd0e03 0x3b407e453d8a7e) (w 0x1e404080988e0b 0x9d4229408185b6 0xfec019829e84eb 0xce22583490696))) (q (q (w 0x4a609480a9022d 0xd5c383c6fd0921 0x1c2e07882108e13 0x17e237dc0e90df5) (w 0x1a5a386c219042e 0x1c3e2c086c506ca 0x113a24fc53f093d 0x3541a5471188b2)) (q (w 0x1c561fd844a8e27 0x199e33386630cb6 0x184238bc7150c0d 0x1c4238cc6650436) (w 0x1504285471b849e 0x1c7e10c86108e3b 0x1c8634783630d39 0x1c841b283610d15)))) (q (q (q (w 0x1c8e28583a68e43 0xe9a392c3d50845 0x11e626d84790a26 0x1c9e28d852709fd) (w 0x195227dc53f09f5 0x17da394c65306c6 0x13f2395c6330436 0x13f41aa471d8e3a)) (q (w 0x1c741aa472d88fa 0x144e28a85128e5f 0x8542b4473189b6 0xd22399c70d0ac6) (w 0x1c7c31742918522 0x66436581ba8e6b 0x113a0c5c18b032a 0x1bfc269419588ae))) (q (q (w 0x163406a85988e6f 0x1cee0b581428e73 0x114239ec3370769 0x3542fa473f87e6) (w 0x35435447418c02 0x86c2fa47438c5e 0x1a9a386c70d0c2e 0x13da3a2c62d01aa)) (q (w 0x6b416684b90a12 0x1d26127844e8e8f 0x187a3a5c25b089d 0x33e39c80cf01a2) (w 0x1ce630a82190bed 0x5a260c53f0981 0x82a342c5ef0d0a 0x14c4297474d8332))))) (q (q (q (q (w 0x14623a7c4d70a5f 0x12e40d645198a82 0x11f427e83568973 0x1cdc13c44fd8a16) (w 0x1cde03281048a83 0x139a3a8c2950775 0xafc28784e78a62 0x92412c81ba8a1f)) (q (w 0x43e08783708ea7 0x92e125825d0375 0x140223ac47708e9 0x140626484778a2a) (w 0xea2397c72f0749 0x3a437c4755862e 0x13ae28a84ea8df3 0xe9a24dc47b0935))) (q (q (w 0xc2c1d44757863a 0x11bc23680028eb3 0x11be23d84ca88db 0x130a265c10d0265) (w 0xc5c15d44c388f6 0x12d625a81ac8eb7 0x6ea279c4f30599 0x91c0dd42418482)) (q (w 0x149c292424784ae 0xea4212851104af 0x14961cd810e8a23 0x1374212847b0a51) (w 0x13a629384e888f7 0x1b409a475d892e 0x13ee27d84928ebf 0x119e23484670005)))) (q (q (q (w 0x11a6382870706b1 0x55437c476181da 0x125629884948df3 0xfbc225453189ae) (w 0x1d9607485ac8ec7 0xd2a3b3c04b0201 0x14c407f47698156 0x1314109453184fa)) (q (w 0x42c098447d88fa 0xd6c38e83a6898b 0x1d763ae80fe8ed7 0xcf23b6c29d06a1) (w 0x5ec04a809d00e6 0x1dc618b876a8edf 0x9023b9c05b012d 0xfcc2104241849a))) (q (q (w 0x2e40ad8760849b 0x1dde18d82be8eeb 0x4d23bcc0830139 0x1b94120477b80e2) (w 0x9440dd4241849e 0x10341e442438486 0xcae19583b484a3 0x14b228dc5270a35)) (q (w 0x1dfe1ab877d8dfa 0x4c2114c10d0451 0x10d43554781821a 0xfec22646ab8862) (w 0xf8419b842c8f07 0x1e1e17780788f0b 0x137223ac4750005 0x21418444dd89be)))))) (q (q (q (q (q (w 0xc6e18d85428f13 0x1e2e12982450375 0xac2252c4df0949 0xfc420c42b18516) (w 0xa7e144829e87e3 0x1022145c28b055d 0xfbc20542af87de 0xfe61f583f88813)) (q (w 0x6921fbc3eb07ed 0x6240d341a58312 0xa3e142828e834f 0x64a0c8c1870321) (w 0xb640194187830e 0x20600880808067 0xa0c9c4730005 0x11c4001440b88d6))) (q (q (w 0x29624680a48007 0x6b220cc4b30359 0x12ec0e141ad896e 0x11ae27782cc8387) (w 0xb32238c4f10599 0x13dc166447389ea 0xb3627c82cc891b 0x70a052c53f0149)) (q (w 0x149c24541c38a7e 0x126628a84988917 0x1282251c5150945 0x14e425544a189be) (w 0x11ae29c846a8957 0x1062205c53b0815 0x14ec23844198a76 0x120e295848288e3)))) (q (q (q (w 0x1382253c52b094d 0x148400144b38a56 0x6b629081ac8007 0x1272239c52108e5) (w 0x1424271449d8a12 0x64e2848192896f 0x12c2246c5090919 0x134424244b189a2)) (q (w 0xb5616a8016890b 0x5a144c289002d 0xb6400b42d185a2 0x12ee2fe801685b3) (w 0x5a268c679002d 0x19bc00b44df8cd6 0x138e328801689c3 0x5a277c689002d))) (q (q (w 0x18dc00b44f18ce6 0x13de33e801689eb 0x5a27cc56d002d 0x165400b45098c36) (w 0x5600a82da802f 0xb6a28ac5d105b5 0x4416d400b8016 0xb6e2f485148023)) (q (w 0x134225dc5c50975 0x175426f44d18bc6 0x13862ec84e089bf 0x13ba271c5cf09c5) (w 0x177427844ef8be6 0x13d62e684f489e3 0x13e227bc5e709ed 0x172428444f98ac2))))) (q (q (q (q (w 0x5e2c480168a13 0x202019c2d30065 0x543424081800a 0x1456370800b0022) (w 0x42290c2670e15 0x113a293c391072a 0x14e6157852b8392 0xb2229dc74f04f1)) (q (w 0x1a7a29fc33707ce 0x165621a856d8866 0x173e30e82a50c4d 0x174634f83dd0d15) (w 0x17a61e883db0da9 0x1b4229cc5390895 0xeb22fec4310866 0x189230dc395064a))) (q (q (w 0x14e231bc433086e 0x1946225834905d6 0xd1a335c1670ea9 0x7cc0dd434789f6) (w 0xc4c16641fb83f6 0x31c27044fb861e 0x19ce39f84248cdf 0x19e61f583ed0841)) (q (w 0xfe6246851f07f1 0x1332071c0e30421 0x52211fc23f035a 0xc24744cd80fa) (w 0xbb617680788007 0x123e2a6816d0b21 0x64a33ec0db0695 0x542714689815a)))) (q (q (q (w 0x107a271c00b0022 0x133a368c3eb07da 0x6b610f8269035a 0xe12001c0030181) (w 0x11b428280b1015a 0x198a058c4f308e6 0x1342060c45508b2 0x9a600580150022)) (q (w 0x902267c4eb0a69 0x1112120c24f0be6 0x138a268c27d0e9e 0x100c22644e38cc2) (w 0x26a12cc2590807 0x113a385c0850652 0x147c1fb473f88aa 0x115412c43f7891a))) (q (q (w 0x2c00884f08a3f 0xea2278c6b5002a 0x135c13c450f8a1e 0x1bfc108474f892a) (w 0x1e3e13784528f1b 0x100e0dd87530805 0x5a3c8c25b0b45 0x134a3c9c0db01ba)) (q (w 0x145c1d447958f1a 0x1e4e06587928f2f 0x2523ccc4010895 0x12407f479b80fa) (w 0x1e7e13382108f3b 0x68410747a181ce 0x68c109420f84ca 0xa1415d86688f47))))))) (q (q (q (q (q (q (w 0x144c29a47a5850e 0x1ea607883568f4f 0x26c04e802700f1 0xe5c18f83b2804f) (w 0xc1401f808c863f 0x23618182b0807f 0x184a158c4330c0d 0x95c20f43038862)) (q (w 0x13f41d2430589fe 0x13f637786088767 0x1bba303c7a7074d 0xc7421247ab8dfa) (w 0x7ac18e85108f5b 0x1ebe1ea860e8a23 0xee23d8c4370be9 0x183a0cec3ff033a))) (q (q (w 0xe341d343ff87be 0x3841ab47b382ae 0x1ede12a87108f6b 0xd22393c727078d) (w 0x1eee1af87b9852a 0xd623dec6fd06b1 0xcdc21747bf854a 0xdd41c483b28f83)) (q (w 0x1f0e076835886eb 0xcec15e804d0a9d 0x1f1614282870616 0xea21a3c34701f9) (w 0x2dc07e47c782ba 0x1f2e0b380fc8f93 0x1a0a3e6c41308a5 0x10d433647cf886e)))) (q (q (q (w 0x1c4a3e9c3610fa3 0x10c4343471386c2 0x1f5e21b86188fab 0xa1414383df0eb5) (w 0x19c43e1856a850b 0x13ac142866906c6 0xa1c29685350dfa 0x19dc14a86688eb7)) (q (w 0x1d6c222843307be 0x112a3adc34b069e 0x10cc33b47d988aa 0x1f0c3be84448fb7) (w 0x118419d83b08efb 0x1f7e19b86688fbb 0x114a0fac1f50129 0x1f8e20887e1872a))) (q (q (w 0xd32267c4cf0889 0xe64229434d852a 0x10441ce84528fcb 0x14b437e87c28fcf) (w 0x101c129844c8fd3 0x1f163e287de84a7 0x1f7e05587010f95 0x1cda383c70701f9)) (q (w 0x1c1c1ae473782e2 0xa1c0ae846886bb 0x1e5413c446981da 0x1e560ab83a48e0f) (w 0xaba3f5c4d30dd9 0x128c26442eb85d6 0x39c3d082670276 0x153c02680fe81cf))))) (q (q (q (q (w 0x133a251c14d02ee 0x1d5a142c28507be 0xfec3ec44cf82ca 0x1d5e068834a8a9f) (w 0x39a3ecc7d50d05 0x115c1d740e782a6 0x11940c083ae8fdb 0x1e941ef86808fdf)) (q (w 0x1e96334830b0f8a 0x9e23e2c35f0fa1 0xec23f8c26702a6 0x115c25187f38732) (w 0x10c43d086870b62 0x140c24d846f01da 0x13a43d282870f86 0xa1c33887c309fe))) (q (q (w 0x128e3e286350cd2 0x1d220ffc1ff085d 0x1a1c30c84e988ca 0x128c3278431086e) (w 0x128c3e9856a8947 0xee41fd87d48947 0xd322d8c5fb0332 0xf8c2fd464f81aa)) (q (w 0x10222d8c7db0b62 0x1ee433644098396 0x1a1e3ed84a3086a 0x128c21a834b0cd9) (w 0x1bf43e186708947 0x3542b584450a5a 0x1f4433483df050e 0x16c434086870946)))) (q (q (q (w 0xe441b844a38c6a 0xbf417f84528d0f 0x128e25187d68e93 0x135a3d2c2e50691) (w 0x128c34147b989ce 0xcd4039809e8947 0xc86190842c8f8b 0x1a0c3eb85b10d05)) (q (w 0x10d43ad866c8b63 0x19d431a85b10d02 0x19c22d8c6830946 0x2ac06d859308d2) (w 0x10dc33686190b62 0x128c33a8635086a 0x58413c44698d06 0x16c61c683a48b27))) (q (q (w 0x1a0231ac3630c9d 0x18d433482850a9e 0x10cc21a86770cda 0x128c33a84690ad6) (w 0x1f3c30c87d90d06 0x11a603482ca850b 0x1382251c4570895 0x1a94008800b002a)) (q (w 0x8a613882288ad7 0x69230cc25b0b21 0x7561e183c703aa 0x1112327c3230f11) (w 0x5427c466987be 0x13e62be800b0022 0x1b52113c2270231 0x84233ac3d907be)))))) (q (q (q (q (q (w 0x1a9637f868181da 0x7243adc2230375 0x50a3c4c44f0896 0xc1c1f84143844e) (w 0x11dc3e1422783c6 0xfc63a780fc860f 0x9e23a7c4310bd9 0xe1c1ab47cf829e)) (q (w 0x1f4e10c85c28fa3 0xf123eac3d90bc9 0x176a263c4c70a36 0x62410987d781da) (w 0x1f463e883ac8fb3 0x17ac2f2c3d50bc9 0x176c07687d1066e 0x1f64264847706be))) (q (q (w 0x172c3e9855f08ae 0x174a23bc4350bae 0x14b422284770faa 0x1f4c2af87d90dfe) (w 0x147223bc5ed0b96 0x2ac1a74307860e 0x1d2c2c3815d01fa 0x174c2eb85e1052a)) (q (w 0x11143ea84350866 0x132424c84770bbe 0x3b410986ff0a5a 0x172c2f6855f0bb6) (w 0x1bc223bc7d30312 0x5a421284d107e6 0x17b2264c1eb063a 0x147637f852d088a)))) (q (q (q (w 0x170c10c87d70abd 0x172c0c4851d0426 0x17ac2f285ec8313 0x62623b818908aa) (w 0x6260c4874f0be1 0x16c223bc295069d 0x1044190451d82aa 0x157e1b2873c8643)) (q (w 0x161e17781cb055d 0x16c6028848509f5 0x170e03181ef0ef1 0xed22e5c2fd0769) (w 0xe9a2e9c33706be 0x10dc2f645d78616 0xfa0c4c1890b8e 0xbbc204403f8282))) (q (q (w 0x94e22c82528283 0xf12204c45b0c35 0xd7c1a545c787a2 0x177e22b86508bb7) (w 0xd021fcc3eb07f1 0x15621a0c343059e 0x1a121a1c61100ce 0x1a222f0c61100b2)) (q (w 0x4d22f2c189016a 0x3941ac45878b0e 0x3f22f6c2a50bd7 0xa941e145f18e12) (w 0x1946396852c8c37 0xeb2134c6cb04d1 0xe3a344c33706be 0x142a1c7c4710a0e))))) (q (q (q (q (w 0x3bc10944718f7a 0x1c2614f834e8a0f 0x1b82396c4390d9d 0x1c741ad473d8866) (w 0x1d3e21986bc8e3b 0x1f4618e83190d29 0xfe22e5c5cb075d 0x1f4e20f84230382)) (q (w 0x4c40f081c70eb5 0x1cee0a2873b025e 0x1d6e29c84070895 0x1f561d382df0749) (w 0x102a233c18908cd 0x62423a440b8312 0x11b60c4846c88eb 0x12e20c9c1890325))) (q (q (w 0x62425a44b98312 0x10660c48418896b 0x8fa3a3c1890e8d 0x624058423f8312) (w 0xe0c480028163 0x14120c4c1890359 0x10f437541ad88e6 0x141622086ce88e7)) (q (w 0x119e028846708fd 0x2e43ebc0ed0be1 0x100419684288fb3 0x1cce13b87328853) (w 0x15ba3edc4330aed 0x4d218dc57f0636 0x17c20e4c1cb0392 0x1fde0a987f581d2)))) (q (q (q (w 0x13ce1c5838909e5 0x11323fcc36306a1 0x10dc31547fb87de 0x90422c87fa8c57) (w 0xaea120c1b50dca 0x10cc13447fb854a 0x1ffe07783568ffb 0xee2400c2a106a9)) (q (w 0x6e40da86cb0316 0x3cc1ac418b87de 0x59c13d41b58556 0x15062a086808373) (w 0x1efa3bac2a50ee9 0x62c31548038dfa 0x1b8436583e30317 0x1b2e30686dd0e7a))) (q (q (w 0x19842d1825508a1 0x168e1f7816702ba 0x39607280eb08e9 0x3b4370877f0889) (w 0xf6c0c546dd8afa 0x1b2c0c5c60d079a 0x1b7435a43cd8dc2 0x1d8a1e6c647079a)) (q (w 0xf6e36086e508ae 0xde07680370425 0x120c058866b00a1 0x15f433f83e909e6) (w 0xf341c4838b0d96 0x1e4422843cd803a 0xfbc18983a906fe 0x132401b83cc87d3)))))))) (q (q (q (q (q (q (q (w 0x3b433080fd01fe 0x126c23786470482 0xfa429982570a6e 0x111429a85130b46) (w 0x1b941ed857d0dc2 0x1b8431586b50d96 0x62e36586e10316 0xec41d7833906d1)) (q (w 0x1b84218818a8483 0x1b84315860d0432 0xf36079846c8317 0x108a1edc53b0889) (w 0x1b621f4c2f905ea 0x18621f7c59f0e96 0x96c0ca4483849e 0x15d42ad85830a77))) (q (q (w 0x1d2c2ce457d8aca 0x15922d1c4550e2a 0x14ec2c7460d8e66 0x1f402046198c7e) (w 0x18c42a7862c8083 0x1c54324462b8c4a 0x116422b86588c8f 0x198607783588cb3)) (q (w 0x9e233fc0ef0421 0x9aa08ec121023a 0x62c0dd426b8316 0x2060c580808377) (w 0x91a125c18b0495 0x62c12142478316 0x1ad60c5878a8487 0x2a360c18b0ea5)))) (q (q (q (w 0x62c0fd400b8316 0x460c5801083f7 0x149a00ac18b0029 0x62c20145278316) (w 0x1b2e0c587888807 0x14220c5c18b0e75 0x99425c45098016 0xbbc0e482ae8dbb)) (q (w 0xbbe09a873f08a2 0x13d6005801509e9 0x13da177c25b05dd 0x13de00580150022) (w 0x123c0ba816f0a89 0x54008850882df 0x2c00a84ba82eb 0x12ee13987cc891f))) (q (q (w 0x9cc0dd45098d82 0x2240a181488dc3 0x1a429f408981ee 0xfec1de414386ca) (w 0x1154307453f87c6 0x1154284873e8dcb 0x92c0f780948a13 0x1b40978135027e)) (q (w 0x1cce0418094825f 0x6ea022c04501fd 0x6ea39dc1f103f2 0x4d40988071021a) (w 0x18342b441318496 0x10bc0ee86c08e7b 0x10041968429089a 0x540088016865b))))) (q (q (q (q (w 0x14241cd839d0016 0x5e2c484550f32 0x27c09a81ef0495 0x62a200c32f00e6) (w 0xf9c216418b8216 0x442474429866e 0x123e00884f4889b 0x13d612587810375)) (q (w 0x141c33f81d3034d 0x4c07a818a834f 0x118419283b08317 0xb7e16f82ba8b13) (w 0x2e62d380b90b01 0x5061de81410069 0x19fe07a80f70d09 0x1d4e19383330a29))) (q (q (w 0x148a114c2290375 0xc143e147638f7a 0xe3c17b82f505f2 0xbe639387c285eb) (w 0xec2182c3970a29 0xe6429c844b05ce 0xe6c28a438f88ae 0x96c05c83f08e4f)) (q (w 0x1c521f8c5810456 0xf8c1dc477f88c2 0xa943b0478187f6 0x1e2e15286d68f13) (w 0xa8428b87590585 0x1092161c49b051a 0xaa43b5442583d2 0xf12154c38b061e)))) (q (q (q (w 0x185a1e2c40f0342 0x1b3a3acc58d04aa 0x1e4621a843f887e 0x1b5a3e6c53b0171) (w 0x115c3a585a70eea 0x10d436286eb0b02 0x20160f3827a8eeb 0x14ec2d3815b0e05)) (q (w 0x1bac2c080ed0f9a 0xbd23e6c4350d8a 0x1f641a3836d0706 0x56c373828d07e6) (w 0x2e43c083bb0772 0x99c22b874b0b4e 0x1dd434b83e50f9a 0x6642c080ed0d8a))) (q (q (w 0x1d8217ac4350dd6 0x1f7c3a643838f16 0xbd40b386eb07e2 0xee621a858101da) (w 0x96c10580ab0705 0xe0e0cc837b0b4e 0x2ac05c825b0415 0x1e5a3bac43507e3)) (q (w 0x1d841a3849b056a 0x6641c187750f96 0x10d42c080ed02ce 0x95c2128746856b) (w 0x1f5c24b82f70742 0x82c05587cb0ec2 0x96c373845107e6 0xde41b985a70b46)))))) (q (q (q (q (q (w 0xedc076843506f6 0xb0c1a3437382ce 0xdcc1f887cb0ec2 0x99415a869707ca) (w 0x59c1b383b904c6 0x10ec37582f5073e 0x160407687910332 0xd1410a86650c96)) (q (w 0x18bc21a8735050a 0x200c24842b5886a 0x104c0f887848587 0xe441ca851485eb) (w 0xbd43608782868f 0xdce1ce872685eb 0xad21bcc2710e75 0xe343ca42b58886))) (q (q (w 0xe0e0b4851086f7 0xee61d4873104f9 0xfc618581e50845 0xea20c4c1d30311) (w 0x1452211c165063a 0x54c07e44258722 0x5a40f5827a892f 0x168e20285148a23)) (q (w 0x1c9e0fb81ef0375 0xc740b484790a21 0xbfe17f85148a23 0xcaa398c70f075d) (w 0xcae36286970e1e 0xc7e18f83930a29 0x1b7239ac1eb0f59 0x5cc39846dd84c6)))) (q (q (q (w 0xc7a398c6c50b02 0x1a5c38787310656 0xc7e362858102e6 0x125a398c01f0409) (w 0xe74247449781d2 0x92c227473b8736 0x94e129826a8eeb 0x18ba043c0870375)) (q (w 0x85430847858886 0x1e56221878b8c5e 0x137a263c4c70425 0x137e00a800b0022) (w 0x1b1a3cac4350f29 0x19923cbc6cd07aa 0x6ea3cac795086a 0x9c437047ad84e2))) (q (q (w 0xe6c1ce84de8dc3 0x13de1cd84f689bf 0x97a3e6c2e70a71 0x1f3422547d78446) (w 0x1f6635284908f9b 0xa4c197807305e1 0x10941d74293880a 0x5a423c827c85e3)) (q (w 0x336066875e884b 0x8a2176c02f05d9 0x11543cc4229848e 0x36006808888f3) (w 0x1002000c001034d 0x24097408980ce 0x69e1e9861a825f 0x62a006c2d70019))))) (q (q (q (q (w 0x5b409740c38186 0x62e1cd84f8825f 0x1e02138c2710805 0x105c28a44018332) (w 0xc161c983048807 0x1044190837908a5 0xde625d87748643 0xcb436083730975)) (q (w 0x11542f783e10f06 0x13e61cc8508865b 0xcb634b832d087d 0x192c076871f0b01) (w 0x1e1419686e68c37 0xcb43cf85c0865b 0x192c1ab850308de 0x186e3ca87850c36))) (q (q (w 0xe3436282f5087d 0x1a5c30d832d0b82 0x1e1437384550bde 0x100436742f58c22) (w 0x1602196c6d707a6 0xcb417a44018432 0x1b9c30886df056a 0x56c07e42f58f0a)) (q (w 0x192c0768400865b 0x11f424844018f0a 0x59c3e58761077e 0x192c10c85810dae) (w 0x1e1436f8795056a 0x1b5a21fc6110802 0x124437f8213077e 0xc7c0ad832d0ec2)))) (q (q (q (w 0x1b7c3ca82b50c96 0x1d2c2d386110802 0x1e1421f86c508ae 0x16043808496863f) (w 0xc7c2e082670432 0x1e54308864b0802 0xf5c36b431f8f0a 0xc7c30882b5077f)) (q (w 0xbc217ac6df05ea 0x1b1422b832b0b96 0xc7e19383b085e3 0x1cfa195c03701fd) (w 0x1c7c05c840184b6 0x1b5a21fc78505ea 0x184415a86cf079e 0x2e412d874d0dbe))) (q (q (w 0x184417a80ab0e3e 0x2e63c2843f0dce 0x17fa15ac3bf0dcd 0xe4c1d742f587fe) (w 0x2e621a80b8877f 0xffe2bb83d10af1 0x1a4a21fc6c1089d 0x1b1a2bbc3dd07a2)) (q (w 0x15de2bb869107b2 0x1a522f4c5e90f2d 0x1a4a30dc57f00d2 0x3f2349c69507aa) (w 0x3a41d386f38de6 0x14ac2254701871a 0x1b406c81348a57 0x1d7e04281488e3f))))))) (q (q (q (q (q (q (w 0x187a0edc1db0375 0x10dc30b4761886e 0x4be02e812e8f0b 0x8b611682350971) (w 0x10214fc2e5053d 0x324262404180aa 0xc9e193856a898b 0x8c410281bf04f9)) (q (w 0xabe16e82ae837f 0x150613381530a81 0xd322b5c2730d95 0x5dc3ee479586be) (w 0x4400a82888f2f 0x1e7e14e829905b6 0xd523eec16707b5 0xa9c37b4287850e))) (q (q (w 0xc5c30343558092 0x3ac1aa46078cd2 0x9360ec824c86ab 0x19aa37bc0ed0ec9) (w 0x97a3b2c6690f4e 0xb404b47a7844a 0x5b4098402d805e 0x1f7e0f58546805f)) (q (w 0x25204bc07d012d 0xa241a4407f80fe 0x44005801505b6 0xed42e580330662) (w 0xa2623083610abe 0x626109823b0311 0x1fda0c8c0230321 0x2dc2f84213816e)))) (q (q (q (w 0x199a11dc0ed02ba 0x196a16dc4470866 0x1bfc29043318866 0x156402686968abf) (w 0xf601e80808ccf 0xd3a040c0a301cd 0x1e7c00a800b01be 0x1d7415f40a3880a)) (q (w 0x1d761ce84ba81cf 0x1f9a38bc3b70e2d 0x10dc31147f784de 0x9b613687e0900f) (w 0x1c223f0c4370b91 0x1a1c08b80070196 0x1d2c3cc84f90ffa 0x10a2003c43f0366))) (q (q (w 0x10fc0f880070826 0xc2401e828a800f 0x114c2c4818503c2 0xb5c167839509f2) (w 0x96421f8415064a 0xc2201ec43f03e2 0x162409e81178516 0x10441ca845304ea)) (q (w 0xf400781b1036e 0xc9431b874b0432 0xf41af8408807b 0xd840c086f4807b) (w 0x6c638d8636827b 0xe440dbc79f0691 0x1e9a0f0c3610fde 0x65434387130eae))))) (q (q (q (q (w 0x14c03f425986c2 0x105c136407f85b2 0x1d2438987d684db 0xd842e583ad02fa) (w 0x7843e64275872a 0x10dc306413d827a 0x103418383c283c3 0x9ac31385cf08a6)) (q (w 0x1c6c29584370b92 0xa2e21b861484d7 0x1a4a135c71b04d6 0x78413582cf8cea) (w 0x6c405183910f76 0x128c3db871b027a 0x9b43f086b48147 0x1b3209ec1950e36))) (q (q (w 0x29c06f41b18866 0x99c3ec8496814f 0x9ae2b5845283c3 0x1eb2183c5d90732) (w 0x9a2184c7e70eba 0x12ec13842698736 0xe7427b432588a6 0x1e642f386270a12)) (q (w 0xc9639d8324872b 0xc9420681a70c71 0x10261bf83a8864b 0x1c6c16d44118622) (w 0xd8c1a544138836 0x1f9c3ae8270882b 0x10a6068841484e3 0x178c13882690a11)))) (q (q (q (w 0x16e42af87ea84d3 0x1cfc115864104d2 0x93e12787b084d3 0x9e04d81c7004d) (w 0x1c1204dc7170561 0x2004162449782ba 0x17da032c36300ca 0x7a4189874704c6)) (q (w 0x7442fd860b0c1e 0x162c3a587b0858b 0x76421044f782c2 0x93e12785f883b3) (w 0x9a210c4830eb1 0x1c442fc4027867a 0xa54032424f849e 0xd8c1a440658ca6))) (q (q (w 0x26c3074349852a 0x181c31a85fe8907 0x5c420280268ad7 0x13443ef844b0c6a) (w 0x1ebc11381dd082e 0x16a4139860908a6 0x1b042b58387071a 0x26c21b85f50e96)) (q (w 0x120c115824f0562 0xec2f240278b8a 0x1bf423e849706b6 0x1b7429b852d0936) (w 0x13441ed844503d2 0x1ebc304403b81da 0x11f401d85f688fb 0x8ac3d8874b0b16)))))) (q (q (q (q (q (w 0xee2b1860b0bf6 0x14d43a385130811 0x11140f482c504c6 0x73c23e84d107b6) (w 0x1ec43a586c10b16 0xec1c583890bee 0x17ec2e2860b004e 0x120c115824f0136)) (q (w 0x1814227824f09ee 0x9e40f486dc804f 0x79c339403b84fa 0x123401d822b045a) (w 0x10441c583890137 0x10542ff83170c0e 0xb160b0860b0bf6 0x1142241c6070bfd))) (q (q (w 0x6e4115822d049a 0x48a126c16109a2 0x126c05a81010036 0xc4c339401b8942) (w 0x1344126822b091a 0x6c03544f782c2 0x1022035c221024a 0x3b42fb41258626)) (q (w 0x69a2c4c3570ad7 0x36c17741a7881a 0x6b60d683848beb 0x18721c2c58708a1) (w 0xddc27b460d882a 0x14cc12b853709ba 0x11642fc44f7888a 0x15322fcc39f004e)))) (q (q (q (w 0x774327406580ca 0x10c150802f013a 0x3f407f83590156 0x14b437e85370936) (w 0xb1231ac323010a 0x183c2fb84370e82 0x14dc26e85f90172 0x14cc12b85350a26)) (q (w 0xb16158854f088a 0x193e1c483770749 0x9a0ecc3f903b1 0x8b21fcc39f0dca) (w 0xfe20ecc23503b2 0xa9430442358906 0x1f4a241c2e10576 0xea424181ad07da))) (q (q (w 0xa1405c8447062e 0x8d41c583890bfe 0x13ac15883b707f2 0x14cc12b85350a26) (w 0xac41a482c5088a 0xd6c01c80b0846b 0x6c072832d01fe 0x8b43a387dd0442)) (q (w 0x123412681e703d2 0x111c305856309f6 0x95c29b849b09ba 0xa1c092864f0a66) (w 0xc3c1d2852d0dfa 0x111429a8513074e 0x8b401d85f68037 0x13741d484f703ce))))) (q (q (q (q (w 0x17ec305848d0a6e 0x111429a8513024a 0x1d1c03587dc8073 0x12840f381e9045a) (w 0x11ac243848d0a6e 0x111429a8513024a 0x13440ec81b880d7 0x123401c83a100d6)) (q (w 0x111c2fd860b0ac6 0x1324092853709ba 0x14cc12b85350a26 0xfe400d838b088a) (w 0x17e415883b70c9e 0x8d422285350a26 0x1bf42c485628037 0xe622282350a5a))) (q (q (w 0xa4c226856b0c69 0xe1c08785c5088a 0x120c0d6406b82da 0x1ac2ff8765062e) (w 0x115430784c90a8e 0x182c2b1858b0b52 0x9c05c84470bf6 0x13ac2fc82b1073e)) (q (w 0x111429982570a6a 0xe241c5801b046a 0x13f200dc039071a 0x17fc222852d0dfa) (w 0x5842c580d1082a 0x1fe201cc5f90036 0xe42b1406b852a 0xe62fc801b02ce)))) (q (q (q (w 0x52430480e10f7d 0x151c017808304e6 0x162c06885c50b52 0xe41c3852d0dfa) (w 0x5340ab816102d2 0xe62fc84450036 0xac401c83490bfd 0x17e400d81670ac6)) (q (w 0xe7c22a80268037 0x13ea00dc01b08fa 0x9e1d383a506ee 0xb6a01cc2170c6d) (w 0xe542dd40e58abe 0x14b43d5843701ca 0x6e6222841b0072 0x14220ecc2190b55))) (q (q (w 0x88630e85d509be 0x1a41f388010591 0x1bf43cc822106c6 0x10dc07281d90a5a) (w 0xe4296801b0372 0x144c1d3830b0836 0x39622a84450a6a 0x6e2110c4130c2d)) (q (w 0x86430641b988aa 0x584126c0cf046b 0x10dc00d80b90442 0xe407281b908aa) (w 0x3442e1813081cb 0x6e601c83308263 0x394110c4370e71 0x16cc214858481cb))))))))) (q (q (q (q (q (q (q (q (w 0x163c2148638850f 0xb1610c862c8527 0x39400d8607086e 0x1544098859685b7) (w 0x1d1420a41318baa 0x86430e43318d2a 0x8b4132880487f3 0x105624684138076)) (q (w 0xc3c11a80d50c52 0x193c14280b90662 0x8d63ea83a70036 0xb6c0dc8437049a) (w 0x14dc26e801b0172 0x111429a851301ca 0x6e6219869081cb 0x33a072c0e50441))) (q (q (w 0x8642e740cf886e 0xacc3288437049b 0x1cda16dc4450036 0x1e12198c6530f6a) (w 0x16bc2a6833101aa 0x5840a8815f0e52 0x356222852d0dfa 0x54632984290b21)) (q (w 0xd8c03487b50209 0x354067801b0372 0x111429686fd0172 0xb6c072814d0072) (w 0x33e23181fe8073 0x8643c2821b0035 0x3960b080d58036 0x11a2082c54f0071)))) (q (q (q (w 0x33c3298729052a 0xb2a067c3e307f6 0xa541b181b987ca 0x7fe07c861b0d2a) (w 0x19410b84370c39 0xe9c185852d0dfa 0xe422285350a26 0x1a40dc406585b6)) (q (w 0x1920dcc29506c6 0x2e406781ff063a 0xe9c18581b905b6 0xe422285350a26) (w 0x10dc11a40658036 0x14dc26e80650a9e 0xe422285350a26 0x16ca032c0e505b6))) (q (q (w 0x15440bd81310f52 0x6e42cb854f0fa2 0x33e00d83a70616 0x102072c3490b2d) (w 0x30c16a80f70352 0x25417e82fb00da 0xbc04181ef0ede 0x1754098855100c6)) (q (w 0x5a407280d100d6 0x1ea4143821b02a2 0x194067814d020a 0x14b437e801b073e) (w 0xe422285350a26 0x6e431c404185b6 0x144c00d83a70616 0xb6c01c84450a6a))))) (q (q (q (q (w 0x58414940398082 0xb6c02080390e56 0x10607783cc8073 0xea032c2190c49) (w 0x104404d406b845a 0x10cc032409b862e 0x1e3a032c4370036 0x8414740cf88b2)) (q (w 0xaea072c2bf0576 0x26c0d682e1049a 0xacc14280b9088e 0x13ac16286d10752) (w 0x14d4289853304ae 0x111429b84dd0a9e 0xe2403284370e1a 0x26e00d80390716))) (q (q (w 0x153c04d83170589 0x88400d8065086e 0x39425984f280cb 0x3be15d82e10137) (w 0x13c24086610815 0x6d415d82bf0042 0x189a010c285054a 0x13ac010804f8432)) (q (w 0x111429685350dfa 0x6c21b870d02d2 0xe403283a301f2 0xa841e140658442) (w 0x114c20684270592 0x112c115827904c2 0xf9c1b184550e7e 0x7641ca83f900d2)))) (q (q (q (w 0x864314406988aa 0x416092841481ef 0x4c610c84290b19 0xfe416280f7020a) (w 0xe1c142801b00d2 0xe41c683890716 0x146429b84dd00ca 0x111429a85130a5a)) (q (w 0xfe201cc43701aa 0x10dc01c81610262 0xe6032801b01aa 0xdc408a852b0375) (w 0x12ec2e68321091e 0x19622a879907ce 0x161201cc0390441 0x15742d7815d0f6e))) (q (q (w 0x35615287e880d3 0x1f2207bc0ed0f7d 0xb8c0d6413181da 0x2bc23a4151883e) (w 0xadc1ad41a98176 0x85431441b9874e 0x13cc0dc41d98cbe 0xddc05841ff8822)) (q (w 0xe943ea835b05e6 0xc542044217874e 0x7fc028821709e6 0x2b4236840b0902) (w 0xf0432e41ff803a 0x1c441718663083e 0x111c1d480b10e7e 0x8543db858c842f)))))) (q (q (q (q (q (w 0xe14211816e8437 0x1d2c39f874d0182 0x86c2d785910c2e 0xe241c682170742) (w 0x1ffc28383590716 0x7640ff84210006 0x3fc055801d006e 0xa1405c844701fa)) (q (w 0x7f42a240c181da 0x9bc22c87b70506 0x7663a682ee82df 0x5bc2c8861701b6) (w 0x5540b2842100d2 0x95c060814d02ba 0x11bc24d86fd0a26 0x14dc29685350a66))) (q (q (w 0x6c21b873d088a 0x11541bc40698072 0x1424138818a8183 0x5be2b084550f32) (w 0x62e142864f0209 0x36c12d816d03b1 0x150c0c5855b03b3 0x15fc18e830f0317)) (q (w 0x137400d83a702de 0x15ec29a85130a6e 0x1114296855f0aba 0x10dc01c856500d2) (w 0x7f62b0850882df 0x7f42bf84c90315 0x15940b783870716 0x137400d857b0aba)))) (q (q (q (w 0x144c296855f0a6e 0x111429982570a6a 0x5be21b803900d2 0x119c090809109a1) (w 0xe9c1d281b90006 0x14b437e82850ffe 0x7422285350a26 0x153c21986c88123)) (q (w 0x1bf422381ff0db6 0x3fc29a85130a5a 0x48622285370936 0x16ac2df84010b09) (w 0x17243ba858c8317 0x6e43a580168373 0x6c20dcc4550976 0x18b42d2825b0e9a))) (q (q (w 0xa14090818b0372 0x2441c380ab0abe 0x3fc296846f006e 0x111429b849b0f96) (w 0x1a421b816f01da 0x1b42090c0b90036 0x2b40ff8467062e 0x14d4289852d0dfa)) (q (w 0x6c600e853304ae 0x106427d81e90ce5 0xacc0288481090a 0x161412d867d06d6) (w 0x6e61cf85ab0b7a 0x5b431a808902e9 0x16342e78549021e 0x14b437e83590b92))))) (q (q (q (q (w 0x5d61e0859e8113 0x14d428981510751 0x16c20a8c53304ae 0x16840ba8151062e) (w 0xf040f4872482a3 0x155c000841909f6 0x11fc242816d0956 0x1d3402883850902)) (q (w 0x96c33e836b0566 0x98c0dc808902a2 0x141c071835903a6 0x106c26481b10006) (w 0xe1c1c583890242 0x2ac01b801d0122 0x5bc07687cb01fe 0x6c1cf80b9088e))) (q (q (w 0x14dc24d846f050a 0x95c296855f0dfa 0xe403484450a66 0x96c3a64001886e) (w 0x15942ad85f501b6 0x40a6816702c2 0xe400d8069086e 0xde01c85670003)) (q (w 0xe61f28295058d 0x189a028c0010515 0x6942e34069886e 0x9c20e81e70962) (w 0xe94296851909ee 0x14d428983a7061e 0x8543194089888a 0x115421982688123)))) (q (q (q (w 0x38c00b818a81c7 0x11543cc854f0e96 0x402880910406 0x192401b80e90036) (w 0x111429686fd06ae 0x85400d40178002 0xa841e440e380a2 0x10740f38039034a)) (q (w 0x22427b84b10c82 0xe942968519004e 0x19c1d3830f0616 0x14cc12b84c90a96) (w 0x18e422285350a26 0x7642c740898c0e 0x132437b854b0112 0x3ac00b853304ae))) (q (q (w 0x111429686fd06ae 0x14400080e30c66 0x432280370036 0x1941928640802f) (w 0xe1c22a87990a9e 0x144222852d0a32 0xe342d685cd0036 0xf943a840658002)) (q (w 0xa9407787648113 0x111429a84eb062e 0x38c044863881c7 0x192421986410332) (w 0x24405c864500ca 0x6c0008051002e 0x190a00bc285006e 0x1b1a00bc0170002))))))) (q (q (q (q (q (q (w 0x1edc2c740518866 0x5740b380010c66 0x18aa000c037002e 0xf441ea8447086e) (w 0x196a00bc0690002 0x8543294037842a 0xdc0cc853f052a 0x41ec83d10036)) (q (w 0x1d2c134859c80cb 0xf442a784550f32 0x19600b80650002 0x196032854f00a1) (w 0x15fa048c5e90001 0xb3a071c57907aa 0x2440cc80010112 0x600b80650036))) (q (q (w 0x17a4167834901c5 0x6e0008604802f 0xa42032c54f0561 0x964271409186be) (w 0x654295840504ea 0x5dc1d840e38946 0x9d412c844c81df 0x128c0ca852b080a)) (q (w 0xa943f485f68243 0x9dc090856282a3 0xac42ff844502a2 0x93c00d806505ea) (w 0x6e304801b08ae 0x430287bb0561 0x38c2b4401b8036 0x38e000874e80cb)))) (q (q (q (w 0x10dc21980370c49 0x8cc3e740378036 0x64c02087a28243 0x54613186dd096a) (w 0x48401e80070c55 0x5cc2ce85b904ce 0x106c230828902fa 0x177c2f18277088e)) (q (w 0x38c00d83610866 0xdc222853709ba 0x118401e80068243 0xf609087da800f) (w 0x50a003c0070c6d 0x1f6a046c689011a 0x23201ec03d0442 0x118404886890a4e))) (q (q (w 0xf42f4857707fe 0x1a01ec01b01c6 0x38c13b84330bc6 0x1aa003c01b006e) (w 0x2360ad832d0bca 0x1904071c0ed036a 0x1d2c21f859d039e 0x1b3422b84370c4a)) (q (w 0x1af433b85e30d92 0x126c26e80010866 0x111429686fd0a6e 0xdc01e80070bd2) (w 0x19409e80a2800f 0x9d412c81b6806f 0x101c0ca845706c2 0xd242ba403d8946))))) (q (q (q (q (w 0x5c1ec877f0d1e 0x15d410c8622802f 0x196000801b086e 0x1dfc0008659006d) (w 0xf201bc00700ca 0x1c032803704ee 0xc2c077831a806f 0xe64229840d083e)) (q (w 0x95c376855d04e6 0x19a429b853309ba 0x10fc115857f0566 0x128c22b819507e6) (w 0x158400084470afa 0x1eec2b785670aca 0xdc2b282150ad2 0x5c21b80650efe))) (q (q (w 0x5e003801b0002 0x1a3a01bc2a50ef9 0x66431f80370112 0xde00084370c46) (w 0xa5429f8199100d 0xf541ec86c30d1e 0x185201bc001006e 0xa943be8633042a)) (q (w 0x1eec329403d886e 0x8543dd861c80cb 0xdc21b803d00ca 0xf600d8007002e) (w 0xf4032c7bb059d 0x1c00b80370efe 0x115c323403d8036 0x3be37e80f68147)))) (q (q (q (w 0x12bc20585e50ecd 0x74c13d40f7895a 0x56c07b81a503ce 0x9aa07bc49b09ba) (w 0x3dc22b839904a2 0x186414285cd0dee 0x28c30a880301d6 0x415285ed01de)) (q (w 0x146437e8537006e 0x1a52051c4450a5a 0x7ac23340f78f76 0x2d407f8679015a) (w 0x3b40ad80e3065a 0x165a090c285036a 0x4f63dd861d0a76 0x137426381a10242))) (q (q (w 0x95c29686fd0936 0x3b43bf80f70a66 0xdc22285370146 0x103c071813c8243) (w 0x1374142812107da 0x14b437e85370936 0x1dfc05180f7088a 0x1eec31c40e3806e)) (q (w 0x10dc01b80a301c6 0x5c01e801b000e 0x5c01b877f00ca 0x144003c01b000e) (w 0x15e421b804e802f 0x1a201bc0070036 0x6e00d8007042a 0x73c076832b0119)))))) (q (q (q (q (q (w 0xfbc360815b0c86 0x115c0ca84370c4e 0x179c369867b088e 0x1afc00b877f0daa) (w 0x126c23784dd0002 0x6c32e84450a6e 0x19200dc037000e 0x1afc00d80170efe)) (q (w 0x6aa000c001000e 0x118c3324007840e 0x6e26d8414802f 0x1c8a01bc0010c21) (w 0xcc19f403d8f56 0x1f32027c2d305ae 0x14602783370f76 0x2e435c40658d52))) (q (q (w 0x5dc1d6806500d3 0xf543504065875e 0x9f426b852f088a 0x7ac353844f0456) (w 0x1652051c3370d4e 0x28c19f80e38efe 0x2e400086550aa6 0x38a051c2d305ae)) (q (w 0xb4c16b833f009e 0x194051869a809f 0xebc0a6817902ee 0x10d403240a3875a) (w 0xeb40bb80510146 0x10d40344065875e 0x195400086568147 0xdc4124812881c7)))) (q (q (q (w 0x3de000834b0c42 0x4861ed82670c75 0x16d434586a707be 0xcec227822b01ee) (w 0x194027818301c6 0x28c1d783ad029a 0x894094404f886e 0x113c354834b06e2)) (q (w 0x28c03283af009e 0x97c10c8600809f 0x8940958281030a 0x14403283af06e2) (w 0xb4c3ad80a30672 0x113c1d6804f066e 0x1463a58760809f 0xf44353877f0d3d))) (q (q (w 0x1c54353406587aa 0x28e34585d107be 0x407bc4370c41 0x1aba028c74b00a2) (w 0xf7c1ee86b70efe 0x56412085528253 0x1d82095c571029a 0x1a07bc0f70002)) (q (w 0x14e40ef81dd07ca 0x10c30084bb04d6 0x113c2ec86c105a6 0x19422240078002) (w 0x3fc24c85350d42 0x1c31d800101da 0x19409040078002 0x16d2032c0010d42))))) (q (q (q (q (w 0xda40958065000e 0x13c00085710b32 0x8ac27480e300a2 0x1aba003c0f7089e) (w 0xb5c19f877f0866 0x196027835f05a6 0x3fc024808d0c79 0x137424d814901c2)) (q (w 0x19a41ed853704c2 0x1943cb80830d6e 0x19c4227822b0762 0x4a40e7815b0d66) (w 0x196027835f0d1a 0x9f40f584bb0d6d 0x1554222853709ba 0x1b04115806502ee))) (q (q (w 0x4a40ad844f0bba 0x196027835f0d1a 0x16dc1ed82670c79 0x56c346812900ca) (w 0x1a6c2cd857306be 0x38c227822b000e 0x14402780f709d2 0x1a7c0d386a0800f)) (q (w 0x1a82028c77f060e 0x14419f808f0042 0xe7c39082d305ae 0x14b428c86fd01f2) (w 0x1a6c222853509d6 0x13c1b283610146 0x1c0b983b10616 0x3c43df86a08043)))) (q (q (q (w 0x14b437e80210b6a 0x28c1cf8721088a 0x1c1b0869b06ca 0x1c1b0863b009e) (w 0x2e43104007809e 0x430040218c3e 0x405c84e080a3 0x23e21986b880cb)) (q (w 0x1fea051c4430d51 0x7407e40e187ae 0xaac17c401d81fe 0x2e431d40f78346) (w 0xe4c00341218c7a 0x4a61528770800f 0x4ae05b82c30659 0x8631080010041))) (q (q (w 0x17ca09ec2e105bd 0x50e2ee80650862 0x161a0acc4550f05 0x5be39f8451080a) (w 0x9f20bac3e10ea1 0x1a120bcc1eb02c6 0x3c00980090286 0x3e21884ee8013)) (q (w 0x3a0a1c0710259 0xd42007c68500ca 0x3c278406586c2 0x2416c82d505a2) (w 0x2e421d86ea801f 0x115c02741838d52 0x2be057840a809f 0x1fd204bc057012d)))))))) (q (q (q (q (q (q (q (w 0xdf41d440bd817a 0xc0404a418b8622 0xc343b541a3813e 0xfd422441a58716) (w 0x1140f641a7847a 0x10640c984bd01d6 0x9f413c81d10972 0x30e0b580c2808b)) (q (w 0x1472032c0d100c9 0x18c2075c6a50a16 0x4b2010c0210862 0x124236412d821a) (w 0x71c03c404b8096 0xa54064834e80f3 0x7ec12184ca8363 0x13407341b783e6))) (q (q (w 0x2be05d80ae8373 0x71611181c503b5 0x1aa20e3c32f012d 0x418141d18876) (w 0x1a435441d38c06 0x76622e87f680d3 0x13a0edc45f04d9 0x5ec066404f8722)) (q (w 0x5ee38782f0819b 0x6920eec4630e29 0x5fc0db41a58546 0x6de0aa870082ff) (w 0x3a082c1610209 0x87c10841df8016 0x71e03981c683db 0x7ce05c80010d41)))) (q (q (q (w 0x184a0fec24b08a1 0x7cc36c405180a2 0x7fe07684310f7e 0x262103c4350dd5) (w 0x83c0a8409983c6 0x11d4279802682a3 0x1c1a013c00308da 0xe041dc41e3845e)) (q (w 0xdea107c1610472 0x1cba10bc38d0e3a 0xe043e3421b8712 0x88618683a6843f) (w 0xd6a010c0210c5d 0x72c3c3422381d2 0xcf417e800c8397 0x14c04e809505d2))) (q (q (w 0x854010400d80fa 0x8b61f882c880a7 0x1a7a117c0010bf9 0x1cca11ac001086a) (w 0x17f20bfc24302fe 0x2e43534235846a 0x10dc010423d8002 0x8f611e86e88483)) (q (w 0x17e02f806d02fd 0x1ac20bfc2150481 0x131400741f383e6 0x35c33742158e3e) (w 0x32c10540d78b32 0x90e1c483568483 0x136c22481c104f9 0x8dc24984990a7a))))) (q (q (q (q (w 0x78e13181e2849b 0x93e2af850b0f65 0xd6a128c1eb0849 0x1c1a12cc0f3054e) (w 0xed212fc0f104ce 0xc5c12742698f9a 0x20c1398146849f 0x8a4123814284d7)) (q (w 0x31e063810b04d6 0x4600a801103bd 0x1354249879d0119 0xeca00ac15b050a) (w 0x820a1c38906ee 0xa4429c41df8432 0x1bcc1d442198f76 0x9be38d802084db))) (q (q (w 0x146218843500a1 0x1842138c39d0ebd 0x36c010427583a6 0x8861c5822081b7) (w 0x51e0a381c50129 0x71637180010d45 0x9ee15283d90ef9 0x82141c333064d)) (q (w 0x115c3f942878a76 0x43c141428b82ee 0x5dc3f6828b0756 0xf9430842838732) (w 0x82e10580208517 0x8206fc20301bd 0x82401040cb8196 0x37606e80208413)))) (q (q (q (w 0x82124c2490041 0x80c10e41998332 0x96e12d8020843b 0x82123c2470041) (w 0x19f401042918d82 0xa8e28f80208527 0x82153c7930041 0x1d2c01042ab8e26)) (q (w 0xade28480208563 0x82114c2290041 0x80c3eb42bb89f2 0xb0e2fa8020857f) (w 0x29a162c43f0041 0x67401040a78406 0x80e1208020833b 0x8206bc0d70041))) (q (q (w 0x176c0344021818e 0x31e3ca872d0dd6 0x906123877b0451 0x101428a82bf0e91) (w 0x128c02783ad0a56 0x1db2123c457032a 0x2e410342bf81a6 0xb1e1198706840f)) (q (w 0x1ae4301817f0cad 0x1d4421b819882ff 0x19920e9c1d307c2 0x66430842c98f16) (w 0x5d621e81d302ea 0x74c0ba854f0dd5 0x74e3dd86c482eb 0xd242c0866502ce)))))) (q (q (q (q (q (w 0x326064834c8597 0x42168c0390c21 0x15640a681c70a4a 0x169c0aa85c102ca) (w 0xd242c081d302ba 0x3c02f8214838f 0xc8c15682d080bf 0x2402f8057038e)) (q (w 0x5942ac82cb029a 0x5742d381550b82 0x6c41a4858103a6 0x16040e9815d0b4e) (w 0x3642f040578692 0x36618e81b680bf 0x17e064805f0699 0x1d4401581b10bc1))) (q (q (w 0xd0a015c05f0582 0x89c0a5405f81b2 0x133c1c380cf04a6 0x2a402f85c10686) (w 0x2401480df014e 0x10f4375849b0a2e 0x2dc02180570202 0x5d4373802b0b4e)) (q (w 0xa623b83490b02 0x199411981790685 0x40424c84db0052 0x169c0218057016e) (w 0x1b9c1a485810056 0x3b4298402982ea 0x1784101864b0456 0xd0c030819903d6)))) (q (q (q (w 0x16040ba86e70c22 0x199402180570692 0x14c13a402b8052 0x74c35c80290056) (w 0x136c28b81048053 0x18440cc80888057 0x192a030c47300bf 0xd242c0808981da)) (q (w 0x145c2eb8038814f 0x741ae849b0542 0x2ec0148057014e 0x74c1a4858100be) (w 0x4c432540298c22 0x1bfc0c482048073 0x124c248818d0982 0x3b424b87030776))) (q (q (w 0x29e36f82770c96 0x125c24c849b0055 0x48c01182048057 0x192a054c49f0982) (w 0x1b7c34186650056 0x29a064c6e70176 0xa5406480a78516 0x17c05d805702ea)) (q (w 0xe241c583490b02 0xa60e98029071a 0xa42d387b70439 0x1ae402f834900c2) (w 0x29424e81068053 0x148413181510dba 0x1bfc15487030056 0x6fc24886fd0486))))) (q (q (q (q (w 0x124c260849909b6 0x2ac23b402b81fa 0x2ee1918010814b 0x192c11d838d014d) (w 0xa543db85a7016e 0x18402f81d300ae 0x18635c83490b02 0x1a0c32580a50055)) (q (w 0x74c01480570dbe 0x1ae436b81750dce 0x160402f80610cca 0x160435c80890692) (w 0x126c01c40298692 0x116c3f1402b8a2e 0x14602886028073 0x15e13380f1058d))) (q (q (w 0x81a028c0510c21 0x24428a4061887a 0xd7c35a804f03b6 0x29603485ef032a) (w 0x296052843704dd 0x113a029c05300a1 0x1ad40ca40a788ca 0x32621b85ef03b6)) (q (w 0x15ca067c397063d 0x2e434640d98002 0x434640df814a 0x37c34540f18d2e) (w 0xad406fc0a501e2 0xf4c36b40f1886e 0x10dc07881dd0d9e 0x1c5428240df81be)))) (q (q (q (w 0x1412078c43708ca 0x3f621b84a3080a 0xc2c2068763083d 0x9fc1a383b108a6) (w 0xa9407686e70502 0x2942c086d70d2e 0xfcc21b86b901be 0x119407e844f0896)) (q (w 0x10dc03440df81e2 0xd2c062807e81fb 0xcfc03c801103f6 0x9a41da82bf0f4a) (w 0x95435a80fd06c2 0x37c0c080a7048a 0x119406480f10012 0x165203cc053014a))) (q (q (w 0xaec2e0407f8002 0x1702052c7f10bde 0x17bc37f82bb0a42 0x8ac05284d30dce) (w 0x3bc36b40a58dce 0x5dc1c740a789a6 0x1fc40bc85c10ab2 0x1604052841b014e)) (q (w 0x19940ca822b00fe 0x1aba03fc07900fe 0x1fe0ef807f011e 0x1fa047c1730511) (w 0x14403f84370a0a 0x13c2e585a280ff 0xaaa027c4570946 0x10140be8347048e))))))) (q (q (q (q (q (q (w 0x15a027c4a3009e 0x13c03f4057829e 0x584362804f86c2 0x1a406885a704ee) (w 0x13e0278068814b 0x7c09383a10579 0x13cc02080250046 0x144c37782050822)) (q (w 0x1bf424f84c109ce 0x134c26a84d709b6 0xa94119870704f2 0x1d1c0c78040803f) (w 0xd64377838909e6 0x144c10284110442 0x135426d86fd0982 0x994152823309a6))) (q (q (w 0x114a011c01f04c6 0xf5c20686e708aa 0xd6410683c70796 0x146437e8261054a) (w 0x1a0c36f801f070e 0x86a020c6fd0dde 0x1044110874706ee 0x10425f850b037e)) (q (w 0x7c13282630046 0x7e36f8683054a 0x1b5a006c1710019 0x2e43a180ab003e) (w 0x29403480d10b4e 0x192c13b804f0d8a 0x1a41b0834a803f 0x4bc0284023803e)))) (q (q (q (w 0xcf2020c67f003e 0xb4c176802d03ea 0x6bc08c834f05ae 0x5c4135402d8366) (w 0xdcc14d834e809f 0x1a4159802d009e 0x19fc02d80f5003e 0x20c02081710046)) (q (w 0x1bc176834e805b 0x2961008036809f 0xfc19a83710015 0x25404f870b027e) (w 0xd42027c0a5009e 0x19fc03782ed0206 0x11441128146814b 0xdc39381f705d6))) (q (q (w 0x25417e834f053a 0x1a42f780850ee6 0xdc201bc05b02e2 0xcf43b9813f007e) (w 0x5c41a7829b0016 0xb402780a5006e 0x5c402d80230082 0x19fc00f80690566)) (q (w 0x10a434b400b8d72 0x75200fc00b00d2 0x10c42c04023895e 0xde1f18050805b) (w 0xea201fc4350c75 0x142020c31d02be 0xf9c028404f80c6 0x18e0b8875e80b7))))) (q (q (q (q (w 0x133204ac19900a1 0x1b3a052c6850cfe 0x5c01940a78052 0xf5c1ef86d6802f) (w 0x17040a985808193 0x169c0ad858081bf 0x18f4000812081df 0x3d60d5805081e3)) (q (w 0x14a07ec78100a1 0x81c0e24101886e 0x35e15380d68207 0xfda067c177019d) (w 0x4c010410587d6 0x8605f80a88027 0x902054c31d04a1 0x7dc028410782da))) (q (q (w 0x4860fc80508233 0x142091c19700a1 0x804028412f87ca 0x51e0f88050827f) (w 0x1420a5c1ef00a1 0x174028406780ce 0x15602a805080bb 0x14202cc05900a1)) (q (w 0x77c028414f8336 0x46402e809e80a3 0x51c0dd415180de 0xa5c0a041218242) (w 0xa941114141829e 0xef20a7c6970d72 0x1dda0adc3fd0532 0x57e34b85590cce)))) (q (q (q (w 0x15640af87b902f1 0xa943e1864a82bf 0x160c00085708303 0x636000868a8313) (w 0x42c08680870d09 0x1e6a043c1450292 0x17b4025410d80aa 0x63e21b80508097)) (q (w 0x14b437e81ff0d35 0x10d43458571088a 0xfe0c7803f059e 0x65e355854f0b29) (w 0x214008403f807e 0x2740a58228810b 0x19c04b807d00e2 0xf0411680f4812f))) (q (q (w 0x141c2f5819f0542 0x7407f80030086 0x11bc07681b50e0a 0x14b437e85370936) (w 0xf54222853304ae 0x19b431d8095025e 0x15c40b3856d0236 0xfc34e818f06ce)) (q (w 0x1a9c34d8655086e 0x82a0ccc4350d42 0x3d40f2827d0456 0xc0218507033e) (w 0x1c1400e80ff0156 0x14dc24d846f09ba 0x1bf40da80ed012a 0x66e1ea84450a5a)))))) (q (q (q (q (q (w 0x35c0098141001d 0x19c14180970732 0x54c2a985b50672 0x46c2ec814d02c6) (w 0x25e09780510ae2 0x4bc04b819b0c75 0x15c408d86a70cda 0xfc0cc859500a2)) (q (w 0x1a8434d8655086e 0x994108403f886a 0x18ec07681b5011a 0x1374237849b0dfa) (w 0x15c422285370a5a 0xf5401f8599031e 0x19b435186550d4e 0x65c21a869b0d42))) (q (q (w 0xb9c19e403f8202 0x1c404f81a3039a 0x35e20284a2812f 0x15602a805d001d) (w 0x17604a803701e9 0x272069c0d3001d 0x2160b687c5010a 0x1f1404283290021)) (q (w 0x1b840434085827e 0x1b6004806d00e2 0x1412042c16d0109 0x29c34b40298052) (w 0x21e36b80c9079e 0x1540078031012d 0xbc099810d0216 0x46412e81af02da)))) (q (q (q (w 0x1cca018c00900e2 0x9414740718296 0x1e603c864a804b 0x28a04bc66508e6) (w 0x5d4282409d8052 0x6ea07ac0a3014f 0x2412541018012 0x43600482908217)) (q (w 0xada099c0090d95 0x243ba41418012 0x54e00484f4829b 0xb12017c009005d) (w 0x24370418f8012 0x66600481fc832f 0x302083c009020d 0x2418440c18012))) (q (q (w 0x2600481208337 0x1c4085812d0201 0x124437e804a80e3 0x8ec24b80e709e6) (w 0x2dc0ae82a501da 0x1b7c341837f0c96 0xc5c3db85a70d72 0x39e34b80790d8a)) (q (w 0x574073802b0ea9 0x1b5c04385a70d8a 0x1bac03487b700f2 0x1a5c33286e70d72) (w 0xae04e843d0b02 0x13b424d87690f95 0x81c07681ad027a 0x274238866a813b))))) (q (q (q (q (w 0x4a4152812b0712 0x1b7c341869706d6 0x3b436b82a9073e 0x160401581670c96) (w 0x1bac03480870d72 0x1bac03480290dce 0x6a42f84087887a 0x2761aa81a5059a)) (q (w 0x53406b85250805 0x3b4095807f0b4e 0x14ac0cb87e50d72 0xd7c10c40e788ae) (w 0x15042e080e70d2e 0x1ae422b81950456 0x192c2c086d708e6 0xae04386c50056))) (q (q (w 0x60a043c47b04f9 0x1452015c6b90056 0xdac00b81d908f2 0x11cc332802b00f2) (w 0x1aa401580a70146 0xae401140178886 0x6943b58143091a 0xa9436f86830822)) (q (w 0x2dc09880fb0092 0xe342c0815501d2 0x8e35c80170b82 0x169c33287b708e5) (w 0x126c28d850b0046 0x53c28184ff0dfa 0x17041c685810dae 0x5e34b86b9002e)))) (q (w 0x5e00b80f50055 0x5e00b80970d89 0x10ac21787a505fd 0x22409540238066) (w 0x1ae42c08697002e 0x67 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(1,207993875794555023565875363844),(3,77380587521267887567216724),(4,16174760113),(5,626445720325115910430153842753),(6,4868332962466785702914012541493383),(7,9798992004),(8,14631420108),(9,67101286662874168533590068),(10,69122147955566191652788911287486849046),(11,83570937298997),(13,582582189664245382157008212443590100779037),(14,1261025489527685125),(15,626445720472698873519297986625),(16,126032730542822310992363525),(17,42540427911505465924711785038387478648),(18,11953940565911115702309),(19,263407994123709836569747424195309331632810708187529220),(20,117111478222901),(21,131951596863541),(22,10201571352),(23,9334836215053907296401),(24,626470203692621456915219849361),(25,7379382242604791275549),(27,16175145189),(28,132506252337342),(29,1000352269977598010409483690016),(30,31133418946813199999639584),(31,1736825),(32,12987016787981905403921),(34,239478005787934450217542915456459301486157282133819396),(37,983027758150590121552694681609),(39,10268844169),(40,1253428),(41,1581108),(42,9799082121),(43,3210026233041367851037),(44,13490004103),(45,16175145161),(46,8892362064610836152372),(47,1031441426146066484),(48,5839167541),(49,67103020796429785594249361),(50,1013427027301343385),(51,13490069641),(52,16980279416),(53,8194885795656482901271741005561885),(54,549693740342265190276438007928),(56,5131875529460286344420341589311624),(63,1139536065150394423),(64,28412155085388391460806675),(66,8892312515668482334856),(67,279807093712908628154850344992),(70,3568500366793346693032449944603238202729480198),(71,9335137992516583022745),(72,123709353992393),(74,15369281588),(76,72240992360238507778736264),(77,29961965646353113902888719171839629873414008258626),(78,1182071540700742933386846134506682159766642710),(81,14228062261),(82,4503165397588498816952375146741880),(83,1085484621674512437),(84,4169401061503622676497),(87,14499438108649850052614),(88,168797668150216573936684183442075429158916),(92,16979255381),(93,981899631423725713),(94,28412966877247718599942169),(96,1139543211775352989),(97,999886538988003475),(99,1013427027636813944),(100,7584161865),(101,117107988783156),(102,846763051877277829),(103,1153045213557809297),(105,959350843269857414),(106,13909308950172276285465),(107,139103590686925),(108,1139527813914632216),(109,117108525670452),(110,117107988668468),(111,711652312061845537),(112,99136086636478846428848196),(113,1139516266961862720),(114,6653432566578965862614287772098630),(117,29319845718411576177057817),(119,702645112807104545),(120,16979533878),(123,3837386685925652897799),(126,139104396026020),(128,12483674284),(129,68177841971287),(130,277331515718263861816842534956),(131,6420183096313271951412),(134,139100905914420),(135,122060488827037),(139,71939277558301698305409158),(140,11879686289),(142,11806335077677747380245),(145,11611185285),(146,12987016787980898795549),(148,279805582297442755326731616278),(151,15638241481),(153,140754468462766),(159,16174686353),(160,1139543211775352884),(161,3579078225696647258134),(163,16174686383),(165,11879702673),(168,936843840987472005),(169,76470978332270053733671060),(172,139104396026044),(173,8892375604549931081892),(175,4056838483733592295321003320901657),(183,9334975842585475784852),(186,132506520821961),(188,11806425149670160539665),(189,9334773143214553104408),(191,704576),(192,12618113435003305664537),(195,1315106070263537668),(196,5608368711287790272536),(197,12987070831176427577376),(198,9334953287748799856712),(199,140754468323380),(200,1315106069726666765),(201,1823994134176776196),(202,16980385980),(203,12819202207),(204,139104060031133),(205,1153054009650938015),(206,1085495068914458676),(209,7637744768020833730696),(210,3579060206902842753046),(211,14020088508101261893661),(214,2515281262251981731506388558430236),(220,257515709381291294091886379025),(225,126034501461787381667758092),(228,1067448230181314708),(229,130302598029444),(232,14228103288),(240,3210026233039891406868),(241,4611978784842451255318),(246,1396149423549374486),(249,16979533926),(259,8322211925),(260,12684795956),(261,103365100077108),(263,4612122911576070422557),(265,28412966787175725985407001),(267,29319845718415974894657558),(271,12987070831176628543513),(279,125358620745815),(282,125352446558295),(286,1080932088410931287),(287,307041168527758110209454997532),(289,1540284404982276118),(292,139100906020916),(294,10367633169960086642720),(295,34155733464316877956636703),(299,3481969),(300,12617996332615961337863),(301,139100905775156),(303,3210026235790281146399),(310,29319845686869884097708052),(312,7637807818416556523665),(317,4464575984432985858073),(322,67),(323,139103321694260),(329,118761551274036),(335,1026935627428962436),(337,139104395567156),(340,34155954870289456265691158),(343,1080994217999040589),(344,140754468184116),(353,9335079439120800653364),(356,8053588020),(380,31435871731111196889497625),(386,1013432525396369528),(406,10330469431197724491796),(416,1080987069898621072),(419,123710025072760),(426,3468379739159299039239),(430,28412966809682178847457300),(441,122609238007928),(442,4612122917624860639254),(449,34156139369260889183625233),(450,76473413554704755757129876),(479,9445746396066468855967),(482,13208377720715449131055),(500,13577312602189103489072),(520,12986944719391476154397),(521,1000352269977598010409147957277),(522,435580207154399965940830382033066233430045),(566,1787965337157812228),(567,3547447),(569,16912416821),(572,16980517069),(581,3481873),(582,14942340130748496445506),(586,3449113),(587,84628386433217747979804692),(588,3514649),(589,3547417),(590,3318043),(592,3547421),(594,3547423),(595,3252517),(601,3252549),(602,1783483730447679532),(603,3318085),(604,1819512527466643500),(605,1153054010657595551),(608,3416373),(609,3547445),(622,3547457),(627,3449161),(629,3514697),(633,119687567288493311217205314),(640,2810167),(647,257520848017045989606123896840),(648,4169401061503622692881),(649,3514721),(650,119860593524856),(652,3383655),(658,14698143901),(661,17181941933),(670,3416445),(679,16980517093),(687,1860034479222349855),(713,11806353092076257116189),(741,1153045214162182304),(745,9445818456958840676512),(749,123709353959572),(754,14942159953224739758086),(819,900799098364567561),(820,206716307120201),(832,1396163717401862169),(834,80273342496888),(835,15101288602),(836,9445818456959444754633),(878,14905446628856175190060),(888,16980475965),(892,3579060201952221798408),(893,12618009843414641926169),(894,3383639),(899,2398355985748178763798),(908,10268639296),(920,11363464594521126412293),(922,111225344855152483302383633),(927,16980517052),(931,262470492037476332793191841836),(936,1044961021927170212),(937,1013429776952729720),(946,36574175444402937182822425),(956,62870636662092569238446216),(964,31133049917338538226163732),(966,227053312335894),(968,1867861),(975,1031444175731146949),(976,1396151622303997977),(978,118761551700173),(990,227054990180374),(992,77380144848956865694474416),(997,10330613566177009647636),(1002,1585320401457225760),(1011,1153054009651085471),(1023,1540282755446136851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719956,get4 s2719956 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719956 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x11e4024c3730181 0xcc2d3843d0dd6 0x1ea019c6d70056 0xdbc09c813b03ae) (w 0x69410b87d5035a 0x1e61c686df0d06 0x1e41ba87d50139 0x2bc252850b0912)) (q (w 0xd7428186fd009a 0x1bec37c8355017a 0x1704074838d0426 0x1a0c36b82a50066) (w 0x59c34b86b90dbe 0x5e2c080170d8a 0xac2a7807f0c95 0x10f437580170d2e))) (q (q (w 0x1a42308688802f 0xac05380688067 0x1c6400bc473002e 0x101420380768057) (w 0x30c06680a4809b 0x1e606280d280ef 0x9403dc0e10dad 0x104422084f30966)) (q (w 0x13042738513040a 0x9f426a84d709b6 0x58436f868303d6 0xc6435c802b0466) (w 0x8941b840258d2e 0x14ac3f381010a2a 0x12ec23c873f0266 0x11c236408988aa)))) (q (q (q (w 0x104408f84f30126 0x136c24585130082 0x9f405980bf09b2 0x22437381eb004a) (w 0x58435c86df0d06 0xe1c1a2802b0466 0x9623986970632 0x340a48119032d)) (q (w 0x402006c17100fa 0x145419e811502a2 0x514041834f0536 0x1060b880630292) (w 0x68c01a829b0679 0x4640a8806f0246 0xd40cb8040806b 0x3403c804f02e2))) (q (q (w 0xe1c01285590016 0x184354839f0236 0x5c35c86970056 0x46403a809e806b) (w 0x40428a879f053e 0x20c0888113069e 0x5c40318149028a 0x1cc415e4041809e)) (q (w 0xd3c236828d017e 0x139c289841109e6 0x135426b84db0982 0x1c1c13c80f306a6) (w 0x1a14050804104c2 0xc5c0068079006a 0xe7c36f86830dce 0xe1c11981610236))))) (q (q (q (q (w 0x942ac80170016 0xac32580610d52 0xe1c04486b90d2e 0xddc093400b88e6) (w 0x129c10281910212 0x12d405f84410042 0x99413181e90326 0x9f43ff8259093a)) (q (w 0x128437e803b0b26 0x143428584dd0986 0x58418b83a70a2e 0xdcc044400d8466) (w 0x34373847308f2 0x4dc36f86830016 0x1ae434b802b0c96 0x170402b864a8017))) (q (q (w 0x2e35c802b0016 0x156428a801f04e1 0x9f424681eb05ba 0x5ac36f86830076) (w 0x6b4170807a801b 0x136c27385130752 0xc5c36f868309ae 0x861c583890dce)) (q (w 0x140458417022d 0x13428a834102a6 0xe140b780770392 0x3411586f1026a) (w 0xe240b5839f0042 0x43c05c84470716 0x1a5c12785c1070e 0x34435c86e70056)))) (q (q (q (w 0x5c00585a700d2 0x9cc0e48198801b 0x1a4068800d032e 0x1a5c12785c102d6) (w 0x169c35c86e70056 0x192c23980170016 0x3440368070801b 0x5ac034801f0062)) (q (w 0x1704239801f809e 0x1ae43738697049e 0x5c1cf800b0b4e 0x340b485590056) (w 0x36015864b070e 0xe140c980190099 0x8c437886dd026a 0x156405485110456))) (q (q (w 0x17040b586df0d06 0x1ffc373802b049e 0x34435c869704b2 0x5c00585a700d2) (w 0xdcc03980708033 0x13c00f80310043 0xe7c03480d10032 0x192c12785c102d6)) (q (w 0x1ae4373802b0d2e 0x3400b800b0b4e 0xe9c28586fd08e6 0x3434b86e7062e) (w 0xc40688020801b 0x13c0b58069003e 0x340b4855908e6 0x5c325824f0b82)))))) (q (q (q (q (q (w 0xe7c35c86970056 0x36373800b0b4e 0x8ac024825f0b81 0x6635c84790e7e) (w 0x11ca00fc04f0109 0x3400585a70032 0x7a00cc02b0c96 0x2c2d380170a4a)) (q (w 0x17040b48559001a 0xa4015801902ae 0x1d4c19f400b8146 0xefc1da85cb0f4a) (w 0xd8402b85c102e6 0x1b1435c80610d52 0x11ca006c0170016 0x169c006801988ae))) (q (q (w 0x2c362864b0056 0xacc0bd8472801b 0x15c2e08173001a 0x5c07c86b90b4e) (w 0xac325800b0d8a 0xed41728346801b 0x19400c801f875e 0x1b14006817d06c2)) (q (w 0x3605180170016 0x1b14006808f08e5 0x170200cc0170016 0xac35c801900ae) (w 0x116c00f40198c96 0x642d3817d00ca 0x2c362801706c2 0xf2005c0a3001a)))) (q (q (q (w 0x5940dc400d862e 0xdf4188850e802f 0x2e21b800a8033 0x193200fc1f30db1) (w 0xcbc05d402181e2 0xa608186b2804b 0x94015c14b0ef1 0x19c292816d005e)) (q (w 0xbe0c6868c804b 0x142018c2070311 0x96c22840358016 0x9ec00f403b8016) (w 0x1a6435d80350b06 0x1d4201ec02102ea 0x35434c8041825e 0xf437483d5088a))) (q (q (w 0x25401a85830d76 0x7e010801f0016 0x7a01ec00b00a5 0x1aa023c03501b2) (w 0xbdc0f380e5096e 0x38a024c41507d2 0x104017404d80a6 0x2c00f8095068a)) (q (w 0x7c04a80fc805f 0x2c14940418016 0x166c0928048809f 0xdac1d3836d009e) (w 0xe7c18b876502ce 0xacc0008671068a 0x13ac29b84dd07be 0x14cc12b85350a26))))) (q (q (q (q (w 0x33c2aa40498cd2 0x8ac00381790022 0x1ab40ca845701ae 0xedc3d085b70092) (w 0x14dc23784dd068a 0x13400086b70cd2 0xd41a2802f0082 0x2c0148047003e)) (q (w 0x92400440018042 0xdc22a81590046 0x1e005805f07f6 0x9b424c837f0035) (w 0x260b380ed092e 0xe241a580ab0c96 0x1a0c36f800d0716 0xc5c02785a702ce))) (q (q (w 0x17c34b80070dce 0xe7c1b586d70016 0x1ae401a858100be 0x2c00086650dd6) (w 0x134c248808c800f 0x32415280f70f7a 0x73c32580ed0dae 0x153c08685a70dce)) (q (w 0x1c3628195050e 0x17c34b86830dbe 0x1bac35c80350b02 0xf400580010cca) (w 0x401a802c8003 0x362188000800f 0x4c08380550055 0x2c0bb839901b6)))) (q (q (q (w 0x199c09f805c8027 0x1ae200dc00b0086 0xa4c2d3401f801a 0x8600580f906d6) (w 0x3fc00c824d0e8d 0xbe40cf81a10036 0xdd40f186df050a 0xa940768167034a)) (q (w 0x70422440198d2e 0x143426e853d008a 0x2b410f820f0a2e 0x3fc00e87cb0572) (w 0x3b40b381e3050a 0x41200dc2390702 0x14f428b84490316 0x6c249849b049a))) (q (q (w 0x841c082390032 0xa141db86e70dae 0x40d283750dbe 0x1c00f80ed02ce) (w 0x34362805f0d2e 0x62c04d40198016 0x4a43de84e50a16 0xa1406486d7054a)) (q (w 0x59c00c83170dbe 0x1a5c0008345076e 0x1c02f801f01da 0xb24005800d0d8a) (w 0x40200cc00b001a 0x14543438115033a 0x116c1a380390976 0x2c13082670b82))))))) (q (q (q (q (q (w 0x84428081808037 0x17c00f80ed0d2e 0x2540ad801b000e 0x2c0068019006e) (w 0x12a00dc00d0dae 0x3fc25a86810a02 0x1e343838491046e 0x8607681e3050a)) (q (w 0x8e00580db0415 0x57c009c7530025 0x170429280230456 0x42d3802104ce) (w 0x68400c86df012a 0x7c00382a505f2 0x1a5c00d86e70192 0x2c00686d700be))) (q (q (w 0xfd408f81c28043 0x12e40c381e9034e 0x1e2405a85e50952 0x8411c80150a7a) (w 0x3dc15282f90342 0xa141db80c90dae 0x1b9c02f86970dbe 0x4006801b03c6)) (q (w 0x2c003801f01da 0x156429280128003 0x40b180df01de 0x64003800d01f2) (w 0x192c005800d0592 0x1e01f8001801a 0x1ae2006c00103a1 0x4354800d040e)))) (q (q (q (w 0x2c06d4001800e 0x3600580ca800f 0x372009c00b0411 0x2c15140158016) (w 0x6e005823e8033 0xac2001c00b0005 0x2c0a0401f8016 0x8e00582c28043)) (q (w 0x9a014c00b031d 0xfc354400b8016 0x3400a800e804f 0x3e0188580801b) (w 0x176a00ac23d0dcd 0x72c04c400d801a 0x1402c8305030a 0xcc2e987c1085a))) (q (q (w 0xcdc02d8091001a 0xa400f8697028e 0xf4230806900fe 0x1aba002c0010c96) (w 0x3600086cf046a 0x3a014c0350ae5 0x10cc006400f806a 0x3e00780288057)) (q (w 0x139c070828d069d 0x82014c31709ae 0x640cd80110736 0x1ae2008c47908aa) (w 0x134c08e40198056 0x99c075855f03c2 0x8400286c48043 0x4400f85c10b4e))))) (q (q (q (q (w 0xa002c0f908aa 0x7842488081003a 0x3b41c680210abe 0x6f4157400382ce) (w 0x90c1e2801b0162 0x14640f687cb003a 0x148c237849b0dfa 0xe0c39a80870a52)) (q (w 0x15641f981eb063a 0x169c00380250076 0x59c15480690dbe 0x3dc00185c101da) (w 0x340028015079e 0x192c00c82070dd6 0x40158285001e 0x17941898008800f))) (q (q (w 0x6e0b38413082a 0x7409280ad0015 0x136c24a8513065a 0x1c0a1801b09ae) (w 0xa140b382a901ee 0xf3c07682070dbe 0x192c3758005002a 0x3400c800f0056)) (q (w 0x65400980c6800b 0x1bac03480050d8a 0x5b401140058056 0x2ac01440078002) (w 0x1c2d3801b0012 0xc5c1c480170ab2 0x170400880150252 0x1b140018167034a)))) (q (q (w 0x1fc1e982a501ee 0x3b403480050d2e 0x192c3758019040e 0xa14007802b0dbe) (w 0x3421c8001001a 0x5fa001c02b0dae 0x40018027045e 0x1401e8664800b)) (w 0x87910006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h20 h44 h58 h64 h92 h110 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719956 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1227,Z2793,(R Z4023 u20 20)⟩,⟨Z333,(R u92 Z1644 92),Z3352,Z4095⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1988 101),Z3722,(R (R Z591 u28 28) u44 44)⟩,⟨Z822,Z2345,(R Z3937 u124 124),Z822⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1461 21),(R Z2881 u64 64),(R Z4040 u107 107)⟩,⟨Z406,Z1765,Z3458,(R Z4117 u115 115)⟩,⟨Z690,Z2043,Z3823,Z690⟩,⟨Z954,Z2437,Z3955,Z954⟩⟩,⟨⟨Z139,Z1527,(R u58 (R u57 Z2955 57) 58),(R Z4057 u91 91)⟩,⟨Z484,Z1864,Z3564,Z4136⟩,⟨Z768,Z2062,Z3881,Z768⟩,⟨(R u21 Z1080 21),Z2613,(R Z3978 u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨Z183,Z1553,Z3304,Z4074⟩,⟨Z512,(R u37 Z1910 37),Z3635,(R Z4157 u124 124)⟩,⟨Z793,Z2262,Z3921,Z793⟩,⟨(R u85 Z1169 85),Z2685,Z4001,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1326 92),Z2802,(R (R Z4027 u20 20) u115 115)⟩,⟨Z344,(R u101 (R u65 Z1692 65) 101),Z3384,Z4100⟩,⟨(R Z644 u5 5),Z2009,Z3756,(R Z644 u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2383,Z3942,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1496 u89 89) u125 125),Z2906,Z4044⟩,⟨(R u65 Z437 65),Z1782,Z3495,(R Z4121 u124 124)⟩,⟨Z698,Z2047,Z3832,Z698⟩,⟨Z968,(R (R Z2461 u44 44) u64 64),(R Z3963 u20 20),Z968⟩⟩,⟨⟨Z150,Z1533,(R (R Z3182 u61 61) u64 64),(R Z4061 u91 91)⟩,⟨Z492,Z1869,Z3578,Z4142⟩,⟨Z775,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3901,Z775⟩,⟨(R u85 Z1111 85),(R Z2619 u59 59),Z3984,(R u85 Z1111 85)⟩⟩,⟨⟨Z187,(R Z1577 u63 63),Z3318,Z4079⟩,⟨Z519,(R u101 Z1935 101),Z3656,Z4163⟩,⟨Z797,(R (R Z2273 u107 107) u124 124),Z3925,Z797⟩,⟨Z1197,Z2700,Z4008,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u127 Z2840 127),(R (R Z4031 u20 20) u124 124)⟩,⟨Z372,Z1749,Z3432,Z4106⟩,⟨Z656,Z2022,Z3761,Z656⟩,⟨(R Z906 u20 20),(R u127 Z2411 127),Z3946,(R Z906 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),Z1511,(R u58 (R u57 Z2947 57) 58),Z4048⟩,⟨Z463,(R (R Z1817 u107 107) u115 115),Z3506,(R (R Z4126 u107 107) u115 115)⟩,⟨(R Z720 u110 110),Z2051,Z3861,(R Z720 u110 110)⟩,⟨(R u85 Z1065 85),(R Z2485 u110 110),Z3967,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z164 u20 20),Z1540,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4066⟩,⟨Z498,(R u101 Z1890 101),Z3613,Z4146⟩,⟨Z781,(R (R Z2169 u110 110) u122 122),Z3906,Z781⟩,⟨(R u21 Z1131 21),Z2649,Z3992,(R u21 Z1131 21)⟩⟩,⟨⟨Z287,(R u127 Z1595 127),Z3323,(R Z4083 u107 107)⟩,⟨Z531,(R Z1957 u110 110),Z3663,Z531⟩,⟨Z808,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3929,Z808⟩,⟨Z1215,(R u101 (R u85 Z2742 85) 101),Z4013,Z1215⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1434 92),(R Z2855 u115 115),Z4036⟩,⟨Z402,Z1755,Z3437,Z4112⟩,⟨(R Z669 u69 69),Z2029,Z3784,(R Z669 u69 69)⟩,⟨Z924,(R u127 Z2418 127),Z3950,Z924⟩⟩,⟨⟨(R u1 Z92 1),Z1516,(R u58 (R u57 Z2951 57) 58),(R Z4053 u91 91)⟩,⟨Z472,Z1837,Z3524,(R (R Z4130 u107 107) u124 124)⟩,⟨Z746,Z2055,Z3866,Z746⟩,⟨(R u85 Z1073 85),(R (R Z2589 u113 113) u122 122),Z3973,(R u85 Z1073 85)⟩⟩,⟨⟨Z177,Z1544,(R u127 Z3294 127),Z4070⟩,⟨Z503,(R u101 Z1898 101),Z3617,(R Z4152 u115 115)⟩,⟨Z788,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3915 u124 124),Z788⟩,⟨(R u21 Z1144 21),Z2655,Z3996,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1629 u28 28) u64 64),Z3337,Z4088⟩,⟨Z565,(R u37 Z1972 37),Z3670,Z565⟩,⟨Z813,Z2340,(R Z3933 u115 115),Z813⟩,⟨Z1221,Z2778,(R Z4019 u20 20),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2794,(R (R Z4024 u20 20) u107 107)⟩,⟨Z334,Z1656,Z3353,(R Z4097 u124 124)⟩,⟨(R u92 Z601 92),(R u101 Z1995 101),Z3724,(R u92 Z601 92)⟩,⟨Z823,Z2347,Z3938,Z823⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1475 85),(R Z2884 u64 64),Z4041⟩,⟨(R u1 Z411 1),Z1770,Z3465,Z4118⟩,⟨Z692,Z2044,Z3826,Z692⟩,⟨Z956,Z2444,Z3956,Z956⟩⟩,⟨⟨Z141,Z1529,(R u58 (R u57 Z2956 57) 58),(R (R Z4058 u91 91) u115 115)⟩,⟨Z486,Z1865,Z3570,Z4137⟩,⟨Z772,Z2063,Z3895,Z772⟩,⟨Z1102,(R (R Z2615 u49 49) u59 59),(R Z3981 u20 20),Z1102⟩⟩,⟨⟨Z184,Z1554,Z3305,Z4075⟩,⟨Z515,(R u37 Z1913 37),Z3639,Z4158⟩,⟨Z794,Z2264,(R Z3922 u20 20),Z794⟩,⟨(R u85 Z1171 85),Z2686,Z4002,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1339 u89 89) u122 122),Z2803,(R Z4028 u20 20)⟩,⟨Z346,(R u101 (R u65 Z1698 65) 101),Z3395,Z4103⟩,⟨Z645,Z2011,Z3758,Z645⟩,⟨(R u85 (R u65 Z862 65) 85),Z2387,(R Z3943 u20 20),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1500,Z2907,Z4045⟩,⟨Z459,Z1785,Z3498,Z4122⟩,⟨Z700,Z2048,Z3854,Z700⟩,⟨Z1038,Z2466,Z3964,Z1038⟩⟩,⟨⟨Z156,Z1536,(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4062 u91 91) u124 124)⟩,⟨Z495,Z1870,Z3579,Z4143⟩,⟨Z776,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z3902 u91 91),Z776⟩,⟨(R u85 Z1112 85),(R (R Z2620 u49 49) u59 59),(R Z3985 u91 91),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u127 Z1583 127),Z3319,Z4080⟩,⟨Z521,(R u101 Z1937 101),Z3658,(R Z4165 u124 124)⟩,⟨Z804,(R (R Z2274 u107 107) u124 124),Z3926,Z804⟩,⟨Z1202,(R u37 (R u21 Z2710 21) 37),Z4009,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u127 Z2841 127),(R Z4032 u20 20)⟩,⟨Z379,Z1750,Z3433,(R Z4107 u115 115)⟩,⟨Z657,Z2025,Z3762,Z657⟩,⟨(R Z907 u20 20),Z2412,Z3947,(R Z907 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),Z1512,(R u58 (R u57 Z2948 57) 58),(R Z4050 u91 91)⟩,⟨Z465,Z1818,Z3519,(R Z4127 u107 107)⟩,⟨(R Z721 u110 110),Z2052,Z3862,(R Z721 u110 110)⟩,⟨(R u85 Z1066 85),Z2486,Z3969,(R u85 Z1066 85)⟩⟩,⟨⟨Z172,Z1541,(R u127 (R Z3261 u125 125) 127),Z4067⟩,⟨Z500,(R u101 Z1891 101),Z3614,(R Z4148 u115 115)⟩,⟨Z783,Z2188,Z3907,Z783⟩,⟨(R u21 Z1140 21),Z2650,Z3993,(R u21 Z1140 21)⟩⟩,⟨⟨Z288,(R u127 Z1599 127),Z3325,(R Z4084 u107 107)⟩,⟨Z532,(R u37 Z1959 37),Z3665,Z532⟩,⟨Z810,Z2330,(R Z3930 u107 107),Z810⟩,⟨Z1216,Z2753,Z4014,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z1437 92),Z2859,Z4037⟩,⟨Z403,Z1756,Z3439,(R Z4114 u107 107)⟩,⟨Z671,Z2030,Z3789,Z671⟩,⟨Z925,(R u127 Z2424 127),(R Z3951 u107 107),Z925⟩⟩,⟨⟨(R u1 Z104 1),Z1517,(R u58 (R u57 Z2952 57) 58),(R Z4054 u91 91)⟩,⟨Z473,(R Z1839 u44 44),Z3528,(R Z4131 u107 107)⟩,⟨Z747,Z2057,Z3868,Z747⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2591 u113 113) u122 122),(R Z3974 u115 115),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z178,Z1545,(R u127 Z3298 127),Z4071⟩,⟨Z504,(R u101 (R Z1904 u69 69) 101),Z3618,Z4154⟩,⟨Z789,(R (R Z2195 u44 44) u59 59),Z3918,Z789⟩,⟨(R u85 Z1157 85),Z2658,(R Z3997 u107 107),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1631 u28 28) u64 64),Z3339,(R Z4089 u115 115)⟩,⟨(R Z587 u44 44),(R u101 Z1985 101),Z3708,(R Z587 u44 44)⟩,⟨Z814,Z2342,Z3934,Z814⟩,⟨Z1222,Z2790,(R Z4020 u20 20),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1309 u25 25) u28 28),Z2796,(R Z4025 u20 20)⟩,⟨Z335,(R u37 (R u1 Z1666 1) 37),Z3359,(R Z4098 u124 124)⟩,⟨Z613,(R u101 Z1999 101),Z3746,Z613⟩,⟨Z824,Z2354,Z3940,Z824⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1481 85),(R Z2885 u64 64),Z4042⟩,⟨(R (R Z429 u25 25) u41 41),Z1773,Z3467,Z4119⟩,⟨Z695,Z2045,Z3829,Z695⟩,⟨(R Z957 u20 20),(R (R Z2458 u44 44) u64 64),Z3957,(R Z957 u20 20)⟩⟩,⟨⟨Z146,Z1530,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4059 u91 91)⟩,⟨Z489,Z1866,Z3572,(R Z4138 u124 124)⟩,⟨Z773,Z2117,Z3896,Z773⟩,⟨(R u85 Z1104 85),(R (R Z2616 u49 49) u59 59),(R Z3982 u20 20),(R u85 Z1104 85)⟩⟩,⟨⟨Z185,Z1558,Z3306,(R Z4076 u124 124)⟩,⟨Z516,(R u101 Z1932 101),Z3652,Z4159⟩,⟨Z795,Z2267,Z3923,Z795⟩,⟨Z1182,Z2689,(R Z4003 u115 115),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1358,Z2806,(R Z4029 u20 20)⟩,⟨(R Z352 u69 69),Z1712,Z3403,(R Z4104 u107 107)⟩,⟨Z647,Z2016,Z3759,Z647⟩,⟨Z883,Z2389,Z3944,Z883⟩⟩,⟨⟨(R u65 Z65 65),Z1503,Z2910,Z4046⟩,⟨Z460,Z1798,Z3500,(R Z4124 u107 107)⟩,⟨Z718,Z2049,Z3858,Z718⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2482 u110 110),(R Z3965 u91 91),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z159,Z1537,(R (R Z3206 u122 122) u125 125),(R Z4063 u91 91)⟩,⟨Z496,(R u37 (R Z1888 u5 5) 37),Z3602,Z4144⟩,⟨Z777,(R (R Z2167 u105 105) u122 122),Z3903,Z777⟩,⟨Z1128,Z2647,(R Z3986 u91 91),Z1128⟩⟩,⟨⟨Z284,(R u127 Z1588 127),Z3321,Z4081⟩,⟨Z522,(R u101 Z1938 101),Z3660,Z522⟩,⟨Z805,(R u37 Z2278 37),Z3927,Z805⟩,⟨(R Z1205 u20 20),(R u37 (R u21 Z2716 21) 37),(R Z4011 u124 124),(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1431 92),Z2842,(R Z4034 u91 91)⟩,⟨Z400,Z1752,Z3434,Z4110⟩,⟨Z660,Z2026,Z3763,Z660⟩,⟨Z920,(R u127 Z2416 127),Z3948,Z920⟩⟩,⟨⟨Z87,Z1514,(R u58 (R u57 Z2949 57) 58),(R Z4051 u91 91)⟩,⟨Z470,Z1819,Z3521,(R Z4128 u107 107)⟩,⟨(R Z723 u110 110),Z2053,Z3863,(R Z723 u110 110)⟩,⟨(R u85 Z1068 85),(R Z2487 u110 110),Z3970,(R u85 Z1068 85)⟩⟩,⟨⟨Z173,Z1542,(R u127 Z3292 127),Z4068⟩,⟨Z501,(R u101 Z1894 101),Z3615,(R Z4150 u115 115)⟩,⟨Z784,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3908 u107 107),Z784⟩,⟨(R u21 Z1142 21),Z2652,Z3994,(R u21 Z1142 21)⟩⟩,⟨⟨Z289,(R Z1600 u91 91),Z3327,Z4085⟩,⟨Z539,(R u37 Z1960 37),Z3666,Z539⟩,⟨Z811,Z2332,Z3931,Z811⟩,⟨Z1218,Z2768,(R Z4017 u20 20),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2869,Z4038⟩,⟨Z404,Z1758,Z3447,Z4115⟩,⟨Z684,Z2031,Z3791,Z684⟩,⟨Z927,(R u127 Z2428 127),Z3953,Z927⟩⟩,⟨⟨(R u65 Z118 65),Z1520,(R u58 (R u57 Z2953 57) 58),(R (R Z4055 u91 91) u107 107)⟩,⟨Z475,(R Z1840 u44 44),Z3546,Z4133⟩,⟨Z758,Z2058,Z3874,Z758⟩,⟨Z1076,(R Z2593 u122 122),Z3975,Z1076⟩⟩,⟨⟨Z179,Z1546,(R u127 Z3299 127),(R Z4072 u115 115)⟩,⟨Z505,Z1905,Z3619,Z4155⟩,⟨Z790,(R (R Z2196 u41 41) u59 59),Z3919,Z790⟩,⟨(R u85 Z1159 85),Z2661,(R Z3998 u107 107),(R u85 Z1159 85)⟩⟩,⟨⟨Z331,(R (R Z1632 u28 28) u64 64),Z3341,(R Z4090 u115 115)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1986 101),Z3716,(R (R Z588 u28 28) u44 44)⟩,⟨Z816,Z2343,Z3935,Z816⟩,⟨Z1225,Z2791,(R Z4021 u20 20),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1325 92),Z2797,(R Z4026 u20 20)⟩,⟨Z343,(R u37 (R u1 Z1672 1) 37),Z3372,Z4099⟩,⟨(R Z642 u5 5),(R u101 Z2000 101),Z3752,(R Z642 u5 5)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2382,Z3941,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1487 85),Z2888,(R Z4043 u115 115)⟩,⟨(R u65 Z434 65),Z1774,Z3491,Z4120⟩,⟨Z697,Z2046,Z3830,Z697⟩,⟨(R Z959 u20 20),(R (R Z2460 u44 44) u64 64),(R Z3958 u124 124),(R Z959 u20 20)⟩⟩,⟨⟨Z148,Z1532,Z3158,(R Z4060 u91 91)⟩,⟨Z491,Z1867,Z3577,(R Z4141 u115 115)⟩,⟨Z774,(R (R Z2139 u41 41) u44 44),(R Z3900 u20 20),Z774⟩,⟨(R u85 Z1110 85),(R (R Z2618 u49 49) u59 59),Z3983,(R u85 Z1110 85)⟩⟩,⟨⟨Z186,Z1559,Z3317,Z4077⟩,⟨Z518,(R u101 Z1934 101),Z3654,(R Z4162 u124 124)⟩,⟨Z796,(R (R Z2272 u107 107) u124 124),(R Z3924 u91 91),Z796⟩,⟨Z1191,Z2692,(R Z4004 u115 115),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2813,(R Z4030 u20 20)⟩,⟨Z353,Z1737,Z3417,Z4105⟩,⟨Z648,Z2019,Z3760,Z648⟩,⟨Z900,(R Z2406 u63 63),(R Z3945 u91 91),Z900⟩⟩,⟨⟨(R u65 Z68 65),Z1504,Z2911,(R Z4047 u124 124)⟩,⟨Z462,(R (R Z1815 u107 107) u115 115),Z3505,(R Z4125 u107 107)⟩,⟨(R Z719 u110 110),Z2050,Z3860,(R Z719 u110 110)⟩,⟨(R u85 Z1060 85),(R Z2484 u110 110),Z3966,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1539,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4065⟩,⟨Z497,(R u101 Z1889 101),Z3610,(R Z4145 u124 124)⟩,⟨Z780,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3904,Z780⟩,⟨Z1129,Z2648,Z3988,Z1129⟩⟩,⟨⟨Z285,(R u127 Z1589 127),Z3322,Z4082⟩,⟨Z528,(R u101 Z1941 101),Z3661,Z528⟩,⟨Z806,(R u37 Z2285 37),Z3928,Z806⟩,⟨Z1214,(R u101 (R u85 Z2736 85) 101),(R Z4012 u124 124),Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1432 92),(R u127 Z2852 127),Z4035⟩,⟨Z401,Z1754,Z3436,(R Z4111 u124 124)⟩,⟨(R Z665 u69 69),Z2028,Z3764,(R Z665 u69 69)⟩,⟨Z921,Z2417,Z3949,Z921⟩⟩,⟨⟨(R u1 Z91 1),Z1515,(R u58 (R u57 Z2950 57) 58),(R Z4052 u91 91)⟩,⟨Z471,Z1825,Z3522,(R Z4129 u107 107)⟩,⟨Z724,Z2054,Z3864,Z724⟩,⟨(R u85 Z1069 85),Z2541,(R Z3971 u107 107),(R u85 Z1069 85)⟩⟩,⟨⟨Z174,Z1543,(R u127 Z3293 127),(R Z4069 u107 107)⟩,⟨Z502,(R u101 Z1895 101),Z3616,(R (R Z4151 u115 115) u124 124)⟩,⟨Z787,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3912,Z787⟩,⟨(R u21 Z1143 21),Z2653,Z3995,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1606,Z3328,Z4087⟩,⟨Z543,(R u37 Z1969 37),Z3668,Z543⟩,⟨Z812,Z2333,Z3932,Z812⟩,⟨Z1220,Z2776,(R (R Z4018 u20 20) u91 91),Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1449 21),(R Z2880 u64 64),Z4039⟩,⟨Z405,Z1761,Z3452,Z4116⟩,⟨Z689,Z2042,Z3816,Z689⟩,⟨Z936,Z2435,(R Z3954 u115 115),Z936⟩⟩,⟨⟨(R u65 Z125 65),Z1525,(R u58 (R u57 Z2954 57) 58),(R Z4056 u91 91)⟩,⟨Z476,(R Z1843 u44 44),Z3563,(R Z4134 u115 115)⟩,⟨Z761,Z2060,Z3875,Z761⟩,⟨(R u21 Z1077 21),Z2604,Z3977,(R u21 Z1077 21)⟩⟩,⟨⟨Z180,Z1547,(R u127 Z3300 127),Z4073⟩,⟨Z506,(R u37 Z1907 37),Z3620,(R Z4156 u124 124)⟩,⟨Z792,Z2260,Z3920,Z792⟩,⟨(R u85 Z1168 85),Z2664,Z3999,(R u85 Z1168 85)⟩⟩,⟨⟨Z332,(R u92 Z1633 92),Z3351,Z4092⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1987 101),Z3721,(R (R Z590 u28 28) u44 44)⟩,⟨Z817,Z2344,Z3936,Z817⟩,⟨Z1226,Z2792,(R Z4022 u20 20),Z1226⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
