import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2526963 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (lf 1532077) (lf 14899929286) (lf 3457327)) (node (node (lf 112711552868493) (lf 131956831289446) (lf 112711552868493) (lf 112711552868493)) (lf 3557187603) (lf 53332690051105) (lf 3260781)) (node (lf 118209782210711) (lf 35738356146207) (lf 1957999) (lf 123155503644696)) (node (lf 35736342732825) (lf 4899528773) (lf 1711436585126035516) (lf 1335396))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 6241869907) (lf 3522875)) (node (node (lf 7674638256168252850312) (lf 17046683772) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 93696104730989123407855638) (lf 59930162274341) (lf 3408249)) (node (lf 1269787) (lf 140200686117023) (lf 1974385) (lf 10469531676)) (node (lf 123705863938193) (lf 1679437) (lf 141304358772929) (lf 12886278208))) (node (node (node (lf 79187223900077411688054791) (lf 876616) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819226791) (lf 14832853149) (lf 3227987)) (node (lf 10182728842672787832836) (lf 66524816023605) (lf 130857387475110) (lf 3383707)) (node (lf 51129237069837) (lf 141300197744817) (lf 1007735) (lf 10603626526)) (node (lf 55528894275589) (lf 100949364644900102929432590) (lf 3547567) (lf 548916))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 140202833862875) (lf 3342691)) (node (lf 30238650327047) (lf 68723839311917) (lf 893035) (lf 15771762704)) (node (lf 86441664369572614550798358) (lf 1630403) (lf 8523800663) (lf 1376419)) (node (lf 6715398561535624495238) (lf 62128917192721) (lf 3522845) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 12885884992) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 6510272585) (lf 3391797)) (node (node (lf 25840603766799) (lf 16108052592) (lf 25840603766799) (lf 25840603766799)) (lf 31339638579237) (lf 141302345474257) (lf 3342703)) (node (lf 1253401) (lf 69823216705567) (lf 69826572574767) (lf 15771828248)) (node (lf 35736342700049) (lf 745551) (lf 14093884496544902398014) (lf 1335403))) (node (node (node (lf 13221568645) (lf 16107044931) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 14832853147) (lf 3408193)) (node (lf 5570207763) (lf 104465886920854) (lf 13134568226422339960868) (lf 3506553)) (node (lf 10404369013426366930962) (lf 7084410014100092207262) (lf 13577312605488510992464) (lf 123155772080156)) (node (lf 123708011454617) (lf 100344827939109294114897932) (lf 141303352131776) (lf 14362673238))) (node (node (node (lf 13355786375) (lf 1015880) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 14832738461) (lf 3211609)) (node (lf 86321931657349) (lf 94905178124558541550665754) (lf 57731273498697) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 141300197630113) (lf 1007715) (lf 13087522846)) (node (lf 1368103) (lf 14027448463) (lf 3358995) (lf 15033172020))) (node (node (node (lf 92919001325701) (lf 15033368672) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766673) (lf 123710025162911) (lf 3457381)) (node (lf 87421443301523) (lf 68723570745373) (lf 1941739) (lf 85772107743256)) (node (lf 105014032031895) (lf 112163408068740) (lf 7986667575) (lf 12215148598)) (node (lf 97318121824393) (lf 123709085556881) (lf 3227941) (lf 12214689846)))) (node (node (node (node (lf 1204359) (lf 1597512) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 8120885273) (lf 3522869)) (node (node (lf 113810124972175) (lf 1925244) (lf 113810124972175) (lf 113810124972175)) (lf 11363464596172608782372) (lf 1153045214564941984) (lf 3457393)) (node (lf 88520954929301) (lf 69823216607263) (lf 110621361574202983892762670) (lf 139648178307096)) (node (lf 106113677910173) (lf 1794253) (lf 141304358756543) (lf 983075))) (node (node (node (lf 11074183301) (lf 1015875) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 68725987057755) (lf 3162443)) (node (lf 10403111059) (lf 104465886920854) (lf 108203214782563847118798886) (lf 3375485)) (node (lf 120407060603027) (lf 11806208975238779568176) (lf 141303419314353) (lf 15771861020)) (node (lf 303139) (lf 15906480325) (lf 3227907) (lf 1376363))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 69825498701855) (lf 3211615)) (node (lf 702645114753925252) (lf 35738222026805) (lf 66528037642341) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 1153027620231053472) (lf 811059) (lf 10604019742)) (node (lf 10847144907794593103878) (lf 14966972559) (lf 3293461) (lf 16107044916))) (node (node (node (lf 1155085) (lf 876644) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 140202699612375) (lf 3424615)) (node (lf 100615985504407) (lf 103916332482716) (lf 68727060930637) (lf 11275534360)) (node (lf 18144022470681) (lf 56630151012359) (lf 8389615707) (lf 1335363)) (node (lf 1044931881915957412) (lf 5839151123) (lf 3227943) (lf 12214829110)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 8120770585) (lf 3473719)) (node (node (lf 6493974569610265067656) (lf 16107143280) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363464596172608667668) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 87971199107220) (lf 106115691372719) (lf 140203773452495) (lf 11275567132)) (node (lf 123708011454623) (lf 1925327) (lf 1153061708313116862) (lf 17046683683))) (node (node (node (lf 2617319431) (lf 14362001480) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 12839366271999406604316) (lf 3293515)) (node (lf 29139004465171) (lf 35737953558553) (lf 131407143297191) (lf 3473789)) (node (lf 981886983952629915) (lf 11806208974138999439392) (lf 8892402629997261095088) (lf 139648446742556)) (node (lf 1351843) (lf 1695823) (lf 3326211) (lf 1376380))) (node (node (node (lf 40133852209159) (lf 14362280022) (lf 40133852209159) (lf 40133852209159)) (lf 11216124826914795126800) (lf 69825364418591) (lf 3408225)) (node (lf 30238247673863) (lf 68723570860061) (lf 13282160193960349040712) (lf 9664266256)) (node (lf 52229017165851) (lf 581699) (lf 8121147495) (lf 10604183582)) (node (lf 127005875314855) (lf 44535388905489) (lf 3490073) (lf 105565330604086))) (node (node (node (lf 95117487743109) (lf 1015908) (lf 95117487743109) (lf 95117487743109)) (lf 8855234388183685070992) (lf 140202699579551) (lf 3211625)) (node (lf 118209782161559) (lf 69823350956091) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 35736342749209) (lf 963883583311200390) (lf 68727732019293) (lf 14362001443)) (node (lf 1044931881915941000) (lf 14765555860) (lf 3244331) (lf 12885491776))))) (node (node (node (node (node (lf 155655) (lf 12885778496) (lf 155655) (lf 155655)) (lf 1925293) (lf 122060220711062) (lf 3178801)) (node (node (lf 112710479093893) (lf 15436021862) (lf 112710479093893) (lf 112710479093893)) (lf 3959873587) (lf 6510338081) (lf 3309933)) (node (lf 118209782145159) (lf 69823350956079) (lf 69826572574823) (lf 10201366552)) (node (lf 35736342732817) (lf 4899528713) (lf 2089087) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 6376087635) (lf 3211583)) (node (lf 7674638256168252833928) (lf 93696104703966975552176150) (lf 13134568226422340206660) (lf 3424633)) (node (lf 17044376608787) (lf 140200551866551) (lf 62129856946281) (lf 13087506460)) (node (lf 123708011454621) (lf 6241787981) (lf 141303419248833) (lf 1376323))) (node (node (node (lf 9597689991) (lf 1925192) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 15101305037) (lf 3277139)) (node (lf 86321931657363) (lf 66524279119897) (lf 1908841) (lf 3408255)) (node (lf 51131384569883) (lf 141300197744801) (lf 974947) (lf 100066161770526)) (node (lf 10773348923200854310916) (lf 14027448519) (lf 3383707) (lf 1597492))) (node (node (node (lf 92919001325703) (lf 15033262176) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 123710025195679) (lf 3375461)) (node (lf 47832447049751) (lf 68723839311901) (lf 909419) (lf 131951059927056)) (node (lf 86441664369572614550798350) (lf 1613893) (lf 8523800631) (lf 426019)) (node (lf 8486322024707362447522) (lf 132506252353743) (lf 3490079) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 12885917760) (lf 1204357) (lf 1204357)) (lf 1532067) (lf 8120967255) (lf 3424565)) (node (node (lf 43432789811215) (lf 983147) (lf 43432789811215) (lf 43432789811215)) (lf 31339638579221) (lf 141302345474209) (lf 3375473)) (node (lf 18143619768341) (lf 34638307647519) (lf 69826438291535) (lf 131951596797976)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 14093884496544365527102) (lf 1925283))) (node (node (node (lf 10000375941) (lf 16107724912) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 14967070875) (lf 3440961)) (node (lf 82814444134824463330082835) (lf 12752183462) (lf 1892455) (lf 3539321)) (node (lf 87421711769747) (lf 9371810785588751483038) (lf 13577312605488510992432) (lf 10469802012)) (node (lf 123708011454609) (lf 14027432133) (lf 3162371) (lf 15033761888))) (node (node (node (lf 10134610055) (lf 17046683720) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 1826911) (lf 3178845)) (node (lf 10537345173) (lf 12819341499) (lf 66528037642343) (lf 83572547584016)) (node (lf 85837127663781805736230924) (lf 869299194305052832) (lf 1007699) (lf 10603790366)) (node (lf 56628540203047) (lf 14966972615) (lf 3490067) (lf 819252))) (node (node (node (lf 92919001391241) (lf 15033401440) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607917) (lf 140202833862863) (lf 3539301)) (node (lf 100615582834835) (lf 106115557187741) (lf 1958123) (lf 86871619387416)) (node (lf 122606218043535) (lf 1630279) (lf 8121147497) (lf 12885426211)) (node (lf 128104984289447) (lf 132505178579089) (lf 3309861) (lf 15772074038)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 8120967241) (lf 3359031)) (node (node (lf 927837191354310790) (lf 17046683755) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363464596172608782356) (lf 1153045214564843680) (lf 3482023)) (node (lf 84122774184073) (lf 96111964126363120197550110) (lf 140203907735783) (lf 86871887822876)) (node (lf 123705863954589) (lf 1925325) (lf 140754603065566) (lf 1335416))) (node (node (node (lf 13221666949) (lf 1597564) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 68725718605853) (lf 3195211)) (node (lf 84672462880915) (lf 35737953558581) (lf 108203214755541699262988326) (lf 3391869)) (node (lf 120409073885339) (lf 11806208975238779568160) (lf 132506789224625) (lf 131951865233436)) (node (lf 319523) (lf 13758931085) (lf 3252619) (lf 1925288))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 69825364451415) (lf 3318163)) (node (lf 1237015) (lf 68723839311931) (lf 62129454227529) (lf 11275468816)) (node (lf 8117414157133615939732) (lf 1153027620096835744) (lf 679987) (lf 10604077086)) (node (lf 100617059377319) (lf 16040714383) (lf 3277079) (lf 983092))) (node (node (node (lf 24740957921293) (lf 1925220) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 122610245099679) (lf 3457383)) (node (lf 118208171548823) (lf 1564735) (lf 68727060930605) (lf 10200973336)) (node (lf 18144022470673) (lf 127008023109831) (lf 8389615675) (lf 1597603)) (node (lf 8560081976655523119240) (lf 6107586579) (lf 3309863) (lf 139650191573046)))) (node (node (node (node (lf 873787397950718084) (lf 819267) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1549291054145536024) (lf 3506487)) (node (node (lf 7674566190327676371080) (lf 139654083887216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 59930430972003) (lf 3539315)) (node (lf 84122707067016) (lf 106115691372703) (lf 8855513644349823500462) (lf 10469408796)) (node (lf 88521223381137) (lf 1794243) (lf 140203706269886) (lf 17046986878))) (node (node (node (lf 2617434119) (lf 15033172040) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 105181121531399715726917660) (lf 3342667)) (node (lf 29139004497941) (lf 66524816023607) (lf 130857454854342) (lf 3506557)) (node (lf 981886983952621714) (lf 106115691421873) (lf 9445818464107209818288) (lf 10603487262)) (node (lf 1368227) (lf 6376005711) (lf 3350935) (lf 17047027838))) (node (node (node (lf 40133852209157) (lf 14362312790) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 69825364353055) (lf 3490145)) (node (lf 47832447000599) (lf 35738221977645) (lf 132506789404841) (lf 117657408552976)) (node (lf 34636696870935) (lf 680003) (lf 8121147479) (lf 10604216350)) (node (lf 127004935774343) (lf 62128917192777) (lf 3522841) (lf 12214362166))) (node (node (node (lf 112709673787525) (lf 17046683748) (lf 112709673787525) (lf 112709673787525)) (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3260777)) (node (lf 118208171532435) (lf 35738356211759) (lf 132507057627309) (lf 13087473688)) (node (lf 35736342749201) (lf 1035941177349128326) (lf 1711436586065690716) (lf 14362632278)) (node (lf 368675) (lf 1761367) (lf 3260715) (lf 117660629778496))))) (node (node (node (node (node (lf 286739) (lf 15772155968) (lf 286739) (lf 286739)) (lf 1433763) (lf 14899929238) (lf 3326257)) (node (node (lf 918828891648401540) (lf 15436054630) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 12986944728738600452128) (lf 3211631)) (node (lf 6715326495144419672198) (lf 69823350956063) (lf 62129856897103) (lf 126454038577176)) (node (lf 53328528777233) (lf 5436416069) (lf 14093884496544902529118) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 1597547) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 6376087579) (lf 3350935)) (node (lf 1204243) (lf 93696104730988573316399126) (lf 13134568226422340206628) (lf 3449251)) (node (lf 32437673631771) (lf 140200551833775) (lf 62129856946225) (lf 10469572636)) (node (lf 106113677861009) (lf 6241755205) (lf 141304291786944) (lf 1597608))) (node (node (node (lf 10134560903) (lf 16107044936) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 15101304989) (lf 3359063)) (node (lf 10268876947) (lf 1531963) (lf 62129454243941) (lf 3441023)) (node (lf 51129505521685) (lf 106115557105825) (lf 974931) (lf 105563719991326)) (node (lf 95119098552453) (lf 14966989007) (lf 3522823) (lf 589876))) (node (node (node (lf 84122371432581) (lf 15772418144) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 123710025162959) (lf 3391845)) (node (lf 47832446984199) (lf 68723570810925) (lf 876643) (lf 9664659472)) (node (lf 86441664369572614550765582) (lf 55530505183301) (lf 7986798679) (lf 1335348)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 3522847) (lf 12214632502)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 8120885321) (lf 3473717)) (node (node (lf 87420906365063) (lf 1925240) (lf 87420906365063) (lf 87420906365063)) (lf 33538930286629) (lf 1153045214564942032) (lf 3408241)) (node (lf 2214797333) (lf 69823216672815) (lf 69826438291503) (lf 10201530392)) (node (lf 53330676293649) (lf 1695949) (lf 14093884494345342271550) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 983107) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 122060556427418) (lf 3522881)) (node (lf 10134659219) (lf 12752183446) (lf 61029808365607) (lf 3187075)) (node (lf 120407194837147) (lf 9371806279240076607646) (lf 13577312605488242360368) (lf 126454307012636)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 3187075) (lf 1376356))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 69825498701911) (lf 3277149)) (node (lf 10268876933) (lf 12685107355) (lf 62129454243913) (lf 85771570872336)) (node (lf 103914654638235) (lf 1153027620231151792) (lf 1007667) (lf 117658348077086)) (node (lf 56628540137479) (lf 16040714439) (lf 3522835) (lf 876596))) (node (node (node (lf 684626317392527492) (lf 139653010145376) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751733905) (lf 123710025097375) (lf 3359079)) (node (lf 118207768879251) (lf 106115557073053) (lf 1941613) (lf 10200834072)) (node (lf 8191210140627843072142) (lf 56630151028807) (lf 1693419988264484920) (lf 12886237248)) (node (lf 128104984289417) (lf 132506252353681) (lf 3162407) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 6510157849) (lf 3408183)) (node (node (lf 1187857) (lf 17047576702) (lf 1187857) (lf 1187857)) (lf 11363446580124630417428) (lf 1153045214430625952) (lf 3539313)) (node (lf 88520954929289) (lf 106115691405495) (lf 132507192058031) (lf 10469269532)) (node (lf 106113677910169) (lf 1695939) (lf 140754603065534) (lf 1015843))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 68725987057693) (lf 3244363)) (node (lf 1220629) (lf 31339772813337) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 837756402579759250) (lf 11806208975238779502624) (lf 9445818464107210014928) (lf 10469965852)) (node (lf 417827) (lf 15906611405) (lf 3260675) (lf 16107503728))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 69825364451359) (lf 3342687)) (node (lf 30238247673875) (lf 33539064504349) (lf 66527500738633) (lf 9664102416)) (node (lf 8117414157133615890572) (lf 1597507) (lf 13651140118577370775602) (lf 15771877406)) (node (lf 127005338443943) (lf 1712209) (lf 3408153) (lf 1015860))) (node (node (node (lf 42333143965709) (lf 16107044964) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 140202699612319) (lf 3539303)) (node (lf 100615582834823) (lf 35738356244535) (lf 68726792429645) (lf 100065759117336)) (node (lf 35736342749213) (lf 118211393151111) (lf 8523833435) (lf 589859)) (node (lf 1044928033423917192) (lf 12470404365078690807826) (lf 3162411) (lf 12885450816)))) (node (node (node (node (lf 1089541) (lf 1597540) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 1794139) (lf 3522871)) (node (node (lf 7674638247921714299016) (lf 1015928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638441930791) (lf 59930162520101) (lf 3252619)) (node (lf 87971199107208) (lf 140200686117047) (lf 9372026984762365821102) (lf 100066027552796)) (node (lf 106113677893785) (lf 1925339) (lf 141304358904033) (lf 1376308))) (node (node (node (lf 4764917767) (lf 819272) (lf 4764917767) (lf 4764917767)) (lf 91277957943850287122137102) (lf 15101305051) (lf 3391821)) (node (lf 29138736029701) (lf 66524279136281) (lf 130857454854310) (lf 3539325)) (node (lf 1286173) (lf 141300197744829) (lf 9445818464106941382832) (lf 10940039198)) (node (lf 1351717) (lf 6375989319) (lf 3416479) (lf 12214255668))) (node (node (node (lf 40133852274697) (lf 139652339056726) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 30238650327059) (lf 35738221977629) (lf 16108036326) (lf 123154966773776)) (node (lf 52228882915351) (lf 811075) (lf 8121147447) (lf 139648580960286)) (node (lf 127005875364007) (lf 53331750363153) (lf 3293467) (lf 13087719478))) (node (node (node (lf 95118293082253) (lf 15435915366) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 9371950412022486253726) (lf 3178861)) (node (lf 118209782145171) (lf 35738356211743) (lf 131957302051020) (lf 10201137176)) (node (lf 53328528793617) (lf 1035945575395639430) (lf 1711436586065690684) (lf 15033172003)) (node (lf 10994736881380318609442) (lf 103367511432038389123694614) (lf 3309867) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954281152576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 14430027926) (lf 3375413)) (node (node (lf 17043571204103) (lf 139653412798566) (lf 17043571204103) (lf 17043571204103)) (lf 33538930286643) (lf 123710025113761) (lf 3285391)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 69826572574799) (lf 10201423896)) (node (lf 53330676293661) (lf 4899512329) (lf 14093884496544902529086) (lf 1925155))) (node (node (node (lf 11074084997) (lf 1925315) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 14967087323) (lf 3375425)) (node (lf 1543675923) (lf 105015642742935) (lf 13134550210374361710628) (lf 3473785)) (node (lf 50029859676187) (lf 140200551833759) (lf 62129856913457) (lf 117658213859356)) (node (lf 123705863905425) (lf 7315628109) (lf 141304291655872) (lf 1376328))) (node (node (node (lf 11208302727) (lf 983112) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 123709890863261) (lf 3178841)) (node (lf 10537312403) (lf 4228358203) (lf 66527500755045) (lf 3473791)) (node (lf 51131384602653) (lf 141300197728433) (lf 974899) (lf 10603749406)) (node (lf 94569074278532) (lf 16040730831) (lf 3522833) (lf 14362001460))) (node (node (node (lf 92918464454789) (lf 131956428636256) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 140202833862871) (lf 3424613)) (node (lf 84023517438318590189256710) (lf 68723570810909) (lf 1007723) (lf 9664692240)) (node (lf 88521357615255) (lf 13758931077) (lf 7986798647) (lf 12214255651)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 3178789) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 589891) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 5839069209) (lf 3506485)) (node (node (lf 113809185431687) (lf 1015915) (lf 113809185431687) (lf 113809185431687)) (lf 33538661720085) (lf 1013431976714698912) (lf 3441009)) (node (lf 84626873552489231146975240) (lf 69823216672799) (lf 110620845065368920025317422) (lf 10201563160)) (node (lf 88521357631641) (lf 1679555) (lf 115457101795695841518534718) (lf 16107462768))) (node (node (node (lf 13221601413) (lf 1597560) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 1810525) (lf 3547567)) (node (lf 10403094675) (lf 12282282134) (lf 108203214782563847118798918) (lf 3219847)) (node (lf 102814874558611) (lf 1581121) (lf 13577312604388730732592) (lf 10469859356)) (node (lf 1335331) (lf 15906513101) (lf 3195139) (lf 15436415078))) (node (node (node (lf 13355835527) (lf 14362116182) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 69825498701903) (lf 3342685)) (node (lf 10537312389) (lf 1548349) (lf 66527500755017) (lf 86871082516496)) (node (lf 103914386186381) (lf 1153027620231151776) (lf 811091) (lf 123155906297886)) (node (lf 10846928735012479320070) (lf 13893165199) (lf 3178773) (lf 1925172))) (node (node (node (lf 756683911430455428) (lf 15435874404) (lf 756683911430455428) (lf 756683911430455428)) (lf 132504104607913) (lf 140202833862815) (lf 3408231)) (node (lf 87421443301511) (lf 105565801365676) (lf 68727060930661) (lf 10939990040)) (node (lf 1318945) (lf 56629748359175) (lf 8523849851) (lf 1597475)) (node (lf 792726454291169416) (lf 1080978823360118928) (lf 3211559) (lf 12214796342)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 8120967193) (lf 3424567)) (node (node (lf 82208726765350394861289480) (lf 16107110512) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11363464594523139899412) (lf 6913040483) (lf 3359091)) (node (lf 720660063086346376) (lf 140200686117051) (lf 140203907735759) (lf 10940022812)) (node (lf 123705863954585) (lf 1794255) (lf 140754602934462) (lf 1335420))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 68725718491165) (lf 3260747)) (node (lf 29138736029715) (lf 66524279136309) (lf 131407277777095) (lf 3441021)) (node (lf 981871590655615122) (lf 11806208975238511067168) (lf 9445818464107210014896) (lf 10469998620)) (node (lf 811043) (lf 8707854109071898083468) (lf 3293443) (lf 1376376))) (node (node (node (lf 40133315338247) (lf 131955757547606) (lf 40133315338247) (lf 40133315338247)) (lf 11215908654132681342992) (lf 69825364418639) (lf 3375457)) (node (lf 30238650343447) (lf 68723570860085) (lf 66528037642313) (lf 13087408144)) (node (lf 1302559) (lf 565315) (lf 8523817079) (lf 131951999451166)) (node (lf 100616656707719) (lf 62127843418185) (lf 3424537) (lf 17046683700))) (node (node (node (lf 86321394720901) (lf 983140) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497320616) (lf 140202699579599) (lf 3178857)) (node (lf 118207768879239) (lf 35738356244511) (lf 68726792429613) (lf 105563317338136)) (node (lf 53328528793629) (lf 127008023044231) (lf 8523833403) (lf 1335368)) (node (lf 1044931881915957384) (lf 1810629) (lf 3195179) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 6376104027) (lf 3391803)) (node (node (lf 7674638256168252850316) (lf 17046683768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93696104730989123407855654) (lf 59930430971941) (lf 3375481)) (node (lf 87971199090824) (lf 140200686117039) (lf 9372022478413690945710) (lf 105563585773596)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 141304358904001) (lf 12215189558))) (node (node (node (lf 4765048839) (lf 15435874376) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 123709890977949) (lf 3440975)) (node (lf 29139004465157) (lf 35737953542169) (lf 127558852591782) (lf 3359103)) (node (lf 51129237069845) (lf 106115691323553) (lf 9445818463007429755056) (lf 11275583518)) (node (lf 55528894341157) (lf 7449862223) (lf 3514795) (lf 12885426228))) (node (node (node (lf 84122371432583) (lf 15033204832) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783057) (lf 123710025195735) (lf 3195235)) (node (lf 47832446984211) (lf 68723839311925) (lf 1925227) (lf 9664495632)) (node (lf 86440483642843358226989070) (lf 1614019) (lf 8523800679) (lf 1376291)) (node (lf 127005875298439) (lf 62127843385361) (lf 3490077) (lf 12214403126))) (node (node (node (lf 112710479126669) (lf 15772467302) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 1843297) (lf 3244397)) (node (lf 118208171532423) (lf 69823350956087) (lf 130307833036972) (lf 117657945423896)) (node (lf 53330676293663) (lf 44535120453701) (lf 1711436586065559612) (lf 15033720928)) (node (lf 1433773) (lf 122609976533143) (lf 3326251) (lf 12885721152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e0ba82fd0665 0xc3c452c56f0b11 0xc7c10748a78ac6 0x152c2c44317862e) (w 0x1ad433248a98a8a 0x2161d980848ccb 0x1912455c4770801 0x154415146458d82)) (q (w 0x1b0430948ad8966 0x22c622888a6915f 0x1964459c6b50d65 0x16b42f381c28cb3) (w 0x161a45ac0070b56 0xb3409d48b78a06 0xa8209dc15102aa 0x22ee07188b984fa))) (q (q (w 0x1afa45ec0f30809 0x230635888bf8d82 0x158422c857f0b12 0x3bc00d48c38ade) (w 0x22cc34648c581d2 0xa4a463c5290af6 0x65c08e48c98176 0x23360ca811c9197)) (q (w 0x1a7a467c497095d 0x18a2468c6bf0d82 0x1abc31948d38d6a 0x1a06343868091ab) (w 0x235e0d481950e9d 0x1a5c2aa48d9823a 0x168424846978b86 0x23760cc846f11b7)))) (q (q (q (w 0x14b2305c6a50c15 0x23643fe48df8996 0x6a40cb874491b3 0x181a46cc11d11b2) (w 0x238e14f88e1915e 0xaa2472c5130b29 0xadc14a48e7864e 0x23ae314833491d3)) (q (w 0x182232dc65d0cb5 0x196c24248ed91a6 0x23c62b7858491df 0x161a479c4690809) (w 0xbfc2c448f58ade 0x23e6360862691ef 0x83a47dc8af0c4d 0x8d414f48fd84c6))) (q (q (w 0x9f447442358472 0x23a617983368473 0x177a47fc6c10d15 0x194c31c45bf8b7e) (w 0x177e0fe838b0bfa 0x17fa480c1d7055d 0x8e22ffc1fd0b76 0x1a82471c2b711c6)) (q (w 0x238a481c6090d6a 0xaa2471c27d0aba 0x158444f490583ae 0x22f623c88bc920f) (w 0x1822484c18f022d 0x20bc00d490b8d6a 0x1344381482f8f26 0x83a487c70b121b))))) (q (q (q (q (w 0x23e435f49118646 0x1efa489c33711f3 0x1fea48ac7c90352 0x1ff248bc84d0352) (w 0x1d3a48cc19f033a 0x1a8a48dc19f031e 0x247e315891d8d4a 0x248e19b89218ada)) (q (w 0x100a492c19f022d 0x1b04336492788d2 0x17f62fe81fc8cdb 0x24a60cb846f0925) (w 0xcb247fc8ff0d7d 0x147a495c2cb0482 0x4c4216492d879a 0x24be13783508263))) (q (q (w 0x1d2639e87490035 0x24c607980f701da 0x1dec40a88c50e99 0xabc3b448c59262) (w 0xdcc41c49318376 0x24d647d83329267 0x1ada305c60b0d6d 0x182c2bf49378d4a)) (q (w 0x24ee21a857e9273 0x1ac249ec8c10af9 0x158c2bf829f115e 0xa7a49fc56f05fe) (w 0x189c199494185fe 0xbfc49a829e9287 0x234c35949358ac6 0x47a4a2c33311a7)))) (q (q (q (w 0x5fc37549478192 0xe2c46a86849293 0x185a4a6c50f1297 0xa7c30bc6c50d4a) (w 0x1a742d8494f8b12 0x15fa4a8c0070bf2 0xa424a9c5bd0d66 0x1524252495584fa)) (q (w 0x256613e829e92af 0x25762b1895b8566 0x15ea2dcc5bb0b71 0xbfc4ae45bb8ade) (w 0x257e2b7857e92bb 0x1fb24b0c315069d 0x15fa4b1c7e509de 0x23b41994965928a))) (q (q (w 0x14d24b4c29312cf 0x22ea10fc53d043e 0x87c27f48bb8ad2 0x234c2be421f8a6a) (w 0x25ae16f83390a6b 0xce24b6c4f30af9 0x14942be496f8496 0x176e2e085da92e3)) (q (w 0x16c62d985b1000d 0x16ce41e84ef1089 0x250230ec5c10c39 0x170430849738572) (w 0x25464a881fc8b83 0xa7a2fcc5f903f9 0x7643ef49758aa2 0x152425149778f4e)))))) (q (q (q (q (q (w 0x18d631a838a92f3 0x1a424bdc8d30b01 0x4b421646918d26 0x25ca23ac47512fb) (w 0xf8436c49738ac6 0x1dc0aa497f87b6 0x260e2a685889303 0x16ae2d685ab000d)) (q (w 0x166a2d6c6a50bad 0x184c15145d7864e 0x112c20245c38b86 0x1f404f461381a6) (w 0xa4c2a6857e930b 0x16f430486b3130f 0x182609580b28b7b 0x261a359c54d0525))) (q (q (w 0x26a4c3c6bb0c1e 0x5bc08f409b80ca 0x262e0c781189313 0xa424c6c2fd12b5) (w 0x13bc2bd498f92ce 0x13cc172857c9323 0xe2c46a86509327 0x26e03b809a8ca3)) (q (w 0x1c7a46ac2550669 0x11a4247499585ce 0x128c1b183f8932f 0x123a4ccc549085e) (w 0x60419c499b8786 0x150c251499d85c6 0x26863608662933f 0x268e22c83050b11)))) (q (q (q (w 0x269614a85510949 0x18bc35286110cce 0x14da308c6bd0d6e 0x24a4d3c53d075e) (w 0x140c2c242438486 0x49409385de9353 0x1afe4d086be9357 0x26862c288ff0a59)) (q (w 0x199a4d6c6a50d89 0x26c62be89af926e 0xbc24d9c4650801 0x101a4dac3510346) (w 0x3f441749b781fa 0xc7423385969373 0xbac176820e9377 0xbb6237859685d7))) (q (q (w 0x26f60298055055d 0x26fe285850d0bbd 0x229a4e0c0470239 0xc6417549c388b2) (w 0x25824e2c35106a6 0x9ac130820f05d6 0x15242574961938a 0x199e3528666938f)) (q (w 0x124a4d6c9ad0ce1 0x15bc4d049c98896 0x19ce34986729343 0x124a4e5c3e30925) (w 0x3e449849cd88d2 0xf8c23284929263 0x117c21f8490939f 0x274e04489aa93a3))))) (q (q (q (q (w 0x48c043808912a1 0x5cc0b08165024a 0x275e277857c93ab 0x462334c6930cd1) (w 0xfe24ecc11d004a 0x9ac10749db885e 0xd3c1a983150632 0x7760ee82aa93bb)) (q (w 0x15fc351c9370d45 0x277e2d18536926f 0xaaa4f0c315041d 0x16844dd49e3863a) (w 0x16e62dc80069377 0x5240a580731355 0xbcc1a749e582e6 0xc1446149e7859e))) (q (q (w 0x2446192891093d3 0xaaa4f5c5010b29 0x13b429d49ed848a 0x27c624b84b093df) (w 0xaa24f9c4670809 0x166a4fac1c905e6 0x18bc31649f78a02 0xcd636483350c5b)) (q (w 0x14ba4fcc2f30555 0xfb405149fb87be 0x103e207884693fb 0x24c2338c6a50ce1) (w 0x81c17846a58536 0xcd44d149ff83fe 0xcd62b083050ade 0x22922f2c62f0bc9)))) (q (q (q (w 0x156c483493d927a 0x268e2b789a2920f 0x244e4d183051225 0x212500c4591149) (w 0x1341214085805e 0x78e0dd81e2809b 0x146a121c4eb0a3d 0xd841bd451b89d6)) (q (w 0xde61b0837886f7 0x7821b4c35f06d1 0x6ec0f341e18376 0x7960dd81e483cf) (w 0x14721bec36106f9 0x13a427e451d89d6 0x13fe27484fe89fb 0x24b20e3c1b9038d))) (q (q (w 0x138427c451f89d6 0x73e0d981ce89f3 0xfd20e8c1b303a1 0x138c28843f586b6) (w 0x143e271850e8a23 0x70a24cc4e50931 0x66c04d41c38362 0x13962af88b68137)) (q (w 0x23da496c5570b11 0x158c4a048f78ac6 0x268e2b089a29283 0x253a500c5611401) (w 0x1584489494f8ac6 0x26fe27189be9227 0x1a45ac1b11169 0x16bc00345b78b6e))))))) (q (q (q (q (q (q (w 0x1e2da80068b5f 0x2aa020c5c50081 0x172c05545b58b92 0x2ae2e680aa8b8b) (w 0x7f22e4c5f503f9 0x17ec0fe45cb8bee 0x8f6300823c83fb 0xb222e6c61f0591)) (q (w 0x18c41c542c98c42 0x17de319838a8beb 0xe2a2fdc6370715 0x18ec1c546018c72) (w 0xea631e83a88717 0xfd21e0c63f0781 0x190c1fa461f8c82 0x1886330849887eb))) (q (q (w 0x155224cc65f0931 0x1a6c2aa46318d32 0x16d636085b48aab 0xea22e6c6b50b99) (w 0x1ad431843a98d6a 0x8f6349823c8c63 0x178a2ecc65d0bb1 0x19742e245e38cba)) (q (w 0x178631785e08b8b 0x1022e3c62f0b8d 0x18bc05540418c5e 0xb2631782c88157) (w 0x17222f6c6ad0bd9 0x1ab42fa45c98d5a 0x16be35785ae8beb 0x17da2e5c6af0b95)))) (q (q (q (w 0x1abc24c45f78d5e 0x17a634e85e88933 0x187a2f8c69d0be1 0x1a1c33d461f8d3a) (w 0x1e34380068c5f 0x17ea0fec68703f9 0x194c2e845fb8d0e 0x177632985dc8ba3)) (q (w 0x18022dbc6530b6d 0x189430246018ca6 0x1896413801a8c0b 0x6a1cac3950035) (w 0x1dbc00d435f86be 0x18de412801a8c67 0x6a1aac3550035 0xe3c00d436186c2))) (q (q (w 0xe6e1cd801a871f 0x6a31cc7a50035 0x204400d463b903a 0x18fe3fb801a8c7b) (w 0x6a320c8330035 0x20ac00d4643906e 0x197640a801a8ca7 0x6a32fc7dd0035)) (q (w 0x1bec00d46619042 0x1a1e40c801a8cf7 0x6a349c7c30035 0x1c8c00d46998dae) (w 0x6600c839e8037 0xe7a34dc773073d 0x541cf400f801e 0xe7e3c5869a802b))))) (q (q (q (q (w 0x18ca312c78b0c49 0x1e2431b4633835e 0xd563b883548c6f 0x1262310c1b70c41) (w 0x1d8431c4499836e 0x18ee3c0863a8c73 0x18fa34dc7770c79 0x1e5c320463f8eda)) (q (w 0x190e3cd86428c83 0x1972329c78f0ca5 0x1da432f465d8ef6 0x19863c286608cbf) (w 0x1a1a33dc6ef0cf5 0x1d9434946878efe 0x1a6636886988d27 0xce200dc7170035))) (q (q (w 0xc14491469d9242 0xb7416f87368d5b 0xa0413f89508d5f 0x5400c882e8d6b) (w 0x20ba360c88d001e 0xa82368c0f501d6 0xa8236bc2fd01c6 0x270c15b86c90c3a)) (q (w 0x156c071827d061e 0xc3c15b88ba8df7 0x15b448182928e2f 0xab2391c2b704fa) (w 0x247c19947619222 0xb0416e869c8ed3 0x1da63b4856c8edf 0x33431c4773860a)))) (q (q (q (w 0x13bc4fd47a5818a 0xb043de47c384aa 0x144c29b47dd8576 0xf641d4453789b6) (w 0x13d421b836500ea 0xc1417e87f28753 0x1fde12a892287b3 0x204615d89211145)) (q (w 0x20563f284d10fd9 0x206642584d510f5 0x20763a884d50e95 0x208626884d71079) (w 0x20963f284d50fbd 0x209e43c84d11131 0x20ae16f82e30e35 0x11ac419c3e30919))) (q (q (w 0x1d2c17e87de906f 0x1f1426a87ca9207 0x21e426a8848923f 0xa0409185b49247) (w 0x16044cc89d68b6b 0x13bc34686651166 0x274c0b249518f86 0x26660b2808b02c2)) (q (w 0xd424e9c1d90979 0x9a44f049fb863e 0x27861a9834f04be 0x22cc25285490af5) (w 0x97c1074a038cca 0x3542d8425f84d2 0x281e07d80b2940b 0x1b02504c2850541)))))) (q (q (q (q (q (w 0x4042024a0b88e2 0x5400c863e941b 0x34c2024a0f801e 0x284e28184ae9423) (w 0xc242c44a15892e 0x36606c8a04942f 0x128a502c1030c85 0x206c4188a1989de)) (q (w 0x223a50dc35706ba 0x287627084e70afa 0xda250fc56f13ad 0x15fa510c3b3005e) (w 0x3fc4174a238ae6 0x40c4dc4a2581f6 0x8bc11885869373 0x28a61698a22944f))) (q (q (w 0x27c201ec03d0965 0x1a9a515c231045a 0xec01e4a2d8cd2 0x28be289853c807b) (w 0x1a5a518c2f90665 0x15f224ec579093a 0xbdc199457992f2 0x144c2d4497985a6)) (q (w 0xac22d4c5970b36 0x112c2014a338202 0x283e4028a0e946b 0xcda51ac36b1469) (w 0x15dc2c34a378602 0x180434184f89473 0x28c61698a308d07 0x6400780150cb9)))) (q (q (q (w 0x157c2874a3b90aa 0x101251ec5890b16 0x15dc51e4a3f9372 0x17dc2ef868505f2) (w 0x16342a0858a85f3 0x163619b88f90b17 0x22fc150854d11ed 0xc5c2ca4a3d915e)) (q (w 0x1622520c59f04d6 0x26bc2514a43917e 0x29161b58402935f 0xbfc4a2c94512bd) (w 0x292630e8674948f 0x259621a82e312c9 0x161a29ac5350665 0x11e43a54a4b8ac6))) (q (q (w 0x16b40874a4d9096 0x9ac130820e8b5b 0x189c45782a084d7 0x28f62b18a3c949f) (w 0xb84279897b0671 0x28f617f8a3c92f7 0x166a10fc517043d 0x93451b4a518652)) (q (w 0xd9427a84a2946f 0x105c20a884686cb 0x35c17e82a0882b 0x29561d8836894a7) (w 0x159c17d81cb053d 0x29660e682a294af 0x12ca52dc3ab0d81 0x10021b8c371039a))))) (q (q (q (q (w 0x159c1b84a5d88e2 0x297e16f857c86e3 0x12dc530c3cd06f5 0xf2c1ff837894c7) (w 0x196c3544a6580a6 0x299e066811e8d53 0x231e281856f118d 0x462534c6310d85)) (q (w 0x12c0494a6b818a 0x10343d4404b87a2 0x101c02487a487a3 0x29b607c8119023a) (w 0x6a43d082c10f39 0x13bc2bc4a6f8f6e 0x29ce07c811894e3 0x1e72520c5131481))) (q (q (w 0xdea53ac79f056e 0x101c2328a778092 0x3cc4794a79880a 0x29f61e887a694f7) (w 0x29b453a4a7f8f6e 0x29b653787b714fe 0x29c232cc6590909 0x26bc2c04a6f85be)) (q (w 0x1e9a4d7c2df09de 0x3e42024a718826 0x15bc4a986c294eb 0x10d417388a512a7) (w 0x2a0653887b694ff 0x101a536ca6d0f56 0xf842974a8381f2 0x2a1e1e5837a950b)))) (q (q (q (w 0x12ba544c407080a 0x162a1b6c50506da 0x22943dc45058a06 0x2a3607b811c9517) (w 0x2a3e08c8045023d 0x2a463d784cb0f69 0x27b2549c4d70f69 0x157c4d44247848e)) (q (w 0x27b624b8a189353 0x26a447fc8ff0a51 0x10643d34a198a06 0xb0c3db4a958f6e) (w 0x29b63ce8a6d0de2 0x129254bc103080d 0x20c254cc497098a 0x12442d088350ade))) (q (q (w 0x2a7603489469537 0x161a057c0af06a9 0x1b0c358833112e2 0xb7c31886970c52) (w 0xd741ad827d0566 0x2ba4b8c2ff0ade 0x104c40740af819a 0x13443318a1a953f)) (q (w 0x1f0413e881b0d2e 0x124454d85a31052 0x6a42ae835d06b6 0x10a42158a9f102e) (w 0x203a50dc7db105a 0x1be44168a9b8832 0x28b42514a1b9436 0xd5c2688a2d8ada)))))))) (q (q (q (q (q (q (q (w 0x2844409435786ba 0x284617e86d70542 0x250a1abc4ef06ad 0x20d42b782ff0d2e) (w 0x123c246816f0b3a 0xb7c13e835d06b6 0x1d1c30e8a109287 0x1be42b68a7b0d56)) (q (w 0x103420c84d51026 0xaec2ae881b101e 0x1f6c215827d105a 0x286e3e08a1b0fea) (w 0x286c550ca9f102d 0x144c2c94a1b905a 0x15bc23388349547 0x1a8430e86311422))) (q (q (w 0x203c26a856d0d56 0x29ec418881b0e8e 0xd741ad87c104fa 0x266a552c2bb0aba) (w 0x20c09d499b88ca 0x67c0cb81368107 0x2a9e206880e8277 0x2a965528aa99026)) (q (w 0x2a82555c0690f45 0x2a963ed87f5154a 0x2ab600c800f06a9 0x10344094aaf87c6) (w 0x2ace1ab881a9563 0x2a8255ac1950231 0x2ade05881190352 0x4da555caab023d)))) (q (q (q (w 0xd54555819d032a 0x286c55280af156e 0x286e350856c815f 0x2aba552c56f0c62) (w 0xd5c4144aab87ce 0x2a6c37c4aaf8b46 0x124a057c0af156f 0x17043354ab987ca)) (q (w 0x10141e584069577 0x2afe15a82a0957b 0x47a560c27d01ae 0x9c40514ac38052) (w 0x2b1e1b988aa958b 0x462564ca4f0665 0x14042574acb816a 0x2aae4118aaa959b))) (q (q (w 0x12ba567c56f11ed 0xd6428184e5135a 0xc3c5604ad186ba 0x2be057882c95a7) (w 0x2b5620080530809 0x186a56bc3750805 0x14420345e38bc6 0x2b660c984908c37)) (q (w 0x2b6e13e82b30525 0xa4a56ec06303ed 0xb9c1494adf85ba 0x2a7e54f882c95c3) (w 0x20b2571c0630f45 0x11a409b4ae5954e 0x178c15041378856 0x2b9440945e382c2))))) (q (q (q (q (w 0x2ac2215c42b15aa 0x9f41494ab181ee 0x4dc1f3848e95cb 0x2b4406584431052) (w 0x207c08b8015099e 0x101c1bb804906ea 0x27cc41a856f05fe 0x1574411840d1026)) (q (w 0x1be455880110276 0x20c4215880f1536 0x205c3ed80af105a 0x2a344094011953e) (w 0x203c57181a9081a 0x205c00887f5156e 0x4641680af153e 0x2aaa057c1790665))) (q (q (w 0x119c2464137802a 0xdd600a8aac8277 0xeb41f18823026d 0xdd64118374826f) (w 0x2b5a215c69f0ad9 0x11941ba4a9b81ee 0x11842164aab88be 0xf141e38598955b)) (q (w 0x20c415b8ab29563 0xdcc4d94ab38aba 0x103440f88131367 0x10f41ba880f099e) (w 0xd6c5524ab78886 0x11942c94aa586ba 0x1d1c40887f495a3 0x104437c89290352)))) (q (q (q (w 0x2b4423584931026 0x2a9441a859d0a2e 0xb9c5598829156e 0x110c41883750e42) (w 0x9f42ae843d088a 0x2acc4144aa5856e 0x4de552843d026e 0x203c20684011025)) (q (w 0x2842552c3c50786 0xb744518627115e 0x65c39087f50e8e 0x1194247819f0352) (w 0x106420686f91026 0x2a9415b827d0aba 0x28463e0880f026e 0xd6c2b78a69114d))) (q (q (w 0x20d4418855d06ba 0x204c23484670e8e 0x1f0413e844b154e 0x2abc3fa4a698fb6) (w 0x20a41f38943091a 0x206c15b855d06ae 0x2844534842d06ea 0x443ed87c1026e)) (q (w 0x6a424940119062 0xd5e2b18970826f 0xa821bac2e112d9 0x3141aa47db85fe) (w 0x46008882c86ab 0xd5240dc2df0521 0x1fc0514355819a 0x61c199483187d6)))))) (q (q (q (q (q (w 0x25b618788c49287 0x4641680111541 0x46a4b8c37b0801 0x76453c4a11819a) (w 0x29a600880f9055e 0xd52552c40d1059 0x2aac22183f9137a 0x204c07c8405080e)) (q (w 0x205c008880f154a 0x7641574817953e 0xa4019811a953f 0x69c534806e8067) (w 0x3e4019811b0232 0xd561aa8011102e 0x207c2ab84cf0ee5 0x27cc1bb8835101e))) (q (q (w 0x1c8416082dd152e 0x6a40cf87470fea 0x1f0408e88cb02de 0x2a0a390c01101f2) (w 0xd5439087478092 0xd565508aa90022 0x20b2390c39108f5 0x694037435586aa)) (q (w 0xcc08d81190e8e 0x1be171869c8067 0x284a3fac4670b25 0x87a1acc35d06b2) (w 0x87e2ce838d07c6 0xe2a40bc25b11f9 0xdb240fc3a7083e 0x5fc367436d899a)))) (q (q (q (w 0x62c4a4418d831a 0x5400c867a8317 0x220241ac709001e 0x207a47ec4cf09ae) (w 0xa4c2be80210b72 0x7ba4a4c2910afe 0x7ba011c02d0046 0x284e018802d804a)) (q (w 0x242235ac6b50525 0xb9c49d490981de 0x8642c0493b8ade 0x9241e9851a94d3) (w 0xb9453482908a37 0xbba534c8b31216 0x206a103c1ff040e 0x259c40dc1b1036a))) (q (q (w 0x1dd24b3c76305be 0x140c2584aa1881a 0x24060818900954b 0x1bb4553c4190ee9) (w 0xb8c0ba87689553 0x2abe20987749557 0x1e42553caa70f21 0x280c3504aa19542)) (q (w 0x2ace0ba83329407 0x2ade1f681a70141 0x10aa568c7470239 0x13543ba442b915e) (w 0x1e3426b877495af 0x5400c863295c7 0x2abc3be4ae7801e 0x2abe557879095d3))))) (q (q (q (q (w 0xd42575c44b1351 0x6cc5524aed8352 0x1a43194aa5836e 0x280c2b64aef81da) (w 0xb9c38a4a0389de 0x6d405a80cb052e 0x206a578c7630362 0x46240dc7630582)) (q (w 0xf1424a4af381a6 0x2bde182833295eb 0x2be606680c50c65 0x2bee1e581d906f5) (w 0x47a4c5c0f31315 0x1e1c5734afd80d2 0x1d9c2ae82a28f0f 0x6d40d980d301f2))) (q (q (w 0x2b9e3c88aa10ef2 0x1cea57fc0f9153d 0x29d43bc4b0194f6 0xfb42494b039542) (w 0x2b5c27c4b05834e 0xe9c21083f50d02 0x257c2b6857d0d2e 0x140da85570ade)) (q (w 0x148455081fb036e 0x181c3b182df0582 0x170435e890b0d42 0x163ca87911036) (w 0x10644f98ae70dd9 0x1de400287990eea 0x22bc3b182c11542 0x1e543c8881b0c0e)))) (q (q (q (w 0x462002caaf0efa 0xb9c38a81a315ce 0xfe20dbc7630f2a 0x1e1a0fdc1551442) (w 0x1e1a340c443087a 0x124424a845f07ce 0x1a045508779139e 0x1df45508779139e)) (q (w 0x6a45544681955e 0x1e44557877d0d02 0x15b2002c0050ed6 0x163c8800515c6) (w 0x1e64340c0f913e5 0x1de42ae85570ece 0x1daa38ac7911542 0x206c1488af1036e))) (q (q (w 0x14355861d0b82 0x1e440d881b50e2a 0x2abc3be87950ec6 0xe3a002c7911552) (w 0x4743c380c50e8e 0x2764232845f0232 0x1bb407c8b030352 0xb0416187670ed6)) (q (w 0x1d8c0d78005056e 0x1df43c88aa10ef2 0xb3c0fd4005955e 0x6de40d8794835f) (w 0x26b44d447158ed6 0x112c2658aa50f0f 0x1e3457f8b030f06 0x1e442ab8aa10ef2))))))) (q (q (q (q (q (q (w 0x2ba23c6c7950ade 0x1e44002878d0b46 0x2bba3c6c7911552 0x1de408c811f01ee) (w 0xc3c580481b9542 0x6a440d80b511c6 0x6c40d98aa70dda 0x1e343b38aa10ef2)) (q (w 0x1df23c6c7630f22 0x1e363c6877d955e 0x2b9c30a890b036d 0x206e3c887630582) (w 0x6de3c88607036d 0xaba471c78d0ed6 0x18cc4db840515f6 0x1d9c08d874700d2))) (q (q (w 0x206c47188af1282 0x2a843bc81b50366 0x1d8c3c6876b0582 0xc1439d46338f22) (w 0x1e542d388a508d2 0x1445f84050896 0x1e442ab876b0b06 0x1e522d3caa10ef2)) (q (w 0x1cec182817912ce 0x169c4b987670202 0x18cc37681b7115e 0x1de40da81b3016a) (w 0x1e343b582c11542 0x1e0a0dbc7910ec6 0x1de41bb8775099e 0x101c57c87911542)))) (q (q (q (w 0x155c48586a10ada 0x18cc40d8aa10ef2 0x6dc14a8aa70dda 0x1dac16081b50362) (w 0x6c63c887630f1a 0x3e420285910559 0x2a843bc8aa70dda 0x6de0d88799000a)) (q (w 0x143c885a10e29 0x34c2e18606800b 0x15743be89f3000a 0x1e640db8767056e) (w 0x1d8c0da81b30362 0x1d7c3c88aa10ef2 0x6c61aa86f8800b 0x12620d9c35d0c41))) (q (q (w 0x5ac02541b586ba 0x6de2ce88368097 0x207a1aac55f06b1 0x2e42da435989c2) (w 0x16462628a148933 0x1f0a2d3c5690dad 0xae452945b589a6 0x170e0bd8a368573)) (q (w 0x1c8a10fc399043d 0x61c4b246218aba 0x1b5e2ab87728c67 0x1ab2376c55d1021) (w 0x94c4bd46ad8aae 0x16462af85908df3 0xa52019c0f90065 0x2aec25347158382))))) (q (q (q (q (w 0x25d42584723852a 0x2c1239dc231045e 0x3b4321475f88ce 0x6a408f476381ee) (w 0x155c2ae87f28ecf 0x21d426a88448ed7 0x15743f047739042 0x15a442c47758ab6)) (q (w 0x275a3bcc7750fde 0x103441d477d92ae 0x20e23c6c84d0f07 0x1e5620587918826) (w 0x61636781850e25 0x6140bb817d0d99 0xf841ee884482fb 0x3c00c8698830b))) (q (q (w 0x12421f0c6e1002a 0x8dc29646cd95ea 0x108c1fa4799845a 0x1f0e52783308847) (w 0x204617f856304fa 0xa8414f803b01cd 0x114024840281cf 0x206e468856c853f)) (q (w 0x207e2ab82b7114e 0x20de1f483e5001d 0x26aa43ac00513a9 0x144f248d1800a) (w 0x250600289be91c7 0x1a2d5c0050b55 0x142d74007800a 0x16e600285b88b5f)))) (q (q (q (w 0x16da2d8c0050b61 0x142fe45b7800a 0x259600289988bfb 0x17e22ffc0050bfd) (w 0x142e445f9800a 0x172e00285ca8b93 0xbe20fec00503f9 0x142ef42f9800a)) (q (w 0x36600280d88bbf 0x252235ac0050d69 0xc140574005800a 0x25262a38982815f) (w 0x114418288a51139 0x30c064882e92cf 0x16dc2f981d092e7 0x25d620988488be7))) (q (q (w 0xc1422888a512ce 0x25ee204884692cf 0x17f223dc42708f5 0x3e415749838b6e) (w 0x1fbc57f870c9333 0x4244d5c8591106 0x105438649ad8f6e 0x155c2b189ad136f)) (q (w 0x15864b385610abe 0x46c2558049150d 0x3e44d58407080a 0x32c423840910b2) (w 0x1c343f7893b0e6a 0xacc15f8a6d113a 0x18b445983330582 0xc142b086c90d86)))))) (q (q (q (q (q (w 0x17c40e7440982fe 0xf6c29641cf8bf2 0x3c00a86868ac3 0x10124b3c8650032) (w 0x9c0f849ab81fa 0x156444349ad83ee 0x6a424a49bf8aae 0x3dc14f811693ab)) (q (w 0x17d4325843893cb 0xa4c01088b4942b 0x1e404c48b58522 0x14a212fc06504be) (w 0x22fc28385850776 0xeee35386910d3e 0x228a510c2310a1d 0x28de17e82a111f6))) (q (q (w 0x15a415a80db0541 0x9bc3d940db84fa 0x294e2688a4f9112 0x20d2550c4131085) (w 0x29d4552c8430832 0x2a86550888c954f 0xe4c1cc8aa992ce 0x11a41964aaf873a)) (q (w 0xa84069840513e6 0x15742b686ab0c3a 0x8243f582b704fa 0x2a9a55dc2f3041a) (w 0x2a9e1ce83990726 0xb0c3848aff0f65 0x2a9c22588a495af 0x2b5c2b6869f117e)))) (q (q (q (w 0x2aec18e88950aae 0xb9c3984aa785e6 0x1114459857f1577 0x280424886c3085e) (w 0x22543aa847d0ade 0xe741cc831d0636 0xde223ec85505e6 0x34c46584c10092)) (q (w 0xa843aa81c90e12 0x187445d895901b6 0xadc13e856d0d56 0x21542ad847d0fd6) (w 0xbcc1cc84eb154e 0x2244446833f155e 0x294c43940db8682 0x1d5206dc88d01b6))) (q (q (w 0x15425d447d9402 0x210a465c4eb097a 0x2a9e4468a538832 0x1eca06dc0db0f9d) (w 0xa82557c11d00c6 0xadc13e8ad78856 0x132c06980f50fd6 0x9bc0318889023a)) (q (w 0x156419f82f30f66 0x2b8e3e780db10fe 0x2d40618abb0525 0x170415080d30232) (w 0x22442b686ab0c3a 0x132c2ac82b704fa 0x3ac5354abb90fe 0x222455d87eb14d7))))) (q (q (q (q (w 0x36c19f82f304de 0x36e57186250f9e 0x2aee08e80ad023d 0x189206dc0db0f65) (w 0x2232571c0eb01ea 0x1a453340db81b6 0xcfc06d87b315cf 0xcfe2658a4e81b7)) (q (w 0x2a9245bc56f116d 0xe4c1cc839d01b6 0x229422a894081b7 0x36c4464a4f8b0e) (w 0x15bc49b856c81b7 0x47407b8624926f 0x291425a4aa59576 0x291627985de896b))) (q (q (w 0x2a92574c0c50c49 0x462552c11f019a 0x1d9a577c0c501da 0x10344214af1819a) (w 0x13ac2ca4af590aa 0x2be42d08aa895f3 0x36c1c9839d0732 0x2b8e5738ae29553)) (q (w 0x2b8c15481e90239 0x2b9e2b682b70fd6 0x104c384813710c9 0xf7c4d0844b0832) (w 0x223419f884307de 0xe6413683e10496 0x140c2af8393073a 0x1ecc13788891122)))) (q (q (q (w 0x1f3a19fcaa9112a 0x237c347891d15ce 0x140c2af824b07be 0x9b41f080db1086) (w 0x22241c9839d0732 0x2aa444a87b304de 0xcfe446833f0692 0x222419f84cd1085)) (q (w 0x20d219fc7b304de 0xe4c19f8349954e 0x125219fc39d0732 0xe4c1a443e18356) (w 0x21921a4c39d0732 0xe4e421841314f6 0x12f21cec39906f1 0x124c0f082790a66))) (q (q (w 0xd84432806900ca 0x299407c80ed0826 0xd1408f8119111a 0x1e2c2758203068e) (w 0xe7442183490412 0x12f21a2c33f10fe 0x3e40f082790a62 0x4641a7806900ca)) (q (w 0x8242758203023e 0xcfc43f834901b6 0x2194209888c81b7 0xd8213cc3490352) (w 0xd1408c80db01da 0x210c13c83490f16 0x3141b040db873a 0x9e406d8aa5004a))))))))) (q (q (q (q (q (q (q (q (w 0xe7442183490f16 0x210c206888c81b7 0x36c1bb885504f3 0x78206dc33f10fe) (w 0x101c0f580f900a2 0x9e442a84c10976 0x21fc1a4820909d6 0x270206dc0db067e)) (q (w 0x5d4356405180a2 0x111444a873103c3 0x14c429984950ebe 0x9d413b8a6d034e) (w 0x201412582090406 0x2a920f5c4c301b6 0x7b426d827b034e 0x219453d875503d6))) (q (q (w 0x210c206841310aa 0x1c2406d82090406 0xfec1bc41eb94a6 0x31408d41ed8732) (w 0x1354037427581da 0x67c39888731122 0x210c0b7841310ca 0xaec0f68855154a)) (q (w 0x7a40ec87eb0aba 0x1c2406d88050496 0x12ec46584bd14a6 0x22343d984eb03d6) (w 0x7ae07c811c80df 0x22543aa81790d59 0x2014125846708d2 0x13ac4e941ed81b6)))) (q (q (q (w 0x9ee16f889084ef 0xcfe44a84790b35 0xd1627584670b35 0xbf417f833f0ea9) (w 0x36c40284eb05e6 0xd1e07c82a8867f 0xcc4179833f0fd6 0xe6606d88050496)) (q (w 0x28321cec4cf1085 0x5e4432875503da 0xcfc38487eb082e 0x1aac31683310732) (w 0x9ec1ce856d0d3a 0x1bc43f85590496 0x36c40287cf0582 0x13ac3fa41ed95ea))) (q (q (w 0xe664768330867f 0x24b20f6c1ed1119 0x29ec2258755060a 0x29dc08b453194ea) (w 0x3e40f34533880e 0x2152347c11d00a2 0x154421840d152e 0x1bc10481e503c6)) (q (w 0x1dbc3e741e383da 0x1a3c0b7819f0e62 0x1034209885510ca 0x15641258209099e) (w 0x36c402806f10fe 0x78c0f48a530e12 0xca2037c84303da 0x824233834514ea))))) (q (q (q (q (w 0x186a06dc8bd041a 0x17fc34441e380aa 0x7a602a837a83cb 0x15f2037c06f1119) (w 0x6f40f841ed8ade 0xa8405388b48413 0x734159827d0526 0xb7c4ae837513ae)) (q (w 0x1b242e0861d0ade 0xbfc45b86c31166 0x1fac0e4895c868b 0xdd62758277097a) (w 0xd32104c2090949 0x1bc1068203136a 0x186e0658118841b 0x4721ebc3d70a5d))) (q (q (w 0x157c1a2468f80be 0x1c26027837a868b 0x113e227850b0b09 0x15ea3afc445132d) (w 0x15f23b7c571083e 0x177a3c5c57305ae 0x15bc4d44215842a 0x155c40d88a48feb)) (q (w 0x237e06781fa9197 0x17f22e6c27f0b99 0x172c2f748ed849e 0x15ec1d185289343) (w 0x1a4435088b309e2 0x26840e843a38d4e 0x268618d83508af7 0x11f2272c9c709c9)))) (q (q (q (w 0x1d5223ec2f30636 0x26d62258469114e 0xd244ec8ae90231 0x2b0c1fc49c1955e) (w 0x3141a449d3819a 0x299601483f894a7 0x18c529ca530c49 0x29de08e89d90232)) (q (w 0x1d5407881971381 0x1a7c45f83491346 0x201444685570ada 0x21524e0c8651122) (w 0x22fc1a489c10a62 0x21942b6856f0d3e 0x2244402888d0aae 0x107c0a28a148a63))) (q (q (w 0x18842c38333077e 0x14c43f582ff159e 0xb7c2be895f074e 0x22cc45f88910ade) (w 0x1aac350869f0c5a 0x208c26f88050ada 0x137e44687cf0aae 0xb3c44489d710e5)) (q (w 0x11f4106834b0b46 0x22cc2b781a900de 0x15b434f88bf0d42 0xd2444685571122) (w 0x4643a38a52841b 0x215407c811d13b2 0x8361a481a9041a 0x47c07480690c49)))))) (q (q (q (q (q (w 0x2d43d98ab5151e 0x1d541a481a90c42 0x1f3c44688910df6 0x24221a5c20d0fd6) (w 0xbc042862500be 0xfe40a981550256 0xd2410184450196 0xd2c16782e70e62)) (q (w 0xd240d486fb0eaa 0x1fac44687cf1122 0xc3c3aa405f841a 0xd2406980f30542) (w 0x26d4202888d0aae 0x1fac13e805f10aa 0x1a7c30e88bf041a 0x137c448856d0d56))) (q (q (w 0x22342ab88650f9e 0x29b45718a7680bf 0x20140d482b70fd6 0xd2444687cf0582) (w 0x14ea02fc86500be 0x168406d408587da 0x9e442a8349067e 0x17e432805f112a)) (q (w 0x36e02f839d1119 0x210c26b89df1111 0x223403784e909d6 0x80e02f84c310ca) (w 0x1b8413d817b15ed 0x14e41c983ed0eaa 0x22bc26b86271112 0x9e442a83751086)))) (q (q (q (w 0xd2403784e909d6 0x9dc3f582b710ca 0x130c3d980db10fe 0x20143e7888d00be) (w 0x135c444406f8406 0x215419f859d1086 0x17c037889504f2 0x12c202fc88d10ca)) (q (w 0x1be28189a90a92 0x17e206dc0e50b61 0x8ec258420385ea 0x2a8402f420d8466) (w 0x39c00385d280bf 0x9de0ce861a81cf 0x9e62fd864d0875 0x1d3a13dc5730af9))) (q (q (w 0xa620c8c1910346 0x9ea19fc2db037e 0xc74156427b85a6 0x77e0ef84be85a7) (w 0xc5418c81bb041d 0xd2602f82ad055e 0x162a1a5c577142d 0xc042fc43758a12)) (q (w 0x65c389439385ee 0x10ee13f8696873b 0x171223ec2810b71 0xc742cb44df81be) (w 0x13ae06f8a0889d3 0x83a18bc05f062d 0x17c175420f80be 0x14c602f89c485d7))))) (q (q (q (q (w 0x27722bbc05f1221 0x17c3b045c580be 0x3e02f800e8ba7 0x52312c05f13c1) (w 0x17c00c401580be 0x9ae02f826a8033 0x2582370c05f1481 0x17c40b473180be)) (q (w 0x1d8602f88368eab 0x190202fc05f04bd 0x664375425f81d2 0x1ca23d9c8d70e02) (w 0x1a4a3e7c19d0352 0xbec2fe47eb801e 0x205e13789a0900b 0x1c4a055c1230155))) (q (q (w 0x48e0c887290332 0x64600c80150fd5 0xd3c1a98263062d 0x208e03181e68fd7) (w 0x18e600780190c71 0xd4c1a783150ea9 0x210e16f8580906f 0xcc242ac54d0521)) (q (w 0x219614888b50426 0x15fa439c2e30e31 0x125c253487f90aa 0x69c1f68ac49113) (w 0x146e28d816c911b 0xe7648d839d0e51 0x12a2448c06b023d 0x3d448244a989de)))) (q (q (q (w 0x6a40cf871e912b 0x2426093838a920b 0x23a2488c3cd0b25 0xa0405548e98496) (w 0xb6c0df82908157 0x18e600a863885b7 0x74248dc315041d 0x76415549618466)) (q (w 0x246e18c891a9343 0xa424dac5090b0d 0x288419849c18432 0x168c39849c58b0e) (w 0x27762d1880a8e63 0xbaa4efc5090a55 0x20de41b853104b6 0x3c44f0c1970231))) (q (q (w 0x3a4077882e9413 0x145628a84bc942f 0x28861f283e90d81 0x1b02520c3ed0929) (w 0x140c4e34a5388da 0x29de074865e938f 0x1a52550c0630c85 0x62436c4aa58c5a)) (q (w 0x277e51389de954f 0xcda522c4f11489 0x8dc2c34aa9954a 0x20de0d18836955f) (w 0x1b02561c3290b2d 0x97a562c46108d6 0x3bc53b425f81de 0x2b8e4de836094ef))))))) (q (q (q (q (q (q (w 0x7e40fa823f03cd 0x1afe35f87f4847f 0x1252573c3e30d81 0x3d434d4ae987ce) (w 0x11bc56c4af581d6 0x2be6096815095b3 0x2bee0ce82eb06a5 0x6e60dc81bb03e1)) (q (w 0x1f6a57fc1cd1305 0x2a123edc27d0566 0xbd44024a8584aa 0x2c064fc8948900b) (w 0x2c0e43b84d3112d 0x2c1643384d110bd 0x2c1e33688bf00dd 0x238e0a5807511c5))) (q (q (w 0x6400780150d35 0x2b9615b8ae49613 0x2522585c1330859 0x3c408e494991f2) (w 0x3c428d85d6961b 0x3244c0451b864e 0x25264a489688baf 0x9f417f83990525)) (q (w 0x26060788a768733 0x13aa53bc55711e1 0x64c3af44eb8ad2 0x2236035888c8ebf) (w 0x22da3edc5630fb5 0xa1426f48b78abe 0x113e2af844e89bf 0x2aa398c1a30e61)))) (q (q (q (w 0xacc40840ab8172 0x17e006805e9023 0x2c1a522c4e11489 0x72c39d4b078abe) (w 0x1be2af806e8e77 0x25921ccc2b30731 0xfc426f496582e6 0x17e0d2805e87e3)) (q (w 0x294a26fc5670e75 0x794288473b88c6 0x14464a4833283cb 0x25263d384d50f59) (w 0x221a529ca930f4d 0x1c12549c87b098e 0x20fa587c703098e 0x21ba588c4d5098e))) (q (q (w 0x2c46588883d099e 0x6ec3cd85130979 0x2c5606987da9627 0x2c5e42284cb107d) (w 0xcfc14c81c10d69 0x2c6601883f8867f 0x14ba58dc2f30559 0xda258ec2190426)) (q (w 0x103437e4b1f8756 0x2c8e18285109643 0x103a592c27f0525 0x2c84386440f8822) (w 0x2ca61e384c0964f 0x2cae16182bf1011 0xae2596c1310031 0x173c06042b984fa))))) (q (q (q (q (w 0x2a7a2d5c1b10b56 0x2e42db45cf81d6 0x3140668686965f 0x2cce05f87149663) (w 0x211a120c2410651 0xcb202ec6e500ba 0x2a8a59ac1ff0402 0x2ec5724b3788c2)) (q (w 0x2c862088b209673 0x2c5a59dc40d1095 0x2b406848fd91fa 0x346121853a815b) (w 0x20123c1c40b0f05 0x2c5e19c833304a6 0x22a42c2823b0a1d 0x514310423b8a96))) (q (q (w 0x842d54147828e 0x41e05881068b0b 0x172a06dc0df01b5 0x2e431040df85ea) (w 0x2cf626b884a9153 0x2cfe3ff84d50ff1 0x226a5a0c4d50e55 0x133c37e4b3d967a)) (q (w 0x201c26887fe9687 0x2d1e20687c4968b 0x7ea5a4c40d107d 0xb745594b4b8196) (w 0x16dc06d8a589567 0x2d3617a88050bf2 0x28f622c80e31479 0x20f2550c0c51541)))) (q (q (q (w 0xd544144b4f881a 0x12f402a83789053 0x135441d40558976 0x13543bb437990be) (w 0x29c2d54b518f02 0x25ee4bd886896a7 0x7042e582d10521 0xb6c0e885f30bde)) (q (w 0x256c27582a101ca 0xacc13e861d0b82 0x2d5616f853481cb 0x218a5abc4191081) (w 0x27cc431c8410826 0x222c5ab870701f2 0x2d6644988530fd2 0x2d6e1608ab30e5d))) (q (q (w 0x222a351c6a30ad9 0x200a5abc70716ae 0x18da5aec7cd14be 0x112c2c546378e8e) (w 0x2d7e154840505e6 0x3e44ec86370239 0x18b45ad88028c6f 0xbcc36481a9033e)) (q (w 0xaa45af86370ea6 0x138c0ec85cf14f6 0x161a31bc88b01f2 0x1cbc1828ab311f2) (w 0x139c0cb819f0ea6 0x29e408e475389c6 0xb043a94b5b81f2 0x18dc5ad81a91006)))))) (q (q (q (q (q (w 0x1ec4431888b0aae 0x2d5c3f4888b0f9a 0x2d5231bc85316b2 0x16aa3a9c179060a) (w 0x6c42d886350866 0x161c2928a5e8fd3 0x181c2e088bf0d7a 0x15bc13e82930732)) (q (w 0x168c40b43998ac6 0x205e2b18ad29007 0x2c4166814d0269 0xadc37a414d82ce) (w 0x2b541bd41678586 0x218e16e86d6859b 0x13a2569c9ad14d9 0x106441c44e988c2))) (q (q (w 0x7da5abc6ff16ab 0x14ea036c9ad00da 0x155c42e4b59879a 0x2d8618889b496b7) (w 0x2d8e1e1801506f5 0x41255cc4651571 0x110423a4b658012 0x14641b984ba96cf)) (q (w 0x2ce61738b388a33 0x1f0e15988050f85 0x1002156c31b0559 0x267c2b6480586c2) (w 0x286a4cfc91d0cce 0x15e42be86650a82 0x189a4cfc99f0d6e 0xb742044a439486)))) (q (q (q (w 0x102616f840896d3 0xd3a5b5c1c503dd 0x200a5b6c1a305d6 0x9bc0dc48038332) (w 0x13060dd84c08373 0x197a5b7c8bd0e79 0xb7c19849319262 0xbf45b7864296e3)) (q (w 0xbcc1a3865f05fe 0x4c0068017068f 0xaec4984b6f8376 0x24c6009800d002e) (w 0x15bc2ab881b0b0d 0xa8413e87649037 0x101453a80d30cbe 0x4c006801708ce))) (q (q (w 0x29d42ae865e96e7 0x104c3bf846716e6 0x3434d86ab0c3a 0x2dce49880170026) (w 0x15743bf86810cbd 0x190c5b9856d0826 0x2dbc4988b511036 0x1a6c0dd84bd0a02)) (q (w 0x1e5c00b8013001a 0x10343bd4b518f0a 0x1a6c31f8b5116df 0x2d4600b8013001a) (w 0x1a6a5b9c2df0ec9 0x4c0068b7596de 0xe9c50a4b77802e 0x228c458845516f3))))) (q (q (q (q (w 0x197c462895f0afa 0x101431688b3117e 0x1aac350869f14ea 0x232c2b6844b077e) (w 0x1dc45b9856f1036 0x3449883fb0f12 0x1e5c2ab8013002e 0x119c53a8a5096f7)) (q (w 0x190c45e84130efe 0x18fc105820516f6 0xd1c0098017001a 0x3400b863f0376) (w 0x194422e43478026 0x1a6c1a38b768ca3 0x130c00b8013001a 0xc1440d434796a2))) (q (q (w 0x101c23388c50f36 0x34209877f0802 0x24c41fd85010986 0x3434d863f0f2e) (w 0xd1c0098a63002e 0x5c34d8b6f16a2 0x16021a3c013001a 0x962528c3f9085e)) (q (w 0x103434d42598306 0x4c006801716a3 0x2a1c2034b6f8f26 0x2942543c0f914ea) (w 0x17ea250c3630942 0x2a41fa800706e2 0x1e243b8849d0842 0x2b0a003c66d092e)))) (q (q (q (w 0x190c45e84670b3a 0x29bc003865312be 0xd940e084a1133e 0x170433288b312aa) (w 0x1aac350869f016a 0x1e5c5b9856d0c42 0x197c13e84130efe 0x12ac1058205150e)) (q (w 0x197431f89310ab2 0x125c0098017001a 0x1e043bb8347098e 0x142c32840078eca) (w 0x8161de85de8153 0x1bbc3c98b6f000d 0x82e1e7816c800f 0x2d40658ae10035))) (q (q (w 0xd1e009800d002e 0x1dfc1b8c4130eed 0x1cf446288f2877b 0x1dfc1fd86ef001a) (w 0xd1c579442186e2 0x1aac30e85c10542 0xc3c3bb84cf0ada 0xdc43bf84210352)) (q (w 0x9f42b380070dde 0xdea1a3c797056e 0x4c20083718786 0x6a42d084670926) (w 0x190c1de80070dde 0x4c0068017068e 0xd1e3c98b770956 0x1a943bd8b51105d)))))))) (q (q (q (q (q (q (q (w 0x3400b83470cbe 0xd1e3b286ef0026 0x124a1dec96d0541 0x1582210c5a108ce) (w 0xc1c51c449d9552 0x17ee15b88b88ac3 0x1cf63bb84130f25 0x27323b8c44507f1)) (q (w 0x100408283710332 0xeb42484781880a 0x22e620c869a8f13 0x5c00688f3905e) (w 0x23cc00349318026 0x28e621e849092db 0x117c4b84a5188be 0x267a537c39712e3))) (q (q (w 0x62419c4aa989de 0x112c4534ac384aa 0x20bc26b877695c3 0x2d460098017001a) (w 0xe7e221843d073d 0x6ee0dd83c31651 0x25b2147c28f0951 0x25b60098017001a)) (q (w 0x1e041e6831d0b31 0x16662d0846706f6 0x1e1424881bb073d 0x1bbc1a381a90842) (w 0x119c4b685a11262 0x2dbc32e873d0efe 0x6ee0098017001a 0x9f415b830f15ad)))) (q (q (q (w 0x101453a80d30cbe 0x1e0653d87490aae 0x29ec225881f0e91 0x1e5c352865f0f02) (w 0x1a4c39e877f0dde 0x1e6c5b7865d16a2 0x5c006882f0376 0x3441788b90026)) (q (w 0x249a0ddc013002e 0x140c40d473d81e6 0xb7c56447818996 0xc3c32f479784fa) (w 0x1e6e1fd80f9118a 0x22e64b384131611 0x1e6c0dd8361080d 0x231620c867a8f37))) (q (q (w 0x6ec31e479b8f36 0x12ec122851c8c7b 0x1e6c34d4245897e 0xe3c1cd83950d82) (w 0x9f455f451d8376 0x132c12286608f37 0xe541b085210986 0x91641785830376)) (q (w 0x91422588cb0c81 0xd84200851d105e 0x2a0c32f42458376 0xb0c15b88350a3b) (w 0xe6c41782450d26 0x6ec1c7839506c2 0x190c23388b8848b 0xe6c1c78395048a))))) (q (q (q (q (w 0xd84200882f0376 0x2d44ed42458376 0xb940df88548cc3 0x277c2ef48559326) (w 0x10dc21982d905d2 0x18f4206882e85b3 0xe541c782451476 0x2b52122c1bb0736)) (q (w 0x117c56a439588ca 0x22e60d488da8c7b 0x2a8a46dc17b1225 0xba42be49138b3a) (w 0xf82174c5ff148a 0x275a1f0c5a307da 0x15bc2dd83bb05b2 0x22fc35088b309de))) (q (q (w 0xb6635386910d3e 0x249e07580f50cb9 0x1972498c2c10f8d 0x2b624b6c06300d2) (w 0x1c8a4edc59d088a 0x21fa391c7f304fa 0x2c6243fc90b1166 0xf2404c49df806a)) (q (w 0x11cc2024a838146 0x2a8e16f898e88e7 0x2a8608e8aa10231 0x275a477c8ef0c1d) (w 0x9f45514abf8a9a 0x21b256bc7f307b2 0x110c5b14ad98826 0x2c662488493087a)))) (q (q (q (w 0x212a594c4131095 0x2d8e3888b518832 0x3a502c0fd1409 0x3a5b7c4490882) (w 0x2dce4ef8443087a 0xac25bbc45f0809 0xcac1618ad703b2 0x67c0d18711101a)) (q (w 0x2cc09c815502de 0xcae3ae864306f6 0x12420c811b0e21 0x884111884b0656) (w 0xf2c23481ff0402 0x101c20287d7038e 0x228401a81bd07ee 0x2ca4436422396ee))) (q (q (w 0x2d8a111c2230657 0xd411183cb8ec6 0x12cc0e482ae8447 0x19b44df840706d6) (w 0x221c24b84a70cc6 0x227c43d8363037a 0xfdc24b872287ef 0xd8c43d81bd110e)) (q (w 0x227c3dd8223016a 0x31438843f78fae 0x101c1bb8b510c86 0x129c54983f6894f) (w 0x227c3dd8223006a 0x13741d5853a87ef 0x2b741b4811d0686 0x190c024889503ae)))))) (q (q (q (q (q (w 0x89420380c50a3e 0x1c4440681ff0436 0xb0c16081c70fe6 0xd43eb84a7056e) (w 0xfdc44f87bb0446 0xd644f80350796 0xfe42178a031141 0x19844c8421b9136)) (q (w 0x19a42e086b9052a 0x15042a184a50cd6 0x2692111c4ef0a8e 0x1aac35085c10cca) (w 0x88c10d856d016a 0x226c3eb88a109de 0x2404321421b837a 0xb9c3f98739018e))) (q (q (w 0x88e05a82990472 0x76c203804503ed 0x1f5a0edc4db06ee 0x17040de80310446) (w 0x1eec40c856d0d56 0x111456c4031913e 0x1f5c43f82e70e72 0x1a8401883f9085e)) (q (w 0x206442581bd0ada 0x2ba2018c89f006a 0xc445042238886 0x277c3b18a9e8063) (w 0x15fc20c842f0e22 0xb7c14885c10d7a 0x22840de880d0fae 0x26b45028a9e844b)))) (q (q (q (w 0x136c0ec822504de 0x151c2a0876b137e 0x21ec425821b0062 0x227c3dd80351032) (w 0xd615b87d68063 0xcac5b981a91541 0x1f5c55e82c1101a 0xd601a87f301f2)) (q (w 0xd438882c30fad 0xc644f87bb0062 0xd605d82e70531 0x227c0188b3b10b9) (w 0xb8c0c183388063 0x1ae455f82968437 0x2a6433586690b82 0x78c11f422589de))) (q (q (w 0x32c39c423983ea 0xcae16f88a0847f 0x25a21e5c0cb0ee1 0x9f415981810176) (w 0x2b3c1df858687ef 0x2e401d88bf0fd2 0x2b2421b86270042 0x291c1998aa312d2)) (q (w 0x15bc13e82b3126a 0xb8c17f83f70ac6 0xbf415988ba87ef 0x12ce0768406894f) (w 0x109c1e283ad0321 0x20ac4a98ace878b 0xe442238082884f 0x147e0d3811e8107))))) (q (q (q (q (w 0x2512124c2490125 0xb2c1964661860a 0x1c8e031879c865b 0x1a4a3b8c1a71481) (w 0x20123f4c0f701da 0x3ee20280ff01f6 0x2a5a07fc263038d 0x2ac4249480586ee)) (q (w 0x6744fd8afa912b 0x1ab60bd86ac9177 0x1f2449ac4130f89 0x254e5a387c6928b) (w 0x29724d2c4190f89 0x245408c49fb859a 0x9261e982489407 0xf4e02d80590b61))) (q (q (w 0x47a502cb1f07f1 0x20ac3764a41834a 0x103420087c69057 0x10f40c883c30f8a) (w 0x24d43e483ad078a 0xf0c45543c58fa6 0x292e17f8a4a94bb 0x1392356c2550d59)) (q (w 0x1396281866d117e 0x24da54bc36907f1 0xf452c49378aae 0x10041b584ae807b) (w 0xfc0e7454f8a9e 0x73e1c68720807f 0x7d2390c9350fa5 0x124207fc1f701fe)))) (q (q (q (w 0x254a1e2c493078a 0x254e03187d3151a 0x254c19787211229 0x254e1bb84068e43) (w 0x21252cc0fd055d 0x1efa042c2730b46 0x1f442d182739056 0x15b438d87cb05b2)) (q (w 0x1d043ea8a6d0796 0x3cc0348029078a 0x1ef420287e9022a 0x247c3e687c114ea) (w 0x44c53247cb8aae 0x33453241138fd2 0x232c3ee8a028fa3 0x232a501c29b061e))) (q (q (w 0xcc53687bf060a 0x29e450187bd153e 0x1a4c06283f90faa 0x1d0422181130fa2) (w 0x119422f84690322 0x11fc48f87cb0896 0x9cc38d40338e46 0x1ef422287d50b42)) (q (w 0x3e40898741078a 0x27cc23388bd022a 0x1f2448f80330fae 0x1c6a019c7d3126a) (w 0x147c3e441139056 0x4a208ac0cd0826 0x21c0b2815f084a 0xb842fe85dd0b6e))))))) (q (q (q (q (q (q (w 0x1b540bd85c30ed2 0xa14089813d022a 0x18742f282a10506 0xbf4490856d0d56) (w 0x743e687c10fba 0x2452089c7bd0aba 0x44c066811f0826 0x3cc3a087d3123e)) (q (w 0xcc06987e901f2 0x2512089c7c50faa 0x1f5208ac11313e6 0x155c34f88bf114a) (w 0x1ef408a87d7061e 0x33439086928253 0x9d408d879d0f7e 0x64608980330fba))) (q (q (w 0x4a43a084691289 0x155c0c8856d0896 0x45648f81150fae 0x1012094c0cb1249) (w 0x2b8a08ac113022a 0x101c13a811b019a 0xcc3b281150323 0x88a019c7d30226)) (q (w 0x11044be41138b46 0x9ce2208af8822b 0x1be28289f500dd 0xa0e190831d0209) (w 0x15e2142c1a1091d 0x1a34190c6651166 0xf1627784d30a52 0x67c00580c90105)))) (q (q (q (w 0x109647c83328193 0x1722269c90716b5 0x194a17bc30105ee 0xddc0ef4245848a) (w 0xc060dd878e83bf 0x216428fcb2116a9 0x25ec42c45dd881e 0x1a4e0bc87128ca7)) (q (w 0x1b5636e817b0e9d 0x172c1ad835d0875 0x85c28786850bee 0x107c1188527074e) (w 0x257c52f8a1d077e 0x24b42c383310ada 0x22fc31486a10d7a 0x155c303890b0b82))) (q (q (w 0xd6e16f82c10ade 0x14941df841f1299 0xcc449685870462 0x22fc355862d0aae) (w 0x297c1d38a1d0d3e 0x22cc16f895f0ade 0x110c31c42318d42 0xb7c4cf435d887a)) (q (w 0x143e0d58ab88877 0x15f44e283a71295 0x107c2b78557126e 0x1aac316856f0afe) (w 0x1a7c45f86a11166 0x232c1df85570ada 0xe7c45c45259036 0x1ddc209877f08ce))))) (q (q (q (q (w 0x1e1428984c106e6 0x3400b867b068e 0x6ee0dd878f0026 0x105c14189f30efd) (w 0x4c00b81bb0212 0x5c006801316ea 0x258415141bb862e 0xdec20342838542)) (q (w 0x166a1b9c901153e 0x1f1a1cfc549159a 0x85c2be44c1881a 0x1b0210bc2e10662) (w 0xc02170c43d0886 0x1e0c4bd45279626 0x6e60dc83008bef 0x2832342c0f9124d))) (q (q (w 0x4242ee471b88d2 0x17e100805e8bbb 0x10822ebc19b0bad 0x40415644218352) (w 0x15862b18560855b 0xd120cac1951619 0x2c041434586ae 0xd5e07a8ad08107)) (q (w 0x8ea272c55f09c9 0x159c01e423b8a8a 0x15162a2854e807b 0x14ca118c2c10461) (w 0x134416c4533957a 0x5ce0b988e285b3 0x3921bec59906f9 0x15945a640e58ad2)))) (q (q (q (w 0x212426788848a9f 0x166648d89a08acb 0x2cda390c4e116b9 0x15dc2cb47238b3a) (w 0x1d9600782448e83 0x25523c7c12d0256 0x170417281ed0432 0x1e7635088b30d56)) (q (w 0x291417484390b75 0x17d4325838b0ade 0x17d62ce892885d3 0x15fa28ec3610a39) (w 0xa4a325c571083e 0x26423dec27d056a 0xb9c46447bf8ade 0x3b407b86868f83))) (q (q (w 0x1f262338ad48f8f 0x1f2e21e84431611 0x1e2623487891399 0x1f361f28465091d) (w 0x9f415089e70525 0x1f5e2318a388fab 0x1f7624883ad0925 0x2242166c2cd0801)) (q (w 0xacc4b447e9834e 0x19b4456489184fa 0x22b6355869f0c3a 0x4b6096843f0859) (w 0x212221fca570a9d 0x167c517454f881a 0x238e07689f29193 0x131e26384971459)))))) (q (q (q (q (q (w 0xc5448d875516d5 0x86e12a821a91f3 0x1f4a483c36707f1 0xcc2604915934a) (w 0x1f143e989150de6 0x13062cf892e8067 0x1bce13784db1191 0x1fda3e2c4450509)) (q (w 0x1f4e2ae82fd02f6 0x2794079820b06f5 0x1c261e787088417 0x29b248ac46b1395) (w 0xb9c572491f925e 0x249623088b89243 0x28ea493c9310ed1 0x28ea496c46108d6))) (q (q (w 0x1244249843d07c6 0xe5400a49318446 0x3842d543958c7a 0x2b242d5c02101ba) (w 0x25160798118926b 0x30427582fb0405 0x70c2f585e90ba2 0x2d9c3b040c18042)) (q (w 0x26d434142038ebe 0x22942c383bf0bbe 0x17ae23b8a0a8ba3 0x104c37b89191539) (w 0x1a0e40487a10832 0x20343fd86810ff9 0x155c2ad84130fb2 0x10642b686f70aba)))) (q (q (q (w 0x254c122476189ae 0x3e455e83729297 0x25ee15b8032929b 0x2536536894d0fb2) (w 0x10343fd84190dee 0x25f63fc86a10ec2 0x1e824d0c9c71351 0x33448349a58b9e)) (q (w 0x20044a989a5071e 0x1a7c33688bf1342 0x283c2ab84430ec2 0x2af4225836b101a) (w 0x29d420389f316ee 0x253426b876d01f2 0x104c3fe840d0ff6 0x241a4d2c4190dee))) (q (q (w 0x1a0c4ca49c58886 0xd8c3ff84ef0af2 0x283c21e803307f2 0x1994066880b138a) (w 0x2dda341c9b31166 0x283c1ca839b01da 0x24140aa439b8eda 0x15e416782e70e3e)) (q (w 0x1ffc1b183b309de 0x22cc332880b07f2 0x254a0aac4430066 0x3141c783b381ee) (w 0x26cc341839b02aa 0xb9c405439b8eda 0x32c01986210e3e 0x26943ec8155016a))))) (q (q (q (q (w 0x106437b84130ffa 0x112c54d415589ae 0x20345bb87f5141e 0x15e640587c901ee) (w 0x100c3a281971631 0x283c45b8465061e 0x238c5bb880d0b4a 0x22fc2bc824501da)) (q (w 0x55440587610d3e 0x26943ec8521129a 0x10343fd839b1002 0x106437b84130ffa) (w 0x65c105415589ae 0xc3c22587450e7a 0x200445b87f505e6 0x122e24585928417))) (q (q (w 0x122c4ef84dd0471 0xf343d08069023e 0x119c5378401141e 0x1a7c45f820b101a) (w 0x3344e2880b0ec2 0x1f641cd81550012 0x1fec4a684d7134a 0x1bdc20987fd081a)) (q (w 0x5564be85210832 0x31e06780c70489 0x1882105c56f1279 0x118c096423985ce) (w 0x72c26f823c825b 0x8d618682350a1a 0x8f60d184450921 0xe6e40b8617114d)))) (q (q (q (w 0x17ec151823315fd 0x118e13e82b70aba 0x912245c4710809 0x7b226fc10301fa) (w 0x1a8c2dd45798d46 0x185e17386e88b77 0x2142341c2e70af1 0xaa23b0c55b0ab2)) (q (w 0x342023c047008a 0x246c18c826b09f6 0x1bf2068c38d062a 0x9ae41c81a90822) (w 0x1e9a3b6cb211071 0x464062869b00c6 0x259406989d9023a 0x10dc2f287710db2))) (q (q (w 0x229446186c9085e 0x8443a5884b08b2 0xbcc48d831b063a 0x156c4248841101e) (w 0x171416787310e4a 0x1e9a3b8c5a30eee 0x9ac3b68771125e 0x9ae42285a31072)) (q (w 0x273c1118a511611 0x8042cc87a68edb 0x117c4d5842d026a 0x1ddc3e58b0914de) (w 0x1a0a2ccc3950e36 0xcc26184ed0586 0x1e9c137853d0a76 0xdf41e685591096)))))))))) (q (q (q (q (q (w 0x26cc4d58401107e 0xe542cc83e308ca 0x1c940d486fd1092 0xe562d1876d0346) (w 0x90c16189ef0d05 0x2c441a689ff0066 0x9bc2ab838d01a2 0x136c0ec806c81a3)) (q (w 0x1e9c13780d103b6 0x110c24684671096 0x1bf4392839507ce 0x1db40d481a30356) (w 0x1ddc42285a304d6 0x86414c406d9092 0x76e17281ed01a3 0x177a10cc4170df9))) (q (q (w 0xd32135c3090622 0x188c189426184c2 0x14c0b643138b96 0xe562a68a5e80a7) (w 0x297a29ec56f0ea5 0xfa424a45998c16 0x152c2cc82928b97 0xa4a2a9c2df0aa6)) (q (w 0xc640ee4395872a 0xc6626f894a83bb 0x13bc33288b30ef9 0xff61c083fc8b33) (w 0x13fa311c1791645 0x2dbc48344ff8452 0x8b40724753801e 0x1dc623c80fa8edb)))) (q (q (q (w 0x9123bbc8b31085 0xbec0f2477d81ee 0x2a942da41e585fe 0x1df420248c38436) (w 0x241e1ae84908efb 0x1df63be80ed0809 0x13bc19084a10b31 0x255c52f44a19166)) (q (w 0x1e8443987b88b33 0x6400a876490e7 0x172e0d085ca8ecb 0x172c4e88ab90ec9) (w 0xfa414245cb8342 0x54403b83ee850b 0x1b8a0a8c0090f1e 0x8dc24e4185830a))) (q (q (w 0xb444b44237845a 0x19a435e859885a3 0xb7c148860d0b82 0x166617e8796893b) (w 0x1e3e2be860b0f79 0xc3428488ff1369 0xb9c3c748ff8ac6 0x27042be478f8176)) (q (w 0x2444166493d85ca 0xacc3cb49118802 0x1fd44608a1e9297 0x257c0a282929183) (w 0xb8c13e82b307ee 0x254e2b7896a929b 0xc3c30e86c9116d 0xbfc3cb4957902e))))) (q (q (q (q (w 0x9f417f89688f2f 0x2696548881a92fb 0x2ad2262c4c513d9 0x168424949b581e6) (w 0x271e2d0823c9383 0x124c24a846b06b9 0x2a043d585a11397 0x297448349cd8f76)) (q (w 0x27343d383d108ce 0x2a043d585a10f6e 0x2a5437843d18f76 0x2a043d583d10352) (w 0x18e4230849087a3 0x88c4e583e306ba 0x1bc620c86f0920f 0x2ce24e5c7a50231))) (q (q (w 0x2692470cac111c2 0x1edc53687af0a06 0x15b24d2c7b507a2 0x2a2a4e6ca6d1292) (w 0xa8406984050896 0x1a7c13e861d117e 0x273418780330d56 0x15745368a7b0e7e)) (q (w 0x1e844158718939b 0x266c39f81a9033e 0x11943dc840114f6 0x1e8443986ec93cb) (w 0x168c4e748738e32 0xf440d4830f134a 0x25124d2c7b910e6 0x269439f8945832e)))) (q (w 0x26964a489e5088a 0x112c233881f0f75 0x1cf439f80330802 0x1e943dc89a506f6) (w 0x7a59292 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,284377893859581741964303672503540174671538277199265798),(3,12886237208),(7,119860593524869),(8,1491011),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,792726454290980997),(22,6494015113553259962501),(24,17047003262),(25,52),(26,93091900048575592447320089),(30,7261870192367526728186649626689543),(31,32039153918684608174850087),(32,130868802688602808906743815),(35,104465886683271),(37,122607224676495),(38,113260906135695),(40,91819959591047),(41,67102725648525156399825031),(42,1071984270166900942),(46,79172890468361),(47,7121222419309793493125),(54,8301904128510815764552),(55,7748766888976957276835357435682910),(65,68009641239055924328562821),(66,8892402629996791210129),(77,7674552683927042113669),(84,172881887584468717800025651669693069017118),(85,130869245478019521155612691),(86,702645114888167556),(87,96718751334932021088870425),(96,3456759802112935742742643007632586147346186261),(99,131951932645510),(100,8301958157964865118341),(104,93091309770781282659573780),(108,14647012062339038109700),(109,14647106643980540108804),(111,118780872779649556926545964),(114,589386673847065438610858665177499052711982),(115,28317910084321058956377862563986749229162681122820),(125,999917325649174660),(127,8560158537849188188292),(131,7896026205551691227270),(137,1085491219013312672),(138,122060488827037),(145,869283245211238428),(148,1013396238090027144),(150,123709756268701),(152,999920078253432979),(155,9445746397715199697049),(157,9445881507354093740240),(163,36573843384974869593858077),(166,103914654621847),(168,39881302521181483182598833949612605573),(170,864757656492515392),(179,819738703185780789),(185,386578382959305066761281567924922548912145),(190,711654512695975969),(194,1080943082923106385),(197,711652310518341665),(198,711647912471830561),(200,7932924199497626730632),(202,869295344068010120),(215,990879889489035325),(216,548888),(217,224307217989731),(218,216060880781411),(219,1148550411231920335),(220,127556302217379),(221,1148524020670759033),(225,1315106069726666756),(227,11544076420),(231,1144037465621373086),(232,1324114368627269638),(237,940927521831035310835316924436),(238,127006546518191),(239,1044962121572868231),(240,314473343821745464453825290269),(241,14429773959),(242,2251609940124150302693580440264748),(243,1035927981531652230),(244,126457663250599),(245,968374535937269896),(246,1711437685778645052),(253,990895282853224596),(254,1806001728584532012),(257,77077323003627120782090373),(258,2150170653798176453410861072367660),(259,12886450351),(260,7221112276277194897570290918531170),(261,38388006990267039651184700),(262,108203214755541699262930991),(263,102266259734690),(266,2150158270771006118243477641109550),(267,940931148534693672577527119917),(268,83571004678216),(269,96718677764131257143500817),(271,1148550411701723343),(273,1153054010859167904),(274,309519165776233357734404456468),(280,7646782895130054670844387771531317),(282,578539513006268212442194661313869657817135),(283,18777455051243149394418089102080794656),(284,37783396443427600794361876),(285,945896811412502722554310058062),(286,1153045214564720797),(287,1143998427991883804),(288,7084410014100092149918),(289,1144045712428351662),(290,131951194325124),(291,16040517807),(292,131402243891334),(300,752701396206757848011262664733),(303,716156463525953660),(304,9445818439365111021743),(309,2576128490155799620174094440693791),(313,8080394567646874599564),(314,118207768846472),(315,106113409425558),(316,2515281263158786803703400460992540),(317,1711436585125814331),(321,6288274921542192701679705044205574),(322,8302034753246612136081),(327,7220847338065807797775501864902677),(335,122060220211335),(342,118210453495967),(348,93696104744499372399779865),(356,130870721258093759498174490),(358,126458737123534),(360,160950945634271493906367774740),(361,140200686051478),(364,62642445476905408454064726708182335517),(365,93091014645394101443641389),(368,123709890871416),(372,4237314471934693842528054887920280583996391470),(373,869298643609600157),(374,1153061707440439455),(379,14352044306644888551455),(380,4259615214973086965939501976721855834537443372),(384,1966243),(393,262462633466165444101101944862),(395,1148524020670759074),(396,8855477605104289464452),(400,126035128867289459990233148),(405,1143983578947231797),(406,9371806280889344049310),(410,314474552120375782775898505247),(415,419245490366227134823456305071734728589318),(418,38388006967746290789048373),(419,10939588632),(420,106115154411670),(421,14093884494344268242975),(426,13208440776058102145091),(427,968374535937269895),(428,15053034108739421585474),(429,765085332285368784425711026229),(430,123709890871464),(431,887298196832829572),(432,896305396087570564),(434,107599010100150317097787465),(436,13691822212),(438,108203214796074095909396553),(440,126457864577158),(441,968387181864624278),(442,14093884491595489198127),(444,123153423343712),(445,126457663250566),(446,631418941572102936984317739142),(453,15053020595190753755202),(455,923326993851793540),(457,14610298723676822274079),(458,7708078258234751207793341208371220),(460,21104030014080092151882122247295901716),(461,38388006882151508784439321),(462,725163659088871452),(463,7261734054629726861080875672330310),(465,113945870734198511432958029),(468,126035128835749417312296977),(473,127008022667399),(477,933445177517486532621052477519),(478,421975559530353785920175964640258478718998),(480,126941269766614630185615374),(482,309519166034487785762796896316),(485,123708212748441),(488,12953387134),(489,14647043593583743614985),(491,111225344855152481960271920),(492,1144014365272825887),(496,1085491220019945617),(504,15827698258648691277843),(506,1801489334743490578),(507,314474552821352054828417941533),(510,846786653651258483701507989526),(516,4686035998006323879967),(519,712729),(522,794649),(528,9408852905719489896601),(529,1801492083522560018),(530,14130498728526183071776),(531,47152793000966896682016823),(533,1400686012485402680),(541,2535600814590800372283201424916533),(543,28317776302992558027903688022739890441053253287940),(551,14093884496543895789647),(561,3456780220052196516919280683034774613589639172),(569,120410952949910),(570,1148538865956675741),(573,9371954918371362455710),(574,15089733919010300411908),(581,140202431144086),(588,124824616379946375282081811),(590,2535568626940742290180798155210788),(592,126035977494082992298827836),(595,11437373174605322559519),(596,107599010140684363212816420),(601,118210788794515),(602,7261652348470038079608838326902822),(608,9408924951217691762848),(610,13134644792563942072388),(611,36574359961389319372439608),(617,139652339015799),(623,1080982120351064196),(626,124826276857169123924820030),(628,9445881507354026451127),(629,11437373172956122243091),(636,13429734148748914294828),(638,16108069068),(639,15906472125),(642,14093884491596093440062),(647,9445746393866841890961),(648,2576098772038480030582613546893332),(650,1085495069048692902),(652,1148545463832207567),(653,631421964071222991588758380697),(654,64985740238497216365363254),(655,117657945710617),(658,1416267481397000367316435525618113706220552248),(659,127558852305022),(664,77378373722804218773110941),(665,8486470635797477507220),(666,309521886043632802900539277344),(667,77380661380311127124476073),(670,314474552895139031673011953689),(674,108207052178212438181470291),(679,8322490455),(681,37782916733511589930901524),(682,15938536383717355175986),(688,1720444884026351671),(690,126452159684713),(699,1148522920622260386),(700,314474553374993096960436043832),(701,32040297616812779986280454),(706,1365185175439622160390),(709,1720444884026638398),(710,314470018906806646048475709472),(712,13208440776058035019846),(716,2535593373952841004539380874076182),(723,93694961046367352297766943),(724,9408879932265995960510),(725,16624095218389588881104917),(726,127241508693904909555367944),(727,1769950938648330244),(728,1787965337157812228),(729,131949784834120),(730,111225787599526599590420497),(731,1823994134176776196),(732,1842008532686258180),(733,314474553374993096960436305976),(734,126035128795207673676472340),(735,3514653),(736,3547445),(737,11806208971939372064785),(738,77380144655277889642840224),(739,3547409),(740,1751958533056086060),(741,77380107905922524633079953),(742,126035017979635242799374362),(743,1040432130579177619),(744,285857938298936282707408083334315654616395251412582444),(745,1148518521837469846),(747,8117414155484079988869),(748,3514649),(749,3547417),(750,1753113),(751,262470492037476332793191841836),(752,3547421),(753,19608019637851744244579809760379093014),(754,3547423),(756,3252517),(757,1148540514956050552),(758,3186983),(760,3252519),(761,30830043577577798159613956),(762,9408924968811085684889),(763,1835095),(764,1783483730447679532),(765,93696215663658443332821014),(766,1819512527466643500),(767,1842030525603495980),(768,14942340130748496445506),(770,3350833),(772,716158662482231443),(773,3121461),(776,943342954769967026144683524116),(777,14429184023),(779,5756068766864311230488),(781,87971467567254),(782,3547447),(783,1787978535861379090),(784,4464580473187998277652),(785,2576098772038406225590269455310868),(786,77378373745326065200660625),(790,3547457),(791,3285353),(792,15385134061506068627506),(793,37783433305396048984211485),(794,14610298737421724516418),(795,7181353014),(796,119860593524904),(797,80273342496868),(798,123709756727431),(799,864771401797632064),(800,80273342496892),(801,1143994578694602878),(802,3383639),(805,1711436584253612092),(808,2150173131189928875084353894891550),(809,15034138744),(812,14056855885013754445856),(813,3514721),(814,963850593599782998),(815,819735405523927094),(816,314474552304843223513530892319),(818,3416421),(819,3449189),(820,3481957),(822,3383655),(824,3449191),(825,3481959),(829,684627416702812184),(832,1148541614467506329),(833,2576175541247943450299891802611741),(834,824242854582845526),(835,1008886589873487968),(839,720660063086321799),(840,3481969),(841,5829873724570430832665),(843,15237560108916392214578),(844,657604719426961424),(845,80273342496840),(846,299617156655956192382715035680),(849,1715937986401337400),(850,118209782243481),(852,3088737),(854,314473344153962503114403864593),(855,85766269542453),(857,11363748325148357730324),(858,419245489656327940694835022079388746301444),(863,13171547294508356788318),(864,119860593524856),(870,1153045214430617760),(872,824242854582845560),(874,8264852992934283845665),(875,314473343821745466653385424927),(880,9408924972108614082722),(886,36573843258876828940754973),(888,92369178271817),(889,9408924972109620846761),(892,37783101241484723672686624),(893,38388007003766291043885087),(900,15436669071),(906,93091014604860055328292869),(907,93696437038111870624899103),(909,123709488029855),(912,1711473419906662507),(913,1148550411634614491),(920,8892344059559316570269),(925,1013432525396369528),(926,1013428126947205273),(928,9445881505702342918306),(931,968374535467376775),(932,711649014467035166),(937,981897979001733253),(938,869296994543542434),(943,1013428127618293917),(944,126458199482487),(945,9371914347487110922366),(946,131956026753228),(947,1013416029299310728),(948,299617156655956193482495164448),(949,139650191532151),(950,4828255632155160073100154185134072239816581159),(951,1711436585126060123),(952,1148536113352401028),(953,16107118697),(954,117659958976631),(955,15385147566806989807669),(956,14362787959),(958,1080985970789261444),(960,38388007003780587916345400),(961,15033376855),(963,13245334269153927553118),(964,9445746393866707402911),(965,1711436585125765173),(966,123159664599136),(967,37783433354930146722947097),(968,117655865139286),(970,14362288225),(971,2576175540339293496502987849465878),(972,13577312602188096593959),(973,93696104730988573517619222),(974,113945944534654265380479021),(978,569520428081484889898812907575),(985,869283245211238424),(990,11363464595622852763668),(991,14020097521898996146268),(992,93091900048575593386844185),(993,549915913207270752794039535923839021449238),(994,1013431975908974737),(995,8265109703064537825376),(996,140202833797255),(997,123709890871368),(998,8302025743298712567953),(999,869283249036984348),(1000,120956547833989),(1001,299615645498681671897156149265),(1002,422001315452576165707069563522202468532244),(1003,1153045214363123871),(1005,11437553318590417379350),(1006,1153045214564819104),(1012,1013402835159777425),(1013,77380661164111952570761376),(1018,14093884498193834369118),(1019,2454463750047115090691163769012241),(1025,8892344059559316627615),(1026,127008022913159),(1032,38385793119740276307787798),(1034,1080963974248079414),(1035,11437553313092724842521),(1036,139646433435753),(1037,38388007003778938716012600),(1038,86869539627038),(1039,314474553374930038865783070751),(1040,8121098345),(1041,69519950026403262925840521),(1042,100063679160374),(1043,131949717823593),(1044,13208949690512576405571),(1045,386275075653482078867013492765),(1047,80273342496888),(1048,72845344589573134576918664),(1049,9445818456959444811983),(1050,981897982155882520),(1051,77379554359464781218594973),(1057,14020088505352482988085),(1066,940927521757194316084163289133),(1073,2576165632587738844808485624078365),(1074,3568538476257635046128936893850644605269327878),(1081,58034638150139036098289695),(1082,389300641935207681905832873525591345864708),(1087,126035128795207673676472356),(1092,13134550211474074664996),(1094,8892344046363163631756),(1096,19647332235249081842401300),(1098,77380661308245834894655648),(1105,96716463916146683877253149),(1106,14093884498194169839678),(1107,14093884498192558907423),(1108,36573843236356081890598931),(1109,140202162643142),(1110,7646760605861822754115296570949654),(1111,3383607),(1112,14093884498192760234015),(1113,3416445),(1114,51177306242105847413077436796690907142),(1115,14093884498193834369086),(1116,9408852909568585900185),(1117,77380661164105355031191705),(1118,140202162249881),(1119,3383679),(1120,38388006967746293205286972),(1121,309519165702320283398980214801),(1122,5608467797629438206025),(1123,314474553079800153585719410768),(1124,77077913376038258994585776),(1125,38388007003775639510040632),(1126,869282149525799048),(1127,108203214782563847118823494),(1128,2150128559605231334346751075393563),(1129,3121473),(1130,96718234826099057001496593),(1131,869283249036984350),(1132,5645379301272462032926),(1133,314474552120375780576875241489),(1134,1148541614803132575),(1135,990895282853224581),(1136,2535600817611565187643751281172505),(1137,1148541614467260563),(1138,1153061708514517182),(1139,1148518521434792086),(1140,11806776492014082392096),(1141,15347983837391013412896),(1142,122105677222655503525879852),(1143,11400524738399579013152),(1144,14093884498194169970782),(1145,80273342496793),(1146,14093884498194169970750),(1147,14093884496543291547703),(1148,477902588124312915239213531269),(1149,2629943),(1150,131956831363177),(1151,314473646385435442612294574127),(1152,118209782292615),(1153,819741998432395327),(1154,1013398437112578076),(1155,9445881516150521921696),(1156,1010191111469124477347149619227),(1157,3416373),(1158,684613671397957656),(1159,1080947481573662744),(1160,1153061707776245975),(1161,1148550411634614494),(1162,9445881516150522241184),(1163,7895931627206777421888),(1164,725165861937872960),(1165,869299743725289634),(1166,3449209),(1167,9445818439365110792249),(1168,93091900341310668878880788),(1169,8322490473),(1170,9408852908469007163545),(1171,4340735272338113521495435846844448),(1172,9445881507353287975065),(1173,9371806280889343991966),(1174,9408852910117939150934),(1175,9445818439365110866080),(1176,77380144799411771496726614),(1177,1040445326731427912),(1178,10779299433934358609316527681843013485578617552917),(1179,38388007003775639375806520),(1180,1391681012522254396),(1181,14020097521897922011165),(1182,940927521757234823741596647469),(1183,2576175532481275687022846613536806),(1184,314470321470415540720478142508),(1185,96717644530288698296041501),(1186,1013428124329910420),(1187,720662262310830213),(1188,11275280489),(1189,309520675531379683284700364822),(1190,7708078258839841491549495354630173),(1191,314473645684251975838515740710),(1192,3002106140506260349597222644973585),(1193,314474552895139031673012092960),(1194,11363464596172743024676),(1195,314474553079777608646191734809),(1196,93696104730989123407880230),(1197,93696104744503220824875046),(1198,11437553318590417379366),(1199,1711437685778513980),(1200,1324114369768120326),(1201,1080963974516547638),(1202,389300641935232441916208542080267184160785),(1203,1008926177124515936),(1204,160950945671164982053786877972),(1205,309521886043632799601534566432),(1206,7895967656007152246870),(1207,11806713380046312505376),(1208,8486515704233505439878),(1209,707149264137011320),(1210,8322490465),(1211,127004800778294),(1212,96718677547955176494858271),(1213,8120639543),(1214,314456417236916848212872265748),(1215,79172421296209),(1216,716156463525953590),(1217,262463237744553761983627837444),(1218,62870636653085369849487502),(1219,129359674799147903906914324),(1220,84122572750881),(1221,968361341596410004),(1222,93696104744499372399837215),(1223,160950945671164982053786910752),(1224,14020088513050473963612),(1225,14020088513050473570349),(1226,7084252354570109820981),(1227,8302025743298779676831),(1228,118209782268057),(1229,8302025743298712887456),(1230,96718677547953526690521113),(1231,309521583812353561069726695480),(1232,7748766872050815147554488925798470),(1233,14093884498192089227295),(1235,9445818464106941358256),(1236,14093884496544566927454),(1237,122060220588179),(1238,1044931881915957381),(1239,2535581006341135292622127065735221),(1240,1607853794636169276),(1241,127008694264015),(1242,968380033428299924),(1243,10201530465),(1244,968374535333118072),(1245,1148541614467588279),(1246,13356163207),(1247,139653412757623),(1248,9408852909567780593824),(1249,14093884498192089145375),(1250,123708816654469),(1251,1148541614937350301),(1252,1153045213624926303),(1253,756692708597350534),(1254,68010010209963444746002487),(1255,9445818456958974943392),(1256,9445746396066401747101),(1257,120957017727109),(1258,9445746396615688069273),(1259,14020088513050473963580),(1260,87971199107205),(1261,1148550411231420573),(1262,1157557610485874752),(1263,14765301893),(1264,1013397337601654932),(1265,140200686051494),(1268,38388006873161902521286687),(1269,140754602672239),(1272,108203214782563847118823462),(1273,140202833797270),(1275,140202632265839),(1276,12282282047),(1277,9408875427566655824078),(1278,72846082459336082153635976),(1279,12685009052),(1280,14093884498192089202719),(1282,120960306020484),(1283,968361341395042451),(1284,1013410532143866004),(1288,84122706968709),(1289,792726454291046533),(1290,262472305979671133941301526556),(1291,716156463525953656),(1292,314473646385435442613838397520),(1293,1873563973359304760),(1294,25502244924),(1295,14020097521898996146236),(1296,1013429776952729720),(1297,1711436584052031547),(1298,968361341193584760),(1299,14093884496544902029359),(1300,1711436584052072507),(1301,108203214755541699464142895),(1304,96718751605150747711701024),(1305,968378385771577503),(1306,118207567093831),(1307,2393485283571957786742675004956694),(1310,124826276740054089982205983),(1311,999917327058239608),(1312,869278850655330440),(1313,11843381719552337100862),(1315,314474552304843223513531080736),(1316,2941239),(1317,14093884496544365289527),(1318,1004420922859913246),(1319,4259615217133407037068699517697311712884391967),(1320,1153045214363574432),(1321,131952670613609),(1322,15906414724),(1323,93695551342177711003418671),(1324,118209782268051),(1325,981899631557910648),(1326,140202162659535),(1327,14020088513050138124341),(1328,131407076188294),(1329,131407277514886),(1331,87971198992517),(1332,126035128795205474451865645),(1333,100616052613267),(1334,1376313),(1335,1035951624051941510),(1336,11275280481),(1337,968374535937269908),(1338,122060220588185),(1339,14093884498194371297374),(1340,1035951623782973577),(1341,123709487833241),(1342,14362673273),(1343,314474553264218049226603929629),(1345,7637744768020833730696),(1346,111225344855152483302383633),(1347,1035946124077375622),(1348,126458266828934),(1350,968361891083649159),(1351,87971199090823),(1353,1144040757646008425),(1355,120959970476164),(1357,999917328669024391),(1361,309504657153562302308401053728),(1363,648557933122297881),(1364,309521583996821001806822211640),(1365,2535600817613114759186888637276189),(1366,1148541614803345562),(1367,115457101795695838296924199),(1368,1153061706366836926),(1369,96716463925153882997776413),(1371,72846082459332233862955144),(1373,87971199082632),(1374,14430101654),(1377,96718234826097957221376017),(1378,1148541615004549240),(1379,140203236450511),(1380,2393485284176568275008928950255638),(1381,87971199107093),(1383,14093884498192558989367),(1385,1044931881714360377),(1386,14899929223),(1389,11363487116369903132692),(1391,93089686439286748240650260),(1392,14094316844858378477599),(1393,896316942033502340),(1394,11363739317949035880468),(1395,8892344073304957091960),(1397,14094316844858177626215),(1398,9445746381771072995481),(1399,118208238657683),(1400,1013416029299212421),(1401,87971199090711),(1402,824242854582845512),(1403,96718751334932021088878623),(1406,761196308224704645),(1408,14094136722313894936627),(1409,131949449257033),(1410,1080987063992262752),(1411,124826276857169123925016614),(1413,999920078253678749),(1415,1035911485299957784),(1416,15436030057),(1418,11437661439067005837365),(1419,8194885795656482901274490455908384),(1421,12282150975),(1422,13577312602188096577573),(1423,14027366532),(1424,10201538647),(1426,11363464597822077575188),(1427,10201260056),(1428,139646433435745),(1429,105556941905945),(1430,8191345273908451582099),(1431,122406174444905658178387972),(1432,1008890439170834528),(1433,93091014604860055328366597),(1434,1144019320927789214),(1436,93091900341310668878880793),(1437,139646433435735),(1438,1144046255204147305),(1439,105561237299264),(1440,702628069370306588),(1441,684613670861070360),(1442,1080969471806218304),(1444,126451958202455),(1445,990895282853224601),(1447,8120991831),(1449,1033125767164584837124),(1451,117657945710678),(1452,77380144848943670346965168),(1455,115460348697398782632910958),(1456,115457101795695841719476255),(1458,6715326495144419672197),(1459,140202430685341),(1460,4685909879623765975069),(1462,77379554359468629844836509),(1464,96718677547956825762471984),(1465,123708883902597),(1468,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526963,get4 s2526963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ea4d2c17507ed 0x27121cbc39708e2 0xb9c01949e5819a 0x27b652e842093cf) (w 0x9aa2ccc0e30b31 0x1942135c45b08aa 0x15bc2c388a5077e 0x464062896c877f)) (q (w 0xe9c4b280d3023a 0x22cc36d81ed0afe 0x1b24361888d0bca 0x246c4528211044e) (w 0x200c497874d05e6 0x1cc4393881310a6 0x1dec2e282cf0896 0x24b442e856f09a6))) (q (q (w 0x6a408985a31262 0x106437f87a910b6 0x1d92089c85700da 0x2252269c4410892) (w 0x1716235831d0b42 0xb643b380cb0e4d 0x214c2e7884f12da 0x21442ab885b1026)) (q (w 0x15b43d481130a06 0x85216cc84d0aae 0x14ac3b782c7144e 0x1a8445985790776) (w 0x23c440d86a70d22 0x15b41d1869f117e 0xba210ac56f0aae 0xb1e32883090622)))) (q (q (q (w 0x276406280430cb9 0x3c40ca8a0902da 0x115422d82c6832b 0xbcc22581950e9a) (w 0xb6440d88f10746 0x1a8434f88b3117e 0x214c2b785570ada 0x44c19789171026)) (q (w 0x174a0cac84d10b6 0x8743b289e50d0a 0x17141a7835109d2 0x65210ec31d0b42) (w 0x33457e8a5314da 0x44c290821d10ba 0x1dec426832f122e 0x3144b687a88227))) (q (q (w 0x44c3428119023a 0x44e42c832f122e 0x2d442784a110b5 0xadc2b686a10c42) (w 0x11fc08987750fc2 0x2aa20cac0330dfe 0x876381870b121e 0x14d2163c4a10c51)) (q (w 0x10a409c42d989de 0x10a650f887685d3 0x2294274c6c31166 0x10d432c893a8b8b) (w 0x242c45983948b9f 0x194623385dc872b 0x211c087849907a5 0x103c42c89f301a6))))) (q (q (q (q (w 0x17542a982530726 0xe543148333133a 0x181c27381810176 0x21a42b7889f105a) (w 0x170435e8581086a 0xafc2a682dd0f82 0x225c2ce88e48727 0x18a419982f30726)) (q (w 0x21a40c080bb072a 0x170435e8581086a 0xb7415f854d0f82 0x165a1c9c56f113e) (w 0x211a207c59d0ca2 0x225c12985df06da 0x19bc1c98883081e 0xccc4ce822f05e6))) (q (q (w 0x60405d83950c52 0x15c42a484e70a82 0x227c41684370ae6 0x160421a88690ade) (w 0xb743e085c10d7a 0x26b21b6c2bf0a9a 0x2894531837b0972 0x17744f987c90802)) (q (w 0x1edc12985df0772 0xbb42cd859d112e 0x2674117824b05e6 0x2ec1ca86290666) (w 0x15cc2b884e70302 0x1d64237882d086e 0x21a42b7889f06da 0x170435e8581086a)))) (q (q (q (w 0xb7415f854d0f82 0xbb6084851e845f 0x119c2cb859d0ee5 0x20ec20c884b05da) (w 0x1a84117856d0832 0x18a40c0833305e6 0x15bc2a080bb072a 0x170435e8581086a)) (q (w 0xb7415f854d0f82 0x14d424f8aa2845f 0x15bc17f827d0566 0x2cac31142ed85be) (w 0xdb644f87590e1a 0x21dc44e86bf0951 0x15b42de86a08727 0x12662b78a4e881f))) (q (q (w 0x206c46584330151 0x10dc49b40a9926e 0x166a054c2e30152 0x1a821a1c5930686) (w 0x164a254c56d10fe 0xadc15144b988e2 0x10643fc451f84fa 0x35414145539012)) (q (w 0x16f62ab8b6081ab 0x19460fc882303e1 0x119c21083ad1171 0x1a16159897c8cb3) (w 0x1afe13e82dd1591 0x15fc52f83a709f1 0x167c13044f985be 0x1dbe209891684c3)))))) (q (q (q (q (q (w 0x26323bac4d70329 0x17ea401c8a311f6 0x204e355861d15e6 0x208e3ca85a11099) (w 0x21643bd87a90fd6 0x25b426181f88ef7 0x216405a80c50c42 0x194429b885683f3)) (q (w 0x194642c84c309ae 0x20e432888130ad9 0x88415b87a903f2 0xcc19e833b0452) (w 0x6ec18f877b059e 0x21642ae829b05e6 0x6543ca884c83f3 0xcee42c8109059e))) (q (q (w 0x215c19d8823069d 0x216442e81f90982 0xcec26b88388677 0x7e442c84c110ae) (w 0x248439341f990ba 0xcee42c80b50196 0xef20fcc1f90f51 0x1e4442c43bd81a6)) (q (w 0x1dbc41c44c18226 0x13043fd465190b2 0x1f842c181f88983 0x2d5c3fd84c10ca2) (w 0x111443544c190b2 0x15f2328c2df0d5e 0x56c087477b8a9a 0x1ea656289c08f23)))) (q (q (q (w 0x18e64e782230c71 0x27cc07c88730f3d 0x18e21e8c7bb07a2 0x29d40d485a308be) (w 0x229c182879f0f42 0x1e7a31cca6d1196 0x18e42258a75139a 0x15b434f88bf0f72)) (q (w 0xf4653683d10aae 0x1fae22a845b1429 0x22cc45f857f0c72 0x15bc2b686a10d3e) (w 0x11fc3d187b10aae 0x1eb44cf84f5027a 0x11140cf81fb059e 0xf2c1b18a6d0196))) (q (q (w 0x241a31cc3d10f72 0x67c31c87bb0b3a 0x29ec39f43d187a2 0xa7c54643d187a2) (w 0xd744e946398f4a 0xd7631c89b30efa 0xd7423389cd0f75 0x20144e5435d87a2)) (q (w 0x19b445f89a10f5e 0xdac2ab856d0d3e 0x112c23384070f76 0xd743cf8a7501f2) (w 0xd761e887b514da 0x7843cf86810f75 0x1b4c3d082550fa6 0x67c0d381a90e32))))) (q (q (q (q (w 0x29b41e887b506ba 0x1bc44a48a7b0e7e 0x1eaa0f0ca7d0f4e 0x1afa0f0c1e114e2) (w 0x10921aec2fd01c6 0x1eda1e8c9a3060a 0xc0c1ba41e183c2 0x115422d838a86eb)) (q (w 0x256401d85fa884b 0x18e617f89428077 0x140c2a58aeb0a89 0x2e0058b648a8b) (w 0x1b0212dc25b03c1 0xbec06f468188be 0x29c14185fb0bde 0xadc2ae827d0006))) (q (q (w 0x37e59086fe814f 0x9540f087e90dc9 0x15a40ba835c8507 0x1e1c2c8435d8566) (w 0x22fc55789588bdf 0xc361868563115e 0x7840338061105d 0xca369c24b0132)) (q (w 0x1bf2378c6f70582 0x22dc387471989aa 0x157c4f886730d8e 0x104c37e473f8a06) (w 0xdcc53647878e02 0x101455e844b1196 0x19c43a86ca86e7 0x20dc47c85e50dd2)))) (q (q (q (w 0x232c4528a6d0d92 0x1bac17987070362 0x1bbc48d82110636 0x1c3c18e87110aae) (w 0x9fc164479f803a 0x14341b285df11a2 0x199c3828587092e 0x1ac435b89b3117e)) (q (w 0x10f42bf88350d7a 0xb9c4e283f9085e 0x23e40198a130052 0xbcc38381b10eaa) (w 0x84418d86eb062a 0x155c2b786ef1236 0x1354387831d0e22 0x1ba40f087030dfa))) (q (q (w 0x112c22d8455047a 0x40c153867b0f3e 0x13541b980d301fa 0xc6c37582f30dfa) (w 0x1c3c18e87110e06 0xcc41b8616847b 0x13444eb88cb14da 0x1b0c459840d00da)) (q (w 0x8f437f8a0108b2 0xc6c37586ef05e6 0xc7438887030ade 0x1c64381423d8e1e) (w 0x1c3411e878686e7 0x19941048a6c847b 0x1cfc36182150392 0x137445b84ef0a06))))))) (q (q (q (q (q (q (w 0x104c38085a30e16 0x1c1458784970dfa 0xd0438687070362 0x1c3c381823d05e6) (w 0x8aa104c31d0e22 0x284c01189c509fa 0x76452c8319038a 0x104c38085a303c2)) (q (w 0x1bfc38682090dfa 0x8f419e8341164e 0xca011c6ef1236 0x1bdc2bf820985be) (w 0x1bda115c56f0046 0x96450a423d8412 0xe9c1ac84810c0a 0x8f43b485790662))) (q (q (w 0x85c285822b083e 0x18b4459881b0a1a 0x232c2b686ab0d42 0xbcc38381b11686) (w 0x15bc01186f70de2 0x8c4019422b8aae 0x1bc40d8856d047b 0x8c1b985570dee)) (q (w 0x8f2115c22b05e6 0x243c40d856d0a06 0x6c42ab822b0a42 0x8c37b86f105e6) (w 0x1da42a085348457 0x9661718175047b 0x27cc26f802d07f1 0x156c24e86ff037a)))) (q (q (q (w 0x62c38084450a8e 0x1b2c13282590dd2 0x1bc416f823d02f6 0x1bdc19386eb05e6) (w 0x8ac38885770046 0x193c21c402d8dde 0x15c41d282e38bfe 0x297c421827b049e)) (q (w 0x1a8431688b316e2 0x62c016856d0d56 0x7841b181d9047a 0x1c1c01982df043a) (w 0x148437785770422 0x1bac38184ef04b2 0x1bc41158711064e 0xb617980230dee))) (q (q (w 0x15c41d2818b05c5 0x297c4218769049e 0x1c1c01982df16e2 0x9ec09e86ab0c5a) (w 0x1a84459870309de 0x131437b86f10ada 0x15b435086650e06 0xc9c17986f10ab2)) (q (w 0x8ac38885770422 0x8c01687050dde 0x84455586e88423 0xbcc01687050ab2) (w 0x1bac01186f70de2 0x24341158711064e 0x9242358592805b 0x261405180430126))))) (q (q (q (q (w 0x1b2c1f6859d00fa 0x62c0bd824b0e02 0x18b43b4833102de 0x2aac374856d0d56) (w 0x1564104807d8dd6 0x1bdc37882f30e0a 0x1bbc2bb83250046 0x1c2c1158711064e)) (q (w 0x7820c5c373005a 0x119c48941d983b2 0x1bf420987010413 0xb7c03e855b0dfe) (w 0x1c2c1b9818b0066 0xc9c1928577005a 0x1bbc378822b0e22 0x1f601186f705e6))) (q (q (w 0x8c2095c12b140d 0x107c22e418b85fe 0x9f405d8ade8423 0x1ac0f0422b857a) (w 0x116c045816280d7 0x8f626d81e082c7 0x232a12cc1f90fc1 0x18c0f042bd861e)) (q (w 0x1c7415e873880c7 0xd1c3c242e38e26 0x6164bf8184864b 0xa92193cb410e49) (w 0x3dc41742a59492 0x22c43a5434181da 0xd66530859a868f 0x7821d2c1ef03c1)))) (q (q (q (w 0x69434741d583aa 0x114622885ce88bb 0x17c05183c90125 0x1940d281ff04d2) (w 0x111c1f389d480bf 0x113453a885880cb 0x10d42c041a58896 0x104c3ef41ff85ce)) (q (w 0x1fbc1e4c7e304d3 0x13f62098724889b 0x15de32f86a50a39 0x6a42038ae30899) (w 0x15dc00980f7023a 0xb9c27e444d84ea 0x13f601989750c42 0x13f443582390f9d))) (q (q (w 0x8e60d480331622 0x7bc0de88ef052d 0x78407f84dd04de 0x2274173843507ba) (w 0x1cd442386e510d2 0x2b540f1844b0472 0xecc019844d04fa 0x6a40b7845d04ee)) (q (w 0x3dc08d80b5023a 0x7be0fa81e081ff 0x6142b686a90909 0xebc28c8966830b) (w 0x1b8429b86f309b6 0x144c2cf84b90efe 0x103443441f583c2 0x7d641d81f5109a)))))) (q (q (q (q (q (w 0x256a116c22d0be5 0x269a11cc61d0eda 0xcca1d7c59511d2 0x2d4a1eec2df0566) (w 0x135c441445d8042 0x22fc1df44cd899a 0x6040ba86ea89bb 0x13f434986e889fb)) (q (w 0x6360c686d489fb 0x1c3229bc90103c1 0x7822e7c75902f2 0x60438641d783ae) (w 0x1f5c59a45f38e6a 0x181621e81a9124a 0x231230bc4b70b35 0x110c12285a313aa))) (q (q (w 0x4ee2ce813a8cbf 0x20bc32f8419000d 0x2c7c1b4869b06be 0x7ce0f981e08cbf) (w 0x1e4c32f84170d0d 0x136c0dc465f86be 0x1e0f08325000e 0x6e61af82450cbe)) (q (w 0x24b2003c109000d 0x139c390432588ce 0x136e2ae85fa86bf 0x247a2fdc0cf0ea5) (w 0x111c142465f8b46 0x111e2ae851e850b 0x1e72130c31f04c1 0x1564263451f856e)))) (q (q (q (w 0x1a3e1608ade898f 0x17a01dc55d0075 0x159c456405f8012 0x16ee2ab85ba8d27) (w 0x1a0a352c2bb0fa5 0x155c2bc46838aae 0x1aa609e882a8af3 0x1e5a0f2c4e303c9)) (q (w 0x157447046d58566 0x1bbe0ba88628dc3 0x165a1cac2df0729 0xb7c1cc46f3862e) (w 0xe7e2a0839e8733 0x8da2b4c5690b31 0xacc35f42338466 0x16661598802846f))) (q (q (w 0x8d2311c2bf0c45 0x9f43e142358abe 0x98e13181e08d7f 0x782132c26503c1) (w 0x7140f0426784ce 0x9b613681e0838b 0x782137c26f03c1 0x9740f0427184e2)) (q (w 0x1a603481e084bb 0x782033c06703c1 0x74c0f0406180c2 0x7c60f881e083a7) (w 0x12620f0c1f703c1 0xcbc1b641f78abe 0x126627085d086db 0x1a722e8c26f03c1))))) (q (q (q (q (w 0x18fc15d803305be 0x914320824b04de 0xb2c17847198aba 0x6a42d1835306a2) (w 0x147432e47218796 0x60c34e87190ab6 0x9c431f86990582 0x18ec26a824b04de)) (q (w 0x1a1c1e5801b05ce 0x914003869b0826 0x1d2234cc6410372 0x190428e873d0d52) (w 0x103432e464186c2 0x6c31d84d50c82 0x1a6c20986870796 0x6e12280070372))) (q (q (w 0xa6c59a83250801 0x103432e851d0e7a 0x6a42d1872106a2 0x1a1c34c801b0c7e) (w 0xd841c7869b0826 0xcc0dc8245000e 0x6e618784da8037 0x12ea192c01b105d)) (q (w 0x914289852706c2 0x23cc33d43618c86 0x764154438f864a 0x91411e83608a3b) (w 0x119c1be840086c3 0x149e137835086fb 0x18ee0cc831b0cbd 0x1dc13881a113f9)))) (q (q (q (w 0x190652c838e8c7f 0x1a43204027804e 0x142e28588ce8c83 0x976133825d041d) (w 0x782321c2df15b5 0x894261888303b2 0x13bc2a88289094a 0x227416f836c8cbb)) (q (w 0x197e232868086db 0x27a33dc1d913c5 0xf5a021c0a30086 0x180c21c825709e2) (w 0x28e2ff85c90c9e 0x1cd412bc4451695 0x227421482cf13ce 0x168444f85a3112e))) (q (q (w 0x270c36188b30352 0x1fbc44e8759113e 0x17742d088590e1a 0x10a637d854e87af) (w 0x1726214840d0e95 0x20e442b82e70ee9 0x2cea301c5a310b6 0xf5c01986030b92)) (q (w 0x21ea301c5a10bba 0x22842d1889b0942 0x15b435080cb0b42 0x1ce422280cb035e) (w 0x37c0d48779167a 0x16842ee85a312f6 0x652327c60307ae 0x135c22280cb035e)))))))) (q (q (q (q (q (q (q (w 0x172441c88570e4e 0x6a401986030c9e 0xf5c2ee85a301be 0x65620687de81bf) (w 0x37e1eb80df0fc2 0x47406280470035 0x2bc200dcaf50232 0x3d41c743d780d2)) (q (w 0xe3a2e4cabb023a 0x11c1c7460380c6 0x29ac30140478b92 0x180e1eb81a90b92) (w 0x1f7c3fc864f8f06 0xadc1608b21081a 0xf5c0d4801a8d03 0x268c50087f905e6))) (q (q (w 0x1dcc2b6401b9092 0x6c362891d0d33 0x1d2c21487df0f06 0x14842ab8681081a) (w 0x764155401b9642 0x30e061838e8853 0x1a0653989d906ae 0x1a6e15481e31511)) (q (w 0x1a4508471981f2 0x20d239fc0f90e43 0x10a23a4c43d0886 0xc6439f870f005a) (w 0x1d4e29081d914b2 0xf5c1d98aef0aed 0x1d4c37a87e30352 0x106416082b702aa)))) (q (q (q (w 0x184c15e47538826 0x1f8c435830f09b6 0x136c06989d88eab 0x1dd607c8b1a8edb) (w 0x1cfc3c2c06301fd 0xaa23cbca870f27 0x1f82081c1d70206 0xb0415b87fb0226)) (q (w 0x1e7e035811c8f3b 0x47408c87470185 0x5543fc40c381f2 0x1d1e062838e82ab) (w 0x15340ad815d0b11 0x1f8a0adc2930292 0x57606980f90372 0x6e605b82810529))) (q (q (w 0x54a14ac4191075 0x54e16782df1232 0x217c4338b051551 0x162648c811e8a9b) (w 0x3a41c747a18582 0xbf426d40ef81de 0x4be09780b28f47 0x3e42d48b0b0481)) (q (w 0x1104245847103ea 0x15b2120c8bd072e 0x133c2c482bb0d26 0x21843f180690ab2) (w 0x29d41b580d30f8e 0x11dc4558abd158e 0x20ec0e4824112ce 0x252c01942418196))))) (q (q (q (q (w 0xbcc0348589031a 0x1f8c04d85590b36 0xf3c06987c710c2 0x145c5638a750786) (w 0x22f423b88ab157a 0x1c04426886b0196 0x144c11e84bc831b 0x9040c68967072e)) (q (w 0x26620c6c701109a 0x21843f1824183b2 0x14e2220c5590aba 0xd8411e812f04ba) (w 0x4be2c185130766 0x1f8c16f82fd0ed1 0x26640b789190f42 0xdec0f4853300c6))) (q (q (w 0x101c26a8441025e 0x1f1c42f8a55163e 0x11242fd803307f2 0x1dfc0c6838d0722) (w 0x22f43a780cb1076 0x636380884d10d6 0x14cc26382c11231 0x24640fd436190c2)) (q (w 0x1d4c2a682cf05be 0x217c1b184ef06c2 0x17ec01983f90f8e 0x32c1c683910892) (w 0x1e0c426886b10ce 0xb7c2c443619076 0xd8c1b480290a9a 0x134c01983f90ea6)))) (q (q (q (w 0x21ac43380cb158e 0x213441d818d06c2 0xa614a87010f06 0x1a436e86a50b11) (w 0xf3c3e387e30136 0x22ac55e8a750786 0xa41cb896708ee 0x135c45e874f0196)) (q (w 0x20ec0c6836110ce 0xa543808783109a 0x26e17e88908053 0x18d430080db0d7d) (w 0x15fc2c0857109e2 0xa443440db85be 0x6362fb884c8053 0xca1b0c2e710d5))) (q (q (w 0x12844eb80b50d66 0x22f40c643cf9166 0x1ac0d6448b8e9e 0x272263c11b0232) (w 0x31457144d387d6 0x3e42038721098e 0x1bb228bc32f0efe 0xecc1b08861099e)) (q (w 0x8da29ccb310066 0x1574014872902ea 0x131c069803305fa 0x20ec28b87e30a72) (w 0x213419781570e52 0xa424588690f06 0x2d425086a0846f 0x122e15b86210ada)))))) (q (q (q (q (q (w 0x233a263c1e303cd 0x19a4444838113d6 0x217c303860d0cda 0x131c1d281bd12aa) (w 0x9bc2cf834d13fe 0xd8443084cf0ab2 0x1e5c3f182b70e52 0x7d40c680291076)) (q (w 0x8dc3fe88690066 0x71407f86868a2f 0x6ec18f84c7074a 0x1e5c13782750a2e) (w 0x1ff40fa818d10d2 0x1f1c54440ff846e 0x7d407f806900c6 0x3fe0c682370ffa))) (q (q (w 0x1f8c0ddc48b10bd 0xdec220867b10d6 0x135c2598abd06c2 0x18c41d87c7071e) (w 0xcc014872900d2 0x63411b87fd10d2 0x122a0fac0ff10ce 0x1f8c2ae885f160a)) (q (w 0x2cc408d886b01f2 0x1ca41d9886706c2 0x63443480330052 0x113218fc1f501fe) (w 0x6ec3fe87e30e7e 0x1564265836110d6 0x219c0fa831f10c2 0xcc434818d01fe)))) (q (q (q (w 0xa60148729046e 0x1c0407fc29510d1 0x892014c0290377 0x1a5a0fac289050e) (w 0x157c33688bf0a8a 0x13141c28528844b 0x13bc26486630d16 0xa1e03188d8846f)) (q (w 0x2d7c22581c90969 0x140c33688bf00de 0xfe43e8836880df 0x46c4da81cf08f6) (w 0x29d455e87931662 0x3fc380802901f2 0x11ec54b42898ffa 0xa43e38405039e))) (q (q (w 0x3fc38080691662 0x3fc0348700839f 0xc7c3e38abc863f 0x1c0459889b5039e) (w 0x15b20e7c7fd01fe 0x21b42ab885f09aa 0x46c0ae88af0d3e 0x21b44da874f039e)) (q (w 0xa243f182b70052 0x21a441d8b310066 0x57607f87010ffa 0x100c0b6c70902d9) (w 0x260048784839f 0x1ff407f870102ba 0x64207fc8690f1a 0x1dfc3c1884d01f2))))) (q (q (q (q (w 0xe7416e876882bb 0x28d4272419182de 0xca144c8bf0a0a 0x187439080d30fb6) (w 0xaec1bc856d0d56 0x3fc2ab815d0fc6 0x1d3a18fc02910da 0x15b4355861d0eaa)) (q (w 0x5743f182bb06f2 0xa443680ff0aae 0x2d4321886a86c3 0xd840ab8191022e) (w 0x15b435585c105fe 0x3fc2ab82bb06f2 0xc7c3e3802910da 0x1e34019815d0fc6))) (q (q (w 0x64653385c882bb 0x27c20aec15d10d1 0x5740dd42a5854a 0x6ee138883082bb) (w 0x1160228049080d 0x2a1c024c1d90c81 0x20ec20c870102ba 0x112c26a88ca863f)) (q (w 0x1f1c202885f10d6 0x1f8c15d82ff00d2 0x20ec20c8701063e 0x57407f802910da) (w 0x18c0ae40ff90d2 0xa5438040ff81fe 0x63407fc86901fe 0x295c11c886482bb)))) (q (q (q (w 0x9f401d833109d6 0x18b4160855b05f6 0x7820c6c5c10c3a 0x17a11cc1d9047a) (w 0xb5c592405f80f2 0xa5607582d280f3 0xaee181850d11e9 0x233c478820d0409)) (q (w 0x157c24b89410b0e 0x6fc25242058ade 0x13dc4d8820d89ee 0xf0c5ac42d385ca) (w 0xc0e0de83a485f7 0x9820e3c221038d 0x75428a426193fe 0x641c741d5847a))) (q (q (w 0x20ca007c00f002a 0xbec200401988ca 0xfbc02f86f285f7 0x108432c8a7b0efa) (w 0x17e233830113da 0x6a41eb8295008d 0x6a41a94047863a 0x27b41cb800e852b)) (q (w 0x245400743018cb2 0x88c16582f10c0a 0x1c45d829515da 0x3a003c26f0352) (w 0x9bc46489a707c6 0xc7e2898723047a 0xd4e1f384fb0a75 0x3a1b0c63d12e1))))))) (q (q (q (q (q (q (w 0x10f4007439d8446 0x4dc111849107c6 0x273c00743c38352 0x6660cc87890fae) (w 0x100e4e78a510739 0x10863eb846d001d 0x273c4e88065001d 0x24ac57640658352)) (q (w 0x9bc14a860303e2 0xf0c1118421047a 0x1a41c743c38352 0xb0c378406380c6) (w 0x70c2f4867e8843 0xd7e1af888e8883 0x1d92226c46f0a35 0x10c050807f011e))) (q (q (w 0xfa41f2876480ff 0x64c367407f80fe 0x65c226408f8342 0x110622084f8889b) (w 0x5c0068013071d 0x3840e68692801b 0x6744a3401386de 0x11b60768324802f)) (q (w 0x11ee2ac855d0fcd 0x68c1a8825b16d9 0xb5445485b084b7 0x92216ac5df0c6a) (w 0x13425e84bf06ee 0x12962a986f686ef 0xc8c031825d0471 0x76415782ab01d6)))) (q (q (q (w 0x144c0ec84bc8473 0x3a4031425d847a 0x146400740e9823e 0xc8e289859f0972) (w 0x17e2d0831f00bd 0x144c11e89a70645 0x2c5a18fc26f0b3e 0x11bc2c943238b6e)) (q (w 0x103a259c59d0a26 0xb5c511440f8ab2 0xb0415b87d8896b 0x100456a83588973) (w 0x34c17984da86b3 0x91225fc597080a 0x1d6a030c06100ce 0x1f92033c7f10f46))) (q (q (w 0x166a122c7ed079e 0xb7c12284db05e6 0x10041e689f301a6 0x22f403342458582) (w 0x27cc06982450e1e 0x136c1798358848b 0x1b7a1acc40501a6 0x13163e280cf0942)) (q (w 0x14e384805306f5 0x15b4355861d06b1 0x2a1c2ac87df056e 0x105c20986fd107e) (w 0x9121accad511fa 0x1aac350861d0b82 0x201a122c2c10ada 0x73419144c782aa))))) (q (q (q (q (w 0x1a4c05e80b7021a 0x18b42e082df0c86 0x20fc42088490fbe 0x15b420c86ab108a) (w 0x101406982c1048a 0x2b541bd88fd06d6 0x2de23d80110802 0x2dc26385a11221)) (q (w 0x166a05bc3590052 0x2f653a870f00fa 0x1c944eb81c30069 0xbdc262839f0bce) (w 0xbcc2e088b30cda 0x1a8434f825304aa 0x15b434e87690d56 0x1d2c2ac82df02f2))) (q (q (w 0x1064422883f1092 0x742638421017a 0x137c080863706fa 0x2dc14d8a751356) (w 0x10141fd83590052 0xf341b888fd06d6 0xcc2008ad506f6 0x2de2098218806b)) (q (w 0xb7c2ae848b1079 0x104c42288490fbe 0x2f63b980ff098e 0x5c45981ff0e49) (w 0x15b403486a10b66 0x1bf42ae82b70efa 0x104c20b88490fbe 0x3fa05ec0bd01fe)))) (q (q (q (w 0x1dcc05e40ff882e 0x1f94160843a817b 0x4363f887d912c6 0x7242cd84b703dd) (w 0x187426d844705e6 0x157415b856d0d56 0x10f41fc8363021a 0x27940668b730eca)) (q (w 0x17c471877d00c6 0x34c01a89b30802 0x1bd2086c0bd13e6 0x86608687df0832) (w 0x1bdc16f848b0e05 0x8642ae870f0e16 0x2d9c2fd4245821a 0x3403387370ee2))) (q (q (w 0xfbc101800a8647 0xfe424783ab163e 0x2f44d989f3088a 0x1caa101c10d006a) (w 0xd662ae87330916 0x23c0c98ac30ead 0xb7c05a83590406 0x8ac15c83230c86)) (q (w 0x27cc06982450aa6 0x18b405e80351366 0x15b435585c10c3a 0x4340b382190aba) (w 0x23c2d08596811f 0x1aac30e84db05e6 0x59c10c855d0ada 0x2f44f980d3021a)))))) (q (q (q (q (q (w 0x29d43c3408f8ee6 0x25ba05ec0ff011e 0xe5427e81f30c52 0xfe405a80cf004a) (w 0x8742cd8363096e 0x1c0c01682df09de 0x76438587490e1e 0x185c0f9402d96e6)) (q (w 0x2674559824b05e6 0x941ca87250c52 0xd8c1fc80b5019e 0x16cc41e82df133e) (w 0x106442487cb0e96 0x12942108b73005a 0x19ec4d9871b09be 0x76405e89f30802))) (q (q (w 0x1dcc0478a75006a 0x99404c402d8066 0x34c0bf894a806b 0x1d2c4818849011f) (w 0x104c20287df0ff2 0x22f405b40bd88f6 0x2f601480bd021b 0x1d6c39b86af0dd9)) (q (w 0x12fa0f9c7f11016 0xadc2b686ab0c3a 0xb42cf847b04d2 0x12f205ec0bd02ba) (w 0x34c22382038392 0x15b4355861d080a 0x144c134855d056e 0x2f4014802d047a)))) (q (q (q (w 0x86606c8446817b 0x23a05ec0bd0065 0x2f2047c74b1206 0x23c3ef422b9622) (w 0x25d4209856b080a 0x104c3fc408f817a 0xb418f808f048b 0xde408680290456)) (q (w 0x2da047c033017a 0x23e014808f14ea 0x244205bc8b30881 0x23c05ec2090b3a) (w 0x334192402d805a 0x43613a811f011f 0x3fe016846701fd 0x8ae07c851d0e31))) (q (q (w 0xb423384130051 0x9dc2fd846c84cb 0x5f4035810c84eb 0x296418c410d82de) (w 0x3411c8a8682fb 0xc8e16f886a8573 0xc9613282c10ff1 0x10ea1acc2651091)) (q (w 0x1fe441e85b306c6 0x112413280cb07f2 0xb423b8471001e 0x103a1bec2650dfa) (w 0xecc392883f086a 0x2d406280cd071e 0x1dd4559439f84ca 0x128435486290fbe))))) (q (q (q (q (w 0x9944228725107a 0xc9416f839f05be 0xdf437e82650ff2 0x1dcc192826506b2) (w 0x9940168583149a 0xbcc38c890286fb 0x11e441f85590ed2 0x12ea1e6c265005a)) (q (w 0xeac1d8812f07fe 0x11242fd80cb07f2 0x8f423b8471001e 0x1da2097c00d0a26) (w 0x8e41e489030aba 0x119c3fc82df079a 0xc94132802d08f2 0x127c3bb43b1801a))) (q (q (w 0xf7421a8aa30c52 0xf24481832704fa 0x2c4441e8239025e 0x1fe4192847908ce) (w 0x3401683b104ca 0x9941be88490dfa 0x8ae18e822a864b 0x6141cf806b1481)) (q (w 0x1c9421a82e70896 0x11dc238800904ea 0x1f7c15b855d005a 0x1bf43b982650456) (w 0x616192835904ca 0xe9426181bd0951 0x3b415b806303c2 0x1f7c23d82e7086a)))) (q (q (q (w 0xae43928a8903ce 0x99400488bb04c2 0x3418f826f0b3e 0xc941ac81850dfa) (w 0xb7c4ca418584ca 0x29340bf87f883c3 0x2413a810c8457 0x160c0c2822b0dfa)) (q (w 0xb423b847108f2 0xa407f803304ca 0x6e2014c02d08ce 0xc6c081402d8386) (w 0x138c525863681ff 0x404375418589ce 0x70e13f82d08373 0x6e2115c1d911cd))) (q (q (w 0xecc41741b981f2 0x24d45514265818a 0xacc04d82fd0ace 0x2a1a13ac2df04fa) (w 0x9d415cc7ef0a6e 0x17ea13ac70d1106 0x101419483411616 0x16a4563823903aa)) (q (w 0x3438688bd025e 0x22f43ac817f04ea 0x227423f832f0e1a 0x10bc44f84150e6a) (w 0x14ca097c89d086a 0x1c3406580f3031e 0x7562048759082a 0x11cc2fd812b071d))))))))) (q (q (q (q (q (q (q (q (w 0x32c07983b3157a 0x75420a812b8e1a 0x1cd409784090eb2 0xf72097c89d086a) (w 0x1fbc3ac82fd02fe 0x66c08b81eb01e6 0x1a3454286e500d6 0x2c0c27784a10c52)) (q (w 0xb7c38680cb10ee 0x4bc4238415112e 0x4be44e84350e6a 0x1a020cdc23f0e21) (w 0x2c5414441d581f2 0xcca11fc2ff115e 0xfa400742899486 0xe9c3f542d187ca))) (q (q (w 0x173c182853d0512 0xafc416888b0eb2 0xc762b782df0e1a 0xf9c1f183610d81) (w 0x12ac2af831d0ebe 0x22740978869027a 0x14043f5858a864b 0xe9c31388bf097a)) (q (w 0x1d64182853d015e 0x20b4445871b03b2 0x21a416f870d057e 0x4542fd4329825e) (w 0x158c18e846901f6 0x8f44d983290fde 0x21a409e83251106 0xc76006889d025e)))) (q (q (q (w 0x9544a984ef10ed 0x16942e586e50312 0x10bc2c1831d112e 0x21a438682bf065e) (w 0x1b4a0c4c89d025e 0x1dc103831d8126 0x7ec23a81310a5e 0x1f3451083d5163e)) (q (w 0x2b0c37287c50342 0x13bc25086290d1a 0x225c1fc88771606 0x119c3e480bd018e) (w 0x227416f8189113e 0x21a4197842f108e 0x4c638682bf025e 0x2a0c03f8077105d))) (q (q (w 0xd0430d407f8342 0x67c232845f0bf6 0x158c0bd86d48313 0xfb43f780d30dca) (w 0x6242478a75080a 0x100c44e859d113e 0x62653d8759033e 0x14420ddc06b0375)) (q (w 0x30c3f743259596 0x1b940bd83250566 0x32418283410376 0x112c233865f113e) (w 0x6ee16f8759033e 0x4bc43481890261 0x67c3cf4189885e 0x29ec32f80c90682))))) (q (q (q (q (w 0xc96098812f10d2 0x23dc2ba88a704f1 0x16343138507117e 0x30c3f782b3066e) (w 0xc94372817b04aa 0x227c1d080c9060a 0x222c22584670cbe 0x1d640cf813d105a)) (q (w 0x4bc434813114f6 0x1692061c189112e 0x67c248832f0b06 0x21a421780c30312) (w 0xd213cc131025e 0x1dc10382ef0126 0x18f4099877d0bae 0x123c3e68a21155a))) (q (q (w 0xd64718063033e 0x252c2a089d710ed 0x2d4459811701a6 0x95419b809b0c52) (w 0xb7c01a86e502f6 0x227c4718063113a 0x1fbc159827905fa 0x62444b80c303aa)) (q (w 0x4c40cf8a7b0eb2 0x4bc434832f085e 0x227c3118758806b 0xb74225846708d2) (w 0x1de39a870d0176 0x21a41fb871b0fdd 0xd439a888b025e 0x18ac06985ac8127)))) (q (q (q (w 0x24c3ac80af080a 0x2ec15f85f305ba 0x4bc43480770e1a 0xe2a061c0350e6a) (w 0xc1422d896908fa 0x16c02c875906da 0x211c44f80c30126 0x22742198437017a)) (q (w 0x17cc16e882d1116 0x1cd438680bb057e 0x4bc434803500ee 0x25a414083d280b7) (w 0x116c18288470c6a 0x30c049836d0eb2 0x222c44e8433086e 0xafc2f982dd105a))) (q (q (w 0xd439a870d0176 0x16435a40778b06 0x93c08785c1003e 0x175435e861104a6) (w 0x8bc1ca857d12d6 0x34c43b8b0309de 0x227c44e89f3108e 0x2ec02d889700ee)) (q (w 0x21a438685f3057e 0xb74416888b025e 0x1e7a00fc0350e6a 0x7a44cc405b834e) (w 0x1de1a084070482 0x27940ba83f70fde 0x1194234865f0eb2 0x7c445812f10d2)))))) (q (q (q (q (q (w 0x24e01a8735113a 0x60c24783ed0dc9 0x29d43f783f702de 0x7c445842f0126) (w 0x1cd444e812f10d2 0xa0c4754093806a 0x99443b8b030942 0xc142e2855f1106)) (q (w 0x197c3ac89e502ea 0x211c16e844b08d2 0x5bc1fb40c3912e 0x30c53a84910fde) (w 0x160c44e80930b4a 0x1cd4445832f085e 0x4bc434801f006a 0x3c39183968127))) (q (q (w 0x30e09d81b707ce 0xf7443b8b03058d 0x1fbc066817505fa 0x29d442383410eb2) (w 0x225c44e89f3117a 0x24c44f84670186 0xd439a82dd003e 0x7e217812f10d2)) (q (w 0x178c48581430525 0x205c06b830f0c2a 0xd605d827d0ac6 0x220a049c9b710d1) (w 0x35e0e481d9160e 0x13241a582d30409 0x19b42b7855f092e 0x2c043e0412f917e)))) (q (q (q (w 0x1ac42e088bf01ae 0x1fbc43b89d70d7a 0x11a43ac8171006a 0x2274173856f0896) (w 0x128c1c3810e8263 0x1d642a881710267 0x1704333871b0f82 0x1af435b87ef0bb6)) (q (w 0x34c27789d70f1e 0x15bc098840510ee 0x211c173870d0176 0x2c0c049889d0e6a) (w 0x7f2098c897108e 0x170445988550f16 0x193429486950d1a 0x13bc50a84390a0e))) (q (q (w 0x26cc2fd80fa8277 0x107420f8a191106 0x266c2004143801a 0x54624780cf02a2) (w 0x50c09d83a101f6 0x11fc38d87ef11fe 0x4f42b7882d1116 0x68c217848f07aa)) (q (w 0x7c404889d09de 0xbaa0a1c00d112e 0x33c1b881fb03ba 0x123c51f840115aa) (w 0x28a0c4c00d0346 0xfbc42a878b012a 0x242c45986910742 0x185430c813b1366))))) (q (q (q (q (w 0x255c40b841f1106 0x6243f788ff0736 0x2c0c27781430eb2 0x10bc24783d510ee) (w 0x15bc416888b08fe 0x68c09e889d112e 0x256423801f1012 0x17bc44181d902f9)) (q (w 0x1fbc4dc840706d6 0x17ec3ac88770736 0x112c232845f08d2 0x227444b856f012a) (w 0x29640ec8a78812b 0x1c3404a81308147 0x1b0204ac093113e 0xe942168025138a))) (q (q (w 0x246c18a8263026a 0x220c0ec89b30556 0x26ac1b589df0b22 0x1c6c2178401147e) (w 0x21dc4eb86b10cda 0x22742b7873505ce 0x34049801f1012 0x9413183a48263)) (q (w 0x6f415589c51236 0x296414b8805071e 0x230406b8b011106 0x22fc098844b0cbe) (w 0x275c35e86b10b82 0xb9c42388771606 0x227c2b787350176 0x7c404889d112e)))) (q (q (q (w 0x25415a87ef0126 0x622098c00d0e1a 0x7c40487ef085e 0xa341bf83928277) (w 0x15bc46085ef1432 0x50e44e887709de 0xc640d180cf0105 0x50c44181d914b2)) (q (w 0xad43f788971606 0x11a432f88470e1a 0xad4098813b0896 0x2024386889f012a) (w 0x2812041c093003e 0x2374246800b015a 0x119c21789f31376 0x24c00f88090b42))) (q (q (w 0x2c0d184908017 0x10bc04184670b42 0x2e049801f1012 0x53408283150699) (w 0x2b5421680b1026a 0x641f386c1080a 0x10bc0cc8403091a 0x202413780930b46)) (q (w 0x1cc200cc00b003e 0x68c2014083801a 0x24c2d18019012b 0x66005801f1012) (w 0x13b429d82470485 0x15bc09786b10afa 0x26f420340ad85ce 0x2b43f740b19512))))))) (q (q (q (q (q (q (w 0x168c416888b006a 0xe84232844b04de 0x1d640b8843307ce 0x1c3444e873508d2) (w 0x197c43b8883113e 0x202400580930032 0xb4c4a040ad803e 0xf02067c4970ade)) (q (w 0xe0418885df0116 0x834251858f070a 0x19cc33886650d8e 0xb1406789f10cde) (w 0x13ec0e481d3041e 0x941db83a509da 0x277c1b389c50056 0xad43f780b11372))) (q (q (w 0x157c24b84c9015a 0x9bc416888b1106 0xe84225889f0ade 0x10cc32f887707ce) (w 0x1b9400c84690eb2 0x202444e873507c2 0x24c217800b003e 0xaaa012c00d0e1a)) (q (w 0xae00681d91236 0xac3f782b50069 0x9411e853f09f6 0x168c386873502e2) (w 0x227c00f880904de 0xf9c23487590896 0x24c00580190cbe 0x20c1cd87ee804b)))) (q (q (q (w 0x112c2348759004a 0x2274386889f0032 0x24c00f88090016 0x2c049842f0186) (w 0x98c48d400b908e 0x18a00cc00d0a62 0x9608f811901da 0x32c0ce802b8016)) (q (w 0x21a444e84350e6a 0xd600f88090016 0x2b600483d70e8d 0x2c01a81a90056) (w 0x100a005c01f1012 0x168c032401f8b46 0xfac03d809c8057 0x1ef201ac5eb0096))) (q (q (w 0xb942fc404b9272 0xb7c523406585ae 0x15440ad813280f7 0x176c05d87c10a8e) (w 0x22fc35e85e10b82 0x160435b86670d62 0x125204ec17105ce 0x143c52882e11442)) (q (w 0x141c0b940cf8356 0x4161ef85290a12 0x18603080fd0145 0x2a0c14b804d0605) (w 0x9b4030865d0132 0x27408286e50356 0x199c423882d1116 0x1c435c86910d6e))))) (q (q (q (q (w 0x1c6c3ac81710296 0x2ec2e087bd0fde 0x160435e85e10e1a 0x2274173889709de) (w 0x227a026c00b0126 0x1ef43f7804d1376 0x13bc2c086bd0b82 0x225c00588771606)) (q (w 0xb9c38680bb108e 0x136049889d0e6a 0xa8c463803712c1 0x3641ea80c70f36) (w 0x1944cb81fb0be2 0xc3438a8759059e 0xad42b188170096 0x15bc416888b04fa))) (q (q (w 0x1ac427788471606 0x1efc35e85c10c3a 0x24c222870d10ee 0x220a030c00b112e) (w 0x1fd42fd8a590632 0x112c232845f01ae 0x111444b889d0312 0xeac0a84071917e)) (q (w 0x11a44cb83f9163e 0x205c0308759016a 0x1ac430e80710fde 0x21dc58187bf0d7a) (w 0x225c44e870d0016 0x24c22281a3108e 0x119c4e34061809a 0x1340498061113e)))) (q (q (q (w 0x7d4112404d9012 0x1c6006831680c3 0x189204cc00d041d 0x3448d409d801a) (w 0x35e00680fa8147 0x8e207dc00d0e81 0x3412d4105801a 0x3600685d2825f)) (q (w 0x4c644f84670179 0x2ec173804b0ade 0x24c44e800b0e6a 0x168c04a870d009a) (w 0x4ce404804d0126 0x56c08780cf00b9 0x151c156875902e2 0x2ec02685a30526))) (q (q (w 0x17842e085db0e1a 0x15fc35888bf0d7a 0x2274173800b0ade 0x2b4a02ec0931012) (w 0x81209ac23d03b2 0x21dc09a88830992 0x14fa09ac82d1116 0x121c05884fb047a)) (q (w 0x26e451f83490cbe 0x1b940398075026a 0x9bc2d18403019e 0x1ac445f866d108e) (w 0x52409381250296 0x15fc35e85e102e2 0x2ec44e82e70ade 0x18ec3ac800b0e1a)))))) (q (q (q (q (q (w 0x1fbc041873500ba 0x24c404804d0266 0x27c124808480bb 0x28c11382290086) (w 0x6ac04e83510636 0x4c2021c5a307da 0x136026809300ba 0xcfc3ac80590f21)) (q (w 0x5243f785c10e36 0x12c29a86bd049e 0x210c4b585d90b7e 0x22742778987045e) (w 0x17cc05d82dd10ee 0x20b4445800b0e6a 0x1c3402682bf0126 0xc7202cc897108e))) (q (q (w 0x2ab42978207029e 0xf540fd8b2d025a 0xa143e280c7001e 0x1f342d284670f92) (w 0x2b0c37281a10b96 0x1af435c862d0d22 0x21dc58184ef1086 0x16444e82df088a)) (q (w 0xcbc049800b112e 0x211c386804d057e 0x1fbc38d875880b3 0x222c00583f70cc2) (w 0x17cc38682bf0126 0x4c4026873505ba 0x17602c889d0126 0x190c3ed810b00f5)))) (q (q (q (w 0x2bc3ac871b0fde 0x1af4316861d0b82 0x1114061889f12be 0x1c3415f80930016) (w 0x17444e804d05be 0x314031404d80b2 0x3cc46689b500b3 0x3341a1811e80bb)) (q (w 0x1014076834100c6 0x14a424285010896 0x1ae435d86910cb6 0x21dc58184ef03fe) (w 0x1d640868451113e 0x134005800900ba 0x227442383db0e6a 0x1ce404889710d2))) (q (q (w 0x18e203ac06f0d15 0xb74159823f0c4e 0x195c0d284848107 0x3cc04187ef00de) (w 0x2c5b4855f0eb2 0x220c1ed8187009a 0x15cc4c1406f899a 0x73411980dd017e)) (q (w 0x166451b809b0c66 0x9f416e818705fa 0x1d62041c5670566 0xacc37c8083117a) (w 0x134416888b0016 0x13344418735030e 0x75c1574083913a 0xae2049ca87010b))))) (q (q (q (q (w 0x134037889f0106 0x225c42380730e6a 0xfdc44e406f90d2 0x1282041c1871116) (w 0x21dc5818629016a 0x22743ac88a30136 0xacc041889f117a 0x1cd416e8187009a)) (q (w 0x21a444b884700e6 0x20e0ec82ae80e7 0x1cc04ec2410fdd 0x5b2037c06f009a) (w 0xc3c3ac873d01e6 0xbcc22587190fde 0x1ac445f88b70fea 0xc0444f856f0afe))) (q (q (w 0x22740d4800b1106 0xf5c3be4073809a 0x29ec3ac88a70896 0x15bc2bf86b1117e) (w 0xb9c005805f113e 0x1fba02fc04d113a 0x225c039805f0c06 0x134404889d05ce)) (q (w 0x1ce1a2889c80bf 0x28dc3ac409f912e 0x28e4f988bd01a6 0xacc13e82dd009a) (w 0x227c441856700be 0x1cd4037805f013e 0x1d4296409f9106 0x227a03ac5030abe)))) (q (q (q (w 0x1334441807513e6 0x1b941ef805f04aa 0x211c02680f900b6 0x1bc04f87ef112e) (w 0x5d403d405b8e6a 0x2c53d8759113a 0x1d63f782b3009a 0x21dc0ba82fd05b1)) (q (w 0x22f405187590a82 0x225c03a889f113a 0xacc13e82dd009a 0x16c120805f0fde) (w 0x16e39a806f009a 0x22fc458805d0eb1 0x17e44e893b0d62 0x21a44048735009a))) (q (q (w 0xe04444406f8fde 0x18343368669119e 0xa9203ac4c90c0e 0x22c484409f8ace) (w 0x19ac2f2816502c2 0x16dc2dc85fd041a 0x9f404f81cd0396 0x21c020408b892e)) (q (w 0xe1c2fe83810b6e 0x19bc3328889041a 0xc2c14e89f10cea 0xa5c4aa80b90116) (w 0x14ec162850100ea 0x7141d683b50132 0xe9437283f9037a 0x33401a83a106ce)))))))) (q (q (q (q (q (w 0x112c2f58063003a 0x3b41a084970992 0x21dc0f3891101a6 0x9bc00482611512) (w 0x9f4423882d1116 0x167c3f788830ace 0x16c44e82e71012 0x13445e875902ee)) (q (w 0x1cd4434806f113e 0xc7c02f889e806b 0x202402d8735009a 0xd63f7803510d2) (w 0xd412087970099 0x7a01ac809009a 0x202401a801f8352 0x39a01ac05b009a))) (q (q (w 0x17e13e80b9017e 0x2fc2b98a691305 0x38406e81cb0c52 0x1664451809b0c66) (w 0x22f43ac82fd146e 0x222c00583f7113e 0x9f416e804d105a 0x22740c385670566)) (q (w 0x190a037c0350e6a 0x73430e85c100be 0x257c49f81750d7a 0x9f416e82ff07ee) (w 0x227409885670566 0x20b4445800b07f6 0x16c39a804d0212 0x220c0378869006a)))) (q (q (q (w 0x29fc1798a3280df 0x1cd45b4855f0eb2 0x227422581e3006a 0x1fbc0268a8714ea) (w 0x134a03ac88300de 0x340d682670102 0x22f42f580f903d6 0x1140278075113e)) (q (w 0x16c5438a75080e 0x1fbc07c8035065e 0x116434804d00de 0x3e43908abd00ed) (w 0x13e03787ef009a 0x18cc2a082030b31 0x13445e875905fa 0x227c28982b305ba))) (q (q (w 0x61c445889d07ee 0xd402d873510d2 0x13411e809d008a 0x1d62022c04500b6) (w 0x222c53d889d134a 0x9043f780350e6a 0x13c104889f009a 0x5a01ac05b008a)) (q (w 0x186c076834100c6 0x13401a8809033a 0x13e45e804c808b 0x13408482751139) (w 0x16e0bf8035027a 0x2274204898b0eb1 0x227c01a804d0196 0x16c3ac406f808a))))) (q (q (q (q (w 0x21a4022806f009e 0x38406e85b080b7 0x1fbc039804480eb 0x13402d819f03aa) (w 0x1ce4418897006a 0x1b9203bca7b0099 0x2a6c00a817b050a 0x11405a89730136)) (q (w 0x1340cf81d50fde 0x92c5b84015806a 0x1b04372862700fe 0xa84064817b115e) (w 0x45c06983411296 0x1dc3ac82fd002a 0x119c031889d05be 0x1cc44f839711c6))) (q (q (w 0x159c02282b304fa 0x16c0cf81d50fde 0x564418035009a 0xd2039c07700b5) (w 0x18fc1a0804d0252 0x1ec0bd86e500d6 0x7543f782b30016 0x1340cf889d008a)) (q (w 0x2f444f407b806a 0x1d6444e81bb00f6 0x16c022801500e6 0x227a00ac04d006a) (w 0x16ac4a5405b80f6 0x18a4459857f0a82 0xbf44b48333131e 0x22743ac82df02fe)))) (w 0x424005806f009e 0xacc13e8035027a 0x9043f78869008a 0x27c015009a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,284377893859581741964303672503540174671538277199265798),(3,77380661380305077260435609),(4,118210453250183),(5,118205553811509),(6,140200014872726),(7,14631420108),(8,1491011),(9,933438225492844780379464523783),(10,126458266583093),(11,869281050014056581),(12,9445602265483015618717),(13,5829743150972931858485),(15,1085491219684401305),(17,869299743725125656),(18,118208238657684),(19,7932924201697455186054),(20,17114521721),(21,8892344071654615523481),(22,6247705145132868917073250506399748),(24,17047003262),(25,52),(26,118207969951797),(29,93696215411453565665189895),(30,7261870192367526728186649626689543),(31,32039153918684608174850087),(32,130868802688602808906743815),(33,8892344059559316684945),(34,118205553573941),(35,1148541612991111321),(36,8523364136589280223366),(37,309521885453314470694936059924),(38,118207701516341),(39,123159731699765),(40,91819959591047),(41,69521425910060841983803551),(42,1071984270166900942),(44,10268876937),(45,76775681889600602309566495),(46,118210453299353),(47,28317910084321058956377862564097429696354120278022),(48,37727408516596987676124986114365869545062612246548),(49,10268852361),(50,14610384314609596538926),(51,767577836311457876235734392854),(52,10268778629),(53,10268844169),(54,8301904128510815764552),(56,140200686117036),(58,14647012062339440762884),(59,1013428124329639989),(60,11363757331797856657428),(62,7047480478460130828312),(65,15503646870),(66,12282151047),(71,84122639941766),(73,1035946124077375638),(74,9445818456958974828701),(76,12483674284),(83,51510039270701650262369069227596488723),(84,95044101796685660549055317925282962340846812954607645),(85,130869245478019521155612691),(86,1013428126611611797),(87,96718751334932021088870425),(91,69288544883580419532137510973502431236),(96,3456759802112935742742643007632586147346186261),(99,131951932645510),(104,93091309770781282659573780),(106,51513548157273642612160143722333495302),(107,122060220391556),(108,14647012062339038109700),(109,2329486769000774954205589980249645365086154984430896513028),(111,9482639881463565566110),(114,589386673847065438610858665177499052711982),(116,720663361822580884),(119,87421443301508),(125,1153061707239055532),(127,968380035038961799),(129,118210252169351),(130,1148550411634270361),(131,7896026205551691227270),(137,7896075758891352981590),(138,122060488827037),(145,869283245211238428),(148,1013396238090027144),(149,8523364123395408986136),(151,1153045212618539165),(155,9445746397715199697049),(163,36573843384974869593858077),(169,4462518872524992528125962727432245),(170,105561237364800),(174,1835104),(177,708140088780875086135868735505),(179,819738703185780789),(194,1720444883825246273),(197,7646782895130054670844387771473973),(198,71946919705890198373380075912723603503),(200,100616052613256),(202,100063679012918),(204,9445818456958974828703),(205,1143996227424321560),(215,990879889489035325),(216,548888),(217,224307217989731),(218,216060880781411),(220,968374535332282392),(225,19647332230746031970844692),(226,11611185285),(227,12684927108),(231,69521425950588288814538902),(232,1324114368627269638),(234,968374535937302681),(235,12282290311),(236,15503646887),(237,940927521831035310835316924436),(239,1044962121572868231),(240,864776898751209525),(242,274853519207739438184538759212),(245,968374535937269896),(246,1711437685778645052),(247,127554490237064),(248,127555161342116),(249,475423987040252248200642887733),(251,63473212974265539158703144723340951583),(252,64684652513255174208929847),(253,990895282853224596),(254,1806001728584532012),(258,34897343597550057887119129673395410492580658888748),(260,1148550411634614487),(261,38388006990267039651184700),(264,105784551419035302683590686),(266,21104030033901641661387213545088237624),(267,940931148534693672577527119917),(268,8052884172046511355364877527097348),(269,96718677764131257143500817),(270,594257162650358879229940531224),(271,1148550411701723343),(273,1153054010859167904),(274,8377167518912928885890822242582578),(277,1148544910854709398),(278,30830043591088597041725444),(280,7646782895130054670844387771531317),(282,70622499146272974635121726990330511407),(283,124523971615292470328074313),(285,945896811412502722554310058062),(286,16175145191),(288,127008022913177),(289,1144045712428351662),(290,105561237233728),(299,1013413280990077081),(300,64684652612338216114045014),(302,140203907670199),(303,716156463525953660),(305,12953460909),(307,16174686381),(308,100063679094838),(309,314468810017930061362114166815),(311,16174817457),(312,16174686353),(313,8080394567646874599564),(315,106113409425558),(317,1711436585125814331),(321,68007722723608169332351025),(323,5645379300722706219038),(324,2576168112700127735913859015704608),(327,7220847338065807797775501864902677),(330,9445746381770938777753),(335,122060220211335),(349,115457101809206639930646575),(350,314474553374930038865850195999),(356,130870721258093759498174490),(358,126458737123534),(360,123709689569425),(361,37783433336941040000999469),(362,90552633044032679757586308832677235061417642263887876),(365,93091014645394101443641389),(368,123709890871416),(369,42206680655955148702089181132784861212),(372,995397782834741403),(374,314474552784620701765276704800),(379,14352044306644888551455),(380,4259615214973086965939501976721855834537443372),(381,77380144848951367465296048),(390,124826276897675129070723119),(393,262462633466165444101101944862),(400,126035128867289459990233148),(401,1008859097451700277),(403,85770027999260),(405,1143983578947231797),(406,9371806280889344049310),(410,314474552120375782775898505247),(413,762635747376518423623556849717),(419,115458245516350257065689143),(421,14093884494344268242975),(425,77380144857960215316136109),(426,13208440776058102145091),(427,968374535937269895),(429,765085332285368784425711026229),(430,3210026233041367851037),(431,25502941291),(434,107599010100150317097787465),(436,13691822212),(441,83571004743704),(442,14093884491595489222703),(443,8560329699926480240783),(444,123153423343712),(445,126457663250566),(455,9798992004),(458,126035128867268016493469716),(460,2576175538828136249006849035509780),(461,38388006882151508784439321),(462,9445818456959176261792),(465,113945870734198511432958029),(466,96768164659336),(468,126035128835749417312296977),(471,53174312759677436341651661417473310752),(473,127008022667399),(477,933445177517486532621052477519),(478,51510688419232639882833980058625302578),(479,4259615217133325877717608864581077478777798686),(481,633902075796031328450883387545),(482,309519166034487785762796896316),(484,123157517115446),(485,123708212748441),(487,1032535084664312458078985879608),(488,314474552120375782776435376159),(491,123708011389061),(492,1144014365272825887),(504,15827698258648691277843),(506,1801489334743490578),(507,314474552821352054828417941533),(510,846786653651258483701507989526),(513,1153054010859249824),(529,1801492083522560018),(530,123315119551120690450546719),(531,47152793000966896682016823),(532,15503704247),(533,1400686012485402680),(543,28317776302992558027903688022739890441053253287940),(547,11437526291494960676886),(550,77077876473539612107858073),(551,14093884496543895789647),(558,1365185175439756402694),(561,3456780220052196516919280683034774613589639172),(581,2535600817613446976242041622028341),(588,34894767858756870447681648983888226573354873077804),(590,2535568626940742290180798155210788),(592,126035977494082992298827836),(595,11437373174605322559519),(601,1148550411634614431),(602,1711436584052023349),(604,864791192133902389),(608,140202094542912),(621,11437526295343385714710),(622,4605276767710550536411412497807127082120495134),(628,14130777986341723316284),(636,7708216907519667890909367100678188),(639,15906472125),(645,886403455877005073692398051398),(655,113945944534689999508381741),(658,1416267481397000367316435525618113706220552248),(659,1153054008711561376),(670,314474552895139031673011953689),(679,8322490455),(681,12885426201),(682,15938536383717355175986),(688,1720444884026351671),(690,126452159684713),(692,309511306356250648310832168991),(699,7932789082711437377590),(700,38388007003777839204368440),(701,32040297616812779986280454),(706,1365185175439622160390),(723,93694961046367352297766943),(727,1769950938648330244),(729,131949784834120),(730,111225787599526599590420497),(731,1823994134176776196),(732,1842008532686258180),(733,38388007003777839204630584),(734,115457101795697490986917919),(736,3547445),(737,11806208971939372064785),(739,3547409),(742,126035017979635242799374362),(744,1085495066498482312),(749,3547417),(750,1753113),(751,262470492037476332793191841836),(754,3547423),(756,3252517),(758,3186983),(762,9408924968811085684889),(764,1783483730447679532),(766,1819512527466643500),(767,1842030525603495980),(769,123708011634841),(772,716158662482231443),(773,3121461),(777,14429184023),(781,87971467567254),(782,3547447),(783,1787978535861379090),(784,4464580473187998277652),(785,314465182133594508309005803540),(790,3547457),(791,3285353),(792,15385134061506068627506),(801,11363757335096324431892),(802,3383639),(805,1711436584253612092),(807,869295343665094743),(808,995348298569588789),(809,15034138744),(816,314474552304843223513530892319),(818,3416421),(819,3449189),(822,3383655),(824,3449191),(833,314474553374948058761917800477),(834,38385793119740276307656724),(839,93091752515155400356765716),(840,3481969),(844,1693485409407778872),(845,1035946124547383446),(846,299617156655956192382715035680),(849,1715937986401337400),(852,37783396443433098486734877),(854,314473344153962503114403864593),(855,85766269542453),(864,119860593524856),(870,1153045214430617760),(872,824242854582845560),(875,314473343821745466653385424927),(880,309521582115032403515944443929),(887,314473343821745464454160834589),(892,37783101241484723672686624),(893,38388007003766291043885087),(906,93091014604860055328292869),(907,93696437038111870624899103),(909,123709488029855),(913,1148550411634614491),(925,1013432525396369528),(926,1013428126947205273),(932,1013431426018902040),(937,69823398727694212164689973),(943,1013428127618293917),(944,126458199482487),(945,9371914347487110922366),(947,1013416029299310728),(948,299617156655956193482495164448),(949,139650191532151),(950,767571187035023087434623017013),(951,64683471890091664535527488),(953,16107118697),(954,118209782161471),(956,14362787959),(957,1711436585125773363),(958,1080985970789261444),(960,38388007003780587916345400),(965,1711436585125765173),(967,37783433354930146722947097),(970,14362288225),(972,13577312602188096593959),(974,64683176598057553211367477),(980,77077322972126664818163832),(985,869283245211238424),(992,93091900048575593386844185),(1002,422001315452576165707069563522202468532244),(1003,1153045214363123871),(1005,11437553318590417379350),(1006,1153045214564819104),(1019,2454463750047115090691163769012241),(1026,127008022913159),(1032,38385793119740276307787798),(1034,1080963974248079414),(1035,11437553313092724842521),(1036,139646433435753),(1037,38388007003778938716012600),(1038,86869539627038),(1039,314474553374930038865783070751),(1040,8121098345),(1042,100063679160374),(1043,131949717823593),(1044,13208949690512576405571),(1057,14020088505352482988085),(1106,14093884498194169839678),(1107,14093884498192558907423),(1111,3383607),(1112,14093884498192760234015),(1113,3416445),(1114,51177306242105847413077436796690907142),(1116,9408852909568585900185),(1119,3383679),(1121,309519165702320283398980214801),(1125,38388007003775639510040632),(1127,108203214782563847118823494),(1129,3121473),(1130,96718234826099057001496593),(1131,869283249036984350),(1133,314474552120375780576875241489),(1135,990895282853224581),(1142,122105677222655503525879852),(1146,14093884498194169970750),(1150,131956831363177),(1154,1013398437112578076),(1157,3416373),(1159,1080947481573662744),(1163,7895931627206777421888),(1164,725165861937872960),(1168,93091900341310668878880788),(1169,8322490473),(1171,4340735272338113521495435846844448),(1172,9445881507353287975065),(1177,1040445326731427912),(1179,38388007003775639375806520),(1181,14020097521897922011165),(1182,940927521757234823741596647469),(1184,314470321470415540720478142508),(1186,1013428124329910420),(1190,7708078258839841491549495354630173),(1191,314473645684251975838515740710),(1192,3002106140506260349597222644973585),(1194,11363464596172743024676),(1196,93696104730989123407880230),(1198,11437553318590417379366),(1199,1711437685778513980),(1201,1080963974516547638),(1202,389300641935232441916208542080267184160785),(1204,160950945671164982053786877972),(1210,8322490465),(1211,127004800778294),(1212,96718677547955176494858271),(1216,716156463525953590),(1220,84122572750881),(1222,93696104744499372399837215),(1224,14020088513050473963612),(1225,14020088513050473570349),(1229,8302025743298712887456),(1231,309521583812353561069726695480),(1233,14093884498192089227295),(1236,14093884496544566927454),(1239,2535581006341135292622127065735221),(1241,127008694264015),(1247,139653412757623),(1249,14093884498192089145375),(1250,123708816654469),(1252,1153045213624926303),(1259,14020088513050473963580),(1261,1148550411231420573),(1262,1157557610485874752),(1264,1013397337601654932),(1266,123708816695429),(1268,38388006873161902521286687),(1275,140202632265839),(1276,12282282047),(1279,12685009052),(1282,120960306020484),(1284,1013410532143866004),(1290,262472305979671133941301526556),(1291,716156463525953656),(1293,1873563973359304760),(1294,25502244924),(1295,14020097521898996146236),(1296,1013429776952729720),(1300,1711436584052072507),(1301,108203214755541699464142895),(1304,96718751605150747711701024),(1305,968378385771577503),(1310,124826276740054089982205983),(1325,981899631557910648),(1327,14020088513050138124341),(1332,126035128795205474451865645),(1335,1035951624051941510),(1339,14093884498194371297374),(1341,123709487833241),(1348,126458266828934),(1351,87971199090823),(1353,1144040757646008425),(1363,648557933122297881),(1368,1153061706366836926),(1369,96716463925153882997776413),(1371,72846082459332233862955144),(1378,1148541615004549240),(1383,14093884498192558989367),(1386,14899929223),(1392,14094316844858378477599),(1394,11363739317949035880468),(1395,8892344073304957091960),(1398,9445746381771072995481),(1403,96718751334932021088878623),(1409,131949449257033),(1416,15436030057),(1422,13577312602188096577573),(1428,139646433435745),(1431,122406174444905658178387972),(1433,93091014604860055328366597),(1434,1144019320927789214),(1436,93091900341310668878880793),(1439,105561237299264),(1442,1080969471806218304),(1444,126451958202455),(1445,990895282853224601),(1447,8120991831),(1459,140202430685341),(1468,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a037c1090255 0xa842e080e108ba 0x127430a85430d7a 0x9f415982fd0b02) (w 0x1fbc27784a1135e 0xb7c0ea88771606 0x1bc1b1889d0eb2 0x42400583cb0196)) (q (w 0xd40cf8847027a 0x13400a804f112e 0x82402d400b808a 0x2c03b8759002a) (w 0x404544400b809e 0x64097401581fe 0x182c50f40198346 0x177201ac2e70f82))) (q (q (w 0x15f2022c70d0016 0x1362b7895f16f2 0x13e23f800b0ca5 0x23402dc0c5011d) (w 0x1ce581884680df 0xacc19c88d301b5 0x16c08c407785be 0x55c50b807b850e)) (q (w 0x202443483d70352 0x227c27489c280ff 0x1d6444e800b10b2 0x18c02883a48103) (w 0x164a028c0c500b6 0x4dc170808b878e 0x37c040844b1172 0xb9c022807f0016)))) (q (q (q (w 0x20240278869113a 0x884038408d8fde 0x6a4576829500a2 0x275c2a583fc80a3) (w 0x1a2c45983210c8a 0x2c0c277852f0d1a 0xfe4028824b10ee 0x12441ea8ac50756)) (q (w 0x6a40058859092a 0x202444e82e7112e 0x146022804f10d2 0x110c235808b0f51) (w 0x204046805105c2 0x6a43bc884701be 0x202444e82e7112e 0x1fc3ac80e310d2))) (q (q (w 0x21643f78045009e 0x1252028c7350016 0x1fc0658a0501be 0x20240d4844507ae) (w 0x98c038408190d2 0x2c040805080e3 0x2cd2028c045009e 0x2bb416582f100fe)) (q (w 0x1442d1826f052a 0x20240278869008a 0x11402885a3000e 0x204404804f10d2) (w 0x14602780450016 0x1b9421382d11391 0xfdc1cc8183028a 0xacc44587d7113a))))) (q (q (q (q (w 0xd743ac8197112e 0xbfc00588590e6a 0x1694022804f10d2 0x1fbc028889f065e) (w 0x1be405f807680ff 0x60c12a82f312d2 0x227437283b91562 0x24a451086c1085e)) (q (w 0x20b43eb87dd0922 0xb7444b827d1116 0xd743ac846f032e 0x21a400588590566) (w 0x23b203bc045009e 0x1af429785b704f6 0x183c2e0868d07e2 0x16c3218395006e))) (q (q (w 0xf1201bc2b3016a 0x4641b1816913ee 0x10b4090803707f2 0x65c24783d505a2) (w 0x12740e081bf08de 0xde159827d09de 0x2e417a843f03c9 0x92c32183310a56)) (q (w 0x18b430e85c10d22 0x24435e86b90142 0xb8424488430772 0x7040358037085e) (w 0x230c24e86e5037e 0x20b443b8b0309de 0xb7444b827d1116 0x1141ae8759032e)))) (q (q (q (w 0x227442c82b3108e 0x1de4028873500ee 0x21a403f87ef0016 0x1b3452d4037809e) (w 0xcbc2d287d7092a 0xf2c222819f00a2 0x1140278869006e 0x1b24567889c80ef)) (q (w 0x1d6425384590c3a 0x1fbc42c889f00ee 0x254203bc00b00a2 0xb7c37288771606) (w 0x11bc247889d1442 0x211c0cf889716ce 0x32c0278869088a 0xeac562407f808a))) (q (q (w 0xf3a040c491092a 0x227416f88771606 0x1d6425386151216 0xacc42c807700fe) (w 0x2c02888970fde 0x46201bc847006e 0x9c40358ab700de 0x1f5c573406f832e)) (q (w 0x65c2ce85f50446 0x244170848e80ef 0x1ac55b806f02d6 0x60c37283ed04e2) (w 0x227403b889f07ee 0x1443f7888b032e 0x1140278869006e 0x1bc1ae875880df)))))) (q (q (q (q (q (w 0x1fbc028800b10b2 0x9cc573848e80df 0x67c4f2802f0e76 0xbe06583cb088a) (w 0x285c094860900c5 0x32c0278869005e 0x1674040402f808a 0x187436489a3113e)) (q (w 0x22740178759094e 0x1cd40cf84450796 0x114005885900de 0x1443f7804f10d2) (w 0x1640c8402f806e 0xaa201bc1971412 0x16c08882f303ae 0x1a3431684a111aa))) (q (q (w 0x1cc43b85b50d2a 0x6440d386e5113a 0x5d416e8847112e 0x202401b87590e6a) (w 0x21a401780450c06 0xe441b44051809e 0x804174813907f2 0x227419a889f001a)) (q (w 0x31407582830166 0x5d4028806300d2 0x2c42c873505ba 0x1d643018809112e) (w 0x13c434802f006e 0x3ac0314051808a 0x67c30d819100df 0xbc027886900a2)))) (q (q (q (w 0x8ac2264051808a 0x180c022407381e2 0x1de017804f10d2 0xbc08d808500b5) (w 0x17944b2407f808a 0xcd4364843704a2 0xc144d1845913d2 0xe9415385968103)) (q (w 0x2b1407d8267038a 0x2794040889f0b3a 0x227403f80d30da2 0x67c372873505ba) (w 0x20b40c8816f034e 0x14400588591116 0xdc3ac80771012 0x1140278869005e))) (q (q (w 0x58c2e685de80ff 0x10dc12682510bca 0xcd436486c30866 0xc144d189e90ade) (w 0x1232040c2df02f6 0x4e41748461140a 0x227c2ce800d0402 0x4840cf87350102)) (q (w 0x1b940598119113a 0x1a403580c501d6 0xdc3ac807f00c6 0x2c42c888b105a) (w 0x114017804f10d2 0x2e03b880900a2 0x360d3806b0321 0x32c0c780e90c35))))) (q (q (q (q (w 0xa4c2c28954805f 0x104c0ae404584fa 0x17e42bd8218809f 0x4614d80110016) (w 0xaaa028c04f0015 0x5641644069867a 0xb5c13f834b0612 0x155c34f88bf0d56)) (q (w 0x12c203bc56f0016 0x2a01fc4af007e 0x1dec149407f8832 0x31c03481fa8103) (w 0x1a60d18445100a 0x11a422288df01ad 0x1bac5708ad4810b 0x68c0fd8085018e))) (q (q (w 0x248457286e9059e 0x1d2400580290e22 0x22fc35585c11366 0x872045c70f0d3e) (w 0xfe41b18703051e 0x1c2c387808b016a 0x1a8433289b30e92 0x1c442ab890f0ada)) (q (w 0x1c3a045c00b0052 0x22c37b808d8316 0x243c2b687050362 0x2c01487110aae) (w 0x1bdc01182aa8117 0x8c4387408f8dea 0x1c6c375808f060a 0x15b404586f503b2)))) (q (q (q (w 0x1c442ab890f0362 0x1d4c382800b0052 0x1bfc38580510e0a 0x14603f800b081a) (w 0x1c3c10a84ef0e05 0x1c4428187070362 0x22e37f800b0052 0x1c0c24b8061046d)) (q (w 0x1c44387856f0a06 0x243c385808b0052 0x2c20686ff00a2 0x89411b406180fe) (w 0x1841458703092e 0x140c045870f0ade 0x1bfc014871100a2 0x1c2c005890f081a))) (q (q (w 0xa43f9405180fe 0x77c01340618fc2 0x8f413785d103e2 0xa4428402783b2) (w 0xa442d408b910e 0xe2411d408f9142 0x100a048c61f0846 0x11fc2a985a30246)) (q (w 0x1e2c5bc84b48137 0x1d34014875c813b 0x203401487fa813f 0x2134014886c8143) (w 0x192c22d809c8147 0x252058c2d70696 0xa444940958b46 0x34404040b390a6))))))) (q (q (q (q (q (q (w 0x2484374408185ca 0x1704027870f012a 0x1c442ab856d0d56 0x9c0b386f50052) (w 0x1fc38286ff0dee 0x2c1b9800b00a2 0x6c404640bd80fe 0xa438885570ada)) (q (w 0x23600582c100fe 0x1f418281b90561 0xa438881b10462 0x1bd40ec870f0016) (w 0x155c382856d011a 0xb0403f80290e22 0x1bfc00583730016 0xb5203ec0bd00fe))) (q (q (w 0xe9c325845b0076 0x1a0c15e830f0afe 0x1ecc18682e7017e 0x254201856f0dd2) (w 0x104c027870f0b46 0x1a8434f861d1166 0x1c1c0d8856d0d56 0x1f401487110aae)) (q (w 0x1bdc01381670dea 0x14403f87050dfe 0x1fc00583730016 0x15b428f870e80fb) (w 0x1bd401487110aae 0x144013816700fe 0x1bdc03e83730016 0x1fc00586ff0e0a)))) (q (q (q (w 0x1bac0ec8a3280fb 0x62c17983050dea 0x1c140d8870f0462 0xa438885570ada) (w 0x1f4160807f0dfe 0x1fc00583730016 0x236206800a80fb 0x1f6005840d00f9)) (q (w 0x109205ec07f0e1d 0xe9c00982bd0b72 0x1a0c05c86eb0afe 0x6641738921017e) (w 0x13c04a85a30dd2 0x1aac35085c11166 0x6c402882b70ada 0x1f42ac84cf0e0e))) (q (q (w 0x1c4405e856f0dee 0x1fc00586ff0052 0x10944a08a76817f 0x7b42bf84f50866) (w 0x30e173856f0016 0x199c1f983650409 0x1ac435b80ab0cda 0x2c26780c30d7a)) (q (w 0x250401f40c5892e 0x2ac1d4867107e6 0x31436486c30d8a 0x125c0058559099e) (w 0x72415540ab8bfe 0x21c1b786bd0082 0x19c4285404180ae 0x13d421986c50bbe))))) (q (q (q (q (w 0x1040f6857f0186 0x17fc05585b706de 0x2c2ac84cf0bfa 0x25a020c2e70ade) (w 0x233c51581410706 0x22cc338815f0afe 0x1b0c36285e50b8e 0xc4404488f50d92)) (q (w 0x2c2ac84cf0a1a 0xbea02bc2e70ade 0x21e00784ff08ca 0xd4c02082c50131) (w 0x15c043838d0486 0x5bc4ff801d0e06 0x149c1a686cb071e 0x1bac06980fd0dd2))) (q (q (w 0x25453785a30086 0x40c02780150d36 0x2f405f86f50046 0x6c402886f704de) (w 0x1c4403e84ab0e0e 0x1fc00586ff0052 0x255401d845c802b 0xbfc3ed894d0c86)) (q (w 0x8e16f800b0582 0xbe42ef84811461 0x1062b7844f0862 0xc1437780b103ed) (w 0x1c1c0d8871b0dd6 0x24dc1d3869f117e 0x1c442b78a5f05be 0x15b435088b30052)))) (q (q (q (w 0x1c0400585590582 0xe9c01186f50082 0x15bc16f893714be 0x22cc45f80bd0576) (w 0x1a7c316861d0b82 0xb042b686ab0d42 0x6c40288521002a 0x1f42ac84cf0e0e)) (q (w 0x2c37f80290e22 0x125c169401580fe 0x133c05e856f0e06 0x1bfc014871100fa) (w 0x103400a807f0016 0xa442740158016 0x9c3ef404190f6 0xa444d40278ff2))) (q (q (w 0x105c005404390ae 0x15e014884a80a3 0x20e203ec0151091 0x1704040407f80ae) (w 0x20635088b30d56 0x9e41c8027107d 0x21e00080030021 0x17e40d985550c3e)) (q (w 0x22fc18685610bfe 0x13cc2918433115e 0x188402586070b82 0xb9c59c878f006a) (w 0x15bc00585570586 0xe4087403584fa 0x17e400880d9088e 0x1aac284861d0bb6)))))) (q (q (q (q (q (w 0x134438a856d042a 0x2b94172883d09de 0x155c40782c300f2 0x20f2008c00b04fa) (w 0xe600a800b09a2 0x20e439280850e95 0xb3c2e0801102de 0xe42b686210d56)) (q (w 0x155c00a82c3006a 0x1440ae800b00fa 0x229432a82108023 0xb5c45f83130bfe) (w 0x15e434f80810a12 0x15b42dd82150776 0x4441e84ef09a2 0x15bc2ab880f0586))) (q (q (w 0x2c03e801500fe 0xc06a401180a2 0x6d42f6855507ea 0x136433c86770c5e) (w 0x1a240438090806b 0x17fc2fc81fd0aaa 0xc1c01a84f70936 0x22bc45f830d077e)) (q (w 0x181c2e083a70866 0x2ce43c786210096 0x155c40782c305ce 0xd613e856f0016) (w 0x57400a809b1071 0xd4013404b80a2 0x1f400888450096 0x2c00a805100fe)))) (q (q (q (w 0x11140d78a1e8023 0x1c9441d883d0246 0x2c00a807f0ff2 0x12c42280390d46) (w 0x155c00880b50176 0x2c161801500fe 0x16ca008c05100fa 0xd5428182150a42)) (q (w 0x132c2b6869f0cda 0x1fc00585590586 0x25439240358016 0x168c0cc40398ff2) (w 0x57441c87f90e96 0x1f40288035108a 0x1f7a008c011002a 0x4201ac7f900da))) (q (q (w 0x54420800b0822 0x187c000802c8023 0x17e40d985e90c62 0x16f404e84d10bfe) (w 0x1a7c36489930ada 0x115422d890b1166 0x1b8430a88af0c3a 0x9f418788170736)) (q (w 0x15bc00585570586 0x1c9403480188003 0x1f7c41085b30d06 0x20e441f87f912ee) (w 0x1a0a00cc5210016 0xb600584ef09a2 0xb0c00080191075 0x44028807d0016))))) (q (q (q (q (w 0x20e2000c015101e 0xc3c370815d0072 0x442280270016 0x44028807d002a) (w 0x20a413589a88003 0x22cc33688bf1326 0x15b4350869f0746 0x148428184cb0f02)) (q (w 0x662b7800b0aae 0xd418786e10071 0x574422800b1072 0xb0c00a80010032) (w 0x44028807d0016 0x2c00a807e8003 0x104400a88410002 0x12cc42240018016))) (q (q (w 0x4641f884b0e96 0x13200cc4110015 0xa24459845508b6 0x14f4182862909c2) (w 0xb7c1618179015e 0x15bc00585570176 0x2714499800e804f 0x11a406b8401022a)) (q (w 0x20e441f874b0e4a 0x1fa025c0b5002a 0x2c407804b004e 0x4028807d002a) (w 0xb32025c0bb0032 0x111424885a507c6 0x1c94234875f0326 0x160c01388390e96)))) (q (q (q (w 0x4197805100fa 0x203c02584ab0176 0x5403f80150032 0x1440ae80190016) (w 0x22cc407804c804f 0x18a4270845508b6 0xb0c057853d0c46 0x2a9a025c2df0016)) (q (w 0x1f7c2d2868507da 0x11a438d84450922 0x1d2c392875f0326 0xb7c197804b1072) (w 0x127c24c404b8b06 0x242c459829903b6 0xe9c0e18455117e 0x1bbc33086270c52))) (q (q (w 0x2bc29e83050c46 0x2c2ab82df0586 0x1f7a026c1810ade 0x13441c874b0e36) (w 0x203c02581810d0a 0x9c16f8051002a 0x57403e80010032 0x5400c807f00a2)) (q (w 0x600a86fd0016 0x13bc25080b50729 0x1354427401585be 0x2c12080199072) (w 0x9e0058b110002 0xe2025c8210015 0x16bc0e88b330b86 0x18b430e85c10076)))))))) (q (q (q (q (q (q (q (w 0x112c452894f0d92 0x29407684050db2 0x4240d8806300d6 0x2c2ae82b704fa) (w 0x19242b7830f0002 0x2ada01cc6470bda 0x5ec176404d84e2 0x1443b38b3e80a3)) (q (w 0x1dcc000804d0db2 0x106a026c83d0016 0x20f41bb804d0072 0x26cc3b984c30212) (w 0xa440c8a7b103a 0x16c4918027104a 0x2c00c80010766 0xc9c01587fe8073))) (q (q (w 0x1dcc00082e705be 0x24f445a404d8016 0x18742e088b30076 0x112c45286c90d86) (w 0x18c05280ed080a 0x9f400081090362 0x15bc005855d056e 0x5bc1fb832680a3)) (q (w 0x400581170252 0x185410980b680d3 0x1a406987db1022 0xd6c32182910042) (w 0x15bc00582b704fa 0x1d9c3ff406990e2 0x1354026805100d2 0x207418789230072)))) (q (q (q (w 0x20941d98a7b00b6 0x40148819004e 0x2c1bc800b0032 0xa5200cc00b1622) (w 0x9bc2d18aed065a 0x2514000402794f6 0x13600f88008073 0x3dc0318017071d)) (q (w 0x6200bc61b01da 0xc143a640198096 0x20c42e80f10a4a 0x4240d8800b04ba) (w 0x215c42888530002 0x87c02a405185be 0x62c42e80558a26 0x1443f087790ada))) (q (q (w 0x408481b10016 0x14642b8851047a 0xf5c14a81c70785 0x1fec034c26f0b46) (w 0x215c42d80510982 0x2c0ae879d10a2 0x1d0a028c0190002 0x62c11883d914f6)) (q (w 0x90401481090362 0x112035c00b0002 0x2acc0cf8445035e 0x7cc17f80e101ba) (w 0x16c3f880670eb6 0x408483b314f6 0x170430e862d065e 0x1dac160856d0d56))))) (q (q (q (q (w 0x1a3a033c00b0052 0x4240d886ef00be 0xec13e85c10002 0x15b4355861d05fe) (w 0x19a036c00b0582 0x1dac160856d00d6 0x2c01480010482 0xec116833080d7)) (q (w 0xe43ae83d9131a 0x255405a80a70382 0x4240d882df0c86 0xb6c014876b0002) (w 0x23c00582c104fa 0x2cc02080610073 0x18b430e85c100d6 0x64160856d0d56))) (q (q (w 0xa400082410ed6 0x27fc14a406b8016 0xac13785a3004e 0x4120800b0052) (w 0x229c30984da804f 0x2c53d8745061e 0x1a7c30e88bf0002 0x1f642b6802b8d56)) (q (w 0x9043b580270972 0x1e6000800b0052 0x29ec48c81a903e5 0x2774000800b0806) (w 0x28203ec0010482 0x1ac03e8079004e 0x1d5a013c0190016 0x2c118830514f6)))) (q (q (q (w 0x226400081090362 0x10c2ab82c10ada 0x1240f5406b8016 0x18743b6407986ae) (w 0x15b422586ab0efa 0x1fb415b830f103e 0x226453d875700f2 0x155c03588070352)) (q (w 0x6400580270086 0x2212013c0510002 0x4240d887750462 0x26fc160856d0002) (w 0x2212035c00b0052 0x22cc03587e70046 0x1aac350861d0b82 0x408482c10ada))) (q (q (w 0x26fc045887d0032 0x134035c00b0052 0x14400080271102 0xb3c5a5402782ba) (w 0x1c9c482842f009b 0xb44c88a1f14be 0x216c000856f09de 0x155c2b686a11166)) (q (w 0x2c000879d02ba 0x86c36d4051909e 0x1de41e5800d0e4e 0x1a844cf856d06c6) (w 0x13bc00a82df0c52 0x216c03cc0010016 0x574005884f0f3a 0x11c12c407d8002)))))) (q (q (q (q (q (w 0x217403e87fb122e 0x64000815d00a2 0x29ec3a84051804e 0xb7c1188a1f060a) (w 0x408481b10016 0x203ec6a11166 0x1f403380818482 0x64160806b0ada)) (q (w 0x2c2ab8051004e 0xb3c05681fa80cf 0x264450f871d085e 0x1f643f281a9005a) (w 0x22cc2b780810002 0x2c2ab856d0d42 0x1ffc016871e80d7 0x10cc164849880fb))) (q (q (w 0x15fc09f84f1061e 0xb9c49086830ea2 0x408481b1005a 0x1a7c45f86ab0b82) (w 0x1a84459856f1326 0x9f400585570ada 0x136c00e8074810b 0x287c187877d00ca)) (q (w 0xb8c39587130896 0x6c453d80850e5e 0x20400080290212 0x22cc355861d0a42) (w 0x1a7c2b7830d0d42 0x7600585570ada 0x5c03ac1550015 0x4035801d033e)))) (q (q (q (w 0x34c0568118803b 0x29ec3ad830f09b6 0x743f880750352 0x642b686ab0c3a) (w 0x4033800b0aae 0x7601380510102 0x7415b87530fbd 0x2c02880270102)) (q (w 0x3dc1eb838e803b 0xb4396861b01da 0x1ae00088850352 0x1ac15b86030fcd) (w 0x19c00e886f1002 0x14401380010016 0x18b40598038803b 0x15b435585c10c3a))) (q (q (w 0x2043b58061056e 0x9e00580290116 0x2b41eb87630231 0x9c05080398352) (w 0x64000801d0082 0x57400580510052 0x5e00b80008033 0x16c031898907a1)) (q (w 0xdc07a80eb103a 0xb0416f88250106 0x2c49180010016 0xbcc2148194803b) (w 0x15b408481b10462 0x156c000815d003a 0x153c00580190582 0xd200ec00b0032))))) (q (q (q (q (w 0x740ae800b081a 0x634072401d8032 0x210424f8a5f0d7a 0x15b44aa840d107a) (w 0x15bc0c582df06b6 0x642ad81090362 0xbfc00582b70002 0x9e00c800b0a9e)) (q (w 0x6401ac08d0ff1 0x19e034800080a3 0x160c0ae802700a2 0x62c34c401d803a) (w 0x2c15b81090362 0x23442240278002 0x7600c801d00a3 0x1b7c3a8825511b5))) (q (q (w 0x2054268800d006e 0x2c16080010a42 0xc1401b875080d3 0x15e411884ef12c6) (w 0x6c416f80690ada 0x640ae855b0212 0x2c16085210002 0x1b9c356875a80d3)) (q (w 0x209c3f8800d006e 0x40ae852100d2 0x9a034c00b0582 0x9e00580190ab6) (w 0xf5422581970925 0x25743cc83750eb6 0x39445f8a3d0d22 0x1aac34f86a70c3a)))) (q (q (q (w 0x209c43c888f0ada 0x169403482ff004e 0x4240d8832f0582 0x2c29085830ab6) (w 0x9e000801902ba 0x430180370e89 0xf5c4c0807a80d3 0x1a43ec87430352)) (q (w 0x55c00d40698002 0x1a60ae800b00d2 0x1f424584450099 0x14845a287ff1016) (w 0x40cb800b056e 0xb42068724809b 0x2c5a7800b056e 0xb412f807a805b))) (q (q (w 0x65c02683d7005e 0x640ae800b0ab6 0x6400d80270002 0x209c215401b8016) (w 0xadc00d86fb0e2e 0x642ad802700d2 0x6e00e85210016 0x400581051031)) (q (w 0x7ba00ec00b104a 0x20c01880eb00c6 0x8f400081d9020a 0x88c0b783ae804f) (w 0x1674289821f001e 0x18b401387f30e46 0x8f400e856d0d56 0x2a007c00b0582))))))) (q (q (q (q (q (q (w 0x27e43b4401d8ee6 0x1d5c371817b003a 0xb7c0ec8073001a 0x3c44d88990fda) (w 0x3e00582c10002 0xb600584b31031 0x167410f816f0739 0x207440c85690e46)) (q (w 0x2c160802d1246 0x1034008402d847a 0x9f4355861d0b4e 0x156c007802d0ada) (w 0x640ae801b0582 0x1034422400f8016 0x3e0058019001e 0x1f9440a80151435))) (q (q (w 0x2c160855b0fe2 0x16d43a540118a42 0xb6367875b0ea2 0x15b43508015169d) (w 0x5600582c10ab6 0x1b9c0bd89f90fed 0x1a9c348802d002a 0x3401b801d0ada)) (q (w 0xb04000855b03b2 0x2d3a00ac5210016 0x2c2ad82df0916 0x1abc310402d8032) (w 0x400580b50196 0x12c016854e8063 0x57400780150022 0x1a007c00b0032)))) (q (q (q (w 0x1f643f980078b42 0x226a008c001004e 0x5640387ed008e 0x4400a860302a9) (w 0x57400d800b001e 0x6400581950002 0x154033880c8023 0x54a00ac3fb047a)) (q (w 0xbc13b8a8f020e 0xb9c39c819b088a 0x2284406848b0352 0xfec084887b1136) (w 0x2c00e829b0ab6 0x95a013c00102ba 0xb3c17381e1120a 0x2c3ff880b0916))) (q (q (w 0x1c41a7402d8002 0xbe2d081a9052a 0x153a023cb4f0015 0x188405a80470942) (w 0x144016802f059e 0x742b686a1004e 0x3c00882b7002a 0x40ae855b0036)) (q (w 0x2a007c00b0032 0x16408e4011832a 0x2d2200ac0010232 0x3e0058019001e) (w 0x46a00dc7950015 0xf2400ec0f90092 0x400d83b300b6 0x12ac007800b08fe))))) (q (q (q (q (w 0x12ac205800e804f 0x104c03f402d8016 0x2c255800f005a 0xa4422e8292805f) (w 0x3a023c0010212 0x12600584ab12ea 0xbb424f84830415 0xa442b68413107a)) (q (w 0x12416f823106b6 0x3c00081090362 0x157413e82c10956 0x9c01782ff0016) (w 0x12e268848a804f 0x3a026c40b0015 0x2c01384ab048a 0x5e0ce801680a3))) (q (q (w 0x2c20987950e4a 0x144255800f0002 0x22fc02e834680ab 0x24ec35884130f2a) (w 0x2c255800f00aa 0xbe0008051005e 0x2c028c795001d 0x1664ba800a80ab)) (q (w 0x142017c02f0091 0x1f62024c00b0956 0x9a2028c7fb0482 0x124004805b003a) (w 0x144255800f0016 0x4013802d005e 0x22d405c80c0803b 0x1674422804b163a)))) (q (q (q (w 0x6c4247849107aa 0x9f400582b70212 0x40cb864305be 0x9e253874b08de) (w 0x28a43928b2f0bf9 0x1874013842f088a 0x4240d88841031a 0x1a4435088b30002)) (q (w 0x17044aa80210d4e 0x188415b856d0d56 0xb6005884905be 0xb4001843f0075) (w 0x9f400081090362 0x2554010861d1082 0xadc2b686ab0b82 0x2c42482df0c42))) (q (q (w 0x152401e80268007 0xc534893d085e 0x22cc336869112aa 0x1a7c353861d0b82) (w 0xadc2b686ab0d42 0x212416f884104fa 0x1fe44258b110016 0x6c007815d081a)) (q (w 0xe005801d0ec2 0x118c04681bf1079 0x255416280a50042 0xb3c1788063143a) (w 0x2bb41a7876704c6 0x1f5417980b5025e 0x18742e088b309b6 0x4240d886ab0d42)))))) (q (q (q (q (q (w 0x54069800b056e 0x2a4a013c0010352 0x400588fd000e 0x9c2b64007803a) (w 0x5407780df000e 0x3c0ae81a907ae 0x1d8400080030036 0x2c15b829b003a)) (q (w 0x10c03c80408007 0x21743fd800b13b6 0x4c02382a0800f 0x187413e86a905fa) (w 0x133c2b686ab0b82 0x3e16f800b056e 0xce2009c9e10001 0x118c5348213028e))) (q (q (w 0x4c06984db05ea 0x8400387270172 0x190c00789550e9a 0x213442d833b05be) (w 0x4240d887fb0036 0x1a84429827d0002 0x1aac2e0861d0c5a 0x22c03f84cf0ada)) (q (w 0x743b082b70006 0x1dbc0fc40078016 0xc03f8007065e 0x52001c00b0002) (w 0x1e000819100de 0xfc2a4849709f1 0x167433e85950a02 0x944422801385ee)))) (q (q (q (w 0xccc19c82f304aa 0x1d2c0b785c312f2 0x3401b80070db2 0xd7c04687df1096) (w 0x1a7c31688b30cda 0xb042b686ab0d42 0x2c4400082df0016 0xd402a801b02ba)) (q (w 0xc005801d0ec2 0x652010c00b0a9e 0x84327800b0006 0x10a010c00b0002) (w 0xbcc12a82510026 0x170c4bc89270d3a 0x1c36d874d02de 0x6c426800d006e))) (q (q (w 0x1f84429885d05be 0x1aac31680010006 0x1a7c33686a11166 0x22c03f84cf0ada) (w 0x743b082c10042 0x843fd885b0016 0x1f843ca8112801b 0x8400680010006)) (q (w 0x51c50a40038016 0x13841d3845708a6 0x15e449b88cb0ed2 0x408481b10016) (w 0x7458882ff05be 0x4401a800b0972 0xc00e8761009a 0x36005854f0016))))) (q (q (q (q (w 0x1bec008c08d0e95 0x5407781950016 0x1340ae81a907ae 0x4006800b0006) (w 0x42006c00b0a9e 0xdc01a82c107a2 0x67c0f0816f0016 0x1340ae8001000e)) (q (w 0x2c327800d0006 0x2122006c001001a 0x1372006c00d011a 0x1a7c1d3841f0902) (w 0x15b42bc89371196 0x6c4267800f124e 0xb0442980010212 0x20e417f82df0016))) (q (q (w 0x1d340b78af68023 0x6c4268037000e 0x133c2b686ab0c5a 0x1f8416f82c11072) (w 0x1d8400188510022 0x4006800b003a 0xf5c1de8014800f 0x187400d884d122e)) (q (w 0x20e4267856d0d56 0x7442880030ec2 0x400680070ff6 0xe13e800b056e) (w 0xc3f0801b0225 0x3400080070ff6 0x17fa001c00d10b6 0x1b5c2128077042e)))) (q (q (q (w 0x408481b1060a 0xb7c00582c10ade 0x1a8445986ab0c5a 0x360148b28800f) (w 0x17c02240118016 0x18c17980a50076 0x65c2348117039e 0x23c007809f01e6)) (q (w 0x2d400880a300ae 0x184050832b15ca 0xfec08481b1110e 0x15b435585c10c3a) (w 0x7401489bf0972 0x3e00180010016 0x1cdc328819f03f5 0x11c16783230062))) (q (q (w 0xbfc03687db0076 0x1aac2e0861d04fa 0x7401489bf0ada 0xc1fd80010016) (w 0x4e122800a8023 0x187408480230fbd 0x1a8445986ab0b82 0x4c0c284130002)) (q (w 0x12e42b6869f117e 0x3c00e8029137e 0x164005800307f6 0x12e400887f08027) (w 0x46009800f0016 0xe9c18280071195 0x15bc52f82df0afe 0x1e35088b30016))))))))) (q (q (q (q (q (w 0xbcc09480a90e39 0x266c1bd8053053e 0x1cf4079819708d2 0x15fc21780070e86) (w 0x15bc01182bb05be 0x4240d881850022 0x22cc35585c10c3a 0x15b434f88bf0d42)) (q (w 0x7401489bf0972 0x6400780010016 0xc009815d07f6 0x1f64015880a800f) (w 0x3c009815d000e 0xa44df84b90ada 0x1e005801d0006 0x1c005801d1621))) (q (q (w 0xa840698a88800f 0x7401489bf061e 0xc004827d056e 0x1d2a007c0010016) (w 0x187402e800f009e 0xa44df856d0d56 0x4003801d0006 0x3e23f800b056e)) (q (w 0x4600180170001 0x740058565001d 0x1740088712801f 0x22cc45f893b1162) (w 0x400186a10d3e 0x4c588856c8027 0xc01489bf001e 0x2c15b8007003a)))) (q (q (q (w 0x2c0068002801f 0x24544400d801e 0x34c0008003003a 0x187413e830f0542) (w 0x26fc15b856d0d56 0xc005801d0052 0xc02e875a801f 0x192007c00f0002)) (q (w 0x37431880050c3e 0x116c22a84e3095a 0x206c4ac82a10076 0x4240d8830f103e) (w 0x22cc2e083fb0002 0x1a7c33682350d42 0x1a9c355861d04fa 0x26fc2b782b70ada))) (q (q (w 0x2c00e80030052 0xc02e8712800b 0x92008c0110002 0x2c0088921016a) (w 0x1400088d70006 0x15b435585c1001e 0xadc00e8029137e 0xc1fd80190016)) (q (w 0x211400f883a800b 0x6400284cf0996 0x400183fb0016 0x1401c80a2800b) (w 0xa41fd8001001a 0x16003800b0006 0x2e23f800b0792 0xf5c00a80ed0aed))))) (q (w 0x1f8c00381a90012 0x400180050016 0x3e400e8092800b 0xcc0018001000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h44 h64 h92 h100 h106 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2526963 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3540⟩,⟨⟨Z289,Z4150,Z289,Z289⟩,(R u57 Z1245 57),Z2439,Z3814⟩,⟨Z557,Z1561,Z2806,Z3931⟩,⟨Z789,(R u44 Z1820 44),(R (R Z3184 u58 58) u64 64),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R u37 Z2281 37),Z3596⟩,⟨⟨Z404,(R Z4167 u126 126),Z404,Z404⟩,Z1364,Z2560,Z3859⟩,⟨Z618,Z1589,Z2859,Z3947⟩,⟨Z818,Z1905,Z3300,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z113,(R Z4108 u100 100),Z113,Z113⟩,(R u85 Z1166 85),(R u106 Z2362 106),Z3701⟩,⟨(R Z481 u42 42),Z1407,(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨Z680,Z1641,(R u57 Z2919 57),(R Z3964 u90 90)⟩,⟨Z903,Z1983,Z3339,(R Z4036 u90 90)⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,Z1217,Z2411,Z3774⟩,⟨Z529,Z1515,(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨Z747,(R u101 (R u65 Z1698 65) 101),(R u57 Z3011 57),(R Z3982 u20 20)⟩,⟨Z983,Z2031,Z3458,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4076 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),(R u44 Z2228 44),Z3564⟩,⟨⟨Z308,Z4155,Z308,Z308⟩,Z1290,Z2475,Z3825⟩,⟨Z565,Z1569,Z2815,Z3935⟩,⟨Z794,(R u37 Z1879 37),(R Z3234 u64 64),Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u101 Z2311 101),Z3615⟩,⟨(R u1 Z415 1),(R (R Z1388 u89 89) u92 92),(R Z2567 u58 58),Z3863⟩,⟨(R Z643 u5 5),Z1600,(R Z2880 u64 64),Z3952⟩,⟨Z822,Z1931,(R (R Z3316 u124 124) u126 126),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4112 u100 100) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R u106 Z2373 106),Z3726⟩,⟨Z496,Z1470,Z2650,Z3886⟩,⟨Z694,Z1652,(R u57 Z2923 57),Z3968⟩,⟨Z936,(R u101 Z1988 101),Z3401,(R Z4041 u90 90)⟩⟩,⟨⟨⟨Z181,(R Z4138 u124 124),Z181,Z181⟩,Z1222,Z2415,Z3780⟩,⟨Z539,Z1520,(R u101 (R u85 Z2736 85) 101),Z3918⟩,⟨Z762,(R (R Z1761 u100 100) u114 114),(R u57 Z3015 57),Z3986⟩,⟨Z1021,Z2052,Z3491,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u44 Z2233 44),Z3570⟩,⟨⟨Z335,(R Z4159 u126 126),Z335,Z335⟩,(R Z1310 u58 58),(R Z2484 u108 108),Z3829⟩,⟨Z592,Z1573,Z2832,Z3939⟩,⟨Z806,(R u101 Z1891 101),Z3247,(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4099 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),Z2332,Z3661⟩,⟨(R u65 Z443 65),(R (R Z1393 u89 89) u123 123),Z2616,Z3873⟩,⟨Z651,(R Z1628 u64 64),Z2903,Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z3321,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2392,Z3752⟩,⟨(R Z506 u90 90),Z1501,Z2658,Z3899⟩,⟨Z719,(R Z1657 u92 92),(R u57 Z2927 57),(R Z3973 u114 114)⟩,⟨(R Z959 u20 20),(R u101 Z1999 101),Z3418,(R Z4046 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4142 u114 114),Z247,Z247⟩,Z1227,Z2420,Z3787⟩,⟨Z544,(R (R Z1551 u90 90) u126 126),Z2767,(R Z3922 u20 20)⟩,⟨Z778,Z1784,(R u57 Z3111 57),Z3991⟩,⟨(R Z1037 u92 92),(R u57 Z2080 57),Z3501,(R Z4063 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u44 Z2243 44),Z3577⟩,⟨⟨Z400,(R Z4163 u126 126),Z400,Z400⟩,(R Z1314 u58 58),Z2511,Z3835⟩,⟨(R (R Z614 u92 92) u108 108),Z1584,Z2849,(R Z3943 u20 20)⟩,⟨Z813,(R u101 Z1896 101),(R Z3261 u125 125),Z4015⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4104 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),(R Z2351 u42 42),Z3668⟩,⟨Z465,Z1400,Z2639,Z3877⟩,⟨(R Z668 u69 69),(R Z1632 u64 64),Z2908,Z3960⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,Z3327,(R (R Z4032 u20 20) u126 126)⟩⟩,⟨⟨⟨Z150,(R Z4130 u124 124),Z150,Z150⟩,(R Z1205 u20 20),Z2401,Z3759⟩,⟨Z520,Z1510,(R Z2670 u20 20),(R Z3906 u100 100)⟩,⟨Z728,(R u37 (R u1 Z1672 1) 37),(R u57 Z3001 57),(R Z3978 u124 124)⟩,⟨Z971,Z2024,Z3437,Z4050⟩⟩,⟨⟨⟨Z285,(R (R Z4146 u114 114) u126 126),Z285,Z285⟩,Z1231,Z2427,Z3794⟩,⟨Z548,Z1557,Z2776,Z3926⟩,⟨Z783,(R Z1813 u100 100),Z3166,Z3997⟩,⟨(R Z1041 u92 92),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3521,(R Z4067 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4073,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R (R Z2218 u105 105) u108 108),Z3545⟩,⟨⟨Z291,(R Z4151 u124 124),Z291,Z291⟩,(R u57 Z1248 57),(R u44 Z2442 44),Z3816⟩,⟨Z558,Z1562,Z2811,(R Z3932 u114 114)⟩,⟨Z791,(R u44 Z1827 44),Z3211,Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u37 Z2287 37),Z3608⟩,⟨Z405,Z1365,(R Z2562 u58 58),Z3860⟩,⟨Z619,Z1592,Z2860,Z3948⟩,⟨Z819,(R u37 Z1907 37),Z3310,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4109 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u106 Z2366 106),Z3703⟩,⟨Z486,Z1410,Z2647,Z3882⟩,⟨Z681,Z1642,(R u57 Z2920 57),Z3965⟩,⟨(R Z906 u20 20),(R u101 Z1985 101),Z3341,(R Z4037 u90 90)⟩⟩,⟨⟨⟨Z175,Z4135,Z175,Z175⟩,Z1219,Z2412,Z3775⟩,⟨Z531,Z1516,(R u37 (R u21 Z2716 21) 37),Z3914⟩,⟨Z748,Z1712,(R u57 Z3012 57),(R Z3983 u90 90)⟩,⟨Z984,Z2045,Z3465,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4077 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1069 85),(R u44 Z2229 44),Z3566⟩,⟨⟨Z309,(R Z4156 u124 124),Z309,Z309⟩,Z1291,Z2477,Z3826⟩,⟨Z566,Z1570,Z2823,Z3936⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64),Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u101 Z2317 101),Z3616⟩,⟨Z429,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2594,Z3864⟩,⟨Z645,Z1603,(R Z2881 u64 64),(R Z3953 u114 114)⟩,⟨Z823,(R u101 Z1932 101),Z3317,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4113 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2382,Z3742⟩,⟨(R u106 Z498 106),(R u85 Z1475 85),Z2652,Z3895⟩,⟨Z697,(R Z1653 u92 92),(R u57 Z2924 57),(R Z3969 u100 100)⟩,⟨Z954,(R u101 Z1995 101),Z3408,(R (R Z4042 u90 90) u114 114)⟩⟩,⟨⟨⟨Z184,(R Z4139 u126 126),Z184,Z184⟩,Z1223,Z2416,Z3783⟩,⟨Z541,Z1529,(R u101 (R u85 Z2742 85) 101),Z3919⟩,⟨Z768,Z1765,(R u44 Z3060 44),Z3987⟩,⟨Z1022,Z2053,Z3495,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),(R u44 Z2240 44),Z3572⟩,⟨⟨(R Z352 u69 69),Z4160,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1311 u58 58),(R Z2486 u108 108),Z3830⟩,⟨Z593,Z1574,Z2837,Z3940⟩,⟨Z807,(R u101 Z1892 101),(R (R Z3258 u123 123) u125 125),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4100 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),Z2339,Z3663⟩,⟨(R (R Z455 u89 89) u105 105),Z1395,Z2618,Z3874⟩,⟨Z654,(R Z1629 u64 64),Z2904,Z3957⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),Z3322,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2394,Z3756⟩,⟨Z512,Z1504,Z2659,(R Z3900 u20 20)⟩,⟨Z720,(R Z1658 u92 92),(R u57 Z2928 57),Z3975⟩,⟨Z967,(R u101 Z2000 101),Z3427,(R (R Z4047 u90 90) u124 124)⟩⟩,⟨⟨⟨Z261,(R Z4143 u114 114),Z261,Z261⟩,Z1228,Z2421,Z3789⟩,⟨Z545,Z1553,Z2768,(R Z3923 u90 90)⟩,⟨Z779,Z1808,(R u57 Z3112 57),Z3992⟩,⟨Z1038,(R u57 Z2083 57),Z3505,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4087 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u44 (R Z2245 u42 42) 44),Z3578⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,Z1341,Z2542,Z3841⟩,⟨(R (R Z615 u92 92) u108 108),Z1585,Z2855,(R Z3944 u90 90)⟩,⟨Z814,(R u101 Z1898 101),(R (R Z3263 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4105 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),Z2353,Z3670⟩,⟨Z471,Z1401,(R (R Z2641 u113 113) u123 123),Z3878⟩,⟨(R Z670 u69 69),Z1634,Z2909,Z3961⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z3328,(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z156,(R Z4131 u126 126),Z156,Z156⟩,Z1213,Z2402,Z3762⟩,⟨Z522,Z1511,Z2680,Z3908⟩,⟨Z736,(R u37 (R u1 Z1677 1) 37),(R u57 Z3002 57),(R Z3979 u126 126)⟩,⟨Z972,Z2028,Z3439,Z4051⟩⟩,⟨⟨⟨Z286,(R Z4147 u114 114),Z286,Z286⟩,Z1232,Z2432,Z3797⟩,⟨Z551,Z1558,Z2795,Z3927⟩,⟨Z785,(R Z1814 u100 100),(R (R Z3179 u58 58) u64 64),Z3998⟩,⟨(R u21 Z1045 21),Z2170,Z3522,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1065 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3551⟩,⟨⟨(R Z296 u69 69),(R Z4152 u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),(R Z2459 u64 64),Z3820⟩,⟨Z559,Z1563,Z2812,Z3933⟩,⟨Z792,(R u44 Z1829 44),(R Z3232 u64 64),Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u37 Z2291 37),Z3613⟩,⟨Z406,Z1367,(R Z2563 u58 58),Z3861⟩,⟨Z621,Z1597,Z2863,(R Z3949 u100 100)⟩,⟨Z820,(R u37 Z1910 37),(R (R Z3312 u124 124) u126 126),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4110 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u106 Z2368 106),Z3716⟩,⟨(R u106 Z489 106),Z1447,Z2648,Z3883⟩,⟨Z684,Z1646,(R u57 Z2921 57),Z3966⟩,⟨Z921,(R u101 Z1986 101),Z3349,(R (R Z4038 u90 90) u100 100)⟩⟩,⟨⟨⟨Z178,Z4136,Z178,Z178⟩,Z1220,Z2413,Z3776⟩,⟨Z532,Z1518,(R u37 (R u21 Z2719 21) 37),(R Z3915 u124 124)⟩,⟨Z749,Z1724,(R u57 Z3013 57),(R Z3984 u90 90)⟩,⟨Z985,Z2046,Z3467,(R Z4057 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),(R u44 Z2231 44),Z3568⟩,⟨⟨Z331,(R Z4157 u124 124),Z331,Z331⟩,Z1299,(R Z2482 u108 108),Z3827⟩,⟨(R u44 Z578 44),Z1571,Z2824,(R Z3937 u124 124)⟩,⟨Z797,(R u101 Z1889 101),(R Z3236 u64 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4097 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R (R Z2325 u105 105) u125 125),Z3619⟩,⟨(R u65 Z434 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2607,Z3866⟩,⟨Z648,Z1605,(R Z2884 u64 64),Z3954⟩,⟨Z827,(R u101 Z1933 101),Z3318,(R (R Z4026 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2388,Z3746⟩,⟨(R u106 Z500 106),(R u85 Z1481 85),Z2653,Z3896⟩,⟨Z700,(R Z1654 u92 92),(R u57 Z2925 57),Z3971⟩,⟨Z956,(R u101 Z1996 101),Z3410,(R Z4044 u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4140,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1225,Z2417,Z3784⟩,⟨Z542,Z1540,Z2753,Z3920⟩,⟨Z775,Z1771,(R (R Z3074 u58 58) u64 64),Z3988⟩,⟨Z1034,Z2057,Z3498,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u44 Z2241 44),Z3574⟩,⟨⟨Z353,Z4161,Z353,Z353⟩,(R Z1312 u58 58),(R Z2487 u108 108),Z3832⟩,⟨Z596,Z1580,Z2839,Z3941⟩,⟨Z809,(R u101 Z1894 101),(R (R Z3259 u123 123) u125 125),(R Z4013 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),Z2345,Z3665⟩,⟨Z459,Z1397,Z2619,Z3875⟩,⟨(R Z665 u69 69),(R Z1630 u64 64),Z2906,(R Z3958 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),Z3323,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,Z2398,Z3757⟩,⟨Z515,Z1506,Z2661,(R Z3901 u90 90)⟩,⟨Z723,Z1659,(R (R u57 Z2929 57) u58 58),Z3976⟩,⟨Z969,Z2011,Z3433,(R (R Z4048 u90 90) u126 126)⟩⟩,⟨⟨⟨Z262,(R Z4144 u114 114),Z262,Z262⟩,Z1229,Z2424,Z3792⟩,⟨Z546,Z1554,Z2770,Z3924⟩,⟨Z780,Z1809,(R u57 Z3117 57),(R Z3993 u100 100)⟩,⟨(R Z1039 u92 92),(R Z2086 u42 42),Z3517,Z4065⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4088 u114 114),Z35,Z35⟩,(R u85 Z1104 85),Z2276,Z3579⟩,⟨⟨Z402,(R (R Z4165 u124 124) u126 126),Z402,Z402⟩,Z1346,Z2548,Z3854⟩,⟨(R (R Z616 u92 92) u108 108),Z1586,Z2856,Z3945⟩,⟨Z815,(R u101 Z1901 101),Z3298,(R (R Z4017 u20 20) u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4106 u100 100) u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1154,(R u106 Z2356 106),Z3672⟩,⟨Z473,Z1404,(R (R Z2642 u113 113) u123 123),Z3879⟩,⟨Z671,Z1636,Z2910,Z3962⟩,⟨Z883,(R u37 Z1969 37),Z3331,(R Z4034 u90 90)⟩⟩,⟨⟨⟨Z159,Z4132,Z159,Z159⟩,Z1215,Z2404,Z3763⟩,⟨Z524,Z1512,(R (R (R Z2694 u100 100) u114 114) u124 124),Z3909⟩,⟨Z737,(R u37 (R u1 Z1678 1) 37),(R u57 Z3003 57),Z3980⟩,⟨Z980,Z2029,Z3447,Z4052⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,(R u57 Z1239 57),Z2434,Z3810⟩,⟨Z554,Z1559,(R (R Z2800 u114 114) u126 126),(R Z3928 u100 100)⟩,⟨Z786,(R Z1815 u100 100),(R (R Z3180 u58 58) u64 64),Z3999⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2196,Z3524,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4075,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3563⟩,⟨⟨Z305,Z4153,Z305,Z305⟩,Z1289,Z2470,Z3823⟩,⟨Z564,Z1566,Z2814,Z3934⟩,⟨Z793,(R u44 Z1833 44),(R Z3233 u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u101 Z2304 101),Z3614⟩,⟨(R u1 Z408 1),Z1384,(R Z2565 u58 58),Z3862⟩,⟨Z622,Z1598,Z2866,Z3951⟩,⟨Z821,(R u37 Z1913 37),(R (R Z3313 u124 124) u126 126),(R (R Z4022 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4111 u100 100) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),Z2370,Z3725⟩,⟨(R u106 Z492 106),(R u21 Z1449 21),Z2649,Z3884⟩,⟨Z687,Z1647,(R u57 Z2922 57),Z3967⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1987 101),Z3399,(R Z4040 u90 90)⟩⟩,⟨⟨⟨Z179,Z4137,Z179,Z179⟩,Z1221,Z2414,Z3778⟩,⟨Z534,Z1519,(R u37 (R u21 Z2720 21) 37),(R Z3916 u126 126)⟩,⟨Z751,(R u106 Z1756 106),(R u57 Z3014 57),Z3985⟩,⟨Z988,Z2051,Z3488,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u44 Z2232 44),Z3569⟩,⟨⟨Z333,(R Z4158 u126 126),Z333,Z333⟩,Z1305,(R Z2483 u108 108),Z3828⟩,⟨Z586,Z1572,Z2829,(R Z3938 u126 126)⟩,⟨Z804,(R u101 Z1890 101),Z3237,Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z2329,Z3620⟩,⟨(R u65 Z437 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2615,Z3868⟩,⟨Z650,Z1606,(R Z2885 u64 64),Z3955⟩,⟨Z830,(R u101 Z1934 101),Z3319,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4125 u114 114),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,Z2390,Z3749⟩,⟨(R u106 Z503 106),Z1500,Z2655,Z3897⟩,⟨Z705,(R Z1655 u92 92),(R u57 Z2926 57),Z3972⟩,⟨(R Z957 u20 20),(R u101 Z1997 101),Z3412,(R Z4045 u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4141 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1226,Z2418,Z3786⟩,⟨Z543,(R (R Z1548 u90 90) u126 126),Z2764,Z3921⟩,⟨Z777,Z1775,(R u57 Z3106 57),Z3990⟩,⟨(R Z1036 u92 92),(R Z2060 u100 100),Z3500,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u44 Z2242 44),Z3575⟩,⟨⟨Z374,(R Z4162 u124 124),Z374,Z374⟩,(R Z1313 u58 58),(R u57 Z2490 57),Z3833⟩,⟨(R Z613 u108 108),Z1583,Z2840,Z3942⟩,⟨Z810,(R u101 Z1895 101),(R (R Z3260 u123 123) u125 125),(R Z4014 u126 126)⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u21 Z1142 21),Z2349,Z3666⟩,⟨Z462,Z1398,Z2626,Z3876⟩,⟨(R Z666 u69 69),(R Z1631 u64 64),Z2907,(R Z3959 u126 126)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,Z3325,(R (R Z4031 u20 20) u124 124)⟩⟩,⟨⟨⟨Z148,Z4129,Z148,Z148⟩,(R Z1203 u20 20),Z2399,Z3758⟩,⟨Z518,Z1507,Z2664,Z3905⟩,⟨Z724,(R u37 (R u1 Z1666 1) 37),(R u57 Z3000 57),Z3977⟩,⟨Z970,Z2023,Z3434,(R Z4049 u90 90)⟩⟩,⟨⟨⟨Z284,(R (R Z4145 u114 114) u124 124),Z284,Z284⟩,Z1230,Z2425,Z3793⟩,⟨Z547,Z1556,Z2771,Z3925⟩,⟨Z781,Z1811,(R u57 Z3118 57),(R Z3994 u100 100)⟩,⟨(R Z1040 u92 92),(R u122 (R u106 Z2160 106) 122),Z3519,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u37 Z2278 37),Z3591⟩,⟨⟨Z403,(R Z4166 u124 124),Z403,Z403⟩,Z1363,Z2554,Z3858⟩,⟨(R (R Z617 u92 92) u108 108),Z1588,Z2858,Z3946⟩,⟨Z816,(R u101 (R Z1904 u69 69) 101),Z3299,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4107 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2359,Z3683⟩,⟨Z476,Z1406,(R (R Z2644 u113 113) u123 123),Z3880⟩,⟨Z678,Z1640,Z2911,(R Z3963 u20 20)⟩,⟨Z901,(R u37 Z1972 37),Z3337,(R Z4035 u90 90)⟩⟩,⟨⟨⟨Z172,(R Z4133 u114 114),Z172,Z172⟩,Z1216,Z2409,Z3767⟩,⟨Z528,Z1513,Z2700,(R Z3910 u114 114)⟩,⟨Z745,(R u101 (R u65 Z1692 65) 101),(R u57 Z3010 57),(R Z3981 u20 20)⟩,⟨Z982,Z2030,Z3456,(R Z4053 u100 100)⟩⟩,⟨⟨⟨Z288,Z4149,Z288,Z288⟩,(R u57 Z1242 57),Z2435,Z3813⟩,⟨Z556,Z1560,(R (R Z2804 u114 114) u126 126),Z3930⟩,⟨Z787,Z1819,(R (R Z3181 u58 58) u64 64),Z4000⟩,⟨(R u85 Z1060 85),Z2214,Z3525,(R Z4071 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
