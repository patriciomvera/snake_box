import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2721343 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2214846481) (lf 55531042021381) (lf 59930430971973)) (node (node (lf 15944059559941) (lf 98965710602256) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 117108525703317) (lf 12214255651) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 51132995510293) (lf 8389615725)) (node (node (lf 119307280490633) (lf 138551351017536) (lf 119307280490633) (lf 119307280490633)) (lf 106115557138589) (lf 8255152219) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 47833655336967) (lf 128108608413863)) (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 5167947789) (lf 16040927441)) (node (node (lf 47830836387863) (lf 1597608) (lf 47830836387863) (lf 47830836387863)) (lf 93696104703966975552176150) (lf 122610110881991) (lf 17114579134)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148511) (lf 6241820701) (lf 3178801))) (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 99517145063557) (lf 57729259987013) (lf 15638257833)) (node (node (lf 6493974569610265067656) (lf 11275567132) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 7449747535) (lf 811091)) (node (node (lf 100615985504407) (lf 116560312827956) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023577) (lf 8120901719) (lf 3326211)) (node (node (lf 121506840682645) (lf 14227955796) (lf 121506840682645) (lf 121506840682645)) (lf 140200551866551) (lf 6376054863) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 3277179) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774343) (lf 119311039013063) (lf 1941739)) (node (node (lf 29139004497941) (lf 98966650126366) (lf 29139004497941) (lf 29139004497941)) (lf 12953460911) (lf 5436448785) (lf 8121147479)) (node (node (lf 31338296188949) (lf 126456051843126) (lf 31338296188949) (lf 31338296188949)) (lf 68723570860085) (lf 136903762043093) (lf 3490067)) (node (node (lf 88521357615255) (lf 139653278580836) (lf 88521357615255) (lf 88521357615255)) (lf 106115624304800) (lf 1144036915530088654) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (lf 2214830105) (lf 125907840344261) (lf 13134550210374361710628)) (node (node (lf 86321394720901) (lf 109960827043856) (lf 86321394720901) (lf 86321394720901)) (lf 1532079) (lf 1925325) (lf 17114718439)) (node (node (lf 99516339626117) (lf 14227767331) (lf 99516339626117) (lf 99516339626117)) (lf 33538661720085) (lf 12544182333624451366932) (lf 8389369917)) (node (node (lf 972865490711134356) (lf 14227767363) (lf 972865490711134356) (lf 972865490711134356)) (lf 139101174472861) (lf 6107586587) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 303139) (lf 98531217785703672605851654) (lf 1071984270166769830)) (node (node (lf 9961593105864873598982) (lf 109961363914776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906349229) (lf 14832771277) (lf 130857723298000)) (node (node (lf 30238650327059) (lf 15302197348) (lf 30238650327059) (lf 30238650327059)) (lf 12752183462) (lf 122060287959238) (lf 1040505)) (node (node (lf 120407194820755) (lf 116561655005256) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672799) (lf 68725718556701) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (lf 1026915284316102788) (lf 57729259986953) (lf 16712016101)) (node (node (lf 7674638256168252833928) (lf 10469531676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 14027448519) (lf 2072825)) (node (node (lf 118209782161559) (lf 12080472116) (lf 118209782161559) (lf 118209782161559)) (lf 4094124083) (lf 66526426882073) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 139652204838996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551833759) (lf 6375989279) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (lf 1035923583082487942) (lf 114912455598217) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 13087522846) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 14027432137) (lf 7986798679)) (node (node (lf 84628054144109948558278664) (lf 138550679928886) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723839311901) (lf 136903762043033) (lf 3408153)) (node (node (lf 7010483411371519295630) (lf 138553901154406) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 565315) (lf 6376103969) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 4362346521) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 112711552868493) (lf 136349106503696) (lf 112711552868493) (lf 112711552868493)) (lf 3288702989) (lf 1794243) (lf 17114718383)) (node (node (lf 7822230220957683957892) (lf 1925155) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 14967070875) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 127007083520135) (lf 66527500755045)) (node (node (lf 927837191354318991) (lf 126454038577176) (lf 927837191354318991) (lf 927837191354318991)) (lf 3288719399) (lf 15906480325) (lf 130857454665904)) (node (node (lf 47830836371463) (lf 16644374648) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558581) (lf 999917878962077846) (lf 991297)) (node (node (lf 981886983818403986) (lf 13422649416) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117051) (lf 139103053717709) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 57729259970569) (lf 16712016073)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 16040714439) (lf 2072805)) (node (node (lf 100615985488007) (lf 139650057355316) (lf 100615985488007) (lf 100615985488007)) (lf 8254873627) (lf 66526426865737) (lf 3178761)) (node (node (lf 52231030448159) (lf 15772336214) (lf 52231030448159) (lf 52231030448159)) (lf 1581121) (lf 105785658223678075989245982) (lf 3227973))) (node (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (lf 128104984289447) (lf 8560226109437932765320) (lf 15906676941)) (node (node (lf 46732801122309) (lf 125354929586206) (lf 46732801122309) (lf 46732801122309)) (lf 12953460905) (lf 5839167571) (lf 8121032793)) (node (node (lf 84628054252200188107194376) (lf 109964048269376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570745373) (lf 136903761928345) (lf 3244315)) (node (node (lf 8191210140077751713934) (lf 16912449643) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1614019) (lf 761937) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 106113677910161) (lf 1630279) (lf 108203214755541699262988326)) (node (node (lf 774704907479523460) (lf 86871619387416) (lf 774704907479523460) (lf 774704907479523460)) (lf 7315234853) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 30238247673875) (lf 12080971828) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930791) (lf 103366625961301253300994070) (lf 115457101795695841518534718)) (node (node (lf 50031738740763) (lf 1925187) (lf 50031738740763) (lf 50031738740763)) (lf 35738356244535) (lf 8389369947) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 10773348923200854310916) (lf 8486430125394151096454) (lf 15638257893)) (node (node (lf 44531361882121) (lf 138548666662936) (lf 44531361882121) (lf 44531361882121)) (lf 7449468967) (lf 15906480269) (lf 974931)) (node (node (lf 87421443301523) (lf 105565196386356) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 48934106603593) (lf 3227907)) (node (node (lf 85837127537679366701088780) (lf 139651399532616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115691307167) (lf 1135028616763637916) (lf 3473719))) (node (node (node (lf 40133315338247) (lf 3506553) (lf 40133315338247) (lf 40133315338247)) (lf 96218610196615) (lf 99135754527523827993837576) (lf 893035)) (node (node (lf 29138736029715) (lf 138548935098396) (lf 29138736029715) (lf 29138736029715)) (lf 1369121227842879504) (lf 1712209) (lf 1876149)) (node (node (lf 6715326495144419672198) (lf 109963377180726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466222637210) (lf 5973286937) (lf 3326221)) (node (node (lf 52231030431759) (lf 126459138850916) (lf 52231030431759) (lf 52231030431759)) (lf 106115691421873) (lf 140202699579599) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 647245) (lf 15906480301)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 5839151123) (lf 8523849851)) (node (node (lf 119307817394327) (lf 126456722931776) (lf 119307817394327) (lf 119307817394327)) (lf 139101174472891) (lf 1117012018962432152) (lf 3391773)) (node (node (lf 2214846493) (lf 138555109113976) (lf 2214846493) (lf 2214846493)) (lf 55530505183301) (lf 106993846205060452603936802) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (lf 4362346527) (lf 97926090784102505085681668) (lf 57731139018789)) (node (node (lf 24740957921293) (lf 100065222246416) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 1695949) (lf 69826438291503)) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (lf 29140480991253) (lf 12544200349672429731908) (lf 8389615677)) (node (node (lf 119307817394313) (lf 139650862661696) (lf 119307817394313) (lf 119307817394313)) (lf 139101174472885) (lf 6241869851) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 725166411895472272) (lf 56629748359175) (lf 131407143297191)) (node (node (lf 17043571204103) (lf 105563317338136) (lf 17043571204103) (lf 17043571204103)) (lf 12684992677) (lf 7315628109) (lf 16040927409)) (node (node (lf 30238247673863) (lf 13423149128) (lf 30238247673863) (lf 30238247673863)) (lf 93696104730989123407757334) (lf 122610110881943) (lf 140203706269886)) (node (node (lf 120407194837147) (lf 16913031292) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705591) (lf 8389369933) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 7674638247921714299016) (lf 98966515908636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 5436465167) (lf 811059)) (node (node (lf 118208171548823) (lf 117659824472116) (lf 118208171548823) (lf 118208171548823)) (lf 11511056563710617616408) (lf 5973401625) (lf 3350935)) (node (node (lf 121506840682637) (lf 15772319828) (lf 121506840682637) (lf 121506840682637)) (lf 140200551866527) (lf 8523604055) (lf 3326269))) (node (node (node (lf 9740205138888510980100) (lf 3309947) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 100617059360903) (lf 114912455614601) (lf 1958123)) (node (node (lf 46731190542357) (lf 100066161770526) (lf 46731190542357) (lf 46731190542357)) (lf 11879702673) (lf 5436416017) (lf 8121147447)) (node (node (lf 31337759285257) (lf 12214689846) (lf 31337759285257) (lf 31337759285257)) (lf 35738221977645) (lf 119311441764505) (lf 3522835)) (node (node (lf 122606352326807) (lf 15435915366) (lf 122606352326807) (lf 122606352326807)) (lf 869299194305052832) (lf 1004422578034032798) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (lf 2214830097) (lf 112713432342661) (lf 13134568224772871192612)) (node (node (lf 112709673787525) (lf 116557896908816) (lf 112709673787525) (lf 112709673787525)) (lf 128655344124076) (lf 1695939) (lf 16040911055)) (node (node (lf 117108525670533) (lf 14362001443) (lf 117108525670533) (lf 117108525670533)) (lf 11363464596172608782372) (lf 12544200348022960848916) (lf 68726792364093)) (node (node (lf 972861642219094152) (lf 14228676692) (lf 972861642219094152) (lf 972861642219094152)) (lf 103915996946589) (lf 8255135771) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 118211393167559) (lf 127558852591782)) (node (node (lf 96217938927759) (lf 116558433779736) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 15906513101) (lf 130857723297968)) (node (node (lf 47830836371475) (lf 15436415078) (lf 47830836371475) (lf 47830836371475)) (lf 12752183446) (lf 999917878962077846) (lf 1040449)) (node (node (lf 837756402579759250) (lf 117661166649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 96114251527134608856825886) (lf 139103053766869) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (lf 1026919682631049348) (lf 57729796874309) (lf 15638241481)) (node (node (lf 5570207763) (lf 109961632350236) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 14966989007) (lf 2040037)) (node (node (lf 100615985488019) (lf 15772057652) (lf 100615985488019) (lf 100615985488019)) (lf 8254890043) (lf 5973385289) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 125358687682646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551768223) (lf 8523603999) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 92919001325703) (lf 92919001325703)) (lf 1035927981531652230) (lf 119311039013001) (lf 13429720636300764741676)) (node (node (lf 29139004465157) (lf 109961766567966) (lf 29139004465157) (lf 29139004465157)) (lf 12953460909) (lf 14027432081) (lf 7986798647)) (node (node (lf 84628054252200188107210772) (lf 139650191573046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33538661785629) (lf 136903762026697) (lf 3473689)) (node (node (lf 8191075032088930599054) (lf 139653412798566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 581699) (lf 778321) (lf 3260747)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (lf 88521357631641) (lf 8412634141899923931268) (lf 57731273252903)) (node (node (lf 95118293049477) (lf 138548129792016) (lf 95118293049477) (lf 95118293049477)) (lf 7315267629) (lf 1925339) (lf 16040714415)) (node (node (lf 7822230220957885309060) (lf 16643981347) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608667668) (lf 1761367) (lf 2089087)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 9298023808194401632412) (lf 122060556427418) (lf 3162411))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 127008023109831) (lf 57731273498697)) (node (node (lf 927837191354310790) (lf 10201423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 13758931085) (lf 129757943038128)) (node (node (lf 47832447049751) (lf 16912810108) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 122060220711062) (lf 3162371)) (node (node (lf 981886983952621714) (lf 15772221512) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372719) (lf 121510330736797) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 10846928735012479320070) (lf 57729796874249) (lf 16712016041)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 13893165199) (lf 2072789)) (node (node (lf 118208171532423) (lf 105565330604086) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 48933972287513) (lf 3326217)) (node (node (lf 34636696870935) (lf 136353804124246) (lf 34636696870935) (lf 34636696870935)) (lf 35738356260897) (lf 140202699612375) (lf 3342661))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 8560262138234951729288) (lf 15906676909)) (node (node (lf 86321931657363) (lf 126454441230366) (lf 86321931657363) (lf 86321931657363)) (lf 11879653521) (lf 6107603027) (lf 13872496543862660726840)) (node (node (lf 88520954929301) (lf 116561118134336) (lf 88520954929301) (lf 88520954929301)) (lf 95509714830349899919622172) (lf 1117012018962530504) (lf 3277083)) (node (node (lf 1318945) (lf 16913358972) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 761889) (lf 3342675)))) (node (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (lf 88521223381137) (lf 47834058006599) (lf 108203214782563847118569510)) (node (node (lf 918820095555379332) (lf 10200834072) (lf 918820095555379332) (lf 918820095555379332)) (lf 7315234829) (lf 5436448781) (lf 16040960233)) (node (node (lf 47830433718291) (lf 12215189558) (lf 47830433718291) (lf 47830433718291)) (lf 93694038668630720082395158) (lf 103367511432038939215151126) (lf 140203773386943)) (node (node (lf 10404369013426501156891) (lf 1925315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738356211759) (lf 68725718605909) (lf 3309867))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 99517413531813) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 82209907429028706310520840) (lf 139648178307096) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228243471) (lf 8707854109071898083468) (lf 974899)) (node (node (lf 100615582834835) (lf 12080144436) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 66526426882133) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 117661971955796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 1826911) (lf 3506487))) (node (node (node (lf 40133852209159) (lf 3539321) (lf 40133852209159) (lf 40133852209159)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 909419)) (node (node (lf 46730922074131) (lf 139648446742556) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 5436465225) (lf 1745077)) (node (node (lf 7895918115861830975622) (lf 116560447045686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 8120901657) (lf 3211535)) (node (node (lf 86441664369572614550798358) (lf 15301697636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691421857) (lf 122609976598687) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (lf 1044928033423917192) (lf 745549) (lf 139104127393965)) (node (node (lf 117108525670547) (lf 139648580960286) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 102157552558725185994768402) (lf 8389615707)) (node (node (lf 119307280507017) (lf 12885778496) (lf 119307280507017) (lf 119307280507017)) (lf 103916399665309) (lf 1117012018828214424) (lf 3440925)) (node (node (lf 18144022437905) (lf 139654620758136) (lf 18144022437905) (lf 18144022437905)) (lf 55531042054213) (lf 1876069) (lf 3473749))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 18143888220177) (lf 97926681079912863791333380) (lf 13134568226422340206660)) (node (node (lf 42333143965709) (lf 105562780467216) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 1679555) (lf 69826438094895)) (node (node (lf 117108257235077) (lf 1597475) (lf 117108257235077) (lf 117108257235077)) (lf 33538930286629) (lf 102762089264516544363790356) (lf 68727732019293)) (node (node (lf 720660063086346376) (lf 13422362691) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557073053) (lf 6376087635) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 864779649745649816) (lf 56630687948871) (lf 130857454854342)) (node (node (lf 25840603766799) (lf 10201096216) (lf 25840603766799) (lf 25840603766799)) (lf 15906218149) (lf 7315496973) (lf 16040730801)) (node (node (lf 47830433718279) (lf 14228455508) (lf 47830433718279) (lf 47830433718279)) (lf 93696104730988573316399126) (lf 119311441649815) (lf 8523849849)) (node (node (lf 120407060603027) (lf 17046683715) (lf 120407060603027) (lf 120407060603027)) (lf 34638307647519) (lf 8389369885) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 125905424130181) (lf 57729796874311) (lf 136904835915945)) (node (node (lf 7674638256168252850316) (lf 100066027552796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 6375989319) (lf 679987)) (node (node (lf 100615582834823) (lf 125356405981236) (lf 100615582834823) (lf 100615582834823)) (lf 1531963) (lf 66526426882121) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 136353669906516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015642808479) (lf 6376054815) (lf 3277119))) (node (node (node (lf 9740205143286557491204) (lf 3342715) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 127005875364007) (lf 119310502125705) (lf 1941613)) (node (node (lf 29138736029701) (lf 105563719991326) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 12396576851988690042896) (lf 8523800663)) (node (node (lf 31338296188937) (lf 15772074038) (lf 31338296188937) (lf 31338296188937)) (lf 35738221977629) (lf 136903762043081) (lf 3277079)) (node (node (lf 105014031999119) (lf 15772467302) (lf 105014031999119) (lf 105014031999119)) (lf 106115624206496) (lf 1144036915530023070) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 4362346525) (lf 117111478853765) (lf 130307497435301)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1794255) (lf 16040911023)) (node (node (lf 6641530511650192507012) (lf 15301640227) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608782356) (lf 12544200349672429617172) (lf 14020088513050138345532)) (node (node (lf 972865490711134344) (lf 14362001475) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100905971869) (lf 14967087323) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 417827) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 927828394321764486) (lf 117657945423896) (lf 927828394321764486) (lf 927828394321764486)) (lf 8707709976289488437388) (lf 14027432077) (lf 1071986469257216176)) (node (node (lf 47832446984211) (lf 1376363) (lf 47832446984211) (lf 47832446984211)) (lf 12282282134) (lf 122060287959190) (lf 1024121)) (node (node (lf 981871590655615122) (lf 125357748158536) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405495) (lf 121510733455517) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 44535120437257) (lf 15638241449)) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (lf 12819226767) (lf 16040730831) (lf 2040021)) (node (node (lf 118208171532435) (lf 136351522422836) (lf 118208171532435) (lf 118208171532435)) (lf 4228341787) (lf 8120901717) (lf 3457287)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084410014100092207262) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 3506557) (lf 110512261111943) (lf 110512261111943)) (lf 128104447402149) (lf 8560262142083443769540) (lf 13429788191944845393964)) (node (node (lf 46731190509573) (lf 116558836432926) (lf 46731190509573) (lf 46731190509573)) (lf 11879686289) (lf 14027399313) (lf 7986667575)) (node (node (lf 84628054252196339615170568) (lf 12885450816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570810925) (lf 119311307448473) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 16643981419) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 680003) (lf 778273) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (lf 106113677910173) (lf 8412670170696942895236) (lf 108203214782563847118798918)) (node (node (lf 112711552835717) (lf 139647641436176) (lf 112711552835717) (lf 112711552835717)) (lf 4094009381) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 52232641372183) (lf 8523833439)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 9298010295745849426076) (lf 1810525) (lf 3195179))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 55528894275589) (lf 127008023044231) (lf 66527500755017)) (node (node (lf 1187857) (lf 15771828248) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 15906611405) (lf 1007735)) (node (node (lf 47832446984199) (lf 17047027838) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136309) (lf 1777753) (lf 3187075)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 139103053652125) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144907794593103878) (lf 99135754527527676485877828) (lf 15638012073)) (node (node (lf 84672462880915) (lf 15771861020) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622097) (lf 16040845519) (lf 2072757)) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 66526426865689) (lf 3178765)) (node (node (lf 52228882915351) (lf 138552827412566) (lf 52228882915351) (lf 52228882915351)) (lf 4362592317) (lf 122610245099679) (lf 3227975))) (node (node (node (lf 110511187370117) (lf 3441023) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 8560262142083443769480) (lf 16980484301)) (node (node (lf 99516071190675) (lf 15771877406) (lf 99516071190675) (lf 99516071190675)) (lf 12953460881) (lf 5704933395) (lf 16712016089)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187765) (lf 977398781112287384) (lf 3326235)) (node (node (lf 18144022470681) (lf 17046683755) (lf 18144022470681) (lf 18144022470681)) (lf 1613893) (lf 12986931216839938277408) (lf 3375445)))) (node (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 918828892453732493) (lf 11275534360) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 6241755205) (lf 16040960209)) (node (node (lf 17044108140551) (lf 12886278208) (lf 17044108140551) (lf 17044108140551)) (lf 93696104730989123407855654) (lf 103367511405016791359471638) (lf 17114710238)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356211743) (lf 6241820749) (lf 3326251))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 95119098552453) (lf 1646665) (lf 16712016103)) (node (node (lf 82209907429036952849072136) (lf 86871887822876) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449600047) (lf 1695823) (lf 1007715)) (node (node (lf 118207768879251) (lf 13087703092) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 48934106603545) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 125358553464916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117023) (lf 6376087639) (lf 3522871))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707719) (lf 99135754527527676485861384) (lf 876643)) (node (node (lf 29139004465171) (lf 10603487262) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 5436465169) (lf 8523817079)) (node (node (lf 7896026202252887867526) (lf 117659958689846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 66526426767385) (lf 3457297)) (node (node (lf 86441664369572614550798350) (lf 136354743648356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 869299194305052832) (lf 140202699579551) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 86871082516496) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957384) (lf 745551) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 1376291) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 1744981) (lf 114248139091603012690067514)) (node (node (lf 88520954912905) (lf 15772155968) (lf 88520954912905) (lf 88520954912905)) (lf 139100906021021) (lf 1794139) (lf 3490077)) (node (node (lf 35736342749209) (lf 139654889193596) (lf 35736342749209) (lf 35736342749209)) (lf 46734143692805) (lf 59930162520101) (lf 3490133))))) (node (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (lf 35736342732825) (lf 117111747322053) (lf 13134568226422340206628)) (node (node (lf 9887797121270329483268) (lf 9664225296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532077) (lf 1794253) (lf 13503584176538449985582)) (node (node (lf 117110136316053) (lf 13422362659) (lf 117110136316053) (lf 117110136316053)) (lf 31339638464533) (lf 12544200349672429731860) (lf 8389500989)) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472877) (lf 6376087579) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (lf 864779649745649808) (lf 56630687883271) (lf 130857454854310)) (node (node (lf 43432789811215) (lf 13087473688) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 14027432133) (lf 15906513073)) (node (node (lf 47832447000599) (lf 14362673238) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 122609976533143) (lf 1040509)) (node (node (lf 120409073885339) (lf 17047249022) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672815) (lf 68725718556749) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 44535120453641) (lf 128108608430249)) (node (node (lf 7674638256168252850312) (lf 105563585773596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 7449731143) (lf 13651140118577370775602)) (node (node (lf 118207768879239) (lf 126455917625396) (lf 118207768879239) (lf 118207768879239)) (lf 4228358203) (lf 48934106505241) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 138552693194836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551833775) (lf 8523604047) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (lf 819750800968704134) (lf 119311039013061) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 10603749406) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 14027448521) (lf 8523800631)) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 68723839311925) (lf 119311441666201) (lf 3375385)) (node (node (lf 122606218043535) (lf 136354877866086) (lf 122606218043535) (lf 122606218043535)) (lf 106115489988768) (lf 778333) (lf 3195211)))) (node (node (node (node (lf 106662426886276) (lf 3375457) (lf 106662426886276) (lf 106662426886276)) (lf 2214797329) (lf 117111747289221) (lf 1062977070777794724)) (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 1925327) (lf 17114718415)) (node (node (lf 7822230220957885309074) (lf 15435874339) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363446580124630417428) (lf 121510330671253) (lf 16980484317)) (node (node (lf 972865490711117960) (lf 14362894422) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100905906333) (lf 14832853147) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 811043) (lf 118210990497927) (lf 1908841)) (node (node (lf 927837190414786694) (lf 125354526933016) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 14832738501) (lf 130857723101360)) (node (node (lf 30238650327047) (lf 1925288) (lf 30238650327047) (lf 30238650327047)) (lf 104465886920854) (lf 118761685827734) (lf 1024065)) (node (node (lf 981886983952629915) (lf 126457259802696) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405471) (lf 139103053766813) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 48933166948361) (lf 128108474212521)) (node (node (lf 82814444134824463330082835) (lf 117658213859356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 14966972615) (lf 2039989)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (lf 8254906427) (lf 5973385241) (lf 3522823)) (node (node (lf 1302559) (lf 14362173526) (lf 1302559) (lf 1302559)) (lf 9371806279240076607646) (lf 69825364418591) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824393) (lf 7969930299079227113608) (lf 16980484325)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 941365585509941392) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 13087801408) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723570810909) (lf 136903762026649) (lf 3522841)) (node (node (lf 8191210140627843072142) (lf 16644923512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 811075) (lf 761945) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 106113677910169) (lf 8412670172895966150788) (lf 108203214782563847118798886)) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (lf 3020201997) (lf 1679437) (lf 140203773452463)) (node (node (lf 17044108140563) (lf 17046683683) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 103367511432038939215151174) (lf 8523604031)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 6241869909) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 66527500738633)) (node (node (lf 26939175837705) (lf 136349643374616) (lf 26939175837705) (lf 26939175837705)) (lf 3154436111) (lf 14832738445) (lf 974947)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953558553) (lf 5973401685) (lf 3195139)) (node (node (lf 51131384602653) (lf 138551887888456) (lf 51131384602653) (lf 51131384602653)) (lf 140200686117047) (lf 995415378645057692) (lf 3424567))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 99135164195684672269221896) (lf 136904835670185)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (lf 1369129474381430828) (lf 14966972559) (lf 1876181)) (node (node (lf 118209782145159) (lf 13087719478) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 8120901705) (lf 3244301)) (node (node (lf 52231030431767) (lf 139652339056726) (lf 52231030431767) (lf 52231030431767)) (lf 96716463925156082222497824) (lf 140202699612319) (lf 3342663))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915957412) (lf 8560262142083443753096) (lf 16980484269)) (node (node (lf 117108257235091) (lf 136350046027806) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 6107619411) (lf 16712007896)) (node (node (lf 88520954929289) (lf 125357211287616) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187741) (lf 1117012018962530456) (lf 3375389)) (node (node (lf 18144022470673) (lf 17047576702) (lf 18144022470673) (lf 18144022470673)) (lf 46734412161093) (lf 6913040483) (lf 3391829)))) (node (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 106113677893777) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 7315497029) (lf 16040960177)) (node (node (lf 30238650343447) (lf 1376323) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730989123407855638) (lf 103367511432038939215052822) (lf 17114710206)) (node (node (lf 87421711769747) (lf 16644595832) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956087) (lf 8389369941) (lf 3440943))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 125905692598437) (lf 48933166964805) (lf 15638257865)) (node (node (lf 114909770817673) (lf 10469269532) (lf 114909770817673) (lf 114909770817673)) (lf 91277957943850287122137102) (lf 5436465223) (lf 1007699)) (node (node (lf 87421443301511) (lf 109963242962996) (lf 87421443301511) (lf 87421443301511)) (lf 66524279119897) (lf 5973401673) (lf 3293443)) (node (node (lf 121506840682651) (lf 126458065109076) (lf 121506840682651) (lf 121506840682651)) (lf 105015911309471) (lf 8523604059) (lf 3277113))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 114912455614661) (lf 1007723)) (node (node (lf 46732801122323) (lf 11275583518) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783057) (lf 5436448841) (lf 8121147495)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 119311441764553) (lf 3522833)) (node (node (lf 86441664369572614550765582) (lf 138553766936676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115624304816) (lf 140202699514015) (lf 3457353))) (node (node (node (lf 1155085) (lf 11275468816) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 745539) (lf 1957999)) (node (node (lf 99516339658901) (lf 12080021539) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 51132995624981) (lf 2072701)) (node (node (lf 119307817394325) (lf 136352327729216) (lf 119307817394325) (lf 119307817394325)) (lf 106115557138605) (lf 6376104027) (lf 3522845)) (node (lf 2214846489) (lf 55531042086981) (lf 55531981545509) (lf 3539285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26a237ec65f0df9 0x145a4ffc5570a9a 0x145a500c41f0a7e 0x26ea501c4250b82) (w 0x2502c54d0a82 0xc52503c12d026a 0x146a084c1090482 0xeec1454a0989e2)) (q (w 0x21a440f4a0b8762 0x147c35c8518941b 0x1d9c3a588010a33 0x17142a1851f82de) (w 0x17142a18518941f 0xbdc074830c9423 0x28562ec85289427 0x1f6450bc8731001))) (q (q (w 0x286e43987b29433 0x5ac18f8a1d8ece 0x28860748a1f85ee 0xcba433c86910cd) (w 0xa2c1e3871f0596 0x288e388837d071e 0x1ccc39a87890471 0x9bc1ee4a258002)) (q (w 0x49c29e816a84df 0x28a650b8766944f 0x1b1428d4a2b8a36 0xbdc18f4a2d8d76) (w 0x141a518c133145f 0x14b2519c4f10a72 0x21cc4384a358286 0x28de070830c90e3)))) (q (q (q (w 0x2512508c1211421 0x27e251cc94f0cde 0x28f63678a3b8daa 0x28fe1d783b90515) (w 0x1852520c2170319 0x15c44d44a438bee 0x15b44e24a458ade 0x22aa523ca45136a)) (q (w 0x291c45b88a90ad6 0x1de64348778948f 0x292640088730fe9 0x292e3d588550ef5) (w 0x7a2526c8690f91 0x21cc4074a4f877a 0x294e524850894a3 0x2956278853b0a2e))) (q (q (w 0x21263a588490d8d 0x1eaa52bc6570ded 0x10bc02a47ab90aa 0x29661de872080ab) (w 0x296e41788471009 0xc7452eca1b0f4d 0x2986344871e94bf 0x23cc47d8a63876e)) (q (w 0xf241934a6591c6 0x29a6360860894cf 0x1fda535c3c90655 0x29be4088a6d90d2) (w 0x13c429b85f50a0a 0x25c432789768a0b 0x29444004a71923a 0xcd41874a518bea))))) (q (q (q (q (w 0x6f4525831094e7 0x205640b881494eb 0x29361eb8a4d0f51 0x162e2c583510339) (w 0x29de4c18a6b12a5 0x29e63a287a9061d 0x1fe253dc42d0a5d 0x29f63bd87f990aa)) (q (w 0x293a53fc1bd0a16 0x29bc2fa4a4f842e 0x2a062a6850d14df 0x14c62ee842f0a61) (w 0x22f252ac6e114a9 0x194437b4a83843a 0x161c2c185f4950b 0x2a1e172828a8b07))) (q (q (w 0x2a2649f85711299 0x2a2e4e18a0b1391 0xade15d82b70639 0xf9a546c4070a21) (w 0x84c0f54a8f85e2 0x29ce17b8a7283d7 0x1b3c548c6c9129d 0x253408389c49527)) (q (w 0x2a5e3378710952b 0x27123bec7470ef9 0x2a6e3648a998da6 0x2a7636a86d31281) (w 0x12043cd880d0fd9 0x1b244a64a9f8506 0x9741964aa18daa 0x2a9617883de9547)))) (q (q (q (w 0xc52553c42f001d 0x1a443554aa98476 0xef41f24aab8cde 0x1d0c3ce4aad842e) (w 0x3fc49c479d8506 0x297c5394aaf843a 0x21a44294a5f866a 0x1b5446c4ab18f52)) (q (w 0x297a557caaf1186 0xc9a52fc2f70dc6 0x27ea559c3b504ba 0x177451a4ab58dca) (w 0x11cc2538474946b 0x2ae614e828a956f 0x3a55dc8690f51 0x19d4388499f933e))) (q (q (w 0x205c3d74abd8b6a 0xc3c560c7fd157f 0x2b0e17b83310a12 0x2b162b3857113a5) (w 0x2b144da85691355 0x208c42387fa958b 0x2b263048509158f 0xa2a565c257064d)) (q (w 0x1bdc45b4acd8782 0xc44362850a959f 0x2b4e40b87fc95a3 0x2a9a56ac59f1171) (w 0xbc413f4aa787e6 0x2b66536885295af 0x21cc4144adb8a12 0x2b7610b81849053)))))) (q (q (q (q (q (w 0x142256fc66f0d55 0x1e6c1414ae18d8a 0x2b8e26886988f37 0x9fa0d2c1a50b25) (w 0x8ec13f4ae585ce 0xbc41f24ae785ca 0x19dc17386b295d3 0x23a6474800e95d7)) (q (w 0x1aaa576c5a50379 0x195413f8aef854a 0x1954178827c95e3 0x8741c483e695e7) (w 0x2bde42a886a95eb 0x1bda546c5b31519 0x271a57cc5350c42 0x22aa57dc9b70a96))) (q (q (w 0x249257ec8a90a96 0x63a57fc9230a96 0x1b141864b0181fa 0x1f7642a87dc9607) (w 0x21543db4b059026 0x2c1e42787388f6f 0x1fa2584c0010f2e 0x2c1e2408001160e)) (q (w 0x1fa2585c2f70615 0x170c28b4b0d909e 0x1f6a588c6e5161f 0x9fa589c7f710d2) (w 0x16bc2c94b1580de 0xbdc18e4b178346 0x2c6e37383311633 0x2c761be838f0515)))) (q (q (q (w 0x1f923a0c7430e81 0x1d0e240875510ba 0x140c58fc6c10c09 0x1d163a287f7103e) (w 0x1eec40fc817100d 0xe7e1cf8b1a9643 0x2c6e2d080ef0a0d 0x2c8e36487271171)) (q (w 0x22ea592c3ad07c1 0x118421b4b239646 0xbac3588acf0a42 0xfcc39788a31416) (w 0x1c7c26788b500a6 0x18843118b230e3a 0x2b3e36488b90dde 0x119450582e515e1))) (q (q (w 0xc8c19b86f71272 0x145c40387470f76 0x250c27886ed024e 0x16ec20c83f3086e) (w 0x2c8e4a58397099e 0x2c8c593c5210ded 0x188412686cf126e 0xb1c1338af90c46)) (q (w 0xfec4b84b2380a6 0x1cbc4a94b2992ee 0x2c9e3108b269657 0x47c4ba83bd11dd) (w 0x284c18d86ed06ce 0xe5c19982f7063a 0x1ebc3fa874b0f66 0x2caa3a3c7fd0e8e))))) (q (q (q (q (w 0x257450888e3077a 0x1fd43a588010e8e 0x1bdc232827e8e8f 0x8c44ba8a0b05ca) (w 0x1e9c509830f06ce 0xccc18e87b30e96 0x1b1427889d112ba 0x10dc3a385070d72)) (q (w 0x133c2cf841907e6 0x2c8c59380e9072e 0x14c12682c704ce 0x145a133caf90c42) (w 0xd6c1f143678dda 0xd9e27883668e8f 0x2b3c31182670e3d 0x141a133c6230e3a))) (q (q (w 0x19e435447fd89e2 0x1ac415086a89647 0x1184249828b164f 0xf041e485750bc6) (w 0x1c7438f84cf0a42 0x13f413382650dee 0x1c72133c6230c42 0x28c2595c6f70a42)) (q (w 0x2c9c33e4a318dda 0x1b2c2308b278d52 0x10dc24384930dee 0xfcc38e84cf0bc6) (w 0x2c8c24a4b2d80a6 0x1b3423089c30516 0x133c2eb84370dee 0xb1c59683c30e3a)))) (q (q (q (w 0x144c37f805307e6 0x99c31186210e3e 0x2cac36689ba9647 0x188c31082671646) (w 0x2c8e39389d684cf 0x1464596cb210641 0x283a597c12705ee 0x205c3f04a0f8242)) (q (w 0x2cce39389349663 0x1dba59ac0d70395 0x1c9c4e4476f8e92 0x2ce633286aa966f) (w 0xf9c1f28385147d 0xddc1f04b3b842a 0x854172828b147e 0x2cfe1fd8502967b))) (q (q (w 0x21aa5a0c0e31185 0x1cbc4c1486b8ff2 0x1cec39c80009687 0xf9c05f827e8e77) (w 0x19f427782a9054a 0x1aac23084c90956 0xbc44fb86ff0d62 0x188439386230dee)) (q (w 0x24d43938b430d96 0x2924587426784ce 0x2c3e27886e50a0e 0x2d1616382c107bd) (w 0x2d1e18786c50a0d 0x99a5a4c4d90d51 0x12ac33e42678e4e 0x7b25a5c6ab0d62))))))) (q (q (q (q (q (q (w 0xfec4a24b4d8342 0x1d243de4b4f927e 0x2d4612d828a8f7b 0x3a419982f7061d) (w 0x1d263a487b096a7 0xa0a3d8cb090505 0x7cc0b847978f2e 0x2d563f484809613)) (q (w 0xa2a5abc3750515 0x164a1bdc38b06f6 0x27f21c5c5d70346 0x188c31086c91656) (w 0x1ea443487689657 0x2d6650687da8f53 0x24da5adcb3108a9 0x24e25aec33b066e))) (q (q (w 0x2d765ae89530666 0x28825afc0e9061d 0x2d86373811f0752 0x1dac3efc8470fbd) (w 0x2d060748b4096c7 0x231a5b2c06110fd 0x1da25b3c2110412 0x2dae2848b6994da)) (q (w 0x1cce39a87330001 0x24ca39ac72b1655 0xbd459d4b6d84be 0x236447c889316df) (w 0x27cc10481ff041e 0xf9c10c84ee96e3 0x1ac45a582a90cf2 0x24cc47c82f10d56)))) (q (q (q (w 0x1b2c5498b7116c2 0x18845b6896913e6 0x10cc2168af90c46 0x1cd639a89811656) (w 0xccc595cb6d12d1 0x1b2439a8a9316db 0x141a39acacf04ce 0x28a428e4b718b42)) (q (w 0x13c43768127144e 0x2dd6596851c96e7 0x2dde376812705ee 0x2caa5bcc3b70e3d) (w 0x13c45498b6d16ee 0x2be4126841913aa 0x5aa39ac735159e 0x141a567c50716d2))) (q (q (w 0x8b45af4b2b96d2 0x8641ee4b6d8452 0x1cd6133873496ef 0x283a5bdc25f1239) (w 0x13c45884a0f83fe 0xc8c35d831a96fb 0xc8e09088e28637 0x2cba39ac6c90e69)) (q (w 0x1b1428e4b2f8dda 0x99e13389c696ff 0xc825c0c0e502e1 0x99a3a5c74b0f66) (w 0x312133c6c90e6a 0x2afc1864735811a 0x2d8c0b747b38eda 0x249c2e18934957f))))) (q (q (q (q (w 0x3ec0cf80d49707 0x2dee5bd8952970b 0x2c3a133c6cd04cd 0x1b244994b0f8b42) (w 0x2c3e0778b0e970f 0x31a5c4c25f170d 0x1bb45ba4b8b80f2 0xf9459e88f896eb)) (q (w 0x281c19283970752 0x12043f4884f0e72 0x165c2ce80f11302 0x140c284839f11b2) (w 0x205c3fa87bb1636 0x2df4400880710e6 0x12f4267871d13fa 0x15c44db843707f6))) (q (q (w 0x934499825b0dee 0x188402983f30832 0x24541338af90c46 0x277c4f989f11342) (w 0x1bb454982f70d96 0x27542788b8912d2 0x1ce636486cd138e 0xe7c46c821d1301)) (q (w 0x205c3fa87bb1636 0x2df4400880710e6 0x15c437b439f89e2 0x27f438e84cf086e) (w 0x9344ea8739073e 0x188402983f30832 0x2a4c1338af90c46 0x1b344e38b8912d2)))) (q (q (q (w 0x15a437b439f8d92 0x99c310839f0e73 0x1fa62b48926873f 0x281e2b8807d031d) (w 0x1bb41928b210a39 0x2cf63ec845495f3 0x23b25abc37f16ad 0xbcc5c54b898266)) (q (w 0x2e3639389829717 0x123c24184c9164d 0x1b2c2b48571086e 0x188402983f30dee) (w 0xe7c37f82670c46 0x250429e894284cf 0x2974186439f913e 0x2c9e1998b2e8c43))) (q (q (w 0x181a40ec8731039 0x12ac3554b2f8d86 0xb2405944ab8d62 0x2dce29e8b72971f) (w 0x2e4628e86c10c29 0xf941f082df16ad 0x2e562d48a329727 0xf841f382e91415)) (q (w 0x2e662d48506972f 0x2e6e0ca8197153d 0x2e76002800302b5 0x2082589cb1308b9) (w 0x29a4284482195ee 0x53c4cf4af787f6 0x28245248506973f 0xe0c4f98b569743)))))) (q (q (q (q (q (w 0x2e9609088f89747 0x141a5d3c8171061 0x20042d488730fea 0xe7c2788a091682) (w 0x144c0af86cd1282 0xe141454ba99186 0x2cac0b44bab86ee 0x29de53b88e49657)) (q (w 0x29da3f0cba70fc1 0x5a253bc1150242 0x20aa5b1c45b16c6 0x14c1964ba790d2) (w 0x1a0c54f4bad80a2 0x1b0430c46818d02 0x2ebe50c84588d07 0x14e45198a490a39))) (q (q (w 0x28ce27886e9083e 0x1b0c40b88310c31 0x16a45684807900e 0x2eaa568c0ef06de) (w 0x2ec61f283e70766 0xb841458bab1649 0x2be25d9cbb105d6 0x201e374851d100e)) (q (w 0x21ae285886b0e19 0x28fa5dacac70c09 0x2ede1f083e705d6 0x1fda417c847105d) (w 0x1a8c1f247f7974e 0x5141344ba78e3e 0x2ee6194832b0582 0x2e6a5ddc0751601)))) (q (q (q (w 0x2943d84bbd814a 0x77c0ca81930146 0xca25dfc1f703b6 0x187e1db871f0c3e) (w 0x27544fe85cf11f1 0x1fec3d68ad09783 0x2f0e560850a95a3 0x2f1612681150659)) (q (w 0x1442411c8471045 0x18f437b4bc78b2a 0x2f2e16083e49793 0x2f361bf8b57147e) (w 0xf841f382e9147d 0xb7c05582d0979f 0xdfc5ab8bcd147e 0x4541954bcd979e))) (q (q (w 0xecc175828a97a3 0x2f4e1f083e7075a 0x21425eac6830a39 0x2f6628c8bd7942e) (w 0xd625edc3ad0515 0xedc1944bdd8342 0x2f8656c850697bf 0x1474304881d1001)) (q (w 0x20062fb841f07f6 0x2ae240ec0d70629 0x11c3154ab98586 0x2f96162871e97c7) (w 0x25f3ca0b07ca 0x20c5cd47418e82 0x2fa60fb81bb037a 0x29c0528b9b06e2))))) (q (q (q (q (w 0x1dec3c181df03b6 0x1a24134437183ee 0x1e0e38f83290d22 0xca2566c3c71599) (w 0xf1c38f8beb8596 0x2fbe2fb861697db 0xc9a3e5c7cd0f95 0x2b341954bf18582)) (q (w 0x2fd62fb861897e7 0xcaa5fbc6e9083e 0x151c4da4bf9876e 0x2ff629c8a0897f7) (w 0xa2a416c8551059 0x2e6242ac38706f2 0xa241ca4bff81de 0x2f9442a4289850a))) (q (q (w 0xecc5f883e4872b 0x2e862788ba097e3 0xc9a600c41f0a2d 0x1f343c34c03876a) (w 0x2ad63708ab48f0f 0x1f42602c3970e41 0x1f462028481161a 0x25a2586c14114d5)) (q (w 0xf9a603c8f90266 0x1c82604c37f05d6 0x2582605c28b0786 0x277a606c8f30266) (w 0x1c82607c9b707f6 0x12c5c74c118776 0x1a6633186988097 0x10e221dc3f30875)))) (q (q (q (w 0xfcc21b443987e6 0x105e1f88416886f 0x104a208c3f10821 0xfc420a441387e2) (w 0x19f6330867c882b 0x19b2571c66315c5 0x1964335466d8cb2 0x94e11582528cd7)) (q (w 0x13ea12ac22b04a9 0xfa420244fb87da 0x10a61f58428880b 0x1a1a11bc229046d) (w 0xfa420146878cb6 0x17e632e85f88807 0x284a11cc2290471 0x5445594a138666))) (q (q (w 0x54e0a985309567 0x2fda298c53716f9 0x1ba45004b7d8c66 0x280e3748a029403) (w 0x2d82578c2e715e1 0x49c53b4b618666 0x2e3e10c8bce94ef 0x1a02510c3331441)) (q (w 0x8645e646818cb6 0x2ea63678ba8979b 0x2892400c6e91001 0x1cfc0004a258452) (w 0x1cde39b80008e7f 0x102000c73d0001 0x1d3c020473d8e9a 0x1d363b080ce8083)))))))) (q (q (q (q (q (q (q (w 0xa0a067c763019d 0x1e54141474f8f26 0xa0e3cc82828ec3 0x120215fc79f057d) (w 0x1f9c24047638fca 0x1e563f584808f27 0x12023ccc7ed0901 0x1fcc27d44818fde)) (q (w 0x17e640d85f889f7 0x1b1a3cfc84b0d8d 0x218437e46c7909a 0x1f9e43286fc8fcb) (w 0x1e0237ec8630df9 0x21a43cf478190e6 0x1d76423875c8f3f 0x1db239ec8470e79))) (q (q (w 0x205c3c2476d902e 0x1d3640b874c8f0b 0x1d7a3bfc7cd0efd 0x1f34020475f8f9a) (w 0x33e3e680ce8083 0x1d8a3a7c85d0e9d 0x217c39b476390ba 0x1d8642f87608e6f)) (q (w 0x1e3a3c9c85f0f25 0x213c3ea478f909e 0x642080008f9b 0x1e52141c8410505) (w 0x203439f47959082 0x1e6640687988e7f 0x1d4a3bac7c70ee9 0x1f1c3e147538f8e)))) (q (q (q (w 0x1d663e387588f87 0x3a3e3c99b001d 0xfc4007448b8916 0x1f56482800e87e3) (w 0x3a1f9c3f3001d 0x12440074485890a 0x1fae490800e8923 0x3a3f6c993001d)) (q (w 0x262c00747ef930e 0x20364b7800e8fe7 0x3a40bc9a3001d 0x263c007481b934e) (w 0x211e4ab800e9083 0x3a425c997001d 0x24f4007484d914e 0x360068494801f))) (q (q (w 0x1252003c0070929 0x8bc2fc400b8016 0x17e629b8b0e892b 0x2a4a1cac3d90729) (w 0x18cc40043d99752 0x51409d880c9003 0xbec17c87b0909f 0x2c006899e85f3)) (q (w 0x267a3d8c9ef000e 0xc7a42ec1450276 0x18aa42fc39d0266 0x1ef418f486184be) (w 0x9ec14e824a90c7 0x21a6558830c90cb 0xcaa439cadb0de5 0x1aaa453c783028a))))) (q (q (q (q (w 0x248632089058d12 0x1c7439082cf0799 0x27841fd89b8927b 0x26e431b89e092af) (w 0x1b8429d8a0892df 0x24fc31b8944930f 0x277c31b89b69317 0xca41e08ab8931f)) (q (w 0x97c320827d04f6 0x76c5de81de9327 0x189a4cbc1df014e 0x29624cdc68904be) (w 0xeec1f249a38bba 0xe5642a8395134f 0xf8416f82e917b5 0xecc1f24adb87ce))) (q (q (w 0x2ea62a789c4961f 0x3025dec39507c1 0x2c1a5e7c2c3059a 0x14325edc4f509e6) (w 0x2da42864bf781c6 0x38c60ac1711827 0x8c43044c178b42 0x140c06b86c1062a)) (q (w 0x30665368a0d0a1a 0xc3260dc5bb0a65 0x307655d8a6d15c2 0xba617482df0515) (w 0x1c7260fc1190e75 0x2c5a610c67f0b76 0xba44484b178baa 0x43b24c2393de)))) (q (q (q (w 0xbfc18f4137826e 0xed419547658232 0x309e2cb8502984b 0x1e7a614c5dd0e41) (w 0xef44714c2b8bfe 0xedc47d4c2d92d6 0x5aa616cc2d076a 0x1ec2617c0db022e)) (q (w 0x1c8426a8c318ba6 0x1ae418f4c338e3e 0x29b450d85070d8a 0x47c0b587690ece) (w 0x30de362831e986b 0x285261cc4b3013d 0x17543d84c3b8856 0x344064c3d8bb6))) (q (q (w 0x206a61fc0070016 0x31064fb80070016 0x302621c3bd07c5 0x48c60f4c45811a) (w 0x311e0ab881a983f 0x1f12624c11f063d 0xeae1a383ab0506 0x14aa3e2c39707c5)) (q (w 0x16342dc45db8bb6 0x2e7e0ab8b9e8b73 0x312e1f683e90a05 0x19b2626c2151885) (w 0x1d8e32c8763106a 0x14a2627ca3f07c5 0xa4c3364c51885a 0x100c3a087d298a7)))))) (q (q (q (q (q (w 0x14b2201c3e9003e 0xf2439047d38abe 0x315e344871c98ab 0x205a62cc3b70e41) (w 0x1d1262dc157029e 0x310a62ec66707fe 0xf430c4c5f8432 0xacc1588bee807b)) (q (w 0x14341ff8bda8563 0x2362159cc4b0a0e 0xf2630c3830702 0x1dbc42d403d8076) (w 0x3196379816f18c7 0x254c633c3c91851 0x23e2634c8e51306 0x1ac2635c9fd0bba))) (q (q (w 0x17dc3024c6d8d12 0x2694531899498df 0xedc1ef4c7192da 0x31d633b8a3e98e7) (w 0x1964629879d1075 0x314e25186049077 0x189263bc6db138d 0x1a2431f8c79885a)) (q (w 0x1b7c2fb803c98f7 0x31fe1e488f898fb 0x2fd2640c4ed08e1 0xbc1f84bf58dbe) (w 0x3216271845c9907 0x29ea643c02f082d 0x1b7c5f74c898abe 0x31de36a8c769917)))) (q (q (q (w 0x6ca646c6890c59 0x25f461f4c8f842a 0x1cc43968980987f 0x23e46358a589923) (w 0x225264ac9fd1927 0x1d643f84c9785ea 0x139624d808709ca 0x1d6632c865d0c09)) (q (w 0x215a3f8c11f0641 0x32663798857905e 0x19aa64dc00d07e5 0x11d2335c7991072) (w 0x31d4359483989b2 0x2c4204c7587c6 0x32764e8800d000e 0x14ca64fc3b307bd))) (q (q (w 0x101c2374ca1885a 0x174c02187b109d2 0x10bc61d85290a5e 0x329656687209947) (w 0x1ec2653c4f30a05 0x77a654c5b50b5e 0x47c55f4cab8f0a 0x282c3904cad88ba)) (q (w 0x32c6505871e995f 0xbd45bb4cb385d6 0x13b410c8c7496ef 0x1db40b74c7585ea) (w 0x18fc34484aa996b 0x314265bc6891966 0x13642fa4c518abe 0x18fc21684749973))))) (q (q (q (q (w 0x139c27487b09977 0x23e42e589fc997b 0x33063de8832997f 0xc6a661c3cb0e41) (w 0x2d5218dc16f143a 0x309a2dfc5c70b7e 0x346204a1d89e6 0x2c142fa4c2793ee)) (q (w 0x26942ee88e6960b 0x2e4c1678b569883 0x2e4e10c8b8f179a 0x2f3617582e10515) (w 0x3316331871d13ed 0x14ba663c59f12d1 0x20442fa4cc9886a 0x333617a83e69997))) (q (q (w 0x326e215842f1935 0x11da667c2a50cf9 0x105c2394cd18816 0x942364ab7956e) (w 0x19fc5f7402588ea 0x335604781cc99a7 0x31266bc6910e3d 0x1c7a171c2e30156)) (q (w 0x336e3488cd98796 0x1812642c0611909 0x26d21fcc3f90cce 0x262266ec55b0ab2) (w 0x2b4c2814cdf9896 0x93c18e4ce1904a 0xc82671c6eb0736 0x1cfc60f8ce584a2)))) (q (q (q (w 0x1852673c79b0f2e 0x1152260c4c1097e 0x20f43434ce98832 0x1ab634486ac907b) (w 0x14a2675c2570651 0xa6411b4ced8ba6 0x1a2431f8624846f 0x266e320899a99df)) (q (w 0x33c620080e70a19 0x189a673c6eb19cd 0x10e2679c62504ce 0x10da30ec61d09a2) (w 0x33d602884cf0a4e 0x140c1fd86491251 0x13c4504880314da 0x33e62b58a8499ef))) (q (q (w 0x33ee26b80490165 0x2ef267ec4cf0875 0x2f345874bbd876e 0x2f4e5e9837910aa) (w 0x21ae35e86c110d5 0x1afc4128ad30a15 0x142e435870d0c0a 0x2f8a67fc6891965)) (q (w 0x19c43594be3808a 0x340e3a483109a03 0x1ca449a4d058462 0x24ca684c9311a0f) (w 0x34363698d0b8e5a 0x343e68686cd1261 0xc9a688c1490a59 0x34344984d1384c6))))))) (q (q (q (q (q (q (w 0x345645389349a1b 0x1c9c68a4d178e52 0x9a268ac6c91266 0xca430f81450596) (w 0x187e5bc86f70656 0x345668b8d151261 0x1b2468bc7271265 0x34541db8d19926a)) (q (w 0x346c39489309a37 0x345668a83b7126a 0x14ba68dc72f170d 0x346c4984d1d8292) (w 0x345448e833d1a37 0xef45d386f69a3f 0x34863288922974f 0x247410b8ba71a31))) (q (q (w 0x246c19a89310662 0x33dc6904ba79a3e 0x1b24499859f0dee 0x2e9c46f81330b8a) (w 0x249449385370dda 0x246c19a89311a1e 0x2f9c5d54ba79a3e 0xec45e64cf7870a)) (q (w 0x33dc690c3e107ce 0x24cc599821d125e 0x33a42944cf78d92 0x21a674c5bb0bd6) (w 0x17d427184db0e86 0x8d4119819719d2 0xc4457681bb07f2 0x1dfc3ef88231022)))) (q (q (q (w 0x1ffc3fd8a6d0e92 0x24ac1fd85f70a1a 0x194431e892315fe 0x167c17b892d123e) (w 0xdbc49280ef0c5e 0x2bfe365892903f2 0x2bfc46f8a351665 0x24cc37b8cf71182)) (q (w 0x24744988ba70d92 0x347c48d8331066a 0x1cb44984aff9a1e 0x33a63988930974f) (w 0x14b467bc4cf0871 0x347e35c85069a1f 0x24ca68dc7311a35 0x24c4691c72d0daa))) (q (q (w 0xf82693c6cf1a4b 0x261a694cc091416 0x18d44954d2b8266 0x349c48c4d2d9246) (w 0x1f3c2024aff95fe 0x15c469244058e66 0x29b458d47cf95fe 0x24d41db88a69a4b)) (q (w 0xcd448e891b0e52 0x24c43e78919067a 0xf823e7caff0ae2 0x16ec39048a7843a) (w 0x237c1758aac9a5f 0x16ec5c185c5195e 0x2802698c927125e 0x348c48c46838d06))))) (q (q (q (q (w 0x2bfc2b48931066a 0x34c66988d151236 0x132c002809f0189 0x16442f081b10906) (w 0x28fc05581ef03d2 0xe0c68b40ab85be 0x24bc5e683e4818b 0xdd406289351416)) (q (w 0x2e82062c92f06fe 0x237c07781b18266 0xbac1c28aad1182 0x292458d41e98dda) (w 0xddc49588c11402 0x282c1f28bcd19fe 0x13c4497859f03d2 0x7a41ca893283d3))) (q (q (w 0x82c2fa41e9925e 0x237c055887f09c6 0x29b408a81331022 0x16840778b1b1742) (w 0x21541bc83891182 0x24d43938933070e 0x249437684f103d2 0x24c42b4856f124e)) (q (w 0x24bc0628919066a 0x1f3c4918aff0a6a 0x2ae6988d151236 0x1684062c0ef1741) (w 0x15bc49389250266 0x14d419a89310ad2 0x34c468a891b15fe 0x85c46f821d1182)))) (q (q (q (w 0x24940998bfc83d3 0x24c42b4856f124e 0x1fa449841ef9a46 0x7ba1cac6e30dda) (w 0x16942fa880f142e 0x7a448c83831266 0x230443f88df09c6 0x7cc10e8221042e)) (q (w 0x1f3c49185350156 0x345448d83951a62 0x1b3c49840ab95fe 0x1c9c690893483df) (w 0xe540f480ab125e 0x345448d8d271232 0xcd44988b8715fe 0x345448d8d271232))) (q (q (w 0x24743648ce88157 0xc1c30441e98156 0xc1e5368a0d0a12 0xe565008a49167d) (w 0x24740f4872f1265 0xb3c5f540ab8156 0x17863748a0883d3 0xd040f7c1ef1231)) (q (w 0x1f3e055889d0676 0x33ec0ad80430185 0x1fa60f185230446 0x1e0c5ef804f0655) (w 0x1f3c48e8783876e 0x21fe06182228f9f 0x146257fc3fb17ed 0xccc0f74beb883e)))))) (q (q (q (q (q (w 0x22743e7891b0672 0x9945ef40ab8156 0x1f3e027826883df 0xedc39085230655) (w 0x33a60558d0897ef 0x15d2684c2990ec5 0x185268ac6f70d9a 0xf9a68bc51914b6)) (q (w 0x3462174c21f05d2 0x2492055cce90156 0x2e82674c54f0d9a 0xb145d54d218dca) (w 0x8541de83e10e46 0x296446f42c59676 0x349e0c881ba9a47 0x2e4650b88291721))) (q (q (w 0x1422698c2c104d1 0x154c57f4d33976a 0x152c1fd850c95ff 0x15fc2c285069a6b) (w 0x8ac116831c8aff 0x34de093851c8b0b 0x305a69cca1b10a1 0x304c0b54c178412)) (q (w 0x8242d0854f1827 0x1cc5804d3b81c6 0x34fe367893a9a7b 0x5aa6a0c59f1895) (w 0x8440b54d4381c2 0x16842864d45866e 0x194c48f4d4781c6 0x352e560830c9a93)))) (q (q (q (w 0x14426a6c6910e45 0xc526a7c10b081a 0x158c51a4d518486 0x18dc3688990946b) (w 0x3556077830c9aa7 0x26826abc72d1341 0x1c426acc72d0da6 0xbc457a4d5b8712)) (q (w 0x16844d088c91abb 0xbc45564d5f9a82 0x358e03e818a9ac3 0x23242a685a119bd) (w 0x6ba66fc989043a 0x177c3914d6586aa 0x2e42724d678d1e 0x47c6208ca089cb))) (q (q (w 0x1b444d04c41822a 0x218c4044ca18e5a 0x1fd450b853090c7 0x14d42b48503131a) (w 0x35a61f483ed07d6 0xc7a6b5c749104d 0xbdc08f8d6d8666 0x3bc5e1830c9adf)) (q (w 0x351a5e1c3e907da 0x16845e14d478a9e 0x35c6179827c9787 0x1c826b9c4d10e39) (w 0x13a423b4d7586ae 0x18cc36589909aef 0x35266a486f69af3 0x14b26bdc39707c9))))) (q (q (q (q (w 0x1eea6bec52900a2 0x11c29747858f0a 0x360636489a09aff 0x35026c1c04f0a5d) (w 0x268429b83671492 0xfac36686c91312 0xfb4074850886cf 0x1a246794d8587d2)) (q (w 0x3626030816e9b0f 0xfb41f585431a6d 0xbcc3584d8b8dda 0x1364271867f110e) (w 0xfa41f584550c2a 0x9f26bccd7907de 0x1b5449d4d8d80d6 0x312c6af891e9b1f))) (q (q (w 0x1ca44d24d5f94da 0x364e31889949b23 0x200c28b85bb195d 0x25b44d28d5f0cee) (w 0x26641f587310e52 0x357e388854107da 0x6126cacd591311 0x1e1418f4d9780d6)) (q (w 0xbdc186478583b6 0x366e1c08d509b33 0x2a3a6cec2f10d65 0x2dac0b54d9f8706) (w 0x3525b5c3e907da 0x9aa6d0c13d01ea 0x368e13f827b05ba 0xb7413b82c707c9)))) (q (q (q (w 0x369e16186ae9b4b 0x21ca6d4c53b0de5 0xfa41f683390aaa 0x352c28448738dc6) (w 0x36b61f483ed1b57 0x18b2381c7031091 0x194c37b462d885a 0x35045248d8a9b5f)) (q (w 0x2a126d8c989114a 0x15ac6d84db38aca 0x26344aa85350ae2 0x36c66c08a851b66) (w 0x20a43ef8d791329 0x26943fa87fb1b0e 0xd9c4d085c31a82 0x261448f86530d92))) (q (q (w 0x1bb42b789891b62 0x352429a8569131a 0x15d437b436792aa 0x35e636689889a93) (w 0x13ac6dac08f0191 0x36e66c28d3e9b6f 0x7cc10883e712d9 0x284c074835b02e2)) (q (w 0x1d243b789550666 0x138c44382f30ffe 0x36e43fd87df08ae 0x22942ac86cd1312) (w 0x26141f583e906ce 0x34fe69f891f1b62 0x2d4c6ddc23104fd 0x221c17986cf1276))))))))) (q (q (q (q (q (q (q (q (w 0x1d2469f805700c2 0x1b344c48db90ffe 0x22942ac891f0ca6 0x25546d8898506ce) (w 0x26546208d3a86cf 0x26443e1863106e6 0xa544c687e7130a 0x362c1a58d530da2)) (q (w 0x1d2450b884916a6 0x36b443987310e52 0x361407487ff0fea 0xfbc1f483ed05ee) (w 0x1cb44d0855b08fe 0x26744aa83390dc6 0x1cb44d08d8f06ce 0x1ac223fc367133a))) (q (q (w 0x1b4c4c447c389ce 0x1cb44d0847f10e7 0x9da23fc367133a 0x35644ce4887849a) (w 0x364c3794c4186ce 0x24ec33b83351242 0xbc41ef86d51416 0x26643688991123e)) (q (w 0x29b442989550dc6 0x31044c4854d0a06 0x25b41f483ed0b2a 0x268439489a50e62) (w 0x34fe1b3899d0e5a 0x24ec17b83351785 0xd6c1c483831192 0x1cb44b689a11a7e)))) (q (q (q (w 0xd9c4ce89550e62 0x2672464cc411312 0x21ca5e1c3671aae 0x22944aa86e31abe) (w 0x26745e188c908fe 0x18c4302487386ce 0x335a620c3ef07d2 0x354e42a8d3f8776)) (q (w 0x1ca44b689a510e6 0xd9c4ce89990e62 0x1a9c13f48739786 0x261403e85671976) (w 0x2654118862f0c6e 0x31043058605123e 0x22941f783e9141a 0x2674439898d08fe))) (q (q (w 0x269223fc66506ce 0x1cc4394896d1962 0x1a9e1b3899d1332 0x19dc35386891b21) (w 0x1a9e1b3899d1786 0x18c4379854d1b29 0x11fc42986a7132a 0x26744aa83350dc6)) (q (w 0x354c4d2447f86ce 0x1cc4394871112da 0x23241b3899d1332 0x363c23f83679786) (w 0xd9a23fcbc31322 0xd9e23f8bc30cde 0x2ee223fc25f04f5 0xedc1f28cff05e2))))) (q (q (q (q (w 0x2f4c4d08725134a 0x2672353c3671332 0x31c2439cca10d96 0x23261b387310e52) (w 0x4541268a6711cd 0x2fd4473c9a50b8a 0x20a458885170a3a 0xd9c1f683eb142e)) (q (w 0x255631885410dc2 0x25b435386d319bd 0x1fd439687311342 0x3602353c8c912aa) (w 0x1fd436689891a82 0xc0e181879e9193 0x145c28e88e70c31 0x232450b88291622))) (q (q (w 0xd9c1f783ed07d6 0x14dc6bc48c98dd2 0x25562b88a5691cf 0x23243198985123e) (w 0x2f244ca48c991ce 0x35a46c389a491cf 0x239c36489a10b3e 0x265431e86cd1312)) (q (w 0x2644353899d1192 0xedc19346a790e6 0x26941db896c90e7 0x23261b387310e52) (w 0x26341b381490656 0x52419548e78d4e 0x9a24c8c3671313 0x2eb4133843914ae)))) (q (q (q (w 0x524296852f099e 0x264416383670ad2 0x1a9c4c688e7133a 0x26341b38149065a) (w 0x97c19642678d4e 0x1a9e0238d1c84d3 0x632321c6430ded 0x1ba44ec48e780fa)) (q (w 0x12c420b49919396 0x289a4cac46d004a 0x28b4190499981d2 0x1c00687f294cf) (w 0x2f72588c9c30016 0xb6c5434bb98786 0x1a3416e86aa950f 0x2a7a5e1c711163a))) (q (q (w 0x24e2620c3a3074e 0xae41294c718daa 0x1d02129c6150c32 0x2132650c0df01e2) (w 0x22d4003800b001a 0x32ee566871e9963 0xa2a66fc33f0de5 0x7d46a14d4186a6)) (q (w 0xbe617c830c9aa7 0x285c190803f0a39 0x4d442d88510f7a 0x1eec40f8bfc9aaf) (w 0x35663768a310266 0x24026afc7990df9 0x318c3794d698292 0x13c44004d7982d6)))))) (q (q (q (q (q (w 0x2df452d85189003 0xecc6754d81883e 0x362e0ab8aa299d7 0x8a46c7c3fb0c11) (w 0x1ca448b4d91845e 0x318e63181709b27 0x56a6cac05704fd 0x243a6d6c25d01a6)) (q (w 0x8ac20c842d17ea 0x36e609383209b63 0xf826dec3831549 0xe5c6144dbf842e) (w 0x8ac3f8858511ba 0x8ec13b48dd845a 0x370e32988fc9b83 0x24523fec59f0ff9))) (q (q (w 0x1b3c48986d50e5a 0x371e3448b4a9b8b 0x5c2627c217189d 0x2f9c5ab4dc9840a) (w 0x2ba25f3cd291812 0x1cb44894c09876e 0x372e48486cd1a53 0x134631384d1086d)) (q (w 0x1f0a6cbc1451b2d 0xccc6dc47c38d1e 0x371447f822d0456 0x37362b786f69b73) (w 0x1be44878d87122d 0x1fd4414884916fa 0x15c44868907167e 0x8b411586f70d96)))) (q (q (q (w 0x14dc2cf84f1045e 0x8ae6948dc31b96 0x14ec37cc3350de5 0x8bc11687029b87) (w 0x1d241888dcb09e2 0x167c28387ff0fea 0x3a42788229045a 0x226c29e8dc511fe)) (q (w 0x245a115cdcb0456 0x1cc4394890314c6 0x18c46e5c90f0e07 0x1bcc50d8db91202) (w 0xcfc5b68abb10a6 0x36e629d8dc511fe 0x36e448a86d11219 0x229c4814db98456))) (q (q (w 0x229e1ad839707aa 0x2bd410e8b25150d 0x1cc44814b259222 0x16144808b251b9f) (w 0x24445e94585914e 0xcf448183351202 0x22fa453cdc511fe 0x240c453821d1636)) (q (w 0x2c966e288ff067a 0x23fc58d8d5d117d 0x373c48a8dd19b8a 0x13c429d822b11fa) (w 0x15ca6dccdb91136 0x373e0c4818500fa 0xa425986d1082d 0xfd42818595039a))))) (q (q (q (q (w 0x36e44894dd389fa 0xcfc592889a9b73 0x23f2592cdc511fe 0x226c39889031ba2) (w 0x36e43d38b2516da 0x23fc278822b122a 0x2c96489853b1b8a 0xd6c45f858511f9)) (q (w 0xc3c185889b01de 0x23fc114822d16da 0xd6c1ef45859b8a 0x245c18883b705e2) (w 0x87445f872901de 0x23f448089031136 0xcd419e833f114e 0x23fc114822d0b0a))) (q (q (w 0x1ef43a485859b8a 0x24544898b250ffe 0x8ac48a86c90456 0x2c963988912914f) (w 0x244a6dcc69110a9 0x1b4c4844dd18e52 0x8ac48a88a71bab 0x229e31e8d868457)) (q (w 0x1b9448b86e11226 0x8ae11586e9121e 0x182a6c3cac10a0d 0x1d2441183110e0e) (w 0x3a469a87ff0ff6 0x226c483859f07f6 0x15a42b28915121a 0x1bdc36489090d96)))) (q (q (q (w 0x8a411686530d9a 0x242c6e288ff045e 0x2c94117c8fd0456 0x23f4039818e8c17) (w 0x6240a3813d0faa 0x240c10e822b1216 0x35c07788bf0c16 0x23fc114822d061e)) (q (w 0x8a636989091b8a 0x8bc48986371b21 0x14bc3718d68845b 0x8ac4858db10de6) (w 0x364a305c22f1226 0x182c318890f18f6 0x244c115890b0a9a 0x214c1168907045e))) (q (q (w 0x1eb455d88291046 0x1b4448682290f4e 0x2bc2114c6d31212 0x10e4571828b00fa) (w 0x133c12f8257075a 0x14bc196832b17f2 0x240c6c581490a5a 0xcd419e88fd1202)) (q (w 0x371447f89110452 0x8bc489822b1216 0xcf609e8a7a8453 0x1aac35984cd0d31) (w 0x1b7c6e589008c17 0x1ef43a485850dc6 0x1b44486822d104e 0x158c484822f1226))))))) (q (q (q (q (q (q (w 0x242c1148567120e 0x2db46ea42298456 0x23fc1178913067e 0x156c489422d9b8a) (w 0x19dc3884585845e 0x24343188cde8fab 0x1c0c48786d10dbe 0x16141168abb10a6)) (q (w 0x8bc4898dc511fe 0x37422c2c2291136 0x29741164703845e 0x1b8c381891711ba) (w 0x8ac48585851202 0x244c114889b067e 0x8a66e288ff045e 0x2af2115c0571611))) (q (q (w 0x8a448a422d8712 0x8a41178d288453 0x8be13388a48453 0x33ea133c3ef0929) (w 0x361411741e783ce 0xcf62b3833c87df 0x322a24ac63117e9 0x18c463e45858c62)) (q (w 0x226e17a8c5e8e07 0x305a452c6e11b51 0x1bb442f48bf8a9e 0x23762ac8c8490bf) (w 0x266247ec6ed1a6d 0x14e440048ff8666 0x24062af8ca29003 0x8ba481c6e11741)))) (q (q (q (w 0x1ba45c8490796d6 0x242e3768d569213 0x2f0a486c6ed14cd 0x14089490f8c82) (w 0x122465b410f821e 0x169e2d38c5c8227 0x1fa2481c53b1205 0xb455b47e982f2)) (q (w 0x1674240491188e6 0xc0c28449138b2e 0x185461085168607 0x24564158803083e) (w 0x337c19f8c1d10a5 0x337c19f8868922f 0x266611a830e90d3 0x14e41fd8b130a05))) (q (q (w 0x8a42024a5d89e2 0x19dc17686b2880b 0x286c50b890c85db 0x14246508912921b) (w 0x1822533c229167e 0x282253dc30f1ad6 0x279a514c16b1452 0x1852571c6e10dd2)) (q (w 0x5b2584c5f7083e 0x2782592c339024e 0x2c3447c4b6b8e52 0x22e44b489fd16db) (w 0x2f0e08d851a9723 0x2fd6035825d04f5 0xc7a60bc72d13f9 0x308608f86f31a72))))) (q (q (q (q (w 0x317600480030221 0x145c08d8425160d 0x1472583c2290bc2 0x229262fc6e9083e) (w 0x26e25ebc98717ae 0x1c9c4f54c7d8e4e 0x172c2e289d6990b 0x23bc2e188fa9917)) (q (w 0x1b8c4b54c8b9916 0x1c9c4fd4ca38dba 0x33ee39489fc996f 0x33ea694c9f317ce) (w 0x1b8c4ae4d378e5a 0x1bb44e94d578dc2 0x22f26abcd5712ce 0x21ea43ec87d0416))) (q (q (w 0x21ee43e81f90402 0x182430282990cd9 0x97c5ef487d8d82 0xb341538d409ad3) (w 0x7b40f581c70392 0x13c029852a83d7 0x10c023852a9a83 0x4842e6851a9ad7)) (q (w 0x1f5e3eb84288b9b 0x2e6a5dfc229177d 0x8a41b84b9b8452 0x2fa61148be886e3) (w 0x1cca340c2290d01 0x8a400047338452 0x1cde11487368003 0x1d025edc22917b5)))) (q (q (q (w 0x8a439d47418452 0x1cfe114873e8e77 0x265a3cdc2290f35 0x8a43ce49978452) (w 0x1e5e11487968f3b 0x1d823a7c2290e9d 0x8a414147618452 0xace11482b28507)) (q (w 0x2a7a09bc229026d 0x8a42014a9f8452 0x20ee114883a8807 0x307a1d5c2290755) (w 0x8a46734c1f8452 0x31061148c4099cf 0x328217cc22905f1 0x16342f142298452))) (q (q (w 0x361626c86b29943 0x362e45b856313a5 0x362c2b0856f1159 0x1ac12e827c8ac3) (w 0x26ec2b488aa9b17 0x1cfc3c882549b23 0x257c31889608f23 0x17962c685e49b27)) (q (w 0x22e26d4c73f0f35 0x15846c84db18d92 0x138c4494d918dde 0x8a42404dc5936e) (w 0x1ccc3a84dcb8a12 0x16046af4dd180c6 0x357e536879f0566 0x21744cf806b0319)))))) (q (q (q (q (q (w 0x49c5144dd59a7a 0x13a43544dd78dda 0x1d042404dd98cea 0x136c20d84549bb7) (w 0xc442fe886a9bbb 0x87c1f145fd8d86 0xc84361861690d7 0x216c42887bd1052)) (q (w 0x228451888989bbf 0x37861cb83b7077a 0x1c7a37cc6e30df1 0x8c13b4db99b72) (w 0x154c4914de384fa 0x1b7c4f54de5924a 0x38446646dd8dba 0x18a26f4c0e91bcf))) (q (q (w 0x35ac02a4deb96a2 0x282202ac1471a82 0x4845144d6b8a7a 0x18aa6f7c1fd1bdb) (w 0x2d526f8c261086a 0x35526f9c5c10b7a 0x49c18f4df586ca 0x37de17b86ed0666)) (q (w 0x2d1a6fcc2f1125d 0x216c429874914da 0x37ee39689ee968f 0x10a26fec6390c4d) (w 0xcb2214cb550f9a 0x1b4c4f947cd8292 0x634068818e9bff 0x380e08f816a9c03)))) (q (q (q (w 0x38040c681470f8d 0x381e3b7816c9c0b 0x38160c781051c09 0x1f3e19487cf0655) (w 0x382643480e111a9 0x2432705c6d513e5 0x1d043eb4e0d824e 0x383e39489f68faf)) (q (w 0x384619086c511f9 0x62a709c0fd0309 0x63207bc13d01ee 0x1cc44f74e158292) (w 0x49c61b88fc9c2f 0x214450b885b0f7a 0x3866398897c986f 0x5041934e1b9bf2))) (q (q (w 0x387e184850c9c3b 0x25f2710c39b153d 0x1b244f98df90e5e 0x1a0a6fcce1b13de) (w 0x4d45ea4683883e 0x14c6c14bd5884e 0x285c41486829c37 0x198433186aa8d07)) (q (w 0x8c413b4e239bf2 0x389e3298e229c4b 0x2d663028b5908a9 0x622713ce27125d) (w 0x19c0c64e298202 0x35c1fa8bc680cf 0x38ae0268438978f 0x37e43308921125d))))) (q (q (q (q (w 0xd6c1c48e089c5b 0x16da704ce2713de 0xf9c38886d3043e 0x37e433084930912) (w 0x38c61db8bd09c5f 0x824070896502d6 0xe2470488d505ee 0x123c24484ef1c5e)) (q (w 0x216c3b7833f13e6 0x1574705894b19be 0x382671389ef1366 0x19547048e271bf5) (w 0x27bc71689e50dbe 0x1abc355862f1c4e 0x27966fc86610cc6 0x24ba6fdc66316f1))) (q (q (w 0x389c4f78e0f13ca 0x36ea45ac8b512fa 0x279622e860900ae 0x8de30482370c09) (w 0x3072704c0d91bb5 0x329a716c0e907f6 0x2e122cdc3fb0b36 0x1cdc3d14b858296)) (q (w 0x329e16c805f00b6 0x389c4f787311169 0x245e0748916916b 0x38be08d81250e81) (w 0x178a719c6630e3d 0x198c38f8cc50792 0x33164fb8493091e 0x49c01c80371c21)))) (q (q (q (w 0xd361a6819a9c23 0x23d271ac3b507c9 0xcd41cb83bd1462 0x388a47ace2713de) (w 0x383c4f74e238c5e 0x144c6624e0f9c4e 0x384a662ce0f0e26 0x38644f74e1380e6)) (q (w 0x1cb47054e199c4e 0x389c4f7894b1c17 0x38e609a873a9c6f 0x1c8a70bce271c2d) (w 0x123c3318aad0bc6 0x23d445a8df90926 0x383c2898e1712fa 0x259437c885b0f7a))) (q (q (w 0x27bc2a08e37198a 0x9445ea48f59c4e 0xad415e861692fb 0x1ca46fd89f697ab) (w 0x27da662ce2713de 0x389c4f787291c66 0x159c6b149f7872e 0x389c70589ee9ac7)) (q (w 0x93411882749bf7 0x1ef43a48b190616 0x155c03c86f910b6 0xbdc32a89b309de) (w 0x1abc35586e3066a 0x252c4978cc512ca 0x198c70c89f71bf6 0x37e4330848f0912)))))))) (q (q (q (q (q (q (q (w 0x123e45a8e2713de 0x27cc10e85b70e21 0x122427e872d07ce 0xd6c6fc86610926) (w 0x22d471389ef091e 0x87471444899c32 0x23541b78dfe8927 0x270c2b184930cc3)) (q (w 0x123c47a89d10912 0x386445a8dfb1296 0x381410e86608cc7 0x1cc24489c30ac6) (w 0x198c0a3813d0f8e 0x38646fd894b125e 0x23d44e888b5091e 0x123e1fd8a688913))) (q (q (w 0x1222330c0f10e75 0x109c28e44899c46 0x140a331ce2f0e82 0x140a3e3c3ff18a6) (w 0x244a45ac48107fe 0x17a42e08d791c5e 0x13c429d85070dc2 0x2356452885314da)) (q (w 0x4540908c2511bd 0x1cc448e8bd711eb 0x2e0a497c91b0156 0x246c49785bb18b2) (w 0x24be398891d0a26 0x8140fd834d0e99 0x1d04031876505fe 0x384424087750ea6)))) (q (q (q (w 0x15fc24e83fb0802 0x141c2848a27164a 0x14ec27888fd098a 0x18e37081271ad6) (w 0x144c2e28d231705 0x285c0938d6b0b76 0x1b8405588a510a2 0xbfe398891d125e)) (q (w 0xf821a6c6fd1091 0x110c3e8474d876e 0x14740b684c50032 0x17a400c81708887) (w 0x141c42d876f11aa 0x214c53684f10a12 0x110a2f4c53b114a 0x142424e8d6b0afe))) (q (q (w 0x2542221c4f10a0e 0x1f022bfc8e114d6 0x12021b9c3730506 0x46c71784050836) (w 0xc4a3a9c3eb024a 0x26023bac3630466 0x106c6ed47c18daa 0xd2c42447d187fa)) (q (w 0x227c36a88b891ab 0x27f45fc8968925f 0xeb41d9828a9297 0x21224b2c4890656) (w 0x24e232ec65f0cba 0x1a24312465f8f82 0x1e6413347c18c72 0xd32133c41b083e))))) (q (q (q (q (w 0xd3620d82670f32 0x26ce462838912a5 0x2b324e1c4891975 0x127420249d18912) (w 0x1f9a24ec5070a12 0x2a21a5c5810696 0x1b444bb40a98576 0xc322c0c9810577)) (q (w 0x1f4417d834d11aa 0x8a428484f104ce 0x13c42cb859d1226 0x2f745e642678836) (w 0x23c44bb838907c6 0x2eca1a6c48911a2 0x22ec46d896b043a 0x2e8c18a47e78912))) (q (q (w 0xfdc21087d091ab 0x257c62c89768fa3 0x27ce62a88e493df 0x1a246fe49f792a6) (w 0x2b360a2881694d3 0x254449b8c591271 0x2e0e58688e4964b 0xa2a505c4891415)) (q (w 0x1224511428b8912 0x28fe2448a3e9447 0x2d2a59dc4891675 0x122458e4b4b8912) (w 0xdee244837a963b 0x2eaa5abc48916ad 0x12245d84bab8912 0x2ede2448bb69763)))) (q (q (q (w 0x2e3a55cc4891571 0x122442a4b8f8912 0x302e2448c0a90ab 0x264a5f9c48917e5) (w 0x122400349938912 0x2b6e2448ada800f 0x2a5cbc489172d 0x1224006400b8912)) (q (w 0x31d62448c74801b 0x32ba659c4891965 0x12245c94caf8912 0x2f362448bcc9727) (w 0x33fa5f3c48917cd 0x12245e94cbb8912 0x2ef62448bbc97a7 0x326a5d9c4891765))) (q (q (w 0x12246524c9b8912 0x2dbe2448b6e994b 0xba2162c4890589 0x122454342e98912) (w 0x243e244890e950f 0x313a0f5c48903d5 0x12246e34c4f8912 0x33fe2448dea998b)) (q (w 0x36e25a8c48916a1 0x29644a844898912 0x612691c8e11272 0x22ec4b58c8b0282) (w 0x371e09c88169b73 0x1e6a007c007001d 0x3440b4deb8736 0xbfe17f889c9bf3)))))) (q (q (q (q (q (w 0x12026fdc72d1171 0x312c06d83ff0cc6 0x13c467885070a06 0x25a2331c53b0dc2) (w 0x312e3968c9118b2 0x312a6fec5ed02dd 0x1cb447c4dff8b76 0x37fe6ff8c169c0b)) (q (w 0x37f2705c69116ad 0x23f41ff84290072 0x285c59f85030cc6 0x214c428876f14da) (w 0xce409388a510b6 0x37fc18b83671bf6 0x14ec27885c10b7a 0x198e3208c8c8853))) (q (q (w 0x3a447ec72d129d 0x37fe62c88a09bfb 0x2f860748be119bd 0x22ea707c9391146) (w 0x2eaa708c95117c2 0x316449b4e1785b6 0x1cb46b088f89c33 0x242a214c4291a16)) (q (w 0x2382485c2f7066a 0x30b45744e239ac2 0x2ac3708e231b86 0x10a46484e27914a) (w 0x38a648582288853 0x305a717cdc30fcd 0x382c1ef44298852 0x2b9c5058b4b1c17)))) (q (q (q (w 0x38ce178807d0caa 0xf941f3837f1415 0x2d5c50583e09c6f 0x38de71b82db05ca) (w 0x317a71dc3b707c9 0x17142144e3d9492 0x35440718c608853 0x35c39689df1172)) (q (w 0xce46254e3f85fe 0x1cb44d088b90bd2 0x10a460b85bb1c7e 0x31343488baa8853) (w 0x17a61de82f10e46 0x282a625cdfd1bf5 0x2c0074dfd8ce6 0xb94505400f801a))) (q (q (w 0x312a71fc3e107ce 0x370c6ff4c4b8852 0x38626ffc6e1113e 0x22946ff8cdf0672) (w 0x312c2838a6d10a6 0x1b8427884291c22 0x237a214c5bb0a76 0x312e2dd8a590b8a)) (q (w 0xbc455685c51c09 0x3816035826a9bff 0x19cc13f82771242 0x25143268a0b047e) (w 0x38661dd83b705e2 0x10a62148dff1a15 0x37fe42d87bd1461 0x10a66488429182d))))) (q (q (q (q (w 0x348a720c14117e5 0x29b445a4e438daa 0x1be448588530452 0x13c472180e91142) (w 0x22d662c83670a76 0xce45928c2d1b79 0x22826dec6ff125e 0x22946de8cdf1b86)) (q (w 0x36f62838a6d10a6 0x17142e085bd116a 0xbfc29d86e109e2 0x22d62dd842918b2) (w 0x22d4721c6d51c21 0x10a429d86e109e2 0x3bc2f48896916b 0xbfc37f892f1132))) (q (q (w 0x2342722c5c50b76 0xe0c6a888f1058a 0xb143688944858b 0x35c72280e301d2) (w 0x36f42e282ff0b76 0x14ec37084f10b8a 0x10a462c88b505fe 0x1b444af42c58b76)) (q (w 0x13c41628e42916b 0xb16214853b0dc2 0x2ab471f8379150d 0x390e4708dbd842e) (w 0x389c6e1821711c5 0x1c00687ea9c4f 0x391654383e48fd7 0x38fc1c383791416)))) (q (q (q (w 0x2a0e10b8a829c8f 0x214c7134e499c8e 0x390c7248b1b14da 0x13c42e28c4b0daa) (w 0x3164162853b0dc2 0x24d2625c5bb0852 0x1cea6cfc2171b3e 0x1f46f98db91216)) (q (w 0x2cfc28189b907fe 0x13c4289885314da 0x35c0af822f0a76 0x38ba713c0df01e2) (w 0x9bc70e4e2f8dc2 0x57c4b58c2d1b72 0x9fa6dccc8b042e 0x2ea70ecc4f047e))) (q (q (w 0xbbc18f88950152 0x387424c811505a6 0x26e403e864f030a 0x1d6c1fb84a100ca) (w 0x1ccc39b84810ea2 0xcd417b890b0452 0x29b44f085031b72 0x214c71387bd0ebe)) (q (w 0x236c1c48e2f10b6 0x35c07780f101be 0x8bc29d86e109e2 0x17042e2893502be) (w 0x367c4a882170b7a 0x25aa032c5131916 0x29b44298dc317a6 0x367c4a880650a0e))))))) (q (q (q (q (q (q (w 0x13c42898c8b042e 0x2a1a032c53b0dc2 0x2a61f383e1075a 0xde442a8a87161d) (w 0x312c03240bb8152 0x383a032c429058a 0x13c4370853b0daa 0x302a162c42900ca)) (q (w 0x91413d464f99b6 0x4fc190880d049a 0x1f40c281150272 0xfdc4bb8a7112e2) (w 0x8a4281848107fe 0x214c48587bd14da 0x1be419a82f710b6 0x231c1098b0d12a6))) (q (q (w 0x35c36a893901de 0x25b429d86e109e2 0x31c209cc983123a 0x29b442989f70df2) (w 0x14ec27881390a0e 0x17042de88e51306 0x19421485bb0b8a 0x7846d64065858a)) (q (w 0x2fcc14583590652 0x14ec2788e288273 0xb1601e825283c3 0x37e2032c73100c9) (w 0x1e6a214c0070016 0x4223a8c35d06c6 0x52c12b881706f6 0xf24535832902a2)))) (q (q (q (w 0x1d6e210851c8213 0x24a23afc5f70c11 0x3bc44f4a718da2 0x22ba586cb41112e) (w 0x1c8a587c94501d2 0x4d43ad4c4b8cfe 0x367e58e87108eb7 0x2362032c5e700c9)) (q (w 0x9f2084c8f90212 0x2aa26d6c2f30caa 0xf1e1e389d106f6 0xa2a554ca6d1229) (w 0x110a6dcc2dd05ce 0x14ec3708063024e 0x2a0c10988e480c7 0x2db45de8b829b87))) (q (q (w 0x39244634b6d9b86 0x2db65b688c111b2 0x2e0e4a98e4712d1 0x37e648d8c591239) (w 0xf161e283bf0515 0x25a2129c5f704a5 0x240a084c6d50212 0x252c0718e1d822a)) (q (w 0x42436a8dfb1302 0xcaa084c72d05fe 0x383c47083b703c6 0x13c40848b25126e) (w 0x2a92084c53b0dc2 0x23644c083c718c2 0x2a921e3c6d512d2 0x2d046fdc3b70712))))) (q (q (q (q (w 0xf1c49b8e0f129e 0x48448180d701c6 0x1b84278892f0212 0x1cc439682ff0a76) (w 0x1b545f389808213 0x38a6723894e9c4f 0x1b842788e271c1e 0x1cb408482ff0a76)) (q (w 0x3441e341098e62 0x8545ef825d02b6 0x25a44c088d917f2 0x167c17f85130daa) (w 0x37ec461415b8b42 0x56c49b8939129e 0x4242cf85a105fe 0x37ee2cf8e2682b7))) (q (q (w 0x56c6fd8e291271 0x1cc4084859f05fe 0xb9409c410980ca 0x4e61db83df05b6) (w 0xe1c5868e1d17e5 0x228445c81390712 0x2f8445c8e470a26 0x1b842788e0f0e5a)) (q (w 0x56e18082ff0a76 0x225c5de83890271 0x2f8645088a31172 0x854462899311a5) (w 0x264c4bc4a6594ca 0x645838a6512a6 0x4840f9817100ae 0x13c4370853b024a)))) (q (q (q (w 0x29dc616832a94cb 0x14245328b83160f 0x285c08a812107de 0x21445eb876f14da) (w 0x337c19f885b10a6 0x13c42898be101d2 0x165c17f853b0dc2 0x56c2ce85a10b3e)) (q (w 0x99a084c0650212 0x56e29d86e107f6 0x24ba084c7310211 0xce45eb43ef8e5a) (w 0xbc41f14a65824e 0xbfc39688b90712 0x2c6c44b8899042a 0x378445184f10a76))) (q (q (w 0x2f5c3de8a6d0266 0x1be419a885b10a6 0x299429d88a307de 0x42603281090e62) (w 0x246c48e8e3117ad 0x357446142ff8156 0xf1e32f83c7129e 0x2e4436a8e431271)) (q (w 0x65c24043ef82be 0x371436c8e329723 0x12241ef4be1929e 0x24dc6f0c3b705e2) (w 0x2f861108be10daa 0x2f846fdce371c51 0x197c0fc8e0f8bea 0x35c40783c707de)))))) (q (q (q (q (q (w 0x1b845048903142e 0x387639682ff0a76 0x229442c88151c1d 0x7e400087bf0686) (w 0x35c1e3865f01da 0x1cb417f822f0a76 0x2f842fa434382be 0x197c4a58e4703e6)) (q (w 0xd0c2838a6d1022 0x4541f781310256 0x14ec278872d1c3a 0x2abc6fd412b85fe) (w 0x167c2d0865f078e 0x2362095c2ff0256 0x2e0a17fc8c51bc2 0x1cb417f821d1766))) (q (q (w 0x10143c6825285ff 0x133c60242538e6e 0xcc051843b03be 0x11c44bc841904a6) (w 0x25c403e86551326 0x221426c849909c6 0x7cc6e1821b0bea 0x231c1fa815f045e)) (q (w 0x2db44a9425392a6 0x62469e884e8687 0x10ec2678d72878f 0x17d4100888487df) (w 0xfbc23884d909da 0x15cc03e86551326 0x94c6cb8343078e 0xfd417f8953118e)))) (q (q (q (w 0x29b4417880f0a06 0x3bc07880df0f0e 0x200c4028a1701ae 0x240c055872d1012) (w 0x144c27e8bd71412 0x14ec37086ef09e2 0x246c5fc891c84a7 0xbc30684168687)) (q (w 0x11c413f86b30962 0x138c4ac807d0caa 0x2fe426c888305e2 0xf1e0f982210bea) (w 0x10641e38c091705 0x29b450b88110a2e 0x13f417f8b1b0fea 0x1cb429d86e109e2))) (q (q (w 0x1c7c26a85e2878f 0xe544b844cf8e42 0x13c4326865512ee 0x197e2d78c3e8c1b) (w 0x231c4b88a2309d2 0x29b450b8b1b1402 0x1efe2788811101e 0xe3c5118abd0cbd)) (q (w 0x13ac61f48838cee 0x23944fb88850bae 0x220c46381f90416 0x136426687bf0bea) (w 0x25e43068aeb0d56 0x2fcc17386771242 0x1cb41e3898112a6 0x14ec12981150686))))) (q (q (q (q (w 0x230410e8bbc84a7 0xd0e48d891d1266 0x19dc51142ff85fe 0x183632a8472878f) (w 0x17dc18383f51652 0x5dc4c9897907de 0x13c4289814502f2 0xf1c5f947bf8bf6)) (q (w 0x1a743488d9e9107 0x27dc57889c293ef 0x195418383f508e2 0x200c3df8d3d0ae6) (w 0x13c427e8bd71412 0xfbc29d86e10dde 0x25e42fb8513028a 0x45442780731326))) (q (q (w 0x254c46385811106 0x16841a182ff1302 0x4ac12985950b3e 0x135c00580ae8257) (w 0x2d5452781ed0afa 0xb845e683ff0342 0x226c1f186d1069a 0x280c4608389045a)) (q (w 0x298448c892b1636 0x1cec39689330daa 0x13c42838503003e 0x285c0af822f0a76) (w 0x247446f8217077a 0xf8c34f871e803f 0x24cc46083891ab6 0x7c2ca859f0b42)))) (q (q (q (w 0x29b446f83bd042e 0x454099812d026a 0x22945eb885310a2 0x42409580ab123a) (w 0x38cc607401f80ca 0x686396894f0db2 0x1ac402986230875 0x19543e18af308e2)) (q (w 0x1364271893f00fa 0x7cc11085f51102 0x68436a8e4705e2 0x29b4407850307ea) (w 0x282419a8803142e 0x1b84278851317ae 0x358460341a18a76 0x2b6458d42538e5a))) (q (q (w 0x1b547248e230df2 0x13c40d0813304a6 0x21220d0c3170a76 0xbfe3a085ff0696) (w 0x99c20d815b14cd 0x253c10e8e3682b7 0x874723430791b2 0xc1e18386d51186)) (q (w 0x2f5c0998e4904a5 0x167c2d08307066a 0x42409583170342 0x31c20d0c01f00ca) (w 0x94e6488bd7066a 0xc1e2eb85df187d 0xd0e0d086d51921 0x35c4638dc31b9d)))))))))) (q (q (q (w 0x214c53685071636 0x13f41a189390df2 0x14ec37784f10a26 0x6841298133022a) (w 0x194084812b003e 0x16bc0d181ea84a7 0x139c2748c3f060e 0x7ae03e865508e2)) (q (w 0x14ec37084f102b5 0x266417f415b8b3e 0xbfe284830f061a 0x2c744bc869119fd) (w 0x374c5018aeb06fa 0x61c0f5891308ce 0x195417f80d703c2 0x56c4b8807d0b02))) (q (q (w 0x145c4728dc30832 0x285c08a8133025a 0x21445eb874914da 0x242c17b885b10a6) (w 0x1b5449c86f9066a 0x167c2d08981118e 0x4ac00f81a104a6 0x19429d86e109e2)) (q (w 0x7e084815f045e 0x19dc13f82a30e21 0x7a084c65505ce 0x2d5c09c401f8e62) (w 0x56e5ef82571c6e 0x11720c3c6970e3d 0x2b344b441a189b2 0x3c3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982156111924),(15,77073670124933020702662741),(18,8560262142083443769477),(30,108203214755541699262603271),(32,130868802688602808906743815),(37,113260906135695),(42,67103352950436192794558599),(49,321047155025504792638101754159215139189910351785435156),(50,38085627907365398196707413),(51,7969714099905612619911),(84,869298094457823392),(85,1376313),(93,1139516820879122592),(98,2393557093766823631470800968851478),(103,130869245464505973024653331),(123,7969961830870668173448),(132,9335043403727584436360),(135,954862087519273109),(137,1148544912331448513),(149,42372245886311015897689039314017058870),(155,212945636025492529259076435972),(156,631414104688183312657889370264),(169,9408812373322373521543),(173,77076917076191503120146584),(195,140203236245679),(208,99139628415845147576139784),(210,999920078253432979),(216,2393557093766823631470801103085588),(240,76167972019532010070442038),(243,122607224676495),(244,16040517807),(247,1148544911525994671),(276,15089819494550180372486),(277,84630747841657307924733972),(278,139101979811997),(279,548888),(283,881501563393400308432514744324),(284,1315106069726666756),(298,1324114368627269638),(307,1391947130046575228457241343839207356894030112405633172293754041049094),(308,127005875314838),(311,58337681405923517195878537),(321,1806001728584532012),(324,1135011022027219100),(325,12483674284),(344,108203214755541699464142895),(345,56494340006368608151984496294695583748),(347,93696104703966975552249871),(349,139101106634816),(351,126941269622481847775969294),(354,7261830582517546880698291272990743),(369,7674633752569565028492),(372,869298094659051665),(374,1139538263033618577),(380,419245489656327940694835022079388746301444),(383,1391947130046575228457241288077815623465329002062569658169170839355398),(385,567647482688692371098211988829132670017573),(387,9408843892471847182400),(397,1785005566613209172068741805162504),(401,6715326459403781218327),(414,1040449724912705683),(421,15053110685878018875453),(435,1491011),(440,38365811920806453636391324482660539411576364630033),(441,307041168638452088749129302044),(445,103915996954781),(453,1148538865956675741),(458,2089338281477209058700046337982537),(463,7896161325634938413108),(469,311992928795602618697247981598),(482,105015642783903),(483,77078356043826441867206806),(492,616541292024939335030250086422),(503,1148544363179597958),(504,108311694327940),(505,109411205955716),(508,107599010100150317097787465),(513,25390246441303524251942918),(514,247610980104290664207699984388),(520,954875284611965060),(521,1026932878649892996),(522,1026937276696404100),(523,1026937276964839556),(532,1135026966690889852),(539,963883583378350214),(540,1035941177416278150),(541,1035945575865442438),(545,255945842735248664961923183034647183938624240677470228),(575,8560329682331811217544),(576,15053020595190753755202),(578,112709740839044),(580,1148557006153957565),(581,113809252466820),(583,107598235323379625314820132),(584,120406322233476),(585,7969952812676565639318),(586,13208413748962578186278),(590,462800636147486141472262206144633223823364),(597,130857454641328),(608,108203214755541699263078479),(615,1148537766109757598),(616,70126220897290830721892486),(626,24483625863555102776827908),(637,15052948535398095282194),(642,232760535889618946930870845460),(645,63140865368410444705342629295335899156),(652,12617996333166656798742),(655,1906764406486890619787100750528520),(664,1540300897388240966),(688,977398225181523992),(703,6752319061382450806814),(704,105561438584896),(705,12986917703841495646235),(706,13208413752811003355174),(709,1270082716897075218),(717,102763306808175503287689289),(723,126035128849273411341033549),(732,1135029716476592284),(735,14610393321811133169730),(742,846786653540582525608260788249),(749,7969961827575153287318),(752,103366958029716727928627222),(754,1144036915731349662),(756,9408839382823362355357),(764,4685864854623749578781),(766,51177813389013529809865595747207389204),(773,9372008966515296960686),(774,7969898772232433639560),(782,1076488417469587590),(783,631424683637677689901174554777),(784,11474145060614866092052),(790,8781695141207319584934),(801,136904701575369),(807,140202632118431),(814,1860051524471373874),(815,76472712479359561232523328),(816,119989023840511190087385094),(817,1148544911861424294),(821,269902968788186869195566759980),(822,1639378441399271468),(830,1135037413527748780),(832,314470321470415540720478142508),(833,1022574139598789428403421913126),(835,1648386740299874350),(844,1144045712428351662),(851,7969961814377993674887),(854,9408902454662783434928),(867,15938536383717355175986),(878,139653412757623),(892,13872496536165005320245),(894,14905536733288342437946),(897,13208413748962577801223),(921,1751936540138848260),(922,62870636653085369849487502),(923,1769950938648330244),(924,136904768675993),(925,1787965337157812228),(926,128450951049373550557331463),(927,1823994134176776196),(928,1842008532686258180),(929,9924825742699498405954),(930,1032474637598514425730978979908),(931,869299193499615293),(932,3547445),(933,124825944559043676800860182),(934,1148524020469522592),(935,1751958533056086060),(936,14905446628856040955950),(937,17614299407966004495187798652459606020),(940,1603340298196131908),(941,846786653429897554816993255431),(942,3481873),(943,13134550211474074664996),(944,1769972931565568044),(945,37480722203628425615786028),(946,93696104730989123407650835),(950,3514649),(951,3547417),(954,93091014645394101443600404),(956,3416349),(958,3514653),(959,3547421),(960,3383583),(961,140200686051496),(962,19608019637851744244579809760379093014),(963,3547423),(967,3252519),(968,30830043577577798159613956),(969,14499618272979467206722),(970,14794766178158820032578),(971,1783483730447679532),(972,14942340130748496445506),(973,1819512527466643500),(974,1842030525603495980),(975,15385134061506068627506),(980,2531609),(981,3449141),(984,1117012568181407864),(985,10367340416192292995092),(987,3449143),(990,3547447),(992,140203236565190),(993,1148545462221480112),(994,869298093987987519),(995,7221379649562506723196548432937037),(997,3547457),(998,118209782268057),(999,1035932380182200488),(1000,2150158273491421285300415744196626),(1001,999917329072070806),(1002,139102986404013),(1003,252563344724350999821138575364),(1006,3449161),(1007,3481929),(1008,2941257),(1010,14757962780698666025018),(1011,9371815253445391384600),(1012,37056632180424777868648959363538632844),(1013,981897982156013702),(1014,1026900988382969956),(1015,900800198816596040),(1016,767558489734897463723427094553),(1017,954843394345042004),(1019,2941269),(1020,3449173),(1022,12544348968460267200532),(1024,31133566489239492302766102),(1027,17282053251296826546188019068156821526),(1030,864771401797632064),(1034,3514721),(1035,1134987379439861884),(1037,1143994578694602878),(1038,103366241058837),(1039,3514711),(1040,3121509),(1041,3481957),(1044,3383655),(1046,3449191),(1047,3481959),(1052,8560262138234951237713),(1053,37480722140567033904218156),(1054,1765480330611507246),(1056,963850593599782998),(1059,819735405523927094),(1060,15237560108916392214578),(1061,1035908187637710950),(1062,684627416702812184),(1066,139101174472878),(1067,3088743),(1070,9150409303414520447096),(1071,93694961046367352297766943),(1072,1044962120432017577),(1073,103669742742809814099181590),(1074,574473093641759578005508784260),(1075,3416445),(1076,2454463747326441678224943078383636),(1077,7121298999746992775313),(1080,3383679),(1081,1148524020133838998),(1085,86871888756769),(1086,901327947572963502295234478148),(1087,4219177001118470015299023543566472),(1091,1044931881915940903),(1107,17114800359),(1114,139100435546166),(1119,3136252768093556908040),(1124,12818784323),(1130,7121258459652959666300),(1134,12101532526851450413073),(1139,7969898756287098986646),(1140,711649014467035166),(1146,7121267463548511133719),(1150,138550545686580),(1151,84628017489329076144701465),(1152,77078171553884201188122744),(1153,36573474445607390108893204),(1154,1148547662922703024),(1155,26599504279786335974375444),(1156,1022571721747150195846537592854),(1157,933443362874238885030605004807),(1158,1022566885453503851782761398294),(1159,9335115477817450897565),(1160,574473094970082794893888102536),(1161,15053020596840490975298),(1162,69125028087449841710086479250392236105),(1163,2454463747326441790823180771172377),(1168,1148547662855143593),(1175,83571205636120),(1182,9408839382274747580574),(1189,9298028290349525336118),(1194,136902687924377),(1195,9371972920119111884869),(1202,106115154411670),(1207,9371972920119112179817),(1214,7261949424761318277199185171636231),(1219,12618117933655130808342),(1220,118210252169369),(1221,8412616116501197168692),(1223,9298185943824139755625),(1224,1035953272983052388),(1225,1148544910854791304),(1226,586853704731496090487578239174),(1227,3189150858733424164177580376726053472253952017),(1228,93091014604860055328292869),(1229,140203236188329),(1231,1116972980930379896),(1233,140202162528415),(1235,1148524019664150688),(1241,9334903781686459678748),(1249,140203705950380),(1256,140200551833772),(1266,3969979134355033190765393884673595603453288516),(1271,9408866420359413891126),(1273,9408839382274545287198),(1275,9408979019704001241245),(1279,116561655308377),(1280,12618036868861838114889),(1281,12618036865563303231567),(1282,117661972242521),(1283,9187383865151929393300),(1284,103367511432038939215175702),(1285,140200686117036),(1286,3416421),(1287,3210048751587784073224),(1288,1540278906014392345),(1289,11363577188362450542617),(1290,1148536666665377990),(1291,3383639),(1292,2810185),(1293,3383607),(1294,1531273906991308868),(1295,19607897943394122334570776875350802452),(1296,2393542236369772647757286555721750),(1297,77078356115904377541337238),(1298,30225580658762184805892100),(1299,693272719272588296476533399572),(1300,19608019702233996569353263451172159508),(1301,84931392682915844300881942),(1302,12617996333166656643094),(1303,93696104730989123407880214),(1304,93694961032856553415680031),(1305,31133234447846165530722324),(1306,1148536116774953113),(1307,93089501971846011145134105),(1308,1067452076055625780),(1309,136351589564536),(1310,12147720312),(1311,106115691282591),(1312,7969862721992052097160),(1313,108203214782563847118823494),(1314,1121515614495211592),(1315,977347095474798616),(1316,2810197),(1317,2531613),(1318,93391917921215851992055840),(1320,12654889823513166348320),(1321,12654862798066708676628),(1322,36573474423088291454156820),(1323,136903694819497),(1324,140202632290463),(1325,2941271),(1326,257522056942897136030431387656),(1327,36572293687334791633207316),(1328,17114652862),(1329,140203236270263),(1330,36573843389496063554936857),(1331,3791270980257068921273857355429266310136504326),(1332,140203236565158),(1333,140200014766230),(1334,3416405),(1335,12581102847218328141856),(1336,16979918948),(1337,11363739315200122454036),(1338,1866130252360779871084523250941964),(1339,7084117225690567483415),(1340,15384836788193312669716),(1341,2109620692288900960889202582781972),(1342,2793757),(1343,1866192158128120523177374324523020),(1344,299609902658406729827106422804),(1345,869283249036443676),(1346,16711876809),(1347,106115355779241),(1348,8006697660043565269044),(1349,7822288786995836600404),(1350,7969952819276588228756),(1351,106115489931424),(1352,136901278269492),(1353,16711122996),(1354,9150274193224595308596),(1355,139103590645948),(1356,139104864895060),(1357,16979525716),(1358,16979230772),(1359,262470492037476332793191841836),(1360,16979525684),(1361,100616656568455),(1362,106115624304809),(1363,968384434159108228),(1364,56663515626966255401613288060264005705),(1365,9408979015856314253487),(1366,1148524019664019609),(1368,3088693),(1369,869295344739147911),(1370,139654620700759),(1371,574473094970082794893887996036),(1372,105015844151461),(1373,3416373),(1374,139101979771037),(1375,99437395542479395497361416),(1376,2793781),(1377,1785062519713513864012229450694676),(1378,977365239832690760),(1379,2924885),(1380,2109620692289638961272484285153300),(1381,855784546259771542),(1383,1866199586675567090989660689842196),(1384,128150748948012475185659933),(1385,3514709),(1386,1134990675222896664),(1387,1044941227764777096),(1389,869298094457749649),(1390,7121159368915345899656),(1391,1139541563179573424),(1392,12544182333623511703572),(1393,136354877857879),(1394,1044930232648499336),(1395,8560158544446727987336),(1396,106115624149152),(1397,1139538263033618601),(1398,85838345148890670566637580),(1399,1071984266475577509),(1400,1071967223843987592),(1401,905329639316308104),(1402,1139516820409262233),(1403,7221379649562506678158902086107156),(1404,1785067471473744778998824801976342),(1405,1135023667752697945),(1406,954873082366599192),(1407,102762421323924269040902169),(1408,7969714102104837128325),(1409,11363568181163262910484),(1410,12138380989449298903072),(1411,3712052377564414641254526166966295),(1412,886400735498763035597402202185),(1413,11363464596172743024676),(1414,810733705034899477),(1415,8412526029114077519893),(1416,981901280825409620),(1417,103064763441275221303656456),(1418,8560081976655388745861),(1419,1139531116677685405),(1420,93696104730989123407880230),(1421,12544182333624451244061),(1422,139100905914525),(1423,13134568226422340083780),(1424,2810167),(1425,139652339048534),(1426,8191165085933495566388),(1427,232759326963731764562383650841),(1428,8412616123095850721344),(1429,1866199586675566982899421140910088),(1430,103669742715787666243502102),(1431,13134568226422339821604),(1432,3514697),(1433,17047027837),(1434,8117414155484147056661),(1435,139652204830804),(1436,130857454403693),(1437,106114684543133),(1438,124523196739434889154707524),(1439,102762421323925919114084425),(1440,810733700538114069),(1441,139650862661757),(1442,106115489980583),(1443,933434598162037657476048125972),(1444,130857723297873),(1445,9298230997419579277484),(1446,67102393593621030745907350),(1447,8412616116498780954676),(1448,1040433780048076967),(1449,11363577185613537116185),(1450,14610298737421724516418),(1451,106115557138606),(1452,2190757759251544668352068463411268),(1453,129661131472797063147208772),(1454,864791196093325337),(1455,93090424309049696622772249),(1456,314463369482712331315556114457),(1457,17281748995341499459303909360840900616),(1458,756683907134595081),(1459,105563585519641),(1460,2793753),(1461,139653278539876),(1463,106113543676049),(1464,12544182333624451047444),(1465,215427259092119380839597547540),(1466,1785067471473744751977227037753366),(1467,869299194304913553),(1468,140203706032311),(1469,1040437078246555702),(1470,13208332683068834390054),(1471,103367511405016790554009622),(1472,693273020434118520414937350149),(1474,959367336615452819),(1475,16711483516),(1476,7822131103828367826967),(1477,7674606730971398152334),(1478,139650862653504),(1479,106115489849489),(1480,1010191111469124477347149619227),(1481,106115020087441),(1482,102763306745121808962527252),(1483,1148524020469334161),(1484,102763306749625409193877524),(1485,2150128559605231334346751075393563),(1486,963857191877664901),(1487,9150553435095270719608),(1488,292182262422707962826025254932),(1489,869298644079460476),(1490,9297870650066298150935),(1491,16644374653),(1492,1117009263874220057),(1493,106115557081245),(1494,13356163207),(1495,103669226351078687398985736),(1496,869295345208918173),(1497,106115154313373),(1498,12581165904211053658180),(1499,106115489857695),(1500,1148521271623147677),(1501,7969898751339095335045),(1503,389300641935207681905832873525591345864708),(1504,9372081014208897974367),(1505,846786653651262990050518048787),(1506,12281241623),(1507,972894623742074901),(1508,16711999704),(1509,869299193432563872),(1510,12953534641),(1511,7047444454062500708488),(1512,12752183319),(1513,139101174423712),(1514,108203214755541699262930991),(1515,36573843389496063554945046),(1516,13909268418326325411862),(1517,262468981064678267941168398340),(1518,855787295844065437),(1519,140200686051494),(1521,127558852092039),(1522,140200484675759),(1523,140200686035104),(1524,3166850113202627131669033295454382120826470417),(1525,103366958029716727928528918),(1526,17114259631),(1527,108203214782563847118823462),(1528,869295345141809302),(1529,140200014872726),(1530,8560113501852780404871),(1531,1148537216421077175),(1532,140200686051478),(1533,9150485846462082768921),(1534,103367511432038389325045782),(1535,102763306749625409194074141),(1536,846786653983331405525146026057),(1537,869295344537821334),(1538,17114579007),(1539,9297978755151536250903),(1540,1148524020133863584),(1541,1148539962448511135),(1542,8486322015906839584791),(1543,9298185943824139460677),(1544,140202632290479),(1545,1866199586675050582155596822396948),(1546,1866199586675050582155596822380552),(1547,139654889193593),(1548,8458230324885248585012813404741700),(1549,118210788769887),(1550,1032468592268291441402105470996),(1551,14647012062339038109700),(1552,20106967018098210301819223542295945241),(1553,9150454357554480742416),(1554,106115154305174),(1555,1144034165945630846),(1556,140202162503839),(1557,1032478869355391905498124402725),(1558,869299739899117598),(1559,693273021504043187489376247827),(1560,77078171589914098054824056),(1561,9408956488510650957944),(1562,15287907014040200980392813865637978132),(1563,7646760601025529179849719768604697),(1564,887303695062114436),(1565,1148536666665377993),(1566,9150589481488032718968),(1567,981897982156210240),(1568,2576128490155799620174094440783916),(1569,9408708775685859311775),(1570,53199119357155448965939336),(1571,76774722469722402436710526),(1572,767558489956262898957153460249),(1573,140202632265839),(1574,9408708775685859303581),(1575,7121289985950399848601),(1576,1040453574143418569),(1577,107598235323386772811522116),(1578,140202632208543),(1579,17114652894),(1580,140202632290487),(1581,9298127387684947132540),(1582,954862087519248519),(1583,103366958002694580072947734),(1584,869298644079050780),(1585,113944505377854945593819144),(1586,2454463747326441660198998019063816),(1587,140202162446495),(1588,7932964712097090289694),(1589,9298163434072474353694),(1590,1148545463832150192),(1591,13134568226422474448964),(1593,1148524020469522608),(1594,76473118285205137123434641),(1595,12147720276),(1596,1071984270166909129),(1597,140203236450505),(1598,139651399524424),(1599,9408974489713611079710),(1600,8560194582591139094664),(1601,108312969494662),(1602,139653412790374),(1603,1026937276964839589),(1604,1040449725718405270),(1605,139652339318879),(1606,1148545463832068262),(1607,65893578449967793822720146),(1608,16913006713),(1609,77078319127825790715002910),(1610,9298127393180827484190),(1611,1144020420103487504),(1612,13245307245356535971896),(1613,8043748802220925706372),(1614,981902380337037398),(1615,869298094457880751),(1616,1004424227301474462),(1617,139650191532151),(1618,140202632208556),(1619,1480779323962796200050553404915721),(1620,9335169515514481582200),(1621,129660762420795607546511374),(1622,141572087769837562967040294505719246561288),(1623,140202632290476),(1624,981897982155882520),(1625,140203706032305),(1626,129660541032845124865015816),(1627,139654620749944),(1628,12987449131896866013216),(1629,140203236270257),(1630,1117012568382709880),(1631,1144052854421422175),(1632,2941239),(1633,140202632143007),(1634,77078319204407881946759340),(1635,1135007167897313334),(1636,1040450275608019079),(1637,15348114458274760884256),(1638,106115489857681),(1639,1135037413527748773),(1640,70125667467949770584162437),(1641,108207678930658481849278502),(1642,66498484090639526938181777),(1643,17114316975),(1644,140203705884831),(1645,17114194079),(1646,136352864346137),(1647,113643491687322916674248729),(1648,13171389648178554486852),(1649,93695551342177711003418671),(1650,767558491468895913001336619015),(1651,28317776302989068642133190450579977017154502541316),(1652,136900472676377),(1653,106115154436265),(1654,1148538315999994054),(1655,140203236335814),(1656,102762421323925919113617413),(1657,136905171468519),(1658,122608969900183),(1659,1035950523265114246),(1660,16711852233),(1661,139654889177209),(1662,1035950524204638342),(1663,71939646596761015184359593),(1664,1044961021591658672),(1665,15975150612950527803412),(1666,15975623494759893843988),(1667,17047027833),(1668,37480722203628425615786021),(1669,16912810105),(1670,16644743336),(1671,69521204589664904475230342),(1672,999917878961954969),(1673,855784546259615879),(1674,1121523864927010968),(1675,19608344260406572436277187413438677014),(1676,17047691432),(1677,1376321),(1678,972895730301067417),(1679,12544321949061593341972),(1680,314465183129844807774209490964),(1681,8191165085933495549982),(1682,15384980920975722192925),(1683,85839452097665674579779604),(1684,9298028307394237268089),(1685,103367622112502831582208031),(1686,1035937876733272169),(1687,17114316895),(1688,1035925232349929606),(1689,2190757759251544668354817846444052),(1690,12544240884268099248148),(1691,17047715961),(1692,3088695),(1693,3136252768093556908054),(1694,7969754636151019479173),(1695,17114341551),(1696,999917878961823879),(1697,693273020434118520415205924886),(1698,84628054292745229137264660),(1699,1531270607113789465),(1700,9187523501482879549592),(1701,12580949705037439189012),(1702,140202632265903),(1703,8117540287063193264261),(1704,1031427680908943508),(1705,693273020434118519865450110998),(1706,93090424327065744601137181),(1707,136353804632183),(1708,1906761930002459846718472539512863),(1709,1139540462862344349),(1710,1139516819939500185),(1711,1405339059646391056014065743371119800312117359835577146199785160622084),(1713,7933005268139210096788),(1714,981888633220071579),(1715,140201625632927),(1716,1148544911525994665),(1717,103367511432038389324652566),(1718,767558489956258394258014412822),(1719,93696104730988573517668377),(1720,1044928033423761544),(1721,140202632405191),(1722,140202632241307),(1723,8560262140434176311432),(1724,2454463747326441660198998019063828),(1725,106114684551231),(1726,122060287959175),(1727,972895727079465095),(1728,255046176938117856474140295190),(1729,972895730300936327),(1730,129757942775889),(1731,11400502217102437531668),(1732,693273021061321329719944331281),(1733,8560113505701406646407),(1734,8560081976655523029127),(1735,107598235323386772274618404),(1736,1121515609998917656),(1737,8486529194685113376822),(1738,1044931881915940873),(1739,6752269527285920596103),(1740,11363464596172743024660),(1741,8449478080004202143892),(1742,1062977069368484009),(1744,968373436022988947),(1745,70126183859670450447646854),(1746,8560158541147924627616),(1747,1071986467646464175),(1748,262463237744553761983627837444),(1749,1785062519713513841494781069770772),(1750,905316444975276168),(1751,16711876777),(1752,136899399221272),(1753,16711868617),(1754,62871706577752443885592712),(1755,7563957791726800871560),(1756,12483698857),(1757,1044931881915711525),(1758,9408978994411810840729),(1759,869299194304913561),(1760,8560104498502420471974),(1762,1135017066924834897),(1763,76168193389470842753155196),(1764,693273020434010430175254290440),(1765,3791270978429380427069598030200042401133142022),(1766,136904768659609),(1767,614082944839078682571887001748),(1768,21763099804354644795244548),(1770,5030572427117177516946135622762616),(1771,1906764406487444022121956890583060),(1772,1139541563179376841),(1773,262470492037476332790507159556),(1774,99135754527531525179252804),(1775,7646760607675248525644175455338518),(1776,1148557006153900201),(1777,1044931881915957381),(1778,954873083440341017),(1779,7822122094977765023765),(1780,954848886466486293),(1781,122105418783589787358388268),(1782,19608019702233996569353263451574837268),(1783,19608019702233996569393809042360705044),(1784,1044962121572753543),(1785,14610298740171107565634),(1786,93090424349583742737989661),(1787,11437373172956055117849),(1788,1148539962044973110),(1790,1148548212476879039),(1791,113944468511401592092008479),(1792,972865490711109768),(1793,693273020434127527614594883604),(1794,69519950026403262925840521),(1795,130869466852455905547681800),(1796,17614096554156082120614521895129235460),(1797,9408915944018437120176),(1798,1022566885453503851782761398297),(1800,345756795504816896705242700447662262100050),(1801,6235720159176139391109),(1802,7969961814378463568008),(1803,869298643810984093),(1804,631407757753807323065209356340),(1805,118761685573767),(1807,841827035254919523731119710245),(1808,17614096554156082120668585983862038572),(1810,1044931881915957285),(1813,1035941177416278159),(1814,8458014895210186520411667782082585),(1816,140200686051351),(1817,631425590774800289088237019289),(1818,869295345208918175),(1819,1148524019999645856),(1820,119989097627488584571437060),(1821,1148524020133920928),(1822,103064726547790922779271190),(1823,1148524020469407904),(1824,1148518521837445273),(1826,869299194170777760),(1827,1148557006153785504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721343,get4 s2721343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7a0f5c0210939 0xbfc0f5425390aa 0x7ae2848507061e 0xd0e1b182330615) (w 0x2c1a1a6c35d0f35 0x1aaa24ec121022a 0x188e320868905ce 0xa2a34fc00b0fd5)) (q (w 0xf7c64f87bf875a 0x1cb436a89fc8fd7 0x9bc1388472909f 0x300c10a89b907ba) (w 0x30b43e883f50832 0x46c284851711f6 0x29b450b81150242 0x214c4288bd70712))) (q (q (w 0x337c19f89fd11b6 0x165c2cf85a101d2 0x15dc4278e1112a2 0x1bbc278851309fa) (w 0x25ac4d2853b0dc2 0x24d403288bb14ca 0x9be00f8983003e 0x9c600f884f12a1)) (q (w 0xcd44018d250fcd 0x1b842788bd71412 0x19d464343dd8a76 0x1acc13f84710cde) (w 0x138c4dc807d0caa 0x17d4178841909b2 0x29b450b88110a2e 0x22542d08b1b0fea)))) (q (q (q (w 0x7cc10e822111b6 0x14ec37084f109fa 0x24d44c1872d13fa 0x1cb45e989fc8fa3) (w 0x260c03282710fa2 0x99a427c26f003e 0x141c0f5851705fe 0x21443a48a6d142e)) (q (w 0x242c096885b10a6 0x25ac19a82f70df2 0x1f446e780d7109e 0x13f439683dd022a) (w 0x1b8437784f10a26 0x57c4d280650a76 0x7c4c1893504de 0x2fc442a401f84e2))) (q (q (w 0x1cc400f40658152 0x7ae15a8254803f 0xca200fc729003d 0xce4031425584be) (w 0xf9c1728a3e80c7 0xecc3df42679b7e 0x964035827484df 0x9f4326824a84e3)) (q (w 0x39c3a042e584ea 0x17dc3e342ff81b6 0x145a1eeca0d14da 0x9da3dfc41f175e) (w 0x232a3e3cde30496 0x1f464b889b71aba 0x1a623c7c78f16a9 0xa5411c484f89ce))))) (q (q (q (q (w 0x1cb436a89f08473 0x25ea441c01f1292 0x385c5d8489b8e62 0x2142054c21d0152) (w 0x229617b86f90cba 0x25ec2e18c5913e9 0x22944b185bb0e62 0x13c4370853b1106)) (q (w 0x122409c490b803e 0x4ac39689f11c8e 0x25ec39489f5076e 0x24b4289890b0e62) (w 0x14ec44188a512c6 0x7e00f84f10dc2 0x4ae0a8814b133d 0x220e62f8a5b16f9))) (q (q (w 0x134632284d10c55 0x229646b80e3116d 0x2742485c3f508e1 0x293e1948275053e) (w 0x299646d80e31175 0x2fca554caa9167d 0x229c4a34aaf90ba 0x2b666758b56959b)) (q (w 0x2abe11d8241155d 0x2174551caa3133d 0x2e82583c10301ea 0x2a4c3748b6d8b3e) (w 0x2ef640f85e09707 0x2e82473c57111cd 0x4545c14bd78b42 0x35a419585bb128e)))) (q (q (q (w 0x36b25f0c3b70e42 0x1a343134bf180f6 0x116602b84589807 0x289a5dccbb90515) (w 0x2da6278850916d2 0x2822638c2ef1121 0x1c8a643c1330b8a 0x2b3a64fc2f11c16)) (q (w 0x22dc46b88a5040e 0x34962eb87b099d7 0x35862788e3d167d 0x110a6cfc20f1121) (w 0x1eec536876d103e 0x16846754dad8f6a 0x1ac40b4ceb91ae 0x33843044dbf80e6))) (q (q (w 0x370e126827a99c3 0x2c2422a867f1691 0xbfc2404b49883e 0xfe01f87d69ba7) (w 0x20223ebc7b5063d 0x8c44434dfb9c0e 0x109c12888069c0f 0x382e2cf8ace900f)) (q (w 0xa7426880030495 0x370e1188dc29c1f 0x220e27888011106 0x383e13d8e0f04f9) (w 0x9f25dacbb50a05 0x2964470486590ca 0x38763ec8ddc9c23 0x13c459f8a490eb5)))))) (q (q (q (q (q (w 0x1d6c2108bae9493 0x13c4554475b8dda 0x29ac47b4aa98bee 0x290a5d7c1150242) (w 0x2b6418a4e239052 0x25fc4fd8b07155e 0x28ee51d872f0e4e 0x1c9c4bf815b13f5)) (q (w 0x259c51e8a3b0e5e 0x56e367801f0a26 0x17dc5a486651769 0x1f7c3fa882907f6) (w 0x28ee2788b3f0ff6 0x16ec557cc5713cd 0x1b6471989b4960f 0x285c40785f509c6))) (q (q (w 0x224409985c51412 0x1bb410b822111ee 0x2d2671b81f30a6e 0x1ac444880bf15cd) (w 0x190434488dd198a 0x35843fd89e70fbe 0x13c44ee83fb167e 0xbc400f8e370a6e)) (q (w 0x35c6cd88a4817f 0x193413f80571656 0x2ed645b82f10486 0x282c5d0823b1039) (w 0xe0447b83df0b8a 0x207671b8537042a 0x327c573cae71415 0x2e8459585bb00ae)))) (q (q (q (w 0x26d432a881d114a 0x22dc0938bb5017e 0x38dc17881f31692 0x1c9c2cf897f13f6) (w 0x1bb427886ff0e5e 0x315a05fc537003e 0x2c1c504481d8b76 0x2cfc3fa8a171ac2)) (q (w 0x177c6924b0789e2 0x2d261e18db88bbf 0x28f25dac58d0b6d 0x2fe0ad801f017e) (w 0x277c60784591105 0x317c40287df083e 0x2fa0adc4f1136e 0x15d46d740bf8d9e))) (q (q (w 0x220e03d8c8088b3 0x4e458681e91755 0x144c6048be116f2 0xe143488b4a97c3) (w 0x17147084c9f9756 0x6642404d258b76 0xbfc39f80a50f36 0x76c0ef828d0982)) (q (w 0x282c2fa8881100e 0x203c0ff821f072e 0xf7c3c383dd105e 0x201450b88e11c7e) (w 0x2cec64f88091006 0xf646b580db01ce 0x24dc0938d251706 0x2aa4544889f17c2))))) (q (q (q (q (w 0x251c4a286e90bee 0x194c45386cb0dee 0x1cbc2cf893905e2 0x254449d84f10a6e) (w 0x2fc4a6894f0e4e 0x2fc4a686c9003e 0x29b418140bf803e 0x13c462f88011006)) (q (w 0x6662fb83fb0a72 0x5b217fc2351585 0x4fc6e3430380b6 0x11dc264843a827f) (w 0x2f046f7480188e6 0x27f4372851311f2 0x1db456984429513 0x110e3d387af142e))) (q (q (w 0x205a5c1c25f09a1 0x2df44f34bc19a7a 0xfa5f0c24d04be 0x14745048321098a) (w 0xfe19882f709e2 0xfca69ec7a902d5 0x13c41ca4d9b975a 0x1d6c01b8b74872b)) (q (w 0x2864504475b8842 0x1cec4898df31bba 0x167406f80f10452 0x37741cc8e209b73) (w 0x8cc3de87df063e 0x142456187ff0ff6 0x1d6c2ce85971b72 0x13c419882f707f6)))) (q (q (q (w 0x2c6c5608df48eb7 0x2802561c2f70662 0x294e27883fb14a6 0xe6c55d8775153d) (w 0x286422a4dc78732 0x3846160826a9433 0xcc42e2839d1ab1 0xc846e18b529ab3)) (q (w 0x27746d684430c76 0xbdc19980e9133a 0x17fe2ff85088c77 0x18126e1c2b50755) (w 0xfec0cc8d610e0a 0x317c4018a0d0bee 0xf0c5a6419989e2 0x27e4397897e8787))) (q (q (w 0x138c5374705803e 0x88446b88911636 0x235a537c1f3043a 0x355c5d58133018a) (w 0xf9460483bb12ce 0x23dc2e28a6f07ce 0x167c39389fb155a 0x7c45b84f10a26)) (q (w 0x85c71a40c585e2 0x3bc08a8ba0969b 0x2b8c15188d717e6 0x30244c983df043a) (w 0x317e17888b7076e 0x235c192821d1af5 0x2e8440480ef0f7a 0x355c17b81331412))))))) (q (q (q (q (q (q (w 0x23dc2e28c5f12ce 0x167c39389fb155a 0x1954579827f049a 0xbc406289b500fa) (w 0x2fc00f88b70a26 0x316382801f13f2 0x310c4b3835b1425 0x116a621c2f11c6a)) (q (w 0x160c0b48a5d0ea6 0x138c46e80850102 0xdbc0de81bb00c2 0x85410c88d71122) (w 0x1d243b78c4303e6 0x1fec3ef87ff0efe 0x29b4408872713f6 0x167c27880e90a0e))) (q (q (w 0x17d23a9c01f017e 0x7fc5088b2b088e 0x1d4c47b81210b8a 0x1fd45368a171022) (w 0x7c278859f0a0e 0x259a3a9c0bf01d2 0x329252ec5bb18b2 0x9fc2fa82a30b76)) (q (w 0x1aca62fc0570172 0xaa42ef8d6189d2 0x5a408a8bf303e2 0xf7c14480af18be) (w 0x2bb40dd8ab30322 0x235c448896706de 0x7cc10a821911fe 0x1dbc18083bd1886)))) (q (q (q (w 0x1f0c3ff877f0e92 0x29b4408872713f6 0x167c27880e90a0e 0x2be32a82f113f2) (w 0x17d420c80571071 0x17140ff8a111656 0x204405788f70242 0x141c3fa8a6d142e)) (q (w 0x26d432a85770b3e 0x13c428984fd0ea6 0x57c382801f13f2 0x14dc05f80c501d2) (w 0x31640f8d6a815f 0x25820f8c6450ded 0x383a382c6e90dda 0x191412f8b8317c6))) (q (q (w 0xe7451047538d96 0x296c5f741fd83fa 0x16ec33f824d0bc2 0x1c8438f8329022a) (w 0x20e637483c914d6 0x16f416283f90f1d 0x20a441182c58b82 0x6642fb841f072a)) (q (w 0x25e43fa87fb0dd2 0x167c4b88753167e 0x1cbc451897712aa 0xc042788513045e) (w 0x2bc3658317017e 0x10f43298d148f1f 0x57c057851314b7 0x2e0e1e08ab89657))))) (q (q (q (q (w 0x20e45d085c511c9 0x1ba418b8983093a 0x167c36589770e4e 0x9f45c1898297c7) (w 0xca4232872708fe 0x97c3a986f710c2 0x1cbc5f189790c8a 0xc04289878f01d2)) (q (w 0x1cea3c7c0af017e 0x33840968df3046a 0x17dc0cc839507f2 0x208c3768a4907f6) (w 0x13c42cf8b3f0ff6 0x1c9c45389829493 0xd9c05f8a4912f2 0x25544b8878f12a6))) (q (q (w 0x2e0e39780af1146 0x2bc5c186cb12ed 0x17b45d04b838e5e 0x3a45ae81271c16) (w 0x254c376859f1706 0xc04278878f0e5e 0x1cac4c0478f817e 0x38725c1c78f16bb)) (q (w 0x17140988a670d06 0xcb447c8a6d049a 0x56c41c8915022a 0x26dc4d084f10ca6) (w 0x27a42fb86e9181e 0x2fc18089550ea6 0x2bc36589df0a26 0x22e43c78b8313fa)))) (q (q (q (w 0x286450041318f1e 0x27f455485e70be2 0x2604278841f0e56 0xfec09889690dda) (w 0x2bc45c8955136e 0x229c4fe41318f1e 0x260409889e90e56 0x27f2098c0af0f1e)) (q (w 0x1b2c4ef49158e56 0x1e3c05781311433 0x37ba533cb2b0263 0x20e448a4b2b8b8a) (w 0x3a43748b2b11f2 0x2fc4c081310676 0xefc54448398f1e 0x11fc13e8ab90782))) (q (q (w 0x97c430832908ca 0x3a452b883913d2 0x2fc4c081310676 0x1e3c53389b70cae) (w 0x16f46e343bf815e 0x28843b483ff098a 0x23fc5b48b731bae 0xefc4b486ed024e)) (q (w 0x2fc19d80e91342 0x1e3c4c081310422 0x4c6057878f1432 0x22ea1dfce171675) (w 0xb3c5a543c1914e 0x1e3e5d58e3e898b 0x302241ccdaf015d 0x27ac533cbf902f2)))))) (q (q (q (q (q (w 0x1d4c32987270dee 0x229c4b54a898a26 0x17145fe4b6992c2 0x27ac55688f3181a) (w 0x8745d583e69707 0x2ff63328d8497c7 0xdbc2fe850b13ca 0x1a345f188db01de)) (q (w 0x1bb45c18cf3114e 0xfec178872716d2 0x1f7c50b87ff0e92 0x21b454487fb1046) (w 0x10f459f87f515a6 0x13c432983010b3e 0x1e3e10e878e8bfb 0x2bc09885fd017d))) (q (q (w 0x66416283948bfb 0x1ba42fb8a49083e 0x208c3fa8829017e 0x167c2788b3f0ff6) (w 0x194c2fe8d488333 0x144c27e843d0332 0x26e20ccc22f015e 0x26bc39382c5914e)) (q (w 0xf02436c9550bfb 0xf0643688b10e4e 0x25543938a671371 0xf9a436c6530dee) (w 0x3bc465821d193e 0x23ac2e281331742 0x256439389b9155a 0x17ec32982f110da)))) (q (q (q (w 0x25541e086e90b3e 0xeec16d83e490db 0x11ac57842db8f1e 0x2e823c7c6b11696) (w 0x16ec5d58115161a 0xedc62c81390656 0x1202524c5131812 0x8a42d3879f0df6)) (q (w 0x2e8440384251006 0x4cc1cb8d170bc2 0x327c44c83df0b8a 0x8bc2fd84f11676) (w 0x22ec2fb86e90b3e 0x2fba2d3c2f70e4e 0x1d2441483111c0e 0x141c1b787ff0fea))) (q (q (w 0xbdc2d38b0d112e 0x22ec3488a491142 0xbc43c7867f0e4e 0x167c2fd830109e2) (w 0x295c32b83c10dd2 0x66405f886d1152 0x27920ccc0af0262 0xa1426243c19b0a)) (q (w 0x7441b683aa898b 0x284c6b58321056a 0x49c1998df711fe 0x1dbc3de86ed05ee) (w 0x1fd450b87ff0e92 0x2184232827c8b4f 0x333c13b46fb84be 0x120c273824d0d66))))) (q (q (q (q (w 0x27ac34c85f70c2e 0x19fc17885fb1492 0x36ec188486d83d2 0x4e40b4835b00ae) (w 0x27ac604849d03e6 0x1bec43686bb0dd2 0x57c1e883010a26 0x20a43ff87490ede)) (q (w 0x13c407485070fea 0x21b62fd82f10f1e 0x92c23582a50d65 0x93413b8de304fa) (w 0x2da437485f70c2e 0x15d43c7867f10da 0xbc439386f70b4e 0xc0428984fd0ca6))) (q (q (w 0x17ec057813107a2 0x141c3fa882902be 0x13c40cc80e90b3e 0x2a44684199817e) (w 0x28044018a6d17fe 0x1d4c47889d90b8a 0x22bc4aa8b4d135a 0xc0427885130d96)) (q (w 0x27964aa89ac912f 0x234410e8c9f1c7d 0x23c40998a3301de 0x257c4f089d9155a) (w 0x66405f86cb05e2 0x144c21e85750b3e 0x4c432986f709fa 0x1b2c4f04a67815e)))) (q (q (q (w 0x27944574a89914e 0x1c9c5448a670d96 0x4c405f82f1112e 0x292244bc199015e) (w 0x35a45bc899103d2 0x169c36589e112be 0x3a42cf85070e4e 0x144c0cc889702be)) (q (w 0xf4405f830109e2 0x23620ccc0af0262 0x27a420f85f90152 0x26dc18085130ea6) (w 0x2b7460345a792aa 0x56c06b8057022a 0x17ec2788a530f7e 0xf020adc9b707f6))) (q (q (w 0x28fc38c82a90d7a 0x85c13383e5072e 0x21c43ef8823180e 0x16843fa87fb1742) (w 0x2f8c46c80ef1636 0x27a4679867f0d1a 0x13c432982f102b6 0xfec2d385c30dca)) (q (w 0x22e450c8955136e 0x6640578131017e 0x13f421e845882b7 0x48406243c18a26) (w 0xed45f788f91062 0xaa413b83df049a 0x139c359867d054a 0x7a434c89e90906)))))))) (q (q (q (q (q (q (q (w 0xbc43c786fb0cfe 0x170c37287130bf6 0x23e2062ca570cae 0x7fc46c889316de) (w 0x2e8451485a1041e 0x116607481270666 0x25a436580c513bd 0x170c1e089b708b2)) (q (w 0x2fc372815b02be 0x3160cc80af0262 0x2a446c85a11551 0x144c3a989e90dd2) (w 0x56e4aa89b70602 0x27a216dc21d05b5 0x1bb432988a71476 0x25544db815b12d2))) (q (q (w 0x56e16d88d90b42 0xf7c2d08bab11b1 0x2de4178886d03d2 0x56c45c8317076e) (w 0x195c52b86cb13be 0xef447c45a793fa 0x17e62dd85c50e42 0x169c4b486ed08b2)) (q (w 0x56c45c83c1136e 0x3144fe86cb13be 0x2bc05f81310332 0x109c2128dda815f) (w 0x2bc29a8838818b 0x4c61288da8815f 0x16bc2818cbd1215 0x8a4186415b8b2a)))) (q (q (q (w 0x1f941cc835d100e 0xf743cf84810f2a 0x2bc37f84f11576 0x17dc05f833105ee) (w 0x217c5908a088333 0x6643eb43c18b8a 0x66605f833105ee 0x4b41cd824f15f1)) (q (w 0x357c3a0879d084a 0x2664283835d0696 0x1e7c1ee8343061a 0x1bfc2788abb14da) (w 0x2fc19882f7015e 0x4cc1e0435d8bee 0xbfe20082fe8783 0x282222cc2290e82))) (q (q (w 0x109c5ba45a790c6 0x1e3e55786bd84a2 0x267427889130452 0x1efe62a896705ee) (w 0x25f41cc839b1b51 0x20a418f8343007e 0x1fd43de8749142e 0x26743df85030ffe)) (q (w 0xcc417b85131aae 0x7c2788c5512ce 0xfe05f80f101be 0x267405f875b160d) (w 0x27ec62a8d5712ce 0x7c2e288f70b86 0x1cea3adc5130b76 0xfc1ff8df30f1e))))) (q (q (q (q (w 0x267406f80f10eb6 0x259c19882f70b82 0x23dc2e189fb18aa 0x13c405f85bb0b8a) (w 0xf5418f403f803e 0x14246d587ff0f7a 0x355c19882f709e2 0x23dc62a89670a26)) (q (w 0x170c4fd85bb0b8a 0x1b1a1eac01f017e 0x1cec37e819b019e 0x17dc0cc86bd0732) (w 0xbdc05786ff09e2 0x1dcc55780bf0662 0x10046f987990f2a 0x2b0c01f83d507fe))) (q (q (w 0x16f42e0899d09e2 0x31544b385131aae 0x171447b85c313f6 0xfe05f801f0b76) (w 0x33e45b8dbd12fd 0x279c5218ce30d0d 0x1ef441489fb18ae 0xffc28187ff0fea)) (q (w 0x267442289130902 0x4b422c833105ee 0x33c01f8515026a 0x27ec62a89671aae) (w 0x170c2e085bd11ee 0x13c428985bb0b8a 0x7c4ce80af017e 0x293c039885c807f)))) (q (q (q (w 0x8c4332871104d2 0x1adc5718ac91a66 0x285c4148a0917c2 0x13c41fd85090fea) (w 0x357446b40cf803e 0x66e33b828a8333 0x27ea1eac13312cd 0x145600f84598e56)) (q (w 0x279c33f80c51485 0x267408489931386 0x27442be84ce8d6f 0xf740ad81090d6e) (w 0x200c4028a6d105e 0x2bc27885131412 0x3bc46b80f101be 0x264c4f38655017e))) (q (q (w 0xfbc571815b803e 0x375403985731326 0x365c09d814110ba 0x145428984fd1b9e) (w 0x2fc07788d701ae 0xe422a4573803e 0x2cfc2718db908ba 0x56a35bc4f107f6)) (q (w 0x1adc4da899307de 0x200c4028a6d0fbe 0x14544ce85131412 0x235c10d88910426) (w 0x5dc00f80bf01de 0x244a363c1450ae6 0x264c57146fd8452 0x15cc28a81770d8e)))))) (q (q (q (q (q (w 0x56c2308aea8d8f 0x1f40c580af0caa 0x29b43ef86b7136a 0x26745048803100a) (w 0x84c10d889101ae 0x2fc07788d70ae6 0x7c28a86c717e6 0x56c1348ae282b7)) (q (w 0x27dc238415b8d8e 0x264c08483ef1386 0x1f428981450caa 0x384c0798aa28437) (w 0x26d41fa821b1b9e 0x165453680cf0a12 0x13f45048ba11006 0xfbe00f84f10a26))) (q (q (w 0x9a442e80731325 0x7c1f78ae30ae7 0x86c0848bf287df 0x14244da83f500fa) (w 0x200c2ca8a6d019e 0x7c2788a091742 0x9a40bb8992819f 0x14541f780cf15c6)) (q (w 0x198a067c15b015e 0x2b8c28c825f0832 0x16843fa8ba1142e 0x56c06788d71636) (w 0x145405f801f09e2 0x1af453089e6819f 0x13c406f80f10e7e 0x30aa0adc2f7133a)))) (q (q (q (w 0xc3418785090696 0x1e6c3ce815b1742 0xe6c3a48a6d0686 0x202440183970732) (w 0xbdc1988a090b4e 0x1c4c06789671aae 0x7c27885130a2a 0x33e05786ff017e)) (q (w 0x200c5368b1b0331 0x56e2788ab51412 0x2e845718d691aad 0xb6c46b80ef0b42) (w 0x144c067897f02b6 0x7c45b80af017e 0x37642ef40cf807e 0x86e62b86890333))) (q (q (w 0x33621a1c3991bd5 0x13f46e7434b8d2e 0xfbe06b81150a26 0x1a3c196826d0d55) (w 0x70c2d787b1055a 0xf1c33b82e7157a 0x4cc4b38bf3071e 0x235c1f7821311ee)) (q (w 0x7c05780bf01de 0x177a1e3c515022a 0xd6c62b83ef957a 0xfec5298dab13ce) (w 0x1fdc5f7466389e2 0x165433f824d0a0e 0x19540848af104fa 0x279c52989b500fa))))) (q (q (q (q (w 0x19dc173862315c6 0x7c278896717e6 0xc343ba834c8d6f 0x244c28387ff0e92) (w 0x1ed44018ce31406 0x195410d89e706ba 0x1cfc3a08663136a 0x4b417f88f711ae)) (q (w 0x4cc1988ac3026a 0x13c435b86ed05ee 0x7c4ce80af017e 0xf1c28a8713022a) (w 0x373c10e88d685ff 0xd3627e80d701de 0x2ad433f8bef13cd 0x1954358824d04be))) (q (q (w 0x13641788af30d6e 0x20444da85f500fa 0x1fd45368a6f1052 0x235c0f98b1b0b42) (w 0x13c44b380a900ca 0x196289801f069a 0xe1c1bc8a3f1c89 0x23dc1a6c21704ce)) (q (w 0xbfc4bf80650266 0x2fc01f80cf022a 0xfe00f88b7015e 0xfc4ee86d1015d) (w 0x4cc0ad403f803e 0x17140d8406591ee 0x1b942e78dee819f 0xbfe33b890e8363)))) (q (q (q (w 0x8445148a6115c5 0x45433a8a2286bb 0x16ec2ef85b506ba 0x1cac4fd8c550792) (w 0xfc19d80e9015e 0xf1e00f8967017e 0x17d425f844709c9 0x16ec00986bb0a2e)) (q (w 0x5c43ba8df5037a 0x1dfc50b881118aa 0x29b44fd876f0e92 0x168439587ff0fea) (w 0xf1c46b83651636 0x2fc19d80e909e2 0xfc00f89670422 0xd7417f89d0878f))) (q (q (w 0x2b3c55a8ae30b2a 0x4842e28b2b19d6 0x13c410883c711ee 0xcec074815f015e) (w 0x7c4b380bf007e 0x170c62a89fa85ff 0x1b444ee43c78b76 0x2bc00f82ff088f)) (q (w 0x20243a48a1285ff 0x375c6b585a707a6 0xbdc376833b01d2 0xd8c50943d3824e) (w 0xe641cd8abb0f3a 0x288456787691226 0x8446a283638b82 0x1bb409383d3097f))))))) (q (q (q (q (q (q (w 0x2674278833b05fe 0x2fc01f80e9003e 0x13961cb874685ff 0x23da14ac29506e5) (w 0x10ea1b9c5c5078e 0x21544ca86930d1a 0x1acc1ef86b10cde 0x138c4da82f10caa)) (q (w 0x29b440885f509b2 0x224446b8b1b0b42 0x2acc1da8219042a 0x7cc278851309fa) (w 0x1faa1e3c3730176 0x2ea28ac2f10cee 0x145438841398272 0x4e455a8ba10b2a))) (q (q (w 0xdcc0af85130712 0x4e40f788548a2f 0x34845d089fb15c6 0x48428b88d70b42) (w 0x3a41b983c711ee 0x13f40af85130aee 0x16841048ace83df 0x23dc2f489fa878f)) (q (w 0x145e2dd85c50b86 0x83c1cb8c7107c5 0x145c6eb85a703e6 0xccc1e388d70712) (w 0x259c6ab82f7024e 0x3a417f897f03de 0x7c2788513007e 0x2ba01fc0af017e)))) (q (q (q (w 0x26ba057c03f0d92 0x5aa2f4c8b112aa 0x3bc46d46b78ece 0x1bb427884be8d7b) (w 0x3a418b83670662 0x197a1e9c12707a6 0x8042fa44bf8b6a 0x1b1e2b88a848cbf)) (q (w 0x248a3a3cb2d0a35 0x1a8c659475b8ae2 0x1e3e6fd8a088d47 0x4842e781f51451) (w 0xea42d347958dca 0x2d143e745cf8b9e 0x105c238479d8652 0x1f5e33b8a0a8f7f))) (q (q (w 0x14223f2cbdd0515 0x1d245368b530c06 0x49c50488091006 0x92a403c0e909e2) (w 0xf7c13b8de3070e 0x169c3a38397049a 0x7cc5b9483989e2 0xd6c1cb861307c2)) (q (w 0x110c1868df70642 0x49c17b83331b5a 0x1a2c358484581d2 0x173e09985ce90bf) (w 0x29bc10e85a111ad 0x173e17b85ce90c7 0x7c436c03f1261 0xd3403248978d92))))) (q (q (q (q (w 0x1c4c36488b71262 0x97c13e40658b86 0x259c49882f100fa 0x22dc44b862f00ca) (w 0x19636489b513ce 0x1aaa485c0bb12cd 0x32ec3448a610fae 0x1944fd862f0faf)) (q (w 0x19636489e7112e 0x56c47b81331215 0x170c4318931069a 0x1b2445b871309e2) (w 0x242c3eb89fa9217 0x279c44b862f00ca 0x2baa032caa10d92 0xcd42e7490b89b2))) (q (q (w 0x9bc19445cf8dc2 0x26463948064921f 0x22c44c887d71175 0x9a24f2c8970c5e) (w 0x28ee12f827d02ee 0x24d2524ca8704f9 0x20e2527c62f0fae 0x4cc2e2833505ee)) (q (w 0x28ec47d896b0da2 0xbc41f387d7069a 0x169a41cc3010dc2 0x28ee19a82f70266) (w 0x189a41cc62f1071 0x9f403e89b90d2e 0xde442a8a8716a2 0x18bc5278839070e)))) (q (q (q (w 0x17d44858bf28d2f 0x204408a8c0d1073 0x2c6c2e28a6d1206 0x7cc47980ef0b42) (w 0xb6c723834d11a6 0x264434b89eb1256 0x225c31784f113ca 0x293c495469780ca)) (q (w 0x1f5c36a89509207 0x1b544a3490b8c5e 0x225c34b89911216 0x1c4c3688b6a8d2f) (w 0x2646368896e9217 0x242c4f2c62f0fae 0x12a426684ee94a7 0xf9c35986ab0442))) (q (q (w 0x2764178866f152e 0x29c43178a531162 0x10da529c43d0c6e 0x19bc26488af1b1a) (w 0x1a3435886ab19fe 0xe1c5a882f110aa 0x2582533c51306f2 0xf942e78177064e)) (q (w 0xb2c16789eb1492 0x19bc47986ab0d22 0x251c178834d10aa 0xe0c53388b113b2) (w 0x18dc5388a5306f2 0x225c3178697087a 0x1ca44fa406580ca 0x7c31789e30fae)))))) (q (q (q (q (q (w 0x19603286c913da 0x36122e7c9ed10d9 0x20444b385f50a2a 0x2c6c0ad8a6d0266) (w 0xd3447b85c509e2 0x235c2d083e703e6 0xf520adc2f115ea 0x3bc0ad8ba1076e)) (q (w 0xf7c46b85a11542 0x23dc17885c515ea 0x18bc49888b7069a 0x1b2403286e90b9e) (w 0xf5636888ae82b7 0x3bc126823114bd 0x38644af8a4904fe 0x1b541db83b100fa))) (q (q (w 0x1b444f089ad11a2 0xbc457a83df072e 0x18bc1ea8a711216 0x56c00f8631003e) (w 0x1b242e7415b80ca 0x259c2d080ce87ab 0x1f447b8a4904ae 0xf543178931069a)) (q (w 0x22dc1bc80650dd2 0x235c0778855136a 0x56c1c1894d0712 0xb2c35543d58d92) (w 0x215433785cf9492 0x1f444688a8700fa 0xe241bc86ff1182 0x1f4639483d48d2f)))) (q (q (q (w 0x22bc42a8a871555 0x21b61bc889d1176 0x225e4948aab1269 0x1aac539866f12bd) (w 0x9fc16582570462 0x2145f4490b9492 0x22244d888eb037a 0x242c03c807d10f6)) (q (w 0x1d243bf8a171406 0x168458d87ff0fea 0x7c318862f09e2 0x225c1a682af01de) (w 0x7c318862f179a 0xe241bc835b10aa 0x8bc3e8886d0d2e 0x7c318862f02b6))) (q (q (w 0x173a34bc06507aa 0x28e403e8855150e 0x1a5c49f889f1232 0x56c1c183790dfe) (w 0xf5400f86310c5e 0x1714431415b80ca 0xf56278821711ee 0x56c1ea8a8f1261)) (q (w 0x173e55086c9116e 0xf944ee82cf15bd 0xfc543862f0c66 0x21544a683d51262) (w 0x1942e783790706 0x1b2445b89ed02b6 0xf5431a801e87ab 0x1f5a032c06502b6))))) (q (q (q (q (w 0x15c31d415b8c7e 0xccc2e188070f1e 0x27b401f80e9024e 0x7bc4b343d58dca) (w 0x19436483d50b9f 0x145c1e388d68c77 0x201c09383330a2f 0x4e44ee89671aae)) (q (w 0xfc31d89fb0da2 0x13c428980e91262 0x279c4f6806502be 0x170c6eb463b8d92) (w 0x18ec550469783e6 0xe1c50581868c77 0x243c4b3418790aa 0x27ec4988b5107aa))) (q (q (w 0xde41c1894d030e 0x279c032863b070e 0x201c22341878d92 0xfc2e786e90c77) (w 0x170c03286c913da 0x1b244988aa10fa3 0x21b619985ce90c7 0x13c407485170c75)) (q (w 0x145e09389ed007e 0x145a444c6d51299 0x4e44b388890666 0x144c498886313f6) (w 0x1ba4364806502be 0x1a5c4b34863830e 0x23dc51f83e503de 0x1945a083870f2a)))) (q (q (q (w 0xe0c4a6838911ae 0x7be1bc86c9150e 0x2b2c0f981151451 0x18ec4b386978176) (w 0x297231dc9ed007e 0x27ec505863b0a2e 0x2d0442a838703de 0xe0c4a680650712)) (q (w 0x1ba4498886d0d92 0xe0c4a68065030e 0xd620c3c6c910c6 0x2c3f741ef8b22) (w 0x24aa28bc00d000e 0x29c4527863b8c62 0x251c3eb89508f2b 0x25640ad896090c7))) (q (q (w 0x37b4616486d92d6 0x21b405d83df03e6 0x218c19f80e9100e 0x7c31786e10c62) (w 0x1b444f0489785e2 0x169c0f987c49217 0xce409382f71bae 0x1b4445a8945161e)) (q (w 0x144c44b890b0272 0x1b5417886e102be 0x284a3cac01f0f2a 0x1e5211ccb530472) (w 0x1f162e187958e52 0x24646fc86311089 0x24b448f89351206 0x1e542dd801f0dc2))))))))) (q (q (q (q (q (q (q (q (w 0x211603281870f8a 0x3a42f385ed159d 0x16ec27885c51a46 0x1f143ca81270672) (w 0x322a2f6c18700ca 0x21b45528139076a 0x57c28986310bda 0x61c3e28795003e)) (q (w 0x276a3cac84500ca 0x30146fb48978da2 0x22d409c890a921f 0x57c28987950bda) (w 0x211403281870f8a 0x95c3e345ed8daa 0x1a5a3e2c95f0f2b 0x18bc431469784de))) (q (q (w 0x2b4c03147c78c62 0x286c50b865d0eda 0xbdc50987a70f5e 0x21b4031c6e109e2) (w 0x2a1c3ca83670f8e 0x18bc2fd86311206 0xf1c46147c7803e 0xce4093836700c6)) (q (w 0xe245a084f1062e 0x270a422c35b0706 0x24d448d88638d22 0x2b2c08a83c690db) (w 0x254446d896b067e 0x19bc3558691059e 0x27d422143c79682 0x16ec62c8313120e)))) (q (q (q (w 0x7cc370833f0d2e 0x9bc56581150176 0x2a1c1e387c48887 0x21543e3884510da) (w 0xd6c00f862f09e2 0xe245a08379070e 0x61c2f687290706 0xf544f343c780ca)) (q (w 0x173c03286c90fa2 0x194364894d1262 0x11442248a5487ab 0x49c19c801f0f1e) (w 0x1146368898a8893 0xf5636a872907a9 0x27946d6890f13d5 0x11241b385bb112e))) (q (q (w 0xcfc3708317024e 0x18dc31a845101d2 0x10f41ea8187003e 0x27aa224c065078e) (w 0x11244f288b50272 0x18d4032815f0a26 0x10f41ea863714e2 0x4e60c3801f078e)) (q (w 0x3a418b836700c5 0x110c12b8e2480c7 0x21545438063116a 0x4e41ad838706f2) (w 0x18bc032845101d2 0x10f41ea863714e2 0x1b540c3801f078e 0x1b24394897e80c7))))) (q (q (q (q (w 0x18dc15d406580c6 0x61e3708a3a8273 0x23940c3899312a5 0x16ec6ec8397060e) (w 0x18bc62b868914c2 0x1f403289831272 0x4e44b8891d1146 0x18c364897f003e)) (q (w 0x61e19a8d988273 0x4e44bc86310b01 0x1b244bf801f0dfe 0x19dc311413980c6) (w 0x16ec40389531386 0x18c44bc8c570d12 0x260c48e89390dc2 0x1b244bf801f00ca))) (q (q (w 0x1bfc2c0813900c6 0x139c42f406380c6 0x18e36a806280cb 0x1ec209cc63f1369) (w 0x7240e681a3012e 0x69c2c940979952 0x69e16086aa8347 0x72658e838f10c5)) (q (w 0x1eea0d3c2cb034d 0x1b2449842bb977a 0xc1e5ad88308583 0xe421c7c6e91801) (w 0x19ec388439186a6 0x37d21e3cb1d0516 0x16440d943d585ee 0x35641a588f68887)))) (q (q (q (w 0xa461c434b963a 0x11462e985328893 0x1522c0c5631a21 0x158c07b40558ace) (w 0xfb61f68bda81ef 0x1732149c2931075 0x1ba458445cd89ee 0xfa61f484048b9f)) (q (w 0x2ee2202c53f1bb9 0x155448b437b86f6 0x188e29e8dd68bdb 0x30da33dc6e90d05) (w 0x1bb44be46838dda 0x154e2a98e2c8d2f 0xe52133c21704cd 0x191c37d43958a6e))) (q (q (w 0x3161f580c48df7 0x345a0fec11f03f9 0x14f451443eb8dd2 0x127618b849c8f1f) (w 0x382a1e0c5370781 0x1bb43a347c58a9e 0x169e37685a68e8f 0x173a0fbc1f7132d)) (q (w 0x1c4c24e45cf8c66 0xf0637683c0893b 0x14223e3c389193d 0x1a4c35847d187f6) (w 0x2ebc1ae469389ce 0x1cac4fd83c906e6 0x27b41e989670676 0xd76364853d00c6)))))) (q (q (q (q (q (w 0x2cac4fd899b15c5 0x259c1ae88f70362 0x18c19d89ed07a6 0xb0436488b70a7a) (w 0x27ea0d8c6c9129a 0x1b24031872b14d6 0x27ea1aec1b10282 0xbfc317872b0436)) (q (w 0x18c36489ed0582 0x27ec40e86628437 0xbdc10d89b50e56 0x259c56188d70662) (w 0x13c44a6806306ba 0x2d24391421b8d92 0x2baa1b9c68f0f86 0x193c38e8ca913ee))) (q (q (w 0x2c7455e85df06e6 0x26d439589fb19b6 0x18bc10d89e70c66 0x235c4f682c105fe) (w 0x18c1ae89671586 0x111c36484f1129a 0x1cac031421b8d92 0x32a21aec6c913f6)) (q (w 0x42657881090d1e 0x329414581ef099d 0x7245f6810913a2 0x454408883887a7) (w 0x168458d8ba114da 0x264c57183d311ae 0x2534278851300fa 0x17144f682ff0c5e)))) (q (q (q (w 0x86c47b80630406 0xb040d886c912ce 0x33d464641b186ba 0x279c134825f18ae) (w 0x18bc0d889b50c66 0xd744f6806305fe 0x6c616086c912ce 0xe7409983310b4d)) (q (w 0x6c422342ff85ee 0x86c47b85c505fe 0x1b543648063129a 0x86e3a587668363) (w 0x23020d8c5370361 0x231217fc89d01c6 0x3bc49f435d81de 0x1af44a844cf9196))) (q (q (w 0x198e07788d28b4f 0x1c8a3a5c0ef11a1 0x66634883cb0332 0x177c1b980970c9d) (w 0x25e0cc8b1d157a 0x1f40848e4107a5 0x23dc10980968213 0x259c19882f70782)) (q (w 0x18c06b85130212 0x27b4160803f0c5e 0x3a445b80ef11ae 0x18c22c86c90362) (w 0x1b54364894d136a 0x3a42b988b6812f 0x1b444ee863313ce 0xfc0d8806308b2))))) (q (q (q (q (w 0x1b2404b89ed0582 0xd2c1f788f68213 0x315c08489671ab2 0x1b444ee863313ce) (w 0x6c407788d708b2 0x27b4160803f00c6 0x1b2444480970d92 0x18ec494403f8a6e)) (q (w 0x14ec3988062812f 0x18c44f54063807e 0x1f4572410993c2 0x18dc31889ae8333) (w 0x26b431a89d88363 0x274419441b18362 0x24921a5c25f0583 0x28ac0b5437380c6))) (q (q (w 0x46c69e830e8783 0x46c1e042fb85f6 0x8d417c411b89f2 0x2ec21e0c7750626) (w 0xac28843cb843e 0x22408581cc87a7 0x378c152824a87df 0xb0c145445984ee)) (q (w 0xbc428a86b28587 0x14ee1f988608a2b 0x14ec1e2823d08fd 0xa2a0a8c1510296) (w 0x1d441e043c58546 0xd7c1b5879a8783 0xc4c11982f88ae7 0x18ee00c86088bbf)))) (q (q (q (w 0x2fea3a8c0fb133d 0xcec4bf48078a92 0x108428f481d867e 0x3241cc12500b6) (w 0x72455e483b834a 0xc8e0938322908b 0x217e24184870bc5 0x16c62d585b1001d)) (q (w 0x9a227bc4f70a35 0x133400548618276 0x3ac39f4863894e 0x2152436c57301ba) (w 0x22261f283e7058e 0x225e42a83db1a25 0x266245acdaf1245 0x132c35740eb81d6))) (q (q (w 0x5ac3d481869207 0x9c40564907866a 0xb44118872309ae 0xd6c42a830b0d22) (w 0x28c4126839707be 0x216c42887bd121a 0x884178813305ee 0x1f457940ad9c8e)) (q (w 0xc2e3d9816a85a3 0x49c199820901c2 0x28b418644d785ee 0x1da43b38abb142e) (w 0x37fc37c472382d6 0x1cac4bf47b3866a 0x1ca44c1490f93f6 0xf92487c90f0e62))))))) (q (q (q (q (q (q (w 0x138c4d749178442 0x2f6437c488f911e 0x377c379497d8266 0x224403089b49327) (w 0xa1414383ce932f 0xe1c5058488879f 0xa1414383cc8913 0x93408a8d809337)) (q (w 0x22ea4e8c3290656 0x1ada4f2c96b0666 0x2afc22d46b7921a 0x28a62b58a5693ef) (w 0x20a428c8bc516f9 0x359a515c41f142e 0x15144544a2d877a 0x48439145458a92))) (q (q (w 0x24241cb8c4a8a93 0x1a0e09388510d06 0x37da086c0d10219 0x323c0e546218c42) (w 0xdce36983728397 0x16ec1de897d11d9 0x173c33f871d0e3e 0x18c37c88511052)) (q (w 0x1c8e20f86370da6 0x1c8c4df86410fad 0x25042448c7312b6 0x27241b982f10daa) (w 0x1b4c398872912e6 0x26f454d853f00c6 0x1b4403186d31352 0x285c2dd85188e47)))) (q (q (q (w 0x1a0e09388510d06 0xd3447685c50159 0x37844ad86d51282 0x1d24369806306e6) (w 0x379c43440ad90b6 0x2ada1a6c35b0712 0x15c13c860d005e 0xd341f181f302de)) (q (w 0xc8420c8397049a 0x15dc09386831bee 0x1ef43b780ad1156 0xbdc31886f910b6) (w 0x25044ad89bf066a 0x378432a82f102b6 0x150439489c90daa 0x1c8c28989c50dc2))) (q (q (w 0x18c36989bd06e6 0x2712056c6d10d92 0x2b44b987310d92 0x2152056c0630da6) (w 0x824458415b85c2 0x18fc032434d91a6 0xf94166885480cb 0x1e411080c707ce)) (q (w 0x338c1e0437385de 0x4b471c43c18e7e 0x196c2e789e2825b 0x1e4c15c883c8cb7) (w 0x173e32d85cf16fa 0x350a32dc41f0d05 0x3643a04723824e 0x8d431d479381ca))))) (q (q (q (q (w 0x184c28c463b9702 0x25da309ca17121a 0x26e241ec9790c62 0xca2434c9eb0c6a) (w 0x35e2484ca49075a 0x1a51cc33f01c2 0x120251dc4e709d2 0x109c28c4a4f892e)) (q (w 0x13e45e14125824a 0x13e629f89b4884f 0x278c4fa8a6312c5 0x2eac1ef489b9136) (w 0x278c45389f494a7 0x24b244dc89b13da 0x1cb44bd89f11bc2 0x278e4fa89630e62))) (q (q (w 0x1bdc0f486530f9d 0x1cbc4bd83b716f2 0x31ba0f4c6c913e2 0x276c1fd8d35158e) (w 0x3a432c859f0d96 0x295436489f094ab 0x27040f485651362 0x18444fa89630d9a)) (q (w 0x18cc36589da94ab 0x18440f485651362 0x7a64b189f514aa 0x27b40f486cf1291) (w 0x22cc44d89cf13c6 0x27d45fc897a83d3 0x27b44b181490e62 0x1cbc4bd489b8d92)))) (q (q (q (w 0x226c4f8814917f2 0x273c4b189f503d2 0x226e39489ec83d3 0x258e364872713e1) (w 0x226a4edcc630de5 0x75c0b5489b92c6 0x226c0f441d183a2 0x7a6581850683af)) (q (w 0x226e2a780e902d5 0xcac4b1c3b7166d 0x95c1788a5293c7 0xf7c1ac8bcc94a7) (w 0x88c20b888294ab 0x30240f18b9d10be 0x13c21d87cf14a6 0x1c7c5ef868f0d22))) (q (q (w 0x272445383b718b2 0x15c436589e30e4e 0x1b2437b89c70aca 0x21a441c65112e6) (w 0x2eb421b49e3894a 0x18ac196868b0a4a 0x2ce438645258c4e 0x3bc6a58bfe8d17)) (q (w 0x299e1638bca94bb 0x2282537c11f1af1 0x24da538c33f066a 0x2a26538889f0672) (w 0x254a547cd7d0871 0x1f5254bc3410672 0xfc54d4aa1870e 0x2b4493403f93a6)))))) (q (q (q (q (q (w 0x222c03089a89547 0x2aae07085489553 0x2abe1ed8acb10a9 0x276a559c3fb18dd) (w 0x18c4934ab580c2 0x14243328b1e957f 0x2b0e5368a0d0e22 0x2c4255fcabf1249)) (q (w 0x2c62563cc9d00c6 0x15546bc4ac99a72 0x2b7639389f89597 0x642864adf815a) (w 0x20643b780e702e2 0xe2a572c81114da 0x10cc312438b8b5a 0x540b544338d2a))) (q (q (w 0x156c5d4462582de 0x5c401a82b295d7 0x28fa57cccf102d6 0x14c5344b07870e) (w 0x641f64a698f82 0x5c42868507006a 0xe430c4b0982d6 0xde381816f006e)) (q (w 0x256a30cc14f01a9 0x271a381c95d00c6 0x19144924b0f8e5e 0x1aee35d8d029623) (w 0x1d4a588cb110ded 0x15c42b487538d9e 0x2eac4664b119622 0x2c465888924963f)))) (q (q (q (w 0x271a590cdaf1249 0x2cb63978b2b8d92 0x274259bc21d1765 0xedc4de85c50a7e) (w 0x26fc39389c90d96 0x23b40a489bb1622 0x25cc44189a90282 0x5061958b2b165a)) (q (w 0x504596896312e5 0x1c9c4e341419656 0x220e33d880e8a7f 0x144c21e85751641) (w 0x191423f41418282 0x188617b862088ff 0x9ec5fa80730a75 0x2b3a29dc86104be))) (q (q (w 0x14dc2d4896389e2 0x2c463298ad693a3 0x3a590c2f104e9 0x250a596c5d90ba6) (w 0x33dc2974b39815a 0x2d262b181490b02 0x13045a6c41d08a9 0x2d6e2a68b7096a3)) (q (w 0x186a330c0df0cc1 0x186e37582510846 0x10e25b7c4f50a0d 0xcd45174b718992) (w 0x2dce0ac8532945f 0x2aec5068b2f1331 0x17742994b2f846a 0x36c073873e96eb))))) (q (q (q (q (w 0x39e17b8d6c81b7 0x2de61f08ab907cd 0x5625bec1ff1135 0x14725c1c9a318b2) (w 0x27e228ec6b50d7e 0xeec1c946b5815a 0x2f7a1c9c353050a 0x21025d4cbf9009e)) (q (w 0x1cda0a2c13b028a 0x20b415f484181b2 0x3a42a442bf8c2e 0xdbc52e45498a7a) (w 0x29762cf89fc905b 0x123c2814bad80c6 0x182a247ca6d141a 0x182e142829d054a))) (q (q (w 0x2eaa017c02f07a5 0x1cbc4fe43d385be 0x182c1254baf815a 0x94410d816e9773) (w 0xa8c51f421b80b6 0x8645c782ef07ca 0x1e461d28790971f 0x2ef64e486cd13f5)) (q (w 0x2f0e39686d313f9 0x1a5e2c14f188d 0x337a5e5c5b30b5a 0x2f0c5de4bd98aba) (w 0x2f0c4e44bbd9392 0x34406981c49787 0x34e2c781b281a3 0x27ea0d9c2f104ed)))) (q (q (q (w 0x152c2a689b90d8e 0x163e5de854f1176 0x23ea5edc0f301a9 0x1b242234bdd8baa) (w 0x2fa66d7893297c3 0x290a5f6c6791ac1 0x4f42974bfb9932 0x326c21580069803)) (q (w 0x132c254800e981b 0xb3c145458d8b1a 0x30ae2558b2c859f 0xcbe30b824d065d) (w 0xb3a61bc21f1999 0xd4c35986b10552 0x2c561778b14859f 0x30e64a687271521))) (q (q (w 0x2b4c30b86b9167d 0x1d1412688251056 0x19fc33284591566 0x17dc31986b10d66) (w 0x11740b285f48c2f 0x11720b2c7db1022 0x34d40b18161160a 0x185c26c816514da)) (q (w 0x2d3c4a18569113e 0x2504319859f017e 0x229c29a86cd128e 0x252432982f11b5e) (w 0x2a443658945087a 0x114639826a82c3 0x2c4413b87c71822 0x8c4461865305e2)))))))) (q (q (q (q (q (q (w 0x1844536848f15fe 0x2a442cf89450c66 0x10f43658b4f0a96 0x185e1188d8e82cb) (w 0x1fec582cb111046 0x117402b81631a6a 0x5842dd81650fb6 0x167c4a285f70c66)) (q (w 0x1b2c5a7854b1522 0x35f430e4163887a 0x15a437b85290e3a 0x2fc4a18163113e) (w 0x5842dd843d1292 0x2b3436589450c66 0x5842f586cd1282 0x5864a68c3912a2))) (q (q (w 0xf2c1ef82890f9d 0x58e1db88a705ea 0x34820b0c1611231 0x178a0b2c5c30a6e) (w 0x1a3c10a8bcd03de 0x1c7c39083e107be 0x28c1ff8dd283df 0x77c28185f50986)) (q (w 0x285c3c38a6d101e 0x35ac2be88091006 0xc8c3e1800f1742 0xedc5e688e117da) (w 0xe5c1d883bd1416 0x30dc440820f03de 0x250c27889491276 0x49c24e893683df)))) (q (q (q (w 0x2eac17087c68797 0x1ba41e583d903de 0x15942cf89431a4a 0x25044a289470a6a) (w 0x1b2c4538a85113e 0x25443638cf90ca2 0xf440b0893f1872 0x7ba0b0c94d1522)) (q (w 0x167c2818b4f0ca2 0x13c436589451522 0x29b41cf8d3f1756 0x1b344a08d6b1006) (w 0x250c1e8889f0796 0x35a448c41ef929a 0x1ba43768947126e 0xe7c69281ee873f))) (q (q (w 0xec45e641ef9286 0x7bc10e8be307c2 0xf8a0f7cd3f1756 0x18f4615439f9756) (w 0xf2e3448c571976 0xf662a786cd1281 0x24dc03084e31959 0x30dc63986331102)) (q (w 0x25144a0893f169e 0x194c36685650f8e 0x24646d782f10d96 0x23840b081ff07b2) (w 0x7bc1e589471346 0x269c5f143d9929a 0x87437b86a30987 0x25341ec889f0ad2))))) (q (q (q (q (w 0x87426141ef83de 0x130e2b28a5687b3 0x22fc3fd80571609 0x17dc319889f15fe) (w 0xf2c6d789470ad2 0x130c4a2893f169e 0x230c2d281610d96 0x2a44366894103de)) (q (w 0x2b321e5c919129a 0x1b2c05f89450c66 0x253449f89191292 0x2fe1e589431282) (w 0x49c090857f126d 0x2c3410489d1022a 0x250405f8571113e 0x253438981611522))) (q (q (w 0xf2c4a181ef1186 0x246205fc94d0d9a 0x2fe4a680bf1b5e 0x8545db82e11755) (w 0x30e44a841619676 0xf4c56d40bf817e 0x106422841ef9762 0xf4e26085f48797)) (q (w 0x25422bfc4e91a01 0x2a3c67645e38e52 0x17c02d873a8bd7 0x11a436b84129277) (w 0x2542209c511094e 0x14a2234c7290e3a 0x133423444a78ac6 0x9ac16844cd8b1a)))) (q (q (q (w 0x88427780b100aa 0x31644d1891907ce 0x1a9434886890912 0x1cc423489511272) (w 0x12a459c858d0e52 0x30d44704055899a 0x1c844d18339072e 0x1cc44a88b251272)) (q (w 0x8242a68b390e52 0x15444f80b1961a 0x16c42d789411186 0x16342ca84cd001e) (w 0x159c68840558952 0x1f04534843688d3 0x15602a88fc886f 0x24e2266c4c91429))) (q (q (w 0x163605f8a910e5e 0x253201ec03d19c9 0x1bfc54889498e62 0x14ae606852a934f) (w 0x21424e8cc8308e5 0x1cc449c4a159c46 0x2b6e394894c959b 0x2b32582c6ff1522)) (q (w 0x2a444a686551b3a 0x246433a84e90dfe 0x2ce45828951165a 0x246432a8d9c964b) (w 0x122433b871100aa 0x24e43948951195e 0x2a444a68b25134e 0x68c0cd49a78dfe)))))) (q (q (q (q (w 0x2af400785af0e22 0xbd4435419b963a 0x19dc51f87e490d7 0x1c723f2cb1d1ab6) (w 0x2ec63478b258bb2 0x363c55983dd1a11 0x122456643dd941a 0x304633a8c0d8e22)) (q (w 0x35d414586771819 0x253438e86910b26 0x3a606c6ff1522 0x2a444a68c0d1822) (w 0x3044596400f8dfe 0x2c144a88b39001e 0x303637f8a91129a 0x2a94178871b0d5d))) (q (q (w 0x1cc449c84891232 0x254459c8b2d0cea 0x1bfc548894d00aa 0x14cc0bc85289823) (w 0x10641838a429857 0x38fc44084e31856 0x24e4244891906e6 0x269c49f85570c6e)) (q (w 0x1b7c59c871d0cfe 0x25344a88c57128e 0x304439886ff1522 0x1542d88941169e) (w 0x25144d38b05181a 0x15637f8a91129a 0x1a440cd80b11185 0x2a444a6889f0e3a)))) (q (q (q (w 0x16c44a085e30dfe 0x2a444a680550b2a 0x3c2f140b18dfe 0x2c437f8a91129a) (w 0x144c59c88fc801f 0x66e5d889508163 0xcb202ac72900aa 0x1ca40cd4307829e)) (q (w 0x88417a80c88337 0xdce1078d888193 0x2c6a2d8c2cd0165 0x1d2407785e39606) (w 0x22064088a6d1032 0x373a461c55b1841 0x12cc20848fd842e 0x39442040298052))) (q (w 0xcf421689d08823 0x50c520433d8ace 0xd4c14f82c28967 0x173e30885ce8587) (w 0x2192420c0791ae1 0x1b3c268800300d6 0x134632285710ad2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,9335079444071690174516),(15,66527433515093),(18,8560262142083443769477),(20,116561655931021),(23,990910679572848773),(27,32704221404323020894344951914843060369060045987847),(30,59489240650537402473407177567846678535),(31,139104865665144),(32,130868802688602808906743815),(37,113260906135695),(42,76472970774295793055506484),(49,16979255381),(50,127007486189744),(51,7969714099905612619911),(75,1035953269896061033),(84,869295344739131545),(85,1376313),(86,2072663),(87,6235476935654840655957),(88,98964167385140),(93,1139516820879122592),(95,106114952658996),(98,262474421489161483201370275844),(100,7674714813513627435144),(103,292181657812219698220609298452),(104,6936696433976968110220),(105,995397782834733202),(109,14942245541958624911366),(115,93696104730988573517619222),(117,93091014604860055328366597),(123,968391028141875336),(132,9371981942711529709673),(134,6641530511650326749316),(135,954862087519273109),(137,1148544912331448513),(141,2393557092557860778727296989298707),(146,103366958029716727928135687),(149,9150409306713055330424),(150,14647106643980540108804),(152,17614360195764928077432756408097587204),(155,212945636025492529259076435972),(156,1117020816195649608),(159,9297875169613139968124),(160,9187433412439512350793),(162,7896030706402270937174),(168,574474000741979680196294533256),(169,9408812373322373521543),(173,139101174472881),(176,12953313437),(177,631425591549527505889393967249),(178,4685887373722404438036),(195,11363739317949035880468),(204,8560194568845431963801),(205,968387731418718260),(208,99139628415845147576139784),(209,999920078253678749),(210,999920078253432979),(211,129757942767783),(216,1035953272043544681),(217,1044941227764793508),(228,1148557005885464733),(229,36558191927280464109599749622318907532),(232,693275137234939515924220420116),(235,7181353014),(240,76167972019532010070442038),(243,122607224676495),(244,6896781864114308599323804630949908),(245,1324114369768120326),(247,869295344135151761),(248,136904701575337),(251,389300641935232441916208542080267184160785),(254,292180448775620523464566497305),(269,160630392782161486840649955701680819585031),(276,15089819494550180372486),(277,84630747841657307924733972),(278,139101979811997),(279,548888),(283,881501563393400308432514744324),(284,762659319474357768217977626628),(297,1139516821348941998),(298,127006345191593),(307,869298093518217369),(308,127005875314838),(311,106115691372716),(312,6494042136800291659911),(321,1806001728584532012),(324,1135011022027219100),(325,12483674284),(329,4575283464424686755886),(330,307041168638452088749129244700),(344,108203214755541699464142895),(345,56494340006368608151984496294695583748),(347,93696104703966975552249871),(349,93997782927703351824654358),(351,19608344260406572436133050232445648910),(352,140200014872742),(353,12819341489),(354,1121523314231066696),(359,1044949475578585264),(360,905329639316308121),(365,1148524019194241177),(369,7674633752569565028492),(370,54408155911284314405404804),(372,869298094659051665),(374,1139538263033618577),(380,419245489656327940694835022079388746301444),(381,1785067463615099645098992668409875),(383,756690509506453525),(385,693273021061321325871452291079),(387,118209782268051),(389,1785000614852978297614542898905108),(397,1785005566613209172068741805162504),(401,819741999438700567),(407,7261573110636117258354211385303138),(414,574474001627504458328219648134),(417,14905446628856175190060),(421,1148544910854815913),(422,1035913686403563553),(430,6715317451105015078933),(433,115602621385702134294033500567482758856907731081969950361844367380),(435,1491011),(440,38365811920806453636391324482660539411576364630033),(441,84628054328774575912042513),(445,9408654724793481027741),(453,1148538315798208669),(455,103366958029716727928602697),(456,7084410015749225414812),(457,9408974489714014150812),(458,31133566520768538924982345),(463,7121298993149788815517),(469,311992928795602618697247981598),(479,869298643274031261),(480,1900524953319499691610939207660619462489658291267838197764),(481,77077212197062438848536726),(482,103916332499109),(483,9335043405927480148125),(485,1148538315932352583),(487,1144019320927789214),(489,487342837856180271870484514779995818287136),(490,93090424349583742872231965),(492,1148524019664003225),(494,38091769210713546702640476180425102095448256618562),(500,30225949719762040749342724),(501,2231322579063310946033274303594518),(502,32039670540121858879045636),(503,66498779238544706290983045),(504,108311694327940),(505,109411205955716),(508,107599010100150317097787465),(513,25390246441303524251942918),(514,12101532534548770398276),(520,14499438108649850052614),(521,66498890031626076663390340),(522,1026937276696404100),(523,1026937276964839556),(531,103367511432038939214684179),(532,1135026966690889852),(537,1148545463832207567),(539,9408879935014238273736),(540,1035941177416278150),(541,1035945575865442438),(545,1004404982089474194),(547,139104864895076),(548,108313439338637),(552,1148538315932745878),(556,71637415128336662732808358),(564,999917328266616985),(575,9187518980837935972488),(576,15053020595190753755202),(578,112709740839044),(580,140204712665277),(581,113809252466820),(583,8458022326779689468425633375223844),(584,120406322233476),(585,7969952812676565639318),(586,13208413748962578186278),(590,9408663684156731105303),(595,999917329072046233),(597,130857454641328),(601,7969961819875954598024),(607,9335047910077265846336),(608,108203214755541699263078479),(609,136903627710633),(610,9298203973620308770991),(614,1148536666665394383),(615,7379508363184359145493),(616,75264155693712743333150873),(619,26599578035236885074518041),(626,869291495843684413),(635,103367511432040588549742614),(636,1117002666804453463),(637,15052948535398095282194),(642,232760535889618946930870845460),(645,63140865368410444705342629295335899156),(650,76473118316730334515224745),(651,981897982156275784),(652,12617996333166656798742),(654,12618126937555850543126),(655,1906764406486890619787100750528520),(658,8560329701025589420198),(661,67103426741923787264565398),(664,1540300897388240966),(669,8560329682331811217561),(671,138552693219412),(674,900803496478711895),(676,1906761930001980204349307515822105),(681,1032472521277227706945060118553),(688,977398225181523992),(697,14905446626656480772125),(703,1044961021390299312),(704,999917329071923353),(705,12986917703841495646235),(706,13208413752811003355174),(709,1270082716897075218),(710,136901278236724),(711,17046683737),(717,102763306808175503287689289),(723,9371756723147742289941),(728,927846537203146886),(732,1135029716476592284),(735,14610393321811133169730),(742,103367511418528140332621849),(743,59485508650031222213458178638443257922),(749,7969961827575153287318),(751,419245490366227133312151443086209666039812),(752,103366958029716727928627222),(753,6896781862905271986652543289892884),(754,1144036915731349662),(756,9187514469537230159896),(757,631418941461512557183219908808),(758,299617156656046268773577433113),(764,9408974490809163046999),(766,1121506266767474760),(767,841829755743855546414513037332),(773,1144041864137384101),(774,7969898772232433639560),(777,8376895164849698054275101964558358),(779,107600485839676213861982281),(780,968374535534575763),(781,108202919607636518232317959),(782,1076488417469587590),(783,631424683637677689901174554777),(784,215420307399721715249061240852),(785,232759024658426834214059188244),(786,84628054252200188107210757),(790,8781695141207319584934),(797,484608615584889536317035904882097501970437),(801,136904701575369),(807,140202632118431),(813,62645041573335752944782998421450973209),(814,1860051524471373874),(815,106388940528352774368518161),(816,14647097636781151133702),(817,8486204891529061244949),(821,269902968788186869195566759980),(822,1639378441399271468),(829,124825428261900238379884582),(830,1135037413527748780),(832,314470321470415540720478142508),(833,62645041573335752944782996772183531545),(835,1648386740299874350),(837,940906369503238031822543355964),(841,1044948926493753519),(843,886468435123296014099766763527),(844,1144045712428351662),(847,119860593524904),(849,140203370487985),(851,7969961814377993674887),(854,9408902454662783434928),(858,136347764326487),(859,15620214017936376680060815445055422484),(861,15975416329177034686484),(862,9371648620261259255829),(867,16711753881),(878,139653412757623),(892,13872496536165005320245),(893,8523373153686153199785),(894,262471398990104467995925585926),(897,1139528367697477686),(898,126456051982423),(913,5679292592765584805315171336822809),(921,1751936540138848260),(922,62870636653085369849487502),(923,1769950938648330244),(924,136904768675993),(925,1787965337157812228),(926,128450951049373550557331463),(927,1823994134176776196),(928,1842008532686258180),(929,9924825742699498405954),(930,1032474637598514425730978979908),(931,1906764406487333341657515841339414),(932,3547445),(933,8412417914134711410709),(934,1148524020469522592),(935,1751958533056086060),(936,74961259836229473207877752),(937,9187518997882446733481),(940,1603340298196131908),(941,1121515615502409800),(942,3481873),(943,13134550211474074664996),(944,1769972931565568044),(945,37480722203628425615786028),(946,93696104730989123407650835),(950,3514649),(951,3547417),(954,93091014645394101443600404),(956,3416349),(958,3514653),(959,3547421),(960,3383583),(961,140200686051496),(962,19608019637851744244579809760379093014),(963,3547423),(967,2393557092255555536847344857432084),(968,2068969206700267029874852973559812),(969,15089733919008555704326),(970,574473093752453557095543177385),(971,1783483730447679532),(972,14942340130748496445506),(973,1819512527466643500),(974,8486371573100698853544),(975,15385134061506068627506),(980,2531609),(981,3449141),(984,1117012568181407864),(985,299612924825390811113144623135),(987,3449143),(990,3547447),(991,4706083592785844875715963922743428),(992,140203236565190),(993,1148545462221480112),(994,309510702520530126856106721300),(995,77077581316609641717039261),(997,3547457),(998,118209782268057),(999,1035932380182200488),(1000,102762421305909871135760404),(1001,999917329072070806),(1002,139102986404013),(1003,1148557008771539137),(1006,3449161),(1007,3481929),(1008,2941257),(1010,9335043399329604952221),(1011,9371815253445391384600),(1012,37056632180424777868648959363538632844),(1013,869298094457880748),(1014,1026900988382969956),(1015,900800198816596040),(1016,767558489734897463723427094553),(1017,954843394345042004),(1019,2941269),(1020,3449173),(1022,12544348968460267200532),(1024,574473699433001609407595872390),(1027,1117002664724062233),(1030,864771401797632064),(1034,3514721),(1035,1134987379439861884),(1037,1143994578694602878),(1038,1116998264529788953),(1039,3514711),(1040,3121509),(1041,3481957),(1044,3383655),(1046,309511609325692409056575504413),(1047,3481959),(1052,232759326963745275909612183559),(1053,8191345273908451582099),(1054,8486529200182671515712),(1056,1044928033423827089),(1058,1148557006959206557),(1059,819735405523927094),(1060,15237560108916392214578),(1061,1035908187637710950),(1062,684627416702812184),(1063,9372022476213258363054),(1066,139101174472878),(1067,3088743),(1070,9150409303414520447096),(1071,122609909473438),(1072,1040432130579177619),(1073,1076480171736342663),(1075,3416445),(1076,9371981927318366920809),(1077,869299194304897169),(1078,262463237855265752723526688774),(1080,3383679),(1081,1148524020133838998),(1085,86871888756769),(1086,901327947572963502295234478148),(1087,4219177001118470015299023543566472),(1088,106690950590786954982760477),(1089,106691540967680800759291942),(1091,1044931881915940903),(1092,1139516820409344160),(1095,1035937875122503761),(1099,76471679385118692879810695),(1101,84627943571747291191779350),(1106,9150287705672744869909),(1107,17114800359),(1114,136903694811208),(1119,3136252768093556908040),(1121,2454463747325482429519811183894553),(1124,12818784323),(1130,7121258459652959666300),(1134,12101532526851450413073),(1139,9187383865151929393302),(1140,711649014467035166),(1146,7121267463548511133719),(1150,5030567484122618051880131759358100),(1151,84628017489329076144701465),(1152,77078171553884201188122744),(1153,1071986468653228208),(1154,1148547662922703024),(1155,2454389457624683023001919437324308),(1156,8560158545545971155080),(1157,139654956302436),(1158,1022566885453503851782761398294),(1159,17047683264),(1160,574473094970082794893888102536),(1161,15053020596840490975298),(1162,139654889177153),(1163,869299193499558033),(1168,1148547662855143593),(1175,83571205636120),(1181,14647043593583743614985),(1182,9408839382274747580574),(1188,136351521972276),(1189,9298028290349525336118),(1194,136902687924377),(1195,9371972920119111884869),(1201,1866199587280140681261417534504980),(1202,106115154411670),(1207,9371972920119112179817),(1214,2454429081983027260147209089753119),(1219,12618117933655130808342),(1220,118210252169369),(1221,8412616116501197168692),(1223,9298185943824139755625),(1224,9372085510109796442217),(1225,20106967032958327989299375140134764566),(1226,586853704731496090487578239174),(1227,9150485859658302169097),(1228,93091014604860055328292869),(1229,864796144030818462),(1231,1116972980930379896),(1233,140202162528415),(1235,139101711269940),(1241,9334903781686459678748),(1249,140203705950380),(1261,2454463747326441660198998019047432),(1265,9887945740058032709636),(1266,9371765728147973546037),(1271,9408866420359413891126),(1273,9408839382274545287198),(1275,17281748995341499459411999600389832712),(1279,116561655308377),(1280,12618036868861838114889),(1281,12618036865563303231567),(1282,117661972242521),(1283,9187383865151929393300),(1284,103367511432038939215175702),(1285,140200686117036),(1286,3416421),(1287,3210048751587784073224),(1288,1540278906014392345),(1289,11363577188362450542617),(1290,113945612425733335698677830),(1291,3383639),(1292,138555176222820),(1293,3383607),(1294,1531273906991308868),(1295,19607897943394122334570776875350802452),(1296,2393542236369772647757286555721750),(1297,77078356115904377541337238),(1298,30225580658762184805892100),(1299,693272719272588296476533399572),(1300,136903493492905),(1301,1022593784606455670780904267849),(1302,140201625657503),(1303,93696215663658443332821014),(1304,93694961032856553415680031),(1305,31133234447846165530722324),(1306,1148536116774953113),(1307,93089501971846011145134105),(1308,2454463747326441646688199405412374),(1309,119860794826885),(1310,12147720312),(1311,106115691282591),(1313,108203214782563847118823494),(1314,1121515614495211592),(1315,977347095474798616),(1316,8560158547195238596744),(1317,2531613),(1318,93391917921215851992055840),(1319,15053466460350761779266),(1320,12654889823513166348320),(1321,7121298996997744025757),(1322,106115624304794),(1323,136903694819497),(1324,140202632290463),(1325,1121513966302068809),(1326,1144052852273684565),(1327,36572293687334791633207316),(1328,17114652862),(1329,140203236270263),(1330,9371648634557662142485),(1331,106114617499808),(1332,140203236565127),(1333,140200014766230),(1334,3416405),(1335,20106967018098210080453778412495118356),(1336,819738703185780789),(1337,11363739315200122454036),(1338,1866130252360779871084523250941964),(1339,7084117225690567483415),(1340,15384836788193312669716),(1341,2109620692288900960889202582781972),(1342,2793757),(1343,1866192158128120523177374324523020),(1344,299609902658406729827106422804),(1345,869283249036443676),(1346,16711876809),(1347,106115355779241),(1348,819754098429468729),(1349,7822288786995836600404),(1350,7969952819276588228756),(1351,69521425955105635424600263),(1353,16711122996),(1354,9150274193224595308596),(1355,864791192133902361),(1356,139104864895060),(1357,16979525716),(1358,16979230772),(1359,262470492037476332793191841836),(1360,139102986444973),(1361,16980295848),(1362,106115624304809),(1363,968384434159108228),(1364,7822320286348798533641),(1365,15620214017937585642841472216462499865),(1366,1148524019664019609),(1367,76471679385118693416771734),(1368,3088693),(1369,107598382910852910686052425),(1370,20106967018098210707647580517844549649),(1371,574473094970082794893887996036),(1372,105015844151461),(1373,3416373),(1374,139101979771037),(1375,139102583947432),(1376,2793781),(1377,69291141274668904384195089476681760788),(1378,977365239832690760),(1379,9335034403677772824780),(1380,113945612209534162084208678),(1381,2454463747326330979734555761754132),(1382,105565196853300),(1383,1866199586675567090989660689842196),(1384,128150748948012475185659933),(1385,3514709),(1386,1134990675222896664),(1387,1044941227764777096),(1388,869298644213735593),(1389,136351522480180),(1390,138555109138552),(1391,136347965653079),(1392,12544182333623511703572),(1393,136354877857879),(1394,874013476276339404279480786949),(1395,77077581158982554710515848),(1396,106115624149152),(1397,136353669652505),(1398,85838345148890670566637580),(1399,1071984266475577509),(1400,1071967223843987592),(1401,905329639316308104),(1402,1139516820409262233),(1403,7221379649562506678158902086107156),(1404,3791507817615477080467821953438103770822287380),(1405,1135023667752697945),(1406,954873082366599192),(1407,102762421323924269040902169),(1408,7969714102104837128325),(1411,1139516821416157343),(1412,3791507817615294528876961821493110843298226196),(1413,11363464596172743024676),(1414,810733705034899477),(1415,138552692867137),(1416,1121502421430075528),(1417,103064763441275221303656456),(1418,8560158537849054044293),(1419,1139531116677685405),(1420,93696104730989123407880230),(1421,12544182333624451244061),(1422,139100905914525),(1423,7822288785896458846236),(1424,869287647956467848),(1425,139652339048534),(1426,140203706212559),(1427,232759326963731764562383650841),(1428,8412616123095850721344),(1429,136903425753172),(1430,9408843898519966613556),(1431,1032474637598514405937420337157),(1432,3514697),(1433,17047027837),(1434,8117414155484147056661),(1435,106115154288793),(1437,106114684543133),(1438,124523196739434889154707524),(1439,102762421323925919114084425),(1440,810733700538114069),(1441,139650862661757),(1442,106115489980583),(1443,933434598162037657476048125972),(1444,69521167687169556727668870),(1445,9298230997419579277484),(1446,812120101642945080629511397444),(1448,59489605733910268203474826212166672452),(1449,11363577185613537116185),(1450,14610298737421724516418),(1451,106115557138606),(1452,2190757759251544668352068463411268),(1453,12544330952412154273812),(1454,138551351042172),(1455,93090424309049696622772249),(1456,314463369482712331315556114457),(1457,17281748995341499459303909360840900616),(1458,756683907134595081),(1459,105563585519641),(1460,1121496371229933622),(1461,139653278539876),(1462,309520676601407950744499437588),(1463,12544200349672429223955),(1464,1035942826683719814),(1465,549710364511243523566135820422),(1466,1148536115768320150),(1467,869299194304913553),(1468,869298094659117216),(1469,1040437078246555702),(1470,84627943571747291124670486),(1471,103367511405016790554009622),(1472,693273020434118520414937350149),(1473,631416523351501782113957593222),(1474,959367336615452819),(1475,16711483516),(1476,7822131103828367826967),(1477,7674606730971398152334),(1478,139650862653504),(1479,869287647889318033),(1480,1010191111469124477347149619227),(1481,106115020087441),(1482,102763306745121808962527252),(1483,1148524020469334161),(1484,102763306749625409193877524),(1485,2150128559605231334346751075393563),(1486,963857191877664901),(1487,9150553435095270719608),(1488,292182262422707962826025254932),(1489,869298644079460476),(1490,9297870650066298150935),(1491,16644374653),(1492,140200686051463),(1493,106115557081245),(1494,1143983580826493013),(1495,139646433157185),(1496,17114521807),(1497,106115154313373),(1498,1004424227167240348),(1499,106115489857695),(1500,76775349870732424527519876),(1501,7969898751339095335045),(1502,17046683732),(1503,389300641935207681905832873525591345864708),(1504,5111702061300211775084397369278588),(1505,139646433435732),(1506,9371914363979785339006),(1507,972894623742074901),(1508,16711999704),(1509,995412629462950021),(1510,12953534641),(1511,7047444454062500708488),(1512,12752183319),(1513,139101174423712),(1514,108203214755541699262930991),(1515,292182262275129505533451747348),(1516,113643491687322915667615769),(1517,707149814161391763),(1518,9371950412572308520990),(1519,140200686051494),(1520,16979525732),(1521,869291496783978649),(1522,140200484675759),(1523,140200686035104),(1524,138555176976508),(1525,103366958029716727928528918),(1526,1044947826982125741),(1527,108203214782563847118823462),(1528,110512261349521),(1529,140200014872726),(1530,8560113501852780404871),(1531,1148537216421077175),(1532,140200686051478),(1533,2454463749140420897138420352598072),(1534,127555160875089),(1535,102763306749625409194074141),(1536,972895730300821651),(1537,127558852403366),(1538,17114579007),(1539,9297978755151536250903),(1540,1148524020133863584),(1541,1148539962448511135),(1543,9298185943824139460677),(1545,1866199586675050582155596822396948),(1546,1866199586675050582155596822380552),(1547,139654889193593),(1548,8458230324885248585012813404741700),(1549,118210788769887),(1550,1032468592268291441402105470996),(1551,14647012062339038109700),(1553,9150454357554480742416),(1554,106115154305174),(1555,1144034165945630846),(1556,140202162503839),(1557,999917328065110169),(1558,869299739899117598),(1559,693273021504043187489376247827),(1560,77078171589914098054824056),(1561,9408956488510650957944),(1562,15287907014040200980392813865637978132),(1563,106115489833105),(1565,1148536666665377993),(1566,9150589481488032718968),(1567,981897982156210240),(1568,2576128490155799620174094440783916),(1570,53199119357155448965939336),(1572,767558489956262898957153460249),(1574,9408708775685859303581),(1575,7121289985950399848601),(1576,1040453574143418569),(1577,107598235323386772811522116),(1578,140202632208543),(1579,17114652894),(1580,140202632290487),(1581,9298127387684947132540),(1582,954862087519248519),(1584,869298644079050780),(1586,2454463747326441660198998019063816),(1587,140202162446495),(1588,7932964712097090289694),(1589,9298163434072474353694),(1590,1148545463832150192),(1591,13134568226422474448964),(1593,1148524020469522608),(1594,76473118285205137123434641),(1595,12147720276),(1596,1071984270166909129),(1597,140203236450505),(1598,139651399524424),(1599,9408974489713611079710),(1600,8560194582591139094664),(1601,108312969494662),(1602,139653412790374),(1603,103367511405016791560675359),(1604,1040449725718405270),(1605,139652339318879),(1606,1148545463832068262),(1608,16913006713),(1609,77078319127825790715002910),(1610,9298127393180827484190),(1611,1144020420103487504),(1616,1004424227301474462),(1617,139650191532151),(1618,140202632208556),(1619,1480779323962796200050553404915721),(1621,129660762420795607546511374),(1623,140202632290476),(1624,981897982155882520),(1626,129660541032845124865015816),(1627,139654620749944),(1628,12987449131896866013216),(1629,140203236270257),(1630,1117012568382709880),(1631,1144052854421422175),(1632,2941239),(1633,140202632143007),(1634,77078319204407881946759340),(1635,1135007167897313334),(1636,1040450275608019079),(1637,15348114458274760884256),(1640,70125667467949770584162437),(1641,108207678930658481849278502),(1642,66498484090639526938181777),(1643,17114316975),(1645,17114194079),(1646,136352864346137),(1647,113643491687322916674248729),(1649,93695551342177711003418671),(1651,28317776302989068642133190450579977017154502541316),(1652,136900472676377),(1654,1148538315999994054),(1655,140203236335814),(1656,102762421323925919113617413),(1657,136905171468519),(1660,16711852233),(1661,139654889177209),(1662,1035950524204638342),(1664,1044961021591658672),(1666,15975623494759893843988),(1667,17047027833),(1668,37480722203628425615786021),(1669,16912810105),(1670,16644743336),(1671,69521204589664904475230342),(1674,1121523864927010968),(1676,17047691432),(1677,1376321),(1678,972895730301067417),(1679,12544321949061593341972),(1683,85839452097665674579779604),(1684,9298028307394237268089),(1685,103367622112502831582208031),(1686,1035937876733272169),(1687,17114316895),(1688,1035925232349929606),(1690,12544240884268099248148),(1691,17047715961),(1693,3136252768093556908054),(1695,17114341551),(1696,999917878961823879),(1699,1531270607113789465),(1701,12580949705037439189012),(1702,140202632265903),(1703,8117540287063193264261),(1704,1031427680908943508),(1705,693273020434118519865450110998),(1706,93090424327065744601137181),(1707,136353804632183),(1709,1139540462862344349),(1712,1062977069167222960),(1713,7933005268139210096788),(1714,981888633220071579),(1717,103367511432038389324652566),(1719,93696104730988573517668377),(1721,140202632405191),(1722,140202632241307),(1723,8560262140434176311432),(1724,2454463747326441660198998019063828),(1726,122060287959175),(1727,972895727079465095),(1728,255046176938117856474140295190),(1729,972895730300936327),(1731,11400502217102437531668),(1733,8560113505701406646407),(1734,8560081976655523029127),(1735,107598235323386772274618404),(1736,1121515609998917656),(1737,8486529194685113376822),(1738,1044931881915940873),(1741,109413689081988),(1743,1116971880478416921),(1744,968373436022988947),(1745,70126183859670450447646854),(1746,8560158541147924627616),(1747,1071986467646464175),(1751,16711876777),(1752,136899399221272),(1753,16711868617),(1754,62871706577752443885592712),(1755,7563957791726800871560),(1759,9297920205609078169724),(1760,8560104498502420471974),(1761,311992928795602618697113722910),(1762,1135017066924834897),(1764,693273020434010430175254290440),(1765,3791270978429380427069598030200042401133142022),(1766,136904768659609),(1767,614082944839078682571887001748),(1768,21763099804354644795244548),(1773,262470492037476332790507159556),(1776,1148557006153900201),(1777,1044931881915957381),(1778,954873083440341017),(1779,7822122094977765023765),(1780,954848886466486293),(1784,1044962121572753543),(1786,93090424349583742737989661),(1787,11437373172956055117849),(1790,1148548212476879039),(1792,972865490711109768),(1793,693273020434127527614594883604),(1794,69519950026403262925840521),(1796,17614096554156082120614521895129235460),(1798,1022566885453503851782761398297),(1800,1035927981732978822),(1801,6235720159176139391109),(1802,7969961814378463568008),(1805,118761685573767),(1807,841827035254919523731119710245),(1813,1035941177416278159),(1816,140200686051351),(1821,1148524020133920928),(1823,1148524020469407904),(1827,1148557006153785504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219608b811d0e75 0x26aa49fc7271175 0x201c4e985450aba 0x22ac03188ac8a8b) (w 0x271403189d2900f 0x251e2038d76928b 0xc824e8c0e11b91 0xfa0f5c31f03d6)) (q (w 0x150427c4a418d92 0x278e14d89e289f3 0x2eba0a2c1490289 0x57c2a24a918e56) (w 0x2c0e0aa8c248a8b 0x21022bfc64b0afd 0x16d41e348418ca6 0xb3e16182ce878f))) (q (q (w 0x1e521b9c55906e5 0xccc3914795850a 0x188619986208e47 0xbea247c3fb091d) (w 0x1bac4c942fb81b2 0x1ade09386b69327 0x86a01ec6eb0079 0x18c401b421b8246)) (q (w 0x26dc31a89e8806f 0x23cc31888f0960b 0x27a431889de9673 0x9bc5438dc0969f) (w 0x2a1e12f8255075a 0x2ebe45c80e9129d 0x25ba606cd8714e5 0x34744234c118e4a)))) (q (q (q (w 0xccc1864c2187e6 0xdbc51b4c3985ee 0xd241a3831e946f 0xd2636689c6868f) (w 0x14a2621cc2511f1 0x54412a4a8f951e 0x5460028b9d02ba 0x2bda0aec0e90fa1)) (q (w 0x310a12aca6d141a 0x1e7a57bc1150242 0xbf40658765069e 0x8dc3c4874f0e66) (w 0x1d7c637801d0532 0x224a00eca0d0bee 0x2a1c5a740cb841e 0x82451c42378c5e))) (q (q (w 0x26dc26189d48533 0x149217ec6330bc2 0x27521a7c25f0df6 0x130c61288b9174a) (w 0xbf44db81150d8e 0x271c1a789e90c66 0x1bdc17889df0d9a 0x2ee217ec62f0d96)) (q (w 0xbc45ef81b31bc6 0x5a43058d948367 0x2ecc52981f304de 0x20242d0876f11b2) (w 0x27f42e182fd1742 0x1b344e38baf0a6a 0x15944ea8af70dd2 0x18cc4db86c71172))))) (q (q (q (q (w 0xd3c0d989df13d2 0x1b2c36782f10dee 0x2f5c46c42fd8c5e 0xedc3908a530b76) (w 0x1ba457b81b305fa 0x159445c8baf13aa 0x27a431989b70d8e 0x1b3429a834f138e)) (q (w 0x1b3c37b82f113be 0x1c8217ec62f0d96 0x1d962dd85c518fe 0x48451cca6b11f1) (w 0x1ba43b2878f022a 0x2ebc4ea82110676 0x26dc36385651172 0x2a4c4ef89c70c66))) (q (q (w 0x36bc36586cf0d9a 0x29ae39489f88ecb 0x26044a786d9046d 0xd0419f80ab12d2) (w 0xbac1bd42378672 0x171447c8cc3189a 0x49c4a543418b76 0x2b9c552437b822a)) (q (w 0x1dbc0b780571266 0xd041bd89871012 0x38c5d788d918c2 0x8dc0af862f0a6e) (w 0x2b3a1a0c01f13fa 0x14dc278878f0bce 0x48451c896886f7 0xd041bd8115024e)))) (q (q (q (w 0x29ac4fe82371922 0x8de4fc801f0dc2 0x330c25585d70851 0xbd45168bab0d22) (w 0x224c31783bd16ee 0x23641088981041e 0x8dc0ff88f90412 0x27e467d89f9003e)) (q (w 0xd0667d89f8846f 0x301a1bdc3d91921 0x61c190835b04ce 0x25a4370833505ee) (w 0x9841218b4e9297 0x3d46df881704fe 0x9344a5894f0206 0x253a4a5c0d70c5e))) (q (q (w 0x205c11880f5181a 0x252c6c68de304ee 0x1ef43a487311302 0x23642d08b5b0ffe) (w 0x18bc29b84f106f6 0x8dc45c89f9003e 0xdee4b480d70682 0x27e44a5c2f11921)) (q (w 0xa745f9437b86f6 0x205c0f08bf51b16 0x5d45f941e1862e 0x9fc582880105ce) (w 0xc015802d0a76 0xb63178dbf03c2 0xb409d8bf91921 0x27e400f851306f6)))))) (q (q (q (q (q (w 0xb61a082371172 0x18bc29d81991609 0x7844308b4e82eb 0x18bc0ba823d047e) (w 0x66664889f882eb 0x784178824504fd 0xd2c09d8b4f1b7e 0x5d6317817517e6)) (q (w 0x9ac1ec82891689 0xb4436c82f1009e 0x7860ba8b05169e 0xbc44908dfd14c1) (w 0x22e41a0819903c2 0x9164fc801f046e 0x1a2403e8af11989 0x784122898f05e2))) (q (q (w 0x22e44fc801f0c5e 0x7860cc8341046e 0x1b643588689169d 0xbc44a785f509b2) (w 0x2e8450b80ef101e 0x23642e285a11a56 0x7cc10e88f9180e 0x25a40f08dcf11fa)) (q (w 0x144c016819902ea 0x18bc370853709fa 0x8dc45c89f9003e 0x1c82016c9330682) (w 0x4843c741758bae 0x38045e0419981d2 0x200c20283dc83c3 0x280431985970fb2)))) (q (q (q (w 0x27a42fb83951456 0x1b2c3a989df181e 0x14dc27885131342 0x8de4db802d1266) (w 0x24cc29b89f1015d 0x14c422285f4848b 0x1fd45368a171022 0x14c214ec5c30a6e)) (q (w 0x140c220844b14a2 0x170c29b84f1053a 0x15c2808456853b 0x299c1188a490622) (w 0x2f8c1ad83531b4a 0x26041788ae907ce 0x1d242d088d90e56 0xd0640287df1012))) (q (q (w 0x8a412681350e79 0x120428488410142 0x114c2258dc51716 0x27c41a084d909b6) (w 0x194c29b84f11342 0x91414e859d0b2e 0x170c11b896905ee 0xb449986c7136e)) (q (w 0x200c53688051172 0x106c2208dca8143 0x200c53680a10842 0x14dc27889a113e2) (w 0x91414e859d0b2e 0x22e401686c7136e 0x205c0cf8bda8143 0x384c36584d104c2))))) (q (q (q (q (w 0x280408a8c0713d2 0x168446c80a11412 0x170c11b8245053a 0x1bdc29b84f10dca) (w 0x24cc36389b70ca6 0x2ba050c8b9005a 0x4d64ef89e90c66 0x2844fe86cb114e)) (q (w 0x14dc4f886c7136e 0x28601689331172 0x1b2c4538135136d 0x22e429b89f10d8e) (w 0x2d7209ac02d1266 0xa742d088d9043a 0x27f41228955136e 0x24cc01680a1026a))) (q (q (w 0xbbc44940a19172 0x9f410182011302 0x78409f804f11f2 0x4d603e81f31776) (w 0xac4c08b151125 0x2364088820d0416 0x281c4738e01026a 0x7cc03e86570ae2)) (q (w 0x24cc329802c8223 0x4d45c7827e826b 0x23e4449807905de 0x8340fc820b1302) (w 0x4fe49988b90142 0x27a20f0c3bf04cd 0x1b2c45389df0c66 0x27c4057872b13fa)))) (q (q (q (w 0x22e408889b70a6e 0x28427e802d1266 0x210444941118602 0x2f8c47c8a670402) (w 0x4444c082f103c2 0x7cc01689331172 0x28609f88d90142 0x4463b288a713d1)) (q (w 0x49c51383630c45 0x3a429b84f10dda 0x2a4209fc2110676 0x2bc09f89690222) (w 0xb429b89a113e2 0x2bc2057c0a11266 0x9bc33f816900ae 0x2ecc5298bef03e6))) (q (q (w 0x201446c876f105e 0x2e846b585a11012 0x2bdc4ef82fd0a6e 0x1b2c18081b3049a) (w 0xbc437d89e90dd2 0x3a409a86f70aea 0xb449980af1302 0x2840af84fd0a26)) (q (w 0x170c2fc89fc8223 0x2bc4c08111027f 0x2bc09f89808223 0x9345f88892815f) (w 0x2bc3118747041e 0x25a417b81270666 0x4d437b85750222 0x144c050815f01d2))))))) (q (q (q (q (q (q (w 0xb429b84f109fa 0xb60168a931266 0xcd4585886d14e5 0x51c09e88168143) (w 0x44636c898e815f 0x1f412186551221 0x159c07a8817085e 0x1b6c4e3802d13aa)) (q (w 0x1a9463c41358206 0x19546d1802504fe 0x942168da2804b 0x51c05782410caa) (w 0x27542b38d630292 0x1f436d89c7005a 0x19544a5827e804b 0x4d436789f900fa))) (q (q (w 0x34a46484025804a 0xf6c66b89fc826b 0x4d464887291746 0x3594552413f862a) (w 0x27f46578a0b0ba6 0x32443948217043a 0x205c05780d50476 0xb44ea813f0482)) (q (w 0x4fe09a86db138e 0x277c2dd848f1995 0x8c411d8243195e 0x78413888d483c3) (w 0xbc46e288d90b42 0x1ca4110821d13fa 0x1ac0c281f31922 0x4442a8813f028e)))) (q (q (q (w 0x1b6c4e3802d13aa 0x27e209fc025136e 0x2a0209fc13f0d9e 0x350460782378b76) (w 0x78413f82750c9a 0x88417889fd1b8a 0x27542d08c910e52 0x3fc46c80d7005a)) (q (w 0x40c07a88171b7e 0x1544088813f02fe 0x26dc0f986cf13f2 0x9636d89c7004a) (w 0x6342b4813513f1 0x3d40578dbf004a 0xb44ea813f0206 0x9649986db138e))) (q (q (w 0x14343e884a307d9 0x97c484411187f6 0xaac25c867c826b 0x2fe39680be827f) (w 0x13f405f8a9d129d 0x285c5bf831e817f 0x16320f0c6ed1436 0x99e4a482458dde)) (q (w 0x312014c0290559 0x284409084270c4a 0x1462138c5c503fe 0x378448c429d8242) (w 0x1ca43968951129e 0x9144a682671272 0xbf61228ada84cf 0x2c612280b11299))))) (q (q (q (q (w 0x1cb44a786d100a9 0x2c44a18245129a 0x2b2c1168b0c80ab 0x3c08f81ff165a) (w 0x268c0cd898b11c2 0x1cb44a789a70da2 0xbf44a889370dc6 0x9144a68a89113e)) (q (w 0x250c05f894104ce 0x253456680550162 0x114135400f848a 0x2c6091830280ab) (w 0x2fe03081fb18c9 0x27a0cdc4d31c55 0xb7c5e780c7095a 0x1cb4012409f850a))) (q (q (w 0x274a122c6d503f7 0x249a122c2450d9e 0x1cb44eb89d51c8e 0x1cc44ba42678e52) (w 0x23ba133c26705bf 0xbf61cb83bd1892 0x233c1ad80ef030d 0xd065f3800e8607)) (q (w 0x1be21a5cb57001d 0x2a9449343639592 0x122438886771416 0xefe6f0892686f7) (w 0xdee394837b13ad 0xef438789031941 0x29843448cbb18ae 0x10160778d3487bb)))) (q (q (q (w 0xb6c16888cf1356 0xbf41b188ad049a 0xbdc19a86e3072e 0x214c536885b0f7a) (w 0xb6c18142fd8df2 0x34bc2fa4303954a 0x34d408c8dd109ba 0x5ac0b8863b15f2)) (q (w 0xbf418188ad01d2 0x20a440a803d124e 0x1dbc3a48a6d141a 0x214c42888590f7a) (w 0xcd417b86f910b6 0x26344e786d5001e 0x28142ca826703e6 0x27342fb86311376))) (q (q (w 0x1ca44eb837b07ba 0x99c36889ca84cf 0xefc4ae42678da6 0x99e39489d704ce) (w 0xbf6133872d13a9 0xbdc1b28a4d0619 0xbf416f430381de 0xbf61c1800e85bf)) (q (w 0xdee056872d138d 0x30c21c1c5a1138d 0x51c66443bf8bb2 0x108636389b887bb) (w 0x187a220c6c711d5 0x1b3c2674445876e 0x112e2b88b37148a 0xedc6978e311411)))))) (q (q (q (q (q (w 0x1fd450b87270842 0x13c429a844b0a0e 0x2b14031802d0b3e 0xb2225ca450dde) (w 0x1102229c0630e4e 0xf6455684cf019e 0x1d6c17884530842 0xb42cf85710a6a)) (q (w 0x2b143768a4500c6 0x26ba067c6cf0dde 0x1b943748421114e 0x2b1406789590896) (w 0x1b1c45a86ef0ae2 0x275401689c6819f 0x3a220c7270843 0x167c283444b8d9e))) (q (q (w 0x1466177827e89a7 0x2bcc58882c70789 0xf9c1a982cf08d6 0x19441788a5707ca) (w 0x275c1078b6086a7 0x223447789bb12ba 0x2a2c0ff8548878b 0x135c466453191f6)) (q (w 0x10841c4870300c6 0x322c1e285310e4e 0xd6c1378a0b147e 0x2724074862089af) (w 0x73c1de8c2d13ae 0x28844764531872e 0xc8c38285c5185a 0xedc493853b872e)))) (q (q (q (w 0x154643d8c8b114e 0x233c2cf88810be9 0x1884616458d9376 0x15261cb80e90a92) (w 0x15244768aab1199 0x14c443d85510b1a 0xe141c384210882 0xb3c26c84ed09ae)) (q (w 0x19441f283e706b6 0x159467c83530156 0x167c4b14441950a 0x83c0748063005a) (w 0x66226bcc971516 0x666471895b03fe 0x1eec40f8d6b1249 0x135c37281991bee))) (q (q (w 0xebc1e283231916 0x2ac1cb83ad0762 0x2b4c3fe89268333 0x246c0748c390f5e) (w 0x24d417088a70f9e 0xde42108727124a 0xbac0cc83e106b6 0xd4c2208bcd05ea)) (q (w 0x666542856519f2 0x146c32e81d11b85 0x37dc1b681650642 0xbdc61c81270dda) (w 0x1dbc3de84f10b3e 0x1fd450b87ff0e92 0x17d21d7c0e90ffa 0xdb467343c589c2))))) (q (q (q (q (w 0x1d9c55d8a1b1426 0xe8427a84010ed2 0x2b3c609889b074a 0xbdc0ff811f186a) (w 0x112a220c59f01d2 0x268c4dc41998332 0x110426bc8eb0e4e 0x14c64d889850666)) (q (w 0x1b244db8c0918f9 0x256429885fc8a93 0x26b43298d150a92 0x26a436489b70d96) (w 0x33c0cc89230d9a 0x1b344d441998896 0x14c41a98ce88a63 0x22720ccc1990a9e))) (q (q (w 0x33c0cc88a906a6 0x1c9c5fb89b88333 0xdbc61c89591a2a 0xd4e07086530dee) (w 0x26da163c2c704d5 0x135a1a9c3530d92 0x1c8c0b589ab023e 0x1b244db80e10666)) (q (w 0x1bdc29a87af0eda 0x334c35544d78ca6 0x1afc38686650c02 0x14345cc824d0d72) (w 0x26a44d781b30b52 0x135c4ac86cd069e 0x21bc36489b706de 0x1ebc3a4882915a6)))) (q (q (q (w 0x7cc2fd83530f4e 0x1bdc29a82f10602 0x26b20d9c0e10ca6 0x26ba0d9c1b30d96) (w 0xccc2208b61058a 0x31f2162c9b1130a 0x25643ca8bab18e6 0x26a436589ad058a)) (q (w 0x1bdc29a82f10602 0x1b3432986c9136e 0x6cc465821511d6 0x664067892303e6) (w 0x246c1d789248367 0x249c29e80ab124e 0x24cc6d9892507a2 0x1f12162c1b30d92))) (q (q (w 0x249c07484f111ea 0x29e21a9c0ab124a 0x226c3e287690d8a 0xd4c21044d781d2) (w 0x7cc16286f70aca 0x6640d986c90ca2 0x1aaa162c1b319f2 0x19f21a9c6b3109e)) (q (w 0x13a4235869d15e2 0x1b41258b108a63 0x1b2421045498006 0x130c51487270aa3) (w 0x5a22c6c1b3058a 0x2c4461680570242 0x19f4154860b07be 0x14c435886990906)))))))) (q (q (q (q (q (q (q (w 0x1b2c3ca834f06a6 0x1ffc3b788ff12d6 0x275c4e480e90ffa 0x295c29a82f10602) (w 0x28a432886c90842 0x78c11145f98986 0xedc62c8bab0656 0x1ec036826b18e6)) (q (w 0x33f425884708bfb 0xa94657867d0a92 0x1ac416585fd1622 0x1944178853108b2) (w 0x229c3658a570986 0x2eac0ba82228a63 0x282c12583df1476 0x14ec5d0454989da))) (q (q (w 0xc8c38280e90b3e 0x3142d185f48a77 0x2c9c17d880f00ba 0x17141998e0d0636) (w 0x27044df895b1116 0xe5c191853b11da 0x2734199844080bb 0x25744e789cb1376)) (q (w 0x2c2be805d11de 0xf7c1b3826b077a 0x8c42a482a318e6 0x1a445798b11049a) (w 0x136427684e908d6 0x1f0c29886b30d56 0x10842fc86cb114e 0x295c29a858d0d92)))) (q (q (q (w 0xb141788a290986 0x7cc06781b30ca2 0xc9202ec3010332 0x226409985c50576) (w 0x22841cb83bd05ee 0x15241518c7307be 0x1a445798b11049a 0x1acc35586e908d6)) (q (w 0x1b2c45385311162 0x22ac17886510602 0x28a42618807115a 0xb449f8a570a6a) (w 0x130c45588ad100e 0x174454889d1452 0x1762258199019e 0x3162e981a5154d))) (q (q (w 0xc7c1a382b50529 0xad409841998642 0xcd43718a2f0642 0x174c296413185ee) (w 0xa2c50583588367 0x3c5a08de6856b 0xb161758bec8577 0x1160228043064d)) (q (w 0x26da17dc14f0909 0x378449143238e5a 0xc8e19187291372 0x22e21a3c6db0841) (w 0x16944664531804a 0x32ec698453b8b3e 0xbea2a4c3df154a 0x19f4061885f00e2))))) (q (q (q (q (w 0x1ac4357864b027e 0x78c0fd822309da 0xe045f38c5917f2 0x98c1ba8bcd06fe) (w 0x24d45ab82cb0592 0x305a038cb5704ae 0x2f7a038c07117be 0x4fe1db8ba90a92)) (q (w 0xc8c3948071182e 0x1c600786d5001e 0x22aa0f1c0ad04cd 0x18aa0fdc55b0a9a) (w 0xd4c09a825f08c6 0x19dc68386550a2a 0xeb4191826f179a 0x4d61d988550766))) (q (q (w 0x98e09a8aa51a0d 0x38401b863b0bbd 0x24ac46085f70412 0x2834414892d123e) (w 0x214c428876f0e92 0x2ac2ad86f310b6 0xd6c36e80971252 0xde42a82af0712)) (q (w 0x2b4314842d124d 0xdc31f868d04ca 0x2624551403790aa 0x4d41918037113a) (w 0xde368807104c6 0x2c0c0a58491158d 0x1b42bf82230da6 0x1e541688bf11bc6)))) (q (q (q (w 0x2abc12b8a490d26 0xb8401b86550176 0x98c1c4885506f2 0xde03883010646) (w 0x382205dc49f0805 0x3a43fe413581ca 0x5044d442638a86 0x1da42ca8ac28283)) (q (w 0x238a132c171182a 0x170c2e2896b14b2 0x159437b42678b76 0x34e06981c48593) (w 0x2d2a0a0c1411375 0x1c9c5b441c595de 0x1b244b442cb8c22 0x54412542cb8596))) (q (q (w 0x10b423282e708fe 0xd3c292826900a2 0x97c37b84d10c56 0x18f416586cf0d96) (w 0x24cc4538b3300a3 0xeba028c0510d92 0xb418b872f13ca 0x15c422588bb00c6)) (q (w 0x349a0a8c53500a2 0x206c44a80d50416 0x5ec039818100f2 0xdbc18882311622) (w 0xbc45f188db0b4e 0x1d243bf8b43001e 0x96c1308b3f0ffe 0x13c436584d113c2)))))) (q (q (q (q (q (w 0xbdc29a8063005a 0x5444dc800f175a 0x544367857500a2 0x5460f889d709fa) (w 0xb4278853709a5 0x54449a417b80c6 0x9fc11583e682a3 0x2d4c186823106b6)) (q (w 0x34d43ff876f0e92 0x15a445d89e501d2 0x1b2c5e4859f13c2 0xc5c36482f113fa) (w 0x191402882f702a2 0x1b244fe41818a96 0x24d40c089830e5e 0x544261844b1372))) (q (q (w 0x16f427b4151926a 0x54436689c88303 0x82458f8e3e82a3 0x218c23a41f183e6) (w 0x542115c4730c52 0x271c134c8a70e4e 0x1542165c6cd0d92 0xb2e16584fd04d2)) (q (w 0x22e217dc72f1171 0xb2c39c86c904d2 0x1b6c00742cb8c8a 0xd3e0a185da8647) (w 0xb2e13482cb170d 0x7321bac6ed190d 0xfec49241cb8396 0x13c11543799246)))) (q (q (q (w 0x15644d4422b8086 0x1a5459243ad8a9e 0x1eec0f98cb48767 0xe5c55c831f07ce) (w 0x10842b289b68807 0x118c2b589b688c7 0x11960ff8b6088c7 0x17c5c087a91331)) (q (w 0xccc50f447581ca 0xebe39783ae88ff 0x1b24321826908c5 0x1744b84463887a) (w 0x1c3439789e300c2 0x1ccc3b987550b16 0x46409180130002 0x5ac57681bb023e))) (q (q (w 0x1db43be886f02e2 0xdbc2d287af0e92 0xbdc18b8367146e 0x38423180510666) (w 0x127e16582090896 0x26dc5698d351431 0x1462261c6c908c6 0x18449988930c8a)) (q (w 0x118c4db82cb00ae 0x1b2c60744d18d92 0x260411884d1117e 0x130c3d78df516a6) (w 0xeb424f89c70b42 0x1b24028833305ee 0x112c16580e108c6 0x1914679449f8d9a))))) (q (q (q (q (w 0x54434486c91266 0x130e36489810e56 0x544232816111f1 0x156402884c3114e) (w 0x1b244e38463136e 0x2364366844b0596 0x14624f82690d92 0x54608f81ff1825)) (q (w 0xccc0b587a91871 0x23b41b781f504d3 0x7d618082bb119a 0xaee2948d73151d) (w 0x140a0a6c14d0a59 0xb2e27885370b3e 0x118e0318b950059 0x305224fc40d1001))) (q (q (w 0x58c2cf80e916ca 0x24941bc8de5001e 0x24cc0f986cd0d9e 0x2ac1db86c907ca) (w 0x1924494805d0ca2 0xe0400744c38d46 0x1104261891a8703 0x24ac49680ab123e)) (q (w 0x130e02e854b00a2 0x3bc1b78d4b0a19 0xf6448d88c105ee 0x167c261889d088a) (w 0x2ac35186f50a96 0x1b3c00786c91266 0x24941fd89a311be 0x17436589290d9a)))) (q (q (q (w 0x246c0b18b64888b 0x7fc0748441182a 0x152c2cf8739113a 0x24a446f83fb088a) (w 0x1b2c4d1800f124a 0x2ac48f86cf0d9a 0x174028892b125a 0x173a0b1c6c91266)) (q (w 0x208c2e085bd07f2 0x1fd43fd83951052 0x18cc1bc82cb0b3e 0x24cc49289290bee) (w 0x249c36486cd0d96 0x10f4028892b123e 0x34640b1871300ba 0xb2e340871882c7))) (q (q (w 0x111639f878b0471 0x130e200823514f5 0x342a268c1631a19 0x134e0b1893100c6) (w 0x2fea27bc163174d 0x14a449580970832 0x2ac38e8c570cfe 0x1b4449481631262)) (q (w 0x130401e83ec8a07 0x180c1bc81131256 0x2c6c28685f50d82 0x29b44148815046a) (w 0x214442c8b470f7a 0x24b4055885b10a6 0x58c498854d0dc6 0x249407782f70b42))))))) (q (q (q (q (q (q (w 0x1f5c04b4379892e 0x1a7c1bc86f30c5e 0x24a428185bb0ba6 0x1b540078bb10da2) (w 0x24cc4d188df03f2 0x1534269892709ee 0x24d405584d1124a 0xde60b189310dc6)) (q (w 0x24cc3eb86d1012d 0x25e379862f0e5a 0x58c4988abf1a15 0x134e4d184c189fa) (w 0x1b544948405001d 0x168439689330da2 0x214c53681631262 0x227417f8e02880b))) (q (q (w 0x1dbc20289230ace 0x14d40da80ab10b6 0x134c46f81f90982 0x24c437180ab012e) (w 0x249204bc53502c6 0x24d41bc809709a2 0x1c4433b8cae812f 0x2af434f85af0ba6)) (q (w 0x1b4c1c48abf1762 0x87c17a8db485ff 0x230417f8d0a86f3 0x58c4988935012e) (w 0x25c3c1891a812f 0x3940b64097926a 0x1b8c53742ff80be 0x1b8c08f80be880b)))) (q (q (q (w 0xd3e215834e817f 0xf82215c63f0c59 0x2d7a0adc3e502b6 0x1d2436186c10bfe) (w 0x3a44298a6d10b6 0x3040238b7087c3 0x3060cd808d0e6a 0x2472260c0e91611)) (q (w 0x25e3988729012e 0x13463488da70e3d 0x24c40b18d1b1239 0x17743274097812e) (w 0x3fe07f800e82c7 0x134e24685d30bd5 0x3a1e4c3c902e9 0xdfc007423b8476))) (q (q (w 0x41e083800e86ff 0x3a18ac315001d 0x3d400740f981f2 0x40e081800e81eb) (w 0x3a27bc6d5001d 0x90400745038db2 0x90e121800e8483 0x92a123c247001d)) (q (w 0xe34007424b8602 0x145651e800e871b 0x3a144c3010511 0x31dc00745199832) (w 0x1526630800e8a4b 0x3a2a8cb93001d 0x3684007456b9aa2 0x15f61808c5c8ae3))))) (q (q (q (q (w 0x3a087c301021d 0xc04586458d95b2 0xb9618082e48b4f 0xe42267c301099d) (w 0xc0422c43918602 0x436180810c88b3 0x3a180c301175d 0x14c40074025804a)) (q (w 0x916122800e8a63 0x2662007c347001d 0x26fa1a3c40115c2 0x16c2200c9c500a2) (w 0xbdc6aa41e583ca 0x176e03089d08b63 0x25fa138c54304e1 0x353c3a845df85fa))) (q (q (w 0x31bc410850a8bd7 0x17e62af8c3a8a17 0x3ee6a780fb0909 0xd02217c42f156d) (w 0x174c38e45fd8442 0xc6c20188868bff 0xba41ef8aa9072e 0xccc08f81f5070a)) (q (w 0xbdc143828503e2 0x116435541f1839e 0x36041f5824d0cfe 0x3644099841f0b8a) (w 0x18cc2fb853503e2 0x36bc36489c7137a 0xbc4329844b0d96 0x1bac4e2805d087a)))) (q (q (q (w 0x268c68a41f18802 0x148c0a042e9955a 0x5061db8c590656 0x7d454587c707bd) (w 0x3644476811f03e2 0x194c17885131346 0x1b244e385350896 0x1b2c6d7814112b6)) (q (w 0x27244e2805d087a 0xfac1748b8883eb 0x1c8438f85bb0cfe 0x7c447642e98a6a) (w 0x107c17483bd1416 0x5044ad81f51376 0x36bc4de85f70c66 0x100417886530d96))) (q (q (w 0x271402e843d1392 0x504364853e8283 0xc820f8c9250dde 0xb20fac2f7066a) (w 0xba6396802d80c6 0x298c18dcadf13f5 0x235a200c9e707d7 0x98c5ff88b70152)) (q (w 0x200c4ee8a6d0a06 0x167c278838f072a 0x24c42008539005a 0x100617489670b8a) (w 0x20445368d3517c1 0x3112201c5f513f2 0x116614388911846 0xa1c1c280d30399)))))) (q (q (q (q (q (w 0x1c9c71d89fa81a7 0x7361c3829f13f2 0x27ec3938bd313f1 0x5244b281cd0e9a) (w 0x172c3938402839b 0xa7e2d080ef03e6 0x27ec1db82eb07bd 0x138c10e88d7053e)) (q (w 0xcaa14fc2211122 0x7344b2829f07b6 0x7a20e6c54b0292 0x274a0f4cabb14da) (w 0x7362008967039a 0xbdc19081d31631 0x9fc7028276853f 0x3f407984848643))) (q (q (w 0xb8617083de81fb 0xf6e0ad8b07176d 0x274a200c72f12e9 0x100620089d50d92) (w 0x2b44201c8230ebd 0x2c441fd86330462 0x274c02889cd00ba 0x2fe459146018802)) (q (w 0x187e52089d50802 0x1cc30080a9119d 0x27544e5861f028a 0x1b3452086cb1376) (w 0x2a64e984010896 0x208c30482311621 0xfec3198d350ff6 0x167c02889cd0bee)))) (q (q (q (w 0x180636589d2828b 0x8745f184c515d1 0x369419044c585e2 0x1fec0c188230c2e) (w 0x233c077850d028a 0x9141788653098a 0x2b142cf83fb0c66 0x10040af85351b22)) (q (w 0x27344e585f70dfe 0x18046d789d300a2 0x2752054c0a913a6 0x274c05481458d92) (w 0xb0c35540a9924e 0x29b469a42458e3e 0x131616f80a88803 0x1b8c15c82bd06c5))) (q (q (w 0x2a943ce42bd866a 0x5761f6815c8c03 0x29cc3af80d90175 0x18c419c8b5f0c0e) (w 0x249a05dc2f70bee 0xb7c4e9805d14b6 0x2d9a304c975098a 0x2a9230bc1f307ce)) (q (w 0x32c45c461f9416 0x38409382688197 0x9c2310c20906de 0x1d02138c5430b9a) (w 0x16cc66a40398072 0xfdc26f84548c47 0x2c6401d8a2e87ef 0x143424c8b088077))))) (q (q (q (q (w 0x2af42688b1c8933 0xd1a26fc4e90cea 0x387c247434781e2 0x1c2c286462b94da) (w 0x1be45588a728c5b 0x26d45f589d28c77 0x1d64629815c8c7b 0xfec1f082350c56)) (q (w 0x5764298a0d14da 0x18ae6f485a71155 0x572120c2410629 0xfec2a98b5316a2) (w 0x2164598874910a6 0x17dc42d87bd007a 0xf6428882905ee 0x1fea0aec3a11461))) (q (q (w 0x34d41fd86330806 0x18bc6f880968807 0x47c1d4847e8c87 0x25a322c6e703fe) (w 0x193404b423f847e 0x97e12f80968c9b 0xe2328c6331565 0xe622e8455002a)) (q (w 0x117608c81230e65 0x236232bccc712b5 0x25a1c1c53b0706 0x1b14567407980f2) (w 0x120c24685b68a77 0xd0e1a183d68cbb 0x6f233ec0e90615 0x7a4429468180fe)))) (q (q (q (w 0x190632080968d27 0x62a32ac655012d 0x28ec23746959afe 0x9fe13f809688df) (w 0x25a120c241012d 0x1ac04b469f8476 0x1a9613080968d47 0x25a35cc4f70049)) (q (w 0x8741a046c38486 0x17742e981ac8d9f 0x1b6639680248dab 0x1c9c28a46db89ee) (w 0x145636d844b13f6 0x14ba192ccc10649 0x51c4da8ac5154e 0x51c4cf46e1933e))) (q (q (w 0x335c1a546e5827a 0x25a1bfc37f1416 0x96c04b46ed84ea 0x1bd6505871e84b7) (w 0x92237bc37f0a29 0x140c14383b1154a 0x279a0d7c571035e 0x92624786330c86)) (q (w 0x9242b8c50313b9 0x17d440881af133e 0x7cc29a85bb0ba6 0x8c42718217043a) (w 0x942cf8241062a 0x5fc2fe889109ee 0x112c19189c50682 0x92434f8cae8493))))))))) (q (q (q (q (q (q (q (q (w 0x5fe1a0817f062a 0x2b12124c56b012d 0x1b6c28a86f702fe 0x167c35c417f898a) (w 0x19e11080668ad7 0x1b944cf81b3035d 0x112c1a082170d9e 0x267a0d7c3150482)) (q (w 0x112c0d7810301ea 0xc00486e0835f 0x91c5058a548483 0x10d44f3840313ba) (w 0x6b411882410a5e 0x2436781470366 0x27142b5817f035e 0x35c10b86f70646))) (q (q (w 0x131428a844b0682 0x2c8404b42418db6 0x51c2978053048f 0x5fc0d7817d0482) (w 0x131428a83410dee 0x6bc0a386950db6 0x1b6c28a86f702fe 0xefc38e417f898a)) (q (w 0x8ec1788c4e835f 0xf7a11dc097062a 0x906505828b17ca 0x20240768787177d) (w 0x259c09983751742 0xa341cb83b71aae 0x144c5e6824107be 0x3b62e2853713da)))) (q (q (q (w 0x217c2c884d50f61 0xec41ac87210e3e 0x87444888d701da 0x27142cf83410bfa) (w 0xc8c012823b11ee 0x57c11784f70896 0x13ba076c17f0a26 0x1abc42f823b8996)) (q (w 0x1b6c07642418e3a 0xd66608801e81db 0xd661ac87251779 0xd6221ac0ad0049) (w 0x32dc0bf80ed0492 0x112c0bf843501da 0x1c9c69b89fa8493 0x1bfc07682490d8e))) (q (q (w 0xdfc076c17f086a 0x92417e8d368493 0xbf40128cb701da 0x3b6225824901da) (w 0x25a124c58d012d 0x32dc01243599b5e 0x1c442e894517f2 0x41c081817f0a26)) (q (w 0x32da012c0cf01da 0xdd447b82170682 0x14dc0bd87f5142e 0x33c07680d712ce) (w 0x5fc016843d004a 0x1c61bd8a94804b 0x3b4067810702fe 0x1b64012437b887a))))) (q (q (q (q (w 0x960bf837b00c6 0x5fc076810700e1 0x7a083c44b00e3 0x2b5a1bdc9fb10d2) (w 0x6c4696806b0486 0x26d43f7801f0c5e 0x3b407a810302fe 0x112c08380250c22)) (q (w 0x18d4319857080d7 0xd02121c06b0896 0x90c00f88f7042e 0x114c1bd838f0b8a) (w 0x35c0bd87f5142e 0x14dc278861101da 0x112c0bf8025020e 0xba40bf401f80d6))) (q (q (w 0x267c13082d0804b 0x279c07680f50206 0x1ae0128097003e 0x259c556837511ed) (w 0x114c4fd8a631976 0x14e423187f5142e 0x235c4f3806b136a 0x3b407f80d7004a)) (q (w 0x112c038817f003e 0x3024110888e803f 0x17140fc89610a0a 0xbc455688f306ea) (w 0x1b2c4ec83fb012e 0x285c2d4843d00a2 0x14e42788b990fea 0x25a012c01f01de)))) (q (q (q (w 0xb6c04b406b8ca6 0x14401288d300e3 0x942f48096804b 0xc82012c05102be) (w 0xdbc07786531a0a 0x2cfc45e80970ffe 0x1b2c17588f107b2 0x1441dd8a0b077a)) (q (w 0x167c067853909e2 0x3b600f82f7062e 0x1fd450b8d2f071d 0x9427880ef1732) (w 0x3d600f80cf0a72 0x2a0c07fcae9012d 0x2342076c0ed01ea 0x3bc04b86cb05b6))) (q (q (w 0x171409983951466 0x33c012801f01da 0x2cdc46840ed8b3e 0x316446240f592be) (w 0xe5404b85bb05b6 0x99a07ac6cb01ea 0x285c1c785bb18b2 0x3d40778b990fea)) (q (w 0x13c400f859f01da 0x960678539004a 0x940af87270fcd 0x173c3338ab281db) (w 0x1b2c2de89e10c66 0x57c11780cf071e 0x280c3fd88231052 0x94028872713d6)))))) (q (q (q (q (q (w 0x3b458d87f5142e 0x3b629b84f1003e 0xb3c44a84d90cbd 0x299c57483e71082) (w 0xbc435e8be3043a 0x25c519880f0c92 0xe540998a1713c2 0x7c64588fb1402)) (q (w 0x27ac29b84f10a26 0xc8207ac05108a6 0x194c17883110462 0x20b43ff80ab0e92) (w 0x1af41ad82891636 0x85c0b08bb711b6 0x167c067845301ea 0x13c437f80510a6e))) (q (q (w 0x3b417b8317004a 0x15a41ac4025803e 0x1bbc01280a90157 0x15a43648be8804b) (w 0x1bbc012802d0152 0x33e3648349004b 0x9406787270281 0xd62012c0970dde)) (q (w 0x259a012c0250ade 0x14bc6cd89690e5a 0x9461081470da6 0x8c412340cf81ee) (w 0x1cb44db85570c76 0x65c27d40ed803e 0x4a40dd88490e82 0x6c407640f58e02)))) (q (q (q (w 0xdc407a860681db 0x2041cb88230efa 0x1e9c3d687af0f56 0xa8c1888a7514aa) (w 0xbc417282750462 0x27ec1df86d5092e 0x17dc3198727012e 0x27e41b785a50dd6)) (q (w 0x1b8447b889113ba 0x3b44f688d713ce 0x386c29785bb154e 0x8bc36986d71afa) (w 0x144c27e802502be 0x33c17b84b301ee 0x124c1ee8033003e 0x35c0c681f300ce))) (q (q (w 0x17d2033c1470316 0x9ec04b40cf887e 0x3d632a847281db 0x40e1f883f30c19) (w 0x10dc65d84c90d61 0x41e31c87c10d12 0x88a0a0c4a90d5d 0x5ee1f2832b0292)) (q (w 0x1aa20bfc1331219 0x177438e42438952 0x4cc65587ba848f 0xab2130c5c51462) (w 0x97404b426785d6 0x235c10388b684bb 0x9d612e832c840f 0x40e03e85670205))))) (q (q (q (q (w 0x194213cc279012d 0x1b4c40b41118222 0x2b1c081809684f7 0x122c242849104f6) (w 0x1ca44cf4103902e 0x1012168c8170d92 0x3784474884703fe 0x1cc440680971346)) (q (w 0x1b443f6863101d2 0x40c426833f0aaa 0xb4440d8c7b1096 0x2b1c28b86c9133e) (w 0x205c24584850922 0x25a081c27b0fe6 0x14bc0ac82d19bc2 0x1ca4406881b1346))) (q (q (w 0x124456383f30e62 0x15ec2458485102e 0x40c21e827b02be 0x50c5ba41038dde) (w 0x187c2db8aa085cb 0x206c244809705b6 0x32c43988729101a 0x205c248827b0206)) (q (w 0x1ec2081c48b090a 0x205c24881030d92 0x792081c48b090a 0xeb457e40498092) (w 0x9ee00f892e83cb 0xd3a16dc72915bd 0x1b8c51742e98ace 0x98e131802c8643)))) (q (q (q (w 0xf521a4c4eb06f1 0x1b8c0fa434f8662 0xb861dd82e083eb 0x7ba1b8c5471071) (w 0x153c23241ef843e 0xde62a583f686eb 0xa6201dc6e30075 0x196433542998ab6)) (q (w 0xdfe29e83ae86f7 0x27a1b1c6e306c5 0x3c4261409f859a 0x86e375821a81e3) (w 0x1012166c3310605 0x157405f43038672 0xe3e37188c2817f 0x25a138c6e904e1))) (q (q (w 0x8f404b42e785ce 0xbbe1778096847b 0x25a178c2f1012d 0xbcc04b43ad8c8e) (w 0xb7616e809685e7 0x25a03dc07b012d 0x1cc04b407d80fa 0x1be037809680e7)) (q (w 0x25a034c069012d 0x95c04b406d80da 0x96612c809684af 0x25a03bc077012d) (w 0x9b404b427384e6 0x9de13b809684db 0x7204bc27d012d 0x40c27b401d8dd6))))))) (q (q (q (q (q (q (w 0x9f63968103902e 0xebe13e86cb133d 0x32021ddc2f1012d 0x20321eac65500f6) (w 0x3d21eec95304ba 0x5f413f40f580fa 0x216c3a48b0a82fb 0x3d62b680f487e3)) (q (w 0x40a1bcc3790b9d 0x267c012880d0e5e 0x18b42a943f384fa 0x29b407483fb0ca2) (w 0x68435943f7941a 0x1f7c02b81a18cca 0xc143fd827f0a16 0x167c2018d350462))) (q (q (w 0xbc402e863307f6 0x3a4081833b101a 0xebc3f683f3109a 0x267c028884b00d6) (w 0x684328440584fa 0x68613f882300ae 0x34d43ed82310ff6 0x18cc1fd83f70806)) (q (w 0x167c40682f100ba 0x213407481030e5e 0x144425806b07e6 0x267c1d787ed080a) (w 0xfcc426854f04fa 0xebc36687f2875f 0xfce12f8326875f 0x9f61d7827d133d)))) (q (q (q (w 0xebe21e806b1a29 0x1cb44cf827d0895 0x215c2c241038206 0xfde36f89df0de6) (w 0x9fa202c33f001d 0x9e221ac2f10caa 0x40a21bc2e7047e 0x118e0118307860e)) (q (w 0x2412183c073060d 0x10740884465854a 0x6640db8b6e8223 0x2c422e873302d6) (w 0x97408140b18aaa 0x36c5b7873e836f 0x1cac0e489fa81b7 0xe344bf8a1312ce))) (q (q (w 0xe363a4835b0712 0x284c38982fd121d 0x17d40ea81370ba2 0x351c4058a6d1022) (w 0x126c25080cd0e6e 0x16740de81bb0026 0x153c031835b08f6 0x284c27b4485806a)) (q (w 0x4c3a48063026e 0x1dfc0dd80cd037a 0xd446b85a106b6 0xe34452816b02e2) (w 0x122e2a7876f02be 0x25fa23cc4790909 0xabc05b885507ae 0x27b41ad879b010e))))) (q (q (q (q (w 0xc4c2ef44858026 0x1214148829707ae 0x122c0e9819508f2 0x334399873f0eaa) (w 0x16840de81bb0026 0x22940b8816b006a 0x1d243bf838d11ae 0xd6c0af87cb0ede)) (q (w 0x11341f441d38a9e 0x67423e85830566 0x33401a80010ee6 0xb6460f87a48003) (w 0x5c405b8ce30026 0x1ed43b482cd05ee 0x259c1cb828d13ce 0x30a43278c5703d2))) (q (q (w 0x243c27b85dd18aa 0x13f44a2899d12fe 0x23dc2d080e30a9e 0x17d426e8086816f) (w 0xfb400085bf0502 0x2b4c6a38b1b0942 0x1cec50987550f5e 0x5c401a81370e66)) (q (w 0x3a444081e90ed2 0x292c5094001819a 0xd40008137037a 0x3a40f4876902e2) (w 0x1b1453f4001819a 0x5c00c801314ea 0x1fe43d585e2802f 0x5c00081bb0ef6)))) (q (q (q (w 0x3a40f4876902e2 0x2be42e387188003 0x1eac58c82390572 0x1dec50d88710ff2) (w 0x661d380e90eee 0x2bfc13c813913cd 0x2894178824d049e 0xdac3fc87b71632)) (q (w 0x25fc39f8573074e 0x1c62066c23106ca 0x128426085bf0d0a 0x19044f341379a8e) (w 0xbc4126824f04f2 0x4dc3ff87bd1632 0x15c11880cd10ea 0xe9c39d80e902e2))) (q (q (w 0xd944bf873f0ae6 0x21c45698136819b 0xc3a09cc7a70f5e 0x15cc1d38139019a) (w 0x336074873b0e7e 0x1ef45368877026d 0x1b244f441378f6a 0x93c066813980a2)) (q (w 0x1b9c1b781371632 0x1e5c1d3872905ee 0x1c62066c35f06d6 0x1ef44388b190572) (w 0x161c26087ff0fea 0x6e40ce847d08f6 0x1b9c0748019019a 0xdac3cb83a70ee2)))))) (q (q (q (q (q (w 0x2e42fa401986be 0x21e3ab85bf010e 0x21c24d87150be9 0x29b43bf88110372) (w 0x1afc2c585070ffe 0xdac07481710032 0x16fc38c40198ee2 0x28941ff86bf0572)) (q (w 0xc3c6a38b1b1632 0x2aec5368a1b10e2 0xe9c00c87690ece 0x307c22e87970f12) (w 0x46409186e705ee 0x661b5835f01d2 0x2602043c5890339 0x48e02e80cd8d92))) (q (q (w 0xccc0758ac119e1 0x64000413785ee 0x608f83330412 0x144458802512f1) (w 0x676173827e8033 0x6e617382dd0515 0x144c4da8ac50a55 0x127a11cc48d0906)) (q (w 0xa72140c0030ada 0x26d44e98545083e 0xa7668f831e852f 0x1c343b9829b0505) (w 0x6f435f84f5010e 0x27e41b48b990376 0xe6c1ce839909ee 0x1de44f6853b053a)))) (q (q (q (w 0xd3c3b38a1b10ce 0x5ac3b48a6d1576 0x57c4528207066e 0x2b445c408791ae) (w 0xa0e3518066840f 0xa6e12e8157064d 0x31214ecbcb1a9d 0x17e414e8ced0b5a)) (q (w 0xa7603e827e818b 0xae621886a50c51 0xd6216ec4eb0185 0x386c13543138a6a) (w 0xda6687852e866f 0x1aca1c6c4f519cd 0x1a9c03343998caa 0xc14140678006))) (q (q (w 0x10243258d768507 0xc961928bee8737 0xc1a1f4c0431afd 0x3844076430784be) (w 0x1ac0ce40ed84fe 0x190404b419d97e6 0x4ec5fc43ed84be 0x19a411986068277)) (q (w 0x181c184870c8813 0x1b0435f8a0d10ce 0x117c23385288613 0x11dc29084708863) (w 0x183c21886b2889b 0x174c657823f0ce6 0x1176136860a8863 0x2ed422fc4390a65))))) (q (q (q (q (w 0x97412f8b490cba 0x19dc13384b7065a 0xbc41ef826f1542 0xbc457a44678292) (w 0x11ee69f8baa88f3 0x16bc58b81a31279 0x16ac20b41a38ba6 0x114220bc4af187e)) (q (w 0x134c21c857b027a 0x53c54b8aca88fb 0x337c27b414f822a 0x106430a882910a2) (w 0x2d9c071814f08a2 0x14b2242c54d0dbe 0x12144518567027a 0x16ac33f897308fa))) (q (q (w 0x231c37785d30bfe 0x11da245c611097e 0x11de600843900fa 0x2ca427182370a65) (w 0x11dc2b389710872 0x20a41974237827a 0x354428895306ae 0x43c66f8303029e)) (q (w 0x239443d82371146 0xbcc33f8163110a 0x1acc35482e70372 0x17dc36f86310c22) (w 0x153446380ef12ee 0x7e40dd410f92e6 0x1d8c1828c69032e 0x2d4430286f30df2)))) (q (q (q (w 0x20a43ef882310a6 0x1fec53682330efe 0x34d420187ff0fea 0x43c32a89711652) (w 0x12a44b980ef0a9a 0x125c369867509ee 0x1b7c2fb848b187e 0x1b444bb896d0c62)) (q (w 0x2ec425f88c70b2a 0x30fc33a8242829f 0x25e434486410bfe 0x1b445d88417029e) (w 0x914388414f8206 0x19042ff8c3f0cea 0x254a0dccbb10d12 0x20a409e8187065e))) (q (q (w 0x1ffc3fa88a30e92 0xb3c1fa850d0bda 0x1b7c3188103021e 0xd6c2a689770bee) (w 0x25cc46385a101de 0x2a0409e8c1a821f 0x22142f6820b1146 0x13a427584391652)) (q (w 0x3bc2d0810f09b2 0x19fc3488b1d118e 0x18c40818bb1048a 0x19d44bc86df12ee) (w 0xd6c369897309ee 0x6f453e8d34821f 0x1fc07785a103f2 0x1a8458e84bb118e)))))))) (q (q (q (q (q (q (w 0x1b4c4b986750d22 0x1684540420b86b6 0x2d44240423781de 0x2cc40978a1d0452) (w 0x1e145368c1d1052 0x644429885110b2 0x35437c82f7066a 0x231c51180fd1366)) (q (w 0x13ac4428201046e 0xe5c16186af09b2 0x14cc2dd820b0e3e 0x228c172813d11ca) (w 0x10e420a8b290bda 0xd6c087865512e2 0x13dc4b987110a9a 0x2ec424b86d30cea))) (q (q (w 0x18c44bd896d0206 0x6e44bc85f70dbe 0x11a445140fd92ee 0x35d40d48485079a) (w 0x1a44463897308fa 0x1c8436985930cfe 0x30fc2e985ff034a 0x25e431885f701fa)) (q (w 0x2ec4377814f0372 0x3f636889770206 0x28741198b510ec5 0x123c3a288291662) (w 0x214c428885914da 0x29c2087c3fb0bee 0x4fc1f3871b1856 0x30ac2bd414f87be)))) (q (q (q (w 0xf7c1f3871b0576 0x1a2432a861d034b 0x12a417886af0d66 0x1b4c33a81a98e22) (w 0x3f4100c4890dde 0x6cc23084508417 0x4f41118b78859f 0x13b404d8267059e)) (q (w 0x16ac23e86550d66 0x2a8417586770b5e 0x1c8462b8caf0762 0x1224105800d0ba6) (w 0x1bbc08180fd1346 0x8f413f409b9762 0x20f407eccaf05e2 0x214437c862f00ee))) (q (q (w 0x1c841cb83211436 0x1d4237420b822a 0x1c0ac80758816 0x174c2ee85270a46) (w 0x82e0028bb10416 0x122411686d514a9 0x1bf408842e58e42 0x290c128810f16a2)) (q (w 0x25cc4b88b290bee 0xb944bd897712f2 0x19fc00384970da6 0xe5c390871f0ba6) (w 0x20a4598831f03ea 0x21643de8a6d141a 0x1bcc42d885310a2 0x145d8820b0362))))) (q (q (q (q (w 0xbdc37183670022 0x27fa088c115066a 0x149c00386d300ea 0x1d629a8bb10ba6) (w 0x28ec65782eb0731 0x1b4c33a89ff12e6 0x82e2a68bb1000e 0x1b4c4df8a431379)) (q (w 0x20bc1058ced0832 0xe5c33f83210f72 0x14d437187210e3a 0x1d40ac420b8a9a) (w 0x444378820b0bba 0xb7c3968731022a 0x113203ac005015a 0x6a2088c65500ee))) (q (q (w 0x56633a86d30912 0x228c0ff80e90605 0x5640fd88e512e6 0x4420d4c6d30dde) (w 0x6c4105ca3b0816 0x174c2ee80070352 0x9e20d4c6d11762 0x1dc65782e5847a)) (q (w 0x18bc0d8883d05e2 0x32bc17882e48643 0x3b2172c0770caa 0x25e445180bb0462) (w 0x283401d82e512ee 0x216c42987bd0e92 0x1dc3e981fb0de6 0xcd4371843d0caa)))) (q (q (q (w 0xe5c163845f0642 0x1b445d881a90e42 0x2ee5d8845e8077 0x2ee05d85670a59) (w 0x2ec42e9820b000d 0x1d7c5a88d0881db 0x25e40d4c5f70ca2 0x25cc4b88b29143a)) (q (w 0x20a4598815912ee 0x214442c8a6d141a 0x6c44ff86f310a6 0x1c24b86d301da) (w 0x1d401d80bb0ba6 0x2ec437786e3066a 0x2b416f809b0da2 0xd9c39487310e5a))) (q (q (w 0x2e0c25381a48077 0x17fc2e9843908a2 0x174c65782eb05ca 0x12241358201000e) (w 0x1bbc01d89531a7e 0xb7c04d80051762 0x1ca4398872d015a 0x4541e58a428077)) (q (w 0x3a44288d791052 0x1bbc66f881d03fe 0x114203ac54d0dbe 0x174c23481490872) (w 0x1d436989728177 0x20f447280bb1146 0x31644f7867f12f2 0x2ec42e985ff0792)))))) (q (q (q (w 0x20743494075862e 0x34d2076c6ef19be 0x9344b88bef0fee 0x1cc13f86ed0caa) (w 0xab41ad80ed1146 0x19fc04a823d05ce 0x1b7c33a871d194a 0x231c2d080ef0a9a)) (q (w 0x3b63698973108a 0x136427180c31109 0x19544b88b291502 0x8f417380b304fe) (w 0x1cc5f98285012a 0x13742fa40958292 0x29b440a82b31ba2 0x2164087811d022e))) (q (q (w 0x207414c89db10a6 0x16ec04a88a319be 0x3bc2d081f901da 0x231c36f81cf0a9a) (w 0x25e441e8c6912e6 0x44377896d12ee 0x21143698497062e 0x5645d88075000e)) (w 0xc5c0eb8075000e 0x1b445d886ef0076 0x1cb405682df0136 0xee27b87290e62))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11601851311048098315624934051905319546643309322244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,138552827412532),(11,1866192151478474986872263139205125),(12,136896043286552),(14,2556434541387787902933573609886845891108347881546213138438),(15,12953264180),(18,16711688345),(20,584371778990724007074964283556),(22,8322211925),(23,990910679572848773),(27,9372085506265330950216),(28,67963434172371949241304661630266810386),(29,1148557008636526713),(30,4203851100482262428617807516965705753905504281),(31,139104865665144),(32,130868802688602808906743815),(34,104465886683271),(36,113262516691087),(37,113260906135695),(40,2040039),(42,1035927981531652233),(46,16711688264),(49,16979255381),(50,127007486189744),(51,65289927318514506325500039),(52,9731907719),(53,2040041),(54,13490004103),(55,9731907717),(56,140200685838489),(57,10268778629),(59,13490004101),(60,10268844169),(61,13490069641),(62,13490135177),(67,41209232222363979689956355765726027798),(75,127555161342088),(77,5172640911575761486768148703027264),(79,477902587829124472164515381380),(80,51177732271744540592822693277680771078),(84,117658012811350),(85,16711868569),(86,2072663),(87,9298127371192272715900),(88,87984236469290072604088974544394503104227956771877240995429926935495878803460),(91,23112760194056318130736216565605722276601895510029),(93,631418941350814072842747060358),(95,299612924271848873463508049937),(96,569512871704852527901645709457),(98,77077101647232625978974365),(100,7674714813513627435144),(101,1134990678645768225),(102,136902083575872),(103,871538200808229894984275894304),(104,6936696433976968110220),(105,477897147109524877472645136524),(109,8215217716514181441221265962614788),(115,93696104730988573517619222),(117,93091014604860055328366597),(120,257522057164249041770960535557),(122,959377234837667993),(123,968391028141875336),(124,86321663205428),(125,544758907139062834766384636038),(126,9408884434764165087365),(127,12953567392),(129,9798992004),(131,9408879935014238224577),(132,9371981942711529709673),(134,5756068781163868618805),(136,8228216245157044453509),(137,1148544912331448513),(141,2393557092557860778727296989298707),(145,136897519747136),(146,103366958029716727928135687),(149,9150409306713055330424),(150,14647106643980540108804),(152,3456780220052196516919280683034774613589639172),(154,2150158270771006118239077379776518),(155,2048751177535551448530744795930629),(156,16711123046),(157,1148524020133732499),(159,140200686092471),(160,1071986468518994096),(162,136903559970902),(166,999917878961758355),(167,42373990393913532040114601737241174069),(168,1866199586675050582168241608794132),(169,9408812373322373521543),(173,139101174481056),(174,93694961019345754533568543),(176,12953313437),(177,140202162356383),(178,4685887373722404438036),(186,140202430939295),(189,532372554574096927573369127056),(190,8560081973906408415381),(191,1022566885453503851782761398303),(192,12618104421207048380438),(195,11363739317949035880468),(204,3456784305434502404136173582022734745482526742),(205,126457260597391),(206,9408960974515407601800),(208,4739354843704339676768975846026648420474232900),(209,77078356039340435701153949),(210,347129225175291977803107748451479990010032),(211,129757942767783),(212,2194800035308558795622237726697824827693515066022105219138),(215,9408956501155772989560),(216,1035953272043544681),(217,1148538315999994006),(219,100616522317956),(220,77078356093386381552255040),(226,9298230997419579277477),(228,1148557005885464733),(229,4462669912998103529001676059066508),(230,5030515472806618623608389731000351),(232,693275137234939515924220420116),(233,71949597335563681151662643316980449305),(235,7181353014),(240,1022565072027804383796517068822),(241,139102583791737),(242,116561655562329),(243,122607224676495),(244,1032469801304868081667202785300),(245,6288274921542192701679705044205574),(247,106115154288785),(248,136903426318420),(250,11437526291494960676886),(251,389300641935232441916208542080267184160785),(254,292180448775620523464566497305),(259,83571205922840),(269,2089306088687998771623656480251911),(276,15089819494550180372486),(277,574474001738252496559116836999),(278,139101979811997),(279,548888),(283,299609902400129788198959448093),(284,614085362801569509209841533000),(285,1004417629560570000),(286,11611185285),(287,15369347237),(288,631421359829638093708589252752),(289,1071986469257322701),(290,1148548762702774461),(291,140203706212511),(292,106115557154868),(293,1026915284114505781),(297,1139516821348941998),(298,1032473428561955796015093415956),(299,12282355879),(300,11745419399),(301,15503581351),(302,12282290311),(303,15503646887),(304,215420307252143257958836592654),(305,1531271707766464537),(306,2821300177236061059605807082560269325929971720),(307,8707732500884695056524),(308,217895582830901704302031716372),(310,15637733541),(311,106115691372716),(312,6937277362911205738865713528168473),(313,15637717129),(314,12282151047),(315,127555161342116),(316,1044931881714614408),(317,106111194005528),(318,80273342496821),(319,127555161325704),(320,574473699359210129510244614277),(321,7969961830873352577159),(324,1135011021691519029),(325,12483674284),(329,4575283464424686755886),(330,307041168638452088749129244700),(331,6937198167393267421107041014636569),(332,36574359943347428240072726),(333,118210252169351),(334,1044945626281050265),(335,767558489734897465372694536219),(344,108203214755541699464142895),(345,56494340006368608151984496294695583748),(346,9408708775685725192346),(347,93696104703966975552249871),(348,1071984270166794375),(349,9408875427566454497480),(350,36574101688949639504896047),(351,19608344260406572436133050232445648910),(352,140200014872742),(353,12819341489),(354,1044947826982265005),(355,1035932929870848134),(356,136904768676041),(357,4259615216634865371870020713575019373090258988),(358,210469454010727376716709494813),(359,9408825884121792848022),(360,140204712665271),(365,16644038743),(366,7563957783479456989320),(367,14362288214),(368,140200686092463),(369,7674633752569565028492),(371,1450157),(372,968387732828315801),(374,1139538263033618577),(375,12953460881),(376,1581233),(377,1450129),(380,419245489656327940694835022079388746301444),(381,138548666179608),(382,139101174472756),(383,693273021061321341264816422917),(384,9297843628468399939605),(385,299612924825246679430783508500),(387,8523364136589280223366),(388,8458074322377402419131193340895253),(389,1785000614852978297614542898905108),(393,2039897),(394,103365100077108),(397,139654620708951),(401,1744948),(402,19608344260406572546813518523194982422),(411,8486475169635620995239),(414,574474001627504458328219648134),(416,140200685862964),(417,67132504420674355703108796331342528544),(419,841892317728807579767397588997),(420,923344037020311688),(421,106115557081140),(422,1035913686403563553),(423,11363577191111229612061),(425,76775497453693314379677870),(428,2040024),(430,6715317451105015078933),(433,299612924825278217823925477414),(435,1491011),(436,8486475169636828758150),(440,28412966823206172338888711),(441,10330505474838150430737),(442,4685855830930679390233),(444,32704756629011106798439129749810856662415872409666),(445,32946918338680239438708780),(447,37782141979262745515040793),(448,106115556941876),(449,138552693456989),(453,1148538315798208669),(454,231979223474112315930281405847726964233461099401519108),(455,299612923866020503843173031961),(456,7084410015748688412725),(457,9408974489714014150812),(458,31133566520768538924982345),(461,1031443075682607240),(463,7121298993149788815517),(469,311992928795602618697247981598),(470,15638257865),(471,136903560200265),(473,140203236450511),(477,127556302192776),(479,9408956492909435781240),(480,1900524953319499691610939207660619462489658291267838197764),(481,77077212197062438848536726),(482,106388940528352774167199761),(483,1139523418150256797),(484,140202430881951),(487,1144019320927789214),(489,487342837856180271870484514779995818287136),(490,110514207752337),(492,1148524019664003225),(493,139101174235295),(494,7084301905715446415414),(496,933437318650973686755303530521),(500,118761685328007),(501,9150625498189014171735),(502,127005875372168),(503,66498779238544706290983045),(504,13909115278344661147684),(505,127006345191574),(507,41875306563660186384896360287744491558),(508,107599010100150317097787465),(512,15385039471619370197012),(513,31133566511757490439618580),(514,9298122851647712862233),(516,107599010100150317097590829),(520,14499438108649850052614),(521,66498890031626076663390340),(528,138552828133500),(531,103367511432038939214684179),(532,1135026966690889852),(533,1071983719337238694),(535,4706083593995028985776417889378436),(536,631419546182676780979045540016),(537,1148545463832207567),(538,110513871945864),(539,1044961019242528904),(540,1035941177416278150),(541,1035945575865442438),(544,1393940871747597611258390568339597038463475737),(545,1004404982089474194),(546,51177306289149382257757807293560307716),(547,139104864895076),(548,108313439338637),(549,2039860),(552,1148538315932745878),(553,8523538517),(556,5030515478852723785504544193970192),(558,1144040760800501925),(561,7932924201697455186054),(562,9408884439710826864805),(563,5131982004394177601498118087737497),(570,2048741269480695421768562722938885),(572,139101174210713),(573,140200686100637),(575,2393542229418190921537392270819348),(576,15053020595190753755202),(580,140204712665277),(583,1032473428561973812063675949092),(586,13208413748962578186278),(588,3791507817615294528876961932182582484810276884),(590,9408663684156731105303),(597,130857454641328),(601,7969961819875954598024),(607,9335047910077265846336),(614,1148536666665394383),(615,7379400237759766896661),(616,140203571937455),(617,9408875425917187055816),(619,309510701561285926423820967958),(623,1148557006959354013),(626,869291495843684413),(635,2072628),(636,136352864346199),(641,1876020),(645,20771378191899166632398626289141383188),(652,8458230301613315836432163663282228),(654,12618126937555850543126),(655,1906764406486890619787100750528520),(658,8322187316),(664,138546787024920),(671,138552693219412),(674,1117010368754556953),(676,869298640253255708),(680,106113543577652),(688,977398225181523992),(702,954848892909838389),(703,125907840344240),(704,999917329071923353),(711,17046683737),(717,102763306808175503287689289),(723,702645110458195989),(728,93090424327065744735379485),(732,1135029716476592284),(742,103367511418528140332621849),(749,693273021061321341265084882961),(752,103366958029716727928627222),(754,1144036915731349662),(757,5030582340612753309935096401281144),(758,299617156656046268773577433113),(764,1148536116775346377),(767,140203706245335),(768,1035934029919518903),(772,14362001472),(773,1144041864137384101),(777,8376895164849698054275101964558358),(779,846773497438150681),(780,968374535534575763),(781,108202919607636518232317959),(784,37782178881757542298656793),(785,64382863906313925882445969),(786,84628054252200188107210757),(789,954848893110493205),(797,36573843362456871457030164),(798,6937198167393267421107041015103510),(800,1908967),(802,38386641647448567822098452),(806,1908965),(808,13134568225872584286281),(810,1908937),(811,1135023666544484406),(813,62645041573335752944782998421450973209),(814,121510263644316),(816,14647097636781151133702),(817,8486204891529061244949),(822,1639378441399271468),(829,124825428261900238379884582),(830,1785062513063979080228054243680278),(832,85838935588831610712334356),(833,62645041573335752944782996772183531545),(835,1648386740299874350),(837,940906369503238031822543355964),(843,886468435123296014099766763527),(844,1144045712428351662),(847,11611185204),(849,10268778631),(850,15503515783),(854,9408902454662783434928),(858,136347764326487),(859,1906764406486374106452736260382740),(861,15975416329177034686484),(862,9371648620261259255829),(865,15369281588),(867,16711753881),(878,139653412757623),(882,9150553418602596302968),(886,96768164659336),(890,140203706032300),(892,13872496536165005320245),(924,136904768675993),(925,1787965337157812228),(927,1823994134176776196),(928,1842008532686258180),(929,9924825742699498405954),(932,3547445),(933,8412417914134711410709),(935,1751958533056086060),(942,3481873),(943,13134550211474074664996),(944,1769972931565568044),(945,37480722203628425615786028),(950,3514649),(951,3547417),(954,93091014645394101443600404),(956,3416349),(958,3514653),(959,3547421),(960,3383583),(963,3547423),(968,2068969206700267029874852973559812),(969,15089733919008555704326),(971,1783483730447679532),(972,14942340130748496445506),(973,1819512527466643500),(975,15385134061506068627506),(981,3449141),(984,1117012568181407864),(985,299612924825390811113144623135),(990,3547447),(991,4706083592785844875715963922743428),(993,1148545462221480112),(995,77077581316609641717039261),(997,3547457),(998,118209782268057),(1000,102762421305909871135760404),(1002,139102986404013),(1006,3449161),(1007,3481929),(1008,2941257),(1010,9335043399329604952221),(1012,37056632180424777868648959363538632844),(1013,869298094457880748),(1016,767558489734897463723427094553),(1034,3514721),(1038,1116998264529788953),(1039,3514711),(1041,3481957),(1044,3383655),(1053,8191345273908451582099),(1054,8486529200182671515712),(1058,1148557006959206557),(1066,139101174472878),(1074,14647012049144898576388),(1075,3416445),(1076,9371981927318366920809),(1077,869299194304897169),(1080,3383679),(1081,1148524020133838998),(1085,86871888756769),(1086,901327947572963502295234478148),(1087,4219177001118470015299023543566472),(1088,106690950590786954982760477),(1089,106691540967680800759291942),(1092,1139516820409344160),(1099,76471679385118692879810695),(1101,84627943571747291191779350),(1106,9150287705672744869909),(1119,3136252768093556908040),(1124,12818784323),(1134,12101532526851450413073),(1152,77078171553884201188122744),(1155,2454389457624683023001919437324308),(1157,139654956302436),(1159,17047683264),(1161,15053020596840490975298),(1162,139654889177153),(1163,869299193499558033),(1181,14647043593583743614985),(1182,9408839382274747580574),(1186,1139547059529613432),(1187,8560262144832491298952),(1195,9371972920119111884869),(1202,106115154411670),(1207,9371972920119112179817),(1214,2454429081983027260147209089753119),(1223,9298185943824139755625),(1224,9372085510109796442217),(1225,2454443940286366640565195148410902),(1226,586853704731496090487578239174),(1227,9150485859658302169097),(1229,864796144030818462),(1231,1116972980930379896),(1233,140202162528415),(1249,140203705950380),(1261,2454463747326441660198998019047432),(1265,1207024624592855044),(1266,9371765728147973546037),(1271,9408866420359413891126),(1273,9408839382274545287198),(1275,17281748995341499459411999600389832712),(1279,116561655308377),(1285,140200686117036),(1286,3416421),(1287,3210048751587784073224),(1288,1540278906014392345),(1289,11363577188362450542617),(1290,113945612425733335698677830),(1291,3383639),(1293,3383607),(1294,1531273906991308868),(1296,2393542236369772647757286555721750),(1298,30225580658762184805892100),(1302,140201625657503),(1304,93694961032856553415680031),(1305,31133234447846165530722324),(1306,1148536116774953113),(1307,93091900048575593386844185),(1313,108203214782563847118823494),(1315,977347095474798616),(1319,15053466460350761779266),(1322,106115624304794),(1324,140202632290463),(1326,1144052852273684565),(1327,36572293687334791633207316),(1328,17114652862),(1329,140203236270263),(1330,9371648634557662142485),(1332,140203236565127),(1334,3416405),(1337,11363739315200122454036),(1338,1866130252360779871084523250941964),(1339,7084117225690567483415),(1342,2793757),(1350,7969952819276588228756),(1351,8486502191785355886792),(1356,139104864895060),(1357,16979525716),(1359,262470492037476332793191841836),(1360,139102986444973),(1363,968384434159108228),(1366,1148524019664019609),(1370,20106967018098210707647580517844549649),(1373,3416373),(1374,139101979771037),(1376,2793781),(1381,2454463747326330979734555761754132),(1383,1866199586675567090989660689842196),(1385,3514709),(1386,1134990675222896664),(1390,138555109138552),(1393,136354877857879),(1394,874013476276339404279480786949),(1397,136353669652505),(1405,1135023667752697945),(1408,7969714102104837128325),(1409,118210453495967),(1410,9298194951023394496617),(1413,11363464596172743024676),(1415,138552692867137),(1417,103064763441275221303656456),(1419,1139531116677685405),(1421,12544182333624451244061),(1422,139100905914525),(1427,232759326963731764562383650841),(1428,8412616123095850721344),(1429,136903425753172),(1431,1032474637598514405937420337157),(1432,3514697),(1434,8117414155484147056661),(1436,8486529181490973843486),(1437,106114684543133),(1438,124523196739434889154707524),(1439,102762421323925919114084425),(1442,106115489980583),(1443,933434598162037657476048125972),(1444,69521167687169556727668870),(1446,812120101642945080629511397444),(1447,9298194966416557285481),(1448,59489605733910268203474826212166672452),(1449,11363577185613537116185),(1450,14610298737421724516418),(1452,2190757759251544668352068463411268),(1456,314463369482712331315556114457),(1457,17281748995341499459303909360840900616),(1461,139653278539876),(1462,309520676601407950744499437588),(1463,12544200349672429223955),(1465,549710364511243523566135820422),(1467,869299194304913553),(1469,1040437078246555702),(1470,84627943571747291124670486),(1474,959367336615452819),(1478,139650862653504),(1480,1010191111469124477347149619227),(1483,1148524020469334161),(1485,2150128559605231334346751075393563),(1487,9150553435095270719608),(1488,292182262422707962826025254932),(1492,140200686051463),(1493,106115557081245),(1496,17114521807),(1505,139646433435732),(1506,9371914363979785339006),(1507,972894623742074901),(1511,7047444454062500708488),(1512,12752183319),(1513,139101174423712),(1514,108203214755541699262930991),(1516,113643491687322915667615769),(1518,9371950412572308520990),(1520,16979525732),(1526,1044947826982125741),(1527,108203214782563847118823462),(1529,140200014872726),(1531,1148537216421077175),(1534,127555160875089),(1537,127558852403366),(1538,17114579007),(1541,1148539962448511135),(1543,9298185943824139460677),(1545,1866199586675050582155596822396948),(1546,1866199586675050582155596822380552),(1550,1032468592268291441402105470996),(1551,14647012062339038109700),(1555,1144034165945630846),(1557,999917328065110169),(1558,869299739899117598),(1559,693273021504043187489376247827),(1561,9408956488510650957944),(1562,15287907014040200980392813865637978132),(1563,106115489833105),(1564,11363464595622852763668),(1565,1148536666665377993),(1566,9150589481488032718968),(1568,2576128490155799620174094440783916),(1574,9408708775685859303581),(1576,1040453574143418569),(1579,17114652894),(1580,140202632290487),(1581,9298127387684947132540),(1586,2454463747326441660198998019063816),(1587,140202162446495),(1589,9298163434072474353694),(1590,1148545463832150192),(1591,13134568226422474448964),(1594,76473118285205137123434641),(1601,108312969494662),(1602,139653412790374),(1604,1040449725718405270),(1606,1148545463832068262),(1608,16913006713),(1609,77078319127825790715002910),(1610,9298127393180827484190),(1616,1004424227301474462),(1617,139650191532151),(1618,140202632208556),(1619,1480779323962796200050553404915721),(1623,140202632290476),(1627,139654620749944),(1628,12987449131896866013216),(1629,140203236270257),(1630,1117012568382709880),(1631,1144052854421422175),(1633,140202632143007),(1634,77078319204407881946759340),(1637,15348114458274760884256),(1640,70125667467949770584162437),(1645,17114194079),(1646,136352864346137),(1647,113643491687322916674248729),(1649,93695551342177711003418671),(1651,28317776302989068642133190450579977017154502541316),(1655,140203236335814),(1664,1044961021591658672),(1674,1121523864927010968),(1690,12544240884268099248148),(1691,17047715961),(1693,3136252768093556908054),(1695,17114341551),(1699,1531270607113789465),(1702,140202632265903),(1705,693273020434118519865450110998),(1707,136353804632183),(1709,1139540462862344349),(1712,1062977069167222960),(1717,103367511432038389324652566),(1719,93696104730988573517668377),(1726,122060287959175),(1729,972895730300936327),(1735,107598235323386772274618404),(1737,8486529194685113376822),(1743,1116971880478416921),(1752,136899399221272),(1753,16711868617),(1755,7563957791726800871560),(1762,1135017066924834897),(1766,136904768659609),(1768,21763099804354644795244548),(1773,262470492037476332790507159556),(1787,11437373172956055117849),(1802,7969961814378463568008),(1821,1148524020133920928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721343 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c3208b7b0c4d 0x190412140758d12 0x25633a83910e22 0x266c04a85b50371) (w 0x1a241238a6100ea 0x504388407589ee 0x19d403a84891976 0x1a242ff800700eb)) (q (w 0x2ec4394809b0076 0x1cc439680ad05be 0x17fc03a800a8077 0x133a03acbb10d12) (w 0x1be431d8853091e 0xd742018958812b 0x18ea04ac09512c2 0x25604a89ef0e96))) (q (q (w 0x26f43718a150df1 0x106404a895b137e 0x27fc52a81a50e36 0x4fc33f862f0caa) (w 0xbac11886af0d66 0x12a425b82b504ce 0x8b438881ad0b2a 0x121c369867509ee)) (q (w 0x34fc4d186d10dde 0x8c4376409b8912 0x1d2435180a10167 0x216c126824f1156) (w 0x18c43798363071e 0x233437182f7066a 0x26fc4e089bd11da 0x34d2076c03312b6)))) (q (q (q (w 0x2a9c52189af0cc6 0xc7c08a84510832 0x21443de8a6d1052 0x1b8c37c885b10a6) (w 0x30d2087c33505ee 0x159c33188b1069a 0x43c0d88b390c62 0xf4a087c535066a)) (q (w 0x205411a82b30b92 0x21645a38a6d1052 0x1b7c379885310a2 0x2cc04a41178bee) (w 0x53c5538053008e 0xd7446281f9022e 0x75c6c98961185a 0xcc0018009021e))) (q (q (w 0x316424489a300ea 0x13dc1cb85ff0cfe 0x35f429a82eb0e42 0x32bc55085af0b2a) (w 0x14c059410f8ba6 0x159c22881b1012a 0x30d445781470d46 0x1d2c468833503f2)) (q (w 0x3b408788f113de 0xe5c62c89a300ea 0x13dc6be853505d6 0x16ac2d785950e42) (w 0x23242e98caf1542 0x26c00585d30e42 0x1d40048bb10e52 0x2b416f86d10076))))) (q (q (q (q (w 0x55c19640958e62 0x2404dc95307ba 0x2ca463740b38006 0x134424b84e90cda) (w 0x20dc0d18b1d0016 0x16c41198661118e 0x1d245068b0b030e 0xcd437c885b10a6)) (q (w 0x1c441ad80b3062e 0x25e441e896d0066 0x15345d8897700ea 0x24f41ab85928167) (w 0x2c2e98721194a 0x2cc33b867502c6 0x2f5415f40b39762 0xadc15e82b1049e))) (q (q (w 0x2dbc1af873b0f2e 0x1ef453681e91052 0x216c42988510466 0xcd437c863b01e2) (w 0x3bc2fb86df05ee 0x12fc463809b01db 0x242a680b30b2a 0x25ec4b680330006)) (q (w 0x25dc03a8979107a 0x25cc27b8bb10da2 0xb7c01d80950da6 0xee3968731015a) (w 0xa543b48abb14e5 0xc2c44d83a1074a 0xc040ff811f186a 0x25a417b83d91172)))) (q (q (q (w 0x15344f8813f05e2 0x10844d188f9036a 0x4fc4b4407589fa 0x1d603a8335012b) (w 0x22e418083030129 0x10844d188f90a9a 0x1d42f983d909fa 0x1d63968c910e62)) (q (w 0x1ef44ef8c0f0039 0x214c3268655049e 0xc0c379899310b6 0x7fc4b48339023e) (w 0x1b7c03a85311752 0x18bc33f868913d2 0x27c44d086b30d5e 0x268c47c854d0066))) (q (q (w 0x1cb464884fd0842 0x25a419c80be803b 0x2c1403a85311752 0x13f421089a311f2) (w 0x26e39689b71922 0x26c34486410d55 0x7427484eb1126 0x51c2bd40b38e5a)) (q (w 0x176426684e70a66 0x17fc357800b0992 0x15ec03a801e821f 0x35f43448c91160a) (w 0x43c347800b0ba6 0x13f421080b30dde 0x25a03ac72d0076 0x1d4167846b009e)))))) (q (q (q (q (q (w 0x2c35085d31afa 0x2cc087868f003a 0xec27e84210dde 0x19cc3df401d8e5a) (w 0x174c2288caf0086 0x240018aa70016 0x11c203ac69d0d36 0x1a7403a84b100da)) (q (w 0x10840018aa70d36 0x12aa03ac00909fa 0x2ce2ff800b0caa 0x1d627e842100ea) (w 0x2a087c72d1922 0x45e34481130bfe 0x324404d8c371125 0x19e437a409b8e5a))) (q (q (w 0x26c34485ff0016 0x13f42108c91021e 0x108400e8bb10e5a 0xbc4396803b09fa) (w 0x324423d803b1922 0xedc14d401d8076 0x38c1818c948137 0x1534298834b0c2e)) (q (w 0x43e46c84fd0842 0xdac08ec3fd1449 0x29b40f4850d16de 0x1be419a863b10a6) (w 0x34fc08780ef01da 0x27c44d089e9160a 0x23641c1854d0066 0x26c4b482f1136e)))) (q (q (q (w 0x189a087c4fd0842 0x43c34486410d4a 0x19fc5a783f6821f 0x25c35586c3049a) (w 0x14c419c807504fe 0x26c4b4806d0a9a 0xbc43e1811713d2 0x1d627e84210caa)) (q (w 0x9e4005804f08a1 0x18ec4ef82310afe 0xcc4f889a101da 0x13f42108003154e) (w 0x19543e1806d0012 0x13c21b403381de 0x2c2e98451195e 0x1d40198b4f0afe))) (q (q (w 0x1f0c4b4811713d2 0xbc432a806d0136 0xe0c46c810f154e 0x13f42a68421003a) (w 0xec648872d0e52 0x20fa00ec0030012 0x2cc3438609025a 0x125433f82bd098e)) (q (w 0x25c12683f703ea 0x1ef43a4882901d6 0xcd437c885b10a2 0x1f0c03689a105ee) (w 0x277c31882f10caa 0x195412e83ba8067 0xa0c16f407580da 0x14d42ad85411172))))) (q (q (q (q (w 0x1fc2059cc910e5a 0x313404b88f9049a 0xf643e387bd1172 0xcc37c88d910b6) (w 0x1b432a82f10c62 0xcd417b86e313be 0xae2019c07512d2 0x360a075c6550d12)) (q (w 0x3c04b8aa70abe 0x1b407589e90066 0xc00486d70caa 0x47c45c403385e2) (w 0x7d4299856318d6 0x13c12c8053066e 0x31aa075c969049a 0x22e44498533017e))) (q (q (w 0x1a8c02380690086 0x216c3de80eb012e 0x26c4b483350df2 0x5fa021c6350c22) (w 0x25c47c824d0b8a 0x1a0c10386a3155a 0x3ae19a86f910a2 0xedc12e8045012d)) (q (w 0x182420f80eb12d2 0x10e31a89c70086 0x35bc449839710d5 0x236462688f9017e) (w 0x18ec58580e106b6 0x1bcc42d87490f7a 0x149205fc6350dbe 0xcc4db82f10086)))) (q (q (q (w 0x1cc464889c70166 0x4c2021c72d0e52 0x2fc06c83a10466 0x1b7c4f889a11ade) (w 0x1494075c11f0672 0x319400a885b0f7a 0x7fc08f83030de6 0x18d436f82f10672)) (q (w 0x22e42b18282802b 0x271c04d8969002a 0x1bb4151824a802b 0xedc09f825d008a) (w 0x107c2e2897d12d2 0xc00a8609001e 0xcc4db863505e2 0x224a00ac9df138e))) (q (q (w 0x86420280e1156a 0xf9445c88d903e6 0xef45568161001e 0x193400a88f9192a) (w 0xbc436f86350086 0x271c0598033136e 0x1cb439487311922 0xa940238278801f)) (q (w 0x1a9466286ab191a 0x27a43448a690c82 0x324439682f1001e 0x10a2007c03b003a) (w 0x5634481130bfe 0x10a43e1857b0999 0x190463685ff0956 0x7621082f10d12))))))) (q (q (q (q (q (q (w 0xce34784cd0d61 0x351c66f854907bd 0x20945068ad310a6 0x277c6078a0b0ca2) (w 0xbc433286710cf2 0x10e4db86df0ab6 0x9ac505869f04ed 0xbc41a5813f07be)) (q (w 0x3a419f89da808b 0x224c0658061008a 0x1a4402186b309d6 0x134c01984290956) (w 0xbc44db8b050af6 0x27a436f84210ab6 0x1bbc0af84fd003a 0x25a462d89648067))) (q (q (w 0x12c40ff83030222 0x58c65786b311f2 0x15fc5f684e9169e 0x2882023c55b05e2) (w 0x25a41cb81ff023e 0x174c62c8721192a 0x10a204dc4fd0842 0x156c074809b008e)) (q (w 0x27a436f84fd0842 0x10a2023c2f10f86 0x11434885ff0956 0xbc401987c3008e) (w 0x57c27e801d0842 0xce404a40338dde 0x21646a386f30a92 0x156c3ed8b3114da)))) (q (q (q (w 0x252022c9e90dbe 0x38c34883030696 0x13ac47c88d90d5e 0x23744498551043e) (w 0x2ec42148043008a 0x156c178834103e6 0x108426989b713d2 0xd6c04a404389fa)) (q (w 0xcfc66f85ed007a 0x303c4db857b0086 0x18bc326865513be 0x744f486df0066) (w 0x156c0af86ef09fa 0x7fc0758302803b 0x1b7c5ec885b0f7a 0x156c19f80bf046a))) (q (q (w 0x1ca432d82df1926 0x2f6419f855b1922 0xce36f872d136e 0xca201ecbd10531) (w 0xf446c404384ae 0xedc021813f1756 0x27a436f803312d2 0x1934320865513be)) (q (w 0x3244178872d0c5e 0x11636b8b4e8067 0x2eac36f88d9007a 0x298c09f804313d2) (w 0x324c16f403d876e 0x1cb43948127023e 0x1b5c3e340479922 0x7cc48380e111b2))))) (q (q (q (q (w 0x2561ef83e506b6 0x25c13f8465058d 0x7fc3b6816f00ae 0xef407388f90f76) (w 0xbc404a83971416 0x25a4371833f0ab6 0xf44b48047007a 0x3c00e89c70066)) (q (w 0x1cb401d87291922 0x1cb4394801d0a4a 0x7601d8c91001e 0x902019c28905c1) (w 0x1aac32a827301ee 0x8841ef8aad0e36 0x14b201ec2f107ce 0x282023c563015e))) (q (q (w 0x1ed405280a31576 0x11c3048a3104c2 0xa9411e8103007a 0x7e44f889a10462) (w 0xf6446c8aad11f2 0x8844498a0b072e 0xedc4b4833507ce 0x11201ec2f107be)) (q (w 0x23e42a087b318ae 0x1904163409592d2 0x11c03980fd0dda 0xbc4556809505be) (w 0x32441db83970e5a 0xab425686ae808f 0x195411d40958cf2 0x263a04dc6ab0d5e)))) (q (q (q (w 0x8ea050c62f053a 0x2ce13f86b100fa 0x5dc3d9836905bd 0x26dc37685570306) (w 0x2cc3208655058e 0x25404d86730142 0x25a401e80470e36 0x8841cb83b71416)) (q (w 0x3c39883e707be 0x22e455688f904f6 0x1cb464882f1003a 0x2bc1b4403d8076) (w 0x116c20f82df0ac6 0x25a437c88591662 0x1e40818dc50276 0x27a4648805700e6))) (q (q (w 0x11e39689b70aae 0x107c1fa867b1679 0x182408280310b8a 0x245c5a481031b8a) (w 0x93413583b70276 0x26dc2ab80470dda 0x18bc320865513d2 0xcc55688f90e62)) (q (w 0x324439682f107b2 0x1a2402280468063 0xc413f86ab00fa 0xbc439682a9054e) (w 0x35408140959922 0x9fc0be807302ee 0x14440bc8bf28137 0x264376810504d6)))))) (q (q (q (q (q (w 0x11c04e8449096e 0x18bc32086550062 0xf941aa82210136 0xcc04a8a0b0516) (w 0xc664882f107b2 0x25a419a83f10df1 0x9b44db82c10aae 0x256118862f0caa)) (q (w 0x5e40b98ca10a21 0x270c5f98c830d1e 0x4ec5318b49195e 0x25a04cc2f1155a) (w 0xf9404c804704d6 0x2984022835b012a 0x282c17883d90066 0x9ec45c80310546))) (q (q (w 0x324401e800f003a 0x3f2022c72d0076 0x92c01789470b72 0x11436b856d00fa) (w 0xd6c01882a3012a 0x22e41ec800f007a 0x1cb400e827b05e2 0xe6a017c03b1922)) (q (w 0x37145a7807d0ace 0x220442985f50de6 0x25a436f833503d2 0x8840bd89e90852) (w 0x16ec2e985d906b6 0x32bc1ef83e514c2 0x2ab447c81f91416 0xf6446c80ef0a9a)))) (q (q (q (w 0x2ec135403185e2 0x545f680970852 0xbc432a807d0f86 0x1bb4118863a802b) (w 0xf61db82c712d2 0x303c39085bb046d 0x88413f8dc50c9a 0xf41ef83e50546)) (q (w 0x153455688f903f2 0x5458288d901de 0xf617883d90066 0x29b43268d3513bd) (w 0x1be4118885304ee 0x4ec4b4826b0c76 0x2c1401e80730206 0x26dc46c80ef0a9a))) (q (q (w 0xbc41ec8033002a 0x17fc1d98428802b 0x5434486410956 0x271c21083830062) (w 0x9ec45c83d9005e 0x324400782f1003a 0xf3a007c72d0076 0xe1c1f383df042e)) (q (w 0x25bc118829c802b 0x7619a836314be 0x25c13b80730495 0x1bca00ec01d049a) (w 0x96c429842b12de 0xd6c42a81e90d1a 0x1b4400e839707be 0x236c2c786bd0b42))))) (q (q (q (q (w 0xcd4651864108f2 0xbc400a801f12d6 0xbe36989c8803b 0x741f686a3060d) (w 0x119a00ec2f1005e 0x95c42a896508ba 0x10f4196814908f2 0x242a018c0370292)) (q (w 0x1be44298a6d1a6a 0xee2c788691372 0x42433781a706a5 0x25c13f82310c76) (w 0x168401d865500fa 0xbc400f858f0d7a 0x25ac017847911b6 0x236a00ec01d0062))) (q (q (w 0xbe1ad83890b62 0x1cc44c1801d03c5 0x760078d370e52 0x2f0a018c9651945) (w 0x300a01dc729001e 0x358201ec64104b6 0x1b444ab40458caa 0x34d45b540479826)) (q (w 0x337c4298a6d0da2 0xcfc02381150062 0x824532858f09ee 0x236c2d0801d1176) (w 0x1144c889b9045a 0x34dc01d867505e2 0x1ca400787311306 0x1abc32086988063)))) (q (q (q (w 0xa1455084a90d66 0x1cc44c182f10062 0x34dc33a84830e52 0x2f541d54031801e) (w 0x15c13c824d06c6 0x31d444a820f13b6 0x260c17889f511f6 0x19544288829067e)) (q (w 0x337c42d8749030e 0x11e2c7863b0462 0x8cc02381ff0605 0xdc4b5863b005e) (w 0xcfc2fb89831372 0x337c42d874901d2 0x128c0d4402f8b1e 0xfec69a865109e6))) (q (q (w 0x20a4598802f0fa2 0x214442c8a6d141a 0x163c0748cdf10a6 0x2dac08484f7134a) (w 0x1cb44f586dd0da2 0xec00e88bb1a6e 0xbe3948731001e 0x118c1328bc5112d)) (q (w 0x9dc02b81f30046 0xbc412f83ed17a6 0x128c33640238c82 0x2c469a8605106a) (w 0x1ef43b78a6d141a 0x214c1f08233046a 0x1be431d85ed10b6 0x8c4b58ca305ee)))))))) (q (q (q (q (q (q (q (w 0x260c2c783fb0c6e 0x3a419f89f5134a 0x16543328d5a8047 0x351c286860511b6) (w 0x175429940478b1e 0xc0c56588fb022a 0xfd41ea8895041e 0xf845368a0d008e)) (q (w 0xcfc2c786f910a6 0x2f74299404781d2 0x66204ac115023e 0x286c53986031a8e) (w 0x1da43b38abb14da 0x3a419f889b0cfa 0x2c5c47d409985ee 0x26410481ff11b6))) (q (q (w 0x328c6138047012a 0xdc032842d12d6 0x2dac27b80231372 0xc4178802f0da2) (w 0x78c00e88bb0076 0x163c4c18d3713ea 0x1cb43988729001e 0x763ea8ca4801f)) (q (w 0x65c00d874313c5 0x40a00dc1bb037a 0x1e006800b000e 0x23e2005c36f0b61) (w 0x9f2006c9fd16c2 0x9fa011c6a300e6 0x6da017c2a1054a 0xe2018c32d047a)))) (q (q (q (w 0x6a201bc0df0a02 0x20ec5b9403b943a 0x11e24684870872 0x1965f9803104fd) (w 0xedc09f80431755 0x1ce10e8b008087 0x2ec40d184df000d 0x50c0d98006812b)) (q (w 0x7204cc56705d2 0x72400385d30b5e 0x22e200ecbb1108a 0x9fa04dc8f903fe) (w 0x1a04ec2ef00f6 0xbc43e1857f0862 0x47c5be40a18caa 0x5d45f68006815f))) (q (q (w 0x2c63e183bd02c6 0x1f409d814900c9 0x13b42eb822280cb 0x353425586b1000e) (w 0xd041a583930d22 0xe0417e801f0f86 0x17fc21980068167 0x1a2432084ab0d12)) (q (w 0xedc48b40bb85e2 0x32e0308ca6817f 0x1bc0e3819f04f9 0x36dc2d9808f00d2) (w 0x1904356408f85e6 0x195403e894681ab 0x104c07d810c81c7 0x11b411580770952))))) (q (q (q (q (w 0x157c2168c8908e6 0x193468040e7880e 0x3b612f87cc81d7 0x215207bc21707b5) (w 0x19344ee40fb84ae 0x20ac41181a881fb 0xc3460e87ad0fb6 0x1f8430d410987f6)) (q (w 0x210c3438229006e 0x16742cb89130f32 0x7741a88292806f 0x1f2c3c3879f07ae) (w 0x11545ac87e30fb6 0x13fc01b841d014e 0x17dc1ce88910212 0x279c47b84eb0dd6))) (q (q (w 0xabc01e8cdb09a2 0x19d455e835b163a 0x26d417b833107f6 0x68c4b389dd0f62) (w 0x743688bb1012a 0x1b244f6899d121e 0x17bc2f385f30be2 0x165c37f83d10e56)) (q (w 0x1a344f340378b3a 0x2af43198b1d048a 0x1ec44da803d8cea 0x2ec404a81a313ba) (w 0x18bc487801d0da2 0x277401e87b08213 0x18bc3688bb10346 0xdc1e88108807b)))) (q (q (q (w 0xde3648a990d92 0x2a62084c3d1121d 0xdc086c8d70b42 0x2a343d840378d92) (w 0x240461d80c50bd6 0x1cbc4fc410f8abe 0x2d5208bc0370223 0x5c422a893b083a)) (q (w 0x4b63b487db185e 0x1074432893b16c5 0x13d443e8763106e 0xd1c3ba85090ca2) (w 0x4b455d8a6d141a 0x319c31988f90be2 0x268436589df181e 0x26dc02889e913e2))) (q (q (w 0x16742cb8afb13fa 0x84436689c701d2 0x10745ac412d8676 0x20dc5aa866d09b6) (w 0x303c2fb8475183e 0x26dc4f889a113be 0xa4307413185ee 0xa61738673047e)) (q (w 0x18cc0988c051441 0x1ac1ad802913be 0x1bac19d8211136e 0x271c57d805113d2) (w 0x1cfc1a14029851a 0x338c0b8805f0196 0x46450d876d0f92 0xc2c3d387af1576)))))) (q (q (q (q (q (w 0x58c14680291426 0x86c0fe88f918d6 0x4b432b82f70dd6 0x268407482110676) (w 0x26dc02889e913e2 0x16742cb8afb13fa 0x22e2014c6cd138e 0x1cac03580290e72)) (q (w 0x45c035872f0592 0x7404a4029806e 0x25616982cc806f 0x25cc065c59f1301) (w 0x219441b887c822f 0x9540b48509046a 0x1f6c3b78a6d141a 0x224c03088dd0fc6))) (q (q (w 0x18cc006896903de 0x277c607809b11f2 0xc0445c89a113d2 0xe0c2ce859f02c2) (w 0x1b2c29f805d00a2 0x14d42b286c9022e 0x1c4c01486cd06b2 0x27a42cf89be801b)) (q (w 0x4c656a88aa825b 0x272208bc6cd022d 0x108c09a414194ba 0x47c47c4135883a) (w 0x1bac0f88a210b3e 0xf9c32b839703e6 0x14d43e3813f07be 0xd6417886cb02c2)))) (q (q (q (w 0x144096838300d6 0x45e08b86cd0282 0x1b2408b86cd0261 0xf8a006c00d0052) (w 0xe243f282150772 0xdd43f58966822f 0xe24178811711ee 0x235c45b85951542)) (q (w 0x25fc36989c50b42 0x32ba08bc029001a 0x27ec550822d077e 0x27142d088d7022e) (w 0xa44bf85950da6 0x3456e8117801a 0xddc22181c6825b 0x1410f83ef0112))) (q (q (w 0x11c0e540898216 0xa1c1c28093027e 0x1405d89a3195e 0x4d413440058006) (w 0x47c38484e313ee 0x34fc5d5813f12ce 0x140448891132e 0x168c4ce89ed0216)) (q (w 0x23dc0ff8cdd0b32 0x277431988b71346 0x235c08789b50dae 0x27e42cf89c50b4a) (w 0x2ec4f38595022e 0xa44bf812d13f6 0xe9454f4005801a 0x1e4c134847f06c2))))) (q (q (q (q (w 0x1142023c11f0902 0x21ac22c87b10092 0x265c10f83490182 0x10744fb805700c2) (w 0x86c02384bd09b6 0x259c17b811f0dd6 0x27b41468385027e 0x33744da82f1133a)) (q (w 0x23dc0ff80bb13ce 0xdb413440499346 0x47c24080470f26 0x15c1a48996808f) (w 0x107426d89f680c3 0x47c375821b008e 0x2fca044c1ff05ee 0x1840448967173e))) (q (q (w 0x140248caf077e 0x16642d1899d13da 0x268c47b88b719ba 0x26d436b89dd0c66) (w 0x27142d288d7021e 0x165408b89f90b3e 0x4b44fd80bb13ce 0x16006802912fe)) (q (w 0x14199804312cd 0x235c45b802912fe 0x27ec08b89f90b4a 0x432002c00d025a) (w 0x25fc00289f908f2 0x4f4011400d8052 0x874002818f0312 0x271446b85610202)))) (q (q (q (w 0x144c006859f0b4a 0xa44bf800502be 0x5aa002c0050156 0x2064572876f0002) (w 0x153c19980e10412 0x339c0108b52801b 0x13d41b58abb1436 0x30f42ea80e68053)) (q (w 0xb8a024cc51075a 0x8641ad88550d02 0x1364271889116ee 0x1c5c3bc88190bea) (w 0x5ac23f87690ede 0x191447b83330412 0x17c45f408981c2 0xe5c044409387fa))) (q (q (w 0x144c049800108fe 0x8244ce89ed000a 0xa2044c33301c2 0x1da43b383a3074e) (w 0x5ac23f830b159e 0xbdc07082091a76 0x111a014c6eb0666 0x27140148001026e)) (q (w 0x27b400285130da6 0x2b3a049c8d7133a 0xe841b58a1b071a 0x19f43b38137074a) (w 0x354c4ee89c508fe 0x23dc36886d3023e 0x1404989fb1346 0x384104899d13da))))))) (q (q (q (q (q (q (w 0x1bac19982f711ae 0x86402289968127 0x6443d881ed0cf2 0xef4516816302ea) (w 0x23dc0b881bb0bba 0x45408f876d0efa 0x28dc18589fb0f5e 0x24c4fc836f0e4e)) (q (w 0x38410482f1000a 0x11619982f711ae 0x4c67380831ba1 0x9441d0819302ce) (w 0x6ec0de811f049e 0x1df447b87f11ade 0x1ebc0588a1b0eda 0x1c9c51b89fb0f4e))) (q (q (w 0x195436989f906de 0x11466e855915d6 0x1417b83330dd6 0x824178899d13da) (w 0xf7a009c8d701c2 0xed4022c32701f6 0x1794547409382aa 0x2c61378aa10cba)) (q (w 0x1934118840313b9 0x95c03780970dda 0xf7c0228855173e 0x279c4da857b0162) (w 0x24c11186d3138a 0x94a058cbd305e2 0xeec176825704de 0xbc432a84ed00f6)))) (q (q (q (w 0x1ec16880b080f7 0xbc45e980930446 0x13ac04580c280f7 0x3164045c3bf03ce) (w 0x88c1958b9f00de 0x27ec71d83b70066 0x27e41788b030e4e 0x279c009896700f6)) (q (w 0x1445b88d701c2 0x1b4c04489c48027 0x259c37389b519ba 0x2ec4fd82f10126) (w 0x310426e889080df 0xdac27983d50bea 0x2b3c1fa83ff0e2e 0x469d847f0cfa))) (q (q (w 0x1b4400689dd026e 0x10b402489c515d6 0xbdc19986e700de 0x14289809312ce) (w 0x824178899d13da 0x27ec45b88d701c2 0x118a006c0130176 0x2f4c13b822300d2)) (q (w 0x1904178825f07da 0x19143698aea8093 0x3447b804912ce 0x27ec45b88d701c2) (w 0x27ec56e80130176 0xf6a006c0130176 0x30ca009c00d042a 0x191423f89fb072e))))) (q (q (q (q (w 0x2a62024c11f03fe 0x2ec4f3406981d2 0x191402489fb0dd6 0x1be2a78a9a8093) (w 0x8b4009804911ed 0x22dc006806f00d2 0x2e7c13a81028027 0x6fc1568619047a)) (q (w 0x2a8433b81c10386 0x259c5e983df04de 0x3417883890026 0x16cc2d680068027) (w 0x27e44d18cb68093 0xdb43cb40698026 0x7642fa406f86c2 0x26d44cb84e3017a))) (q (q (w 0x1a03dc89103fe 0x43c2fc80c50b66 0x8406d40078abe 0x1c02b89c5182a) (w 0xb5c03d865504f2 0x1e84118824d04a2 0x1e6c3a7830f0fe2 0x286c3ae881910d6)) (q (w 0xe5c1d28abb14da 0x1da43b3876b0ede 0x11fc1ad836106da 0x27b4002826902d6) (w 0xbdc17883d1133a 0x1bac08f81ff0666 0x1c9c4fd80bb13ce 0xa3c0378b0a8113)))) (q (q (q (w 0x35bc03d83a505ae 0x2aec50d875d1032 0x1da43b3876b0ede 0xccc4f6889106e6) (w 0x3fa037c9b5023e 0x344299407b843e 0x30431180d3077e 0x1ec5058385011a)) (q (w 0x1cec3d1806f043e 0x1c4da821b0822 0x3a407280d9138a 0x2674002808901ae) (w 0xccc17b82f107a2 0x2ec4f386eb03fe 0x1be47b872713f6 0x1bc66e800715d5))) (q (q (w 0x22dc034872713f6 0x1e00989f9001a 0x1c4b38043196d 0x1e006801313f2) (w 0x3639786d313f1 0x2dc0de401392fe 0x47c021c7af0efa 0x1cbc043834f13f2)) (q (w 0x20740028013138a 0x3844bf83650422 0x14ba034c8b711ae 0x13ac06a80c70336) (w 0x6cc11287b10cea 0xbcc4878c671762 0x5c4448811500ae 0x27e43b485db1136)))))) (q (q (q (q (q (w 0x27142bd872f03d2 0x38403489670026 0x207400288d706ca 0x22dc003897f0422) (w 0x1ffc69a4013936a 0x2af407489dd03a6 0x68c3d889c50da2 0x243c4fc8bb10da6)) (q (w 0x267400283170e5e 0x26d44bf8211103a 0x243c00e89f880d3 0x4c03489670e5e) (w 0x4e003897f116e 0xd941a780af0085 0x25fc108889b01c2 0x1eac17c4043903a))) (q (q (w 0x6ec14682d50ef6 0x7440ea8ca507ae 0x5c401a83650b76 0x29f40de406981c2) (w 0x17d426e80b90932 0x23dc6178dd100d2 0x5c021896718ce 0x1da444d8171006a)) (q (w 0x271444081e90f92 0x1cbc48789f90da6 0x27b4002836501c2 0x25fc108881d133a) (w 0xdc4fc4017887a 0x235c01ac72f121e 0x25fc45b8013002e 0x345754013800e)))) (q (q (q (w 0x22dc003897f0026 0x4e0b088d6800f 0x2b7200bc5d90471 0x1afc16540379536) (w 0x65c0ca84a10106 0x6ec0de850d1636 0x203c3bf8a6d10e2 0x138c2fa88191022)) (q (w 0x172c0fc854b01de 0x2154015809e8087 0x56c1f381850dda 0xbc411080791112) (w 0xc142018be08057 0x2f3a034c8d701de 0x1b943768855004e 0xac444815b07ce))) (q (q (w 0x9e178822100f2 0x34d412881290239 0xc7418f830f0a1a 0x20443de874914da) (w 0x17d41b580691032 0x9c44884e30086 0x23dc0fc85cb0752 0x25fc4ce800501ee)) (q (w 0x235c07786eb05ee 0xdc56e80070a96 0xae4f38967136a 0x205452180cf0ebd) (w 0x1eb43d788291046 0xc9201bc6330f4e 0x29c5c840438dd6 0x209c3c381df03b6))))) (q (q (q (q (w 0x1cfc3a0879b0812 0xbdc0218251049e 0x28c02040438bee 0x113c3cd843f0e7e) (w 0x20543af84090bea 0x20cc4158831141a 0x10c1d2831917de 0xdc1888b0b01ba)) (q (w 0xa2c35783450cfe 0x8f427184a9096a 0x1bb444885110462 0x4140458497081e) (w 0x16ec1df80230022 0x4f437285f70c66 0x277413582bb022a 0xa0c36b803306d2))) (q (q (w 0x26744f6800505e2 0x279c37582f7136a 0x57c2b0897f12ce 0x1b4c4fc836f0a26) (w 0x1c51a88f703f2 0x4646b802b13f6 0x11541df84191855 0x1fec13387df096e)) (q (w 0x18cc55086770462 0x138c2018d3507f6 0xf9c44889dd1416 0x122401386d107be) (w 0x9aa01bc2f10a96 0x10e13b827f0d46 0xefc40a8cb901d5 0xc4465787af0b76)))) (q (q (q (w 0x19340218231047e 0x259c17b8007000a 0x164020404385e2 0x294127812f0846) (w 0x12045cd801b0e82 0x6ec5a881970326 0x1dfc41487df0cce 0x1ffc3fa87fb0a16)) (q (w 0xfec31982350466 0x277420185f71a6a 0x27e4019836f0086 0x2ab447b81f9006e) (w 0x26744f6800505e2 0x259c4f386eb000e 0x152c46b80ef12fe 0xac4fd8011138a))) (q (q (w 0x10044084011936a 0x152c36885f513ba 0x172c2718a9b01de 0x9c47b889110f6) (w 0x1c46b800501ee 0x2b744bf80bb13f6 0x444bf80bb13f6 0x19c5a44011936a)) (q (w 0xae0af85130ac2 0xc5c0e68b0311ed 0x26d401589c5000e 0x1c00880ed000e) (w 0x34d4223401192fe 0x26d41a787af15a6 0x344e280ef000a 0x4408888d70022))))))))) (q (q (q (q (q (q (q (w 0xde3698adc8057 0x89c173809105b9 0x1060a48e1517e6 0xdc4fd8a35077e) (w 0x160429783e9009a 0x57c28985611692 0x259c0a4801107a2 0x2d3201bc0070056)) (q (w 0x12943b1804389b6 0x6ec0de8c6f032e 0x1fec3bf87df1046 0x34d41fd86330ffe) (w 0x319c47b86d113ba 0x26d42a5899d0dfe 0x4440a48bf3051a 0x3bc10689e706ca))) (q (q (w 0x259c01b8109138a 0x1c46b80110056 0x254255402b800a 0x29844e281af072e) (w 0xac08486d30d12 0x44400888d7041a 0x3b44b340118022 0xac00386410022)) (q (w 0x1e6c157826a8023 0x6540c5873f0afa 0x6ec08a812f0252 0x2043c0877d03ee) (w 0x1e9c3d78083010a 0xae17b831114ea 0xf7c1258003058d 0x2244015835b0da2)))) (q (q (q (w 0x9c00a84fd01de 0xea439389f91536 0x27b44ce800512ce 0xbc413f8231012e) (w 0x172c46b81f90caa 0x1f425988f713f6 0x5600380110ace 0x540a4860b12c9)) (q (w 0x1f432a82f104fe 0xcda00ac0070022 0x10ba013c489168a 0xcc13580031202) (w 0x540508065004e 0x1954178807d012e 0x25fc00380110ace 0x1cec04082d88007))) (q (q (w 0xa443b087970f46 0x6540c9825107ae 0x1bac1b2829f073a 0x5617b833119c6) (w 0x5342748cd1133d 0x159c2ee81530132 0x6f2013c07d0caa 0x1df43e481bb002a)) (q (w 0x1e9c3d78abb1436 0x344e280ef069e 0xd944f6899d000a 0x1ec200ac8d7041a) (w 0x5c0d9804b0082 0x544b381490f9a 0x10f403e802711ee 0x279c00380110ace))))) (q (q (q (q (w 0xe001810907a2 0x9fc04b86a50679 0x25fc31f82f100fa 0x1cac00380110006) (w 0xc2168cef13f6 0x3cc01140038022 0x1ca008c18d0312 0x4409e86e50046)) (q (w 0xc23c8adc8023 0x8740084015800e 0x27ea008c0070006 0x1c178801507b2) (w 0x42400ac97f0006 0x336c1e387b0802f 0xf0c0888bb1162e 0x9e10981430bba))) (q (q (w 0x283441487dd0075 0x2044407881314da 0x24f426c85bb0bea 0xfec58e837d09a2) (w 0x277424b8abd0cea 0xf436887b10dd6 0x2ec400e81a312ce 0x76397899d13f2)) (q (w 0x9e0018027000d 0x3600a800d1389 0x80c006854b0039 0xc002802711ee) (w 0x541e889b513ce 0x444bf400d802e 0x1e003800d0ace 0x1c1e880350005)))) (q (q (q (w 0xb0c2554007801a 0x1a2453081af157a 0x190400181090222 0xa2001c007002a) (w 0x2c4c28640018002 0xfec27a8444800f 0x1da46098acf1576 0x27a2006c0af023e)) (q (w 0x1444f586c90e4e 0x58400088d88023 0x271c1ba80f111f2 0xccc31985f70d9a) (w 0x27f44ef89f10ab2 0x144c4db89811172 0x1b2418b836705ee 0x2782000c6cb0022))) (q (q (w 0x2b0400540158e4e 0x27944e488db1a6a 0x17459d862b0e4e 0x1b345c6831705e2) (w 0x143658001002a 0x110447d400b8006 0x22ec4fa89e51392 0x794393831706ce)) (q (w 0x400a800b0d9a 0x1400186cb0022 0x2e5fe85f48003 0x29b441188110ca2) (w 0x34d404d8cbf0ff6 0x277c4e380e91606 0x36c4366853512d2 0x1ac17883590d92)))))) (q (q (q (q (q (w 0x460918139019a 0x68200bc0511909 0x100c3fd82310fbe 0x7607483fb1a6a) (w 0x18cc39388bb1392 0x1743668535002a 0x2e3403582f106b2 0x1b2c0008011002e)) (q (w 0x72000c0050006 0x22e44ef89c70c66 0x1ac17886cb0d92 0x7940918139019a) (w 0x3a40a840118d9a 0x26fc479833307f6 0x56028801913b2 0x135c60980210019))) (q (q (w 0x3a40ff811f0436 0x22bc4de88f10666 0x3618b836705ee 0x5e13b805504fd) (w 0xe43478a4f09dd 0xa9427186ab0d66 0x30dc2cd8a0b10f2 0x1f1c569804307be)) (q (w 0x37c41287db1166 0x363c24780e90b4e 0xfec00b82310806 0x342fb863303e2) (w 0x14418b8367002a 0xbc400886cd03ca 0x268c69f86cb00ba 0x8c4201400d80d6)))) (q (q (q (w 0x257c4ad801701d2 0x345fb88a112c2 0xd6402e86cb1a7e 0x1ac366805105e2) (w 0x136402b8006801b 0x199417986b304fe 0x208c46e8651110a 0x100c3fd82310fbe)) (q (w 0x25dc59486331a6a 0x25e44b980e90d96 0x79400689711146 0x403586cd00a2) (w 0x2452000c003000a 0x25a2003c6c90e5e 0x1cbc4db400d8e5e 0x400380028023))) (q (q (w 0x5639789e8800f 0x4643de87490781 0x34d423a8c130ffe 0x1cbc4ef89f1181e) (w 0xbdc19d821b01d2 0xd9c0068b0f0422 0x672006c01103ca 0x304c1188057022a)) (q (w 0x277c6078403182a 0x3458780e90e5e 0x1b2c3648011002a 0x794108833b00a2) (w 0xc00080070d9a 0x1b2417d4005800a 0x36cc0018001000a 0x600180ab0006))))) (q (q (q (q (w 0xe000831b13a5 0x22444cb820502d1 0x1e35a89d2800b 0x401f400d8002) (w 0x7842728c388023 0x5b43b487671576 0x18844e940158666 0x7645b80010a8a)) (q (w 0x35c28f808f1b3d 0x18466180150b76 0xe2c62687b11756 0xbc400e88d7042a) (w 0x107c45b85450666 0x28b44da800113a6 0x17041bd870c802b 0x60431e851d0106))) (q (q (w 0x219c50b8633037a 0x1da43b38b630ef2 0x22444cb800509c6 0x274c20f8545133a) (w 0x1610485a5136a 0x1417a82191c75 0xf243d884970002 0xdbc45b80e1145a)) (q (w 0xc00a89670026 0x279c571801113f2 0x16000897f13a6 0x32ec62686410f8d) (w 0x235c16d89fb020e 0x22dc2a289670c42 0x44e980ad13f2 0x4453180028023)))) (q (q (q (w 0xdfa002c00512fe 0xb445b89670666 0x27ea008c00113a6 0x28cc0b289e714c6) (w 0xb445b80e90b3e 0x2714008800113a6 0x164da897f000a 0xe7a008c2f10089)) (q (w 0x12744fd4013842a 0x45400889f90e4e 0x140938967076a 0x44e9897f116e) (w 0x259c31086b4800b 0x5600089d30a86 0x27e41f187c7196d 0x741de8cb6803b))) (q (q (w 0x235c369821513f2 0x195445b86d7002a 0x564bf82f1000a 0x76199837f0059) (w 0x259c00e80151389 0x5600089d3116e 0x8612b80770775 0xed400888550256)) (q (w 0x1fa2008c65512fe 0x2fcc605846d0296 0x1acc16284070972 0x5d421d8cbd0f62) (w 0xa2439389fb145a 0x3fc1ef801113f2 0xbc432a83b50002 0x54002897f00ea))))))) (q (q (q (q (q (q (w 0x4c01081028023 0x19541da8011170a 0x144bf807505e2 0x15fc4ca4011802a) (w 0x10ec65e87b10d66 0x114c4fd8a2d02ea 0x44e283b513a6 0xbc403a80110aee)) (q (w 0x5400280010caa 0x1dc095401192fe 0xed417883f307da 0x54002897f0022) (w 0x126c26d8dda800b 0x6f42fa81970326 0x27e41b785a50376 0x5a402d805f015a))) (q (q (w 0x4844f6899d01c2 0x171445b81ff0a86 0x44e9800511ee 0x8cc07e82788023) (w 0x27e41b68b0b0462 0x15c06c86d319ce 0x5ac17f824d049e 0xccc0ae8b27141e)) (q (w 0x4844f6899d05ee 0x171445b81ff0a86 0x274c20f800511ee 0x4e4bf82f10002) (w 0x5a42fa8bc708ad 0x26d4448899709c6 0x4c0f78966802b 0x27144bf801111ae)))) (q (q (q (w 0x203c13189c5002a 0x1d243bf8a6d0fbe 0x201450b87bd0ede 0x107c14b88091006) (w 0x7fc2a1812113ce 0x1447b85c5116e 0x42bc89b513a6 0x1adc08d87908023)) (q (w 0x7fc2a1812108fe 0x11a009c3330b8a 0x17342fa841b0b46 0x1eec40f88151422) (w 0x4c208878d03d6 0x31b44ee84d908ea 0x1c9c1b889fb020e 0x259c6ab82f70666))) (q (q (w 0x150c09089ed133a 0x23dc2e288b703fe 0x27e430889b5000a 0xbc400089d3015a) (w 0xfac008864112fe 0x44e9801112fe 0x199c0728b2e8023 0x1024212804719ce)) (q (w 0x1a5c2e68427049e 0x5fc309815d1422 0x283450d8a171052 0x150c09087690ece) (w 0xccc17b85c503fe 0x138466540138bee 0x168c3338dd10612 0x184c13886970a36))))) (q (q (q (q (w 0x5bc2e28a171052 0x4c0b580d90c4a 0x7fc09083330a86 0x168c1e28dd0802b) (w 0x5bc2e28271024a 0x7fc2a181210c4a 0xdb41198b0a8043 0x5746fb83a519ce)) (q (w 0x203c01088090f7a 0x189406c80150f4e 0x2774006801302d6 0xccc00e89c50dae) (w 0x4844f6899d05ee 0x23dc45b81ff0a86 0x279c008843d000a 0x4e00089d315c6))) (q (q (w 0xb6c1ef83b713f5 0x1694005870c802b 0x1f1c4fd400b86de 0x235c010c2db002a) (w 0x206428d86bf0016 0x1d9c3b78867142e 0x7fc2a181210ed2 0x195447b85c5116e)) (q (w 0x25fc4e98ae305e2 0x440098967000e 0x92a005c001000a 0x88c15183d5081a) (w 0x5402b8e3b04fe 0x384393816913f6 0x7fc2a1812111ae 0x19544e988f7116e)))) (q (q (q (w 0x14003897f05e2 0x8400886d70002 0x23dc45b8a110832 0x25fc4e982f10caa) (w 0x4002801312ce 0x5600886d70016 0x13641dd804b10fd 0x15c3e18e3b00fe)) (q (w 0x5a44fd81bd0bea 0x384393836f0b4a 0x7fc2a1812111ae 0x274c47b85c5116e) (w 0x1c4bf82f10caa 0x8400080050022 0x202450b877f101e 0x195436b800b002a))) (q (q (w 0x259c4bf89d305e2 0x2e00080110026 0x2c4e280e916d9 0x150c0908ae3000e) (w 0x1447b85c5116e 0x11fa005c00113a6 0x315c1cb8591166a 0x1aac02482ab14c2)) (q (w 0x1f0c66287c70f62 0x235c36b81130d12 0x1c9c31089c513f6 0x4844b38d57003a) (w 0x23dc45b81ff0a86 0xbc40088655000a 0x2c05689f912fe 0x32da002c00113a6)))))) (q (q (q (q (q (w 0x2b44fc800514c6 0x44e9897f0016 0x143978006800b 0x1cbc35a40058002) (w 0x416d89d2800f 0xbc455680028017 0x71413f4011800a 0xbc43208689020e)) (q (w 0xf941538a0a8027 0x22441108b970192 0x203c2fa84d909c6 0x4c4f3863d142e) (w 0x274c27c89b505e2 0x1904344868a8027 0x18f428d89e70d7e 0x20444078867142e))) (q (q (w 0x22446ab84e30bea 0x4c01180790276 0x142d281f90006 0x13e44da82f10dfe) (w 0x274c00888f70b8a 0x1c418d40138002 0x44e9801311ae 0x2ab418d4013800a)) (q (w 0x331401786aa802b 0x164a010c2f10d12 0x6ac0c580f50a1e 0x9ac004804f00a6) (w 0x1aac1ef83b70e36 0x92c143802f0546 0x38c3d880210502 0x25c000856d0dae)))) (q (q (q (w 0xbc43e1807d04fe 0x1403880330caa 0x1ffc35d8ba08013 0x13c429b8b1b01de) (w 0x235c2d28009138a 0x23dc2e2800300e2 0x195413f8231002a 0x274c178801300fa)) (q (w 0x1bfc4bf80050002 0x444bf4009801a 0x17d431788828027 0xa8c2d284e304fe) (w 0x7cc011824d1122 0x2fcc05f860111ae 0x38ec1db813b10e6 0x279c00589fb00e2))) (q (q (w 0x259c2e28115000a 0xbc400089d30266 0x2c12f832c8017 0x4c47b813312ce) (w 0x274c4da84f9001a 0x2408a897f0002 0x4ec0188bf28017 0x23dc0998967196e)) (q (w 0xbc432a827f0022 0x274c005807d001a 0x4544bf80050002 0x296447b40098012) (w 0x235a005c5bb0b8a 0xc006836f00e2 0x1c004897f000a 0x25da001c00113a6))))) (q (q (q (w 0x25ca002c8af004a 0x22b2003c8ab004a 0x1b408140098152 0x944b8400d80ee) (w 0x430440119152 0xc00081450e5e 0xd6421e85748027 0x41d7401580ba)) (q (w 0x25ca010c00302be 0xc010805d0d9a 0x57c00080148043 0x27ca00ac4fd0006) (w 0x29dc2f085bb0b8a 0x1fd44a98983142e 0x32c283801d0e4e 0x3a4278802d00c6))) (w 0x544bc80130a7a 0x5600180510042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,16643981365),(2,1121521658252230680),(3,1121512861085466648),(4,117655797940248),(5,9408956476410385129559),(6,13490077833),(7,121),(8,1121506263210393624),(9,8053768245),(10,65974993068057),(11,8560325178182897877156),(12,136896043286552),(13,212523987742980980700956184073507477238047535863595024),(15,12953264180),(22,8322211925),(46,16711688264),(53,2040041),(78,1044945627421900945),(89,77077581195012451778035764),(93,140203236450497),(124,86321663205428),(159,140200686092471),(162,136903559970902),(279,548888),(292,106115557154868),(368,140200686092463),(376,1581233),(393,2039897),(394,103365100077108),(401,1744948),(416,140200685862964),(428,2040024),(444,32704756629011106798439129749810856662415872409666),(448,106115556941876),(458,31133566520768538924982345),(508,107599010100150317097787465),(513,31133566511757490439618580),(528,138552828133500),(538,110513871945864),(549,2039860),(635,2072628),(641,1876020),(652,8458230301613315836432163663282228),(810,1908937),(847,11611185204),(867,16711753881),(959,3547421),(1007,3481929),(1041,3481957),(1044,3383655),(1106,9150287705672744869909),(1134,12101532526851450413073),(1186,1139547059529613432),(1233,140202162528415),(1285,140200686117036),(1291,3383639),(1315,977347095474798616),(1390,138555109138552),(1415,138552692867137),(1429,136903425753172),(1439,102762421323925919114084425),(1448,59489605733910268203474826212166672452),(1563,106115489833105),(1591,13134568226422474448964),(1674,1121523864927010968),(1690,12544240884268099248148),(1707,136353804632183),(1717,103367511432038389324652566),(1766,136904768659609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721343 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2cac00ec6cd0005 0x7458740218006 0x7600a80210dfe 0x4c00e872f0059) (w 0x373468a4013802a 0x1e3668006802b 0xc035843d0029 0x1cbc21040158002)) (q (w 0x1c00a80010d92 0xa003c0030026 0x4c0038a4706b2 0x20a43ef8378800f) (w 0x1fd43fd85bd0b82 0x107c3198b3f072a 0x13c41178019000a 0x1200ac02d0b3e))) (q (q (w 0x1600980030d96 0x17ec1ca85c30029 0x167c0018019000a 0x40098009005a) (w 0x24016872f000e 0x1600380010026 0x1402e872f1145 0x4c0048007005a)) (q (w 0x4200ac0030002 0xc00980050d8e 0x1c016872f002a 0xc4c00080130012) (w 0x140c000c00f0006 0x16000844a8007 0x2712003c02d0289 0x418a4009801e)))) (q (q (q (w 0x4e00084f68023 0x146200ac0010645 0x41a040198002 0x8600080f8803b) (w 0x7a011c0010701 0x434f401f8002 0x9e00080b2804b 0x2512000c0010491)) (q (w 0x2b72003c421000e 0xa60028013001e 0x22da00dc7070035 0x27e200fc97f003e) (w 0x14397800f0026 0x3600684348057 0xa6014800f13f5 0x282a004c0150011))) (q (q (w 0xb841ef8017004a 0xbc405d8655004e 0xac014800f12fe 0x22443ed88dc802b) (w 0x153c0118c370032 0x5e00189dd07f6 0x2d4463783f90035 0x1dfc41487df1046)) (q (w 0x2d43ff87f50ff6 0x235c1118d350806 0x1bac3198017114a 0x279c47b859f0bee) (w 0x2ec4d189f903e6 0x26744f68013003a 0x7c2a7897f02be 0x3c4ee83fb0056))))) (q (q (q (w 0x26d400180090052 0x4e0078967002a 0x27400880210445 0x282c1de8025001a) (w 0x57c32a802707be 0x25fc178801d003e 0x36014802b001e 0x1fd450b800b1ad5)) (q (w 0x277400689b5167e 0xac00f854f12fe 0xa4007859f09e2 0x1c09380030012) (w 0x7c0098d5713a6 0x13f400789670056 0x409f40038012 0xa4007897f0006))) (w 0x50056 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h48 h64 h81 h92 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721343 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u48 Z786 48),Z1732,Z2553⟩,⟨⟨Z258,Z3901,Z258,Z258⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨Z498,Z3985,Z498,Z498⟩,Z1288,Z2135,(R u64 Z3160 64)⟩,⟨⟨Z606,Z4077,Z606,Z606⟩,Z1538,(R u37 Z2284 37),Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,Z820,Z1774,Z2630⟩,⟨⟨Z300,Z3924,Z300,Z300⟩,(R u85 Z1106 85),(R u37 Z1912 37),(R u120 Z2891 120)⟩,⟨⟨Z519,(R Z4021 u20 20),Z519,Z519⟩,Z1365,Z2201,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z647,Z4099,Z647,Z647⟩,Z1565,(R u48 Z2342 48),Z3545⟩⟩,⟨⟨⟨Z113,Z3823,Z113,Z113⟩,Z923,Z1821,(R u120 Z2680 120)⟩,⟨⟨Z400,(R Z3943 u20 20),Z400,Z400⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨⟨Z544,Z4039,Z544,Z544⟩,Z1413,(R u48 Z2229 48),Z3327⟩,⟨⟨Z710,Z4118,Z710,Z710⟩,Z1592,(R u48 Z2387 48),Z3602⟩⟩,⟨⟨⟨Z159,Z3870,Z159,Z159⟩,Z972,Z1849,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z471,Z3964,Z471,Z471⟩,(R u120 Z1217 120),(R u48 Z2026 48),(R u57 Z3002 57)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,Z1507,Z2252,Z3408⟩,⟨⟨Z751,Z4147,Z751,Z751⟩,(R (R Z1655 u92 92) u128 128),(R Z2429 u112 112),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z790 48),Z1750,(R Z2565 u58 58)⟩,⟨⟨Z284,Z3906,Z284,Z284⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u120 Z2837 120)⟩,⟨⟨Z502,Z3995,Z502,Z502⟩,Z1305,(R Z2141 u58 58),(R u64 Z3174 64)⟩,⟨⟨(R Z614 u92 92),Z4081,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1542,(R u37 Z2294 37),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z836 1) 21),Z1788,(R Z2643 u113 113)⟩,⟨⟨(R Z326 u5 5),Z3928,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z524,(R Z4026 u20 20),Z524,Z524⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2217 u105 105) u123 123),(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z657,Z4103,Z657,Z657⟩,Z1572,Z2348,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z932 u81 81),Z1828,(R u120 Z2684 120)⟩,⟨⟨Z405,Z3947,Z405,Z405⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z548,Z4044,Z548,Z548⟩,(R u21 Z1452 21),Z2233,Z3339⟩,⟨⟨Z720,Z4123,Z720,Z720⟩,Z1598,(R u48 Z2391 48),Z3615⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,(R Z985 u81 81),Z1857,Z2771⟩,⟨⟨Z475,Z3968,Z475,Z475⟩,Z1222,(R u120 Z2049 120),(R u57 Z3013 57)⟩,⟨⟨Z587,Z4063,Z587,Z587⟩,Z1516,Z2259,Z3433⟩,⟨⟨Z771,Z4152,Z771,Z771⟩,(R u37 (R u1 Z1666 1) 37),(R u48 Z2439 48),Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,(R u48 Z796 48),Z1760,Z2594⟩,⟨⟨Z289,Z3915,Z289,Z289⟩,(R u21 Z1079 21),(R u101 Z1898 101),(R u120 Z2841 120)⟩,⟨⟨Z510,Z4006,Z510,Z510⟩,(R Z1313 u58 58),(R Z2165 u105 105),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,Z1547,(R u101 Z2317 101),Z3505⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,Z883,Z1801,Z2649⟩,⟨⟨(R Z350 u69 69),Z3933,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z530,(R Z4031 u20 20),Z530,Z530⟩,Z1395,(R Z2221 u123 123),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨(R Z669 u69 69),Z4108,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1583,Z2372,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,Z956,Z1834,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z434 65),Z3953,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,(R u101 Z1996 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z555,Z4049,Z555,Z555⟩,(R u21 Z1467 21),Z2237,Z3351⟩,⟨⟨Z734,Z4128,Z734,Z734⟩,Z1606,Z2408,Z3635⟩⟩,⟨⟨⟨Z180,Z3880,Z180,Z180⟩,Z1022,Z1867,(R u120 Z2791 120)⟩,⟨⟨Z479,Z3973,Z479,Z479⟩,(R u120 Z1226 120),(R u57 Z2067 57),(R u64 Z3069 64)⟩,⟨⟨Z591,Z4067,Z591,Z591⟩,Z1520,Z2269,Z3445⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,(R u101 (R u65 Z1692 65) 101),(R u64 (R u48 Z2449 48) 64),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1765,Z2618⟩,⟨⟨(R Z294 u69 69),Z3919,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1906 37),Z2858⟩,⟨⟨Z515,(R Z4017 u20 20),Z515,Z515⟩,Z1346,Z2192,Z3237⟩,⟨⟨Z634,Z4092,Z634,Z634⟩,Z1554,(R u48 Z2332 48),Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z906 u20 20),Z1814,(R u120 Z2674 120)⟩,⟨⟨Z366,Z3938,Z366,Z366⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u57 Z2921 57)⟩,⟨⟨Z539,Z4035,Z539,Z539⟩,Z1404,Z2225,Z3321⟩,⟨⟨Z693,Z4113,Z693,Z693⟩,Z1587,(R Z2379 u112 112),Z3577⟩⟩,⟨⟨⟨Z148,Z3863,Z148,Z148⟩,Z968,Z1842,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z462,Z3959,Z462,Z462⟩,(R (R Z1205 u20 20) u56 56),Z2011,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z559,Z4053,Z559,Z559⟩,(R (R Z1496 u89 89) u125 125),(R u48 Z2241 48),Z3380⟩,⟨⟨Z744,Z4141,Z744,Z744⟩,Z1634,Z2425,Z3652⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z1038,(R u37 Z1873 37),(R u120 Z2795 120)⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,(R u57 Z1242 57),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨Z598,Z4072,Z598,Z598⟩,Z1530,(R Z2274 u112 112),Z3452⟩,⟨⟨(R u48 Z781 48),Z4165,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1724,Z2511,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u48 Z787 48),Z1734,Z2557⟩,⟨⟨Z261,Z3902,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),Z2824⟩,⟨⟨Z499,Z3987,Z499,Z499⟩,Z1296,(R Z2138 u58 58),(R u64 Z3162 64)⟩,⟨⟨Z609,Z4078,Z609,Z609⟩,Z1539,(R u37 Z2285 37),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z825 u112 112),Z1775,Z2639⟩,⟨⟨Z305,Z3925,Z305,Z305⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R u120 Z2892 120)⟩,⟨⟨Z520,(R Z4022 u20 20),Z520,Z520⟩,Z1366,Z2203,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z648,Z4100,Z648,Z648⟩,Z1566,(R u48 Z2343 48),Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1822,Z2681⟩,⟨⟨Z402,Z3944,Z402,Z402⟩,(R u85 Z1157 85),(R u37 Z1962 37),(R u57 Z2927 57)⟩,⟨⟨Z545,Z4040,Z545,Z545⟩,(R Z1415 u20 20),(R u48 Z2230 48),Z3328⟩,⟨⟨Z712,Z4119,Z712,Z712⟩,Z1595,(R u48 Z2388 48),Z3604⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3871,(R Z164 u20 20),(R Z164 u20 20)⟩,Z979,Z1851,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z472,Z3965,Z472,Z472⟩,(R u120 Z1218 120),(R u48 Z2029 48),(R u57 Z3003 57)⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,Z1511,Z2253,Z3410⟩,⟨⟨Z757,Z4148,Z757,Z757⟩,(R Z1656 u128 128),(R Z2430 u112 112),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u48 Z792 48),Z1751,(R Z2566 u58 58)⟩,⟨⟨Z286,Z3907,Z286,Z286⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,(R Z1310 u58 58),(R Z2142 u58 58),Z3178⟩,⟨⟨(R Z615 u92 92),Z4082,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1543,(R u37 Z2296 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z842 1) 21),Z1796,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z334,Z3929,Z334,Z334⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z525,(R Z4027 u20 20),Z525,Z525⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2218 u105 105),(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨(R Z665 u69 69),Z4104,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1577,Z2361,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z934 u81 81),Z1830,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z415 1),Z3949,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z550,Z4045,Z550,Z550⟩,(R u21 Z1456 21),(R u48 Z2234 48),Z3341⟩,⟨⟨Z722,Z4125,Z722,Z722⟩,Z1599,(R u48 Z2392 48),Z3619⟩⟩,⟨⟨⟨Z175,Z3876,Z175,Z175⟩,(R Z988 u81 81),Z1862,(R Z2776 u56 56)⟩,⟨⟨Z476,Z3969,Z476,Z476⟩,(R u120 Z1223 120),(R u120 Z2053 120),(R u57 Z3014 57)⟩,⟨⟨Z588,Z4064,Z588,Z588⟩,Z1517,Z2263,Z3436⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,(R u37 (R u1 Z1672 1) 37),(R u64 (R u48 Z2443 48) 64),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,Z1761,Z2604⟩,⟨⟨Z290,Z3916,Z290,Z290⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R u120 Z2842 120)⟩,⟨⟨Z511,Z4011,Z511,Z511⟩,(R Z1314 u58 58),Z2170,Z3211⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,Z1550,(R (R Z2325 u105 105) u125 125),Z3517⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,Z901,Z1808,Z2650⟩,⟨⟨(R Z352 u69 69),Z3934,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z531,(R Z4032 u20 20),Z531,Z531⟩,Z1397,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨⟨(R Z670 u69 69),Z4109,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1584,Z2373,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z957 u20 20),Z1837,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z443 65),Z3954,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u101 Z1997 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z556,Z4050,Z556,Z556⟩,(R u85 Z1475 85),Z2238,Z3359⟩,⟨⟨Z736,Z4130,Z736,Z736⟩,Z1609,Z2420,Z3641⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,Z1031,Z1868,(R u120 Z2792 120)⟩,⟨⟨Z486,Z3974,Z486,Z486⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R Z3076 u58 58)⟩,⟨⟨Z592,Z4068,Z592,Z592⟩,Z1524,(R Z2270 u112 112),Z3446⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),(R u64 (R u48 Z2451 48) 64),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,Z814,Z1770,Z2619⟩,⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1086 21),(R u37 Z1909 37),(R u120 Z2886 120)⟩,⟨⟨Z516,(R Z4018 u20 20),Z516,Z516⟩,Z1362,Z2193,Z3257⟩,⟨⟨(R Z642 u5 5),Z4094,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1558,Z2335,Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z920,Z1817,Z2677⟩,⟨⟨Z376,Z3939,Z376,Z376⟩,(R u21 Z1143 21),Z1957,(R u57 Z2922 57)⟩,⟨⟨Z541,Z4036,Z541,Z541⟩,Z1406,Z2226,Z3322⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,Z1588,Z2382,Z3578⟩⟩,⟨⟨⟨Z150,Z3864,Z150,Z150⟩,Z969,Z1843,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z463,Z3960,Z463,Z463⟩,Z1213,(R u48 Z2016 48),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z560,Z4054,Z560,Z560⟩,Z1500,(R u48 Z2242 48),Z3384⟩,⟨⟨Z747,Z4142,Z747,Z747⟩,Z1635,Z2426,Z3653⟩⟩,⟨⟨⟨Z186,Z3896,Z186,Z186⟩,(R Z1039 u92 92),(R u37 Z1875 37),Z2799⟩,⟨⟨Z492,Z3980,Z492,Z492⟩,(R u57 Z1245 57),Z2086,(R u57 Z3111 57)⟩,⟨⟨Z600,Z4073,Z600,Z600⟩,Z1532,(R Z2275 u112 112),Z3454⟩,⟨⟨Z782,Z4166,Z782,Z782⟩,Z1726,Z2541,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z788,Z1735,(R Z2562 u58 58)⟩,⟨⟨Z262,Z3903,Z262,Z262⟩,(R u85 Z1060 85),(R u101 Z1890 101),Z2826⟩,⟨⟨Z500,Z3990,Z500,Z500⟩,Z1299,Z2139,Z3166⟩,⟨⟨(R Z612 u92 92),Z4079,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1540,(R u37 Z2287 37),Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z826 u112 112),Z1782,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z308,Z3926,Z308,Z308⟩,(R u85 Z1109 85),(R u37 Z1915 37),(R u120 Z2895 120)⟩,⟨⟨Z521,(R Z4023 u20 20),Z521,Z521⟩,Z1367,Z2205,(R u64 Z3265 64)⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1570,(R u48 Z2345 48),Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,Z925,Z1824,Z2682⟩,⟨⟨Z403,Z3945,Z403,Z403⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨Z546,Z4042,Z546,Z546⟩,Z1447,Z2231,Z3331⟩,⟨⟨Z718,Z4121,Z718,Z718⟩,Z1596,(R u48 Z2389 48),Z3610⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3872,(R Z165 u20 20),(R Z165 u20 20)⟩,Z980,Z1853,Z2753⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,Z1219,(R Z2034 u56 56),(R u57 Z3011 57)⟩,⟨⟨Z582,Z4060,Z582,Z582⟩,Z1512,Z2257,Z3427⟩,⟨⟨Z767,Z4149,Z767,Z767⟩,(R (R Z1657 u92 92) u128 128),(R Z2432 u112 112),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u48 Z793 48),Z1753,Z2586⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,Z1076,(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨Z506,Z4001,Z506,Z506⟩,(R Z1311 u58 58),(R Z2143 u58 58),(R Z3183 u58 58)⟩,⟨⟨(R Z616 u92 92),Z4083,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1545,(R u101 Z2304 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z847 1) 21),Z1799,(R Z2645 u123 123)⟩,⟨⟨(R Z348 u69 69),Z3930,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1128,(R u101 Z1935 101),(R u120 Z2908 120)⟩,⟨⟨Z528,(R Z4028 u20 20),Z528,Z528⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2219 u105 105) u123 123),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R Z666 u69 69),Z4106,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1580,Z2362,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,Z1831,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z417 1),Z3950,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z551,Z4047,Z551,Z551⟩,(R u21 Z1461 21),(R u48 Z2235 48),Z3345⟩,⟨⟨Z723,Z4126,Z723,Z723⟩,Z1600,Z2395,Z3620⟩⟩,⟨⟨⟨Z177,Z3878,Z177,Z177⟩,Z1019,Z1865,(R Z2777 u56 56)⟩,⟨⟨Z477,Z3970,Z477,Z477⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R u57 Z3015 57)⟩,⟨⟨Z589,Z4065,Z589,Z589⟩,Z1518,Z2264,Z3437⟩,⟨⟨Z773,Z4156,Z773,Z773⟩,(R u37 (R u1 Z1677 1) 37),(R u64 (R u48 Z2445 48) 64),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,Z1762,Z2615⟩,⟨⟨Z292,Z3917,Z292,Z292⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,(R (R Z1335 u89 89) u92 92),Z2188,(R u64 Z3214 64)⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1551,Z2329,Z3519⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,Z903,Z1811,Z2655⟩,⟨⟨Z353,Z3935,Z353,Z353⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u57 Z2919 57)⟩,⟨⟨Z532,(R Z4033 u20 20),Z532,Z532⟩,Z1398,Z2223,Z3318⟩,⟨⟨Z671,Z4111,Z671,Z671⟩,Z1585,Z2375,Z3574⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,(R Z959 u20 20),Z1839,(R u120 Z2692 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3956,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1190,(R u101 Z1998 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,(R u85 Z1481 85),Z2239,Z3372⟩,⟨⟨Z737,Z4131,Z737,Z737⟩,(R u64 Z1610 64),Z2421,Z3645⟩⟩,⟨⟨⟨Z182,Z3883,Z182,Z182⟩,(R Z1036 u92 92),Z1869,(R u120 Z2793 120)⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,(R u120 Z1228 120),(R u57 Z2074 57),(R u122 Z3092 122)⟩,⟨⟨Z595,Z4069,Z595,Z595⟩,Z1527,(R Z2271 u112 112),Z3449⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1712,(R u48 Z2457 48),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,Z815,Z1771,Z2626⟩,⟨⟨(R Z297 u69 69),(R Z3922 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨Z517,(R Z4019 u20 20),Z517,Z517⟩,Z1363,Z2194,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4097,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1559,(R u48 Z2340 48),Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,Z921,Z1818,(R u120 Z2678 120)⟩,⟨⟨Z378,Z3940,Z378,Z378⟩,(R u21 Z1144 21),Z1958,(R u57 Z2923 57)⟩,⟨⟨Z542,Z4037,Z542,Z542⟩,Z1407,Z2227,Z3323⟩,⟨⟨Z697,Z4116,Z697,Z697⟩,Z1589,(R u48 Z2383 48),Z3579⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,Z970,Z1844,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z465,Z3961,Z465,Z465⟩,(R u120 Z1215 120),(R u48 Z2020 48),(R u57 Z3000 57)⟩,⟨⟨Z562,Z4055,Z562,Z562⟩,Z1501,Z2243,Z3395⟩,⟨⟨Z748,Z4145,Z748,Z748⟩,(R Z1653 u92 92),Z2427,Z3654⟩⟩,⟨⟨⟨Z187,Z3897,Z187,Z187⟩,(R Z1040 u92 92),(R u37 Z1879 37),Z2804⟩,⟨⟨Z496,(R Z3981 u20 20),Z496,Z496⟩,(R u57 Z1248 57),Z2117,Z3129⟩,⟨⟨Z602,Z4074,Z602,Z602⟩,Z1536,Z2276,Z3456⟩,⟨⟨Z783,Z4167,Z783,Z783⟩,Z1727,Z2548,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,Z789,Z1749,(R Z2563 u58 58)⟩,⟨⟨(R Z270 u5 5),Z3904,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R Z2830 u56 56)⟩,⟨⟨Z501,Z3993,Z501,Z501⟩,Z1302,(R Z2140 u58 58),(R u64 Z3173 64)⟩,⟨⟨Z613,Z4080,Z613,Z613⟩,Z1541,(R u37 Z2291 37),Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z827 u112 112),Z1785,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z309,Z3927,Z309,Z309⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R u120 Z2901 120)⟩,⟨⟨Z522,(R Z4024 u20 20),Z522,Z522⟩,(R (R Z1388 u89 89) u92 92),Z2214,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨Z654,Z4102,Z654,Z654⟩,Z1571,Z2346,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1825,Z2683⟩,⟨⟨Z404,Z3946,Z404,Z404⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z547,Z4043,Z547,Z547⟩,(R u21 Z1449 21),Z2232,Z3337⟩,⟨⟨Z719,Z4122,Z719,Z719⟩,Z1597,(R u48 Z2390 48),Z3613⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,(R Z983 u81 81),Z1855,Z2770⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,(R u120 Z1221 120),(R u120 Z2043 120),(R u57 Z3012 57)⟩,⟨⟨Z586,Z4062,Z586,Z586⟩,Z1513,Z2258,Z3432⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,(R (R Z1658 u92 92) u128 128),(R u64 (R u48 Z2438 48) 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3758,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u48 Z795 48),Z1756,(R Z2590 u113 113)⟩,⟨⟨Z288,Z3911,Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u120 Z2840 120)⟩,⟨⟨Z508,Z4003,Z508,Z508⟩,(R Z1312 u58 58),Z2161,(R u122 Z3201 122)⟩,⟨⟨(R Z617 u92 92),Z4084,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1546,(R u101 Z2311 101),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z849 1) 21),Z1800,Z2647⟩,⟨⟨(R Z349 u69 69),Z3932,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,(R u101 Z1936 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z529,(R Z4029 u20 20),Z529,Z529⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨(R Z668 u69 69),Z4107,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1582,Z2365,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z954,Z1833,Z2689⟩,⟨⟨Z429,Z3951,Z429,Z429⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,(R u21 Z1462 21),(R u48 Z2236 48),Z3349⟩,⟨⟨Z724,Z4127,Z724,Z724⟩,Z1605,Z2401,Z3632⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,Z1021,Z1866,(R u120 Z2790 120)⟩,⟨⟨Z478,Z3971,Z478,Z478⟩,Z1225,(R Z2059 u112 112),Z3052⟩,⟨⟨Z590,Z4066,Z590,Z590⟩,Z1519,Z2265,Z3439⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,(R u37 (R u1 Z1678 1) 37),(R u64 (R u48 Z2447 48) 64),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z809,Z1763,Z2616⟩,⟨⟨Z293,Z3918,Z293,Z293⟩,(R u21 Z1082 21),Z1905,Z2850⟩,⟨⟨Z513,Z4015,Z513,Z513⟩,Z1341,Z2191,(R u64 Z3221 64)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1553,(R u48 Z2330 48),Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z904 u20 20),Z1813,Z2661⟩,⟨⟨Z365,Z3937,Z365,Z365⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R u57 Z2920 57)⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,Z1400,(R u48 Z2224 48),Z3319⟩,⟨⟨Z687,Z4112,Z687,Z687⟩,Z1586,(R Z2377 u112 112),Z3575⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,Z967,Z1840,Z2693⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,(R (R Z1204 u20 20) u56 56),(R u101 Z1999 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z558,Z4052,Z558,Z558⟩,(R u85 Z1487 85),(R u48 Z2240 48),Z3375⟩,⟨⟨Z743,Z4132,Z743,Z743⟩,Z1627,Z2424,Z3651⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,(R Z1037 u92 92),Z1870,(R u120 Z2794 120)⟩,⟨⟨Z489,Z3978,Z489,Z489⟩,(R u57 Z1239 57),(R u57 Z2076 57),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z596,Z4071,Z596,Z596⟩,Z1529,(R Z2272 u112 112),Z3451⟩,⟨⟨Z779,Z4161,Z779,Z779⟩,Z1723,(R u57 Z2490 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,Z817,Z1773,Z2627⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨Z518,(R Z4020 u20 20),Z518,Z518⟩,Z1364,Z2195,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z645,Z4098,Z645,Z645⟩,Z1560,(R u48 Z2341 48),Z3539⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,Z1820,(R u120 Z2679 120)⟩,⟨⟨Z397,Z3941,Z397,Z397⟩,Z1154,(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z543,Z4038,Z543,Z543⟩,Z1410,(R u48 Z2228 48),Z3325⟩,⟨⟨Z701,Z4117,Z701,Z701⟩,Z1591,(R u48 Z2385 48),Z3585⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,Z971,Z1845,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z469,(R Z3963 u20 20),Z469,Z469⟩,Z1216,(R u48 Z2022 48),(R u57 Z3001 57)⟩,⟨⟨Z565,Z4057,Z565,Z565⟩,Z1506,Z2251,Z3399⟩,⟨⟨Z749,Z4146,Z749,Z749⟩,(R (R Z1654 u92 92) u128 128),Z2428,Z3656⟩⟩,⟨⟨⟨Z247,(R Z3900 u20 20),Z247,Z247⟩,(R Z1041 u92 92),(R u37 Z1882 37),Z2806⟩,⟨⟨Z497,Z3983,Z497,Z497⟩,(R u57 Z1251 57),Z2124,Z3158⟩,⟨⟨Z604,Z4076,Z604,Z604⟩,Z1537,(R u37 Z2278 37),Z3458⟩,⟨(R u48 Z784 48),Z1729,Z2551,Z3715⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
